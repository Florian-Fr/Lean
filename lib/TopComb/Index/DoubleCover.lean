module

public import TopComb.Index.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.Covering.Convex
public import TopComb.Simplicial.Stars
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
# Double covers and the index

`IsDoubleCover p τ`: `p` is a two-sheeted covering whose fibers are the orbits of the free
involution `τ`. The index of `τ` is at most the dimension of a CW model of the base
(`IsDoubleCover.indexLE_of_cwModel`), or of a space dominating it; change of base and sections over
contractible sets.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/DoubleCover.lean`,
`TopologicalFLM/Projective.lean` (general part), `TopologicalFLM/LocalSections.lean` (general part).
-/

/-!
# An index bound from the CW dimension of the base of a double cover

We use one closed test per dimension. Choose one lift of each characteristic
disk along the map from the model to the base. The union of their graphs
(paired with their images in the model) is compact. Over the interiors of cells
of that dimension the graph selects exactly one sheet. A homotopy lift pulls
these tests back to the original cover.
-/

noncomputable section
open Set Topology Metric
open scoped unitInterval
namespace TopComb

variable {E Q W : Type*} [MetricSpace E] [TopologicalSpace Q] [TopologicalSpace W]

/-- A covering with two points per fiber, exchanged by a continuous involution. -/
structure IsDoubleCover (p : C(E, Q)) (τ : C(E, E)) : Prop where
  covering : IsCoveringMap p
  onto : Function.Surjective p
  deck : ∀ x, p (τ x) = p x
  involutive : Function.Involutive τ
  free : ∀ x, τ x ≠ x
  fiber : ∀ x y, p y = p x → y = x ∨ y = τ x

/-- Lift the homotopy on Q. Its endpoint is equivariant by uniqueness. -/
theorem IsDoubleCover.transport {p : C(E, Q)} {τ : C(E, E)} (hp : IsDoubleCover p τ)
    (a : C(Q, Q)) (h : (ContinuousMap.id Q).Homotopic a) :
    ∃ u : C(E, E), (∀ x, p (u x) = a (p x)) ∧ ∀ x, u (τ x) = τ (u x) := by
  obtain ⟨H⟩ := h
  let K : C(unitInterval × E, Q) := ⟨fun z => H (z.1, p z.2), by fun_prop⟩
  have h0 : ∀ x, K (0, x) = p ((ContinuousMap.id E) x) := fun x => H.map_zero_left (p x)
  let L := hp.covering.liftHomotopy K (ContinuousMap.id E) h0
  have hL (t : unitInterval) (x : E) : p (L (t, x)) = H (t, p x) :=
    congrFun (hp.covering.liftHomotopy_lifts K _ h0) (t, x)
  have hL0 (x : E) : L (0, x) = x := hp.covering.liftHomotopy_zero K _ h0 x
  have heq : (fun z : unitInterval × E => τ (L (z.1, τ z.2))) = L := by
    apply (hp.covering.eq_liftHomotopy_iff h0 _).mpr
    refine ⟨fun x => ?_, ?_, ?_⟩
    · fun_prop
    · funext z
      exact (hp.deck _).trans ((hL _ _).trans (congrArg (fun q => H (z.1, q)) (hp.deck _)))
    · intro x
      change τ (L (0, τ x)) = x
      rw [hL0, hp.involutive x]
  refine ⟨⟨fun x => L (1, x), by fun_prop⟩, fun x => (hL 1 x).trans (H.map_one_left _), ?_⟩
  intro x
  have he := congrFun heq (1, τ x)
  change τ (L (1, τ (τ x))) = L (1, τ x) at he
  rw [hp.involutive x] at he
  exact he.symm

section Cells
open Topology.CWComplex
variable [CWComplex (univ : Set W)]

private abbrev Disk (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)

private def diskMap {n : ℕ} (j : cell (univ : Set W) n) : C(Disk n, W) :=
  ⟨fun t => Topology.CWComplex.map n j t, (Topology.CWComplex.continuousOn n j).domRestrict⟩

/-- A point in an open n-cell occurs just once among all the characteristic
parameters of the closed n-disks. This works for nonregular CW structures. -/
private theorem unique_disk [T2Space W] {n : ℕ} (i j : cell (univ : Set W) n) (s t : Disk n)
    (hs : (s : Fin n → ℝ) ∈ ball 0 1) (he : diskMap j t = diskMap i s) :
    j = i ∧ t = s := by
  have hi : diskMap i s ∈ openCell n i := ⟨s, hs, rfl⟩
  have ht : (t : Fin n → ℝ) ∈ ball 0 1 := by
    by_contra hn
    have ht' : (t : Fin n → ℝ) ∈ sphere 0 1 :=
      (mem_sphere.mpr (le_antisymm (mem_closedBall.mp t.property) (le_of_not_gt hn)))
    have hj : diskMap i s ∈ cellFrontier n j := ⟨t, ht', he⟩
    exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell (j := i) le_rfl)
      (CWComplex.cellFrontier_subset_skeletonLT n j hj) hi
  have hj : diskMap i s ∈ openCell n j := ⟨t, ht, he⟩
  have hji : j = i := by
    by_contra h
    exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne (i := j) (j := i) (by simpa)) hj hi
  subst j
  refine ⟨rfl, Subtype.ext ?_⟩
  exact (Topology.CWComplex.map n i).injOn (by rwa [Topology.CWComplex.source_eq]) (by rwa [Topology.CWComplex.source_eq]) he

/-- Homotopy domination suffices. The model may have nonregular cells. -/
theorem IsDoubleCover.indexLE_of_dominated {p : C(E, Q)} {τ : C(E, E)} (hp : IsDoubleCover p τ)
    [T2Space W] [RelCWComplex.Finite (univ : Set W)] {d : ℕ}
    (hd : ∀ n, d < n → IsEmpty (cell (univ : Set W) n))
    (f : C(Q, W)) (g : C(W, Q)) (hh : (ContinuousMap.id Q).Homotopic (g.comp f)) :
    IndexLE τ d := by
  classical
  obtain ⟨u, hu, huτ⟩ := hp.transport (g.comp f) hh
  have lifts (n : ℕ) (j : cell (univ : Set W) n) :
      ∃ l : C(Disk n, E), ∀ t, p (l t) = g (diskMap j t) := by
    let o : Disk n := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨y, hy⟩ := hp.onto (g (diskMap j o))
    obtain ⟨l, ⟨_, hl⟩, _⟩ := hp.covering.existsUnique_continuousMap_lifts_of_convex
      (convex_closedBall _ _) (g.comp (diskMap j)) o y hy
    exact ⟨l, congrFun hl⟩
  choose l hl using lifts
  let A (n : ℕ) := ⋃ j : cell (univ : Set W) n, range (fun t => (diskMap j t, l n j t))
  have hA (n : ℕ) : IsClosed (A n) := by
    have : Finite (cell (univ : Set W) n) := RelCWComplex.FiniteType.finite_cell n
    exact isClosed_iUnion_of_finite fun j =>
      (isCompact_range ((diskMap j).continuous.prodMk (l n j).continuous)).isClosed
  have test (n : ℕ) (j : cell (univ : Set W) n) (t : Disk n)
      (ht : (t : Fin n → ℝ) ∈ ball 0 1) (e : E) :
      (diskMap j t, e) ∈ A n ↔ e = l n j t := by
    constructor
    · intro he
      obtain ⟨i, s, hs⟩ := mem_iUnion.mp he
      obtain ⟨rfl, rfl⟩ := unique_disk j i t s ht (congrArg Prod.fst hs)
      exact (congrArg Prod.snd hs).symm
    · rintro rfl
      exact mem_iUnion.mpr ⟨j, t, rfl⟩
  let F := f.comp p
  apply indexLE_of_closed_tests τ hp.involutive (fun i => (fun x => (F x, u x)) ⁻¹' A i.val)
  · exact fun i => (hA i.val).preimage (F.continuous.prodMk u.continuous)
  intro x
  have hx : F x ∈ ⋃ (n : ℕ) (j : cell (univ : Set W) n), openCell n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ _
  obtain ⟨n, j, s, hs, hx⟩ := mem_iUnion₂.mp hx
  have hn : n < d + 1 := by
    by_contra! hn
    have := hd n hn
    exact isEmptyElim j
  let t : Disk n := ⟨s, ball_subset_closedBall hs⟩
  have hxt : F x = diskMap j t := hx.symm
  have hτxt : F (τ x) = diskMap j t := (congrArg f (hp.deck x)).trans hxt
  have hu' : p (l n j t) = p (u x) := (hl n j t).trans ((congrArg g hxt.symm).trans (hu x).symm)
  refine ⟨⟨n, hn⟩, ?_⟩
  simp only [mem_preimage, hxt, hτxt, huτ, test n j t hs]
  rcases hp.fiber _ _ hu' with he | he
  · exact Or.inl ⟨he.symm, fun h => hp.free _ (h.trans he)⟩
  · exact Or.inr ⟨he.symm, fun h => hp.free _ (h.trans he).symm⟩

theorem IsDoubleCover.indexLE_of_cwModel {p : C(E, Q)} {τ : C(E, E)} (hp : IsDoubleCover p τ)
    [T2Space W] [RelCWComplex.Finite (univ : Set W)] {d : ℕ}
    (hd : ∀ n, d < n → IsEmpty (cell (univ : Set W) n))
    (h : ContinuousMap.HomotopyEquiv W Q) : IndexLE τ d :=
  hp.indexLE_of_dominated hd h.invFun h.toFun h.right_inv.symm

end Cells
end TopComb

end

@[expose] public section

noncomputable section
open Set Topology
namespace TopComb

variable {E B Z V : Type*} [MetricSpace E] [TopologicalSpace B] [TopologicalSpace Z]
variable {p : C(E,B)} {τ : C(E,E)}

theorem IsDoubleCover.changeBase (hp : IsDoubleCover p τ) (e : B ≃ₜ Z) :
    IsDoubleCover (⟨e ∘ p,e.continuous.comp p.continuous⟩ : C(E,Z)) τ where
  covering := hp.covering.homeomorph_comp e
  onto := e.surjective.comp hp.onto
  deck x := congrArg e (hp.deck x)
  involutive := hp.involutive
  free := hp.free
  fiber _ _ h := hp.fiber _ _ (e.injective h)

end TopComb

end

end

@[expose] public section

noncomputable section
open Set Topology
namespace TopComb

variable {E B I : Type*} [TopologicalSpace B] [MetricSpace E] {p : C(E,B)} {τ : C(E,E)}

theorem IsDoubleCover.section_over (hp : IsDoubleCover p τ) (U : Set B) [ContractibleSpace U] :
    ∃ l : C(U,E), ∀ x, p (l x) = x.val := by
  obtain ⟨b, ⟨H⟩⟩ := id_nullhomotopic U
  obtain ⟨e,he⟩ := hp.onto b
  let K : C(unitInterval × U, B) := ⟨fun z => (H.symm z).val, continuous_subtype_val.comp H.symm.continuous⟩
  have h0 : ∀ x, K (0,x) = p e := fun x => (congrArg Subtype.val (H.symm.apply_zero x)).trans he.symm
  let L := hp.covering.liftHomotopy K (ContinuousMap.const U e) h0
  refine ⟨⟨fun x => L (1,x), by fun_prop⟩, fun x => ?_⟩
  exact (congrFun (hp.covering.liftHomotopy_lifts K (ContinuousMap.const U e) h0) (1,x)).trans
    (congrArg Subtype.val (H.symm.apply_one x))

variable [Fintype I] [Nonempty I]

end TopComb

end

end
