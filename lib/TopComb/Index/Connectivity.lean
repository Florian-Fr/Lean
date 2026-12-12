module

public import TopComb.CW.Hemispheres
public import TopComb.Homotopy.Truncated
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TopComb.Index.Antipodal
public import TopComb.Index.Sphere

@[expose] public section

/-!
# Connectivity gives coindex

`ConnectedCover.ConnectedBelow E d`: every map from a sphere of dimension below `d` is
nullhomotopic. An involution on such a space has coindex at least `d`
(`ConnectedCover.coindex`); spheres are connected below their dimension. Every map from such a
space to `ℝ^d` identifies some point with its image under the involution
(`ConnectedCover.exists_eq_of_connectedBelow`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/Connectivity.lean`. `TopologicalFLM/Connectivity.lean` adapts the sphere
connectivity argument of `AlgebraicTopology/Sphere/HomotopyGroup.lean` of TauCeti
(TauCetiProject/TauCeti @ d91980bd, Apache-2.0, copyright (c) 2026 the Tau Ceti contributors).
-/

noncomputable section
open Finset
namespace TopComb.ConnectedCover

open Set Topology Metric Examples TauCeti Hemispheres
open scoped Topology.Homotopy
variable {E : Type*} [TopologicalSpace E] {τ : C(E,E)}
/-- For positive d this is (d-1)-connectivity. -/
def ConnectedBelow (E : Type*) [TopologicalSpace E] (d : ℕ) : Prop :=
  PathConnectedSpace E ∧ ∀ n, 0 < n → n < d → ∀ x : E, Subsingleton (π_ n E x)

theorem sphere_connectivity (m : ℕ) : ConnectedBelow (Sphere (m+1)) (m+1) := by
  open Module Topology.RelCWComplex in
  let F := EuclideanSpace ℝ (Fin (m+2))
  have hF : Fintype.card (Fin (m+2)) = m+1+1 := Fintype.card_fin _
  let _ := sphereCWComplex hF
  have hA := skeletonLT_sphereCWComplex hF (k := m+1) (by simp) le_rfl
  have hp : spherePole hF ∈ (skeletonLT (sphere (0 : F) 1) (m+1) : Set F) :=
    hA ▸ mem_singleton _
  have : Subsingleton (skeletonLT (sphere (0 : F) 1) (m+1)) :=
    (hA ▸ subsingleton_singleton : Set.Subsingleton _).coe_sort
  have : PathConnectedSpace (sphere (0 : F) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega)
      0 zero_le_one
  refine ⟨this, fun n _ hn x => ?_⟩
  have hpole := (surjective_homotopyGroupMap_skeletonLT (N := Fin n) (by simpa using hn) rfl
    (skeletonLT (sphere (0 : F) 1) _).subset_complex ⟨_, hp⟩).subsingleton
  exact subsingleton_homotopyGroup_of_pathConnectedSpace hpole

theorem zero_sq (x : Sphere 0) : (x.val 0)^2 = 1 := by
  simpa using (EuclideanSpace.real_norm_sq_eq x.val).symm
local instance : Finite (Sphere 0) := by
  let f : Sphere 0 → Bool := fun x => decide (0 ≤ x.val 0)
  apply Finite.of_injective f
  intro x y h
  have hh : (0 ≤ x.val 0) ↔ (0 ≤ y.val 0) := by simpa [f] using h
  have hx := zero_sq x
  have hy := zero_sq y
  ext i
  have : i = 0 := Fin.eq_zero i
  subst i
  rcases sq_eq_one_iff.mp hx with h|h <;> rcases sq_eq_one_iff.mp hy with h'|h' <;> rw [h,h'] at hh ⊢ <;> norm_num at hh

theorem null {d n : ℕ} (h : ConnectedBelow E d) (hn : n < d) (g : C(Sphere n,E)) : g.Nullhomotopic := by
  by_cases hz : n = 0
  · subst n
    have := h.1
    let a := g (pole 0 false)
    let p := fun z => PathConnectedSpace.somePath (g z) a
    refine ⟨a,⟨?_⟩⟩
    exact { toFun := fun z => p z.2 z.1
            continuous_toFun := continuous_prod_of_discrete_right.mpr (fun z => (p z).continuous)
            map_zero_left := fun z => (p z).source
            map_one_left := fun z => (p z).target }
  have : NeZero n := ⟨hz⟩
  let y := g (sphereNorthPole n)
  let p : Ω^ (Fin n) E y := ⟨g.comp (cubeToSphere n),fun z hz => by simp [y,cubeToSphere_eq_sphereNorthPole_iff.2 hz]⟩
  have eq : GenLoop.toSphere p = g := by
    ext s; obtain ⟨z,rfl⟩ := cubeToSphere_surjective n s
    exact GenLoop.toSphere_cubeToSphere p z
  rw [← eq]
  exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).mp (@Subsingleton.elim _ (h.2 n (by omega) hn y) _ _)

theorem coindex_zero (ht : Function.Involutive τ) (a : E) : CoindexGE τ 0 := by
  let f := fun x : Sphere 0 => if 0 ≤ x.val 0 then a else τ a
  refine ⟨⟨f,continuous_of_discreteTopology⟩,fun x => ?_⟩
  change (if 0 ≤ -x.val 0 then a else τ a) = τ (f x)
  rcases sq_eq_one_iff.mp (zero_sq x) with h|h <;> norm_num [f,h,ht a]

theorem next {n : ℕ} (ht : Function.Involutive τ) (f : C(Sphere n,E))
    (hf : ∀ x, f (-x) = τ (f x)) (h : f.Nullhomotopic) : CoindexGE τ (n+1) := by
  obtain ⟨g,hg⟩ := f.nullhomotopic_iff_exists_extension_closedBall.mp h
  let i := Fin.last (n+1)
  let p : Sphere (n+1) → EuclideanSpace ℝ (Fin (n+1)) := fun x => truncate i x.val
  let t := fun x : Sphere (n+1) => x.val i
  have cp : Continuous p := (PiLp.continuous_toLp _ _).comp (continuous_pi fun j =>
    (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
  have ct : Continuous t := (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
  have sq (x) : ‖p x‖^2 + (t x)^2 = 1 := trunc_sq i false (fun j hj => ((Fin.le_last j).not_gt hj).elim)
  have mem (x) : p x ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr (by nlinarith [sq x,sq_nonneg (t x)])
  let u := fun x => g ⟨p x,mem x⟩
  have cu : Continuous u := g.continuous.comp (cp.subtype_mk mem)
  have tz (x) : t (-x) = -t x := rfl
  have eq (x) (hx : t x = 0) : u (-x) = τ (u x) := by
    let z : Sphere n := ⟨p x,mem_sphere_zero_iff_norm.mpr (by nlinarith [sq x,norm_nonneg (p x)])⟩
    exact (hg (-z)).trans ((hf z).trans (congrArg τ (hg z).symm))
  let v := fun x => if 0 ≤ t x then u x else τ (u (-x))
  have cv : Continuous v := continuous_if_le continuous_const ct cu.continuousOn
    (τ.continuous.comp (cu.comp continuous_neg)).continuousOn (fun x hx => by rw [eq x hx.symm,ht])
  refine ⟨⟨v,cv⟩,fun x => ?_⟩
  change v (-x) = τ (v x)
  rcases lt_trichotomy (t x) 0 with h|h|h
  · simp [v,tz,h.not_ge,h.le,ht (u (-x))]
  · simpa [v,tz,h] using eq x h
  · simp [v,tz,h.not_ge,h.le]

theorem coindex (ht : Function.Involutive τ) {d : ℕ} (h : ConnectedBelow E d) : CoindexGE τ d := by
  have := h.1
  suffices ∀ n ≤ d, CoindexGE τ n from this d le_rfl
  intro n hn
  induction n with
  | zero => exact coindex_zero ht (Classical.arbitrary E)
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    exact next ht f hf (null h hn f)

theorem sphere_coindex {d : ℕ} (s : C(Sphere d,Sphere d)) (hs : Function.Involutive s) : CoindexGE s d := by
  cases d with
  | zero => exact coindex_zero hs (pole 0 false)
  | succ n => exact coindex hs (sphere_connectivity n)

/-- **Borsuk–Ulam for connected spaces.** If `E` is connected below `d + 1` (that is,
`d`-connected) and `τ` is an involution, every map `E → ℝ^{d+1}` identifies some point with its
image under `τ`: `τ` has coindex at least `d + 1` (`coindex`), so `CoindexGE.exists_eq` applies.
The argument of §4 of arXiv:2210.11316. -/
theorem exists_eq_of_connectedBelow (hτ : Function.Involutive τ) {d : ℕ}
    (h : ConnectedBelow E (d + 1)) (f : C(E, EuclideanSpace ℝ (Fin (d + 1)))) :
    ∃ x, f x = f (τ x) :=
  ((coindex hτ h).exists_eq (f := fun x => (f x).ofLp) (by fun_prop)).imp fun _ h =>
    WithLp.ofLp_injective 2 h
end TopComb.ConnectedCover
