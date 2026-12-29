module

public import TauCeti.Topology.CWComplex.Classical.RadialNeighborhood
public import TauCeti.Topology.CWComplex.Classical.OpenCells
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Path

@[expose] public section

/-!
# Categorical neighborhoods of differences of skeleta

Each layer is a topological sum of open balls. Pull back the layer by
the radial retraction of a neighborhood of the corresponding skeleton.
-/

noncomputable section

universe u

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap
open scoped unitInterval

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X]

/-- Maps from a disjoint union of contractible spaces to a path-connected space
are nullhomotopic at any chosen point. -/
lemma categorical_sum [PathConnectedSpace X] {ι Y : Type*} [TopologicalSpace Y]
    [ContractibleSpace Y] (f : C((Σ _ : ι, Y), X)) (e : X) :
    f.Homotopic (const _ e) := by
  have ex (i : ι) : (f.comp (sigmaMk (X := fun _ : ι => Y) i)).Homotopic (const Y e) := by
    obtain ⟨a, h⟩ := (id_nullhomotopic Y).comp_right (f.comp (sigmaMk (X := fun _ : ι => Y) i))
    exact h.trans (homotopic_const_iff.mpr (PathConnectedSpace.joined a e))
  let H (i : ι) := (ex i).some
  let F (z : Σ _ : ι, Y) : C(I, X) := ((H z.1).evalAt z.2).toContinuousMap
  have c : Continuous F := by
    refine continuous_sigma_iff.mpr fun i => ?_
    exact continuous_of_continuous_uncurry _ ((H i).continuous.comp continuous_swap)
  refine ⟨{
    toFun q := F q.2 q.1
    continuous_toFun := (c.comp continuous_snd).eval continuous_fst
    map_zero_left z := (H z.1).apply_zero z.2
    map_one_left z := (H z.1).apply_one z.2 }⟩

variable [T2Space X] [CWComplex (univ : Set X)]

/-- The cells of dimension strictly less than the index. -/
def layers (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (n : ℕ) : Set X := (skeletonLT (univ : Set X) n : Set X)

/-- The inclusion of the open cells of one dimension contracts in the ambient space. -/
lemma categorical_cells [ConnectedSpace X] (n : ℕ) (e : X) :
    ((ContinuousMap.id X).restrict (layers X (n + 1) \ layers X n)).Homotopic (const _ e) := by
  unfold layers
  rw [TauCeti.skeletonLT_succ_diff_skeletonLT]
  let a := TauCeti.iUnionOpenCellHomeomorph (C := (univ : Set X)) n
  let b := ((ContinuousMap.id X).restrict _).comp (⟨a, a.continuous⟩ : C(_, _))
  have : ContractibleSpace (Metric.ball (0 : Fin n → ℝ) 1) :=
    Metric.contractibleSpace_ball zero_lt_one
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have h := (categorical_sum b e).comp (Homotopic.refl (⟨a.symm, a.symm.continuous⟩ : C(_, _)))
  have eq : b.comp (⟨a.symm, a.symm.continuous⟩ : C(_, _)) =
      (ContinuousMap.id X).restrict (⋃ i : cell (univ : Set X) n, openCell n i) := by
    ext z
    change (a (a.symm z) : X) = z.1
    rw [a.apply_symm_apply]
  rw [eq] at h
  exact h

/-- A categorical neighborhood of the difference of consecutive skeleta. -/
lemma layer_neighborhood [ConnectedSpace X] (n : ℕ) (e : X) :
    ∃ V : Set X, IsOpen V ∧ layers X (n + 1) \ layers X n ⊆ V ∧
      ((ContinuousMap.id X).restrict V).Homotopic (const V e) := by
  let A := skeletonLT (univ : Set X) (↑(n + 1 : ℕ))
  let r : C(A.radialNeighborhood, X) :=
    ⟨fun x => A.radialNeighborhoodRetraction x, continuous_subtype_val.comp
      A.radialNeighborhoodRetraction.continuous⟩
  let W := r ⁻¹' (layers X n)ᶜ
  let V := Subtype.val '' W
  have closed : IsClosed (layers X n) := (skeletonLT (univ : Set X) n).closed'
  have op : IsOpen V := (A.isOpen_radialNeighborhood isOpen_univ).isOpenMap_subtype_val W
    (closed.isOpen_compl.preimage r.continuous)
  have sub : layers X (n + 1) \ layers X n ⊆ V := by
    rintro x ⟨m, k⟩
    refine ⟨⟨x, A.subset_radialNeighborhood m⟩, ?_, rfl⟩
    let z : A := ⟨x, m⟩
    change (A.radialNeighborhoodRetraction (Set.inclusion A.subset_radialNeighborhood z) : X) ∉
      layers X n
    rw [A.radialNeighborhoodRetraction_inclusion]
    exact k
  have vs : V ⊆ A.radialNeighborhood := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let j := ContinuousMap.inclusion vs
  have inn (x : V) : r (j x) ∈ layers X (n + 1) \ layers X n := by
    refine ⟨(A.radialNeighborhoodRetraction _).2, ?_⟩
    rcases x with ⟨_, ⟨y, m, rfl⟩⟩
    exact m
  let g : C(V, ↥(layers X (n + 1) \ layers X n)) := ⟨fun x => ⟨_, inn x⟩, by fun_prop⟩
  refine ⟨V, op, sub, Homotopic.trans ?_ ((categorical_cells n e).comp (Homotopic.refl g))⟩
  let i : C(A.radialNeighborhood, X) := ⟨Subtype.val, continuous_subtype_val⟩
  exact (Homotopic.refl i).comp
    (Homotopic.comp ⟨A.radialNeighborhoodDeformation.toHomotopy⟩ (Homotopic.refl j))

end TopComb.HSpaceComplexity
