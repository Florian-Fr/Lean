module

public import TopComb.Convex.TverbergPartitions
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Limiting Tverberg partitions

The perturbation step of Theorem 2 in arXiv:2604.18485 uses compact
weights on each part. For any prescribed partition, the configurations
realizing it form the projection of a closed set with compact second
factor. Finiteness then allows all absent partitions to stay absent
simultaneously when the points are moved sufficiently little.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset Filter Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem weights (p : ι → E) (A : Finset ι) {z : E} :
    z ∈ convexHull ℝ (p '' (A : Set ι)) ↔
      ∃ w : Convexity.StdSimplex ℝ A, ∑ i : A, w.weights i • p i = z := by
  classical
  constructor
  · rw [Set.image_eq_range,convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,hw,h,rfl⟩
    refine ⟨⟨Finsupp.equivFunOnFinite.symm (fun i => if i ∈ s then w i else 0),?_,?_⟩,?_⟩
    · intro i
      by_cases hi : i ∈ s
      · simpa [hi] using hw i hi
      simp [hi]
    · simpa [Finsupp.sum_fintype, -Finset.univ_eq_attach] using h
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ h]
      simp [ite_smul, -Finset.univ_eq_attach]
  · rintro ⟨w,rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => w.weights_nonneg i) w.total_of_fintype
      (fun i _ => subset_convexHull ℝ _ ⟨i,i.property,rfl⟩)

/-- Closedness of the common-intersection condition in the limit argument
of Theorem 2 of arXiv:2604.18485. -/
theorem closed (P : Finpartition (univ : Finset ι)) (r : ℕ) :
    IsClosed {p : ι → E | P ∈ tverbergPartitions p r} := by
  classical
  by_cases hP : #P.parts = r
  swap
  · simp [tverbergPartitions,hP]
  let W := (s : P.parts) → Convexity.StdSimplex ℝ s.val
  let f (s : P.parts) (X : (ι → E) × W) :=
    ∑ i : s.val, (X.2 s).weights i • X.1 i
  have hc (s : P.parts) : Continuous (f s) := by
    unfold f
    apply continuous_finsetSum
    intro i _
    exact ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
      ((continuous_apply s).comp continuous_snd)).smul
      ((continuous_apply (i : ι)).comp continuous_fst)
  let S := ⋂ s : P.parts, ⋂ t : P.parts, {X | f s X = f t X}
  have he : {p : ι → E | P ∈ tverbergPartitions p r} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨_,z,hz⟩
      choose w hw using fun s : P.parts =>
        (weights p s.val).mp (Set.mem_iInter₂.mp hz s.val s.property)
      exact ⟨(p,w),Set.mem_iInter₂.mpr fun s t => (hw s).trans (hw t).symm,rfl⟩
    · rintro ⟨⟨p,w⟩,hx,rfl⟩
      refine ⟨hP,?_⟩
      rcases isEmpty_or_nonempty ↥P.parts with he|hs
      · exact ⟨0,Set.mem_iInter₂.mpr fun t ht => isEmptyElim (⟨t,ht⟩ : P.parts)⟩
      obtain ⟨s⟩ := hs
      exact ⟨f s (p,w), Set.mem_iInter₂.mpr fun t ht =>
        (weights p t).mpr ⟨w ⟨t,ht⟩,Set.mem_iInter₂.mp hx ⟨t,ht⟩ s⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _
    (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq (hc s) (hc t))

/-- The approximation step in the proof of Theorem 2 of arXiv:2604.18485. -/
theorem eventually_subset (p : ι → E) (r : ℕ) :
    ∀ᶠ q in 𝓝 p, tverbergPartitions q r ⊆ tverbergPartitions p r := by
  classical
  simp only [Set.subset_def]
  apply eventually_all.mpr
  intro P
  by_cases h : P ∈ tverbergPartitions p r
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [(closed P r).isOpen_compl.mem_nhds h] with q hq
  exact fun he => (hq he).elim

end TopComb.PlanarSierksma
