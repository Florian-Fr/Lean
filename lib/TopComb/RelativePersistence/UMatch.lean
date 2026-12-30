module

public import TopComb.Persistence.LeadingIndices

/-!
# U-match factorization

A linear map between coordinate spaces has a generalized matching matrix in a pair of
upper unitriangular bases. The construction uses column reduction. The source basis records
the operations on columns. For each pivot row, the target basis contains the corresponding
reduced column normalized at its pivot.
-/

@[expose] public section

noncomputable section

open Finsupp Set Submodule
open scoped Classical

namespace TopComb.RelativePersistence

variable {K ι κ P : Type*} [Field K] [LinearOrder P]
variable {p : ι → P} {q : κ → P}

/-- Each column is the corresponding coordinate vector plus a combination of earlier vectors. -/
def Unitriangular (p : ι → P) (L : (ι →₀ K) →ₗ[K] (ι →₀ K)) : Prop :=
  ∀ i, L (single i 1) - single i 1 ∈ supported K K {a | p a < p i}

namespace Unitriangular

variable {L : (ι →₀ K) →ₗ[K] (ι →₀ K)}

theorem diag (h : Unitriangular p L) (i : ι) : L (single i 1) i = 1 := by
  have := (mem_supported' K _).mp (h i) i (lt_irrefl _)
  simpa [sub_eq_zero] using this

theorem below (h : Unitriangular p L) {i a : ι} (ha : p i < p a) :
    L (single i 1) a = 0 := by
  have := (mem_supported' K _).mp (h i) a (not_lt.mpr ha.le)
  have hne : i ≠ a := fun e ↦ (ne_of_lt ha) (congrArg p e)
  simpa [hne] using this

/-- A unitriangular change of columns preserves every initial span. -/
theorem map_supported [Finite ι] (h : Unitriangular p L) {C : Set ι} (hC : IsInitial p C) :
    (supported K K C).map L = supported K K C := by
  apply le_antisymm
  · rw [supported_eq_span_single, map_span, span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    have hsub : {a | p a < p i} ⊆ C := fun a ha ↦ hC i hi a (le_of_lt ha)
    have hsum := add_mem (supported_mono hsub (h i)) (single_mem_supported K (1 : K) hi)
    rw [sub_add_cancel] at hsum
    rwa [← supported_eq_span_single]
  · have hcol (i : ι) : L (single i 1) - LinearMap.id (R := K) (single i 1) ∈
        segmentImage LinearMap.id {a | p a < p i} := by
      simpa [segmentImage] using h i
    have hs := segmentImage_le_span (R := fun i ↦ L (single i 1)) hcol hC
    rw [segmentImage, map_id] at hs
    rw [supported_eq_span_single, map_span, Set.image_image, ← supported_eq_span_single]
    exact hs

theorem bijective [Finite ι] (h : Unitriangular p L) : Function.Bijective L := by
  have hs := h.map_supported (C := univ) fun _ _ _ _ ↦ trivial
  rw [supported_univ, Submodule.map_top, LinearMap.range_eq_top] at hs
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

end Unitriangular

/-- A generalized matching matrix has at most one nonzero entry per row and per column. -/
structure Matching (M : (κ →₀ K) →ₗ[K] (ι →₀ K)) : Prop where
  row {i : ι} {j j' : κ} : M (single j 1) i ≠ 0 → M (single j' 1) i ≠ 0 → j = j'
  col {j : κ} {i i' : ι} : M (single j 1) i ≠ 0 → M (single j 1) i' ≠ 0 → i = i'

/-- Definition 1 of arXiv:2602.03163. The orders of the rows and columns are specified by
the position functions `p` and `q`. The factors act on finitely supported coordinate vectors. -/
structure UMatch (p : ι → P) (q : κ → P) (D : (κ →₀ K) →ₗ[K] (ι →₀ K)) where
  /-- The target change of basis. -/
  T : (ι →₀ K) ≃ₗ[K] (ι →₀ K)
  /-- The source change of basis. -/
  S : (κ →₀ K) ≃ₗ[K] (κ →₀ K)
  /-- The matrix of the map in the two bases. -/
  M : (κ →₀ K) →ₗ[K] (ι →₀ K)
  target : Unitriangular p T.toLinearMap
  source : Unitriangular q S.toLinearMap
  matching : Matching M
  factor (x : κ →₀ K) : T (M x) = D (S x)

private theorem lift_columns [Finite κ] {D : (κ →₀ K) →ₗ[K] (ι →₀ K)}
    {R : κ → ι →₀ K}
    (hR : ∀ j, R j - D (single j 1) ∈ segmentImage D {a | q a < q j}) :
    ∃ S : (κ →₀ K) ≃ₗ[K] (κ →₀ K), Unitriangular q S.toLinearMap ∧
      ∀ j, D (S (single j 1)) = R j := by
  choose v hv hvD using fun j ↦ (Submodule.mem_map.mp (hR j))
  let L := linearCombination K (fun j ↦ v j + single j 1)
  have hL : Unitriangular q L := by
    intro j
    simpa [L] using hv j
  refine ⟨LinearEquiv.ofBijective L hL.bijective, hL, fun j ↦ ?_⟩
  change D (L (single j 1)) = R j
  simp [L, hvD]

private theorem normalize_pivots [Finite ι] (hp : Function.Injective p) {R : κ → ι →₀ K}
    (hred : ∀ i j j', IsTop p (R j) i → IsTop p (R j') i → j = j') :
    ∃ T : (ι →₀ K) ≃ₗ[K] (ι →₀ K), Unitriangular p T.toLinearMap ∧
      ∀ i j, IsTop p (R j) i → T (single i (R j i)) = R j := by
  have hex (i : ι) : ∃ v : ι →₀ K, v - single i 1 ∈ supported K K {a | p a < p i} ∧
      ∀ j, IsTop p (R j) i → R j i • v = R j := by
    by_cases hi : ∃ j, IsTop p (R j) i
    · obtain ⟨j, hj⟩ := hi
      refine ⟨(R j i)⁻¹ • R j, (mem_supported' K _).mpr ?_, ?_⟩
      · intro a ha
        rcases (le_of_not_gt ha).eq_or_lt with he | hl
        · obtain rfl := hp he
          simp [inv_mul_cancel₀ hj.1]
        · have hne : i ≠ a := fun e ↦ (ne_of_lt hl) (congrArg p e)
          simp [hj.2 a hl, hne]
      · intro j' hj'
        obtain rfl := hred i j j' hj hj'
        exact smul_inv_smul₀ hj.1 _
    · exact ⟨single i 1, by simp, fun j hj ↦ (hi ⟨j, hj⟩).elim⟩
  choose v hv hvR using hex
  let L := linearCombination K v
  have hL : Unitriangular p L := by
    intro i
    simpa [L] using hv i
  refine ⟨LinearEquiv.ofBijective L hL.bijective, hL, fun i j h ↦ ?_⟩
  change L (single i (R j i)) = R j
  rw [show L = linearCombination K v from rfl, linearCombination_single]
  exact hvR i j h

/-- Existence in Section 4 of arXiv:2602.03163, with the nonzero entries of the matching
matrix at exactly the pivot pairs. The number of rows and columns can be arbitrary. -/
theorem exists_umatch [Finite ι] [Finite κ] (D : (κ →₀ K) →ₗ[K] (ι →₀ K))
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ U : UMatch p q D, ∀ i j, U.M (single j 1) i ≠ 0 ↔ IsPaired D p q i j := by
  obtain ⟨R, hR, hred⟩ := exists_reduced (D := D) hp hq
  obtain ⟨S, hS, hSR⟩ := lift_columns hR
  obtain ⟨T, hT, hTR⟩ := normalize_pivots hp hred
  let M := T.symm.toLinearMap ∘ₗ D ∘ₗ S.toLinearMap
  have hfac (x : κ →₀ K) : T (M x) = D (S x) := T.apply_symm_apply _
  have hm (i : ι) (j : κ) : M (single j 1) i ≠ 0 ↔ IsTop p (R j) i := by
    have he (a : ι) (ha : IsTop p (R j) a) : M (single j 1) = single a (R j a) := by
      apply T.injective
      rw [hfac, hSR, hTR a j ha]
    constructor
    · intro h
      have hne : R j ≠ 0 := by
        intro h0
        have hz : M (single j 1) = 0 := by
          apply T.injective
          rw [hfac, hSR, h0, map_zero]
        exact h (by rw [hz]; rfl)
      obtain ⟨a, ha⟩ := exists_isTop (p := p) hne
      by_cases hai : a = i
      · exact hai ▸ ha
      · exact (h (by simp [he a ha, hai])).elim
    · intro h
      simpa [he i h] using h.1
  have hM : Matching M :=
    ⟨fun {i j j'} hj hj' ↦ hred i j j' ((hm i j).mp hj) ((hm i j').mp hj'),
      fun {j i i'} hi hi' ↦ ((hm i j).mp hi).unique hp ((hm i' j).mp hi')⟩
  exact ⟨⟨T, S, M, hT, hS, hM, hfac⟩, fun i j ↦
    (hm i j).trans (isPaired_iff_of_reduced hp hq hR hred).symm⟩

end TopComb.RelativePersistence
