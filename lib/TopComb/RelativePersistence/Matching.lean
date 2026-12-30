module

public import TopComb.RelativePersistence.UMatch

/-!
# Bases from U-match

The pivot relation gives the image and inverse image of each coordinate flag in the target
and source bases. The results include compatibility with two flags, the bases of the image
and kernel, and disjointness of pivot rows and columns for a square-zero endomorphism.
-/

@[expose] public section

noncomputable section

open Finsupp Set Submodule
open scoped Classical

namespace TopComb.RelativePersistence

variable {K ι κ P : Type*} [Field K] [LinearOrder P]
variable {p : ι → P} {q : κ → P}

namespace Matching

variable {M : (κ →₀ K) →ₗ[K] (ι →₀ K)} (hM : Matching M)

include hM

theorem single_eq {i : ι} {j : κ} (h : M (single j 1) i ≠ 0) :
    M (single j 1) = single i (M (single j 1) i) := by
  ext a
  by_cases ha : i = a
  · simp [ha]
  · have hz : M (single j 1) a = 0 := by
      by_contra hn
      exact ha (hM.col h hn)
    simp [hz, ha]

theorem apply_eq {i : ι} {j : κ} (h : M (single j 1) i ≠ 0) (x : κ →₀ K) :
    M x i = M (single j 1) i * x j := by
  have he : (lapply i ∘ₗ M) = M (single j 1) i • lapply j := by
    apply Finsupp.basisSingleOne.ext
    intro a
    rw [coe_basisSingleOne]
    by_cases ha : a = j
    · simp [ha]
    · have hz : M (single a 1) i = 0 := by
        by_contra hn
        exact ha (hM.row hn h)
      simp [hz, ha]
  exact LinearMap.congr_fun he x

theorem map_supported (C : Set κ) :
    (supported K K C).map M = supported K K {i | ∃ j ∈ C, M (single j 1) i ≠ 0} := by
  apply le_antisymm
  · rw [supported_eq_span_single, map_span, span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact (mem_supported K _).mpr fun i hi ↦ ⟨j, hj, mem_support_iff.mp hi⟩
  · rw [supported_eq_span_single, span_le]
    rintro _ ⟨i, ⟨j, hj, hn⟩, rfl⟩
    refine ⟨_, smul_mem _ (M (single j 1) i)⁻¹ (single_mem_supported K 1 hj), ?_⟩
    rw [map_smul, hM.single_eq hn, single_eq_same, smul_single, smul_eq_mul, inv_mul_cancel₀ hn]

theorem comap_supported (C : Set ι) :
    (supported K K C).comap M = supported K K {j | ∀ i, M (single j 1) i ≠ 0 → i ∈ C} := by
  apply le_antisymm
  · intro x hx
    refine (mem_supported K _).mpr fun j hj i hi ↦ ?_
    apply (mem_supported K (M x)).mp hx
    rw [Finset.mem_coe, mem_support_iff, hM.apply_eq hi]
    exact mul_ne_zero hi (mem_support_iff.mp hj)
  · rw [← map_le_iff_le_comap, hM.map_supported]
    exact supported_mono fun i ⟨_, hj, hi⟩ ↦ hj i hi

end Matching

/-- The span of the columns in a subset of a basis specified by a linear equivalence. -/
def columns {V : Type*} [AddCommGroup V] [Module K V] (A : (ι →₀ K) ≃ₗ[K] V) (C : Set ι) :
    Submodule K V := (supported K K C).map A.toLinearMap

section Columns

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem columns_eq_span (A : (ι →₀ K) ≃ₗ[K] V) (C : Set ι) :
    columns A C = span K ((fun i ↦ A (single i 1)) '' C) := by
  rw [columns, supported_eq_span_single, map_span, Set.image_image]
  rfl

/-- Equality with a column span supplies a basis of the subspace, with the stated columns. -/
theorem basis_of_columns {W : Submodule K V} {A : (ι →₀ K) ≃ₗ[K] V} {C : Set ι}
    (h : W = columns A C) :
    ∃ b : Module.Basis C K W, ∀ i : C, (b i).val = A (single i.val 1) := by
  have hl : LinearIndependent K (fun i : C ↦ A (single i.val 1)) := by
    have h' := (Finsupp.basisSingleOne.map A).linearIndependent.comp
      (fun i : C ↦ i.val) Subtype.val_injective
    simpa [Function.comp_def, Module.Basis.map_apply, coe_basisSingleOne] using h'
  rw [h, columns_eq_span, Set.image_eq_range]
  exact ⟨Module.Basis.span hl, fun i ↦ Module.Basis.coe_span_apply hl i⟩

theorem mem_columns (A : (ι →₀ K) ≃ₗ[K] V) (C : Set ι) (i : ι) :
    A (single i 1) ∈ columns A C ↔ i ∈ C := by
  rw [columns, mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact ⟨fun h ↦ (mem_supported K _).mp h (mem_support_iff.mpr (by simp)),
    fun h ↦ single_mem_supported K 1 h⟩

theorem columns_trans [Finite ι] (A : (ι →₀ K) ≃ₗ[K] V) {E : (ι →₀ K) ≃ₗ[K] (ι →₀ K)}
    (hE : Unitriangular p E.toLinearMap) {C : Set ι} (hC : IsInitial p C) :
    columns (E.trans A) C = columns A C := by
  rw [columns, LinearEquiv.coe_trans, map_comp, hE.map_supported hC]
  rfl

end Columns

namespace UMatch

variable {D : (κ →₀ K) →ₗ[K] (ι →₀ K)} (U : UMatch p q D)

/-- The relation of nonzero entries of the matching matrix. -/
def pivot (i : ι) (j : κ) : Prop := U.M (single j 1) i ≠ 0

theorem factor_eq : U.T.toLinearMap ∘ₗ U.M = D ∘ₗ U.S.toLinearMap :=
  LinearMap.ext U.factor

/-- Image of an initial span in the target basis. -/
theorem image [Finite κ] {C : Set κ} (hC : IsInitial q C) :
    (supported K K C).map D = columns U.T {i | ∃ j ∈ C, U.pivot i j} := by
  rw [← U.source.map_supported hC, ← map_comp, ← U.factor_eq, map_comp,
    U.matching.map_supported]
  rfl

/-- Inverse image of an initial span in the source basis. -/
theorem preimage [Finite ι] {C : Set ι} (hC : IsInitial p C) :
    (supported K K C).comap D = columns U.S {j | ∀ i, U.pivot i j → i ∈ C} := by
  have ht : (supported K K C).comap U.T.toLinearMap = supported K K C := by
    conv_lhs => rw [← U.target.map_supported hC]
    exact comap_map_eq_of_injective U.T.injective _
  conv_lhs => rw [← map_comap_eq_of_surjective U.S.surjective ((supported K K C).comap D),
    ← comap_comp, ← U.factor_eq,
    comap_comp, ht, U.matching.comap_supported]
  rfl

/-- Lemma 3(b) of arXiv:2602.03163. The pivot rows select a basis of the image. -/
theorem range_eq [Finite κ] :
    LinearMap.range D = columns U.T {i | ∃ j, U.pivot i j} := by
  simpa using U.image (C := univ) fun _ _ _ _ ↦ trivial

/-- Lemma 3(c) of arXiv:2602.03163. The zero columns select a basis of the kernel. -/
theorem ker_eq [Finite ι] :
    LinearMap.ker D = columns U.S {j | ∀ i, ¬U.pivot i j} := by
  simpa using U.preimage (C := ∅) fun _ h ↦ h.elim

/-- Lemma 3(a) of arXiv:2602.03163. For a square-zero map with the same order on the
source and the target, a pivot row cannot be a pivot column. -/
theorem disjoint [Finite ι] {D : (ι →₀ K) →ₗ[K] (ι →₀ K)} (U : UMatch p p D)
    (hD : ∀ x, D (D x) = 0) {i j : ι} (hij : U.pivot i j) (a : ι) : ¬U.pivot a i := by
  have hi : U.T (single i 1) ∈ LinearMap.range D := by
    rw [U.range_eq, mem_columns]
    exact ⟨j, hij⟩
  have hk : U.T (single i 1) ∈ LinearMap.ker D := by
    obtain ⟨x, hx⟩ := hi
    rw [← hx, LinearMap.mem_ker]
    exact hD x
  rw [U.ker_eq, columns, mem_map_equiv] at hk
  have hx : U.T (single i 1) - U.S (single i 1) ∈
      supported K K {b | p b < p i} := by
    simpa using sub_mem (U.target i) (U.source i)
  rw [← U.source.map_supported (isInitial_setOf_lt (q := p) i), mem_map_equiv,
    map_sub, LinearEquiv.symm_apply_apply] at hx
  have hn := (mem_supported' K _).mp hx i (lt_irrefl _)
  have h1 : U.S.symm (U.T (single i 1)) i = 1 := by simpa [sub_eq_zero] using hn
  exact (mem_supported K _).mp hk (mem_support_iff.mpr (by rw [h1]; exact one_ne_zero)) a

/-- Lemma 2 of arXiv:2602.03163. The columns of `A T` contain bases for all initial
spans of `A` and of `B`. The latter may be rectangular and have dependent columns. -/
theorem compatible [Finite ι] [Finite κ] {V : Type*} [AddCommGroup V] [Module K V]
    (A : (ι →₀ K) ≃ₗ[K] V) (B : (κ →₀ K) →ₗ[K] V)
    (U : UMatch p q (A.symm.toLinearMap ∘ₗ B)) {C : Set ι} {E : Set κ}
    (hC : IsInitial p C) (hE : IsInitial q E) :
    columns A C = columns (U.T.trans A) C ∧
    (supported K K E).map B = columns (U.T.trans A) {i | ∃ j ∈ E, U.pivot i j} := by
  refine ⟨(columns_trans A U.target hC).symm, ?_⟩
  have he : A.toLinearMap ∘ₗ (A.symm.toLinearMap ∘ₗ B) = B := by
    ext x
    simp
  conv_lhs => rw [← he, map_comp, U.image hE]
  rw [columns, columns, LinearEquiv.coe_trans, map_comp]

/-- A matching for an injective endomorphism in finite dimension is a permutation up to
nonzero scalars. This is the permutation in Algorithm 4 of arXiv:2602.03163. -/
theorem exists_perm [Finite ι] {D : (ι →₀ K) →ₗ[K] (ι →₀ K)} {q : ι → P}
    (U : UMatch p q D) (hD : Function.Injective D) :
    ∃! e : Equiv.Perm ι, ∀ j, U.pivot (e j) j := by
  have hex (j : ι) : ∃ i, U.pivot i j := by
    by_contra h
    have hz : U.M (single j 1) = 0 := by
      ext i
      exact not_ne_iff.mp fun hi ↦ h ⟨i, hi⟩
    have hs : single j (1 : K) = 0 := by
      apply U.S.injective
      apply hD
      rw [← U.factor, hz, map_zero, map_zero, map_zero]
    exact (single_ne_zero.mpr one_ne_zero) hs
  choose e he using hex
  have hinj : Function.Injective e := by
    intro j k hjk
    exact U.matching.row (he j) (by rw [hjk]; exact he k)
  refine ⟨Equiv.ofBijective e ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, he, ?_⟩
  intro e' he'
  exact Equiv.ext fun j ↦ U.matching.col (he' j) (he j)

end UMatch

end TopComb.RelativePersistence
