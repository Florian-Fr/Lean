module

public import TopComb.SpectralSequence.CellHomology
public import TopComb.SpectralSequence.CellRanks

/-!
# Chapter 16, Section 1: filtrations

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 16.1, pp. 275–276.

Cochain complexes are complexes `K` of modules over a ring `R` with degrees in `ℤ`. A filtration is
a `TopComb.CochainFiltration K`: submodules `F.sub j i` of `Kⁱ` for all `j ∈ ℤ`, decreasing in `j`
and preserved by the differential. The filtration `𝒞 = 𝒞₀ ⊇ 𝒞₁ ⊇ ⋯ ⊇ 𝒞ₜ` of the book is the case
`F.IsFiniteBetween 0 t`: here `𝒞ⱼ = 𝒞` for `j ≤ 0` and `𝒞ⱼ = 0` for `j > t`. The book sets
`𝒞₋₁ = 0`; the formulas (16.3), (16.6) and (16.7) use `𝒞ⱼ = 𝒞` for negative `j`.

Cell complexes are simplicial sets `X`; the cells are the nondegenerate simplices, and the geometric
realization is a CW complex with these cells. Triangulated spaces and nerves of acyclic categories
are of this form. The complex `C*(X, A)` of the functions on the cells that take the value `0` on
all cells of `A` is `TopComb.cellCochains`. Subcomplexes are the subcomplexes of simplicial sets.
-/

@[expose] public section

open TopComb TopComb.CochainFiltration CategoryTheory Module Simplicial Opposite

namespace CombinatorialAlgebraicTopology

universe u v w

/-! ### Filtrations of cochain complexes -/

section Cochains

variable {R : Type*} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ}

/-- **Definition 16.1** (p. 275). A finite filtration of a cochain complex is a nested sequence
`𝒞 = 𝒞₀ ⊇ 𝒞₁ ⊇ ⋯ ⊇ 𝒞ₜ` of subcomplexes. Such sequences, given by submodules `C j i` of `Kⁱ` for
`0 ≤ j ≤ t`, correspond to the filtrations `F` with `F.IsFiniteBetween 0 t`. -/
theorem definition_16_1 (t : ℕ) (C : ℕ → ∀ i : ℤ, Submodule R (K.X i)) (h₀ : ∀ i, C 0 i = ⊤)
    (anti : ∀ j < t, ∀ i, C (j + 1) i ≤ C j i)
    (d_mem : ∀ j ≤ t, ∀ i m, ∀ x ∈ C j i, K.d i m x ∈ C j m) :
    ∃! F : CochainFiltration K, F.IsFiniteBetween 0 t ∧ ∀ j ≤ t, ∀ i, F.sub j i = C j i := by
  have anti' : ∀ j k : ℕ, j ≤ k → k ≤ t → ∀ i, C k i ≤ C j i := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ _ ↦ le_rfl
    | succ k _ ih => exact fun hk i ↦ (anti k (by lia) i).trans (ih (by lia) i)
  let S : ℤ → ∀ i, Submodule R (K.X i) := fun j i ↦ if j ≤ t then C j.toNat i else ⊥
  have hS (j : ℤ) (hj : j ≤ t) (i : ℤ) : S j i = C j.toNat i := ite_eq_left hj
  have hS' (j : ℤ) (hj : ¬ j ≤ t) (i : ℤ) : S j i = ⊥ := ite_eq_right hj
  refine ⟨⟨S, fun {p q} hpq i ↦ ?_, fun p i m x hx ↦ ?_⟩,
    ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun j hj i ↦ ?_⟩,
    fun G hG ↦ CochainFiltration.ext (funext fun j ↦ funext fun i ↦ ?_)⟩
  · by_cases hq : q ≤ t
    · rw [hS q hq, hS p (hpq.trans hq)]
      exact anti' _ _ (by lia) (by lia) i
    · rw [hS' q hq]
      exact bot_le
  · by_cases hp : p ≤ t
    · rw [hS p hp] at hx ⊢
      exact d_mem _ (by lia) i m x hx
    · rw [hS' p hp, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _
  · exact (hS 0 (by lia) i).trans (h₀ i)
  · exact hS' _ (by lia) i
  · exact hS j (by lia) i
  · change G.sub j i = S j i
    by_cases hj : j ≤ t
    · rw [hS j hj]
      rcases le_or_gt 0 j with h | h
      · lift j to ℕ using h
        exact hG.2 j (by lia) i
      · rw [hG.1.eq_top h.le, Int.toNat_of_nonpos h.le, h₀]
    · rw [hS' j hj, hG.1.eq_bot (by lia)]

/-- The convention of p. 275 for the other indices: for a filtration `𝒞 = 𝒞₀ ⊇ ⋯ ⊇ 𝒞ₜ` one sets
`𝒞ⱼ = 0` for `j > t`, and `𝒞ⱼ = 𝒞` for `j < 0`. -/
theorem definition_16_1_convention {F : CochainFiltration K} {t : ℤ} (h : F.IsFiniteBetween 0 t)
    (j i : ℤ) : (j ≤ 0 → F.sub j i = ⊤) ∧ (t < j → F.sub j i = ⊥) :=
  ⟨fun hj ↦ h.eq_top hj i, fun hj ↦ h.eq_bot hj i⟩

open Classical in
variable (K) in
/-- **The standard skeleton filtration** (p. 276): `Cⁱⱼ = Cⁱ` for `i ≥ j` and `Cⁱⱼ = 0` for
`i < j`. -/
noncomputable def skeletonFiltration : CochainFiltration K where
  sub j i := if j ≤ i then ⊤ else ⊥
  anti {p q} h i := by
    split_ifs
    · exact le_rfl
    · lia
    · exact bot_le
    · exact le_rfl
  d_mem p i m x hx := by
    by_cases h : i + 1 = m
    · by_cases hi : p ≤ i
      · rw [ite_eq_left (show p ≤ m by lia)]
        trivial
      · rw [ite_eq_right hi, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact zero_mem _
    · rw [K.shape i m h]
      exact zero_mem _

theorem skeletonFiltration_sub_of_le {j i : ℤ} (h : j ≤ i) :
    (skeletonFiltration K).sub j i = ⊤ := ite_eq_left h

theorem skeletonFiltration_sub_of_lt {j i : ℤ} (h : i < j) :
    (skeletonFiltration K).sub j i = ⊥ := ite_eq_right (not_le.2 h)

/-- The skeleton filtration of a bounded complex (p. 276): if `Cⁱ = 0` for `i < 0` and for `i > t`,
then it is a finite filtration `𝒞 = 𝒞₀ ⊇ ⋯ ⊇ 𝒞ₜ`. -/
theorem skeletonFiltration_isFinite {t : ℤ}
    (h : ∀ i, i < 0 ∨ t < i → Subsingleton (K.X i)) :
    (skeletonFiltration K).IsFiniteBetween 0 t := by
  constructor <;> intro i
  · rcases le_or_gt 0 i with hi | hi
    · exact skeletonFiltration_sub_of_le hi
    · have := h i (Or.inl hi)
      exact Subsingleton.elim _ _
  · rcases le_or_gt i t with hi | hi
    · exact skeletonFiltration_sub_of_lt (by lia)
    · have := h i (Or.inr hi)
      exact Subsingleton.elim _ _

/-- The remark on the skeleton filtration (p. 276): its spectral sequence contains no more than the
complex. The entries `E_n^{p,q}` with `q ≠ 0` are zero, and `E₀^{p,0} ≅ Cᵖ`. -/
theorem skeletonFiltration_page (p : ℤ) :
    (∀ n, ∀ hn : 0 ≤ n, ∀ q ≠ 0,
      Subsingleton (((skeletonFiltration K).spectralSequence.page n hn).X (p, q))) ∧
    Nonempty (((skeletonFiltration K).spectralSequence.page 0).X (p, 0) ≃ₗ[R] K.X p) := by
  refine ⟨fun n hn q hq ↦ (skeletonFiltration K).subsingleton_page ?_ n hn q rfl, ⟨?_⟩⟩
  · rcases lt_or_gt_of_ne hq with hq | hq
    · rw [skeletonFiltration_sub_of_lt (show p + q < p by lia)]
      exact bot_le
    · rw [skeletonFiltration_sub_of_le (show p + 1 ≤ p + q by lia)]
      exact le_top
  · have h : ((skeletonFiltration K).sub (p + 1) p).submoduleOf
        ((skeletonFiltration K).sub p p) = ⊥ := by
      rw [skeletonFiltration_sub_of_lt (show p < p + 1 by lia)]
      exact Submodule.ker_subtype _
    exact ((skeletonFiltration K).zerothPageEquiv (add_zero p)).symm ≪≫ₗ
      Submodule.quotEquivOfEqBot _ h ≪≫ₗ
        LinearEquiv.ofTop _ (skeletonFiltration_sub_of_le le_rfl)

end Cochains

/-! ### Cell filtrations -/

section Cells

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] {X Y : SSet.{u}}

/-- The complex `C*(X, A)` (p. 276): its elements of degree `n` are the functions on the
`n`-simplices of `X` that are zero on the degenerate simplices, that is, functions on the `n`-cells,
and that take the value `0` on all cells of `A`. The coboundary is the alternating sum over the
faces. -/
theorem relative_cochains (A : X.Subcomplex) (n : ℕ) :
    (∀ φ : X _⦋n⦌ → M, φ ∈ cellFunctions R M X A n ↔
      (∀ σ ∈ X.degenerate n, φ σ = 0) ∧ ∀ σ ∈ A.obj (op ⦋n⦌), φ σ = 0) ∧
    ∀ (φ : cellFunctions R M X A n) (σ : X _⦋n + 1⦌),
      ((cellCochains R M X A).d n (n + 1) φ : cellFunctions R M X A (n + 1)).1 σ =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ.1 (X.δ i σ) :=
  ⟨fun _ ↦ Iff.rfl, cellCochains_d_apply R n⟩

/-- **The filtration of a cell filtration** (p. 276). Subcomplexes `X = Xₜ ⊇ Xₜ₋₁ ⊇ ⋯ ⊇ X₀`, with
`X₋₁ = ∅`, give the nested subcomplexes `𝒞ⱼ = C*(X, Xⱼ₋₁)`, `j = 0, …, t + 1`, of `C*(X)`: a cochain
lies in `𝒞ⱼ` if and only if it takes the value `0` on all cells of `Xⱼ₋₁`. This is a finite
filtration `C*(X) = 𝒞₀ ⊇ ⋯ ⊇ 𝒞ₜ ⊇ 𝒞ₜ₊₁ = 0`. -/
theorem cell_filtration {F : ℤ →o X.Subcomplex} {t : ℤ} (h₀ : F (-1) = ⊥) (ht : F t = ⊤) :
    (cellFiltration R M F).IsFiniteBetween 0 t ∧
      ∀ (j : ℤ) (n : ℕ) (φ : cellFunctions R M X ⊥ n),
        CochainFiltration.extendEquiv ComplexShape.embeddingUpNat (cellCochains R M X ⊥)
          (i := n) rfl φ ∈ (cellFiltration R M F).sub j n ↔
            ∀ σ ∈ (F (j - 1)).obj (op ⦋n⦌), φ.1 σ = 0 :=
  ⟨isFiniteBetween_cellFiltration R M h₀ ht, fun _ _ φ ↦
    (extendEquiv_mem_ofEmbedding (e := ComplexShape.embeddingUpNat) (cellFiltrationSub R M F)
      (fun h ↦ cellFiltrationSub_anti R F h) (cellFiltrationSub_d_mem R F) rfl φ).trans
        (mem_cellFiltrationSub R φ)⟩

/-- The filtration of a cell complex by its skeleta (p. 276) gives the standard skeleton filtration
of the cochains. Here `skeleta X i` is the `i`-skeleton of `X`, with `skeleta X (-1) = ∅`. -/
theorem skeleta_filtration :
    cellFiltration R M (skeleta X) =
      skeletonFiltration ((cellCochains R M X ⊥).extend ComplexShape.embeddingUpNat) := by
  refine CochainFiltration.ext (funext fun j ↦ funext fun i ↦ ?_)
  by_cases hi : ∃ n : ℕ, (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    ext x
    obtain ⟨φ, rfl⟩ := (CochainFiltration.extendEquiv ComplexShape.embeddingUpNat
      (cellCochains R M X ⊥) (i := n) rfl).surjective x
    refine (extendEquiv_mem_ofEmbedding (e := ComplexShape.embeddingUpNat)
      (cellFiltrationSub R M (skeleta X)) (fun h ↦ cellFiltrationSub_anti R (skeleta X) h)
        (cellFiltrationSub_d_mem R (skeleta X)) rfl φ).trans ?_
    rw [cellFiltrationSub_skeleta]
    rcases le_or_gt j n with h | h
    · rw [skeletonFiltration_sub_of_le h, ite_eq_left h]
      exact iff_of_true trivial trivial
    · rw [skeletonFiltration_sub_of_lt h, ite_eq_right (not_le.2 h), Submodule.mem_bot]
      exact ((CochainFiltration.extendEquiv ComplexShape.embeddingUpNat (cellCochains R M X ⊥)
        (i := n) rfl).map_eq_zero_iff).symm
  · have := subsingleton_extend_X ComplexShape.embeddingUpNat (cellCochains R M X ⊥) (n := i)
      fun n hn ↦ hi ⟨n, hn⟩
    exact Subsingleton.elim _ _

/-- **Definition 16.2** (p. 276). The pullback along a map `φ : X → Y` of a filtration
`Y = Yₜ ⊇ ⋯ ⊇ Y₀`: the subcomplex `Xᵢ` consists of the simplices `σ` with `φ(σ) ∈ Yᵢ`. It is a cell
filtration of `X` with `X₋₁ = ∅` and `Xₜ = X`. -/
theorem definition_16_2 (φ : X ⟶ Y) {F : ℤ →o Y.Subcomplex} :
    (∀ (i : ℤ) (n : ℕ) (σ : X _⦋n⦌), σ ∈ (pullbackFiltration φ F i).obj (op ⦋n⦌) ↔
      φ.app (op ⦋n⦌) σ ∈ (F i).obj (op ⦋n⦌)) ∧
    (F (-1) = ⊥ → pullbackFiltration φ F (-1) = ⊥) ∧
    ∀ t, F t = ⊤ → pullbackFiltration φ F t = ⊤ := by
  refine ⟨fun _ _ _ ↦ Iff.rfl, fun h ↦ ?_, fun t h ↦ ?_⟩
  · change (F (-1)).preimage φ = ⊥
    rw [h]
    rfl
  · change (F t).preimage φ = ⊤
    rw [h]
    rfl

/-- **The Leray–Serre filtration** (p. 276) of a map `φ : X → Y`: the pullback of the filtration of
`Y` by skeleta. -/
abbrev leraySerreFiltration (φ : X ⟶ Y) : ℤ →o X.Subcomplex := pullbackFiltration φ (skeleta Y)

/-- The Leray–Serre filtration of the cellular cochains of `X` is finite if the dimension of `Y` is
at most `t`. -/
theorem leraySerreFiltration_isFinite (φ : X ⟶ Y) (t : ℕ) [Y.HasDimensionLE t] :
    (cellFiltration R M (leraySerreFiltration φ)).IsFiniteBetween 0 t := by
  refine isFiniteBetween_cellFiltration R M ?_ ?_
  · exact (definition_16_2 φ).2.1 (skeleta_of_neg (by lia))
  · refine (definition_16_2 φ).2.2 t ?_
    exact (SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ (t + 1)).2 fun i hi _ _ ↦
      Y.mem_skeleton _ (by lia)

end Cells

end CombinatorialAlgebraicTopology
