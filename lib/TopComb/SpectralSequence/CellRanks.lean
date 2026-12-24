module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TopComb.SpectralSequence.Cells

/-!
# Ranks in the spectral sequence of a cell filtration

Let `X` be a simplicial set with finitely many nondegenerate simplices and let `X_i` be
subcomplexes, increasing in `i`, with `X_{a-1} = ∅` and `X_b = X`. Let `R` be a Noetherian ring with
the rank–nullity property, for example a field or `ℤ`. For the spectral sequence of the filtration
`F^p = C*(X, X_{p-1})` of the cellular cochains with values in `R`:

* `TopComb.finrank_cellPageZero`: the rank of `E₀^{p,q}` is the number of the `(p+q)`-cells of `X_p`
  that are not in `X_{p-1}`.
* `TopComb.bigradedEulerChar_cellPage`: for every page the sum of all `(-1)^{p+q} rk E_n^{p,q}` is
  the alternating sum of the numbers of cells.
* `TopComb.finsum_finrank_cellCochains_homology`: the Euler–Poincaré formula for the cellular
  cochains.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u w

namespace TopComb

variable {X : SSet.{u}}

/-- The `n`-cells of a simplicial set, the nondegenerate `n`-simplices, that are not in a
subcomplex `A`. -/
abbrev CellsOutside (A : X.Subcomplex) (n : ℕ) : Type u :=
  {σ : X _⦋n⦌ // σ ∈ X.nonDegenerate n ∧ σ ∉ A.obj (op ⦋n⦌)}

section Functions

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

open Classical in
/-- The cochains of degree `n` that vanish on `A` are the functions on the `n`-cells outside
`A`. -/
def cellFunctionsEquiv (A : X.Subcomplex) (n : ℕ) :
    cellFunctions R M X A n ≃ₗ[R] (CellsOutside A n → M) where
  toFun φ σ := φ.1 σ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨fun σ ↦ if h : σ ∈ X.nonDegenerate n ∧ σ ∉ A.obj (op ⦋n⦌) then ψ ⟨σ, h⟩ else 0,
    fun _ hσ ↦ dite_eq_right fun h ↦ (mem_nonDegenerate_iff_notMem_degenerate _ _).1 h.1 hσ,
    fun _ hσ ↦ dite_eq_right fun h ↦ h.2 hσ⟩
  left_inv φ := Subtype.ext (funext fun σ ↦ by
    by_cases h : σ ∈ X.nonDegenerate n ∧ σ ∉ A.obj (op ⦋n⦌)
    · exact dite_eq_left h
    · refine (dite_eq_right h).trans (Eq.symm ?_)
      by_cases h' : σ ∈ X.degenerate n
      · exact φ.2.1 σ h'
      · refine φ.2.2 σ ?_
        by_contra hA
        exact h ⟨(mem_nonDegenerate_iff_notMem_degenerate _ _).2 h', hA⟩)
  right_inv ψ := funext fun σ ↦ dite_eq_left σ.2

theorem finite_cellCochains_X [Module.Finite R M] (A : X.Subcomplex) (n : ℕ)
    [Finite (CellsOutside A n)] : Module.Finite R ((cellCochains R M X A).X n) :=
  Module.Finite.equiv (cellFunctionsEquiv R M A n).symm

theorem subsingleton_cellCochains_X (A : X.Subcomplex) (n : ℕ) [IsEmpty (CellsOutside A n)] :
    Subsingleton ((cellCochains R M X A).X n) :=
  (cellFunctionsEquiv R M A n).injective.subsingleton

end Functions

section Ranks

instance [X.Finite] (A : X.Subcomplex) (n : ℕ) : Finite (CellsOutside A n) :=
  Finite.of_injective (fun σ : CellsOutside A n ↦ (⟨σ.1, σ.2.1⟩ : X.nonDegenerate n))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : X.nonDegenerate n ↦ x.1) h)

variable (R : Type w) [Ring R] [StrongRankCondition R]

/-- The rank of `Cⁿ(X, A)` is the number of the `n`-cells outside `A`. -/
theorem finrank_cellCochains_X (A : X.Subcomplex) (n : ℕ) [Finite (CellsOutside A n)] :
    finrank R ((cellCochains R R X A).X n) = Nat.card (CellsOutside A n) := by
  have := Fintype.ofFinite (CellsOutside A n)
  refine (cellFunctionsEquiv R R A n).finrank_eq.trans ?_
  rw [Module.finrank_pi, Nat.card_eq_fintype_card]

/-- **The ranks of the page `E₀`** of a cell filtration: the rank of `E₀^{p,q}` is the number of the
`(p+q)`-cells of `X_p` that are not in `X_{p-1}`. -/
theorem finrank_cellPageZero (F : ℤ →o X.Subcomplex) (p q : ℤ) (n : ℕ) (hn : p + q = n)
    [X.Finite] : finrank R (((cellFiltration R R F).spectralSequence.page 0).X (p, q)) =
      Nat.card {σ : X _⦋n⦌ //
        σ ∈ X.nonDegenerate n ∧ σ ∈ (F p).obj (op ⦋n⦌) ∧ σ ∉ (F (p - 1)).obj (op ⦋n⦌)} := by
  rw [(cellPageZeroEquiv R R F p hn).finrank_eq, finrank_cellCochains_X]
  refine Nat.card_congr
    { toFun := fun σ ↦ ⟨σ.1.1, (Subcomplex.mem_nonDegenerate_iff _ _).1 σ.2.1, σ.1.2, σ.2.2⟩
      invFun := fun σ ↦ ⟨⟨σ.1, σ.2.2.1⟩,
        (Subcomplex.mem_nonDegenerate_iff _ _).2 σ.2.1, σ.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Ranks

section EulerCharacteristic

variable (R : Type w) [Ring R]

variable (X) in
theorem subsingleton_extend_cellCochains_X (d : ℕ) [X.HasDimensionLT d] (m : ℤ)
    (hm : m < 0 ∨ (d : ℤ) < m) :
    Subsingleton (((cellCochains R R X ⊥).extend ComplexShape.embeddingUpNat).X m) := by
  by_cases hm' : ∃ i : ℕ, (i : ℤ) = m
  · obtain ⟨i, rfl⟩ := hm'
    have : IsEmpty (CellsOutside (⊥ : X.Subcomplex) i) := ⟨fun σ ↦ by
      have := X.dim_lt_of_nonDegenerate ⟨σ.1, σ.2.1⟩ d
      lia⟩
    have := subsingleton_cellCochains_X R R (⊥ : X.Subcomplex) i
    exact (CochainFiltration.extendEquiv ComplexShape.embeddingUpNat (cellCochains R R X ⊥)
      (i := i) rfl).symm.injective.subsingleton
  · exact subsingleton_extend_X _ _ fun i hi ↦ hm' ⟨i, hi⟩

variable (X) in
theorem finite_extend_cellCochains_X [X.Finite] (m : ℤ) :
    Module.Finite R (((cellCochains R R X ⊥).extend ComplexShape.embeddingUpNat).X m) :=
  have (n : ℕ) := finite_cellCochains_X R R (⊥ : X.Subcomplex) n
  CochainFiltration.finite_extend_X _ _ m

variable [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{max u w} R]

/-- **The Euler characteristic of a page of a cell filtration**: for a simplicial set with finitely
many cells and a finite filtration, the sum of all `(-1)^{p+q} rk E_r^{p,q}` is the alternating sum
of the numbers of cells of `X`. -/
theorem bigradedEulerChar_cellPage [X.Finite] {F : ℤ →o X.Subcomplex}
    {a b : ℤ} (ha : F (a - 1) = ⊥) (hb : F b = ⊤) (r : ℤ) (hr : 0 ≤ r) :
    SpectralSequence.bigradedEulerChar ((cellFiltration R R F).spectralSequence.page r hr).X =
      ∑ᶠ n : ℕ, ((n : ℤ).negOnePow : ℤ) * Nat.card (X.nonDegenerate n) := by
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  rw [(isFiniteBetween_cellFiltration R R ha hb).bigradedEulerChar_page_eq_eulerChar
    (finite_extend_cellCochains_X X R) r hr 0 d (subsingleton_extend_cellCochains_X X R d)]
  refine (finsum_negOnePow_extend_X ComplexShape.embeddingUpNat (cellCochains R R X ⊥)).trans ?_
  refine finsum_congr fun n ↦ ?_
  rw [finrank_cellCochains_X]
  refine congrArg (fun k : ℕ ↦ ((n : ℤ).negOnePow : ℤ) * k) (Nat.card_congr ?_)
  exact Equiv.subtypeEquivRight fun σ ↦ and_iff_left (Set.notMem_empty σ)

/-- **The Euler–Poincaré formula** for the cellular cochains of a simplicial set with finitely many
cells. -/
theorem finsum_finrank_cellCochains_homology [X.Finite] :
    ∑ᶠ n : ℕ, ((n : ℤ).negOnePow : ℤ) * finrank R ((cellCochains R R X ⊥).homology n) =
      ∑ᶠ n : ℕ, ((n : ℤ).negOnePow : ℤ) * Nat.card (X.nonDegenerate n) := by
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  let F : ℤ →o X.Subcomplex := ⟨fun i ↦ if i < 0 then ⊥ else ⊤, fun i j h ↦ by
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact bot_le
    · lia
    · exact le_rfl⟩
  have ha : F (0 - 1) = ⊥ :=
    ite_eq_left (show (0 - 1 : ℤ) < 0 by lia) (t := (⊥ : X.Subcomplex)) (e := ⊤)
  have hb : F 0 = ⊤ := ite_eq_right (lt_irrefl (0 : ℤ)) (t := (⊥ : X.Subcomplex)) (e := ⊤)
  rw [← bigradedEulerChar_cellPage R ha hb 0 le_rfl,
    (isFiniteBetween_cellFiltration R R ha hb).bigradedEulerChar_page
      (finite_extend_cellCochains_X X R) 0 le_rfl 0 d (subsingleton_extend_cellCochains_X X R d)]
  exact (finsum_negOnePow_extend_homology ComplexShape.embeddingUpNat (cellCochains R R X ⊥)).symm

end EulerCharacteristic

end TopComb
