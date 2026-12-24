module

public import TopComb.Arrangement.AugmentedCells
public import TopComb.Arrangement.ProductComplex
public import TopComb.Shelling.Cohomology

/-!
# Reduced homology and cohomology and the singular theory

The reduced homology `TopComb.augCellHomology` of a simplicial set `X` and the reduced cohomology
`TopComb.augCellCohomology` of the singular simplices of a space `Y` are described by singular
homology and cohomology.

* In degrees `n + 1` the reduced homology of `X` is the singular homology of the realization
  (`TopComb.nonempty_augCellHomology_succ_equiv`), and for a nonempty `X` the singular homology in
  degree `0` is the product of the reduced homology and the coefficients
  (`TopComb.nonempty_augCellHomology_zero_equiv`).
* For `X = ∅` the reduced homology is the module of the coefficients in degree `-1` and zero in the
  other degrees (`TopComb.nonempty_augCellHomology_neg_one_equiv`,
  `TopComb.subsingleton_augCellHomology_of_isEmpty`).
* In degrees `n + 1` the reduced cohomology of the singular simplices of `Y` is the singular
  cohomology, and for a nonempty space the singular cohomology in degree `0` is the product of the
  reduced cohomology and the coefficients (`TopComb.nonempty_reducedCohomology_succ_equiv`,
  `TopComb.nonempty_reducedCohomology_zero_equiv`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite SSet
open scoped Simplicial

namespace TopComb

section Homology

variable (R : Type) [Ring R] (N : Type) [AddCommGroup N] [Module R N] (X : SSet.{0})

/-- For `d + 1 = n ≥ 0`, the reduced homology `H̃_d(X; N)` is the homology of the augmented complex
in degree `n`. -/
def augCellHomologyNatEquiv {d : ℤ} {n : ℕ} (h : d + 1 = n) :
    augCellHomology R N X d ≃ₗ[R] (augCellChains R N X).homology n :=
  homologyExtendEquiv ComplexShape.embeddingDownNat (augCellChains R N X)
    (show -(n : ℤ) = -(d + 1) by lia)

/-- The reduced homology vanishes in degrees less than `-1`. -/
theorem subsingleton_augCellHomology_of_lt {d : ℤ} (hd : d < -1) :
    Subsingleton (augCellHomology R N X d) :=
  subsingleton_extend_homology ComplexShape.embeddingDownNat (augCellChains R N X) fun i hi => by
    change -(i : ℤ) = -(d + 1) at hi
    lia

/-- The reduced homology vanishes in the degrees in which there are no nondegenerate simplices. -/
theorem subsingleton_augCellHomology_of_nonDegenerate_eq_empty {d : ℤ} {n : ℕ} (hd : d = n)
    (h : X.nonDegenerate n = ∅) : Subsingleton (augCellHomology R N X d) := by
  have h₁ : Subsingleton ((augCellChains R N X).X (n + 1)) := by
    have h' : (LinearMap.id : (X.normalizedChainComplex (ModuleCat.of R N)).X n →ₗ[R] _) = 0 :=
      cellChains_hom_ext fun σ hσ => absurd (h ▸ hσ) (Set.notMem_empty σ)
    exact ⟨fun x y => (LinearMap.congr_fun h' x).trans (LinearMap.congr_fun h' y).symm⟩
  have h₂ : Subsingleton ((augCellChains R N X).homology (n + 1)) :=
    subsingleton_homology_of_exact _ rfl rfl fun x _ => ⟨0, Subsingleton.elim _ _⟩
  exact (augCellHomologyNatEquiv R N X (n := n + 1) (by push_cast; lia)).injective.subsingleton

/-- The reduced homology in degree `-1` of a simplicial set with a vertex vanishes. -/
theorem subsingleton_augCellHomology_neg_one [Nonempty (X _⦋0⦌)] :
    Subsingleton (augCellHomology R N X (-1)) :=
  have := subsingleton_augCellChains_homology_zero R N X
  (augCellHomologyNatEquiv R N X (n := 0) rfl).injective.subsingleton

/-- **The reduced homology of the empty simplicial set** in degree `-1` is the module of the
coefficients. -/
theorem nonempty_augCellHomology_neg_one_equiv [IsEmpty (X _⦋0⦌)] :
    Nonempty (augCellHomology R N X (-1) ≃ₗ[R] N) := by
  let K := augCellChains R N X
  have h₁ : Subsingleton (K.X 1) := by
    have h' : (LinearMap.id : (X.normalizedChainComplex (ModuleCat.of R N)).X 0 →ₗ[R] _) = 0 :=
      cellChains_hom_ext fun σ _ => isEmptyElim σ
    exact ⟨fun x y => (LinearMap.congr_fun h' x).trans (LinearMap.congr_fun h' y).symm⟩
  have hd : K.d 0 0 = 0 := K.shape _ _ (by simp)
  let p : N →ₗ[R] K.homology 0 := K.moduleCatKerHomologyClass ChainComplex.next_nat_zero ∘ₗ
    LinearMap.codRestrict _ (LinearMap.id : K.X 0 →ₗ[R] K.X 0) fun x => by
      rw [LinearMap.mem_ker, hd]
      rfl
  have hp : Function.Bijective p := by
    constructor
    · refine (injective_iff_map_eq_zero p).2 fun x hx => ?_
      obtain ⟨y, hy⟩ := (kerHomologyClass_eq_zero_iff K (ChainComplex.prev _ 0)
        ChainComplex.next_nat_zero _).1 hx
      refine hy.symm.trans ?_
      exact (congrArg (K.d 1 0) (Subsingleton.elim y 0)).trans (map_zero _)
    · intro ξ
      obtain ⟨z, rfl⟩ := K.moduleCatKerHomologyClass_surjective ChainComplex.next_nat_zero ξ
      exact ⟨z.1, rfl⟩
  exact ⟨augCellHomologyNatEquiv R N X (n := 0) rfl ≪≫ₗ (LinearEquiv.ofBijective p hp).symm⟩

/-- The reduced homology of the empty simplicial set vanishes in the degrees different from `-1`. -/
theorem subsingleton_augCellHomology_of_isEmpty [IsEmpty (X _⦋0⦌)] {d : ℤ} (hd : d ≠ -1) :
    Subsingleton (augCellHomology R N X d) := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact subsingleton_augCellHomology_of_lt R N X h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (a := d) (by lia)
    have := isEmpty_simplices_of_isEmpty X n
    exact subsingleton_augCellHomology_of_nonDegenerate_eq_empty R N X rfl
      (Set.eq_empty_of_isEmpty _)

/-- **Reduced and singular homology in positive degrees**: `H̃_{n+1}(X; N) ≅ H_{n+1}(|X|; N)`. -/
theorem nonempty_augCellHomology_succ_equiv (n : ℕ) :
    Nonempty (augCellHomology R N X (n + 1) ≃ₗ[R]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
        (ModuleCat.of R N)).obj (SSet.toTop.obj X)) := by
  obtain ⟨e⟩ := nonempty_augCellChains_homology_equiv R N X n
  exact ⟨augCellHomologyNatEquiv R N X (n := n + 2) (by push_cast; ring) ≪≫ₗ e ≪≫ₗ
    (homologyIsoSingular (ModuleCat.of R N) X (n + 1)).toLinearEquiv⟩

/-- **Reduced and singular homology in degree zero**: `H₀(|X|; N) ≅ H̃₀(X; N) ⊕ N` for a simplicial
set with a vertex. -/
theorem nonempty_augCellHomology_zero_equiv [Nonempty (X _⦋0⦌)] :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R N)).obj (SSet.toTop.obj X) ≃ₗ[R] augCellHomology R N X 0 × N) := by
  obtain ⟨e⟩ := nonempty_cellHomology_zero_equiv R N X
  exact ⟨(homologyIsoSingular (ModuleCat.of R N) X 0).symm.toLinearEquiv ≪≫ₗ e ≪≫ₗ
    (augCellHomologyNatEquiv R N X (n := 1) rfl).symm.prodCongr (LinearEquiv.refl R N)⟩

end Homology

section Cohomology

variable (R : Type) [CommRing R] (N : Type) [AddCommGroup N] [Module R N] (Y : TopCat.{0})

/-- **Reduced and singular cohomology in positive degrees**. -/
theorem nonempty_reducedCohomology_succ_equiv (n : ℕ) :
    Nonempty (augCellCohomology R N (TopCat.toSSet.obj Y) (n + 1) ≃ₗ[R]
      Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R N) (n + 1)) :=
  ⟨augCellCohomologyEquivOfPos R N _ rfl ≪≫ₗ cellCochainsHomologyEquiv R N _ (n + 1)⟩

/-- **Reduced and singular cohomology in degree zero** of a nonempty space:
`H⁰(Y; N) ≅ H̃⁰(Y; N) ⊕ N`. -/
theorem nonempty_reducedCohomology_zero_equiv [h : Nonempty Y] :
    Nonempty (Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R N) 0 ≃ₗ[R]
      augCellCohomology R N (TopCat.toSSet.obj Y) 0 × N) := by
  have : Nonempty ((TopCat.toSSet.obj Y) _⦋0⦌) := h.map TopCat.toSSetObj₀Equiv.symm
  obtain ⟨e⟩ := nonempty_cellCohomology_zero_equiv R N (TopCat.toSSet.obj Y)
  exact ⟨(cellCochainsHomologyEquiv R N _ 0).symm ≪≫ₗ e⟩

end Cohomology

end TopComb
