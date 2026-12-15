module

public import NeuralCodes.GoodRealization
public import TopComb.Manifold.OpenSubset
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere

/-!
# Proposition 3.14: good covers need dimension

The code `C_n = 2^[n] ∖ {[n]}` of all proper subsets of `[n]` is locally good, but has no
realization by a good cover in `ℝ^{n−2}`.

For such a realization, the cover of `⋃ U_i` by the sets `U_i` is good and its nerve is the
boundary of the `(n − 1)`-simplex, so `⋃ U_i` is homotopy equivalent to the sphere `S^{n−2}`. If
`⋃ U_i = ℝ^{n−2}`, it is contractible and the sphere is not. Otherwise `⋃ U_i` is a proper open
subset of `ℝ^{n−2}` and its singular homology vanishes in degree `n − 2`
(`TopComb.isZero_singularHomology_opens_of_ne_univ`), while that of `S^{n−2}` does not.

The statement is for `n = m + 2`; for `n ≤ 1` there is no space `ℝ^{n−2}`.

## Main results

* `NeuralCodes.properSubsets`: the code `C_n`.
* `NeuralCodes.proposition_3_14`: Proposition 3.14.
-/

@[expose] public section

noncomputable section

open Set PreAbstractSimplicialComplex CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ContinuousMap

namespace NeuralCodes

/-- `C_n`: the proper subsets of `[n]`. -/
def properSubsets (n : ℕ) : Code n :=
  Finset.univ.filter (· ≠ Finset.univ)

theorem mem_properSubsets {n : ℕ} {σ : Finset (Fin n)} :
    σ ∈ properSubsets n ↔ σ ≠ Finset.univ := by
  simp [properSubsets]

theorem mem_complex_properSubsets {n : ℕ} {σ : Finset (Fin n)} :
    σ ∈ (properSubsets n).complex ↔ σ.Nonempty ∧ σ ≠ Finset.univ := by
  rw [Code.mem_complex]
  refine and_congr_right fun _ => ⟨fun ⟨c, hc, hσc⟩ heq => ?_, fun h => ⟨σ, ?_, subset_rfl⟩⟩
  · subst heq
    exact mem_properSubsets.mp hc (Finset.univ_subset_iff.mp hσc)
  · exact mem_properSubsets.mpr h

/-- `C_n` contains every nonempty face of its complex, so it contains its mandatory faces. -/
theorem containsMandatory_properSubsets (n : ℕ) : (properSubsets n).ContainsMandatory :=
  fun _ hσ => mem_properSubsets.mpr (mem_complex_properSubsets.mp hσ.1).2

theorem locallyGood_properSubsets (n : ℕ) : (properSubsets n).LocallyGood :=
  proposition_2_18.mpr (containsMandatory_properSubsets n)

/-- A realization of `C_{m+2}` by a good cover in `ℝ^m` would make the union of the sets homotopy
equivalent to the sphere `S^m`. -/
theorem exists_homotopyEquiv_sphere {m : ℕ} (R : Realization (properSubsets (m + 2)) m)
    (hopen : ∀ i, IsOpen (R.U i))
    (hgood : ∀ σ : Finset (Fin (m + 2)), σ.Nonempty → (⋂ i ∈ σ, R.U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, R.U i)) :
    (⋃ i, R.U i).Nonempty ∧ Nonempty (↥(⋃ i, R.U i) ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  classical
  set Y := ⋃ i, R.U i
  let V : Fin (m + 2) → Set Y := fun i => {y | (y : E m) ∈ R.U i}
  have hmemV : ∀ (σ : Finset (Fin (m + 2))) (y : Y), y ∈ ⋂ i ∈ σ, V i ↔
      (y : E m) ∈ ⋂ i ∈ σ, R.U i := by
    intro σ y
    simp only [mem_iInter₂, V, mem_ofPred_eq]
  have hsingle : ∀ i : Fin (m + 2), (R.U i).Nonempty := by
    intro i
    have hi : ({i} : Finset (Fin (m + 2))) ∈ properSubsets (m + 2) := by
      rw [mem_properSubsets]
      intro h
      have hcard := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨x, -, hx⟩ := R.exists_codeAt_eq hi
    exact ⟨x, R.mem_codeAt.mp (hx ▸ Finset.mem_singleton_self i)⟩
  have hV : ∀ i, (V i).Nonempty := fun i =>
    let ⟨x, hx⟩ := hsingle i
    ⟨⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩, hx⟩
  have hopenV : ∀ i, IsOpen (V i) := fun i => (hopen i).preimage continuous_subtype_val
  have hcover : ⋃ i, V i = univ := eq_univ_of_forall fun y => mem_iUnion.mpr
    (let ⟨i, hi⟩ := mem_iUnion.mp y.2; ⟨i, hi⟩)
  have hgoodV : ∀ σ : Finset (Fin (m + 2)), σ.Nonempty → (⋂ i ∈ σ, V i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, V i) := by
    intro σ hσ ⟨y, hy⟩
    obtain ⟨i₀, hi₀⟩ := hσ
    have hB : (⋂ i ∈ σ, R.U i) ⊆ Y := fun x hx => mem_iUnion.mpr ⟨i₀, mem_iInter₂.mp hx i₀ hi₀⟩
    have := hgood σ ⟨i₀, hi₀⟩ ⟨y, (hmemV σ y).mp hy⟩
    exact (subtypeSubtypeHomeomorph _ hB (hmemV σ)).contractibleSpace
  have hN : AbstractSimplicialComplex.nerve V hV =
      AbstractSimplicialComplex.standardSuccSimplexBoundary m := by
    refine SetLike.ext fun σ => ?_
    rw [AbstractSimplicialComplex.mem_nerve_iff,
      AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff, Finset.ssubset_univ_iff,
      ← mem_complex_properSubsets]
    refine ⟨fun ⟨hσ, y, hy⟩ => ?_, fun hσ => ?_⟩
    · rw [← R.inter_nonempty_iff hσ, R.inter_eq_biInter hσ]
      exact ⟨y, (hmemV σ y).mp hy⟩
    · have hne := (mem_complex_properSubsets.mp hσ).1
      obtain ⟨x, hx⟩ := (R.inter_nonempty_iff hne).mpr hσ
      rw [R.inter_eq_biInter hne] at hx
      obtain ⟨i₀, hi₀⟩ := hne
      exact ⟨⟨i₀, hi₀⟩, ⟨x, mem_iUnion.mpr ⟨i₀, mem_iInter₂.mp hx i₀ hi₀⟩⟩, (hmemV σ _).mpr hx⟩
  obtain ⟨e⟩ := AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric V hopenV hV hcover
    hgoodV
  rw [hN] at e
  obtain ⟨x, hx⟩ := hsingle 0
  exact ⟨⟨x, mem_iUnion.mpr ⟨0, hx⟩⟩, ⟨e.trans
    (AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere
      m).toHomotopyEquiv⟩⟩

/-- **Proposition 3.14.** The code of all proper subsets of `[m + 2]` is locally good and has no
realization by a good cover in `ℝ^m`. -/
theorem proposition_3_14 (m : ℕ) :
    (properSubsets (m + 2)).LocallyGood ∧
      ¬ ∃ R : Realization (properSubsets (m + 2)) m, (∀ i, IsOpen (R.U i)) ∧
        ∀ σ : Finset (Fin (m + 2)), σ.Nonempty → (⋂ i ∈ σ, R.U i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ σ, R.U i) := by
  refine ⟨locallyGood_properSubsets _, ?_⟩
  rintro ⟨R, hopen, hgood⟩
  obtain ⟨hYne, ⟨f⟩⟩ := exists_homotopyEquiv_sphere R hopen hgood
  set Y := ⋃ i, R.U i
  by_cases hY : Y = univ
  · -- `Y = ℝ^m` is contractible, the sphere is not.
    have hconv : Convex ℝ Y := hY ▸ convex_univ
    have : ContractibleSpace Y := hconv.contractibleSpace hYne
    exact TauCeti.not_contractibleSpace_sphere (E := EuclideanSpace ℝ (Fin (m + 1)))
      f.symm.contractibleSpace
  · cases m with
    | zero =>
      obtain ⟨x, hx⟩ := hYne
      refine hY (eq_univ_of_forall fun y => ?_)
      have : y = x := Subsingleton.elim _ _
      exact this ▸ hx
    | succ k =>
      -- `H_{k+1}(Y) = 0`, but `H_{k+1}(S^{k+1}) ≅ ℤ`.
      let U : TopologicalSpace.Opens (E (k + 1)) := ⟨Y, isOpen_iUnion hopen⟩
      have hz : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of U)) :=
        TopComb.isZero_singularHomology_opens_of_ne_univ (ModuleCat.of ℤ ℤ)
          finrank_euclideanSpace_fin U hY le_rfl
      have hz' : IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (k + 1)).obj
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1))) :=
        hz.of_iso ((f.reducedSingularHomologyIso (ModuleCat.of ℤ ℤ) (k + 1)).symm ≪≫
          (TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).app (TopCat.of Y))
      have hℤ : IsZero (ModuleCat.of ℤ ℤ) := hz'.of_iso
        (TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
          (EuclideanSpace.basisFun (Fin (k + 2)) ℝ)).symm
      have := ModuleCat.subsingleton_of_isZero hℤ
      exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

end NeuralCodes
