module

public import RipsApproximation.Basic
public import TopComb.Simplicial.AlternatingCochains

@[expose] public section

/-!
# Lower bounds for the size from the rank of structure maps

* `RipsApproximation.structureRank`: the rank of a structure map of a persistence module.
* `RipsApproximation.lemma_3_1`: Lemma 3.1 of arXiv:2607.06524. If `F` is finitely presented and
  `H_i(F)` and `H_i(G)` are `c`-interleaved, then the rank of `H_i(G)_r → H_i(G)_{c²r}` is at most
  the dimension of `H_i(F)_{cr}`, which is at most the number of births of `i`-simplices of `F`, and
  so at most the size of `F`.
-/

open CategoryTheory TopComb TopComb.PersistenceModules
open scoped NNReal

namespace RipsApproximation

universe u

/-- The rank of the structure map `M_p → M_q` of a persistence module, for `p ≤ q`. -/
noncomputable def structureRank {P : Type*} [Preorder P] {k : Type u} [Field k]
    (M : P ⥤ ModuleCat.{u} k) {p q : P} (h : p ≤ q) : ℕ :=
  Module.finrank k (LinearMap.range (M.map (homOfLE h)).hom)

theorem le_sq_mul {c : ℝ≥0} (hc : 1 ≤ c) (r : ℝ≥0) : r ≤ c ^ 2 * r :=
  le_mul_of_one_le_left zero_le (one_le_pow₀ hc)

variable {k : Type u} [Field k]

/-- The dimension of the homology is at most the number of births of simplices. -/
theorem IsFinitelyPresented.finrank_homology_le {P : Type*} [Preorder P] {F : P ⥤ SCpx}
    (h : IsFinitelyPresented k F) (i : ℕ) (p : P) :
    Module.finrank k ((homology k F i).obj p) ≤ betti₀ (chains k F i) := by
  have := h.finite_carrier p
  let K := (SimplicialComplexCat.chainComplex k).obj (F.obj p)
  have h₀ : Module.Finite k (K.X i) :=
    inferInstanceAs (Module.Finite k ((SimplicialComplexCat.chains k i).obj (F.obj p)))
  have hi : Function.Injective (K.iCycles i).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have h₁ : Module.Finite k (K.cycles i) := Module.Finite.of_injective _ hi
  have h₂ : Module.finrank k (K.homology i) ≤ Module.finrank k (K.cycles i) :=
    LinearMap.finrank_le_finrank_of_surjective
      ((ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance)
  have h₃ : Module.finrank k (K.cycles i) ≤ Module.finrank k (K.X i) :=
    LinearMap.finrank_le_finrank_of_injective hi
  exact (h₂.trans h₃).trans (finrank_le_betti₀ (h.1 i) p)

/-- **Lemma 3.1 of arXiv:2607.06524**. Let `F` be a finitely presented functor such that `H_i(F)`
and `H_i(G)` are `c`-interleaved. Then
`rank (H_i(G)_r → H_i(G)_{c²r}) ≤ dim H_i(F)_{cr} ≤ β₀(C_i F) ≤ |F|`. -/
theorem lemma_3_1 {c : ℝ≥0} (hc : 1 ≤ c) {F G : ℝ≥0 ⥤ SCpx} (hF : IsFinitelyPresented k F) (i : ℕ)
    (h : IsInterleaved (scaling hc) (homology k F i) (homology k G i)) (r : ℝ≥0) :
    structureRank (homology k G i) (le_sq_mul hc r) ≤
        Module.finrank k ((homology k F i).obj (c * r)) ∧
      Module.finrank k ((homology k F i).obj (c * r)) ≤ betti₀ (chains k F i) ∧
      betti₀ (chains k F i) ≤ size k F := by
  refine ⟨?_, hF.finrank_homology_le i _, hF.betti₀_le_size i⟩
  have := hF.finite_carrier (c * r)
  have : Module.Finite k ((homology k F i).obj (scaling hc r)) :=
    inferInstanceAs (Module.Finite k ((SimplicialComplexCat.homology k i).obj (F.obj (c * r))))
  have h₁ := h.finrank_range_le r
  have h₂ : scaling hc (scaling hc r) = c ^ 2 * r := by simp [pow_two, mul_assoc]
  have key {s : ℝ≥0} (h₃ : s = c ^ 2 * r) (h₄ : r ≤ s) :
      structureRank (homology k G i) h₄ = structureRank (homology k G i) (le_sq_mul hc r) := by
    subst h₃; rfl
  exact (key h₂ ((scaling hc).le r |>.trans ((scaling hc).le _))).symm.trans_le h₁

/-- The form of Lemma 3.1 for approximations. -/
theorem IsApproximation.structureRank_le {c : ℝ≥0} {hc : 1 ≤ c} {F G : ℝ≥0 ⥤ SCpx}
    (h : IsApproximation k hc F G) (hF : IsFinitelyPresented k F) (i : ℕ) (r : ℝ≥0) :
    structureRank (homology k G i) (le_sq_mul hc r) ≤ size k F :=
  have h₁ := lemma_3_1 hc hF i (h i) r
  h₁.1.trans (h₁.2.1.trans h₁.2.2)

end RipsApproximation
