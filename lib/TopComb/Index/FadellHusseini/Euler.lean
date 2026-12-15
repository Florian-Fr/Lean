module

public import TopComb.Index.FadellHusseini.Ideal
public import TopComb.Volovikov.CharacterFamily

@[expose] public section

/-!
# Euler classes of sums of characters lie in the Fadell–Husseini ideal

A character of `G = (ℤ/2)^k` is `χ_S = ∏_{i ∈ S} prᵢ` for a subset `S ⊆ {0, …, k-1}`. Its
class is `(Bχ_S)^* e = ∑_{i ∈ S} uᵢ` (`pull_charOf`, by the additivity of degree-one classes,
`FadellHusseini.pb_classifyingSpaceMap_mul`).

`euler_mem_index`: if `φ₀, …, φ_{N-1} : X → ℝ` are continuous, `φⱼ` transforms by `χ_{Sⱼ}`
(`φⱼ(g • x) = ±φⱼ(x)`, with sign `χ_{Sⱼ}(g)`), and the `φⱼ` have no common zero, then the Euler
class `∏ⱼ ∑_{i ∈ Sⱼ} Xᵢ` of the representation `⊕ⱼ ℝ_{χ_{Sⱼ}}` lies in `index X`. This is the
statement that `X` maps equivariantly to the unit sphere of that representation, read
cohomologically: the sets `{φⱼ ≠ 0}` cover `X`, the class `∑_{i ∈ Sⱼ} π^* uᵢ` vanishes on the Borel
construction of `{φⱼ ≠ 0}` (`Volovikov.borel_nzSet_eq_zero`), and a product of classes that
vanish on the members of an open cover vanishes (`Height.prod_zero_of_cover`).
-/

noncomputable section

namespace TopComb.FadellHusseini

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Height MvPolynomial
open TopComb.Postnikov (pull)
open scoped DirectSum

variable {k : ℕ}

/-- The character `χ_S = ∏_{i ∈ S} prᵢ : (ℤ/2)^k → ℤ/2` of a subset `S`. -/
def charOf (S : Finset (Fin k)) : E2 k →* Multiplicative (ZMod 2) := ∏ i ∈ S, coord k i

theorem charOf_apply (S : Finset (Fin k)) (g : E2 k) : charOf S g = ∏ i ∈ S, g i := by
  rw [charOf, MonoidHom.finsetProd_apply]
  rfl

/-- **The class of a character**: `(Bχ_S)^* e = ∑_{i ∈ S} uᵢ`. -/
theorem pull_charOf (S : Finset (Fin k)) :
    pull (charOf S).classifyingSpaceMap R 1 gen = ∑ i ∈ S, u k i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, charOf, Finset.prod_empty]
    exact singularCohomologyMap_classifyingSpaceMap_one (ZMod 2) one_ne_zero gen
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, ← ih, charOf, Finset.prod_insert hi, ← charOf]
    exact pb_classifyingSpaceMap_mul (k := ZMod 2) (coord k i) (charOf S) gen

theorem _root_.TopComb.Volovikov.ζ_two : Volovikov.ζ 2 = -1 := by
  rw [Volovikov.ζ, Nat.cast_ofNat, show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by
    ring, Complex.exp_pi_mul_I]

section Euler

variable {X : Type} [TopologicalSpace X] [MulAction (E2 k) X]

/-- The value of a product of linear forms: `(∏ⱼ ∑_{i ∈ Sⱼ} Xᵢ)(π^* u)` acts as cup product with
`∏ⱼ ∑_{i ∈ Sⱼ} π^* uᵢ`. -/
theorem ev_prod_sum {N : ℕ} (χ : Fin N → Finset (Fin k)) :
    (ev X (∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) F)) :
      AddMonoid.End (Total (borelSpace (E2 k) X))) =
      cupAction (prod fun j => ∑ i ∈ χ j, cls X i) := by
  rw [cupAction_prod, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
  change (degOneRing _).subtype (List.ofFn _).prod = _
  rw [map_list_prod, List.map_ofFn]
  congr 1
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  simp only [Function.comp_apply, map_sum]
  rw [show cupAction (∑ i ∈ χ j, cls X i) = cupActionHom _ 1 (∑ i ∈ χ j, cls X i) from rfl,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((ev X (MvPolynomial.X i) : degOneRing _) : AddMonoid.End _) = cupAction (cls X i)
  rw [ev, evalAt, eval₂Hom_X']
  rfl

variable [ContinuousConstSMul (E2 k) X]

/-- **The Euler class of a sum of characters lies in the index.** If continuous functions
`φⱼ : X → ℝ` transform by the characters `χ_{Sⱼ}` and have no common zero, then
`∏ⱼ ∑_{i ∈ Sⱼ} Xᵢ ∈ index X`. -/
theorem euler_mem_index {N : ℕ} (χ : Fin N → Finset (Fin k)) (φ : Fin N → X → ℝ)
    (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : E2 k) x,
      φ j (g • x) = (-1) ^ (Multiplicative.toAdd (charOf (χ j) g)).val * φ j x)
    (hno : ∀ x, ∃ j, φ j x ≠ 0) :
    (∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) F)) ∈ index X := by
  let ψ (j : Fin N) (x : X) : ℂ := (φ j x : ℂ)
  have hψ (j : Fin N) : Continuous (ψ j) := Complex.continuous_ofReal.comp (hφ j)
  have heqψ (j : Fin N) (g : E2 k) (x : X) : ψ j (g • x) =
      Volovikov.ζ 2 ^ (Multiplicative.toAdd (charOf (χ j) g)).val * ψ j x := by
    simp only [ψ, heq j g x, Volovikov.ζ_two]
    push_cast
    rfl
  let V (j : Fin N) := Volovikov.nzSet (charOf (χ j)) (ψ j) (heqψ j)
  have hVo (j : Fin N) : IsOpen (V j : Set X) := Volovikov.isOpen_nzSet _ _ _ (hψ j)
  let U (j : Fin N) : TopologicalSpace.Opens (borelSpace (E2 k) X) :=
    ⟨Set.range (borelMap (Volovikov.subMulActionIncl (V j))),
      (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl (V j) (hVo j)).isOpen_range⟩
  have hcls (j : Fin N) : ∑ i ∈ χ j, cls X i =
      pull (borelBaseProj (E2 k) X) R 1 (pull (charOf (χ j)).classifyingSpaceMap R 1 gen) := by
    rw [pull_charOf, map_sum]
    rfl
  have hzero : prod (fun j => ∑ i ∈ χ j, cls X i) = 0 := by
    refine prod_zero_of_cover _ U (fun z => ?_) (fun j => ?_)
    · obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      obtain ⟨j, hj⟩ := hno x
      refine ⟨j, borelMk (E2 k) e ⟨x, ?_⟩, ?_⟩
      · change ψ j x ≠ 0
        exact Complex.ofReal_ne_zero.mpr hj
      · simp
    · refine Volovikov.singularCohomologyMap_subtypeVal_range_borelMap_eq_zero (V j) (hVo j) _ ?_
      rw [hcls j]
      change pull (borelMap (Volovikov.subMulActionIncl (V j))) R 1
        (pull (borelBaseProj (E2 k) X) R 1 _) = 0
      rw [← Postnikov.pull_comp, borelBaseProj_comp_borelMap]
      exact Volovikov.borel_nzSet_eq_zero (p := 2) (charOf (χ j)) (ψ j) (heqψ j) (hψ j)
        (fun _ x => Complex.ofReal_im _) gen
  rw [mem_index_iff, evOne, ev_prod_sum, hzero, cupAction_zero]
  rfl

end Euler

end TopComb.FadellHusseini
