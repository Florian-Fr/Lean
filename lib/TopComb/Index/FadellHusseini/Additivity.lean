module

public import TopComb.Index.FadellHusseini.Euler
public import TopComb.Cohomology.Flags.RealCut

@[expose] public section

/-!
# Additivity of the Fadell–Husseini index and zero sets of equivariant maps

Let `G = (ℤ/2)^k` act on a space `X`, and let `index X ⊆ 𝔽₂[X₀, …, X_{k-1}]` be the
Fadell–Husseini index with `𝔽₂` coefficients.

* `mul_mem_index_of_cover`, `index_mul_le_of_cover` (**additivity**): if `X` is the union of two
  open invariant subsets `U` and `V`, then `index U * index V ≤ index X`.
* `mul_euler_mem_index`: let continuous functions `φⱼ : X → ℝ` transform by the characters
  `χ_{Sⱼ}`, and let `U` be an open invariant set that contains their common zeros. Then
  `p * ∏ⱼ ∑_{i ∈ Sⱼ} Xᵢ ∈ index X` for every `p ∈ index U`. This is the index form of the
  Bourgin–Yang theorem: the zero set of an equivariant map to a representation with Euler class
  `e` satisfies `index U * ⟨e⟩ ≤ index X` for each of its invariant neighbourhoods `U`.

Both are for the ideal-valued index of E. Fadell and S. Husseini, *An ideal-valued cohomological
index theory with applications to Borsuk–Ulam and Bourgin–Yang theorems*, Ergodic Theory Dynam.
Systems 8* (1988), 73–85. A class that vanishes on `U_G` lifts to the cohomology of `X_G` relative
to `U_G`, and the relative cup product of two such classes lies in the cohomology of `X_G`
relative to `U_G ∪ V_G = X_G`, which is zero.
-/

noncomputable section

namespace TopComb.Height

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open TopComb.Postnikov (pull)
open scoped DirectSum

variable {X : Type} [TopologicalSpace X]

variable (X) in
/-- Cup product from the left with an element of total cohomology. -/
def totalCup : Total X →+ AddMonoid.End (Total X) :=
  DirectSum.toAddMonoid fun p => cupActionHom X p

theorem totalCup_of {p : ℕ} (a : H X p) :
    totalCup X (DirectSum.of (graded X) p a) = cupAction a :=
  DirectSum.toAddMonoid_of (β := graded X) _ p a

theorem totalCup_oneTotal : totalCup X (oneTotal X) = 1 := by
  rw [oneTotal, totalCup_of, cupAction_one]

/-- The elements of `degOneRing X` commute with cup products from the right. -/
theorem totalCup_apply_degOneRing (T : degOneRing X) (a : Total X) :
    totalCup X ((T : AddMonoid.End (Total X)) a) = T * totalCup X a := by
  obtain ⟨T, hT⟩ := T
  change totalCup X (T a) = T * totalCup X a
  induction hT using Subring.closure_induction generalizing a with
  | mem T h =>
    obtain ⟨c, rfl⟩ := h
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | of q b =>
      rw [cupAction_of rfl c b, totalCup_of, totalCup_of, cupAction_product]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add]
  | zero =>
    change totalCup X 0 = 0 * _
    rw [map_zero, zero_mul]
  | one => rw [one_mul]; rfl
  | add S T _ _ hS hT =>
    change totalCup X (S a + T a) = _
    rw [map_add, hS, hT, add_mul]
  | neg T _ hT =>
    change totalCup X (-T a) = _
    rw [map_neg, hT, neg_mul]
  | mul S T _ _ hS hT =>
    change totalCup X (S (T a)) = _
    rw [hS, hT, mul_assoc]

/-- `Height.cup_eq_zero_of_cover` for elements of total cohomology. -/
theorem totalCup_eq_zero_of_cover {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hc : A ∪ B = Set.univ) (a b : Total X)
    (ha : ∀ p, pull (ContinuousMap.subtypeVal A) R p (a p) = 0)
    (hb : ∀ q, pull (ContinuousMap.subtypeVal B) R q (b q) = 0) : totalCup X a b = 0 := by
  classical
  rw [← DirectSum.sum_support_of b, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← DirectSum.sum_support_of a, map_sum]
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans (Finset.sum_eq_zero fun p _ => ?_)
  rw [totalCup_of]
  refine (cupAction_of (X := X) rfl (a p) (b q)).trans ?_
  rw [cup_eq_zero_of_cover rfl hA hB hc _ _ (ha p) (hb q), map_zero]

end TopComb.Height

namespace TopComb.FadellHusseini

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Height MvPolynomial
open TopComb.Postnikov (pull)
open scoped DirectSum

variable {k : ℕ} {X : Type} [TopologicalSpace X] [MulAction (E2 k) X]
  [ContinuousConstSMul (E2 k) X]

/-- The Borel construction of an open invariant subset, as an open subset of `X_G`. -/
private theorem isOpen_range_incl {U : SubMulAction (E2 k) X} (hU : IsOpen (U : Set X)) :
    IsOpen (Set.range (borelMap (Volovikov.subMulActionIncl U))) :=
  (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl U hU).isOpen_range

/-- The value of `p ∈ index U` on `X_G` restricts to zero on `U_G`. -/
private theorem pull_evOne_eq_zero {U : SubMulAction (E2 k) X} (hU : IsOpen (U : Set X))
    {p : MvPolynomial (Fin k) F} (hp : p ∈ index U) (q : ℕ) :
    pull (ContinuousMap.subtypeVal (Set.range (borelMap (Volovikov.subMulActionIncl U)))) R q
      (evOne X p q) = 0 := by
  refine Volovikov.singularCohomologyMap_subtypeVal_range_borelMap_eq_zero U hU _ ?_
  rw [mem_index_iff_pullTotal] at hp
  have h : evOne X p = pullTotal (borelBaseProj (E2 k) X) (classOf p) := by
    rw [classOf, pullTotal_evalAt_oneTotal]
    rfl
  have h2 : pullTotal (borelMap (Volovikov.subMulActionIncl U)) (evOne X p) = 0 := by
    rw [h, ← pullTotal_comp, borelBaseProj_comp_borelMap, hp]
  have h3 := congrArg (fun z : Total _ => z q) h2
  simp only [pullTotal_apply, DirectSum.zero_apply] at h3
  exact h3

/-- **Additivity of the Fadell–Husseini index**, for polynomials: if `X` is the union of the open
invariant subsets `U` and `V`, then `p ∈ index U` and `q ∈ index V` give `p * q ∈ index X`. -/
theorem mul_mem_index_of_cover {U V : SubMulAction (E2 k) X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) (hc : ∀ x, x ∈ U ∨ x ∈ V) {p q : MvPolynomial (Fin k) F}
    (hp : p ∈ index U) (hq : q ∈ index V) : p * q ∈ index X := by
  rw [mem_index_iff]
  have h1 : evOne X (p * q) =
      (ev X p : AddMonoid.End (Total (borelSpace (E2 k) X))) (evOne X q) := by
    rw [evOne, map_mul]
    rfl
  have h2 : totalCup _ (evOne X p) =
      (ev X p : AddMonoid.End (Total (borelSpace (E2 k) X))) := by
    rw [evOne, totalCup_apply_degOneRing, totalCup_oneTotal, mul_one]
  rw [h1, ← h2]
  refine totalCup_eq_zero_of_cover (isOpen_range_incl hU) (isOpen_range_incl hV) ?_ _ _
    (pull_evOne_eq_zero hU hp) (pull_evOne_eq_zero hV hq)
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  rcases hc x with hx | hx
  · exact Or.inl ⟨borelMk (E2 k) e ⟨x, hx⟩, by simp⟩
  · exact Or.inr ⟨borelMk (E2 k) e ⟨x, hx⟩, by simp⟩

/-- **Additivity of the Fadell–Husseini index**: if `X` is the union of the open invariant subsets
`U` and `V`, then `index U * index V ≤ index X`. -/
theorem index_mul_le_of_cover {U V : SubMulAction (E2 k) X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) (hc : ∀ x, x ∈ U ∨ x ∈ V) :
    index (k := k) U * index V ≤ index X :=
  Ideal.mul_le.mpr fun _ hp _ hq => mul_mem_index_of_cover hU hV hc hp hq

/-- **The index form of the Bourgin–Yang theorem** for `(ℤ/2)^k`. Let continuous functions
`φⱼ : X → ℝ` transform by the characters `χ_{Sⱼ}`, and let `U` be an open invariant subset that
contains their common zeros. If `p ∈ index U`, then `p * ∏ⱼ ∑_{i ∈ Sⱼ} Xᵢ ∈ index X`. -/
theorem mul_euler_mem_index {N : ℕ} (χ : Fin N → Finset (Fin k)) (φ : Fin N → X → ℝ)
    (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : E2 k) x,
      φ j (g • x) = (-1) ^ (Multiplicative.toAdd (charOf (χ j) g)).val * φ j x)
    {U : SubMulAction (E2 k) X} (hU : IsOpen (U : Set X))
    (hzero : ∀ x, (∀ j, φ j x = 0) → x ∈ U) {p : MvPolynomial (Fin k) F} (hp : p ∈ index U) :
    p * ∏ j, ∑ i ∈ χ j, (MvPolynomial.X i : MvPolynomial (Fin k) F) ∈ index X := by
  let V : SubMulAction (E2 k) X :=
    { carrier := {x | ∃ j, φ j x ≠ 0}
      smul_mem' := fun g x ⟨j, hj⟩ => ⟨j, by
        rw [heq]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hj⟩ }
  have hV : IsOpen (V : Set X) := by
    have h : (V : Set X) = ⋃ j, {x | φ j x ≠ 0} := by
      ext x
      simp only [Set.mem_iUnion]
      rfl
    rw [h]
    exact isOpen_iUnion fun j => isOpen_ne_fun (hφ j) continuous_const
  have : ContinuousConstSMul (E2 k) V :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  refine mul_mem_index_of_cover hU hV (fun x => ?_) hp
    (euler_mem_index χ (fun j x => φ j x) (fun j => (hφ j).comp continuous_subtype_val)
      (fun j g x => heq j g x) fun x => x.2)
  by_cases h : ∀ j, φ j x = 0
  · exact Or.inl (hzero x h)
  · exact Or.inr (not_forall.mp h)

end TopComb.FadellHusseini
