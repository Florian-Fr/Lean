module

public import TopComb.Index.BoxComplex
public import TopComb.Kneser.ColorabilityDefect
public import TopComb.Kneser.Family
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# The box complex of a Kneser graph and the colorability defect

The colorability defect `cd(F)` of a family `F` of nonempty subsets of a finite set `α` (with
`|α| = n`) is `n − max{|A ∪ B| : no member of F lies in A or in B}`
(`isGreatest_card_union_colorabilityDefect`: this is the library's `colorabilityDefect 2 F`,
whose admissible pairs are disjoint). If `cd(F) ≥ e + 1`, there is an equivariant map
`Sᵉ → B₀(KG(F))` (`BoxComplex.coindexGE_kneserGraph`), the map of Dol'nikov's bound
`χ(KG(F)) ≥ cd(F)`, which Remark 4.7 of arXiv:2509.07247 uses to derive the zig-zag theorem of
Simonyi and Tardos (its Theorem 4.2).

The map: give the points of `α` distinct parameters `tₐ` and send `x ∈ Sᵉ ⊆ ℝ^{e+1}` to the
values `ℓₐ(x) = ∑ₖ xₖ tₐᵏ` of a nonzero polynomial of degree at most `e`, so at most `e` of them
vanish (`card_filter_sum_mul_pow_eq_zero_le`). The weight of a member `S` on the positive side is
`∏_{a ∈ S} max(ℓₐ(x), 0)` and on the negative side `∏_{a ∈ S} max(−ℓₐ(x), 0)`. A member with
positive weight on one side lies in `{ℓ > 0}`, one on the other side in `{ℓ < 0}`, so the two are
disjoint. Since `{ℓ > 0} ∪ {ℓ < 0}` has at least `n − e > n − cd(F)` points, one of the two sets
contains a member of `F`, and the total weight is positive.
-/

noncomputable section

open Finset Polynomial

namespace TopComb

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The colorability defect as printed: for a family `F` of nonempty sets, `n − cd(F)` is the
largest size of `A ∪ B` over all `A, B ⊆ α` (not necessarily disjoint) that contain no member of
`F` (`n = |α|`). -/
theorem isGreatest_card_union_colorabilityDefect {F : Set (Finset α)} (hF : ∅ ∉ F) :
    IsGreatest {k | ∃ A B : Finset α, (∀ S ∈ F, ¬ S ⊆ A ∧ ¬ S ⊆ B) ∧ (A ∪ B).card = k}
      (Fintype.card α - colorabilityDefect 2 F) := by
  obtain ⟨A, hA, hsum⟩ := exists_avoidingTupleOn_max 2 univ hF
  have h := maxAvoidingCardOn_add_defect 2 univ F
  change maxAvoidingCardOn 2 univ F + colorabilityDefect 2 F = (univ : Finset α).card at h
  rw [card_univ] at h
  constructor
  · refine ⟨A 0, A 1, fun S hS => ⟨hA.2.2 0 S hS, hA.2.2 1 S hS⟩, ?_⟩
    rw [card_union_of_disjoint (hA.2.1 0 1 (by decide))]
    rw [Fin.sum_univ_two] at hsum
    omega
  · rintro k ⟨A, B, hAB, rfl⟩
    have hle := sum_card_le_card_sub_colorabilityDefect (r := 2) (F := F) (A := ![A, B \ A])
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact disjoint_sdiff
        · exact disjoint_sdiff.symm
        · exact absurd rfl hij)
      (fun i S hS => by
        fin_cases i
        · exact (hAB S hS).1
        · exact fun h => (hAB S hS).2 (h.trans sdiff_subset))
    rw [Fin.sum_univ_two] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    rw [union_comm, ← card_sdiff_add_card]
    omega

omit [DecidableEq α] in
/-- The polynomial `∑ₖ xₖ tᵏ` with a nonzero coefficient vector `x ∈ ℝ^{e+1}` vanishes at most
at `e` of the distinct parameters `t a`. -/
theorem card_filter_sum_mul_pow_eq_zero_le {e : ℕ} {t : α → ℝ} (ht : Function.Injective t)
    {x : Fin (e + 1) → ℝ} (hx : x ≠ 0) :
    (univ.filter fun a => ∑ k, x k * t a ^ (k : ℕ) = 0).card ≤ e := by
  set P : ℝ[X] := ∑ k : Fin (e + 1), C (x k) * Polynomial.X ^ (k : ℕ) with hP
  have heval (s : ℝ) : P.eval s = ∑ k, x k * s ^ (k : ℕ) := by
    simp [hP, eval_finsetSum]
  have hcoeff (j : Fin (e + 1)) : P.coeff j = x j := by
    rw [hP, finsetSum_coeff, Fintype.sum_eq_single j]
    · simp
    · intro k hk
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (Fin.ext h.symm) hk
      · rfl
  have hP0 : P ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    intro h
    exact hj (by rw [← hcoeff j, h, coeff_zero])
  have hdeg : P.natDegree ≤ e := natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.isLt)
  calc (univ.filter fun a => ∑ k, x k * t a ^ (k : ℕ) = 0).card
      = ((univ.filter fun a => ∑ k, x k * t a ^ (k : ℕ) = 0).image t).card :=
        (card_image_of_injective _ ht).symm
    _ ≤ P.roots.toFinset.card := card_le_card fun s hs => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
        rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, heval]
        exact (mem_filter.1 ha).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ e := hdeg

namespace BoxComplex

open Examples

/-- **The box complex of a Kneser graph.** For a family `F` of nonempty subsets of `α` with
colorability defect `cd(F) ≥ e + 1`, there is an equivariant map `Sᵉ → B₀(KG(F))`. With
`e + 1 = cd(F) = c` this is the map `S^{c−1} → B₀(KG(F))` of Remark 4.7 of arXiv:2509.07247. -/
theorem coindexGE_kneserGraph {F : Set (Finset α)} [Fintype F] (hF : ∅ ∉ F) {e : ℕ}
    (he : e + 1 ≤ colorabilityDefect 2 F) : CoindexGE (involution (kneserGraph F)) e := by
  classical
  set t : α → ℝ := fun a => ((Fintype.equivFin α a : ℕ) : ℝ) with ht_def
  have ht : Function.Injective t := fun a b h =>
    (Fintype.equivFin α).injective (Fin.ext (by
      have h' : ((Fintype.equivFin α a : ℕ) : ℝ) = (Fintype.equivFin α b : ℕ) := h
      exact_mod_cast h'))
  -- the values `ℓₐ(x)`
  set ℓ : α → Sphere e → ℝ := fun a x => ∑ k, x.val k * t a ^ (k : ℕ) with hℓ
  have hℓc (a : α) : Continuous (ℓ a) := by
    simp only [hℓ]
    fun_prop
  have hℓneg (a : α) (x : Sphere e) : ℓ a (-x) = -ℓ a x := by
    simp [hℓ, ← Finset.sum_neg_distrib, neg_mul]
  -- the weights of a member on the two sides
  set wp : F → Sphere e → ℝ := fun S x => ∏ a ∈ S.val, max (ℓ a x) 0 with hwp
  set wn : F → Sphere e → ℝ := fun S x => ∏ a ∈ S.val, max (-ℓ a x) 0 with hwn
  have hwp0 (S : F) (x : Sphere e) : 0 ≤ wp S x := prod_nonneg fun _ _ => le_max_right _ _
  have hwn0 (S : F) (x : Sphere e) : 0 ≤ wn S x := prod_nonneg fun _ _ => le_max_right _ _
  have hwpneg (S : F) (x : Sphere e) : wp S (-x) = wn S x := by
    simp only [hwp, hwn, hℓneg]
  have hwnneg (S : F) (x : Sphere e) : wn S (-x) = wp S x := by
    simp only [hwp, hwn, hℓneg, neg_neg]
  have hwp_pos {S : F} {x : Sphere e} (h : wp S x ≠ 0) : ∀ a ∈ S.val, 0 < ℓ a x := by
    intro a ha
    by_contra! hle
    exact h (prod_eq_zero ha (max_eq_right hle))
  have hwn_pos {S : F} {x : Sphere e} (h : wn S x ≠ 0) : ∀ a ∈ S.val, ℓ a x < 0 := by
    intro a ha
    by_contra! hle
    exact h (prod_eq_zero ha (max_eq_right (by linarith)))
  -- the total weight is positive
  set W : Sphere e → ℝ := fun x => ∑ S : F, (wp S x + wn S x) with hW
  have hWpos (x : Sphere e) : 0 < W x := by
    have hx : (fun k => x.val k) ≠ 0 := by
      intro h
      have hx1 := x.property
      have : x.val = 0 := by ext k; exact congrFun h k
      simp [this] at hx1
    have hZ := card_filter_sum_mul_pow_eq_zero_le ht hx
    set P := univ.filter fun a => 0 < ℓ a x
    set N := univ.filter fun a => ℓ a x < 0
    have hPN : P ∪ N = univ.filter fun a => ¬ ℓ a x = 0 := by
      ext a
      simp only [P, N, mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
    have hcard := card_filter_add_card_filter_not (s := (univ : Finset α))
      (fun a => ℓ a x = 0)
    rw [← hPN, card_univ] at hcard
    have hZ' : (univ.filter fun a => ℓ a x = 0).card ≤ e := hZ
    -- some member lies in `P` or in `N`
    have hmem : ∃ S ∈ F, S ⊆ P ∨ S ⊆ N := by
      by_contra! h
      have hle := (isGreatest_card_union_colorabilityDefect hF).2
        ⟨P, N, fun S hS => ⟨(h S hS).1, (h S hS).2⟩, rfl⟩
      have := colorabilityDefect_le_card 2 F
      omega
    obtain ⟨S, hS, hSPN⟩ := hmem
    have hpos : 0 < wp ⟨S, hS⟩ x + wn ⟨S, hS⟩ x := by
      rcases hSPN with hSP | hSN
      · have : 0 < wp ⟨S, hS⟩ x := prod_pos fun a ha =>
          lt_max_of_lt_left (mem_filter.1 (hSP ha)).2
        linarith [hwn0 ⟨S, hS⟩ x]
      · have : 0 < wn ⟨S, hS⟩ x := prod_pos fun a ha =>
          lt_max_of_lt_left (neg_pos.2 (mem_filter.1 (hSN ha)).2)
        linarith [hwp0 ⟨S, hS⟩ x]
    exact hpos.trans_le (single_le_sum (f := fun S : F => wp S x + wn S x)
      (fun S _ => add_nonneg (hwp0 S x) (hwn0 S x)) (mem_univ _))
  have hWneg (x : Sphere e) : W (-x) = W x := by
    simp only [hW, hwpneg, hwnneg, add_comm]
  -- the point of `B₀(KG(F))`
  let q (x : Sphere e) : Signed.Label F → ℝ :=
    Sum.elim (fun S => wp S x / W x) (fun S => wn S x / W x)
  -- members of different signs are disjoint and distinct
  have hadj {S T : F} {x : Sphere e} (hS : wp S x ≠ 0) (hT : wn T x ≠ 0) :
      (kneserGraph F).Adj S T := by
    have hd : Disjoint S.val T.val := disjoint_left.2 fun a ha hb =>
      lt_asymm (hwp_pos hS a ha) (hwn_pos hT a hb)
    refine ⟨fun h => hF ?_, hd⟩
    have : S.val = ∅ := disjoint_self.1 (h ▸ hd)
    exact this ▸ S.property
  have hq (x : Sphere e) : q x ∈ FlagComplex.points (graph (kneserGraph F)) := by
    refine ⟨⟨fun l => ?_, ?_⟩, fun l m hl hm => ?_⟩
    · rcases l with S | S
      · exact div_nonneg (hwp0 S x) (hWpos x).le
      · exact div_nonneg (hwn0 S x) (hWpos x).le
    · rw [Fintype.sum_sum_type]
      simp only [q, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← sum_add_distrib]
      exact div_self (hWpos x).ne'
    · rcases l with S | S <;> rcases m with T | T
      · exact trivial
      · exact hadj (div_ne_zero_iff.1 hl).1 (div_ne_zero_iff.1 hm).1
      · exact (hadj (div_ne_zero_iff.1 hm).1 (div_ne_zero_iff.1 hl).1).symm
      · exact trivial
  have hcont : Continuous fun x : Sphere e => q x := by
    refine continuous_pi fun l => ?_
    have hWc : Continuous W := continuous_finsetSum _ fun S _ =>
      (continuous_finsetProd _ fun a _ => (hℓc a).max continuous_const).add
        (continuous_finsetProd _ fun a _ => (hℓc a).neg.max continuous_const)
    rcases l with S | S
    · exact (continuous_finsetProd _ fun a _ => (hℓc a).max continuous_const).div hWc
        fun x => (hWpos x).ne'
    · exact (continuous_finsetProd _ fun a _ => (hℓc a).neg.max continuous_const).div hWc
        fun x => (hWpos x).ne'
  refine ⟨⟨fun x => ⟨q x, hq x⟩, hcont.subtype_mk _⟩, fun x => Subtype.ext (funext fun l => ?_)⟩
  rcases l with S | S
  · change q (-x) (.inl S) = q x (.inr S)
    simp only [q, Sum.elim_inl, Sum.elim_inr, hwpneg, hWneg]
  · change q (-x) (.inr S) = q x (.inl S)
    simp only [q, Sum.elim_inl, Sum.elim_inr, hwnneg, hWneg]

end BoxComplex

end TopComb
