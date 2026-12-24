module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.LinearCombination
public import TopComb.BurnsideRing.Congruences

/-!
# Products over larger subgroups in the Burnside ring

Let `G` be a finite commutative group and `P` a function on the subgroups of `G` with values prime
to the order of `G`. Suppose that `H ↦ ± ∏_{L ⊇ H} P(L)` is the function of marks of an element of
the Burnside ring. Then `P(K) ≡ ± 1` modulo `|G / K|` for all `K`.

* `TopComb.BurnsideRing.mark_modEq_one`: an element whose marks at the groups `L ⊋ K` are congruent
  to one modulo `|WK|` has this property at `K`;
* `TopComb.BurnsideRing.exists_unit_modEq_of_mark_eq_prod`: the statement above.
-/

@[expose] public section

open MulAction

namespace TopComb.BurnsideRing

/-- If the marks of `x` at all groups `L` larger than `K` are congruent to one modulo `|WK|`, then
the mark of `x` at `K` is congruent to one modulo `|WK|`. -/
theorem mark_modEq_one {G : Type*} [Group G] [Finite G] {K : Subgroup G} {x : BurnsideRing G}
    (h : ∀ L, K < L → mark L x ≡ 1 [ZMOD Nat.card K.WeylGroup]) :
    mark K x ≡ 1 [ZMOD Nat.card K.WeylGroup] := by
  classical
  have := Fintype.ofFinite K.WeylGroup
  have h1 := dressCongruences_ghostHom x K
  rw [finsum_eq_sum_of_fintype] at h1
  simp only [ghostHom_apply_mk] at h1
  have h2 : ∑ w ∈ Finset.univ.erase (1 : K.WeylGroup),
      mark (weylPreimage K (Subgroup.zpowers w)) x =
      ∑ w ∈ Finset.univ.erase (1 : K.WeylGroup),
        (mark (weylPreimage K (Subgroup.zpowers w)) x - 1) + (Nat.card K.WeylGroup - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_one, Nat.cast_pred Nat.card_pos,
      sub_add_cancel]
  have h3 : (Nat.card K.WeylGroup : ℤ) ∣ ∑ w ∈ Finset.univ.erase (1 : K.WeylGroup),
      (mark (weylPreimage K (Subgroup.zpowers w)) x - 1) := by
    refine Finset.dvd_sum fun w hw ↦ (Int.modEq_iff_dvd.1 (h _ ?_).symm)
    refine lt_of_le_of_ne (le_weylPreimage K _) (weylPreimage_ne K ?_).symm
    rw [Ne, Subgroup.zpowers_eq_bot]
    exact (Finset.mem_erase.1 hw).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K.WeylGroup)),
    Subgroup.zpowers_one_eq_bot, weylPreimage_bot, h2, add_left_comm, dvd_add_right h3,
    show mark K x + ((Nat.card K.WeylGroup : ℤ) - 1) =
      (mark K x - 1) + Nat.card K.WeylGroup by ring,
    dvd_add_left (dvd_refl _)] at h1
  exact (Int.modEq_iff_dvd.2 h1).symm

variable {G : Type*} [CommGroup G] [Finite G]

/-- For a commutative group, `φ_H[G/L] = |G/L|` if `H ⊆ L`. -/
theorem mark_orbitClass_mk_of_le {H L : Subgroup G} (h : H ≤ L) :
    mark H (orbitClass (OrbitType.mk L)) = (Nat.card (G ⧸ L) : ℤ) := by
  rw [mark_orbitClass, markBasis_mk, Nat.cast_inj]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ ?_)
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [mem_fixedPointsSet_iff]
  intro k hk
  refine QuotientGroup.eq.2 ?_
  change (k * g)⁻¹ * g ∈ L
  rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]
  exact inv_mem (h hk)

/-- For a commutative group, `|WK| = |G / K|`. -/
theorem card_weylGroup_of_comm (K : Subgroup G) :
    Nat.card K.WeylGroup = Nat.card (G ⧸ K) := by
  exact_mod_cast (markBasis_mk_self K).symm.trans
    ((mark_orbitClass K _).symm.trans (mark_orbitClass_mk_of_le le_rfl))

/-- For a commutative group, `φ_H[G/L] = 0` if `H ⊈ L`. -/
theorem mark_orbitClass_mk_of_not_le {H L : Subgroup G} (h : ¬H ≤ L) :
    mark H (orbitClass (OrbitType.mk L)) = 0 := by
  rw [mark_orbitClass, markBasis_mk, Nat.cast_eq_zero, Nat.card_eq_zero]
  refine .inl ⟨fun x ↦ h ?_⟩
  obtain ⟨x, hx⟩ := x
  induction x using QuotientGroup.induction_on with | H g => ?_
  intro k hk
  have h1 := QuotientGroup.eq.1 ((mem_fixedPointsSet_iff.1 hx) k hk)
  change (k * g)⁻¹ * g ∈ L at h1
  rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul] at h1
  exact (inv_mem_iff (H := L)).1 h1

omit [Finite G] in
open scoped Classical in
/-- There are signs `δ` with `∏_{M ⊇ L} δ(M) = ε(L)` for all `L`. -/
theorem exists_prod_units_eq [Fintype (Subgroup G)] (ε : Subgroup G → ℤˣ) :
    ∃ δ : Subgroup G → ℤˣ, ∀ L, ∏ M with L ≤ M, δ M = ε L := by
  let δ : Subgroup G → ℤˣ := WellFoundedGT.fix fun L ih ↦
    ε L * (∏ M : {M // L < M}, ih M.1 M.2)⁻¹
  have h1 (L) : δ L = ε L * (∏ M : {M // L < M}, δ M.1)⁻¹ := WellFoundedGT.fix_eq _ L
  refine ⟨δ, fun L ↦ ?_⟩
  have h2 : Finset.univ.filter (L ≤ ·) = insert L (Finset.univ.filter (L < ·)) := by
    ext M
    simp [le_iff_eq_or_lt, eq_comm]
  rw [h2, Finset.prod_insert (by simp), h1 L, ← Finset.prod_subtype_eq_prod_filter,
    Finset.subtype_univ, inv_mul_cancel_right]

open scoped Classical in
/-- Let `G` be a finite commutative group and `P` a function on the subgroups with values prime to
`|G|`. If `H ↦ ε(H) ∏_{L ⊇ H} P(L)` is the function of marks of an element of the Burnside ring for
signs `ε(H)`, then `P(K) ≡ ± 1` modulo `|G / K|` for all `K`. -/
theorem exists_unit_modEq_of_mark_eq_prod [Fintype (Subgroup G)] {P : Subgroup G → ℤ}
    (hP : ∀ L, IsCoprime (P L) (Nat.card G)) (ε : Subgroup G → ℤˣ) (a : BurnsideRing G)
    (ha : ∀ H, mark H a = ε H * ∏ L with H ≤ L, P L) (K : Subgroup G) :
    ∃ δ : ℤˣ, P K ≡ δ [ZMOD Nat.card (G ⧸ K)] := by
  obtain ⟨δ, hδ⟩ := exists_prod_units_eq (fun L ↦ (ε L)⁻¹)
  refine ⟨δ K, ?_⟩
  have hN (L : Subgroup G) : ((Nat.card (G ⧸ L) : ℕ) : ℤ) ∣ Nat.card G :=
    Int.natCast_dvd_natCast.2 (Subgroup.card_quotient_dvd_card L)
  induction K using WellFoundedGT.induction with | ind K ih => ?_
  -- multiples of `|G / L|` which change `P(L)` to a sign modulo `|G|`
  have h1 (L) (hL : K < L) : ∃ k : ℤ, P L * (1 + k * Nat.card (G ⧸ L)) ≡ δ L
      [ZMOD Nat.card G] := by
    obtain ⟨u, v, huv⟩ := hP L
    obtain ⟨w, hw⟩ := (ih L hL).dvd
    refine ⟨u * w, Int.modEq_iff_dvd.2 ?_⟩
    refine ⟨v * (δ L - P L), ?_⟩
    linear_combination (δ L - P L : ℤ) * (-huv) + (P L * u : ℤ) * hw
  choose! k hk using h1
  let b := a * ∏ L with K < L, (1 + k L • orbitClass (OrbitType.mk L))
  have hb (H) : mark H b = ε H * (∏ L with H ≤ L, P L) *
      ∏ L with K < L, (if H ≤ L then 1 + k L * Nat.card (G ⧸ L) else 1) := by
    rw [map_mul, ha, map_prod]
    refine congrArg _ (Finset.prod_congr rfl fun L _ ↦ ?_)
    rw [map_add, map_one, map_zsmul, smul_eq_mul]
    split_ifs with h
    · rw [mark_orbitClass_mk_of_le h]
    · rw [mark_orbitClass_mk_of_not_le h, mul_zero, add_zero]
  have hprod {S : Finset (Subgroup G)} (hS : ∀ L ∈ S, K < L) :
      ∏ L ∈ S, P L * (1 + k L * Nat.card (G ⧸ L)) ≡ ∏ L ∈ S, (δ L : ℤ) [ZMOD Nat.card G] := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert L S hLS ih' =>
      rw [Finset.prod_insert hLS, Finset.prod_insert hLS]
      exact (hk L (hS L (Finset.mem_insert_self _ _))).mul
        (ih' fun M hM ↦ hS M (Finset.mem_insert_of_mem hM))
  have hεδ (H) : (ε H : ℤ) * ∏ L with H ≤ L, (δ L : ℤ) = 1 := by
    rw [← Units.coe_prod, hδ, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hW : Nat.card K.WeylGroup = Nat.card (G ⧸ K) := card_weylGroup_of_comm K
  have h2 : mark K b ≡ 1 [ZMOD Nat.card K.WeylGroup] := by
    refine mark_modEq_one fun H hH ↦ ?_
    rw [hW]
    refine Int.ModEq.of_dvd (hN K) ?_
    rw [← hεδ H, hb, mul_assoc]
    refine Int.ModEq.mul_left _ ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_filter,
      Finset.filter_congr (q := (H ≤ ·)) fun L _ ↦
        (and_iff_right_iff_imp.2 fun h ↦ hH.trans_le h : K < L ∧ H ≤ L ↔ H ≤ L),
      ← Finset.prod_mul_distrib]
    exact hprod fun L hL ↦ hH.trans_le (Finset.mem_filter.1 hL).2
  have h3 : Finset.univ.filter (K ≤ ·) = insert K (Finset.univ.filter (K < ·)) := by
    ext M
    simp [le_iff_eq_or_lt, eq_comm]
  have h4 := hεδ K
  have h5 := hprod (S := Finset.univ.filter (K < ·)) fun L hL ↦ (Finset.mem_filter.1 hL).2
  rw [hb, h3, Finset.prod_insert (by simp), Finset.prod_congr (g := fun L ↦
    1 + k L * Nat.card (G ⧸ L)) rfl fun L hL ↦ ite_eq_left (Finset.mem_filter.1 hL).2.le, hW,
    mul_assoc, mul_assoc, ← Finset.prod_mul_distrib] at h2
  rw [h3, Finset.prod_insert (by simp)] at h4
  have h6 := (((h5.of_dvd (hN K)).mul_left (P K)).mul_left (ε K)).symm.trans h2
  have h7 := h6.mul_left (δ K : ℤ)
  have h8 : (δ K : ℤ) * (ε K * (P K * ∏ L with K < L, (δ L : ℤ))) = P K := by
    linear_combination P K * h4
  rwa [h8, mul_one] at h7

end TopComb.BurnsideRing
