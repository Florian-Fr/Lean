module

public import TopComb.BurnsideRingLie.RotationGroup.FiniteWeylGroups
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylComponents

/-!
# The Burnside ring of `SO(3)`: the congruences

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(5.11), Exercise 2 (p. 259): the image
of `A(SO(3))` in the ring `C(SO(3))` of continuous functions `φ(SO(3)) → ℤ`.

* `relIndex_weylPreimage`: a subgroup `L` of `NH/H` has the order `|K/H|` for its preimage `K`;
* `finsum_weylSpanClass_of_card_one`, `finsum_weylSpanClass_of_card_two`: the left-hand side
  `∑ n(H, K) z(K)` of the congruence for `H` if `|NH/H|` is `1` or `2`;
* `finsum_weylSpanClass_dihedral_two`: for `H = D₂` it is `z(D₂) + 2 z(T) + 3 z(D₄)`;
* `mem_range_ghost_SO3_iff`: the congruences which describe `A(SO(3))`;
* `eventually_apply_dihedral_eq`: `z(D_n) = z(O(2))` for all large `n`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology
open scoped Pointwise

namespace TopComb

/-! ### Small groups `NH/H` -/

/-- If `K` is the preimage in `NH` of the subgroup `L` of `NH/H`, then `|K/H| = |L|`. -/
theorem relIndex_weylPreimage {G : Type*} [Group G] (H : Subgroup G)
    (L : Subgroup (NormalizerQuotient H)) : H.relIndex (weylPreimage H L) = Nat.card L := by
  let N := Subgroup.normalizer (H : Set G)
  let q : N →* NormalizerQuotient H := QuotientGroup.mk' (H.subgroupOf N)
  have h1 : (H.subgroupOf N).map N.subtype = H :=
    Subgroup.map_subgroupOf_eq_of_le Subgroup.le_normalizer
  have h2 : weylPreimage H L = (L.comap q).map N.subtype := rfl
  have h3 : H.subgroupOf N = (⊥ : Subgroup (NormalizerQuotient H)).comap q :=
    (QuotientGroup.ker_mk' (H.subgroupOf N)).symm
  have h4 : H.relIndex (weylPreimage H L) = (H.subgroupOf N).relIndex (L.comap q) := by
    rw [h2, ← Subgroup.relIndex_map_map_of_injective _ _ N.subtype_injective, h1]
  refine h4.trans ((congrArg (fun K : Subgroup N => K.relIndex (L.comap q)) h3).trans ?_)
  rw [Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _),
    Subgroup.relIndex_bot_left]

section SmallWeylGroups

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H N : SubgroupSpace G}
  (hH : Finite (NormalizerQuotient H.toSubgroup)) (z : finiteWeylClasses G → ℤ)
  {c d : finiteWeylClasses G}

/-- The congruence for a group `H` with `NH = H` contains only the value `z(H)`. -/
theorem finsum_weylSpanClass_of_card_one (h1 : Nat.card (NormalizerQuotient H.toSubgroup) = 1)
    (hc : c.1 = .mk H) :
    ∑ᶠ w : NormalizerQuotient H.toSubgroup, z (weylSpanClass hG H hH w) = z c := by
  have := (Nat.card_eq_one_iff_unique.mp h1).1
  rw [finsum_eq_single _ 1 fun w hw => absurd (Subsingleton.elim w 1) hw]
  exact congrArg z (Subtype.ext ((congrArg _ H.weylSpan_one).trans hc.symm))

/-- The left-hand side of the congruence for a group `H` with `|NH/H| = 2` is `z(H) + z(NH)`. -/
theorem finsum_weylSpanClass_of_card_two (h2 : Nat.card (NormalizerQuotient H.toSubgroup) = 2)
    (hN : N.toSubgroup = Subgroup.normalizer (H.toSubgroup : Set G)) (hc : c.1 = .mk H)
    (hd : d.1 = .mk N) :
    ∑ᶠ w : NormalizerQuotient H.toSubgroup, z (weylSpanClass hG H hH w) = z c + z d := by
  classical
  have := Fintype.ofFinite (NormalizerQuotient H.toSubgroup)
  obtain ⟨w, hw⟩ : ∃ w : NormalizerQuotient H.toSubgroup, w ≠ 1 := by
    by_contra! h
    have h3 := Nat.card_eq_one_iff_exists.mpr ⟨1, h⟩
    lia
  have hu : (Finset.univ : Finset (NormalizerQuotient H.toSubgroup)) = {1, w} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_pair hw.symm, ← Nat.card_eq_fintype_card, h2]
  have hz : Subgroup.zpowers w = ⊤ := by
    have : Fact (Nat.card (NormalizerQuotient H.toSubgroup)).Prime := ⟨h2 ▸ Nat.prime_two⟩
    exact zpowers_eq_top_of_prime_card rfl hw
  have hs : H.weylSpan w = N := SubgroupSpace.toSubgroup_injective (by
    rw [H.toSubgroup_weylSpan, hz, hN]
    ext x
    rw [SubgroupSpace.mem_weylPreimage_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subgroup.mem_top _⟩⟩)
  rw [finsum_eq_sum_of_fintype, hu, Finset.sum_pair hw.symm]
  exact congrArg₂ (· + ·) (congrArg z (Subtype.ext ((congrArg _ H.weylSpan_one).trans hc.symm)))
    (congrArg z (Subtype.ext ((congrArg _ hs).trans hd.symm)))

end SmallWeylGroups

/-- In a group of order `6` without elements of order `6` there are three elements of order `2` and
two elements of order `3`. -/
theorem sum_eq_of_card_six {W : Type*} [Group W] [Fintype W] (h6 : Nat.card W = 6)
    (hne : ∀ w : W, orderOf w ≠ 6) {f : W → ℤ} {a b c : ℤ} (h1 : f 1 = a)
    (h2 : ∀ w, orderOf w = 3 → f w = b) (h3 : ∀ w, orderOf w = 2 → f w = c) :
    ∑ w, f w = a + 2 * b + 3 * c := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := W) 3 (by rw [h6]; norm_num)
  let S := Subgroup.zpowers x
  have hS : Nat.card S = 3 := (Nat.card_zpowers x).trans hx
  have hSi : S.index = 2 := by
    have := Subgroup.card_mul_index S
    rw [hS, h6] at this
    lia
  have hf (w : W) : f w = c + (if w ∈ S then b - c else 0) + if w = 1 then a - b else 0 := by
    by_cases hw1 : w = 1
    · rw [ite_eq_left (hw1 ▸ one_mem S), ite_eq_left hw1, hw1, h1]
      ring
    by_cases hw : w ∈ S
    · have h4 : orderOf w ∣ 3 := hS ▸ Subgroup.orderOf_dvd_natCard S hw
      have h5 := (Nat.dvd_prime Nat.prime_three).mp h4
      rw [orderOf_eq_one_iff] at h5
      rw [ite_eq_left hw, ite_eq_right hw1, h2 w (h5.resolve_left hw1)]
      ring
    · have h4 : orderOf w ∣ 6 := h6 ▸ orderOf_dvd_natCard w
      have h5 : orderOf w ≠ 3 := fun h => hw (by
        have h6 : w = w ^ 2 * w ^ 2 := by
          rw [← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ, ← h, pow_orderOf_eq_one, one_mul]
        rw [h6]
        exact mul_mem (Subgroup.sq_mem_of_index_two hSi w) (Subgroup.sq_mem_of_index_two hSi w))
      have h7 : orderOf w = 2 := by
        have h8 := hne w
        have h9 : orderOf w ≠ 1 := fun h => hw1 (orderOf_eq_one_iff.mp h)
        have h10 := Nat.le_of_dvd (by norm_num) h4
        interval_cases orderOf w <;> lia
      rw [ite_eq_right hw, ite_eq_right hw1, h3 w h7]
      ring
  have hcS : (Finset.univ.filter (· ∈ S)).card = 3 := by
    rw [← hS, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_congr rfl fun w _ => hf w, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_ite_eq' Finset.univ (1 : W), ← Finset.sum_filter,
    Finset.sum_const, hcS, Finset.card_univ, ← Nat.card_eq_fintype_card, h6]
  simp only [Finset.mem_univ, ite_true, nsmul_eq_mul]
  push_cast
  ring

namespace RotationGroup

open WeylSubgroup

/-! ### The groups between `D₂` and its normalizer -/

private lemma perm_four_pow (σ : Equiv.Perm (Fin 4)) : σ ^ 3 = 1 ∨ σ ^ 4 = 1 := by
  revert σ
  decide

section DihedralTwo

variable {H : SubgroupSpace SO3} {g : SO3}
  (hg : MulAut.conj g • H.toSubgroup = dihedralRotations 2)

include hg

lemma nonempty_normalizer_mulEquiv_of_conj :
    Nonempty (Subgroup.normalizer (H.toSubgroup : Set SO3) ≃* Equiv.Perm (Fin 4)) := by
  have h1 : MulAut.conj g • Subgroup.normalizer (H.toSubgroup : Set SO3) = octahedralRotations := by
    rw [← normalizer_conj_smul, hg, normalizer_dihedralRotations_two]
  obtain ⟨e⟩ := nonempty_octahedral_mulEquiv
  rw [← h1] at e
  exact ⟨(Subgroup.equivSMul (MulAut.conj g) _).trans e⟩

lemma card_of_conj_dihedral_two : Nat.card H.toSubgroup = 4 := by
  rw [← card_conj_smul g, hg]
  exact card_dihedralRotations two_pos

lemma card_normalizerQuotient_of_conj : Nat.card (NormalizerQuotient H.toSubgroup) = 6 := by
  obtain ⟨e⟩ := nonempty_normalizer_mulEquiv_of_conj hg
  refine relIndex_of_card Subgroup.le_normalizer (by norm_num) (card_of_conj_dihedral_two hg) ?_
  rw [Nat.card_congr e.toEquiv, natCard_perm_four]

lemma card_weylPreimage_of_conj (w : NormalizerQuotient H.toSubgroup) :
    Nat.card (weylPreimage H.toSubgroup (Subgroup.zpowers w)) = 4 * orderOf w := by
  have h := Subgroup.relIndex_mul_relIndex ⊥ H.toSubgroup
    (weylPreimage H.toSubgroup (Subgroup.zpowers w)) bot_le (le_weylPreimage _ _)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, card_of_conj_dihedral_two hg,
    relIndex_weylPreimage, Nat.card_zpowers] at h
  exact h.symm

/-- `NH/H` has no element of order `6` for a conjugate `H` of `D₂`. -/
lemma orderOf_ne_six (w : NormalizerQuotient H.toSubgroup) : orderOf w ≠ 6 := by
  obtain ⟨e⟩ := nonempty_normalizer_mulEquiv_of_conj hg
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  have key {k : ℕ} (h : e n ^ k = 1) : orderOf (n : NormalizerQuotient H.toSubgroup) ∣ k := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← QuotientGroup.mk_pow, e.injective ((map_pow e n k).trans (h.trans (map_one e).symm)),
      QuotientGroup.mk_one]
  intro h6
  rcases perm_four_pow (e n) with h | h
  · have := key h
    rw [h6] at this
    norm_num at this
  · have := key h
    rw [h6] at this
    norm_num at this

/-- If `w ∈ NH/H` has order `2` for a conjugate `H` of `D₂`, then `⟨w⟩H` is conjugate to `D₄`. -/
lemma exists_conj_weylPreimage_of_orderOf_two {w : NormalizerQuotient H.toSubgroup}
    (hw : orderOf w = 2) : ∃ k : SO3,
      MulAut.conj k • weylPreimage H.toSubgroup (Subgroup.zpowers w) = dihedralRotations 4 := by
  have hc := card_weylPreimage_of_conj hg w
  rw [hw] at hc
  have := finite_of_natCard_eq (by norm_num) hc
  rcases finite_cases (weylPreimage H.toSubgroup (Subgroup.zpowers w)) with
    ⟨n, hn, k, hk⟩ | ⟨n, hn, k, hk⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · -- the group is not cyclic, since it contains `H`
    refine (not_isCyclic_dihedralRotations le_rfl ?_).elim
    have h1 : IsCyclic (weylPreimage H.toSubgroup (Subgroup.zpowers w)) :=
      (Subgroup.equivSMul (MulAut.conj k) _).isCyclic.mpr (hk ▸ isCyclic_cyclicRotations n)
    have h2 : IsCyclic H.toSubgroup :=
      isCyclic_of_injective _ (Subgroup.inclusion_injective
        (le_weylPreimage H.toSubgroup (Subgroup.zpowers w)))
    exact hg ▸ (Subgroup.equivSMul (MulAut.conj g) H.toSubgroup).isCyclic.mp h2
  · have h1 := card_conj_smul k (weylPreimage H.toSubgroup (Subgroup.zpowers w))
    rw [hk, hc, card_dihedralRotations (by lia)] at h1
    obtain rfl : n = 4 := by lia
    exact ⟨k, hk⟩
  all_goals
    rw [hc] at h
    norm_num at h

/-- If `w ∈ NH/H` has order `3` for a conjugate `H` of `D₂`, then `⟨w⟩H` is conjugate to the
tetrahedral group. -/
lemma exists_conj_weylPreimage_of_orderOf_three {w : NormalizerQuotient H.toSubgroup}
    (hw : orderOf w = 3) : ∃ k : SO3,
      MulAut.conj k • weylPreimage H.toSubgroup (Subgroup.zpowers w) = tetrahedralRotations := by
  obtain ⟨e⟩ := nonempty_normalizer_mulEquiv_of_conj hg
  let K := weylPreimage H.toSubgroup (Subgroup.zpowers w)
  have hc : Nat.card K = 12 := by rw [card_weylPreimage_of_conj hg w, hw]
  have := finite_of_natCard_eq (by norm_num) hc
  have hle : K ≤ Subgroup.normalizer (H.toSubgroup : Set SO3) := fun x hx =>
    (SubgroupSpace.mem_weylPreimage_iff.mp hx).1
  let K' : Subgroup (Equiv.Perm (Fin 4)) :=
    (K.subgroupOf (Subgroup.normalizer (H.toSubgroup : Set SO3))).map e.toMonoidHom
  let e' : K ≃* K' := (Subgroup.subgroupOfEquivOfLe hle).symm.trans
    (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective)
  have hK' : K' = alternatingGroup (Fin 4) := by
    refine Equiv.Perm.eq_alternatingGroup_of_index_eq_two ?_
    have h1 := Subgroup.card_mul_index K'
    rw [← Nat.card_congr e'.toEquiv, hc, natCard_perm_four] at h1
    lia
  obtain ⟨t⟩ := nonempty_tetrahedral_mulEquiv
  exact exists_conj_of_mulEquiv (isClosed_of_finite K) (isClosed_of_finite tetrahedralRotations)
    ((e'.trans (MulEquiv.subgroupCongr hK')).trans t.symm)

/-- **The congruence for `D₂`**: for a conjugate `H` of `D₂` the left-hand side of the congruence is
`z(D₂) + 2 z(T) + 3 z(D₄)`. -/
theorem finsum_weylSpanClass_dihedral_two (hH : Finite (NormalizerQuotient H.toSubgroup))
    (z : finiteWeylClasses SO3 → ℤ) :
    ∑ᶠ w : NormalizerQuotient H.toSubgroup,
      z (weylSpanClass isFiniteDimRealLieGroup_SO3 H hH w) =
        z (cls (.dihedral 2 le_rfl)) + 2 * z (cls .tetrahedral) +
          3 * z (cls (.dihedral 4 (by norm_num))) := by
  have := Fintype.ofFinite (NormalizerQuotient H.toSubgroup)
  rw [finsum_eq_sum_of_fintype]
  refine sum_eq_of_card_six (card_normalizerQuotient_of_conj hg) (orderOf_ne_six hg) ?_ ?_ ?_
  · exact congrArg z (Subtype.ext ((congrArg _ H.weylSpan_one).trans (mk_eq_mk_of_conj hg)))
  · intro w hw
    obtain ⟨k, hk⟩ := exists_conj_weylPreimage_of_orderOf_three hg hw
    refine congrArg z (Subtype.ext (mk_eq_mk_of_conj (g := k) ?_))
    rw [H.toSubgroup_weylSpan]
    exact hk
  · intro w hw
    obtain ⟨k, hk⟩ := exists_conj_weylPreimage_of_orderOf_two hg hw
    refine congrArg z (Subtype.ext (mk_eq_mk_of_conj (g := k) ?_))
    rw [H.toSubgroup_weylSpan]
    exact hk

end DihedralTwo

/-! ### The congruences -/

namespace WeylSubgroup

/-- The left-hand side of the congruence for a group of the list. -/
def congruenceSum (z : finiteWeylClasses SO3 → ℤ) (t : WeylSubgroup) : ℤ :=
  if t.weylOrder = 1 then z (cls t)
  else if t.weylOrder = 2 then z (cls t) + z (cls t.normalizer)
  else z (cls (.dihedral 2 le_rfl)) + 2 * z (cls .tetrahedral) +
    3 * z (cls (.dihedral 4 (by norm_num)))

lemma eq_dihedral_two {t : WeylSubgroup} (h1 : t.weylOrder ≠ 1) (h2 : t.weylOrder ≠ 2) :
    t = .dihedral 2 le_rfl := by
  rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact absurd rfl h2
  · by_cases h : n = 2
    · subst h
      rfl
    · exact absurd (ite_eq_right h) h2

/-- The left-hand side `∑ n(H, K) z(K)` of the congruence for a conjugate `H` of a group of the
list. -/
theorem finsum_eq_congruenceSum {H : SubgroupSpace SO3} {t : WeylSubgroup} {g : SO3}
    (hg : MulAut.conj g • H.toSubgroup = t.space.toSubgroup)
    (hH : Finite (NormalizerQuotient H.toSubgroup)) (z : finiteWeylClasses SO3 → ℤ) :
    Nat.card (NormalizerQuotient H.toSubgroup) = t.weylOrder ∧
      ∑ᶠ c : finiteWeylClasses SO3, lieCongruenceCoeff H c * z c = congruenceSum z t := by
  have hcard : Nat.card (NormalizerQuotient H.toSubgroup) = t.weylOrder := by
    rw [← t.card_normalizerQuotient, ← hg]
    change H.toSubgroup.relIndex _ = (MulAut.conj g • H.toSubgroup).relIndex _
    rw [normalizer_conj_smul, Subgroup.relIndex_pointwise_smul]
  have hc : (cls t).1 = .mk H := (mk_eq_mk_of_conj hg).symm
  refine ⟨hcard, ?_⟩
  rw [finsum_lieCongruenceCoeff isFiniteDimRealLieGroup_SO3 H hH, congruenceSum]
  split_ifs with h1 h2
  · exact finsum_weylSpanClass_of_card_one _ hH z (hcard.trans h1) hc
  · let N : SubgroupSpace SO3 := .mk (Subgroup.normalizer (H.toSubgroup : Set SO3))
      (Subgroup.isClosed_normalizer H.isClosed_toSubgroup)
    refine finsum_weylSpanClass_of_card_two _ hH z (N := N) (hcard.trans h2) rfl hc ?_
    obtain ⟨k, hk⟩ := t.exists_conj_normalizer
    refine (mk_eq_mk_of_conj (g := k * g) ?_).symm
    rw [← conj_smul_conj_smul, ← hk, ← hg, normalizer_conj_smul]
    rfl
  · obtain rfl := eq_dihedral_two h1 h2
    exact finsum_weylSpanClass_dihedral_two hg hH z

/-- The congruences for `SO(3)`, one for each group of the list. -/
theorem lieCongruences_iff_forall (z : finiteWeylClasses SO3 → ℤ) :
    LieCongruences z ↔
      ∀ t : WeylSubgroup, (t.weylOrder : ℤ) ∣ congruenceSum z t := by
  constructor
  · intro h t
    obtain ⟨h1, h2⟩ := finsum_eq_congruenceSum (H := t.space) (t := t) (g := 1)
      (by rw [map_one, one_smul]) t.finite_normalizerQuotient z
    rw [← h1, ← h2]
    exact h _ t.finite_normalizerQuotient
  · intro h H hH
    obtain ⟨t, g, hg⟩ := exists_conj_eq_space hH
    obtain ⟨h1, h2⟩ := finsum_eq_congruenceSum hg hH z
    rw [h1, h2]
    exact h t

end WeylSubgroup

lemma modEq_two_iff {a b : ℤ} : a ≡ b [ZMOD 2] ↔ (2 : ℤ) ∣ a + b := by
  rw [Int.modEq_iff_dvd]
  constructor <;> intro h <;> lia

/-- **The congruences for `SO(3)`** (tom Dieck, *Transformation Groups*, Exercise 2 of IV.(5.11)
(p. 259)): a continuous function `z : φ(SO(3)) → ℤ` belongs to the image of `A(SO(3))` if and only
if `z(D_n) ≡ z(D_{2n}) mod 2` for `n ≥ 3`, `z(T) ≡ z(O) mod 2`, `z(O(2)) ≡ z(SO(2)) mod 2` and
`z(D₂) + 2 z(T) + 3 z(D₄) ≡ 0 mod 6`. -/
theorem mem_range_ghost_SO3_iff (z : LocallyConstant (finiteWeylClasses SO3) ℤ) :
    z ∈ (LieBurnsideRing.ghost SO3).range ↔
      (∀ (n : ℕ) (hn : 3 ≤ n), z (cls (.dihedral n (by lia))) ≡
        z (cls (.dihedral (2 * n) (by lia))) [ZMOD 2]) ∧
      z (cls .tetrahedral) ≡ z (cls .octahedral) [ZMOD 2] ∧
      z (cls .circleNormalizer) ≡ z (cls .circle) [ZMOD 2] ∧
      z (cls (.dihedral 2 le_rfl)) + 2 * z (cls .tetrahedral) +
        3 * z (cls (.dihedral 4 (by norm_num))) ≡ 0 [ZMOD 6] := by
  have hD {n : ℕ} (hn : 2 ≤ n) (h : n ≠ 2) : (WeylSubgroup.dihedral n hn).weylOrder = 2 ∧
      (WeylSubgroup.dihedral n hn).normalizer = .dihedral (2 * n) (by lia) :=
    ⟨ite_eq_right h, ite_eq_right h⟩
  rw [LieBurnsideRing.mem_range_ghost_iff, lieCongruences_iff_forall]
  simp only [modEq_two_iff, Int.modEq_zero_iff_dvd]
  constructor
  · refine fun h => ⟨fun n hn => ?_, h .tetrahedral, ?_, h (.dihedral 2 le_rfl)⟩
    · obtain ⟨h1, h2⟩ := hD (n := n) (by lia) (by lia)
      have h3 := h (.dihedral n (by lia))
      rw [congruenceSum, h1, h2, ite_eq_right (by norm_num), ite_eq_left rfl] at h3
      exact h3
    · rw [add_comm]
      exact h .circle
  · rintro ⟨h1, h2, h3, h4⟩ t
    rcases t with _ | _ | _ | _ | _ | _ | ⟨n, hn⟩
    · exact one_dvd _
    · rw [add_comm] at h3
      exact h3
    · exact one_dvd _
    · exact one_dvd _
    · exact one_dvd _
    · exact h2
    · by_cases h : n = 2
      · subst h
        exact h4
      · obtain ⟨h5, h6⟩ := hD hn h
        rw [congruenceSum, h5, h6, ite_eq_right (by norm_num), ite_eq_left rfl]
        exact h1 n (by lia)

/-- **The continuity of `z` at `O(2)`** (tom Dieck, *Transformation Groups*, Exercise 2 of
IV.(5.11) (p. 260)): if the numbers `n i` tend to infinity, then `z(D_{n i}) = z(O(2))` for all
large `i`. -/
theorem eventually_apply_dihedral_eq (z : LocallyConstant (finiteWeylClasses SO3) ℤ) {n : ℕ → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : Tendsto n atTop atTop) :
    ∀ᶠ i in atTop, z (cls (.dihedral (n i) (hn i))) = z (cls .circleNormalizer) :=
  (tendsto_cls_dihedral hn h) ((IsLocallyConstant.iff_eventually_eq z).mp z.isLocallyConstant _)

end RotationGroup

end TopComb
