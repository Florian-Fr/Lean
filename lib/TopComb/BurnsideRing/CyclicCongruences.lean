module

public import TopComb.BurnsideRing.Congruences
public import TopComb.BurnsideRing.Functoriality

/-!
# The congruences grouped by conjugacy classes of cyclic subgroups

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (5.3), (5.4), for a finite group `G`.

* `conj_smul_eq_self_iff`: `gHg⁻¹ = H` iff `g ∈ NH`; `card_conjugates`: `H` has `|G : NH|`
  conjugates.
* `card_zpowers_isConjugate`: the number of `g ∈ G` with `⟨g⟩` conjugate to `H` is
  `|H*| |G : NH|`, `H*` the set of generators of `H` (tom Dieck p. 256).
* `card_dvd_sum_generators_mark`: (5.3), `Σ_(H) |H*| |G/NH| φ_H(x) ≡ 0 mod |G|` (only cyclic `H`
  have generators).
* `weylCard_dvd_sum_generators_mark`: (5.4), the same for `WH` acting on `X^H`:
  `Σ_(C) |C*| |WH : N_{WH} C| φ_{C̃}(x) ≡ 0 mod |WH|`, `(C)` the conjugacy classes of `WH`, `C̃`
  the preimage of `C` in `NH`.
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

variable {G : Type*} [Group G]

/-- `gHg⁻¹ = H` iff `g` normalizes `H`. -/
lemma conj_smul_eq_self_iff {H : Subgroup G} {n : G} :
    MulAut.conj n • H = H ↔ n ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    conv_rhs => rw [← h]
    rw [mem_conj_smul_iff]
    simp [mul_assoc]
  · intro h
    ext x
    rw [mem_conj_smul_iff, h (n⁻¹ * x * n)]
    simp [mul_assoc]

lemma conj_smul_conj_smul (a b : G) (H : Subgroup G) :
    MulAut.conj a • MulAut.conj b • H = MulAut.conj (a * b) • H := by
  rw [smul_smul, map_mul]

/-- `g ⟨x⟩ g⁻¹ = ⟨g x g⁻¹⟩`. -/
lemma conj_smul_zpowers (a g : G) :
    MulAut.conj a • Subgroup.zpowers g = Subgroup.zpowers (a * g * a⁻¹) := by
  ext x
  rw [mem_conj_smul_iff, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  refine exists_congr fun k => ?_
  rw [conj_zpow]
  constructor <;> intro h
  · rw [h]
    group
  · rw [← h]
    group

variable [Finite G]

omit [Finite G] in
/-- **The number of conjugates** of `H` is the index of its normalizer. -/
theorem card_conjugates (H : Subgroup G) :
    Nat.card {K : Subgroup G // OrbitType.mk K = OrbitType.mk H} =
      (Subgroup.normalizer (H : Set G)).index := by
  set N := Subgroup.normalizer (H : Set G)
  let f : G ⧸ N → {K : Subgroup G // OrbitType.mk K = OrbitType.mk H} :=
    Quotient.lift (fun a => ⟨MulAut.conj a • H, OrbitType.mk_conj_smul a H⟩) fun a b hab => by
      have h : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
      refine Subtype.ext ?_
      change MulAut.conj a • H = MulAut.conj b • H
      rw [show b = a * (a⁻¹ * b) by group, ← conj_smul_conj_smul, conj_smul_eq_self_iff.mpr h]
  have hf : Function.Bijective f := by
    refine ⟨fun q q' hqq => ?_, fun K => ?_⟩
    · induction q using QuotientGroup.induction_on with | H a => ?_
      induction q' using QuotientGroup.induction_on with | H b => ?_
      have h : MulAut.conj a • H = MulAut.conj b • H := congrArg Subtype.val hqq
      refine QuotientGroup.eq.mpr (conj_smul_eq_self_iff.mp ?_)
      rw [← conj_smul_conj_smul, ← h, conj_smul_conj_smul, inv_mul_cancel, map_one, one_smul]
    · obtain ⟨K, hK⟩ := K
      obtain ⟨a, ha⟩ := OrbitType.mk_eq_mk_iff.mp hK
      refine ⟨((a⁻¹ : G) : G ⧸ N), Subtype.ext ?_⟩
      change MulAut.conj a⁻¹ • H = K
      rw [← ha, conj_smul_conj_smul, inv_mul_cancel, map_one, one_smul]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- **Generators of conjugate cyclic subgroups** (tom Dieck p. 256): the number of `g ∈ G` with
`⟨g⟩` conjugate to `H` is `|H*| |G : NH|`, `H* = {g : ⟨g⟩ = H}` the generators of `H`. -/
theorem card_zpowers_isConjugate (H : Subgroup G) :
    Nat.card {g : G // OrbitType.mk (Subgroup.zpowers g) = OrbitType.mk H} =
      Nat.card {g : G // Subgroup.zpowers g = H} * (Subgroup.normalizer (H : Set G)).index := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let C := {K : Subgroup G // OrbitType.mk K = OrbitType.mk H}
  let e : {g : G // OrbitType.mk (Subgroup.zpowers g) = OrbitType.mk H} ≃
      Σ K : C, {g : G // Subgroup.zpowers g = K.1} :=
    { toFun := fun g => ⟨⟨Subgroup.zpowers g.1, g.2⟩, g.1, rfl⟩
      invFun := fun p => ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨K, hK⟩, g, hg⟩
        obtain rfl : Subgroup.zpowers g = K := hg
        rfl }
  have hfib : ∀ K : C, Nat.card {g : G // Subgroup.zpowers g = K.1} =
      Nat.card {g : G // Subgroup.zpowers g = H} := by
    rintro ⟨K, hK⟩
    obtain ⟨a, ha⟩ := OrbitType.mk_eq_mk_iff.mp hK
    refine Nat.card_congr
      { toFun := fun g => ⟨a * g.1 * a⁻¹, by rw [← conj_smul_zpowers, g.2]; exact ha⟩
        invFun := fun g => ⟨a⁻¹ * g.1 * a, by
          rw [show a⁻¹ * g.1 * a = a⁻¹ * g.1 * a⁻¹⁻¹ by rw [inv_inv], ← conj_smul_zpowers, g.2]
          show MulAut.conj a⁻¹ • H = K
          rw [← ha, conj_smul_conj_smul, inv_mul_cancel, map_one, one_smul]⟩
        left_inv := fun g => Subtype.ext (by group)
        right_inv := fun g => Subtype.ext (by group) }
  have := Fintype.ofFinite C
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun K _ => hfib K, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, card_conjugates, mul_comm]

namespace BurnsideRing

/-- **tom Dieck IV (5.3)**: for `x ∈ A(G)`, `Σ_(H) |H*| |G/NH| φ_H(x) ≡ 0 mod |G|`, the sum over
the conjugacy classes `(H)`, `H* = {g : ⟨g⟩ = H}` the set of generators of `H` (empty unless `H`
is cyclic, so the sum runs over the cyclic `(H)`). -/
theorem card_dvd_sum_generators_mark [Fintype (OrbitType G)] (x : BurnsideRing G) :
    (Nat.card G : ℤ) ∣ ∑ o : OrbitType G,
      ((Nat.card {g : G // Subgroup.zpowers g = o.out} *
        (Subgroup.normalizer (o.out : Set G)).index : ℕ) : ℤ) * mark o.out x := by
  classical
  have h := card_dvd_finsum_mark_zpowers x
  let _ := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ
    (fun g => OrbitType.mk (Subgroup.zpowers g))] at h
  convert h using 1
  refine Finset.sum_congr rfl fun o _ => ?_
  have hmark : ∀ g ∈ Finset.univ.filter (fun g : G => OrbitType.mk (Subgroup.zpowers g) = o),
      mark (Subgroup.zpowers g) x = mark o.out x := fun g hg => by
    have hg' : OrbitType.mk (Subgroup.zpowers g) = OrbitType.mk o.out := by
      rw [(Finset.mem_filter.mp hg).2, OrbitType.mk_out]
    rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.mp hg')]
  rw [Finset.sum_congr rfl hmark, Finset.sum_const, nsmul_eq_mul, ← card_zpowers_isConjugate,
    OrbitType.mk_out, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **tom Dieck IV (5.4)** for finite `G`: (5.3) for the Weyl group `WH = NH/H` acting on the
`H`-fixed points: `Σ_(C) |C*| |WH : N_{WH} C| φ_{C̃}(x) ≡ 0 mod |WH|`, the sum over the conjugacy
classes `(C)` of subgroups of `WH`, `C̃ ≤ NH` the preimage of `C` (so `H ◁ C̃` and `C̃/H = C`). -/
theorem weylCard_dvd_sum_generators_mark (H : Subgroup G) [Fintype (OrbitType H.WeylGroup)]
    (x : BurnsideRing G) :
    (Nat.card H.WeylGroup : ℤ) ∣ ∑ o : OrbitType H.WeylGroup,
      ((Nat.card {w : H.WeylGroup // Subgroup.zpowers w = o.out} *
        (Subgroup.normalizer (o.out : Set H.WeylGroup)).index : ℕ) : ℤ) *
          mark (weylPreimage H o.out) x := by
  have h := card_dvd_sum_generators_mark (fixedPointHom H x)
  simpa only [mark_fixedPointHom] using h

end BurnsideRing

end TopComb
