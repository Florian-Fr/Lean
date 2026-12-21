module

public import TopComb.BurnsideRing.Congruences
public import Mathlib.GroupTheory.Solvable

/-!
# Idempotents of the Burnside ring of a finite group

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV(7.1), IV(7.6), IV(7.7), for finite
groups `G`.

* `derivedIter H n`: the derived series `H^(n)` of a subgroup, as subgroups of `G`;
  `solvableResidual H = H_s`, its last term (`H_s = H^(|G|)`), a perfect subgroup.
* `mark_solvableResidual`: for an idempotent `e ∈ A(G)`, `φ_H(e) = φ_{H_s}(e)`.
* `idempotent_mem_range_iff`: IV(7.1) for finite `G`, a `{0,1}`-valued function `z ∈ C(G)` lies in
  `A(G)` if and only if `z(H) = z(H_s)` for all `H`.
* `primitiveIdempotent`: the idempotent `e_P` attached to a perfect subgroup `P`;
  `bijective_primitiveIdempotent`: IV(7.6), these are exactly the indecomposable idempotents,
  one for each conjugacy class of perfect subgroups.
* `isSolvable_iff_idempotents`: IV(7.7) (Dress) for finite `G`.
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise commutatorElement

namespace TopComb

variable {G : Type*} [Group G]

/-! ### The derived series of a subgroup -/

/-- The derived series `H^(0) = H`, `H^(n+1) = [H^(n), H^(n)]` of a subgroup `H ≤ G`. -/
def derivedIter (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅derivedIter H n, derivedIter H n⁆

@[simp] lemma derivedIter_zero (H : Subgroup G) : derivedIter H 0 = H := rfl

lemma derivedIter_succ (H : Subgroup G) (n : ℕ) :
    derivedIter H (n + 1) = ⁅derivedIter H n, derivedIter H n⁆ := rfl

lemma derivedIter_mono {H K : Subgroup G} (h : H ≤ K) (n : ℕ) :
    derivedIter H n ≤ derivedIter K n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Subgroup.commutator_mono ih ih

lemma derivedIter_succ_le (H : Subgroup G) (n : ℕ) : derivedIter H (n + 1) ≤ derivedIter H n := by
  induction n with
  | zero =>
    rw [derivedIter_succ, Subgroup.commutator_le]
    intro a ha b hb
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  | succ n ih => exact Subgroup.commutator_mono ih ih

lemma derivedIter_antitone (H : Subgroup G) : Antitone (derivedIter H) :=
  antitone_nat_of_succ_le (derivedIter_succ_le H)

lemma derivedIter_map {G' : Type*} [Group G'] (f : G →* G') (H : Subgroup G) (n : ℕ) :
    derivedIter (H.map f) n = (derivedIter H n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivedIter_succ, derivedIter_succ, ih, Subgroup.map_commutator]

lemma derivedIter_conj (g : G) (H : Subgroup G) (n : ℕ) :
    derivedIter (MulAut.conj g • H) n = MulAut.conj g • derivedIter H n := by
  rw [Subgroup.pointwise_smul_def, Subgroup.pointwise_smul_def]
  exact derivedIter_map (MulAut.conj g).toMonoidHom H n

lemma derivedIter_add (H : Subgroup G) (m n : ℕ) :
    derivedIter (derivedIter H m) n = derivedIter H (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivedIter_succ, ih, ← Nat.add_assoc, derivedIter_succ]

lemma derivedIter_eq_of_succ_eq {H : Subgroup G} {n : ℕ}
    (h : derivedIter H (n + 1) = derivedIter H n) (m : ℕ) (hm : n ≤ m) :
    derivedIter H m = derivedIter H n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [derivedIter_succ, ih, ← derivedIter_succ, h]

variable [Finite G]

lemma derivedIter_stable (H : Subgroup G) :
    derivedIter H (Nat.card G + 1) = derivedIter H (Nat.card G) := by
  by_contra hne
  have key : ∀ n ≤ Nat.card G + 1, Nat.card (derivedIter H n) + n ≤ Nat.card G := by
    intro n hn
    induction n with
    | zero => simpa using Subgroup.card_le_card_group H
    | succ n ih =>
      have hlt : derivedIter H (n + 1) < derivedIter H n := by
        refine lt_of_le_of_ne (derivedIter_succ_le H n) fun heq => hne ?_
        exact (derivedIter_eq_of_succ_eq heq _ (by omega)).trans
          (derivedIter_eq_of_succ_eq heq _ (by omega)).symm
      have := Subgroup.card_lt_of_lt hlt
      have := ih (by omega)
      omega
  have := key (Nat.card G + 1) le_rfl
  omega

/-- The solvable residual `H_s`: the last term `H^(|G|)` of the derived series of `H`. -/
def solvableResidual (H : Subgroup G) : Subgroup G :=
  derivedIter H (Nat.card G)

lemma derivedIter_eq_solvableResidual (H : Subgroup G) {n : ℕ} (hn : Nat.card G ≤ n) :
    derivedIter H n = solvableResidual H :=
  derivedIter_eq_of_succ_eq (derivedIter_stable H) n hn

omit [Finite G] in
lemma solvableResidual_le (H : Subgroup G) : solvableResidual H ≤ H :=
  derivedIter_antitone H (Nat.zero_le _)

/-- `H_s` is perfect. -/
lemma commutator_solvableResidual (H : Subgroup G) :
    ⁅solvableResidual H, solvableResidual H⁆ = solvableResidual H :=
  derivedIter_stable H

omit [Finite G] in
lemma solvableResidual_conj (g : G) (H : Subgroup G) :
    solvableResidual (MulAut.conj g • H) = MulAut.conj g • solvableResidual H :=
  derivedIter_conj g H _

omit [Finite G] in
lemma solvableResidual_of_perfect {P : Subgroup G} (hP : ⁅P, P⁆ = P) : solvableResidual P = P := by
  have : ∀ n, derivedIter P n = P := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedIter_succ, ih, hP]
  exact this _

lemma solvableResidual_solvableResidual (H : Subgroup G) :
    solvableResidual (solvableResidual H) = solvableResidual H :=
  solvableResidual_of_perfect (commutator_solvableResidual H)

/-- If `[K, K] ≤ H ≤ K` then `K_s = H_s`. -/
lemma solvableResidual_eq_of_commutator_le {H K : Subgroup G} (hHK : H ≤ K)
    (hK : ⁅K, K⁆ ≤ H) : solvableResidual K = solvableResidual H := by
  have h1 : ∀ n, derivedIter K (n + 1) ≤ derivedIter H n := fun n => by
    induction n with
    | zero => exact hK
    | succ n ih => exact Subgroup.commutator_mono ih ih
  refine le_antisymm ?_ (derivedIter_mono hHK _)
  calc solvableResidual K = derivedIter K (Nat.card G + 1) :=
        (derivedIter_eq_solvableResidual K (Nat.le_succ _)).symm
    _ ≤ derivedIter H (Nat.card G) := h1 _

/-- The solvable residual of the orbit type `(H)`. -/
def _root_.OrbitType.sres (o : OrbitType G) : OrbitType G :=
  OrbitType.mk (solvableResidual o.out)

omit [Finite G] in
lemma _root_.OrbitType.sres_mk (H : Subgroup G) :
    OrbitType.sres (OrbitType.mk H) = OrbitType.mk (solvableResidual H) := by
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))
  rw [OrbitType.sres]
  calc OrbitType.mk (solvableResidual (OrbitType.mk H).out) =
        OrbitType.mk (MulAut.conj g • solvableResidual (OrbitType.mk H).out) :=
        (OrbitType.mk_conj_smul _ _).symm
    _ = OrbitType.mk (solvableResidual (MulAut.conj g • (OrbitType.mk H).out)) := by
        rw [solvableResidual_conj]
    _ = OrbitType.mk (solvableResidual H) := by rw [hg]

lemma _root_.OrbitType.sres_sres (o : OrbitType G) : o.sres.sres = o.sres := by
  induction o using OrbitType.ind with | h H => ?_
  rw [OrbitType.sres_mk, OrbitType.sres_mk, solvableResidual_solvableResidual]

namespace BurnsideRing

/-- The marks of an idempotent take the values `0` and `1`. -/
lemma mark_eq_zero_or_one {e : BurnsideRing G} (he : IsIdempotentElem e) (H : Subgroup G) :
    mark H e = 0 ∨ mark H e = 1 := by
  have h := congrArg (mark H) he.eq
  rw [map_mul] at h
  have h' : mark H e * (mark H e - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

omit [Finite G] in
lemma weylPreimage_mono (H : Subgroup G) {L L' : Subgroup H.WeylGroup} (h : L ≤ L') :
    weylPreimage H L ≤ weylPreimage H L' :=
  Subgroup.map_mono (Subgroup.comap_mono h)

omit [Finite G] in
lemma pow_mem_of_mem_weylPreimage_zpowers {K : Subgroup G} {w : K.WeylGroup} {p : ℕ}
    (hw : orderOf w = p) {x : G} (hx : x ∈ weylPreimage K (Subgroup.zpowers w)) :
    x ^ p ^ 1 ∈ K := by
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hm
  have h1 : K.normalizerQuotientMk (m ^ p ^ 1) = 1 := by
    rw [map_pow, pow_one]
    rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hw,
      pow_orderOf_eq_one, one_zpow]
  have := (K.normalizerQuotientMk_eq_one_iff _).mp h1
  simpa using this

omit [Finite G] in
lemma le_normalizer_of_commutator_le {K H : Subgroup G} (hKH : K ≤ H) (h : ⁅H, H⁆ ≤ K) :
    H ≤ Subgroup.normalizer (K : Set G) := by
  have key : ∀ a ∈ H, ∀ k ∈ K, a * k * a⁻¹ ∈ K := fun a ha k hk => by
    have hc : ⁅a, k⁆ ∈ K := h (Subgroup.commutator_mem_commutator ha (hKH hk))
    have : a * k * a⁻¹ = ⁅a, k⁆ * k := by simp [commutatorElement_def, mul_assoc]
    rw [this]
    exact K.mul_mem hc hk
  intro a ha
  rw [Subgroup.mem_normalizer_iff]
  intro k
  refine ⟨key a ha k, fun hk => ?_⟩
  have := key a⁻¹ (H.inv_mem ha) _ hk
  simpa [mul_assoc] using this

omit [Group G] [Finite G] in
lemma eq_of_dvd_sub_of_zero_or_one {p : ℕ} (hp : 2 ≤ p) {a b : ℤ} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (h : (p : ℤ) ∣ a - b) : a = b := by
  have key : ¬ (p : ℤ) ∣ 1 := fun h1 => by
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd (by simpa using h) key
  · exact absurd (by simpa using h) key
  · rfl

/-- Along an abelian extension `K ≤ H`, `[H, H] ≤ K`, an idempotent has equal marks. -/
theorem mark_eq_of_commutator_le {e : BurnsideRing G} (he : IsIdempotentElem e) :
    ∀ {K H : Subgroup G}, K ≤ H → ⁅H, H⁆ ≤ K → mark K e = mark H e := by
  intro K H hKH hcomm
  induction hn : Nat.card H - Nat.card K using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  by_cases heq : K = H
  · rw [heq]
  have hN := le_normalizer_of_commutator_le hKH hcomm
  have hL : weylImage K H ≠ ⊥ := by
    intro hbot
    apply heq
    have := weylPreimage_weylImage hKH hN
    rw [hbot, weylPreimage_bot] at this
    exact this
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (n := Nat.card (weylImage K H)) fun h1 =>
    hL (Subgroup.eq_bot_of_card_eq _ h1)
  have := Fact.mk hp
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  set K₁ := weylPreimage K (Subgroup.zpowers (w : K.WeylGroup))
  have hw' : orderOf (w : K.WeylGroup) = p := by rw [Subgroup.orderOf_coe, hw]
  have hpow : ∀ x ∈ K₁, ∃ n : ℕ, x ^ p ^ n ∈ K := fun x hx =>
    ⟨1, pow_mem_of_mem_weylPreimage_zpowers hw' hx⟩
  have hK₁H : K₁ ≤ H := by
    calc K₁ ≤ weylPreimage K (weylImage K H) :=
          weylPreimage_mono K ((Subgroup.zpowers_le).mpr w.2)
      _ = H := weylPreimage_weylImage hKH hN
  have hlt : K < K₁ := by
    refine lt_of_le_of_ne (le_weylPreimage K _) fun hKK => ?_
    obtain ⟨m, hm⟩ := K.normalizerQuotientMk_surjective w
    have hmK₁ : (m : G) ∈ K₁ := ⟨m, by
      change K.normalizerQuotientMk m ∈ Subgroup.zpowers (w : K.WeylGroup)
      rw [hm]; exact Subgroup.mem_zpowers _, rfl⟩
    rw [← hKK] at hmK₁
    have h1 : (w : K.WeylGroup) = 1 := by
      rw [← hm]; exact (K.normalizerQuotientMk_eq_one_iff m).mpr hmK₁
    rw [h1, orderOf_one] at hw'
    exact hp.one_lt.ne hw'
  have hdvd := mark_sub_mark_dvd (le_weylPreimage K _) (weylPreimage_le_normalizer K _) hpow e
  have heq₁ : mark K e = mark K₁ e :=
    eq_of_dvd_sub_of_zero_or_one hp.two_le (mark_eq_zero_or_one he K)
      (mark_eq_zero_or_one he K₁) hdvd
  have hcard : Nat.card K < Nat.card K₁ := Subgroup.card_lt_of_lt hlt
  have hcardH : Nat.card K₁ ≤ Nat.card H := Subgroup.card_le_of_le hK₁H
  rw [heq₁, ih (Nat.card H - Nat.card K₁) (by omega) hK₁H (hcomm.trans hlt.le) rfl]

/-- An idempotent has the same marks at `H` and at its derived subgroups. -/
theorem mark_derivedIter {e : BurnsideRing G} (he : IsIdempotentElem e) (H : Subgroup G)
    (n : ℕ) : mark (derivedIter H n) e = mark H e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    exact mark_eq_of_commutator_le he (derivedIter_succ_le H n) le_rfl

/-- For an idempotent `e`, `φ_H(e) = φ_{H_s}(e)` (IV(7.1), first half, for finite `G`). -/
theorem mark_solvableResidual {e : BurnsideRing G} (he : IsIdempotentElem e) (H : Subgroup G) :
    mark (solvableResidual H) e = mark H e :=
  mark_derivedIter he H _

omit [Finite G] in
lemma commutator_weylPreimage_zpowers_le (H : Subgroup G) (w : H.WeylGroup) :
    ⁅weylPreimage H (Subgroup.zpowers w), weylPreimage H (Subgroup.zpowers w)⁆ ≤ H := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hn
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hm
  have h1 : H.normalizerQuotientMk ⁅n, m⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    rw [← hi, ← hj]
    exact Commute.zpow_zpow_self w i j
  have := (H.normalizerQuotientMk_eq_one_iff _).mp h1
  simpa [commutatorElement_def] using this

lemma isIdempotentElem_of_ghost {x : BurnsideRing G}
    (h : ∀ o, ghostHom x o = 0 ∨ ghostHom x o = 1) : IsIdempotentElem x := by
  refine ghostHom_injective (funext fun o => ?_)
  rw [map_mul, Pi.mul_apply]
  rcases h o with h0 | h1
  · rw [h0, mul_zero]
  · rw [h1, mul_one]

/-- **IV(7.1)** for finite `G`: a `{0,1}`-valued function `z ∈ C(G)` lies in the image of `A(G)`
if and only if `z(H) = z(H_s)` for all `H`. -/
theorem idempotent_mem_range_iff (z : OrbitType G → ℤ) (hz : ∀ o, z o = 0 ∨ z o = 1) :
    z ∈ Set.range (ghostHom : BurnsideRing G →+* _) ↔ ∀ o, z o = z o.sres := by
  constructor
  · rintro ⟨x, rfl⟩ o
    have hx : IsIdempotentElem x := isIdempotentElem_of_ghost hz
    rw [OrbitType.sres, ghostHom_apply_mk, mark_solvableResidual hx, ghostHom_apply]
  · intro h
    rw [mem_range_ghostHom_iff]
    intro H
    have := Fintype.ofFinite H.WeylGroup
    have hconst : ∀ w : H.WeylGroup,
        z (OrbitType.mk (weylPreimage H (Subgroup.zpowers w))) = z (OrbitType.mk H) := fun w => by
      rw [h, OrbitType.sres_mk, solvableResidual_eq_of_commutator_le (le_weylPreimage H _)
        (commutator_weylPreimage_zpowers_le H w), h (OrbitType.mk H), OrbitType.sres_mk]
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun w _ => hconst w, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    exact dvd_mul_right _ _

/-! ### IV(7.6) and IV(7.7) -/

/-- An indecomposable idempotent: a nonzero idempotent `e` such that every idempotent `e'` with
`e' e = e'` is `0` or `e`. -/
def IsIndecomposableIdempotent {R : Type*} [CommRing R] (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ e', IsIdempotentElem e' → e' * e = e' → e' = 0 ∨ e' = e

/-- The conjugacy classes `(P)` of perfect subgroups, i.e. the orbit types fixed by `H ↦ H_s`. -/
def PerfectClass (G : Type*) [Group G] [Finite G] : Type _ := {π : OrbitType G // π.sres = π}

lemma sres_mem_perfectClass (o : OrbitType G) : o.sres.sres = o.sres := OrbitType.sres_sres o

open scoped Classical in
/-- The indicator of `{(H) : (H_s) = π}`. -/
def primitiveFun (π : OrbitType G) : OrbitType G → ℤ :=
  fun o => if o.sres = π then 1 else 0

omit [Finite G] in
lemma primitiveFun_of_eq {π o : OrbitType G} (h : o.sres = π) : primitiveFun π o = 1 := by
  simp [primitiveFun, h]

omit [Finite G] in
lemma primitiveFun_of_ne {π o : OrbitType G} (h : ¬ o.sres = π) : primitiveFun π o = 0 := by
  simp [primitiveFun, h]

omit [Finite G] in
lemma primitiveFun_values (π o : OrbitType G) : primitiveFun π o = 0 ∨ primitiveFun π o = 1 := by
  by_cases h : o.sres = π
  · exact Or.inr (primitiveFun_of_eq h)
  · exact Or.inl (primitiveFun_of_ne h)

lemma primitiveFun_mem (π : PerfectClass G) :
    primitiveFun π.1 ∈ Set.range (ghostHom : BurnsideRing G →+* _) := by
  rw [idempotent_mem_range_iff _ (primitiveFun_values π.1)]
  intro o
  by_cases h : o.sres = π.1
  · rw [primitiveFun_of_eq h, primitiveFun_of_eq (by rw [OrbitType.sres_sres, h])]
  · rw [primitiveFun_of_ne h, primitiveFun_of_ne (by rwa [OrbitType.sres_sres])]

/-- The idempotent `e_P` attached to the conjugacy class of a perfect subgroup `P`:
`φ_H(e_P) = 1` if `(H_s) = (P)` and `0` otherwise. -/
def primitiveIdempotent (π : PerfectClass G) : BurnsideRing G :=
  (primitiveFun_mem π).choose

lemma ghostHom_primitiveIdempotent (π : PerfectClass G) :
    ghostHom (primitiveIdempotent π) = primitiveFun π.1 :=
  (primitiveFun_mem π).choose_spec

lemma ghost_values_of_idempotent {e : BurnsideRing G} (he : IsIdempotentElem e) (o : OrbitType G) :
    ghostHom e o = 0 ∨ ghostHom e o = 1 :=
  mark_eq_zero_or_one he o.out

lemma ghost_sres_of_idempotent {e : BurnsideRing G} (he : IsIdempotentElem e) (o : OrbitType G) :
    ghostHom e o.sres = ghostHom e o := by
  rw [OrbitType.sres, ghostHom_apply_mk, mark_solvableResidual he, ghostHom_apply]

lemma isIndecomposableIdempotent_primitiveIdempotent (π : PerfectClass G) :
    IsIndecomposableIdempotent (primitiveIdempotent π) := by
  have hg := ghostHom_primitiveIdempotent π
  refine ⟨isIdempotentElem_of_ghost fun o => ?_, fun h0 => ?_, fun e' he' hmul => ?_⟩
  · rw [hg]; exact primitiveFun_values _ _
  · have := congrFun hg π.1
    rw [h0, map_zero, Pi.zero_apply, primitiveFun_of_eq π.2] at this
    exact zero_ne_one this
  · have hsupp : ∀ o, ghostHom e' o = ghostHom e' o * primitiveFun π.1 o := fun o => by
      rw [← hg, ← Pi.mul_apply, ← map_mul, hmul]
    rcases ghost_values_of_idempotent he' π.1 with h0 | h1
    · left
      refine ghostHom_injective (funext fun o => ?_)
      rw [map_zero, Pi.zero_apply, hsupp o]
      by_cases ho : o.sres = π.1
      · rw [← ghost_sres_of_idempotent he', ho, h0, zero_mul]
      · rw [primitiveFun_of_ne ho, mul_zero]
    · right
      refine ghostHom_injective (funext fun o => ?_)
      rw [hg, hsupp o]
      by_cases ho : o.sres = π.1
      · rw [primitiveFun_of_eq ho, mul_one, ← ghost_sres_of_idempotent he', ho, h1]
      · rw [primitiveFun_of_ne ho, mul_zero]

/-- **IV(7.6)** for finite `G`: `(P) ↦ e_P` is a bijection from the conjugacy classes of perfect
subgroups onto the indecomposable idempotents of `A(G)`. -/
theorem bijective_primitiveIdempotent :
    Function.Bijective (fun π : PerfectClass G =>
      (⟨primitiveIdempotent π, isIndecomposableIdempotent_primitiveIdempotent π⟩ :
        {e : BurnsideRing G // IsIndecomposableIdempotent e})) := by
  constructor
  · intro π π' h
    have h1 := congrFun (ghostHom_primitiveIdempotent π) π.1
    rw [show primitiveIdempotent π = primitiveIdempotent π' from congrArg Subtype.val h,
      ghostHom_primitiveIdempotent, primitiveFun_of_eq π.2] at h1
    by_cases h2 : OrbitType.sres π.1 = π'.1
    · exact Subtype.ext (π.2.symm.trans h2)
    · rw [primitiveFun_of_ne h2] at h1
      exact absurd h1 zero_ne_one
  · rintro ⟨e, he, hne, hind⟩
    have hex : ∃ o, ghostHom e o = 1 := by
      by_contra hno
      push Not at hno
      exact hne (ghostHom_injective (funext fun o =>
        (ghost_values_of_idempotent he o).resolve_right (hno o)))
    obtain ⟨o, ho⟩ := hex
    let π : PerfectClass G := ⟨o.sres, OrbitType.sres_sres o⟩
    refine ⟨π, Subtype.ext ?_⟩
    have hπ := isIndecomposableIdempotent_primitiveIdempotent π
    have hprod : IsIdempotentElem (e * primitiveIdempotent π) := he.mul hπ.1
    rcases hind _ hprod (by rw [mul_comm, ← mul_assoc, he.eq]) with h0 | h1
    · exfalso
      have := congrFun (congrArg ghostHom h0) o
      rw [map_mul, Pi.mul_apply, ghostHom_primitiveIdempotent, primitiveFun_of_eq rfl, ho,
        map_zero] at this
      exact one_ne_zero this
    · refine ghostHom_injective (funext fun o' => ?_)
      rw [ghostHom_primitiveIdempotent]
      by_cases ho' : o'.sres = π.1
      · rw [primitiveFun_of_eq ho', ← ghost_sres_of_idempotent he o', ho']
        change 1 = ghostHom e o.sres
        rw [ghost_sres_of_idempotent he o, ho]
      · have := congrFun (congrArg ghostHom h1) o'
        rw [map_mul, Pi.mul_apply, ghostHom_primitiveIdempotent, primitiveFun_of_ne ho',
          mul_zero] at this
        rw [primitiveFun_of_ne ho']
        exact this

omit [Finite G] in
lemma derivedIter_top_eq (n : ℕ) : derivedIter (⊤ : Subgroup G) n = Subgroup.derivedSeries G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivedIter_succ, ih, Subgroup.derivedSeries_succ]

lemma isSolvable_iff_solvableResidual_top :
    Group.IsSolvable G ↔ solvableResidual (⊤ : Subgroup G) = ⊥ := by
  rw [Group.isSolvable_def]
  constructor
  · rintro ⟨n, hn⟩
    rcases le_total n (Nat.card G) with h | h
    · rw [solvableResidual, ← le_bot_iff, ← hn, ← derivedIter_top_eq]
      exact derivedIter_antitone _ h
    · rw [← derivedIter_eq_solvableResidual _ h, derivedIter_top_eq, hn]
  · intro h
    exact ⟨Nat.card G, by rw [← derivedIter_top_eq]; exact h⟩

/-- **IV(7.7)** (A. Dress) for finite `G`: `G` is solvable if and only if `0` and `1` are the
only idempotents of `A(G)`. -/
theorem isSolvable_iff_idempotents :
    Group.IsSolvable G ↔ ∀ e : BurnsideRing G, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [isSolvable_iff_solvableResidual_top]
  constructor
  · intro hsolv e he
    have hconst : ∀ o, ghostHom e o = ghostHom e (OrbitType.mk ⊥) := fun o => by
      rw [← ghost_sres_of_idempotent he o]
      have h0 : solvableResidual o.out = ⊥ :=
        le_bot_iff.mp ((derivedIter_mono le_top _).trans hsolv.le)
      rw [OrbitType.sres, h0]
    rcases ghost_values_of_idempotent he (OrbitType.mk ⊥) with h0 | h1
    · left
      exact ghostHom_injective (funext fun o => by rw [hconst, h0, map_zero, Pi.zero_apply])
    · right
      exact ghostHom_injective (funext fun o => by rw [hconst, h1, map_one, Pi.one_apply])
  · intro h
    by_contra hne
    let π : PerfectClass G := ⟨OrbitType.mk (solvableResidual ⊤), by
      rw [OrbitType.sres_mk, solvableResidual_solvableResidual]⟩
    have hg := ghostHom_primitiveIdempotent π
    rcases h _ (isIndecomposableIdempotent_primitiveIdempotent π).1 with h0 | h1
    · have := congrFun hg (OrbitType.mk ⊤)
      rw [h0, map_zero, Pi.zero_apply, primitiveFun_of_eq (OrbitType.sres_mk ⊤)] at this
      exact zero_ne_one this
    · have := congrFun hg (OrbitType.mk ⊥)
      have hsb : OrbitType.sres (OrbitType.mk (⊥ : Subgroup G)) = OrbitType.mk ⊥ := by
        rw [OrbitType.sres_mk, le_bot_iff.mp (solvableResidual_le (⊥ : Subgroup G))]
      by_cases hb : OrbitType.sres (OrbitType.mk (⊥ : Subgroup G)) = π.1
      · rw [hsb] at hb
        have hc := (OrbitType.mk_eq_mk_iff.mp hb.symm).card_eq
        rw [Subgroup.card_bot] at hc
        exact hne (Subgroup.eq_bot_of_card_eq _ hc)
      · rw [h1, map_one, Pi.one_apply, primitiveFun_of_ne hb] at this
        exact one_ne_zero this

end BurnsideRing

end TopComb

end
