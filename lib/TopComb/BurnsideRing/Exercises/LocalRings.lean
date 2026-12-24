module

public import TopComb.BurnsideRing.BlockIdempotents
public import TopComb.BurnsideRing.Congruences
public import TopComb.BurnsideRing.LocalSplitting
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Localizations of the Burnside ring at a single mark

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercises 1, 2 and 9, p. 292, for
finite groups.

* The mark `φ_L : A(G) → ℤ` becomes an isomorphism after localization at its kernel `q(L, 0)`
  (`bijective_map_markLinear`); the localized ring is `ℚ` (`isLocalization_mark`).
* The idempotent `e(H)` lies in the localized ideal `A(G; F_H)_(p)`
  (`blockIdempotent_mem_map_familyIdeal`).
* `A(G)_(p)` is a local ring if and only if `G` is a `p`-group (`isLocalRing_pLocal_iff`).
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] [Finite G]

/-- The kernel `q(L, 0)` of the mark at `L` is a prime ideal. -/
instance primeIdeal_zero_isPrime (L : Subgroup G) : (primeIdeal L 0).IsPrime :=
  primeIdeal_isPrime L (Or.inr rfl)

lemma mem_primeIdeal_zero {L : Subgroup G} {x : BurnsideRing G} :
    x ∈ primeIdeal L 0 ↔ mark L x = 0 := by
  rw [mem_primeIdeal, Nat.cast_zero, zero_dvd_iff]

/-- There is an element of the Burnside ring whose mark at `L` is the order of the group and
whose marks at all subgroups which are not conjugate to `L` are zero. -/
theorem exists_mark_eq_card (L : Subgroup G) :
    ∃ s : BurnsideRing G, mark L s = Nat.card G ∧
      ∀ K : Subgroup G, OrbitType.mk K ≠ OrbitType.mk L → mark K s = 0 := by
  classical
  obtain ⟨s, hs⟩ := card_smul_mem_range_ghostHom
    (fun o : OrbitType G => if o = OrbitType.mk L then (1 : ℤ) else 0)
  refine ⟨s, ?_, fun K hK => ?_⟩
  · simpa using congrFun hs (OrbitType.mk L)
  · simpa [hK] using congrFun hs (OrbitType.mk K)

/-- The mark `φ_L : A(G) → ℤ(L)` as a homomorphism of `A(G)`-modules. -/
def markLinear (L : Subgroup G) : BurnsideRing G →ₗ[BurnsideRing G] MarkModule L where
  toFun x := (mark L x : ℤ)
  map_add' := map_add (mark L)
  map_smul' := map_mul (mark L)

lemma markLinear_apply (L : Subgroup G) (x : BurnsideRing G) :
    markLinear L x = (mark L x : ℤ) := rfl

lemma mul_eq_zero_of_marks {L : Subgroup G} {s x : BurnsideRing G}
    (hs : ∀ K : Subgroup G, OrbitType.mk K ≠ OrbitType.mk L → mark K s = 0)
    (hx : mark L x = 0) : s * x = 0 := by
  refine ext_mark fun K => ?_
  rw [map_mul, map_zero]
  by_cases hK : OrbitType.mk K = OrbitType.mk L
  · rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.mp hK), hx, mul_zero]
  · rw [hs K hK, zero_mul]

/-- **IV(10.22), Exercise 1.** The mark `φ_L` induces an isomorphism from the localization of
`A(G)` at `q(L, 0)` to the localization of `ℤ(L)` at `q(L, 0)`. -/
theorem bijective_map_markLinear (L : Subgroup G) :
    Function.Bijective (IsLocalizedModule.map (primeIdeal L 0).primeCompl
      (LocalizedModule.mkLinearMap (primeIdeal L 0).primeCompl (BurnsideRing G))
      (LocalizedModule.mkLinearMap (primeIdeal L 0).primeCompl (MarkModule L))
      (markLinear L)) := by
  refine bijective_isLocalizedModule_map _ _ _ _ (fun x hx => ?_) fun n => ?_
  · obtain ⟨s, hs, h⟩ := exists_mark_eq_card L
    refine ⟨s, fun h' => ?_, mul_eq_zero_of_marks h hx⟩
    rw [SetLike.mem_coe, mem_primeIdeal_zero, hs] at h'
    exact Nat.card_pos.ne' (by exact_mod_cast h' : Nat.card G = 0)
  · refine ⟨1, one_mem _, Int.castRingHom (BurnsideRing G) n, ?_⟩
    rw [one_smul]
    exact map_intCast (mark L) n

/-- The localization of `A(G)` at the kernel of the mark `φ_L` is the field of rational
numbers, through `φ_L`. -/
theorem isLocalization_mark (L : Subgroup G) :
    letI := ((Int.castRingHom ℚ).comp (mark L)).toAlgebra
    IsLocalization (primeIdeal L 0).primeCompl ℚ := by
  let _ := ((Int.castRingHom ℚ).comp (mark L)).toAlgebra
  have hmap : ∀ x, algebraMap (BurnsideRing G) ℚ x = (mark L x : ℚ) := fun _ => rfl
  refine ⟨fun s => ?_, fun q => ?_, fun {x y} h => ?_⟩
  · rw [hmap, isUnit_iff_ne_zero, Int.cast_ne_zero]
    exact fun h => s.2 (mem_primeIdeal_zero.mpr h)
  · have hd : ((q.den : ℤ) : BurnsideRing G) ∈ (primeIdeal L 0).primeCompl := fun h =>
      q.den_nz (by simp [mem_primeIdeal_zero] at h)
    refine ⟨((q.num : BurnsideRing G), ⟨_, hd⟩), ?_⟩
    change q * ((mark L ((q.den : ℤ) : BurnsideRing G) : ℤ) : ℚ) =
      ((mark L (q.num : BurnsideRing G) : ℤ) : ℚ)
    rw [map_intCast, map_intCast]
    simp
  · rw [hmap, hmap, Int.cast_inj] at h
    obtain ⟨s, hs, h'⟩ := exists_mark_eq_card L
    refine ⟨⟨s, fun h' => ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_primeIdeal_zero, hs] at h'
      exact Nat.card_pos.ne' (by exact_mod_cast h' : Nat.card G = 0)
    · have := mul_eq_zero_of_marks h' (x := x - y) (by rw [map_sub, h, sub_self])
      rwa [mul_sub, sub_eq_zero] at this

section Local

variable {p : ℕ} [Fact p.Prime]

/-- **IV(10.22), Exercise 2.** The idempotent `e(H)` of (10.14) lies in the localized ideal
`A(G; F_H)_(p)`. -/
theorem blockIdempotent_mem_map_familyIdeal {H : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    blockIdempotent hH ∈ Ideal.map (algebraMap (BurnsideRing G) (PLocal G p))
      (familyIdeal (subconjFamily H)) :=
  Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
    (orbitClass_mem_familyIdeal (le_refl (OrbitType.mk H))))

/-- All prime ideals `q(H, p)` of the Burnside ring of a `p`-group agree. -/
theorem primeIdeal_eq_bot_of_isPGroup (hG : IsPGroup p G) (H : Subgroup G) :
    primeIdeal H p = primeIdeal ⊥ p :=
  (primeIdeal_eq_of_pow_mem bot_le (by rw [Subgroup.normalizer_eq_top]; exact le_top)
    fun k _ => (hG k).imp fun _ h => Subgroup.mem_bot.mpr h).symm

/-- **IV(10.22), Exercise 9.** The localization `A(P)_(p)` of the Burnside ring of a finite
`p`-group `P` at the integers prime to `p` is a local ring. -/
theorem isLocalRing_pLocal (hG : IsPGroup p G) : IsLocalRing (PLocal G p) := by
  have hle : pSubmonoid G p ≤ (primeIdeal (⊥ : Subgroup G) p).primeCompl :=
    pSubmonoid_le_primeCompl _
  have hdisj : Disjoint (pSubmonoid G p : Set (BurnsideRing G))
      (primeIdeal (⊥ : Subgroup G) p : Set (BurnsideRing G)) :=
    Set.disjoint_left.mpr fun _ h => hle h
  let Q := Ideal.map (algebraMap (BurnsideRing G) (PLocal G p)) (primeIdeal ⊥ p)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ inferInstance hdisj
  -- every maximal ideal is contained in `Q`
  have key : ∀ m : Ideal (PLocal G p), m.IsMaximal → m = Q := fun m hm => by
    refine hm.eq_of_le hQ.ne_top ?_
    have hP := (IsLocalization.isPrime_iff_isPrime_disjoint (pSubmonoid G p) _ m).mp hm.isPrime
    have := hP.1
    rw [← IsLocalization.map_under (pSubmonoid G p) (PLocal G p) m]
    refine Ideal.map_mono ?_
    obtain ⟨H, -, hH⟩ := exists_sub_mark_mem (Ideal.under (BurnsideRing G) m)
    have hker : RingHom.ker (mark H) ≤ Ideal.under (BurnsideRing G) m := fun x hx => by
      simpa [RingHom.mem_ker.mp hx] using hH x
    rcases eq_primeIdeal_or_eq_ker hker hP.2 with h | h
    · rw [h, ← primeIdeal_eq_bot_of_isPGroup hG H]
      intro x hx
      rw [mem_primeIdeal, RingHom.mem_ker.mp hx]
      exact dvd_zero _
    · rw [h, primeIdeal_eq_bot_of_isPGroup hG H]
  obtain ⟨m, hm, -⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  exact IsLocalRing.of_unique_max_ideal ⟨Q, key m hm ▸ hm, key⟩

/-- `A(G)_(p)` is a local ring if and only if `G` is a `p`-group. -/
theorem isLocalRing_pLocal_iff : IsLocalRing (PLocal G p) ↔ IsPGroup p G := by
  refine ⟨fun _ => ?_, isLocalRing_pLocal⟩
  obtain ⟨H, -, hH, hq, -⟩ := exists_defining (p := p) (⊥ : Subgroup G)
  have he := isIdempotentElem_blockIdempotent hH
  have hbot : pMark p ⊥ (blockIdempotent hH) = 1 := pMark_blockIdempotent_eq_one hH hq.symm
  have h1 : blockIdempotent hH = 1 := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (blockIdempotent hH) with h | h
    · exact h.mul_left_cancel (by rw [he.eq, mul_one])
    · have h0 : blockIdempotent hH = 0 := h.mul_left_cancel (by
        rw [sub_mul, one_mul, he.eq, sub_self, mul_zero])
      rw [h0, map_zero] at hbot
      exact absurd hbot zero_ne_one
  have htop : primeIdeal (⊤ : Subgroup G) p = primeIdeal ⊥ p := by
    by_contra hne
    have := pMark_blockIdempotent_eq_zero hH (K := ⊤) (by rwa [hq])
    rw [h1, map_one] at this
    exact one_ne_zero this
  have hweyl : ¬ p ∣ Nat.card (⊤ : Subgroup G).WeylGroup := by
    obtain ⟨D, hle, hD, -⟩ := exists_defining (p := p) (⊤ : Subgroup G)
    rwa [← top_le_iff.mp hle]
  have hres := ((primeIdeal_eq_iff hweyl ⊥).mp htop).1
  intro g
  obtain ⟨n, hn⟩ := exists_pow_mem_pResidual (p := p) (Subgroup.mem_top g)
  refine ⟨n, ?_⟩
  have hbot' : pResidual p (⊤ : Subgroup G) = ⊥ := by
    have h' := OrbitType.mk_eq_mk_iff.mp (le_antisymm hres (mk_le_mk_of_le bot_le))
    have hc := h'.card_eq
    rw [Subgroup.card_bot] at hc
    exact Subgroup.card_eq_one.mp hc
  rw [hbot'] at hn
  exact Subgroup.mem_bot.mp hn

end Local

end TopComb.BurnsideRing
