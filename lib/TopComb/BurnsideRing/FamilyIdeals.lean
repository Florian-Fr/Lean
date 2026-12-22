module

public import TopComb.BurnsideRing.NormalFixedPoints
public import TopComb.BurnsideRing.Localization
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Families of subgroups and localizations of Burnside rings

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (10.9), (10.11)–(10.13), pp. 288–289,
for a finite group `G` and a prime `p`.

* `exists_mul_eq_zero_of_primeIdeal_ne`: for `q(L, p) ≠ q(K, p)` there are `s ∉ q(K, p)`,
  `t ∉ q(L, p)` with `s t = 0` (a prime ideal inside both would contain some `ker φ_H`);
  `nontrivial_localizedModule_localization_iff` (10.9).
* `subconjFamily H` (`F_H`, the subgroups subconjugate to `H`), `primeFamily H p` (`F₀H`, the
  `L` with `q(L, p) = q(H, p)`), the ideals `familyIdeal F` (`A(G; F)`) and the quotients
  `FamilyQuotient F₁ F₂` (`A(G; F₁, F₂) = A(G; F₁)/A(G; F₂)`).
* (10.12): `bijective_map_familyIdeal_subtype`, `bijective_map_familyQuotient_mkQ`.
* (10.13): `isLocalizedModule_familyQuotient`: on `A(G; F_H, F'_H)` every `u ∉ q(H, p)` acts
  invertibly up to an integer prime to `p` (the triangular action of `u` on the classes `[G/L]`,
  `q(L, p) = q(H, p)`), so the `(p)`-localization is already the `q(H, p)`-localization.
-/

@[expose] public section

noncomputable section

open MulAction
open scoped Pointwise

namespace TopComb

/-! ### Localizations of maps -/

section LocalizedMaps

variable {R M N M' N' : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
  [AddCommGroup N'] [Module R M] [Module R N] [Module R M'] [Module R N'] (S : Submonoid R)
  (f : M →ₗ[R] M') [IsLocalizedModule S f] (g : N →ₗ[R] N') [IsLocalizedModule S g]

/-- A linear map whose kernel is killed by `S` and whose cokernel is killed by `S` becomes
bijective after localizing at `S`. -/
theorem bijective_isLocalizedModule_map (h : M →ₗ[R] N)
    (hker : ∀ m, h m = 0 → ∃ s ∈ S, s • m = 0) (hcoker : ∀ n, ∃ s ∈ S, s • n ∈ LinearMap.range h) :
    Function.Bijective (IsLocalizedModule.map S f g h) := by
  constructor
  · refine IsLocalizedModule.injective_of_map_zero S f fun m hm => ?_
    rw [IsLocalizedModule.map_apply, ← map_zero g] at hm
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) hm
    rw [smul_zero, Submonoid.smul_def, ← LinearMap.map_smul] at hc
    obtain ⟨s, hs, hsm⟩ := hker _ hc
    have h1 : (s * (c : R)) • f m = 0 := by
      rw [mul_smul, ← LinearMap.map_smul, ← LinearMap.map_smul, hsm, map_zero]
    have hu := IsLocalizedModule.map_units f (⟨s, hs⟩ * c)
    rw [Module.End.isUnit_iff] at hu
    apply hu.1
    rw [map_zero, Module.algebraMap_end_apply, Submonoid.coe_mul]
    exact h1
  · intro y
    obtain ⟨⟨n, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S g y
    obtain ⟨s, hs, m, hm⟩ := hcoker n
    refine ⟨IsLocalizedModule.mk' f m (⟨s, hs⟩ * t), ?_⟩
    rw [IsLocalizedModule.map_mk', hm]
    exact IsLocalizedModule.mk'_cancel_left g n ⟨s, hs⟩ t

end LocalizedMaps

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-! ### (10.9) -/

/-- If `q(L, p) ≠ q(K, p)`, there are `s ∉ q(K, p)` and `t ∉ q(L, p)` with `s t = 0`: otherwise
the multiplicative set `(A ∖ q(K, p))(A ∖ q(L, p))` avoids `0`, a prime ideal avoiding it lies in
`q(K, p) ∩ q(L, p)`, and the `ker φ_H` it contains forces `q(K, p) = q(H, p) = q(L, p)`. -/
theorem exists_mul_eq_zero_of_primeIdeal_ne {K L : Subgroup G}
    (h : primeIdeal L p ≠ primeIdeal K p) :
    ∃ s ∉ primeIdeal K p, ∃ t ∉ primeIdeal L p, s * t = 0 := by
  by_contra hcon
  push Not at hcon
  set T := (primeIdeal K p).primeCompl ⊔ (primeIdeal L p).primeCompl
  have hdisj : Disjoint ((⊥ : Ideal (BurnsideRing G)) : Set (BurnsideRing G)) T := by
    rw [Set.disjoint_left]
    intro x hx hxT
    rw [SetLike.mem_coe, Ideal.mem_bot] at hx
    subst hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submonoid.mem_sup.mp hxT
    exact hcon y hy z hz hyz
  obtain ⟨P, hP, -, hPT⟩ := Ideal.exists_le_prime_disjoint ⊥ T hdisj
  have hle : ∀ {Q : Ideal (BurnsideRing G)} [Q.IsPrime], Q.primeCompl ≤ T → P ≤ Q := by
    intro Q _ hQ x hx
    by_contra hxQ
    exact Set.disjoint_left.mp hPT hx (hQ hxQ)
  obtain ⟨H, -, hH⟩ := exists_sub_mark_mem P
  have hker : RingHom.ker (mark H) ≤ P := fun x hx => by
    have := hH x
    rwa [RingHom.mem_ker.mp hx, Int.cast_zero, sub_zero] at this
  have hK := primeIdeal_eq_of_ker_mark_le (hker.trans (hle le_sup_left))
  have hL := primeIdeal_eq_of_ker_mark_le (hker.trans (hle le_sup_right))
  exact h (hL.symm.trans hK)

/-- **tom Dieck IV (10.9)** for finite `G`: `(A(G)_{q(L, p)})_{q(K, p)} ≠ 0` if and only if
`q(L, p) = q(K, p)`. -/
theorem nontrivial_localizedModule_localization_iff (K L : Subgroup G) :
    Nontrivial (LocalizedModule (primeIdeal K p).primeCompl
      (Localization (primeIdeal L p).primeCompl)) ↔ primeIdeal L p = primeIdeal K p := by
  rw [← not_subsingleton_iff_nontrivial, LocalizedModule.subsingleton_iff]
  constructor
  · intro hs
    by_contra h
    obtain ⟨s, hs', t, ht, hst⟩ := exists_mul_eq_zero_of_primeIdeal_ne h
    refine hs fun m => ⟨s, hs', ?_⟩
    rw [Algebra.smul_def]
    have : algebraMap (BurnsideRing G) (Localization (primeIdeal L p).primeCompl) s = 0 :=
      (IsLocalization.map_eq_zero_iff (primeIdeal L p).primeCompl _ s).mpr
        ⟨⟨t, ht⟩, by rw [mul_comm]; exact hst⟩
    rw [this, zero_mul]
  · intro h hsub
    obtain ⟨r, hr, h1⟩ := hsub 1
    rw [Algebra.smul_def, mul_one] at h1
    obtain ⟨⟨t, ht⟩, htr⟩ :=
      (IsLocalization.map_eq_zero_iff (primeIdeal L p).primeCompl _ r).mp h1
    have : t * r ∈ primeIdeal L p := by
      change t * r = 0 at htr
      rw [htr]
      exact Ideal.zero_mem _
    rcases Ideal.IsPrime.mem_or_mem inferInstance this with h' | h'
    · exact ht h'
    · exact hr (h ▸ h')

/-! ### Families and the ideals `A(G; F)` -/

/-- `F_H` (p. 289): the family of subgroups subconjugate to `H`. -/
def subconjFamily (H : Subgroup G) : Set (Subgroup G) :=
  {L | OrbitType.mk L ≤ OrbitType.mk H}

/-- `F₀H` (p. 289): the subgroups `L` with `q(L, p) = q(H, p)`. -/
def primeFamily (H : Subgroup G) (p : ℕ) : Set (Subgroup G) :=
  {L | primeIdeal L p = primeIdeal H p}

/-- `A(G; F₁, F₂) = A(G; F₁)/A(G; F₂)` (p. 289), as an `A(G)`-module. -/
abbrev FamilyQuotient (F₁ F₂ : Set (Subgroup G)) : Type _ :=
  ↥(familyIdeal F₁) ⧸ Submodule.comap (familyIdeal F₁).subtype (familyIdeal F₂)

/-- The integers prime to `p` in `A(G)`: localizing at them is localizing at `(p)`. -/
def pSubmonoid (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    Submonoid (BurnsideRing G) where
  carrier := {x | ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ (n : BurnsideRing G) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, fun hab => ?_, by push_cast; rfl⟩
    rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_or_dvd hab with h | h
    · exact ha h
    · exact hb h
  one_mem' := ⟨1, fun h => (Fact.out : p.Prime).one_lt.ne'
    (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h), by simp⟩

omit [Fact p.Prime] in
lemma intCast_mem_primeIdeal_iff (H : Subgroup G) (n : ℤ) :
    (n : BurnsideRing G) ∈ primeIdeal H p ↔ (p : ℤ) ∣ n := by
  rw [mem_primeIdeal, map_intCast, Int.cast_id]

lemma pSubmonoid_le_primeCompl (H : Subgroup G) :
    pSubmonoid G p ≤ (primeIdeal H p).primeCompl := by
  rintro _ ⟨n, hn, rfl⟩
  show (n : BurnsideRing G) ∉ primeIdeal H p
  rwa [intCast_mem_primeIdeal_iff]

/-! ### (10.12) -/

/-- Some `s ∉ q(H, p)` has vanishing marks on a finite set of classes `(L)` with
`q(L, p) ≠ q(H, p)` (each `ker φ_L ⊄ q(H, p)`, and `q(H, p)` is prime). -/
theorem exists_notMem_mark_eq_zero (H : Subgroup G) (T : Finset (OrbitType G))
    (hT : ∀ o ∈ T, primeIdeal o.out p ≠ primeIdeal H p) :
    ∃ s ∉ primeIdeal H p, ∀ o ∈ T, mark o.out s = 0 := by
  have h : ∀ o ∈ T, ∃ s ∉ primeIdeal H p, mark o.out s = 0 := fun o ho => by
    by_contra hc
    push Not at hc
    exact hT o ho (primeIdeal_eq_of_ker_mark_le fun x hx => by
      by_contra hx'
      exact hc x hx' (RingHom.mem_ker.mp hx))
  choose! s hs hs0 using h
  refine ⟨∏ o ∈ T, s o, fun hmem => ?_, fun o ho => ?_⟩
  · obtain ⟨o, ho, hso⟩ := (Ideal.IsPrime.prod_mem_iff (p := primeIdeal H p)).mp hmem
    exact hs o ho hso
  · rw [map_prod]
    exact Finset.prod_eq_zero ho (hs0 o ho)

lemma orbitClass_mem_familyIdeal_iff_of_family {F : Set (Subgroup G)} {L : Subgroup G}
    (hL : L ∈ F) : orbitClass (OrbitType.mk L) ∈ familyIdeal F :=
  orbitClass_mem_familyIdeal hL

/-- If `q(L, p) ≠ q(H, p)` for `L` subconjugate to `H` (and `p ∤ |WH|`), the same holds for every
`M` subconjugate to `L` (by (4.8), `q(M, p) = q(H, p)` means `(O^p H) ≤ (M) ≤ (H)`). -/
lemma primeIdeal_ne_of_le {H L : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)
    (hLH : OrbitType.mk L ≤ OrbitType.mk H) (hL : primeIdeal L p ≠ primeIdeal H p)
    {o : OrbitType G} (ho : o ≤ OrbitType.mk L) : primeIdeal o.out p ≠ primeIdeal H p := by
  intro h
  obtain ⟨h₁, -⟩ := (primeIdeal_eq_iff hH o.out).mp h.symm
  rw [OrbitType.mk_out] at h₁
  exact hL ((primeIdeal_eq_iff hH L).mpr ⟨h₁.trans ho, hLH⟩).symm

/-- The classes `[G/L]`, `q(L, p) ≠ q(H, p)`, `L` subconjugate to `H`, are killed by an element
outside `q(H, p)`. -/
theorem exists_notMem_mul_orbitClass_eq_zero {H L : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) (hLH : OrbitType.mk L ≤ OrbitType.mk H)
    (hL : primeIdeal L p ≠ primeIdeal H p) :
    ∃ s ∉ primeIdeal H p, s * orbitClass (OrbitType.mk L) = 0 := by
  classical
  have := Fintype.ofFinite (OrbitType G)
  obtain ⟨s, hs, hs0⟩ := exists_notMem_mark_eq_zero H
    (Finset.univ.filter fun o => o ≤ OrbitType.mk L)
    fun o ho => primeIdeal_ne_of_le hH hLH hL (Finset.mem_filter.mp ho).2
  refine ⟨s, hs, ext_mark fun M => ?_⟩
  rw [map_mul, mark_orbitClass, map_zero]
  by_cases hM : OrbitType.mk M ≤ OrbitType.mk L
  · have := hs0 (OrbitType.mk M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
    rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out _))] at this
    rw [this, zero_mul]
  · rw [show markBasis M (OrbitType.mk L) = 0 from by
      by_contra h0
      exact hM ((markBasis_ne_zero_iff M _).mp h0), mul_zero]

/-- The elements of `A(G; F'_H)` are killed by elements outside `q(H, p)`. -/
theorem exists_notMem_mul_eq_zero {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup)
    {x : BurnsideRing G} (hx : x ∈ familyIdeal (subconjFamily H \ primeFamily H p)) :
    ∃ s ∉ primeIdeal H p, s * x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, ⟨hLH, hL⟩, rfl⟩ := hy
    exact exists_notMem_mul_orbitClass_eq_zero hH hLH hL
  | zero => exact ⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance)
      ((Ideal.eq_top_iff_one _).mpr h), mul_zero 1⟩
  | add y z _ _ hy hz =>
    obtain ⟨s, hs, hsy⟩ := hy
    obtain ⟨t, ht, htz⟩ := hz
    refine ⟨s * t, fun h => ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h' | h'
      · exact hs h'
      · exact ht h'
    · rw [mul_add, mul_right_comm, hsy, zero_mul, mul_assoc, htz, mul_zero, add_zero]
  | smul a y _ hy =>
    obtain ⟨s, hs, hsy⟩ := hy
    exact ⟨s, hs, by rw [smul_eq_mul, mul_left_comm, hsy, mul_zero]⟩

/-- **tom Dieck IV (10.12)**, the inclusion: `A(G; F_H) → A(G)` becomes bijective after
localizing at `q(H, p)` (`[G/H] ∉ q(H, p)` multiplies `A(G)` into `A(G; F_H)`). -/
theorem bijective_map_familyIdeal_subtype {H : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    Function.Bijective (IsLocalizedModule.map (primeIdeal H p).primeCompl
      (LocalizedModule.mkLinearMap (primeIdeal H p).primeCompl ↥(familyIdeal (subconjFamily H)))
      (LocalizedModule.mkLinearMap (primeIdeal H p).primeCompl (BurnsideRing G))
      (familyIdeal (subconjFamily H)).subtype) := by
  refine bijective_isLocalizedModule_map _ _ _ _ (fun m hm => ⟨1, Submonoid.one_mem _, ?_⟩)
    fun x => ⟨orbitClass (OrbitType.mk H), ?_, ⟨⟨_, ?_⟩, rfl⟩⟩
  · rw [one_smul]
    exact Subtype.ext hm
  · show orbitClass (OrbitType.mk H) ∉ primeIdeal H p
    rw [mem_primeIdeal, mark_orbitClass, markBasis_mk_self]
    exact not_dvd_int hH
  · exact Ideal.mul_mem_right _ _
      (orbitClass_mem_familyIdeal (show H ∈ subconjFamily H from le_refl (OrbitType.mk H)))

/-- **tom Dieck IV (10.12)**, the quotient map: `A(G; F_H) → A(G; F_H, F'_H)` becomes bijective
after localizing at `q(H, p)` (its kernel `A(G; F'_H)` is killed by elements outside
`q(H, p)`). -/
theorem bijective_map_familyQuotient_mkQ {H : Subgroup G}
    (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    Function.Bijective (IsLocalizedModule.map (primeIdeal H p).primeCompl
      (LocalizedModule.mkLinearMap (primeIdeal H p).primeCompl ↥(familyIdeal (subconjFamily H)))
      (LocalizedModule.mkLinearMap (primeIdeal H p).primeCompl
        (FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p)))
      (Submodule.mkQ _)) := by
  refine bijective_isLocalizedModule_map _ _ _ _ (fun m hm => ?_)
    fun x => ⟨1, Submonoid.one_mem _, ?_⟩
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hm
    obtain ⟨s, hs, hsm⟩ := exists_notMem_mul_eq_zero hH hm
    exact ⟨s, hs, Subtype.ext (by rw [Submodule.coe_smul, smul_eq_mul]; exact hsm)⟩
  · rw [one_smul, Submodule.range_mkQ]
    exact Submodule.mem_top

/-! ### (10.11) -/

omit [Finite G] [Fact p.Prime] in
/-- `H_p = O^p(H)` is normal in `H`. -/
instance normal_pResidual_subgroupOf (H : Subgroup G) :
    ((pResidual p H).subgroupOf H).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (pResidual_le H)).mpr (le_normalizer_pResidual H)

/-- For `p ∤ |WH|`, the subgroups `L ≤ H` lying in `F'_H` are those not containing `H_p`
(by (4.8), `q(L, p) = q(H, p)` means `(H_p) ≤ (L) ≤ (H)`). -/
theorem restrict_offBlock_eq {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    {L : Subgroup H | L.map H.subtype ∈ subconjFamily H \ primeFamily H p} =
      {L | ¬ (pResidual p H).subgroupOf H ≤ L} := by
  ext L
  have hLH : L.map H.subtype ≤ H := Subgroup.map_subtype_le L
  have key : primeIdeal (L.map H.subtype) p = primeIdeal H p ↔
      (pResidual p H).subgroupOf H ≤ L := by
    rw [eq_comm, primeIdeal_eq_iff hH, ← Subgroup.map_le_map_iff_of_injective H.subtype_injective,
      Subgroup.subgroupOf_map_subtype, inf_of_le_left (pResidual_le H)]
    constructor
    · rintro ⟨h₁, -⟩
      rw [← pResidual_eq_of_isSubconjugate hLH h₁]
      exact pResidual_le _
    · intro h
      exact ⟨mk_le_mk_of_le h, mk_le_mk_of_le hLH⟩
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, subconjFamily, primeFamily, key,
    mk_le_mk_of_le hLH, true_and]

/-- **tom Dieck IV (10.11)** for finite `G` and `p ∤ |WH|`: taking `H_p`-fixed points induces an
isomorphism `A(H)/A(H; F'_H) ≅ A(H/H_p)` (here `A(H; F_H) = A(H)`, as every subgroup of `H` is in
`F_H`). -/
theorem exists_familyQuotient_ringEquiv {H : Subgroup G} (hH : ¬ p ∣ Nat.card H.WeylGroup) :
    ∃ e : (BurnsideRing H ⧸
        familyIdeal {L : Subgroup H | L.map H.subtype ∈ subconjFamily H \ primeFamily H p}) ≃+*
        BurnsideRing (H ⧸ (pResidual p H).subgroupOf H),
      ∀ x, e (Ideal.Quotient.mk _ x) = normalFixedHom ((pResidual p H).subgroupOf H) x := by
  have hI : familyIdeal {L : Subgroup H | L.map H.subtype ∈ subconjFamily H \ primeFamily H p} =
      RingHom.ker (normalFixedHom ((pResidual p H).subgroupOf H)) := by
    rw [ker_normalFixedHom, restrict_offBlock_eq hH]
  refine ⟨(Ideal.quotEquivOfEq hI).trans (RingHom.quotientKerEquivOfSurjective
    (normalFixedHom_surjective _)), fun x => ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

/-! ### (10.13) -/

/-- The classes `(L) ≤ (H)` with `q(L, p) = q(H, p)` (those of `F_H ∖ F'_H`). -/
def blockClasses (H : Subgroup G) (p : ℕ) : Finset (OrbitType G) :=
  (Set.toFinite
    {o : OrbitType G | o ≤ OrbitType.mk H ∧ primeIdeal o.out p = primeIdeal H p}).toFinset

omit [Fact p.Prime] in
lemma mem_blockClasses {H : Subgroup G} {o : OrbitType G} :
    o ∈ blockClasses H p ↔ o ≤ OrbitType.mk H ∧ primeIdeal o.out p = primeIdeal H p :=
  Set.Finite.mem_toFinset _

open scoped Classical in
/-- `Π (u - φ_L(u))` over the block classes `(L) ≤ o`. -/
def blockProd (H : Subgroup G) (p : ℕ) (u : BurnsideRing G) (o : OrbitType G) :
    BurnsideRing G :=
  ∏ o' ∈ (blockClasses H p).filter (· ≤ o), (u - ((mark o'.out u : ℤ) : BurnsideRing G))

lemma prod_sub_intCast_eq {ι : Type*} (T : Finset ι) (u : BurnsideRing G) (a : ι → ℤ) :
    ∃ t : BurnsideRing G, ∏ i ∈ T, (u - (a i : BurnsideRing G)) =
      u * t + ((∏ i ∈ T, (-a i) : ℤ) : BurnsideRing G) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i T hi ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (u - (a i : BurnsideRing G)) + ((∏ i ∈ T, (-a i) : ℤ) : BurnsideRing G), ?_⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ht]
    push_cast
    ring

omit [Fact p.Prime] in
open scoped Classical in
/-- The triangular step: `Π_{(L) ≤ o} (u - φ_L(u)) · [G/o] ∈ A(G; F'_H)` for `o ≤ (H)`. -/
theorem blockProd_mul_orbitClass_mem (H : Subgroup G) (u : BurnsideRing G) (o : OrbitType G)
    (ho : o ≤ OrbitType.mk H) :
    blockProd H p u o * orbitClass o ∈ familyIdeal (subconjFamily H \ primeFamily H p) := by
  have := Fintype.ofFinite (OrbitType G)
  induction o using WellFoundedLT.induction with
  | ind o ih =>
  by_cases hb : primeIdeal o.out p = primeIdeal H p
  · have hmem : o ∈ (blockClasses H p).filter (· ≤ o) :=
      Finset.mem_filter.mpr ⟨mem_blockClasses.mpr ⟨ho, hb⟩, le_refl o⟩
    set y := orbitClass o * u - (mark o.out u) • orbitClass o with hy
    have heq : blockProd H p u o * orbitClass o =
        (∏ x ∈ ((blockClasses H p).filter (· ≤ o)).erase o,
          (u - ((mark x.out u : ℤ) : BurnsideRing G))) * y := by
      rw [blockProd, ← Finset.mul_prod_erase _ _ hmem, hy, zsmul_eq_mul]
      ring
    rw [heq, ← sum_coeff_smul_orbitClass y, Finset.mul_sum]
    refine Submodule.sum_mem _ fun o'' _ => ?_
    by_cases hc : coeff y o'' = 0
    · rw [hc, zero_smul, mul_zero]
      exact Submodule.zero_mem _
    have hlt : o'' < o := by
      have := orbitClass_mul_sub_lt o.out u o''
      rw [OrbitType.mk_out] at this
      exact this hc
    have hsub : (blockClasses H p).filter (· ≤ o'') ⊆
        ((blockClasses H p).filter (· ≤ o)).erase o := fun o' ho' => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ho'
      exact Finset.mem_erase.mpr ⟨fun he => lt_irrefl o (lt_of_le_of_lt (he ▸ h2) hlt),
        Finset.mem_filter.mpr ⟨h1, h2.trans hlt.le⟩⟩
    have hih := ih o'' hlt (hlt.le.trans ho)
    rw [blockProd] at hih
    rw [← Finset.prod_sdiff hsub, zsmul_eq_mul]
    set A := ∏ x ∈ ((blockClasses H p).filter (· ≤ o)).erase o \
      (blockClasses H p).filter (· ≤ o''),
      (u - ((mark x.out u : ℤ) : BurnsideRing G))
    set B := ∏ x ∈ (blockClasses H p).filter (· ≤ o''),
      (u - ((mark x.out u : ℤ) : BurnsideRing G))
    have e : A * B * (((coeff y o'' : ℤ) : BurnsideRing G) * orbitClass o'') =
        (A * ((coeff y o'' : ℤ) : BurnsideRing G)) * (B * orbitClass o'') := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ hih
  · refine Ideal.mul_mem_left _ _ ?_
    have h1 : orbitClass o = orbitClass (OrbitType.mk o.out) := by rw [OrbitType.mk_out]
    rw [h1]
    refine orbitClass_mem_familyIdeal ⟨?_, hb⟩
    change OrbitType.mk o.out ≤ OrbitType.mk H
    rwa [OrbitType.mk_out]

omit [Fact p.Prime] in
open scoped Classical in
/-- `Π_{block} (u - φ_L(u))` maps `A(G; F_H)` into `A(G; F'_H)`. -/
theorem prod_block_mul_mem (H : Subgroup G) (u : BurnsideRing G) {y : BurnsideRing G}
    (hy : y ∈ familyIdeal (subconjFamily H)) :
    (∏ o ∈ blockClasses H p, (u - ((mark o.out u : ℤ) : BurnsideRing G))) * y ∈
      familyIdeal (subconjFamily H \ primeFamily H p) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, hL, rfl⟩ := hy
    have hsub : (blockClasses H p).filter (· ≤ OrbitType.mk L) ⊆ blockClasses H p :=
      Finset.filter_subset _ _
    rw [← Finset.prod_sdiff hsub, mul_assoc]
    exact Ideal.mul_mem_left _ _ (blockProd_mul_orbitClass_mem H u _ hL)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hy

/-- **The key step of (10.13)**: for `u ∉ q(H, p)` there are `t` and an integer `n` prime to `p`
with `u t y ≡ n y` modulo `A(G; F'_H)` for all `y ∈ A(G; F_H)`: `u` acts on `A(G; F_H, F'_H)`
triangularly with diagonal entries `φ_L(u) ≢ 0 mod p`. -/
theorem exists_mul_sub_mem {H : Subgroup G} {u : BurnsideRing G} (hu : u ∉ primeIdeal H p) :
    ∃ t : BurnsideRing G, ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ ∀ y ∈ familyIdeal (subconjFamily H),
      u * t * y - (n : BurnsideRing G) * y ∈ familyIdeal (subconjFamily H \ primeFamily H p) := by
  classical
  obtain ⟨t, ht⟩ := prod_sub_intCast_eq (blockClasses H p) u (fun o => mark o.out u)
  refine ⟨t, -∏ o ∈ blockClasses H p, (-mark o.out u), ?_, fun y hy => ?_⟩
  · rw [dvd_neg, Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp Fact.out)]
    rintro ⟨o, ho, hdvd⟩
    rw [dvd_neg] at hdvd
    have hb := (mem_blockClasses.mp ho).2
    exact hu (by rw [← hb, mem_primeIdeal]; exact hdvd)
  · have := prod_block_mul_mem (p := p) H u hy
    rw [ht] at this
    convert this using 1
    push_cast
    ring

/-- The key step of (10.13) on `A(G; F_H, F'_H)`: `(u t) z = n z`. -/
theorem exists_smul_eq_intCast_smul {H : Subgroup G} {u : BurnsideRing G}
    (hu : u ∉ primeIdeal H p) :
    ∃ t : BurnsideRing G, ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧
      ∀ z : FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p),
        (u * t) • z = (n : BurnsideRing G) • z := by
  obtain ⟨t, n, hn, h⟩ := exists_mul_sub_mem hu
  refine ⟨t, n, hn, fun z => ?_⟩
  induction z using Submodule.Quotient.induction_on with
  | H y =>
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Submodule.mem_comap]
  exact h y y.2

/-- **tom Dieck IV (10.13)** for finite `G`: the `(p)`-localization `A(G; F_H, F'_H)_(p)` (the
integers prime to `p` inverted) is already the `q(H, p)`-localization of `A(G; F_H, F'_H)`: the
canonical map `A(G; F_H, F'_H)_(p) → A(G; F_H, F'_H)_{q(H, p)}` is an isomorphism. -/
theorem isLocalizedModule_familyQuotient (H : Subgroup G) :
    IsLocalizedModule (primeIdeal H p).primeCompl (LocalizedModule.mkLinearMap (pSubmonoid G p)
      (FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p))) where
  map_units := by
    rintro ⟨u, hu⟩
    obtain ⟨t, n, hn, h⟩ := exists_smul_eq_intCast_smul (p := p) hu
    have hloc : ∀ w : LocalizedModule (pSubmonoid G p)
        (FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p)),
        (u * t) • w = (n : BurnsideRing G) • w := fun w => by
      induction w using LocalizedModule.induction_on with
      | h z s => rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, h]
    have hmem : (n : BurnsideRing G) ∈ pSubmonoid G p := ⟨n, hn, rfl⟩
    have hn' := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (pSubmonoid G p)
      (FamilyQuotient (subconjFamily H) (subconjFamily H \ primeFamily H p))) ⟨_, hmem⟩
    rw [Module.End.isUnit_iff] at hn' ⊢
    constructor
    · intro w₁ w₂ hw
      apply hn'.1
      change (n : BurnsideRing G) • w₁ = (n : BurnsideRing G) • w₂
      rw [← hloc, ← hloc, mul_comm, mul_smul, mul_smul]
      change t • u • w₁ = t • u • w₂
      exact congrArg (t • ·) hw
    · intro w
      obtain ⟨w', hw'⟩ := hn'.2 w
      refine ⟨t • w', ?_⟩
      change u • t • w' = w
      rw [← mul_smul, hloc]
      exact hw'
  surj y := by
    induction y using LocalizedModule.induction_on with
    | h z s =>
    refine ⟨⟨z, ⟨s, pSubmonoid_le_primeCompl H s.2⟩⟩, ?_⟩
    change (s : BurnsideRing G) • LocalizedModule.mk z s = LocalizedModule.mk z 1
    rw [LocalizedModule.smul'_mk]
    exact LocalizedModule.mk_cancel s z
  exists_of_eq {z₁ z₂} h := by
    obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp h
    refine ⟨⟨c, pSubmonoid_le_primeCompl H c.2⟩, ?_⟩
    simpa [Submonoid.smul_def] using hc

end BurnsideRing

end TopComb
