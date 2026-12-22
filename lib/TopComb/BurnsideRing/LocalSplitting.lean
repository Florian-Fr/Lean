module

public import TopComb.BurnsideRing.FamilyIdeals
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The splitting of `A(G)_(p)`-modules

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (10.10), pp. 288–289, for a finite
group `G` and a prime `p`.

* `bijective_toPiLocalized`: let `R` be a commutative ring in which any two distinct maximal
  ideals `m ≠ m'` satisfy `(R_m)_{m'} = 0` (some `s ∉ m`, `t ∉ m'` have `s t = 0`), `M` an
  `R`-module and `J` a finite set of maximal ideals containing those with `M_m ≠ 0`. Then
  `M → Π_{m ∈ J} M_m` is bijective (checked after localizing at each maximal ideal).
* `eq_primeIdeal_or_eq_ker`: a prime ideal of `A(G)` containing `ker φ_H` and no integer prime
  to `p` is `ker φ_H = q(H, 0)` or `q(H, p)`.
* `exists_mul_eq_zero_of_isMaximal`: `A(G)_(p)` (the integers prime to `p` inverted) satisfies the
  hypothesis on maximal ideals, by (10.9); hence (10.10) for `A(G)_(p)`-modules.
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb

/-! ### Finite products of localizations -/

section Splitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical map `M → Π_{m ∈ J} M_m`. -/
def toPiLocalized (J : Finset (MaximalSpectrum R)) :
    M →ₗ[R] ∀ m : J, LocalizedModule (m : MaximalSpectrum R).asIdeal.primeCompl M :=
  LinearMap.pi fun _ => LocalizedModule.mkLinearMap _ M

/-- An element `s` with `s t = 0` for some `t ∉ m` acts as zero on `M_m`. -/
lemma smul_eq_zero_of_mul_eq_zero {m : Ideal R} [m.IsPrime] {s t : R} (ht : t ∉ m)
    (hst : s * t = 0) (z : LocalizedModule m.primeCompl M) : s • z = 0 := by
  induction z using LocalizedModule.induction_on with
  | h a u =>
  rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk u, LocalizedModule.mk_eq]
  refine ⟨⟨t, ht⟩, ?_⟩
  simp only [smul_zero, Submonoid.smul_def]
  rw [← mul_smul, mul_comm t, smul_smul, mul_assoc, mul_comm t s, hst, mul_zero, zero_smul]

variable (hR : ∀ m m' : Ideal R, m.IsMaximal → m'.IsMaximal → m ≠ m' →
  ∃ s ∉ m, ∃ t ∉ m', s * t = 0)

include hR in
/-- For a maximal ideal `P` there is `c ∉ P` acting as zero on `M_m` for every `m ∈ J`,
`m ≠ P`. -/
lemma exists_notMem_smul_eq_zero (J : Finset (MaximalSpectrum R)) (P : Ideal R) [P.IsMaximal] :
    ∃ c ∉ P, ∀ m : J, (m : MaximalSpectrum R).asIdeal ≠ P →
      ∀ z : LocalizedModule (m : MaximalSpectrum R).asIdeal.primeCompl M, c • z = 0 := by
  classical
  have h : ∀ m : J, ∃ s ∉ P, (m : MaximalSpectrum R).asIdeal ≠ P →
      ∃ t ∉ (m : MaximalSpectrum R).asIdeal, s * t = 0 := fun m => by
    by_cases hm : (m : MaximalSpectrum R).asIdeal = P
    · exact ⟨1, fun h1 => Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).mpr h1),
        fun h' => absurd hm h'⟩
    · obtain ⟨s, hs, t, ht, hst⟩ := hR P _ inferInstance inferInstance (Ne.symm hm)
      exact ⟨s, hs, fun _ => ⟨t, ht, hst⟩⟩
  choose s hs ht using h
  refine ⟨∏ m, s m, fun hmem => ?_, fun m hm z => ?_⟩
  · obtain ⟨m, -, hm⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).mp hmem
    exact hs m hm
  · obtain ⟨t, htm, hst⟩ := ht m hm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m), mul_comm, mul_smul,
      smul_eq_zero_of_mul_eq_zero htm hst, smul_zero]

open scoped Classical in
/-- The component of `Π_{m ∈ J} M_m` at a maximal ideal `P` (zero if `P ∉ J`). -/
def piComponent (J : Finset (MaximalSpectrum R)) (P : Ideal R) [hP : P.IsMaximal] :
    (∀ m : J, LocalizedModule (m : MaximalSpectrum R).asIdeal.primeCompl M) →ₗ[R]
      LocalizedModule P.primeCompl M :=
  if h : (⟨P, hP⟩ : MaximalSpectrum R) ∈ J then
    LinearMap.proj (R := R)
      (φ := fun m : J => LocalizedModule (m : MaximalSpectrum R).asIdeal.primeCompl M)
      (⟨⟨P, hP⟩, h⟩ : J)
  else 0

include hR in
lemma isLocalizedModule_piComponent (J : Finset (MaximalSpectrum R))
    (hJ : ∀ m : MaximalSpectrum R, m ∉ J → Subsingleton (LocalizedModule m.asIdeal.primeCompl M))
    (P : Ideal R) [hP : P.IsMaximal] :
    IsLocalizedModule P.primeCompl (piComponent (M := M) J P) := by
  obtain ⟨c, hc, hcz⟩ := exists_notMem_smul_eq_zero (M := M) hR J P
  by_cases h : (⟨P, hP⟩ : MaximalSpectrum R) ∈ J
  · have hg : piComponent (M := M) J P = LinearMap.proj (R := R)
        (φ := fun m : J => LocalizedModule (m : MaximalSpectrum R).asIdeal.primeCompl M)
        (⟨⟨P, hP⟩, h⟩ : J) := by
      simp [piComponent, h]
    rw [hg]
    refine ⟨fun s => IsLocalizedModule.map_units (LocalizedModule.mkLinearMap P.primeCompl M) s,
      fun y => ?_, fun {x₁ x₂} hx => ⟨⟨c, hc⟩, ?_⟩⟩
    · induction y using LocalizedModule.induction_on with
      | h a u =>
      refine ⟨⟨toPiLocalized J a, u⟩, ?_⟩
      change (u : R) • LocalizedModule.mk a u = LocalizedModule.mk a 1
      rw [LocalizedModule.smul'_mk]
      exact LocalizedModule.mk_cancel u a
    · funext m
      by_cases hm : (m : MaximalSpectrum R) = ⟨P, hP⟩
      · obtain ⟨m, hmJ⟩ := m
        subst hm
        change (c : R) • x₁ _ = (c : R) • x₂ _
        rw [show x₁ ⟨⟨P, hP⟩, hmJ⟩ = x₂ ⟨⟨P, hP⟩, hmJ⟩ from hx]
      · have hm' : (m : MaximalSpectrum R).asIdeal ≠ P := fun he => hm (by
          rcases m with ⟨⟨m, _⟩, _⟩
          simp only at he
          subst he
          rfl)
        change (c : R) • x₁ m = (c : R) • x₂ m
        rw [hcz m hm', hcz m hm']
  · have hg : piComponent (M := M) J P = 0 := by simp [piComponent, h]
    have hsub := hJ ⟨P, hP⟩ h
    rw [hg]
    refine ⟨fun s => ?_, fun y => ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩,
      fun {x₁ x₂} _ => ⟨⟨c, hc⟩, ?_⟩⟩
    · rw [Module.End.isUnit_iff]
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    · funext m
      have hm' : (m : MaximalSpectrum R).asIdeal ≠ P := fun he => h (by
        rcases m with ⟨⟨m, _⟩, hmJ⟩
        simp only at he
        subst he
        exact hmJ)
      change (c : R) • x₁ m = (c : R) • x₂ m
      rw [hcz m hm', hcz m hm']

include hR in
/-- **tom Dieck IV (10.10)**, the commutative algebra: if distinct maximal ideals `m ≠ m'` of `R`
satisfy `(R_m)_{m'} = 0` and `J` is a finite set of maximal ideals containing every `m` with
`M_m ≠ 0`, then `M → Π_{m ∈ J} M_m` is bijective. -/
theorem bijective_toPiLocalized (J : Finset (MaximalSpectrum R))
    (hJ : ∀ m : MaximalSpectrum R, m ∉ J → Subsingleton (LocalizedModule m.asIdeal.primeCompl M)) :
    Function.Bijective (toPiLocalized (M := M) J) := by
  have : ∀ (P : Ideal R) [P.IsMaximal], IsLocalizedModule.AtPrime P (piComponent (M := M) J P) :=
    fun P _ => isLocalizedModule_piComponent hR J hJ P
  refine bijective_of_isLocalized_maximal (fun P _ => LocalizedModule P.primeCompl M)
    (fun P _ => LocalizedModule.mkLinearMap P.primeCompl M)
    (fun P _ => LocalizedModule P.primeCompl M) (fun P _ => piComponent J P) _ fun P hP => ?_
  by_cases h : (⟨P, hP⟩ : MaximalSpectrum R) ∈ J
  · have hcomp : piComponent (M := M) J P ∘ₗ toPiLocalized J =
        LocalizedModule.mkLinearMap P.primeCompl M := by
      rw [show piComponent (M := M) J P = LinearMap.proj (R := R)
        (φ := fun m : J => LocalizedModule (m : MaximalSpectrum R).asIdeal.primeCompl M)
        (⟨⟨P, hP⟩, h⟩ : J) by simp [piComponent, h]]
      rfl
    have hid : IsLocalizedModule.map P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)
        (piComponent J P) (toPiLocalized J) = LinearMap.id := by
      refine IsLocalizedModule.ext P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M)
        (IsLocalizedModule.map_units (piComponent (M := M) J P)) ?_
      rw [IsLocalizedModule.map_comp, hcomp, LinearMap.id_comp]
    rw [hid]
    exact Function.bijective_id
  · have hsub := hJ ⟨P, hP⟩ h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Splitting

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- A prime ideal of `A(G)` containing `ker φ_H` and meeting no integer prime to `p` is
`ker φ_H` or `q(H, p)`. -/
theorem eq_primeIdeal_or_eq_ker {P : Ideal (BurnsideRing G)} [P.IsPrime] {H : Subgroup G}
    (hker : RingHom.ker (mark H) ≤ P) (hd : Disjoint (pSubmonoid G p : Set (BurnsideRing G)) P) :
    P = RingHom.ker (mark H) ∨ P = primeIdeal H p := by
  have hx : ∀ x, x ∈ P ↔ ((mark H x : ℤ) : BurnsideRing G) ∈ P := fun x => by
    have := hker (sub_intCast_mark_mem_ker H x)
    constructor
    · intro h
      have := P.sub_mem h this
      rwa [sub_sub_cancel] at this
    · intro h
      have := P.add_mem this h
      rwa [sub_add_cancel] at this
  have hS : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → (n : BurnsideRing G) ∉ P := fun n hn hP =>
    Set.disjoint_left.mp hd ⟨n, hn, rfl⟩ hP
  by_cases hp : ((p : ℤ) : BurnsideRing G) ∈ P
  · right
    ext x
    rw [hx, mem_primeIdeal]
    constructor
    · intro h
      by_contra hn
      exact hS _ hn h
    · rintro ⟨k, hk⟩
      rw [hk, Int.cast_mul]
      exact P.mul_mem_right _ hp
  · left
    ext x
    rw [hx, RingHom.mem_ker]
    constructor
    · intro h
      by_contra hn
      obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
        (Int.natAbs_ne_zero.mpr hn) p (Fact.out : p.Prime).one_lt.ne'
      have habs : ((mark H x).natAbs : BurnsideRing G) ∈ P := by
        rcases Int.natAbs_eq (mark H x) with he | he
        · rw [← Int.cast_natCast, ← he]; exact h
        · rw [← Int.cast_natCast, show ((mark H x).natAbs : ℤ) = -(mark H x) by omega,
            Int.cast_neg]
          exact P.neg_mem h
      rw [hkm, Nat.cast_mul, Nat.cast_pow] at habs
      rcases Ideal.IsPrime.mem_or_mem inferInstance habs with h1 | h1
      · exact hp (by
          have := Ideal.IsPrime.mem_of_pow_mem inferInstance _ h1
          rwa [← Int.cast_natCast] at this)
      · exact hS m (by exact_mod_cast hm) (by rwa [Int.cast_natCast])
    · intro h
      rw [h, Int.cast_zero]
      exact P.zero_mem

/-- Two prime ideals of `A(G)` meeting no integer prime to `p` are comparable unless some
`s ∉ P`, `t ∉ P'` have `s t = 0`. -/
theorem exists_mul_eq_zero_or_le {P P' : Ideal (BurnsideRing G)} [P.IsPrime] [P'.IsPrime]
    (hd : Disjoint (pSubmonoid G p : Set (BurnsideRing G)) P)
    (hd' : Disjoint (pSubmonoid G p : Set (BurnsideRing G)) P') :
    (∃ s ∉ P, ∃ t ∉ P', s * t = 0) ∨ P ≤ P' ∨ P' ≤ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hst, hPP', hP'P⟩ := hcon
  set T := P.primeCompl ⊔ P'.primeCompl
  have hdisj : Disjoint ((⊥ : Ideal (BurnsideRing G)) : Set (BurnsideRing G)) T := by
    rw [Set.disjoint_left]
    intro x hx hxT
    rw [SetLike.mem_coe, Ideal.mem_bot] at hx
    subst hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submonoid.mem_sup.mp hxT
    exact hst y hy z hz hyz
  obtain ⟨Q, hQ, -, hQT⟩ := Ideal.exists_le_prime_disjoint ⊥ T hdisj
  have hle : ∀ {Q' : Ideal (BurnsideRing G)} [Q'.IsPrime], Q'.primeCompl ≤ T → Q ≤ Q' := by
    intro Q' _ hQ' x hx
    by_contra hxQ
    exact Set.disjoint_left.mp hQT hx (hQ' hxQ)
  obtain ⟨H, -, hH⟩ := exists_sub_mark_mem Q
  have hker : RingHom.ker (mark H) ≤ Q := fun x hx => by
    have := hH x
    rwa [RingHom.mem_ker.mp hx, Int.cast_zero, sub_zero] at this
  have hkq : RingHom.ker (mark H) ≤ primeIdeal H p := fun x hx => by
    rw [mem_primeIdeal, RingHom.mem_ker.mp hx]
    exact dvd_zero _
  rcases eq_primeIdeal_or_eq_ker (hker.trans (hle le_sup_left)) hd with h | h <;>
  rcases eq_primeIdeal_or_eq_ker (hker.trans (hle le_sup_right)) hd' with h' | h'
  · exact hPP' (h.trans h'.symm).le
  · exact hPP' (h ▸ h' ▸ hkq)
  · exact hP'P (h' ▸ h ▸ hkq)
  · exact hPP' (h.trans h'.symm).le

/-- In `A(G)_(p)` two distinct maximal ideals `m ≠ m'` satisfy `(R_m)_{m'} = 0`, by (10.9). -/
theorem exists_mul_eq_zero_of_isMaximal (m m' : Ideal (Localization (pSubmonoid G p)))
    (hm : m.IsMaximal) (hm' : m'.IsMaximal) (hne : m ≠ m') :
    ∃ s ∉ m, ∃ t ∉ m', s * t = 0 := by
  have hP := (IsLocalization.isPrime_iff_isPrime_disjoint (pSubmonoid G p) _ m).mp hm.isPrime
  have hP' := (IsLocalization.isPrime_iff_isPrime_disjoint (pSubmonoid G p) _ m').mp hm'.isPrime
  have := hP.1
  have := hP'.1
  have hiff := fun {I J : Ideal (Localization (pSubmonoid G p))} =>
    IsLocalization.under_le_under_iff (pSubmonoid G p) (Localization (pSubmonoid G p)) (I := I)
      (J := J)
  rcases exists_mul_eq_zero_or_le hP.2 hP'.2 with ⟨s, hs, t, ht, hst⟩ | hle | hle
  · refine ⟨algebraMap _ _ s, hs, algebraMap _ _ t, ht, ?_⟩
    rw [← map_mul, hst, map_zero]
  · exact absurd (hm.eq_of_le hm'.ne_top (hiff.mp hle)) hne
  · exact absurd (hm'.eq_of_le hm.ne_top (hiff.mp hle)).symm hne

/-- **tom Dieck IV (10.10)** for finite `G`: let `M` be an `A(G)_(p)`-module such that the set `J`
of maximal ideals `q` of `A(G)_(p)` with `M_q ≠ 0` is finite. Then `M → Π_{q ∈ J} M_q` is an
isomorphism. -/
theorem bijective_toPiLocalized_burnside {M : Type*} [AddCommGroup M]
    [Module (Localization (pSubmonoid G p)) M]
    (hJ : {m : MaximalSpectrum (Localization (pSubmonoid G p)) |
      Nontrivial (LocalizedModule m.asIdeal.primeCompl M)}.Finite) :
    Function.Bijective (toPiLocalized (M := M) hJ.toFinset) :=
  bijective_toPiLocalized (exists_mul_eq_zero_of_isMaximal (p := p)) hJ.toFinset fun m hm => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
    exact not_nontrivial_iff_subsingleton.mp hm

end BurnsideRing

end TopComb
