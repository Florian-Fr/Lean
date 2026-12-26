module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Ring.Int.Field
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TopComb.CohenMacaulay.Basic

/-!
# Acyclicity and Cohen–Macaulayness for different coefficients

The vanishing of the integral reduced homology of a complex in the degrees below `m` implies the
vanishing for all coefficients (`TopComb.IsAcyclicBelow.of_int`). This file has the implications in
the other direction, for the condition `TopComb.IsAcyclicBelow R K m`, that `H̃_i(K; R) = 0` for all
`i < m - 1`, and for Cohen–Macaulay complexes.

* `TopComb.Coefficients.isAcyclicBelow_iff_of_algebra`,
  `TopComb.Coefficients.isCohenMacaulay_iff_of_algebra`: extensions of fields do not change the two
  conditions. So the conditions for a field depend only on its characteristic
  (`TopComb.Coefficients.isAcyclicBelow_iff_of_charP`,
  `TopComb.Coefficients.isCohenMacaulay_iff_of_charP`).
* `TopComb.IsAcyclicBelow.of_field`, `TopComb.IsCohenMacaulay.of_field`: **for a finite complex, the
  condition over some field implies the condition over all fields of characteristic zero**, in
  particular over `ℚ`.
* `TopComb.Coefficients.isAcyclicBelow_int_iff`, `TopComb.Coefficients.isCohenMacaulay_int_iff`:
  **for a finite complex, the condition over `ℤ` holds if and only if it holds modulo every prime
  number**. The condition for all `m` is acyclicity.
* `TopComb.Coefficients.isAcyclicBelow_iff_forall_isMaximal`: the same for a principal ideal domain
  and its residue fields.

The last three results need finitely many faces. For example, the infinite telescope of the maps of
degree `2, 3, 4, …` between circles has the first homology group `ℚ`; it is acyclic modulo every
prime number, but not over `ℚ` and not over `ℤ`.

The proofs treat one degree at a time and use only that there are finitely many faces in this
degree. If `H̃_{j-1}(S; R/p) = 0` for a principal ideal `(p)` of a noetherian domain `R`, then a
cycle over `R` is the sum of a boundary and of `p` times a cycle. By Nakayama's lemma some
`r ≡ 1 mod p` satisfies `r • H̃_{j-1}(S; R) = 0` (`TopComb.Coefficients.exists_smul_eq_bd`).

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier (1995), 1819–1872,
  (11.1) and (11.5).
-/

@[expose] public section

open Finset Finsupp TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

open SetChain

namespace Coefficients

/-! ### One degree -/

section Degree

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)} {j : ℕ}

omit [LinearOrder α] in
theorem supp_mapRange {A B : Type*} [CommRing A] [CommRing B] {f : A → B} (hf : f 0 = 0)
    {c : Finset α →₀ A} (hc : supp A S j c) : supp B S j (c.mapRange f hf) := by
  rw [supp_iff] at hc ⊢
  refine fun s hs => hc s fun h => hs ?_
  rw [mapRange_apply, h, hf]

omit [LinearOrder α] in
theorem mapCoeff_injective {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) : Function.Injective (mapCoeff φ : (Finset α →₀ A) → _) :=
  mapRange_injective _ (map_zero φ) hφ

/-- If `A → B` has a linear left inverse, the homology with coefficients in `A` is a direct summand
of that with coefficients in `B`. So if the second group vanishes, the first does. -/
theorem acyc_of_leftInverse {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (π : B →ₗ[A] A)
    (hπ : π 1 = 1) (h : Acyc B S j) : Acyc A S j := by
  have hπ' : ∀ a : A, π (algebraMap A B a) = a := fun a => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul, mul_one]
  have hbd : ∀ c : Finset α →₀ B,
      bd A (c.mapRange π (map_zero π)) = (bd B c).mapRange π (map_zero π) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      rw [mapRange_add (map_add π), map_add, hc, hd, map_add, mapRange_add (map_add π)]
    | single s b =>
      rw [mapRange_single, bd_single, bd_single, ← mapCoeff_bdFace (algebraMap A B)]
      ext t
      rw [Finsupp.smul_apply, mapRange_apply, Finsupp.smul_apply, mapCoeff, mapRange_apply,
        smul_eq_mul, smul_eq_mul, mul_comm b, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  intro z hz hbz
  obtain ⟨y, hy, hby⟩ := h (mapCoeff (algebraMap A B) z) (supp_mapRange _ hz) (by
    rw [← mapCoeff_bd, hbz, mapCoeff, mapRange_zero])
  refine ⟨_, supp_mapRange (map_zero π) hy, ?_⟩
  rw [hbd, hby]
  ext t
  rw [mapRange_apply, mapCoeff, mapRange_apply, hπ']

/-- Extensions of fields: the homology with coefficients in the smaller field vanishes if that with
coefficients in the larger field does. -/
theorem acyc_of_algebra {F k : Type*} [Field F] [Field k] [Algebra F k] (h : Acyc k S j) :
    Acyc F S j := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap F k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F k).injective)
  refine acyc_of_leftInverse π ?_ h
  simpa using LinearMap.congr_fun hπ 1

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- **From a residue ring to the domain.** Let `R` be a noetherian domain and let `B` be the
quotient of `R` by a principal ideal `(p)`. If there are finitely many faces with `j` vertices and
the homology with coefficients in `B` vanishes in this degree, then the homology with coefficients
in `R` is annihilated by an element `r ≡ 1 mod p`. -/
theorem exists_smul_eq_bd {B : Type*} [CommRing B] (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hfin : (faces S j).Finite) {φ : R →+* B} (hφ : Function.Surjective φ) {p : R}
    (hp : RingHom.ker φ = Ideal.span {p}) (h : Acyc B S j) :
    ∃ r, r - 1 ∈ Ideal.span {p} ∧ ∀ z, supp R S j z → bd R z = 0 →
      ∃ y, supp R S (j + 1) y ∧ bd R y = r • z := by
  classical
  let Z : Submodule R (Finset α →₀ R) := supported R R (faces S j) ⊓ LinearMap.ker (bd R)
  let M : Submodule R (Finset α →₀ R) := (supported R R (faces S (j + 1))).map (bd R)
  have hZ : Z.FG := by
    have := hfin.to_subtype
    have : Module.Finite R (supported R R (faces S j)) :=
      Module.Finite.equiv (supportedEquivFinsupp _).symm
    have hn : IsNoetherian R (supported R R (faces S j)) :=
      isNoetherian_of_isNoetherianRing_of_finite R (supported R R (faces S j))
    exact (isNoetherian_submodule.1 hn) Z inf_le_left
  -- division by `p`, and a section of `φ`
  have ht : ∃ t : R → R, t 0 = 0 ∧ ∀ a, φ a = 0 → a = p * t a := by
    refine ⟨fun a => if h : a ≠ 0 ∧ p ∣ a then h.2.choose else 0, dite_eq_right (by simp),
      fun a ha => ?_⟩
    have ha' : p ∣ a := Ideal.mem_span_singleton.1 (hp ▸ RingHom.mem_ker.2 ha)
    by_cases h0 : a = 0
    · subst h0
      simp
    · have hd : a ≠ 0 ∧ p ∣ a := ⟨h0, ha'⟩
      simp only [dite_eq_left hd]
      exact hd.2.choose_spec
  have hs : ∃ s : B → R, s 0 = 0 ∧ ∀ b, φ (s b) = b := by
    refine ⟨fun b => if b = 0 then 0 else Function.surjInv hφ b, ite_eq_left rfl, fun b => ?_⟩
    by_cases h0 : b = 0
    · simp [h0]
    · simp only [ite_eq_right h0, Function.surjInv_eq hφ b]
  obtain ⟨t, ht0, ht⟩ := ht
  obtain ⟨s, hs0, hs⟩ := hs
  have key : Z ≤ M ⊔ Ideal.span {p} • Z := by
    rintro z ⟨hz, hbz⟩
    obtain ⟨y, hy, hby⟩ := h (mapCoeff φ z) (supp_mapRange _ hz) (by
      rw [← mapCoeff_bd, show bd R z = 0 from hbz, mapCoeff, mapRange_zero])
    let y' := y.mapRange s hs0
    have hy' : supp R S (j + 1) y' := supp_mapRange hs0 hy
    have hyy : mapCoeff φ y' = y := by
      ext σ
      rw [mapCoeff, mapRange_apply, mapRange_apply, hs]
    let w := (z - bd R y').mapRange t ht0
    have hw : supp R S j w := supp_mapRange ht0 (supp_sub R hz (supp_bd R hS hy'))
    have hzw : z - bd R y' = p • w := by
      ext σ
      rw [Finsupp.smul_apply, mapRange_apply, smul_eq_mul]
      refine ht _ ?_
      have h₁ : mapCoeff φ (z - bd R y') = 0 := by
        rw [mapCoeff_sub, mapCoeff_bd, hyy, hby, sub_self]
      simpa [mapCoeff] using DFunLike.congr_fun h₁ σ
    have hzeq : z = bd R y' + p • w := by rw [← hzw, add_sub_cancel]
    have hM : bd R y' ∈ M := ⟨y', hy', rfl⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [hzeq, zero_smul, add_zero]
      exact Submodule.mem_sup_left hM
    · have hbw : bd R w = 0 := by
        have h₁ : p • bd R w = 0 := by
          rw [← map_smul, ← hzw, map_sub, bd_bd, sub_zero]
          exact hbz
        exact (smul_eq_zero.1 h₁).resolve_left hp0
      rw [hzeq]
      exact add_mem (Submodule.mem_sup_left hM) (Submodule.mem_sup_right
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self p) ⟨hw, hbw⟩))
  obtain ⟨r, hr, hrZ⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hZ le_rfl key
  refine ⟨r, hr, fun z hz hbz => ?_⟩
  obtain ⟨y, hy, hby⟩ := hrZ (Submodule.smul_mem_pointwise_smul z r Z ⟨hz, hbz⟩)
  exact ⟨y, hy, hby⟩

/-- Let `R` be a noetherian domain with field of fractions `F`, and let `B` be the quotient of `R`
by a principal ideal different from `R`. If there are finitely many faces with `j` vertices and the
homology with coefficients in `B` vanishes in this degree, the homology with coefficients in `F`
vanishes. -/
theorem acyc_fractionRing {B F : Type*} [CommRing B] [Nontrivial B] [Field F] [Algebra R F]
    [IsFractionRing R F] (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hfin : (faces S j).Finite) {φ : R →+* B}
    (hφ : Function.Surjective φ) {p : R} (hp : RingHom.ker φ = Ideal.span {p}) (h : Acyc B S j) :
    Acyc F S j := by
  classical
  obtain ⟨r, hr, hrZ⟩ := exists_smul_eq_bd hS hfin hφ hp h
  have hinj := IsFractionRing.injective R F
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [← hp, RingHom.mem_ker, zero_sub, map_neg, map_one, neg_eq_zero] at hr
    exact one_ne_zero hr
  intro z hz hbz
  -- a common denominator of the coefficients
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) z.support z
  have hb' : ∀ σ, ∃ a, algebraMap R F a = b.1 • z σ := fun σ => by
    by_cases hσ : σ ∈ z.support
    · exact hb σ hσ
    · exact ⟨0, by rw [notMem_support_iff.1 hσ, smul_zero, map_zero]⟩
  choose a ha using hb'
  have ha0 : ∀ σ, a σ ≠ 0 → σ ∈ z.support := fun σ h => by
    refine mem_support_iff.2 fun h0 => h (hinj ?_)
    rw [ha, h0, smul_zero, map_zero]
  let z' : Finset α →₀ R := onFinset z.support a ha0
  have hzz : mapCoeff (algebraMap R F) z' = algebraMap R F b • z := by
    ext σ
    rw [mapCoeff, mapRange_apply, onFinset_apply, ha, Finsupp.smul_apply, Algebra.smul_def,
      smul_eq_mul]
  have hz' : supp R S j z' := by
    rw [supp_iff] at hz ⊢
    exact fun σ hσ => hz σ (mem_support_iff.1 (ha0 σ hσ))
  obtain ⟨y, hy, hby⟩ := hrZ z' hz' (mapCoeff_injective hinj (by
    rw [mapCoeff_bd, hzz, map_smul, hbz, smul_zero, mapCoeff, mapRange_zero]))
  have hu : algebraMap R F (r * b) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj]
    exact mul_ne_zero hr0 (nonZeroDivisors.ne_zero b.2)
  refine ⟨(algebraMap R F (r * b))⁻¹ • mapCoeff (algebraMap R F) y,
    Submodule.smul_mem _ _ (supp_mapRange _ hy), ?_⟩
  rw [map_smul, ← mapCoeff_bd, hby, mapCoeff_smul, hzz, smul_smul (algebraMap R F r), ← map_mul,
    smul_smul, inv_mul_cancel₀ hu, one_smul]

/-- Let `R` be a principal ideal domain. If there are finitely many faces with `j` vertices and the
homology vanishes in this degree for the residue fields of all maximal ideals, then it vanishes for
`R`. -/
theorem acyc_of_forall_isMaximal [IsPrincipalIdealRing R] (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hfin : (faces S j).Finite) (h : ∀ I : Ideal R, I.IsMaximal → Acyc (R ⧸ I) S j) :
    Acyc R S j := by
  let J : Ideal R := (supported R R (faces S (j + 1)) |>.map (bd R)).colon
    (supported R R (faces S j) ⊓ LinearMap.ker (bd R) : Submodule R (Finset α →₀ R))
  suffices hJ : J = ⊤ by
    intro z hz hbz
    obtain ⟨y, hy, hby⟩ := Submodule.mem_colon.1 (hJ ▸ Submodule.mem_top : (1 : R) ∈ J) z ⟨hz, hbz⟩
    exact ⟨y, hy, hby.trans (one_smul R z)⟩
  by_contra hJ
  obtain ⟨I, hI, hJI⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨r, hr, hrZ⟩ := exists_smul_eq_bd hS hfin (Ideal.Quotient.mk_surjective (I := I))
    ((Ideal.mk_ker).trans hp) (h I hI)
  have hrJ : r ∈ J := Submodule.mem_colon.2 fun z hz => by
    obtain ⟨y, hy, hby⟩ := hrZ z hz.1 hz.2
    exact ⟨y, hy, hby⟩
  refine hI.ne_top ((Ideal.eq_top_iff_one I).2 ?_)
  have := sub_mem (hJI hrJ) (hp ▸ hr : r - 1 ∈ I)
  rwa [sub_sub_cancel] at this

end Degree

/-! ### Complexes -/

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {m : ℕ}

theorem finite_faces_augFaces (hK : K.faces.Finite) (j : ℕ) : (faces (augFaces K) j).Finite :=
  ((Set.finite_singleton ∅).union hK).subset fun _ hs => hs.1

theorem finite_faces_link [DecidableEq ι] (hK : K.faces.Finite) (σ : Finset ι) :
    (link K σ).faces.Finite := hK.subset fun _ hτ => (mem_link.1 hτ).1

/-- **Extensions of fields do not change the vanishing of the reduced homology.** The complex may be
infinite. -/
theorem isAcyclicBelow_iff_of_algebra (F k : Type*) [Field F] [Field k] [Algebra F k] :
    IsAcyclicBelow k K m ↔ IsAcyclicBelow F K m :=
  ⟨fun h o j hj => acyc_of_algebra (h o j hj), fun h => h.ringHom (algebraMap F k)⟩

/-- **The vanishing of the reduced homology for a field depends only on the characteristic.** -/
theorem isAcyclicBelow_iff_of_charP (p : ℕ) (k k' : Type*) [Field k] [Field k'] [CharP k p]
    [CharP k' p] : IsAcyclicBelow k K m ↔ IsAcyclicBelow k' K m := by
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have := Fact.mk hp
    let _ := ZMod.algebra k p
    let _ := ZMod.algebra k' p
    exact (isAcyclicBelow_iff_of_algebra (ZMod p) k).trans
      (isAcyclicBelow_iff_of_algebra (ZMod p) k').symm
  · have := CharP.charP_to_charZero k
    have := CharP.charP_to_charZero k'
    exact (isAcyclicBelow_iff_of_algebra ℚ k).trans (isAcyclicBelow_iff_of_algebra ℚ k').symm

/-- Let `R` be a principal ideal domain. The reduced homology of a finite complex with coefficients
in `R` vanishes below a degree if and only if this holds for all residue fields of `R`. -/
theorem isAcyclicBelow_iff_forall_isMaximal {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (hK : K.faces.Finite) :
    IsAcyclicBelow R K m ↔ ∀ I : Ideal R, I.IsMaximal → IsAcyclicBelow (R ⧸ I) K m :=
  ⟨fun h I _ => h.ringHom (Ideal.Quotient.mk I), fun h o j hj =>
    acyc_of_forall_isMaximal augFaces_down (finite_faces_augFaces hK j) fun I hI => h I hI o j hj⟩

/-- **The reduced homology of a finite complex with coefficients in `ℤ` vanishes below a degree if
and only if this holds modulo every prime number.** See (11.1) of A. Björner, *Topological methods*
(1995). -/
theorem isAcyclicBelow_int_iff (hK : K.faces.Finite) :
    IsAcyclicBelow ℤ K m ↔ ∀ p : ℕ, p.Prime → IsAcyclicBelow (ZMod p) K m := by
  refine ⟨fun h p _ => h.of_int, fun h => (isAcyclicBelow_iff_forall_isMaximal hK).2 fun I hI => ?_⟩
  obtain ⟨n, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  rw [← Ideal.span, ← Int.span_natAbs] at hI ⊢
  have hn : n.natAbs ≠ 0 := fun h0 => by
    have := Ring.ne_bot_of_isMaximal_of_not_isField hI Int.not_isField
    simp [h0] at this
  have hp : n.natAbs.Prime := Nat.prime_iff_prime_int.2
    ((Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hn)).1 hI.isPrime)
  exact (h _ hp).ringHom (Int.quotientSpanNatEquivZMod n.natAbs).symm.toRingHom

end Coefficients

/-- **Acyclicity over a field implies acyclicity in characteristic zero.** Let `K` be a finite
complex whose reduced homology with coefficients in some field `k` vanishes below a degree. Then the
same holds for every field `F` of characteristic zero, for example for `ℚ`. See (11.1) of
A. Björner, *Topological methods* (1995). -/
theorem IsAcyclicBelow.of_field {ι : Type*} {K : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hK : K.faces.Finite) {k : Type*} [Field k] (h : IsAcyclicBelow k K m) (F : Type*) [Field F]
    [CharZero F] : IsAcyclicBelow F K m := by
  rw [Coefficients.isAcyclicBelow_iff_of_algebra ℚ F]
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have := Fact.mk hpp
    let _ := ZMod.algebra k p
    rw [Coefficients.isAcyclicBelow_iff_of_algebra (ZMod p) k] at h
    exact fun o j hj => Coefficients.acyc_fractionRing augFaces_down
      (Coefficients.finite_faces_augFaces hK j) (φ := Int.castRingHom (ZMod p))
      ZMod.intCast_surjective (ZMod.ker_intCastRingHom p) (h o j hj)
  · have := CharP.charP_to_charZero k
    exact (Coefficients.isAcyclicBelow_iff_of_algebra ℚ k).1 h

/-! ### Cohen–Macaulay complexes -/

section CohenMacaulay

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

namespace Coefficients

/-- **Extensions of fields do not change the Cohen–Macaulay property.** -/
theorem isCohenMacaulay_iff_of_algebra (F k : Type*) [Field F] [Field k] [Algebra F k] :
    IsCohenMacaulay k K ↔ IsCohenMacaulay F K :=
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => isAcyclicBelow_iff_of_algebra F k

/-- **The Cohen–Macaulay property over a field depends only on the characteristic.** -/
theorem isCohenMacaulay_iff_of_charP (p : ℕ) (k k' : Type*) [Field k] [Field k'] [CharP k p]
    [CharP k' p] : IsCohenMacaulay k K ↔ IsCohenMacaulay k' K :=
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => isAcyclicBelow_iff_of_charP p k k'

/-- Let `R` be a principal ideal domain. A finite complex is Cohen–Macaulay over `R` if and only if
it is Cohen–Macaulay over all residue fields of `R`. -/
theorem isCohenMacaulay_iff_forall_isMaximal {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (hK : K.faces.Finite) :
    IsCohenMacaulay R K ↔ ∀ I : Ideal R, I.IsMaximal → IsCohenMacaulay (R ⧸ I) K :=
  ⟨fun h I _ => h.ringHom (Ideal.Quotient.mk I), fun h σ hσ τ hτ =>
    (isAcyclicBelow_iff_forall_isMaximal (finite_faces_link hK σ)).2 fun I hI => h I hI σ hσ τ hτ⟩

/-- **A finite complex is Cohen–Macaulay over `ℤ` if and only if it is Cohen–Macaulay modulo every
prime number.** See (11.5) of A. Björner, *Topological methods* (1995). -/
theorem isCohenMacaulay_int_iff (hK : K.faces.Finite) :
    IsCohenMacaulay ℤ K ↔ ∀ p : ℕ, p.Prime → IsCohenMacaulay (ZMod p) K :=
  ⟨fun h _ _ => h.of_int, fun h σ hσ τ hτ =>
    (isAcyclicBelow_int_iff (finite_faces_link hK σ)).2 fun p hp => h p hp σ hσ τ hτ⟩

end Coefficients

/-- **Finite Cohen–Macaulay complexes over a field are Cohen–Macaulay in characteristic zero.** A
finite complex that is Cohen–Macaulay over some field is Cohen–Macaulay over every field of
characteristic zero, for example over `ℚ`. See (11.5) of A. Björner, *Topological methods*
(1995). -/
theorem IsCohenMacaulay.of_field (hK : K.faces.Finite) {k : Type*} [Field k]
    (h : IsCohenMacaulay k K) (F : Type*) [Field F] [CharZero F] : IsCohenMacaulay F K :=
  fun σ hσ τ hτ => (h σ hσ τ hτ).of_field (Coefficients.finite_faces_link hK σ) F

end CohenMacaulay

end TopComb
