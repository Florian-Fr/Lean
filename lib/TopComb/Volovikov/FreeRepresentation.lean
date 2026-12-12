module

public import TopComb.Volovikov.CharacterFamily

@[expose] public section

/-!
# Dold's theorem for free linear representations

Let a nontrivial finite group `G` act on an `n`-connected space `T` and linearly on a real vector
space `V` of dimension at most `n + 1`, freely on `V ∖ 0`. Then every `G`-map `T → V` has a zero
(`exists_eq_zero_of_freeRepresentation`). This is Dold's theorem in the form of
P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Barycenters of points that are constrained to a
polytope skeleton* (arXiv:1411.4417, Lemma 4); A. Dold, *Simple proofs of some Borsuk–Ulam
results*, Contemp. Math. 19 (1983), 65–69.

The proof reduces to Volovikov's theorem for a family of characters (`exists_common_zero`):

* by Cauchy's theorem `G` has an element `g` of prime order `q`, and `ℤ/q` acts on `T` and `V`
  through `k ↦ g^k` (`powHom`); the generator has no nonzero fixed vector in `V`;
* a free real representation `σ` of `ℤ/q` splits into nontrivial characters
  (`exists_family`): there are `m` real-linear functionals `φ_j : V → ℂ` with
  `φ_j (σ h u) = ζ^{a_j h} φ_j u`, `a_j ≠ 0`, real-valued if `q = 2`, with common zero set `0`
  and `m · periodicityDegree q ≤ dim V`. Each `φ_j` is a Fourier coefficient
  `∑_k ζ^{−a k} ℓ (σ k u)` of a real functional `ℓ` (`avgFunctional`); a nonzero vector is
  detected by one with `a ≠ 0`, as the coefficient for `a = 0` vanishes
  (`exists_isEigenFunctional_ne_zero`), and each `φ_j` lowers the dimension of the common kernel
  by at least `periodicityDegree q`, since for odd `q` the value `ζ^a` is not real
  (`finrank_map_ker_add_le`);
* the functions `φ_j ∘ Φ` on `T` have a common zero by `exists_common_zero`, as `T` is
  `(m · periodicityDegree q − 1)`-connected.
-/

noncomputable section

open Module Multiplicative

namespace TopComb.Volovikov

/-! ### Values of the standard character -/

/-- The values of the standard character of `ℤ/2` are real. -/
theorem stdAddChar_two_im (x : ZMod 2) : (ZMod.stdAddChar x : ℂ).im = 0 := by
  have h : (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar x = 1 := by
    rw [← AddChar.map_add_eq_mul]
    have hx : x + x = 0 := by fin_cases x <;> decide
    rw [hx, AddChar.map_zero_eq_one]
  rcases mul_self_eq_one_iff.mp h with h1 | h1 <;> simp [h1]

/-- For an odd prime `q` and `a ≠ 0`, the value `ζ_q^a` of the standard character is not real. -/
theorem stdAddChar_im_ne_zero {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) {a : ZMod q} (ha : a ≠ 0) :
    (ZMod.stdAddChar a : ℂ).im ≠ 0 := by
  intro him
  set c : ℂ := ZMod.stdAddChar a with hc
  have hn : ‖c‖ = 1 := by rw [hc, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hcc : c * c = 1 := by
    have h2 := Complex.normSq_eq_norm_sq c
    rw [hn, Complex.normSq_apply, him] at h2
    apply Complex.ext
    · simp [Complex.mul_re, him]
      nlinarith
    · simp [Complex.mul_im, him]
  have h2a : a + a = 0 := by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul, AddChar.map_zero_eq_one]
    exact hcc
  have h2 : (2 : ZMod q) * a = 0 := by rw [two_mul]; exact h2a
  rcases mul_eq_zero.mp h2 with h | h
  · have hdvd : q ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact_mod_cast h
    exact hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)
  · exact ha h

/-! ### Free real representations of `ℤ/q` -/

section Cyclic

variable {q : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module ℝ V]
  (σ : Representation ℝ (Multiplicative (ZMod q)) V)

/-- A real-linear functional `φ : V → ℂ` transforms by the character `h ↦ ζ_q^{a h}`:
`φ (σ h u) = ζ_q^{a h} φ u`. -/
def IsEigenFunctional (a : ZMod q) (φ : V →ₗ[ℝ] ℂ) : Prop :=
  ∀ (h : Multiplicative (ZMod q)) (u : V), φ (σ h u) = ZMod.stdAddChar (a * toAdd h) * φ u

/-- The Fourier coefficient `u ↦ ∑_k ζ_q^{−a k} ℓ (σ k u)` of a functional `ℓ`. -/
def avgFunctional (ℓ : V →ₗ[ℝ] ℂ) (a : ZMod q) : V →ₗ[ℝ] ℂ :=
  ∑ k : ZMod q, (ZMod.stdAddChar (a * -k) : ℂ) • (ℓ ∘ₗ σ (ofAdd k))

theorem avgFunctional_apply (ℓ : V →ₗ[ℝ] ℂ) (a : ZMod q) (u : V) :
    avgFunctional σ ℓ a u = ∑ k : ZMod q, ZMod.stdAddChar (a * -k) * ℓ (σ (ofAdd k) u) := by
  simp [avgFunctional, LinearMap.sum_apply]

theorem isEigenFunctional_avgFunctional (ℓ : V →ₗ[ℝ] ℂ) (a : ZMod q) :
    IsEigenFunctional σ a (avgFunctional σ ℓ a) := by
  intro h u
  rw [avgFunctional_apply, avgFunctional_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (toAdd h)) _ _ fun k => ?_
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
  simp only [Equiv.coe_addRight, ofAdd_add, ofAdd_toAdd]
  congr 2
  ring

/-- Fourier inversion: the coefficients of `ℓ` sum to `q ℓ`. -/
theorem sum_avgFunctional (ℓ : V →ₗ[ℝ] ℂ) (u : V) :
    ∑ a : ZMod q, avgFunctional σ ℓ a u = q * ℓ u := by
  classical
  simp only [avgFunctional_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  rw [Fintype.sum_eq_single 0 fun k hk => by simp [hk]]
  simp [ZMod.card]

/-- The coefficient for the trivial character vanishes if `σ` has no nonzero fixed vector. -/
theorem avgFunctional_zero (hfix : ∀ v, σ (ofAdd 1) v = v → v = 0) (ℓ : V →ₗ[ℝ] ℂ) (u : V) :
    avgFunctional σ ℓ 0 u = 0 := by
  simp only [avgFunctional_apply, zero_mul, AddChar.map_zero_eq_one, one_mul]
  rw [← map_sum ℓ, hfix (∑ k : ZMod q, σ (ofAdd k) u) ?_, map_zero]
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft 1) _ _ fun k => ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  rfl

/-- For `q = 2`, the coefficients of a real functional are real. -/
theorem avgFunctional_im (h2 : q = 2) (ℓ : Dual ℝ V) (a : ZMod q) (u : V) :
    (avgFunctional σ (Complex.ofRealCLM.toLinearMap ∘ₗ ℓ) a u).im = 0 := by
  subst h2
  simp [avgFunctional_apply, Complex.im_sum, Complex.mul_im, stdAddChar_two_im]

/-- A nonzero vector is detected by a functional transforming by a nontrivial character, real if
`q = 2`. -/
theorem exists_isEigenFunctional_ne_zero (hfix : ∀ v, σ (ofAdd 1) v = v → v = 0) {v : V}
    (hv : v ≠ 0) :
    ∃ a : ZMod q, a ≠ 0 ∧ ∃ φ : V →ₗ[ℝ] ℂ, IsEigenFunctional σ a φ ∧
      (q = 2 → ∀ u, (φ u).im = 0) ∧ φ v ≠ 0 := by
  obtain ⟨ℓ₀, hℓ₀⟩ := Module.Projective.exists_dual_ne_zero ℝ hv
  set ℓ : V →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ ℓ₀ with hℓ
  by_contra! hno
  have hall : ∀ a, avgFunctional σ ℓ a v = 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      exact avgFunctional_zero σ hfix ℓ v
    · exact hno a ha _ (isEigenFunctional_avgFunctional σ ℓ a)
        (fun h2 u => avgFunctional_im σ h2 ℓ₀ a u)
  have hsum := sum_avgFunctional σ ℓ v
  simp only [hall, Finset.sum_const_zero] at hsum
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hℓv : ℓ v = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hq0
  exact hℓ₀ (by simpa [hℓ] using hℓv)

/-- A functional transforming by a nontrivial character and nonzero on an invariant subspace `K`
lowers its dimension by at least `periodicityDegree q`. -/
theorem finrank_map_ker_add_le [FiniteDimensional ℝ V] {K : Submodule ℝ V}
    (hK : ∀ h, ∀ v ∈ K, σ h v ∈ K) {a : ZMod q} (ha : a ≠ 0) {φ : V →ₗ[ℝ] ℂ}
    (hφ : IsEigenFunctional σ a φ) {v : V} (hvK : v ∈ K) (hv : φ v ≠ 0) :
    finrank ℝ ((LinearMap.ker (φ.domRestrict K)).map K.subtype) + periodicityDegree q ≤
      finrank ℝ K := by
  rw [Submodule.finrank_map_subtype_eq,
    ← LinearMap.finrank_range_add_finrank_ker (φ.domRestrict K), add_comm]
  gcongr
  unfold periodicityDegree
  split_ifs with hq
  · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have hmem : φ.domRestrict K ⟨v, hvK⟩ ∈ LinearMap.range (φ.domRestrict K) :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv hmem
  · have htop : LinearMap.range (φ.domRestrict K) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      set c : ℂ := ZMod.stdAddChar a with hc
      have hcim : c.im ≠ 0 := stdAddChar_im_ne_zero hq ha
      have hσv : φ (σ (ofAdd 1) v) = c * φ v := by rw [hφ, toAdd_ofAdd, mul_one]
      set w := φ v
      set t := z / w
      set β : ℝ := t.im / c.im
      set α : ℝ := t.re - β * c.re
      have key : (α : ℂ) + β * c = t := by
        apply Complex.ext
        · simp [α, β]
        · simp [α, β]
          field_simp
      refine ⟨⟨α • v + β • σ (ofAdd 1) v,
        K.add_mem (K.smul_mem _ hvK) (K.smul_mem _ (hK _ _ hvK))⟩, ?_⟩
      rw [LinearMap.domRestrict_apply, map_add, map_smul, map_smul, hσv, Complex.real_smul,
        Complex.real_smul]
      have hz : z = t * w := (div_mul_cancel₀ z hv).symm
      rw [hz]
      linear_combination w * key
    rw [htop, finrank_top, Complex.finrank_real_complex]

/-- **A free real representation of `ℤ/q` splits into nontrivial characters.** For an invariant
subspace `K` of a finite-dimensional representation `σ` of `ℤ/q`, `q` prime, without nonzero
fixed vectors of the generator, there are `m` functionals `φ_j : V → ℂ` transforming by nontrivial
characters `h ↦ ζ_q^{a_j h}`, real if `q = 2`, whose only common zero in `K` is `0`, with
`m · periodicityDegree q ≤ dim K`. -/
theorem exists_family [FiniteDimensional ℝ V] (hfix : ∀ v, σ (ofAdd 1) v = v → v = 0)
    (K : Submodule ℝ V) (hK : ∀ h, ∀ v ∈ K, σ h v ∈ K) :
    ∃ (m : ℕ) (a : Fin m → ZMod q) (φ : Fin m → V →ₗ[ℝ] ℂ), (∀ j, a j ≠ 0) ∧
      (∀ j, IsEigenFunctional σ (a j) (φ j)) ∧ (q = 2 → ∀ j u, (φ j u).im = 0) ∧
      (∀ v ∈ K, (∀ j, φ j v = 0) → v = 0) ∧ m * periodicityDegree q ≤ finrank ℝ K := by
  induction hd : finrank ℝ K using Nat.strong_induction_on generalizing K with
  | _ d ih =>
  by_cases hK0 : ∀ v ∈ K, v = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun _ j => j.elim0, fun v hv _ => hK0 v hv, by simp⟩
  push Not at hK0
  obtain ⟨v, hvK, hv⟩ := hK0
  obtain ⟨a₀, ha₀, φ₀, hφ₀, hreal₀, hφ₀v⟩ := exists_isEigenFunctional_ne_zero σ hfix hv
  set K' := (LinearMap.ker (φ₀.domRestrict K)).map K.subtype with hK'def
  have hmem : ∀ u, u ∈ K' ↔ u ∈ K ∧ φ₀ u = 0 := by
    intro u
    simp only [hK'def, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hu, hφu⟩
      exact ⟨⟨u, hu⟩, hφu, rfl⟩
  have hK' : ∀ h, ∀ u ∈ K', σ h u ∈ K' := by
    intro h u hu
    rw [hmem] at hu ⊢
    exact ⟨hK h u hu.1, by rw [hφ₀, hu.2, mul_zero]⟩
  have hdrop : finrank ℝ K' + periodicityDegree q ≤ finrank ℝ K :=
    finrank_map_ker_add_le σ hK ha₀ hφ₀ hvK hφ₀v
  have hpd : 0 < periodicityDegree q := by
    unfold periodicityDegree
    split_ifs <;> norm_num
  obtain ⟨m, a, φ, ha, hφ, hreal, hzero, hcount⟩ := ih (finrank ℝ K') (by omega) K' hK' rfl
  refine ⟨m + 1, Fin.cons a₀ a, Fin.cons φ₀ φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_succ.2 ⟨by simpa using ha₀, fun j => by simpa using ha j⟩
  · exact Fin.forall_fin_succ.2 ⟨by simpa using hφ₀, fun j => by simpa using hφ j⟩
  · intro h2
    exact Fin.forall_fin_succ.2 ⟨by simpa using hreal₀ h2, fun j => by simpa using hreal h2 j⟩
  · intro u hu hz
    exact hzero u ((hmem u).2 ⟨hu, by simpa using hz 0⟩) fun j => by simpa using hz j.succ
  · rw [add_mul, one_mul]
    omega

end Cyclic

/-! ### Dold's theorem -/

/-- The homomorphism `ℤ/q → G`, `k ↦ g^k`, for `g` of order `q`. -/
def powHom {q : ℕ} [NeZero q] {G : Type*} [Group G] (g : G) (hg : orderOf g = q) :
    Multiplicative (ZMod q) →* G where
  toFun h := g ^ (toAdd h).val
  map_one' := by simp
  map_mul' x y := by
    have hmod := pow_mod_orderOf g ((toAdd x).val + (toAdd y).val)
    rw [hg] at hmod
    rw [toAdd_mul, ZMod.val_add, hmod, pow_add]

end TopComb.Volovikov

namespace TopComb

open Volovikov

/-- **Dold's theorem for free linear representations** (A. Dold, *Simple proofs of some
Borsuk–Ulam results*, 1983; arXiv:1411.4417, Lemma 4). Let a nontrivial finite group `G` act on
an `n`-connected space `T` and linearly on a finite-dimensional real topological vector space `V`
with `dim V ≤ n + 1`, freely on `V ∖ 0`. Then every `G`-equivariant map `Φ : T → V` has a zero.

The proof passes to a subgroup of prime order `q`, splits `V` into nontrivial characters of `ℤ/q`
(`Volovikov.exists_family`) and applies Volovikov's theorem for a family of characters
(`Volovikov.exists_common_zero`). -/
theorem exists_eq_zero_of_freeRepresentation {G : Type} [Group G] [Finite G] [Nontrivial G]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfree : ∀ (g : G) (v : V), v ≠ 0 → ρ g v = v → g = 1) {n : ℕ}
    (hV : finrank ℝ V ≤ n + 1) {T : Type} [TopologicalSpace T] [MulAction G T]
    [ContinuousConstSMul G T] (hT : TopologicalSpace.IsNConnected n T) {Φ : T → V}
    (hΦ : Continuous Φ) (hΦe : ∀ (g : G) (t : T), Φ (g • t) = ρ g (Φ t)) :
    ∃ t, Φ t = 0 := by
  classical
  have := Fintype.ofFinite G
  set q := (Fintype.card G).minFac
  have hq : q.Prime := Nat.minFac_prime Fintype.one_lt_card.ne'
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card q (Nat.minFac_dvd _)
  set ψ := powHom g hg
  let : MulAction (Multiplicative (ZMod q)) T := MulAction.compHom T ψ
  have : ContinuousConstSMul (Multiplicative (ZMod q)) T :=
    ⟨fun h => continuous_const_smul (ψ h)⟩
  set σ : Representation ℝ (Multiplicative (ZMod q)) V := ρ.comp ψ
  have hfix : ∀ v, σ (Multiplicative.ofAdd 1) v = v → v = 0 := by
    intro v hv
    by_contra hv0
    have h1 : ψ (Multiplicative.ofAdd 1) = 1 := hfree _ v hv0 hv
    have hg1 : g = 1 := by simpa [ψ, powHom, ZMod.val_one] using h1
    rw [hg1, orderOf_one] at hg
    exact hq.one_lt.ne hg
  obtain ⟨m, a, φ, ha, hφ, hreal, hzero, hcount⟩ :=
    exists_family σ hfix ⊤ fun _ _ _ => Submodule.mem_top
  rw [finrank_top] at hcount
  let χ : Fin m → (Multiplicative (ZMod q) →* Multiplicative (ZMod q)) :=
    fun j => (AddMonoidHom.mulLeft (a j)).toMultiplicative
  have hχ : ∀ j, χ j ≠ 1 := by
    intro j hj
    have h1 := DFunLike.congr_fun hj (Multiplicative.ofAdd 1)
    exact ha j (by simpa [χ] using h1)
  have hexp : ∀ h : Multiplicative (ZMod q), h ^ q = 1 := fun h => by
    simpa [ZMod.card] using pow_card_eq_one (x := h)
  obtain ⟨t, ht⟩ := exists_common_zero (fun x y => mul_comm x y) hexp χ hχ
    (hT.mono (by rw [Fintype.card_fin]; omega)) (fun j t => φ j (Φ t))
    (fun j => (φ j).continuous_of_finiteDimensional.comp hΦ)
    (fun j h t => by
      rw [ζ_pow_val]
      exact (congrArg (φ j) (hΦe (ψ h) t)).trans (hφ j h (Φ t)))
    (fun h2 j t => hreal h2 j _)
  exact ⟨t, hzero _ Submodule.mem_top ht⟩

end TopComb
