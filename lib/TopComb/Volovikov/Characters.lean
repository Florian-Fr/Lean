module

public import TopComb.Prime.Volovikov
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

/-!
# Characters of an elementary abelian `H ≤ 𝔖_r` and a cover of `S(W_r^{⊕D})`

Part A of the proof of Volovikov's theorem (see `Volovikov/Assembly.lean`). Let `H ≤ 𝔖_r` be
abelian of exponent a prime `p`, without fixed points on `S(W_r^{⊕D})`, `D ≥ 1`.

* `card_eq_of_forall_SW`: `H` is transitive (`transitive_of_forall_SW`) and abelian, hence
  regular (`bijective_apply`: `h ↦ h i₀` is a bijection `H ≃ [r]`), so `|H| = r`.
* `card_hom_eq`, `exists_hom_ne_one`: an elementary abelian `p`-group `G` is an `𝔽_p`-vector space,
  its characters `G →* Multiplicative (ZMod p)` are the linear forms; there are `|G|` of them and
  they separate points.
* `eq_zero_of_forall_sum_eq_zero`: Fourier inversion with `ψ = ZMod.stdAddChar`.
* `charCoeff p i₀ χ t y = ∑_{h ∈ H} y (h i₀) t · ζ^{χ h}` (a Fourier coefficient), with
  `ζ = ζ p = exp (2πi/p)`. As `tupAct h y = y ∘ h⁻¹`, it satisfies
  `charCoeff (h • y) = ζ^{χ h} · charCoeff y` (`charCoeff_tupAct`; the sign is `ζ^{+χ}`),
  `charCoeff_{χ⁻¹} = conj charCoeff_χ` (`charCoeff_inv`), and it is real for `p = 2`.
* `exists_character_cover`: the cover of `S(W_r^{⊕D})` by the nonvanishing loci of `charCoeff` for
  `χ` in a set `reps` of representatives of the nontrivial characters modulo `χ ~ χ⁻¹`.
-/

noncomputable section

open Finset Complex

namespace TopComb.Volovikov

/-! ### The root of unity `ζ p` -/

/-- The primitive `p`-th root of unity `ζ p = exp (2πi/p)`. -/
def ζ (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

theorem ζ_pow_val {p : ℕ} [NeZero p] (a : ZMod p) : ζ p ^ a.val = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ζ, ← Complex.exp_nat_mul]
  congr 1
  ring

/-! ### Characters of a finite group of exponent `p` -/

section Abstract

variable {G : Type*} [Group G] {p : ℕ} [NeZero p]

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- Summing a nontrivial character value over all characters gives `0`. -/
theorem sum_hom_apply_eq_zero [Fintype (G →* Multiplicative (ZMod p))] {g : G}
    {χ₀ : G →* Multiplicative (ZMod p)} (hχ₀ : χ₀ g ≠ 1) :
    ∑ χ : G →* Multiplicative (ZMod p), ψ (Multiplicative.toAdd (χ g)) = 0 := by
  set S := ∑ χ : G →* Multiplicative (ZMod p), ψ (Multiplicative.toAdd (χ g))
  have hS : S = ψ (Multiplicative.toAdd (χ₀ g)) * S := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun χ => ?_).symm
    simp [AddChar.map_add_eq_mul]
  have hne : ψ (Multiplicative.toAdd (χ₀ g)) ≠ 1 := by
    rw [← AddChar.map_zero_eq_one ψ, Ne, ZMod.injective_stdAddChar.eq_iff]
    exact hχ₀
  have h0 : (1 - ψ (Multiplicative.toAdd (χ₀ g))) * S = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Fourier inversion: if the characters into `ZMod p` separate the points of `G` and all
Fourier coefficients of `f : G → ℂ` vanish, then `f = 0`. -/
theorem eq_zero_of_forall_sum_eq_zero [Fintype G] [Fintype (G →* Multiplicative (ZMod p))]
    (hsep : ∀ g : G, g ≠ 1 → ∃ χ : G →* Multiplicative (ZMod p), χ g ≠ 1) {f : G → ℂ}
    (hf : ∀ χ : G →* Multiplicative (ZMod p), ∑ g, f g * ψ (Multiplicative.toAdd (χ g)) = 0) :
    f = 0 := by
  classical
  funext g₀
  have key : ∀ g : G, ∑ χ : G →* Multiplicative (ZMod p),
      ψ (Multiplicative.toAdd (χ g)) * ψ (Multiplicative.toAdd (χ g₀⁻¹)) =
      if g = g₀ then (Fintype.card (G →* Multiplicative (ZMod p)) : ℂ) else 0 := by
    intro g
    simp_rw [← AddChar.map_add_eq_mul, ← toAdd_mul, ← map_mul]
    split_ifs with hg
    · simp [hg]
    · obtain ⟨χ₀, hχ₀⟩ := hsep (g * g₀⁻¹) (by rwa [Ne, mul_inv_eq_one])
      exact sum_hom_apply_eq_zero hχ₀
  have h : ∑ χ : G →* Multiplicative (ZMod p),
      (∑ g, f g * ψ (Multiplicative.toAdd (χ g))) * ψ (Multiplicative.toAdd (χ g₀⁻¹)) = 0 :=
    Finset.sum_eq_zero fun χ _ => by rw [hf χ, zero_mul]
  simp_rw [Finset.sum_mul, mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum, key, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ,
    ite_true] at h
  have hc : (Fintype.card (G →* Multiplicative (ZMod p)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp h).resolve_right hc

end Abstract

/-! ### Duality for elementary abelian `p`-groups -/

section Dual

instance {G : Type*} [Group G] [Finite G] {p : ℕ} [NeZero p] :
    Finite (G →* Multiplicative (ZMod p)) :=
  DFunLike.finite _

theorem card_dual_eq {V : Type*} [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] : Nat.card (Module.Dual (ZMod p) V) = Nat.card V := by
  classical
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  exact (Nat.card_congr (Module.finBasis (ZMod p) V).toDualEquiv.toEquiv).symm

theorem dual_sep {V : Type*} [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (v : V) : (∀ φ : Module.Dual (ZMod p) V, φ v = 0) ↔ v = 0 :=
  Module.forall_dual_apply_eq_zero_iff (ZMod p) v

variable {G : Type*} [CommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- An elementary abelian `p`-group, written additively, as an `𝔽_p`-vector space. -/
abbrev zmodModuleOfPow (hpow : ∀ g : G, g ^ p = 1) : Module (ZMod p) (Additive G) :=
  AddCommGroup.zmodModule fun x => by
    rw [← ofMul_toMul x, ← ofMul_pow, hpow, ofMul_one]

/-- The characters of `G` into `ZMod p` are the `𝔽_p`-linear forms on `Additive G`. -/
def homEquivDual (hpow : ∀ g : G, g ^ p = 1) :
    letI := zmodModuleOfPow hpow
    (G →* Multiplicative (ZMod p)) ≃ Module.Dual (ZMod p) (Additive G) :=
  letI := zmodModuleOfPow hpow
  MonoidHom.toAdditiveLeft.trans (AddMonoidHom.toZModLinearMapEquiv p).toEquiv

omit [Finite G] in
theorem homEquivDual_apply (hpow : ∀ g : G, g ^ p = 1) (χ : G →* Multiplicative (ZMod p))
    (g : G) : homEquivDual hpow χ (Additive.ofMul g) = Multiplicative.toAdd (χ g) := rfl

/-- An elementary abelian `p`-group has as many characters into `ZMod p` as elements. -/
theorem card_hom_eq (hpow : ∀ g : G, g ^ p = 1) :
    Nat.card (G →* Multiplicative (ZMod p)) = Nat.card G := by
  let _ : Module (ZMod p) (Additive G) := zmodModuleOfPow hpow
  rw [Nat.card_congr (homEquivDual hpow), card_dual_eq]
  rfl

omit [Finite G] in
/-- The characters of an elementary abelian `p`-group into `ZMod p` separate points. -/
theorem exists_hom_ne_one (hpow : ∀ g : G, g ^ p = 1) {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* Multiplicative (ZMod p), χ g ≠ 1 := by
  let _ : Module (ZMod p) (Additive G) := zmodModuleOfPow hpow
  by_contra! h
  apply hg
  have := (dual_sep (Additive.ofMul g)).mp fun φ => by
    obtain ⟨χ, rfl⟩ := (homEquivDual hpow).surjective φ
    rw [homEquivDual_apply, h χ, toAdd_one]
  exact this

/-- `card_hom_eq` for a group given with a commutativity hypothesis. -/
theorem card_hom_eq_of_comm {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hcomm : ∀ a b : G, a * b = b * a) (hpow : ∀ g : G, g ^ p = 1) :
    Nat.card (G →* Multiplicative (ZMod p)) = Nat.card G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  exact card_hom_eq hpow

/-- `exists_hom_ne_one` for a group given with a commutativity hypothesis. -/
theorem exists_hom_ne_one_of_comm {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hcomm : ∀ a b : G, a * b = b * a) (hpow : ∀ g : G, g ^ p = 1) {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* Multiplicative (ZMod p), χ g ≠ 1 := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  exact exists_hom_ne_one hpow hg

end Dual

/-! ### Representatives modulo `x ~ x⁻¹` -/

section Reps

variable {X : Type*} [Group X] [Fintype X] [DecidableEq X]

/-- The representatives `{x ≠ 1 | e x ≤ e x⁻¹}` of the nontrivial elements modulo `x ~ x⁻¹`. -/
def reps (e : X → ℕ) : Finset X :=
  univ.filter fun x => x ≠ 1 ∧ e x ≤ e x⁻¹

theorem mem_reps {e : X → ℕ} {x : X} : x ∈ reps e ↔ x ≠ 1 ∧ e x ≤ e x⁻¹ := by
  simp [reps]

/-- If all elements are involutions, every nontrivial element is a representative. -/
theorem card_reps_of_inv_eq (e : X → ℕ) (h : ∀ x : X, x⁻¹ = x) :
    (reps e).card = Fintype.card X - 1 := by
  have : reps e = univ.erase 1 := by
    ext x
    simp [mem_reps, h x]
  rw [this, card_erase_of_mem (mem_univ _), card_univ]

/-- If no nontrivial element is an involution, the representatives are half of the nontrivial
elements. -/
theorem card_reps_of_inv_ne (e : X → ℕ) (he : Function.Injective e)
    (h : ∀ x : X, x ≠ 1 → x⁻¹ ≠ x) : (reps e).card * 2 = Fintype.card X - 1 := by
  set N := univ.erase (1 : X)
  have hR : reps e = N.filter fun x => e x ≤ e x⁻¹ := by
    ext x
    simp [mem_reps, N]
  have hsplit := Finset.card_filter_add_card_filter_not (s := N)
    (fun x : X => e x ≤ e x⁻¹)
  have hbij : (N.filter fun x => ¬ e x ≤ e x⁻¹).card = (N.filter fun x => e x ≤ e x⁻¹).card := by
    refine Finset.card_nbij' (fun x => x⁻¹) (fun x => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [N, Finset.coe_filter, Finset.mem_erase, mem_univ, and_true,
        Set.mem_ofPred_eq] at hx ⊢
      exact ⟨inv_ne_one.mpr hx.1, by rw [inv_inv]; omega⟩
    · intro x hx
      simp only [N, Finset.coe_filter, Finset.mem_erase, mem_univ, and_true,
        Set.mem_ofPred_eq] at hx ⊢
      refine ⟨inv_ne_one.mpr hx.1, ?_⟩
      rw [inv_inv]
      have hne : e x ≠ e x⁻¹ := fun hx' => h x hx.1 (he hx').symm
      omega
    · intro x _
      simp
    · intro x _
      simp
  rw [hR]
  rw [card_erase_of_mem (mem_univ _), card_univ] at hsplit
  omega

end Reps

/-! ### Characters into `ZMod p` and the involution `χ ↦ χ⁻¹` -/

section ZModChar

variable {G : Type*} [Group G] {p : ℕ}

theorem hom_inv_eq_self (hp : p = 2) (χ : G →* Multiplicative (ZMod p)) : χ⁻¹ = χ := by
  subst hp
  ext g
  rw [MonoidHom.inv_apply]
  exact congrArg Multiplicative.ofAdd (ZMod.neg_eq_self_mod_two (Multiplicative.toAdd (χ g)))

theorem hom_inv_ne_self (hp : p.Prime) (hp2 : p ≠ 2) {χ : G →* Multiplicative (ZMod p)}
    (hχ : χ ≠ 1) : χ⁻¹ ≠ χ := by
  intro h
  apply hχ
  ext g
  have hg := congrArg Multiplicative.toAdd (DFunLike.congr_fun h g)
  rw [MonoidHom.inv_apply, toAdd_inv] at hg
  rcases (ZMod.neg_eq_self_iff _).mp hg with h0 | h2
  · exact congrArg Multiplicative.ofAdd h0
  · exfalso
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact hp2 h
    · omega

end ZModChar

/-! ### Regularity of a transitive abelian `H ≤ 𝔖_r` -/

section Perm

variable {r D : ℕ} {H : Subgroup (Equiv.Perm (Fin r))}

/-- In a transitive abelian permutation group, only `1` has a fixed point. -/
theorem eq_one_of_apply_eq (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g)
    (htrans : ∀ i₀ i : Fin r, ∃ h ∈ H, h i₀ = i) {h : Equiv.Perm (Fin r)} (hh : h ∈ H)
    {i₀ : Fin r} (hfix : h i₀ = i₀) : h = 1 := by
  ext i
  obtain ⟨g, hg, rfl⟩ := htrans i₀ i
  rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, hcomm h hh g hg, Equiv.Perm.mul_apply, hfix]

/-- A transitive abelian permutation group acts regularly: `h ↦ h i₀` is a bijection. -/
theorem bijective_apply (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g)
    (htrans : ∀ i₀ i : Fin r, ∃ h ∈ H, h i₀ = i) (i₀ : Fin r) :
    Function.Bijective fun h : H => (h : Equiv.Perm (Fin r)) i₀ := by
  refine ⟨fun g h hgh => ?_, fun i => ?_⟩
  · have hfix : ((h : Equiv.Perm (Fin r))⁻¹ * g) i₀ = i₀ := by
      simp only at hgh
      rw [Equiv.Perm.mul_apply, hgh, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have h1 := eq_one_of_apply_eq hcomm htrans (H.mul_mem (H.inv_mem h.2) g.2) hfix
    exact Subtype.ext (inv_mul_eq_one.mp h1).symm
  · obtain ⟨h, hh, rfl⟩ := htrans i₀ i
    exact ⟨⟨h, hh⟩, rfl⟩

/-- `H` without fixed points on `S(W_r^{⊕D})`, `D ≥ 1`, abelian, has exactly `r` elements. -/
theorem card_eq_of_forall_SW (hr : 0 < r) (hD : 0 < D)
    (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g) (hfix : ∀ y ∈ SW r D, ∃ h ∈ H, tupAct h y ≠ y) :
    Nat.card H = r := by
  rw [Nat.card_eq_of_bijective _ (bijective_apply hcomm (transitive_of_forall_SW hD hfix)
    ⟨0, hr⟩), Nat.card_eq_fintype_card, Fintype.card_fin]

end Perm

/-! ### Fourier coefficients -/

section Fourier

variable {r D p : ℕ} {H : Subgroup (Equiv.Perm (Fin r))} [Fintype H]

/-- The Fourier coefficient `ŷ_t(χ) = ∑_{h ∈ H} y (h i₀) t · ζ^{χ h}`. -/
def charCoeff (p : ℕ) (i₀ : Fin r) (χ : H →* Multiplicative (ZMod p)) (t : Fin D)
    (y : Fin r → Fin D → ℝ) : ℂ :=
  ∑ h : H, (y ((h : Equiv.Perm (Fin r)) i₀) t : ℂ) * ζ p ^ (Multiplicative.toAdd (χ h)).val

theorem charCoeff_eq [NeZero p] (i₀ : Fin r) (χ : H →* Multiplicative (ZMod p)) (t : Fin D)
    (y : Fin r → Fin D → ℝ) : charCoeff p i₀ χ t y =
      ∑ h : H, (y ((h : Equiv.Perm (Fin r)) i₀) t : ℂ) *
        ZMod.stdAddChar (Multiplicative.toAdd (χ h)) := by
  simp only [charCoeff, ζ_pow_val]

theorem continuous_charCoeff (i₀ : Fin r) (χ : H →* Multiplicative (ZMod p)) (t : Fin D) :
    Continuous (charCoeff p i₀ χ t) := by
  unfold charCoeff
  fun_prop

/-- Equivariance: `ŷ_t(χ)` transforms by `ζ^{χ g}` under `g ∈ H`. -/
theorem charCoeff_tupAct [NeZero p] (i₀ : Fin r) (χ : H →* Multiplicative (ZMod p)) (t : Fin D)
    (g : H) (y : Fin r → Fin D → ℝ) :
    charCoeff p i₀ χ t (tupAct (g : Equiv.Perm (Fin r)) y) =
      ζ p ^ (Multiplicative.toAdd (χ g)).val * charCoeff p i₀ χ t y := by
  rw [charCoeff_eq, charCoeff_eq, ζ_pow_val, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_).symm
  simp only [tupAct_apply, Equiv.coe_mulLeft, Subgroup.coe_mul, Equiv.Perm.mul_apply,
    Equiv.symm_apply_apply, map_mul, toAdd_mul, AddChar.map_add_eq_mul]
  ring

/-- `ŷ_t(χ⁻¹) = conj ŷ_t(χ)`. -/
theorem charCoeff_inv [NeZero p] (i₀ : Fin r) (χ : H →* Multiplicative (ZMod p)) (t : Fin D)
    (y : Fin r → Fin D → ℝ) : charCoeff p i₀ χ⁻¹ t y = starRingEnd ℂ (charCoeff p i₀ χ t y) := by
  rw [charCoeff_eq, charCoeff_eq, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, Complex.conj_ofReal, MonoidHom.inv_apply, toAdd_inv, AddChar.map_neg_eq_conj]

/-- For `p = 2` the Fourier coefficients are real. -/
theorem charCoeff_im_eq_zero [NeZero p] (hp : p = 2) (i₀ : Fin r) (χ : H →* Multiplicative (ZMod p))
    (t : Fin D) (y : Fin r → Fin D → ℝ) : (charCoeff p i₀ χ t y).im = 0 := by
  rw [charCoeff_eq, Complex.im_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  have hneg : -Multiplicative.toAdd (χ h) = Multiplicative.toAdd (χ h) := by
    subst hp
    exact ZMod.neg_eq_self_mod_two _
  have him : (ZMod.stdAddChar (Multiplicative.toAdd (χ h)) : ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, ← AddChar.map_neg_eq_conj, hneg]
  simp [Complex.mul_im, him]

/-- **Fourier inversion on `H`.** For a transitive abelian `H` of exponent `p`, a nonzero
`y ∈ W_r^{⊕D}` has a nonzero Fourier coefficient at some nontrivial character. -/
theorem exists_charCoeff_ne_zero [Fact p.Prime] [Fintype (H →* Multiplicative (ZMod p))]
    (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g) (hpow : ∀ h ∈ H, h ^ p = 1)
    (htrans : ∀ i₀ i : Fin r, ∃ h ∈ H, h i₀ = i) (i₀ : Fin r) {y : Fin r → Fin D → ℝ}
    (hy : y ∈ Wne r D) : ∃ χ : H →* Multiplicative (ZMod p), χ ≠ 1 ∧ ∃ t,
      charCoeff p i₀ χ t y ≠ 0 := by
  classical
  have hbij := bijective_apply hcomm htrans i₀
  obtain ⟨hyW, hy0⟩ := hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hi
  by_contra! hcon
  have hsep : ∀ g : H, g ≠ 1 → ∃ χ : H →* Multiplicative (ZMod p), χ g ≠ 1 :=
    fun g hg => exists_hom_ne_one_of_comm (fun a b => Subtype.ext (hcomm a a.2 b b.2))
      (fun g => Subtype.ext (by simpa using hpow g g.2)) hg
  have hf := eq_zero_of_forall_sum_eq_zero hsep
    (f := fun h : H => (y ((h : Equiv.Perm (Fin r)) i₀) t : ℂ)) fun χ => by
    by_cases hχ : χ = 1
    · subst hχ
      simp only [MonoidHom.one_apply, toAdd_one, AddChar.map_zero_eq_one, mul_one]
      rw [Fintype.sum_bijective _ hbij _ (fun i => (y i t : ℂ)) fun _ => rfl, ← Complex.ofReal_sum,
        (mem_W_iff_forall.mp hyW) t, Complex.ofReal_zero]
    · rw [← charCoeff_eq]
      exact hcon χ hχ t
  obtain ⟨h, rfl⟩ := hbij.2 i
  apply ht
  simpa using congrFun hf h

end Fourier

/-! ### The character cover -/

theorem not_mem_SW_of_eq_zero {r D : ℕ} (h : r = 0 ∨ D = 0) (y : Fin r → Fin D → ℝ) :
    y ∉ SW r D := by
  rintro ⟨-, hy⟩
  rcases h with rfl | rfl <;> simp at hy

/-- **The character cover of `S(W_r^{⊕D})`** (Blueprint A). Let `H ≤ 𝔖_r` be abelian of
exponent a prime `p`, without fixed points on `S(W_r^{⊕D})`. There are finitely many pairs
`(χ_j, φ_j)` of a nontrivial character `χ_j : H → ZMod p` and a continuous function
`φ_j : (ℝ^D)^r → ℂ` such that
* the number `|ι|` of pairs satisfies `|ι| · n = (r - 1) D`, with `n = 1` for `p = 2` and `n = 2`
  for `p` odd;
* every point of `S(W_r^{⊕D})` has some `φ_j y ≠ 0`;
* `φ_j (h • y) = ζ^{χ_j h} φ_j y` with `ζ = ζ p = exp (2πi/p)`;
* for `p = 2` all `φ_j` are real-valued.

The `φ_j` are the Fourier coefficients `ŷ_t(χ)` (`charCoeff`), for `χ` in a set of representatives
of the nontrivial characters modulo `χ ~ χ⁻¹` and `t ∈ Fin D`. -/
theorem exists_character_cover {r D p : ℕ} (hp : p.Prime) {H : Subgroup (Equiv.Perm (Fin r))}
    (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g) (hpow : ∀ h ∈ H, h ^ p = 1)
    (hfix : ∀ y ∈ SW r D, ∃ h ∈ H, tupAct h y ≠ y) :
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → (H →* Multiplicative (ZMod p)))
      (φ : ι → (Fin r → Fin D → ℝ) → ℂ),
      (∀ j, χ j ≠ 1) ∧
      (Fintype.card ι * (if p = 2 then 1 else 2) = (r - 1) * D) ∧
      (∀ j, Continuous (φ j)) ∧
      (∀ y ∈ SW r D, ∃ j, φ j y ≠ 0) ∧
      (∀ j (h : H) y, φ j (tupAct (h : Equiv.Perm (Fin r)) y) =
          ζ p ^ (Multiplicative.toAdd (χ j h)).val * φ j y) ∧
      (p = 2 → ∀ j y, (φ j y).im = 0) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases hrD : r = 0 ∨ D = 0
  · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun j => j.elim, ?_,
      fun j => j.elim, fun y hy => (not_mem_SW_of_eq_zero hrD y hy).elim, fun j => j.elim,
      fun _ j => j.elim⟩
    rcases hrD with rfl | rfl <;> simp
  push Not at hrD
  have hr : 0 < r := Nat.pos_of_ne_zero hrD.1
  have hD : 0 < D := Nat.pos_of_ne_zero hrD.2
  have htrans := transitive_of_forall_SW hD hfix
  let i₀ : Fin r := ⟨0, hr⟩
  let X := H →* Multiplicative (ZMod p)
  let _ : Fintype X := Fintype.ofFinite X
  have hcardX : Fintype.card X = r := by
    rw [← Nat.card_eq_fintype_card, card_hom_eq_of_comm
      (fun a b => Subtype.ext (hcomm a a.2 b b.2))
      (fun g => Subtype.ext (by simpa using hpow g g.2)),
      card_eq_of_forall_SW hr hD hcomm hfix]
  let e : X → ℕ := fun χ => Fintype.equivFin X χ
  have he : Function.Injective e := fun a b hab =>
    (Fintype.equivFin X).injective (Fin.ext hab)
  let R := reps e
  refine ⟨R × Fin D, inferInstance, fun j => j.1.1, fun j => charCoeff p i₀ j.1.1 j.2,
    fun j => (mem_reps.mp j.1.2).1, ?_, fun j => continuous_charCoeff _ _ _, ?_,
    fun j h y => charCoeff_tupAct _ _ _ _ _, fun hp2 j y => charCoeff_im_eq_zero hp2 _ _ _ _⟩
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_right_comm, ← hcardX]
    congr 1
    split_ifs with hp2
    · rw [mul_one]
      exact card_reps_of_inv_eq e (hom_inv_eq_self hp2)
    · exact card_reps_of_inv_ne e he fun χ hχ => hom_inv_ne_self hp hp2 hχ
  · intro y hy
    obtain ⟨χ, hχ, t, ht⟩ :=
      exists_charCoeff_ne_zero hcomm hpow htrans i₀ (SW_subset_Wne hy)
    by_cases hle : e χ ≤ e χ⁻¹
    · exact ⟨(⟨χ, mem_reps.mpr ⟨hχ, hle⟩⟩, t), ht⟩
    · refine ⟨(⟨χ⁻¹, mem_reps.mpr ⟨inv_ne_one.mpr hχ, ?_⟩⟩, t), ?_⟩
      · rw [inv_inv]
        omega
      · simp only
        rw [charCoeff_inv]
        exact (map_ne_zero _).mpr ht

end TopComb.Volovikov
