module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TopComb.KTheory.LensSpaceKernelLines

@[expose] public section

/-!
# The kernel of `ℤ[t]/(1 - tᵖ) → K(S^{2k+1}/ℤ_p)`

Let `p ≥ 1` and let the group `μ_p` of `p`-th roots of unity act on the unit sphere `S = S^{2k+1}`
of `ℂ^{k+1}` by scalar multiplication. The orbit space `S/μ_p` is the unit sphere bundle of the
`p`-th power of the tautological line bundle `H` over `ℂPᵏ`, by `[z] ↦ ([z], a(z))` for a map `a` of
`S` to the unit vectors with `a(c z) = cᵖ a(z)`. By the Gysin sequence, a class of `K(ℂPᵏ)`
restricts to zero on `S/μ_p` if and only if it is a multiple of `1 - [Hᵖ]`, and with
`TopComb.KTheory.laurentHom_eq_zero_iff` the kernel of `ℤ[T;T⁻¹] → K(S/μ_p)` is the ideal generated
by `(1 - T)^{k+1}` and `1 - Tᵖ`. Therefore the kernel of `ℤ[t]/(1 - tᵖ) → K(S/μ_p)` is the power
`I^{k+1}` of the augmentation ideal `I = (1 - t)` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, p. 357).

The orbit space is described by a surjective map `q : S → L` to a Hausdorff space `L` such that
`q z = q w` if and only if `z = c w` for some `c ∈ μ_p`.

* `TopComb.KTheory.PowSection.sphereMap`: the map `S → S(Hᵖ)`, `z ↦ ([z], a(z))`, with
  `surjective_sphereMap` and `sphereMap_eq_iff`;
* `TopComb.KTheory.lensMap`, `TopComb.KTheory.lensHomeomorph`: the homeomorphism `L ≃ₜ S(Hᵖ)`;
* `TopComb.KTheory.pull_laurentHom_eq_zero_iff`: the kernel of `ℤ[T;T⁻¹] → K(L)`;
* `TopComb.KTheory.CyclicRepRing.toK`, `TopComb.KTheory.CyclicRepRing.toK_eq_zero_iff`: the
  homomorphism `ℤ[t]/(1 - tᵖ) → K(L)` and its kernel `((1 - t)^{k+1})`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Metric WithLp TauCeti.ComplexProjectiveSpace
open scoped LaurentPolynomial

/-- The unit sphere of `ℂ^{k+1}`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1

/-- Every unit complex number has a `p`-th root of absolute value one, `p ≥ 1`. -/
theorem exists_unit_pow_eq {p : ℕ} (hp : p ≠ 0) (c : sphere (0 : ℂ) 1) :
    ∃ d : sphere (0 : ℂ) 1, d ^ p = c := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) (Nat.pos_of_ne_zero hp)
  have h1 : ‖d‖ ^ p = 1 := by rw [← norm_pow, hd, norm_eq_of_mem_sphere]
  exact ⟨⟨d, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hp).1 h1)⟩,
    Subtype.ext (by rw [Metric.unitSphere.coe_pow, hd])⟩

theorem norm_toLp_of_dotProduct_star {N : ℕ} {v : Fin N → ℂ} (h : v ⬝ᵥ star v = 1) :
    ‖toLp 2 v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    ← Complex.ofReal_inj, Complex.ofReal_one, ← h]
  simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq]

namespace PowSection

variable {k : ℕ} {p : ℕ} {N : ℕ} (a : PowSection k p N)

/-- **The map to the sphere bundle** `S^{2k+1} → S(Hᵖ)`, `z ↦ ([z], a(z))`. -/
def sphereMap : C(𝕊 k, a.line.sphereBundle) where
  toFun z := ⟨(mk k z, toLp 2 (a.toFun z)), by
    change a.line (mk k z) *ᵥ a.toFun z = a.toFun z
    rw [line_mk, rankOne_mulVec_self (a.dotProduct_star z)],
    norm_toLp_of_dotProduct_star (a.dotProduct_star z)⟩
  continuous_toFun := ((continuous_mk k).prodMk
    ((PiLp.continuous_toLp 2 _).comp a.toFun.continuous)).subtype_mk _

theorem sphereProj_sphereMap (z : 𝕊 k) : a.line.sphereProj (a.sphereMap z) = mk k z := rfl

/-- Two points of the sphere have the same image in `S(Hᵖ)` if and only if they differ by a `p`-th
root of unity. -/
theorem sphereMap_eq_iff (z w : 𝕊 k) :
    a.sphereMap z = a.sphereMap w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z := by
  constructor
  · intro h
    have h1 : mk k z = mk k w := congrArg (fun x : a.line.sphereBundle => x.1.1) h
    have h2 : a.toFun z = a.toFun w :=
      congrArg (fun x : a.line.sphereBundle => ofLp x.1.2) h
    obtain ⟨c, rfl⟩ := (mk_eq_mk_iff k z w).1 h1
    refine ⟨c, Subtype.ext ?_, rfl⟩
    have h3 := a.dotProduct_star w
    rw [a.map_smul] at h2
    have h4 := congrArg (fun v => v ⬝ᵥ star (a.toFun w)) h2
    simp only [smul_dotProduct, h3, smul_eq_mul, mul_one] at h4
    rw [Metric.unitSphere.coe_pow, ← zpow_natCast, h4]
    rfl
  · rintro ⟨c, hc, rfl⟩
    refine Subtype.ext (Prod.ext (mk_smul k c w) ?_)
    change toLp 2 (a.toFun (c • w)) = toLp 2 (a.toFun w)
    have h : (c : ℂ) ^ p = 1 := by rw [← Metric.unitSphere.coe_pow, hc]; rfl
    rw [a.map_smul, zpow_natCast, h, one_smul]

/-- Every point of `S(Hᵖ)` has the form `([z], a(z))`, `p ≥ 1`. -/
theorem surjective_sphereMap (hp : p ≠ 0) : Function.Surjective a.sphereMap := by
  rintro ⟨⟨x, v⟩, hv, hv1⟩
  induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h z => ?_
  replace hv : a.line (mk k z) *ᵥ ofLp v = ofLp v := hv
  replace hv1 : ‖v‖ = 1 := hv1
  rw [line_mk, rankOne_mulVec] at hv
  set l : ℂ := star (a.toFun z) ⬝ᵥ ofLp v with hl
  have h1 : ‖toLp 2 (a.toFun z)‖ = 1 := (a.sphereMap z).2.2
  have h2 : v = l • toLp 2 (a.toFun z) := by
    rw [← WithLp.toLp_smul, hv]
  have h3 : ‖l‖ = 1 := by rwa [h2, norm_smul, h1, mul_one] at hv1
  obtain ⟨c, hc⟩ := exists_unit_pow_eq hp ⟨l, mem_sphere_zero_iff_norm.2 h3⟩
  refine ⟨c • z, Subtype.ext (Prod.ext (mk_smul k c z) ?_)⟩
  change toLp 2 (a.toFun (c • z)) = v
  have h4 : (c : ℂ) ^ p = l := by rw [← Metric.unitSphere.coe_pow, hc]
  rw [a.map_smul, zpow_natCast, h4, WithLp.toLp_smul, ← h2]

end PowSection

/-! ### The orbit space -/

section Lens

variable {k p : ℕ} {L : Type} [TopologicalSpace L] [T2Space L] (q : C(𝕊 k, L))

/-- The map `S^{2k+1}/μ_p → S(Hᵖ)` induced by `z ↦ ([z], a(z))`. The orbit space is given by a
surjective map `q` of the sphere to a Hausdorff space whose fibres are the orbits of the group of
`p`-th roots of unity. -/
def lensMap {N : ℕ} (a : PowSection k p N) (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z) :
    C(L, a.line.sphereBundle) :=
  (q.continuous.isClosedMap.isQuotientMap q.continuous hq).lift a.sphereMap fun z w h =>
    (a.sphereMap_eq_iff z w).2 ((hfib z w).1 h)

theorem lensMap_apply {N : ℕ} (a : PowSection k p N) (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z) (z : 𝕊 k) :
    lensMap q a hq hfib (q z) = a.sphereMap z :=
  congrArg (fun g : C(𝕊 k, a.line.sphereBundle) => g z)
    ((q.continuous.isClosedMap.isQuotientMap q.continuous hq).lift_comp a.sphereMap
      fun z w h => (a.sphereMap_eq_iff z w).2 ((hfib z w).1 h))

/-- **The orbit space `S^{2k+1}/μ_p` is the sphere bundle of `Hᵖ`.** The orbit space is given by a
surjective map `q` of the sphere to a Hausdorff space whose fibres are the orbits of the group of
`p`-th roots of unity. -/
def lensHomeomorph {N : ℕ} (a : PowSection k p N) (hp : p ≠ 0) (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z) :
    L ≃ₜ a.line.sphereBundle :=
  have : CompactSpace L := ⟨by
    rw [← hq.range_eq]
    exact isCompact_range q.continuous⟩
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (lensMap q a hq hfib) (by
      constructor
      · intro x y h
        obtain ⟨z, rfl⟩ := hq x
        obtain ⟨w, rfl⟩ := hq y
        rw [lensMap_apply, lensMap_apply] at h
        exact (hfib z w).2 ((a.sphereMap_eq_iff z w).1 h)
      · intro y
        obtain ⟨z, rfl⟩ := a.surjective_sphereMap hp y
        exact ⟨q z, lensMap_apply q a hq hfib z⟩))
    (ContinuousMap.continuous _)

theorem lensHomeomorph_apply {N : ℕ} (a : PowSection k p N) (hp : p ≠ 0)
    (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z) (z : 𝕊 k) :
    lensHomeomorph q a hp hq hfib (q z) = a.sphereMap z :=
  lensMap_apply q a hq hfib z

variable (π : C(L, TauCeti.ComplexProjectiveSpace k))

/-- **The kernel of `K(ℂPᵏ) → K(S^{2k+1}/μ_p)`** consists of the multiples of `1 - [Hᵖ]`. -/
theorem pull_eq_zero_iff_of_lens (hp : p ≠ 0) (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z)
    (hπ : ∀ z, π (q z) = mk k z) (x : K (TauCeti.ComplexProjectiveSpace k)) :
    pull π x = 0 ↔ ∃ a, x = a * (1 - powLine k p) := by
  let a := powSection k p
  let h := lensHomeomorph q a hp hq hfib
  rw [powLine, ← pull_sphereProj_eq_zero_iff_of_isLine a.line_isLine]
  have h1 : a.line.sphereProj.comp (h : C(L, a.line.sphereBundle)) = π := by
    ext y
    obtain ⟨z, rfl⟩ := hq y
    change a.line.sphereProj (h (q z)) = _
    rw [lensHomeomorph_apply, a.sphereProj_sphereMap, hπ]
  have h2 : π.comp (h.symm : C(a.line.sphereBundle, L)) = a.line.sphereProj := by
    ext y
    rw [← h1]
    change a.line.sphereProj (h (h.symm y)) = _
    rw [h.apply_symm_apply]
  constructor
  · intro h3
    rw [← h2, pull_comp, RingHom.comp_apply, h3, map_zero]
  · intro h3
    rw [← h1, pull_comp, RingHom.comp_apply, h3, map_zero]

open LaurentPolynomial in
/-- **The kernel of `ℤ[T;T⁻¹] → K(S^{2k+1}/μ_p)`** is the ideal generated by `(1 - T)^{k+1}` and
`1 - Tᵖ` (Bredon, *Introduction to Compact Transformation Groups*, p. 357, for the group
`ℤ_p`). -/
theorem pull_laurentHom_eq_zero_iff (hp : p ≠ 0) (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z)
    (hπ : ∀ z, π (q z) = mk k z) (f : ℤ[T;T⁻¹]) :
    pull π (laurentHom k f) = 0 ↔
      ∃ u v : ℤ[T;T⁻¹], f = (1 - T 1) ^ (k + 1) * u + (1 - T p) * v := by
  rw [pull_eq_zero_iff_of_lens q π hp hq hfib hπ]
  have h1 : laurentHom k (T (-p) : ℤ[T;T⁻¹]) = powLine k p := by rw [laurentHom_T, neg_neg]
  have h2 : (T p * T (-p) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨g, rfl⟩ := laurentHom_surjective k a
    have h3 : laurentHom k (f - g * (1 - T (-p))) = 0 := by
      rw [map_sub, map_mul, map_sub, map_one, h1, ha, sub_self]
    obtain ⟨u, hu⟩ := (laurentHom_eq_zero_iff k _).1 h3
    exact ⟨u, -(g * T (-p)), by linear_combination hu - g * h2⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨-(laurentHom k (v * T p)), ?_⟩
    rw [map_add, (laurentHom_eq_zero_iff k _).2 (dvd_mul_right _ _), zero_add, ← h1,
      ← map_one (laurentHom k), ← map_sub, ← map_neg, ← map_mul]
    congr 1
    linear_combination -v * h2

/-! ### The homomorphism from `ℤ[t]/(1 - tᵖ)` -/

namespace CyclicRepRing

open Polynomial in
theorem pull_powLine_pow (hp : p ≠ 0) (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z)
    (hπ : ∀ z, π (q z) = mk k z) : pull π (powLine k (-1)) ^ p = 1 := by
  have h := (pull_laurentHom_eq_zero_iff q π hp hq hfib hπ (1 - LaurentPolynomial.T p)).2
    ⟨0, 1, by ring⟩
  have h1 : powLine k (-(p : ℤ)) = powLine k (-1) ^ p := by
    have h2 := congrArg Units.val (powLineUnit_zpow k (-1) p)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, neg_one_mul] at h2
    exact h2.symm
  rw [map_sub, map_one, laurentHom_T, map_sub, map_one, sub_eq_zero, h1, map_pow] at h
  exact h.symm

open Polynomial in
/-- **The homomorphism `ℤ[t]/(1 - tᵖ) → K(S^{2k+1}/μ_p)`**. It sends `t` to the pullback of the
class of the line bundle over `ℂPᵏ` which is associated with the principal circle bundle
`S^{2k+1} → ℂPᵏ` and the identity character. -/
def toK (hp : p ≠ 0) (hq : Function.Surjective q)
    (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z)
    (hπ : ∀ z, π (q z) = mk k z) : CyclicRepRing p →+* K L :=
  Ideal.Quotient.lift _ (aeval (pull π (powLine k (-1)))).toRingHom fun f hf => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    change aeval (pull π (powLine k (-1))) (g * (1 - X ^ p)) = 0
    rw [map_mul, map_sub, map_one, map_pow, aeval_X, pull_powLine_pow q π hp hq hfib hπ, sub_self,
      mul_zero]

variable (hp : p ≠ 0) (hq : Function.Surjective q)
  (hfib : ∀ z w, q z = q w ↔ ∃ c : sphere (0 : ℂ) 1, c ^ p = 1 ∧ c • w = z)
  (hπ : ∀ z, π (q z) = mk k z)

open Polynomial in
theorem toK_mk (f : ℤ[X]) : toK q π hp hq hfib hπ (Ideal.Quotient.mk _ f) =
    pull π (laurentHom k (toLaurent f)) := by
  rw [laurentHom_toLaurent, toK, Ideal.Quotient.lift_mk]
  exact Polynomial.aeval_algHom_apply (pull π).toIntAlgHom _ f

theorem toK_gen : toK q π hp hq hfib hπ (gen p) = pull π (powLine k (-1)) := by
  rw [gen, toK_mk, Polynomial.toLaurent_X, laurentHom_T]

open Polynomial in
/-- **The kernel of `ℤ[t]/(1 - tᵖ) → K(S^{2k+1}/μ_p)`** is generated by `(1 - t)^{k+1}`: it is the
power `I^{k+1}` of the augmentation ideal `I` (Bredon, *Introduction to Compact Transformation
Groups*, p. 357). -/
theorem toK_eq_zero_iff (a : CyclicRepRing p) :
    toK q π hp hq hfib hπ a = 0 ↔ (1 - gen p) ^ (k + 1) ∣ a := by
  constructor
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [toK_mk, pull_laurentHom_eq_zero_iff q π hp hq hfib hπ]
    rintro ⟨u, v, huv⟩
    -- the evaluation `T ↦ t` of Laurent polynomials in `ℤ[t]/(1 - tᵖ)`
    let x : (CyclicRepRing p)ˣ := Units.ofPowEqOne (gen p) p (gen_pow p) hp
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (CyclicRepRing p)) x) huv
    have h1 : LaurentPolynomial.eval₂ (Int.castRingHom (CyclicRepRing p)) x
        (toLaurent f) = Ideal.Quotient.mk _ f := by
      rw [LaurentPolynomial.eval₂_toLaurent]
      exact congrArg (fun φ : ℤ[X] →+* CyclicRepRing p => φ f)
        (Polynomial.ringHom_ext (f := eval₂RingHom (Int.castRingHom _) (x : CyclicRepRing p))
          (g := Ideal.Quotient.mk _) (fun n => by simp) (by simp [x, gen]))
    have h2 : LaurentPolynomial.eval₂ (Int.castRingHom (CyclicRepRing p)) x
        (LaurentPolynomial.T 1) = gen p := by
      rw [LaurentPolynomial.eval₂_T, zpow_one]
      rfl
    have h3 : LaurentPolynomial.eval₂ (Int.castRingHom (CyclicRepRing p)) x
        (LaurentPolynomial.T p) = 1 := by
      rw [LaurentPolynomial.eval₂_T_n]
      exact gen_pow p
    rw [h1, map_add, map_mul, map_mul, map_pow, map_sub, map_sub, map_one, h2, h3, sub_self,
      zero_mul, add_zero] at h
    exact ⟨_, h⟩
  · rintro ⟨b, rfl⟩
    have h := (laurentHom_eq_zero_iff k _).2 (dvd_refl _)
    rw [map_pow, map_sub, map_one, laurentHom_T] at h
    rw [map_mul, map_pow, map_sub, map_one, toK_gen, ← map_one (pull π), ← map_sub, ← map_pow, h,
      map_zero, zero_mul]

end CyclicRepRing

end Lens

end TopComb.KTheory
