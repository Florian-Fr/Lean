module

public import NerveArcs.BoundaryCoords
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Remark 3.7: the boundary of `N(n, k)`

Remark 3.7 of arXiv:1410.4336: for `k ≥ 2` and `n ≥ 2k + 1` the boundary of the pure
`k`-dimensional complex `N(n, k)` is a triangulation of the sphere product `S^{k-2} × S¹` if `k`
is odd or `n` is even, and of the twisted sphere product if `k` is even and `n` is odd.

`remark_3_7` gives homeomorphisms from the polyhedron of the boundary
`pureBoundary (nervePre n k) k` onto `S^{k-2} × S¹`
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin (k - 1))) 1 × Circle`) and onto
`TwistedSphereProduct (k - 2)`, the space of `(w, y, z) ∈ ℂ × ℝ^{k-2} × S¹` with
`|w|² + |y|² = 1` and `w² = |w|² z`, the `S^{k-2}`-bundle over `S¹` whose monodromy reflects the
coordinate `w` (`twistedCover_eq_iff`).

The proof is explicit. A point of the boundary lifts to a point `ξ` of a window `[i, i + k]` of
the universal cover `ℤ`, with label masses `p ∈ ∂Δ^{k-1}` and mean `M ∈ ℝ`; the pair `(p, M)`
determines `ξ` and every pair occurs (`NerveArcs.BdLift`). The translation by `1` of the cover
permutes the labels cyclically, which acts on the Fourier coordinates of `p` by rotations, and for
even `k` by the sign `-1` on the real mode. Undoing these rotations continuously in `M` gives the
global coordinates of `NerveArcs.BdMap`; the real mode is kept for even `n` and combined with the
circle coordinate into a Möbius coordinate for odd `n`.
-/

@[expose] public section

noncomputable section

open Finset Complex Real TopComb TopComb.Nerve TopComb.Nerve.Circular AbstractSimplicialComplex
open Fin.NatCast Fin.CommRing

namespace NerveArcs

/-- The twisted sphere product `S^m ×~ S¹`: the points `(w, y, z) ∈ ℂ × ℝ^m × S¹` with
`|w|² + |y|² = 1` and `w² = |w|² z`. Over `z = e^{2πit}` the fiber is the unit sphere of
`ℝ e^{πit} × ℝ^m`; going once around the circle reflects the coordinate `w`. -/
def TwistedSphereProduct (m : ℕ) : Set (ℂ × EuclideanSpace ℝ (Fin m) × Circle) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 = 1 ∧ p.1 ^ 2 = ((‖p.1‖ ^ 2 : ℝ) : ℂ) * (p.2.2 : ℂ)}

/-- The covering of the twisted sphere product by `S^m × ℝ`, where `S^m` is the unit sphere of
`ℝ × ℝ^m`: `((a, y), t) ↦ (a e^{πit}, y, e^{2πit})`. -/
def twistedCover (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ℂ × EuclideanSpace ℝ (Fin m) × Circle :=
  ((p.1 : ℂ) * cexp (π * I * t), p.2, Circle.exp (2 * π * t))

theorem twistedCover_mem {m : ℕ} {p : ℝ × EuclideanSpace ℝ (Fin m)}
    (hp : p.1 ^ 2 + ‖p.2‖ ^ 2 = 1) (t : ℝ) : twistedCover m p t ∈ TwistedSphereProduct m := by
  have hn : ‖cexp (π * I * t)‖ = 1 := by
    rw [show (π : ℂ) * I * t = ((π * t : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  refine ⟨?_, ?_⟩
  · simp only [twistedCover, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hp
  · simp only [twistedCover, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Circle.coe_exp]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring_nf

/-- **The twisted sphere product is the mapping torus of a reflection**: `twistedCover` is
onto, and two points `((a, y), t)` and `((a', y'), t')` of `S^m × ℝ` have the same image exactly
when `t' = t + j` and `(a', y') = ((-1)^j a, y)` for an integer `j`. -/
theorem twistedCover_surjective (m : ℕ) {q : ℂ × EuclideanSpace ℝ (Fin m) × Circle}
    (hq : q ∈ TwistedSphereProduct m) :
    ∃ p : ℝ × EuclideanSpace ℝ (Fin m), p.1 ^ 2 + ‖p.2‖ ^ 2 = 1 ∧
      ∃ t : ℝ, twistedCover m p t = q := by
  obtain ⟨w, y, z⟩ := q
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  set t := θ / (2 * π)
  have ht : 2 * π * t = θ := by simp only [t]; field_simp
  set u := w * cexp (-(π * I * t))
  have hu2 : u ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    simp only [u]
    rw [mul_pow, h2, ← Complex.exp_nat_mul, Circle.coe_exp, mul_assoc, ← Complex.exp_add]
    rw [show ((θ : ℝ) : ℂ) * I + ((2 : ℕ) : ℂ) * -(π * I * t) = 0 by
      rw [← ht]; push_cast; ring, Complex.exp_zero, mul_one]
  have him : u.im = 0 := by
    have := congrArg Complex.im hu2
    rw [pow_two, Complex.mul_im, Complex.ofReal_im] at this
    have hre := congrArg Complex.re hu2
    rw [pow_two, Complex.mul_re, Complex.ofReal_re] at hre
    by_contra hne
    have : u.re = 0 := by
      have : u.re * u.im * 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hne
      · norm_num at h
    rw [this] at hre
    have : 0 < u.im * u.im := mul_self_pos.2 hne
    nlinarith [sq_nonneg ‖w‖]
  have hw : w = (u.re : ℂ) * cexp (π * I * t) := by
    have : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [← this]
    simp only [u]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hnorm : ‖w‖ = |u.re| := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [show (π : ℂ) * I * t = ((π * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨(u.re, y), ?_, t, ?_⟩
  · rw [hnorm, sq_abs] at h1; exact h1
  · simp only [twistedCover, ← hw, ht]

theorem twistedCover_eq_iff {m : ℕ} {p p' : ℝ × EuclideanSpace ℝ (Fin m)} {t t' : ℝ} :
    twistedCover m p t = twistedCover m p' t' ↔
      ∃ j : ℤ, t' = t + j ∧ p' = ((-1) ^ j * p.1, p.2) := by
  constructor
  · intro h
    simp only [twistedCover, Prod.mk.injEq] at h
    obtain ⟨hw, hy, hz⟩ := h
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 hz
    have htj : t' = t + (-j : ℤ) := by
      have h2pi : (2 * π) ≠ 0 := by positivity
      have := mul_left_cancel₀ h2pi (show 2 * π * t' = 2 * π * (t - j) by linarith)
      exact_mod_cast (show t' = t + (-(j : ℝ)) by linarith)
    refine ⟨-j, htj, ?_⟩
    have he : cexp (π * I * t') = cexp (π * I * t) * ((-1 : ℂ) ^ (-j)) := by
      rw [htj, show (π : ℂ) * I * ((t + ((-j : ℤ) : ℝ) : ℝ) : ℂ) = π * I * t + (-j : ℤ) * (π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [he] at hw
    have hne : cexp (π * I * t) ≠ 0 := Complex.exp_ne_zero _
    have hw' : (p.1 : ℂ) = (p'.1 : ℂ) * ((-1 : ℂ) ^ (-j)) := by
      have := hw
      rw [mul_comm (cexp _), ← mul_assoc] at this
      exact mul_right_cancel₀ hne (by rw [this])
    refine Prod.ext ?_ hy.symm
    have hsq : ((-1 : ℂ) ^ (-j)) * ((-1 : ℂ) ^ (-j)) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
    have : (p'.1 : ℂ) = ((-1 : ℝ) ^ (-j) * p.1 : ℝ) := by
      push_cast
      rw [hw', mul_comm, mul_assoc, hsq, mul_one]
    exact_mod_cast this
  · rintro ⟨j, rfl, rfl⟩
    have hs : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [twistedCover]
      rw [show (π : ℂ) * I * ((t + j : ℝ) : ℂ) = π * I * t + j * (π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      push_cast
      first
        | linear_combination ((p.1 : ℂ) * cexp (π * I * t)) * hs
        | linear_combination (-((p.1 : ℂ) * cexp (π * I * t))) * hs
    · simp only [twistedCover]
      rw [Circle.exp_eq_exp]
      refine ⟨-j, ?_⟩
      push_cast
      ring

namespace BdMap

open BdLift BdFourier

variable {n k : ℕ} [NeZero n]

/-- The polyhedron of the boundary of `N(n, k)`. -/
abbrev BdPoly (n k : ℕ) [NeZero n] := Poly (pureBoundary (nervePre n k) k)

/-- Barycentric coordinates of a point of the boundary. -/
def X (y : BdPoly n k) : Fin n → ℝ := fun u => (y.1.1 : Fin n → ℝ) u

theorem continuous_X : Continuous (X : BdPoly n k → Fin n → ℝ) :=
  (continuous_realization_coe (⊤ : AbstractSimplicialComplex (Fin n))).comp continuous_subtype_val

theorem X_spec (y : BdPoly n k) : (∀ u, 0 ≤ X y u) ∧ ∑ u, X y u = 1 := by
  obtain ⟨h1, h2, -⟩ := mem_range_realization_coe_iff.1 ⟨y.1, rfl⟩
  exact ⟨h1, h2⟩

theorem X_facet (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (y : BdPoly n k) :
    ∃ (i₀ : Fin n) (c : ℕ), 1 ≤ c ∧ c + 1 ≤ k ∧ ∀ u, X y u ≠ 0 → u ∈ bdFacet n k i₀ c := by
  obtain ⟨-, i₀, c, hc1, hck, hsub⟩ := (mem_pureBoundary_nervePre_iff hk hn).1 y.2
  exact ⟨i₀, c, hc1, hck, fun u hu => hsub (Finsupp.mem_support_iff.2 hu)⟩

theorem X_injective : Function.Injective (X : BdPoly n k → Fin n → ℝ) := fun _ _ h =>
  Subtype.ext (injective_realization_coe _ h)

/-- The lifts of a point of a boundary facet. -/
theorem supp_of_facet {x : Fin n → ℝ} {i₀ : Fin n} {c : ℕ}
    (hx : ∀ u, x u ≠ 0 → u ∈ bdFacet n k i₀ c) (b : ℤ) : Supp k x ((i₀.val : ℤ) + n * b) := by
  intro u hu
  have ha := mem_cyclicInterval_iff_val_sub.1 (bdFacet_subset i₀ c (hx u hu))
  refine ⟨(i₀.val : ℤ) + n * b + (u - i₀).val, mem_win.2 ⟨by omega, by omega⟩, ?_⟩
  rw [show (i₀.val : ℤ) + n * b + (u - i₀).val = ((i₀.val : ℤ) + ((u - i₀).val : ℕ)) + n * b by
    ring, wrap_add_mul, wrap_natCast_add, ← eq_add_val_sub]

theorem liftAt_facet_zero {x : Fin n → ℝ} {i₀ : Fin n} {c : ℕ} (hck : c ≤ k)
    (hx : ∀ u, x u ≠ 0 → u ∈ bdFacet n k i₀ c) (b : ℤ) :
    liftAt k x ((i₀.val : ℤ) + n * b) ((i₀.val : ℤ) + n * b + c) = 0 := by
  rw [liftAt_of_mem (mem_win.2 ⟨by omega, by omega⟩),
    show (i₀.val : ℤ) + n * b + c = ((i₀.val : ℤ) + (c : ℕ)) + n * b by ring, wrap_add_mul,
    wrap_natCast_add]
  by_contra hne
  exact (mem_bdFacet.1 (hx _ hne)).2 rfl

/-! ### The label masses of a lift -/

section Masses

variable [NeZero k]

omit [NeZero k] in
theorem lmass_nonneg {x : Fin n → ℝ} (hx : ∀ u, 0 ≤ x u) (i : ℤ) (l : ZMod k) :
    0 ≤ lmass k (win k i) (liftAt k x i) l :=
  sum_nonneg fun v _ => liftAt_nonneg hx i v

theorem sum_lmass_liftAt (hkn : k < n) {x : Fin n → ℝ} {i : ℤ} (hs : Supp k x i)
    (hx1 : ∑ u, x u = 1) : ∑ l, lmass k (win k i) (liftAt k x i) l = 1 := by
  rw [sum_lmass, sum_liftAt hkn hs hx1]

theorem fourier_ne_zero (hk : 2 ≤ k) {p : ZMod k → ℝ} (hp1 : ∑ l, p l = 1) {m : ZMod k}
    (hm : p m = 0) : fourier p ≠ 0 := by
  intro h
  have hq : fourier (fun l => p l - 1 / k) = 0 := by
    rw [show (fun l => p l - 1 / (k : ℝ)) = p - fun _ => 1 / (k : ℝ) from rfl, map_sub, h,
      fourier_const, sub_zero]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsum : ∑ l, (p l - 1 / (k : ℝ)) = 0 := by
    rw [sum_sub_distrib, hp1, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have := congrFun (eq_zero_of_fourier_eq_zero hk hsum hq) m
  simp only [hm, Pi.zero_apply] at this
  have : (1 : ℝ) / k = 0 := by linarith
  simp [hk0] at this

/-- **Proportional Fourier coordinates**: two points of `∂Δ^{k-1}` whose Fourier coordinates are
positive multiples of each other are equal. -/
theorem eq_of_fourier_eq_smul (hk : 2 ≤ k) {p p' : ZMod k → ℝ} (hp0' : ∀ l, 0 ≤ p' l)
    (hp1 : ∑ l, p l = 1) (hp1' : ∑ l, p' l = 1) {m m' : ZMod k} (hm : p m = 0) (hm' : p' m' = 0)
    (hp0 : ∀ l, 0 ≤ p l) {c : ℝ} (hc : 0 ≤ c) (h : fourier p = c • fourier p') : p = p' := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set q : ZMod k → ℝ := fun l => (p l - 1 / k) - c * (p' l - 1 / k)
  have hq : fourier q = 0 := by
    rw [show q = (p - fun _ => 1 / (k : ℝ)) - c • (p' - fun _ => 1 / (k : ℝ)) by
      funext l; simp [q], map_sub, map_smul, map_sub, map_sub, fourier_const, sub_zero, sub_zero,
      h, sub_self]
  have hsum : ∑ l, q l = 0 := by
    simp only [q]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, hp1, hp1', sum_const,
      card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have hq0 := eq_zero_of_fourier_eq_zero hk hsum hq
  have hl : ∀ l, p l - 1 / k = c * (p' l - 1 / k) := fun l => by
    have := congrFun hq0 l
    simp only [q, Pi.zero_apply] at this
    linarith
  have h1 := hl m'
  have h2 := hl m
  rw [hm'] at h1
  rw [hm] at h2
  have e1 : c * (0 - 1 / (k : ℝ)) = -(c / k) := by ring
  have e2 : c * (p' m - 1 / (k : ℝ)) = c * p' m - c / k := by ring
  have hcp := mul_nonneg hc (hp0' m)
  have hc1 : c ≤ 1 := by
    have := hp0 m'
    have : c / k ≤ 1 / k := by linarith
    rwa [div_le_div_iff_of_pos_right hkpos] at this
  have hc1' : 1 ≤ c := by
    have := hp0' m
    have : 1 / (k : ℝ) ≤ c / k := by nlinarith
    rwa [div_le_div_iff_of_pos_right hkpos] at this
  have hc' : c = 1 := le_antisymm hc1 hc1'
  funext l
  have := hl l
  rw [hc', one_mul] at this
  linarith

/-- Every nonzero value of the Fourier coordinates is a positive multiple of the Fourier
coordinates of a point of `∂Δ^{k-1}`. -/
theorem exists_boundary_fourier (hk : 2 ≤ k) {G : (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ)}
    (hG : G ≠ 0) : ∃ p : ZMod k → ℝ, (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧ (∃ m, p m = 0) ∧
      ∃ μ : ℝ, 0 < μ ∧ fourier p = μ • G := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨q, hq0, hqG⟩ := exists_fourier_eq hk G
  obtain ⟨m, -, hm⟩ := exists_min_image univ q univ_nonempty
  have hqm : q m < 0 := by
    by_contra hc
    push Not at hc
    have hall : ∀ l, q l = 0 := fun l =>
      (sum_eq_zero_iff_of_nonneg fun l _ => hc.trans (hm l (mem_univ l))).1 hq0 l (mem_univ l)
    apply hG
    rw [← hqG, show q = 0 from funext hall, map_zero]
  set μ : ℝ := 1 / (k * -q m)
  have hμ : 0 < μ := by
    simp only [μ]
    exact one_div_pos.2 (mul_pos hkpos (by linarith))
  refine ⟨fun l => 1 / k + μ * q l, fun l => ?_, ?_, ⟨m, ?_⟩, μ, hμ, ?_⟩
  · have h1 : μ * q m ≤ μ * q l := mul_le_mul_of_nonneg_left (hm l (mem_univ l)) hμ.le
    have h2 : μ * q m = -(1 / k) := by
      have hqm0 := hqm.ne
      simp only [μ]; field_simp
    linarith
  · rw [sum_add_distrib, ← mul_sum, hq0, mul_zero, add_zero, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]
    field_simp
  · have hqm0 := hqm.ne
    simp only [μ]; field_simp; ring
  · rw [show (fun l => 1 / (k : ℝ) + μ * q l) = (fun _ => 1 / (k : ℝ)) + μ • q from rfl,
      map_add, fourier_const, zero_add, map_smul, hqG]

end Masses

/-! ### The twist -/

/-- The rotation `e^{2πi j t/k}` of the complex mode `j`. -/
def twist (k : ℕ) (t : ℝ) (y : (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ)) :
    (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ) :=
  (fun j => cexp (2 * π * I * ((j.val + 1 : ℕ) : ℂ) * t / k) * y.1 j, y.2)

theorem twist_smul (t c : ℝ) (y : (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ)) :
    twist k t (c • y) = c • twist k t y := by
  ext j
  · simp only [twist, Prod.smul_fst, Pi.smul_apply, Complex.real_smul]; ring
  · simp [twist]

theorem twist_neg (t : ℝ) (y : (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ)) :
    twist k t (twist k (-t) y) = y := by
  ext j
  · simp only [twist, ← mul_assoc, ← Complex.exp_add]
    rw [show 2 * π * I * ((j.val + 1 : ℕ) : ℂ) * t / k +
        2 * π * I * ((j.val + 1 : ℕ) : ℂ) * ((-t : ℝ) : ℂ) / k = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  · rfl

theorem twist_injective (t : ℝ) : Function.Injective (twist (k := k) t) := fun y y' h => by
  rw [← twist_neg (-t) y, ← twist_neg (-t) y', neg_neg, h]

/-- The untwisted fiber coordinates: the complex modes and the real mode. -/
def fibU (k : ℕ) (x : Fin n → ℝ) : (Fin (nC k) → ℂ) × (Fin (nS k) → ℝ) :=
  (fun j => modeC k x (j.val + 1), fun _ => sgnR x)

omit [NeZero n] in
theorem continuous_fibU : Continuous (fibU (n := n) k) := by
  refine Continuous.prodMk (continuous_pi fun j => continuous_modeC _) ?_
  exact continuous_pi fun _ => continuous_sgnR

theorem nS_eq_zero_of_odd (hk : Odd k) : nS k = 0 := by
  obtain ⟨r, rfl⟩ := hk; simp [nS]; omega

theorem nS_eq_one_of_even (hk : Even k) : nS k = 1 := by
  obtain ⟨r, rfl⟩ := hk; simp [nS]; omega

theorem fibU_eq [NeZero k] (h2k : 2 * k < n) (hkn : Odd k ∨ Even n) {x : Fin n → ℝ} {i : ℤ}
    (hs : Supp k x i) (hx1 : ∑ u, x u = 1) :
    fibU k x = twist k (mean (win k i) (liftAt k x i))
      (fourier (lmass k (win k i) (liftAt k x i))) := by
  ext j
  · simp only [fibU, twist, fourier_apply]
    rw [modeC_eq h2k hs hx1]
  · simp only [fibU, twist, fourier_apply]
    rcases Nat.even_or_odd k with hke | hko
    · have hne : Even n := hkn.resolve_left (Nat.not_odd_iff_even.2 hke)
      exact sgnR_eq h2k hke hne hs
    · exact Fin.elim0 (j.cast (nS_eq_zero_of_odd hko))

/-- The complex modes. -/
def fibT (k : ℕ) (x : Fin n → ℝ) : Fin (nC k) → ℂ := fun j => modeC k x (j.val + 1)

omit [NeZero n] in
theorem continuous_fibT : Continuous (fibT (n := n) k) :=
  continuous_pi fun _ => continuous_modeC _

theorem fibT_eq [NeZero k] (h2k : 2 * k < n) {x : Fin n → ℝ} {i : ℤ} (hs : Supp k x i)
    (hx1 : ∑ u, x u = 1) :
    fibT k x = (twist k (mean (win k i) (liftAt k x i))
      (fourier (lmass k (win k i) (liftAt k x i)))).1 := by
  funext j
  simp only [fibT, twist, fourier_apply]
  rw [modeC_eq h2k hs hx1]

theorem norm_cexp_mul_I (a : ℝ) : ‖cexp (a * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I a

omit [NeZero n] in
theorem norm_circ (t : ℝ) : ‖cexp (2 * π * I * t / n)‖ = 1 := by
  rw [show (2 : ℂ) * π * I * t / n = ((2 * π * t / n : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_cexp_mul_I _

/-! ### Lifts of boundary points and the injectivity argument -/

/-- The data of a point of the boundary: a lift with its label masses and mean. -/
theorem exists_lift (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (y : BdPoly n k) :
    ∃ (i₀ : Fin n) (c : ℕ), 1 ≤ c ∧ c + 1 ≤ k ∧ ∀ b : ℤ,
      Supp k (X y) ((i₀.val : ℤ) + n * b) ∧
      liftAt k (X y) ((i₀.val : ℤ) + n * b) ((i₀.val : ℤ) + n * b + c) = 0 := by
  obtain ⟨i₀, c, hc1, hck, hx⟩ := X_facet hk hn y
  exact ⟨i₀, c, hc1, hck, fun b => ⟨supp_of_facet hx b, liftAt_facet_zero (by omega) hx b⟩⟩

theorem lmass_zero [NeZero k] (hk : 2 ≤ k) {x : Fin n → ℝ} {i : ℤ} {c : ℕ} (hc1 : 1 ≤ c)
    (hck : c + 1 ≤ k) (h0 : liftAt k x i (i + c) = 0) :
    ∃ m, lmass k (win k i) (liftAt k x i) m = 0 :=
  ⟨_, lmass_eq_zero_of_eq_zero (by omega) hc1 hck h0⟩

/-- Two boundary points with lifts of the same mean and proportional Fourier coordinates are
equal. -/
theorem eq_of_lifts [NeZero k] (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) {y y' : BdPoly n k} {i i' : ℤ}
    {c c' : ℕ} (hc1 : 1 ≤ c) (hck : c + 1 ≤ k) (hc1' : 1 ≤ c') (hck' : c' + 1 ≤ k)
    (hs : Supp k (X y) i) (hs' : Supp k (X y') i')
    (h0 : liftAt k (X y) i (i + c) = 0) (h0' : liftAt k (X y') i' (i' + c') = 0)
    (hM : mean (win k i) (liftAt k (X y) i) = mean (win k i') (liftAt k (X y') i'))
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hF : fourier (lmass k (win k i) (liftAt k (X y) i)) =
      μ • fourier (lmass k (win k i') (liftAt k (X y') i'))) : y = y' := by
  have hkn : k < n := by omega
  obtain ⟨hx0, hx1⟩ := X_spec y
  obtain ⟨hx0', hx1'⟩ := X_spec y'
  obtain ⟨m, hm⟩ := lmass_zero hk hc1 hck h0
  obtain ⟨m', hm'⟩ := lmass_zero hk hc1' hck' h0'
  have hp := eq_of_fourier_eq_smul hk (lmass_nonneg hx0' i') (sum_lmass_liftAt hkn hs hx1)
    (sum_lmass_liftAt hkn hs' hx1') hm hm' (lmass_nonneg hx0 i) hμ hF
  have hξ := eq_of_lmass_mean (by omega) (liftAt_nonneg hx0 i) (liftAt_nonneg hx0' i')
    (inWin_liftAt _ i) (inWin_liftAt _ i') (fun l => congrFun hp l) hM
  apply X_injective
  funext u
  rw [eq_sum_liftAt hkn hs u, eq_sum_liftAt hkn hs' u]
  have hS : win k i ⊆ win k i ∪ win k i' := subset_union_left
  have hS' : win k i' ⊆ win k i ∪ win k i' := subset_union_right
  rw [← sum_eq_of_subset (inWin_liftAt (X y) i) hS
    (fun v r => r * (if wrap n v = u then 1 else 0)) (by simp),
    ← sum_eq_of_subset (inWin_liftAt (X y') i') hS'
    (fun v r => r * (if wrap n v = u then 1 else 0)) (by simp), hξ]

/-- From the circle coordinate: a shift of the second lift has the mean of the first. -/
theorem exists_shift (hkn : k < n) {x x' : Fin n → ℝ} {i i' : ℤ} (h2k : 2 * k < n)
    (hs : Supp k x i) (hs' : Supp k x' i') (hx1 : ∑ u, x u = 1) (hx1' : ∑ u, x' u = 1)
    (h : circC x = circC x') :
    ∃ b : ℤ, mean (win k i) (liftAt k x i) =
      mean (win k (i' + n * b)) (liftAt k x' (i' + n * b)) := by
  rw [circC_eq h2k hs hx1, circC_eq h2k hs' hx1'] at h
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨b, ?_⟩
  rw [mean_shift hkn hs' hx1' b]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have : ((mean (win k i) (liftAt k x i) : ℝ) : ℂ) =
      ((mean (win k i') (liftAt k x' i') + n * b : ℝ) : ℂ) := by
    push_cast
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    linear_combination (norm := (field_simp; ring)) ((n : ℂ) / (2 * π * I)) * hb
  exact_mod_cast this

/-! ### Building boundary points from lifts -/

/-- A point of a window of the cover that vanishes at an interior vertex projects to a point of
the boundary. -/
theorem exists_of_window (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) {i : ℤ} {ξ : ℤ → ℝ} {c : ℕ}
    (hc1 : 1 ≤ c) (hck : c + 1 ≤ k) (hw : InWin k i ξ) (hξ0 : ∀ v, 0 ≤ ξ v)
    (hξc : ξ (i + c) = 0) (hξ1 : ∑ v ∈ win k i, ξ v = 1) :
    ∃ y : BdPoly n k, Supp k (X y) i ∧ liftAt k (X y) i = ξ := by
  classical
  have hkn : k < n := by omega
  set x : Fin n → ℝ := fun u => ∑ v ∈ win k i, ξ v * (if wrap n v = u then 1 else 0)
  have hxw : ∀ v ∈ win k i, x (wrap n v) = ξ v := by
    intro v hv
    simp only [x]
    rw [sum_eq_single v (fun w hw hwv => by
      rw [ite_eq_right (fun h => hwv (eq_of_wrap_eq hkn hw hv h)), mul_zero])
      (fun h => absurd hv h), ite_eq_left rfl, mul_one]
  have hx0 : ∀ u, 0 ≤ x u := fun u => sum_nonneg fun v _ =>
    mul_nonneg (hξ0 v) (by split_ifs <;> norm_num)
  have hx1 : ∑ u, x u = 1 := by
    simp only [x]
    rw [sum_comm]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact hξ1
  have hsupp : ∀ u, x u ≠ 0 → ∃ v ∈ win k i, ξ v ≠ 0 ∧ wrap n v = u := by
    intro u hu
    obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero hu
    refine ⟨v, hv, fun h => hne (by rw [h, zero_mul]), ?_⟩
    by_contra h
    exact hne (by rw [ite_eq_right h, mul_zero])
  have hfacet : ∀ u, x u ≠ 0 → u ∈ bdFacet n k (wrap n i) c := by
    intro u hu
    obtain ⟨v, hv, hne, rfl⟩ := hsupp u hu
    have hv' := mem_win.1 hv
    have hwrapv : wrap n v = wrap n i + (((v - i).toNat : ℕ) : Fin n) := by
      rw [← wrap_natCast_add, wrap_eq_iff, wrap_val, Int.toNat_of_nonneg (by omega : 0 ≤ v - i),
        Int.emod_add_emod]
      congr 1
      ring
    rw [mem_bdFacet, mem_cyclicInterval_iff_val_sub, hwrapv, add_sub_cancel_left,
      val_natCast_of_lt (by omega)]
    refine ⟨by omega, fun h => hne ?_⟩
    have h' := congrArg Fin.val (add_left_cancel h)
    rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at h'
    rw [show v = i + c by omega, hξc]
  obtain ⟨u₀, hu₀⟩ : ∃ u, x u ≠ 0 := by
    by_contra h
    push Not at h
    rw [sum_eq_zero fun u _ => h u] at hx1
    norm_num at hx1
  have hrange : x ∈ Set.range (fun z : Realization (⊤ : AbstractSimplicialComplex (Fin n)) =>
      (z.1 : Fin n → ℝ)) := by
    refine mem_range_realization_coe_iff.2 ⟨hx0, hx1, ?_⟩
    rw [TauCeti.AbstractSimplicialComplex.mem_top_iff]
    exact ⟨u₀, by simpa using hu₀⟩
  obtain ⟨z, hz⟩ := hrange
  have hzu : ∀ u, (z.1 : Fin n → ℝ) u = x u := fun u => congrFun hz u
  have hzmem : z ∈ poly (⊤ : AbstractSimplicialComplex (Fin n))
      (pureBoundary (nervePre n k) k) := by
    rw [mem_poly, mem_pureBoundary_nervePre_iff hk hn]
    refine ⟨⟨u₀, Finsupp.mem_support_iff.2 (by rw [hzu]; exact hu₀)⟩, wrap n i, c, hc1, hck,
      fun u hu => hfacet u ?_⟩
    rw [← hzu]
    exact Finsupp.mem_support_iff.1 hu
  have hX : X (⟨z, hzmem⟩ : BdPoly n k) = x := funext hzu
  refine ⟨⟨z, hzmem⟩, ?_, ?_⟩
  · rw [hX]
    intro u hu
    obtain ⟨v, hv, -, rfl⟩ := hsupp u hu
    exact ⟨v, hv, rfl⟩
  · funext v
    rw [hX]
    by_cases hv : v ∈ win k i
    · rw [liftAt_of_mem hv, hxw v hv]
    · rw [liftAt, ite_eq_right (fun h => hv (mem_win.2 h)), eq_zero_of_notMem hw hv]

/-! ### The homeomorphisms -/

instance : CompactSpace (BdPoly n k) := by
  have : CompactSpace (Realization (⊤ : AbstractSimplicialComplex (Fin n))) :=
    (compactSpace_realization_iff_finite _).2 inferInstance
  exact isCompact_iff_compactSpace.1 (isClosed_poly_top _).isCompact

theorem twist_zero (t : ℝ) : twist k t 0 = 0 := by
  ext j <;> simp [twist]

theorem norm_circC (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (y : BdPoly n k) : ‖circC (X y)‖ = 1 := by
  obtain ⟨i₀, c, -, -, hb⟩ := exists_lift hk hn y
  rw [circC_eq (by omega) (hb 0).1 (X_spec y).2, norm_circ]

section Untwisted

variable [NeZero k]

/-- A linear isomorphism of the Fourier coordinates with `ℝ^{k-1}`. -/
def LU (k : ℕ) [NeZero k] :
    ((Fin (nC k) → ℂ) × (Fin (nS k) → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k - 1)) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_modes (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)), finrank_euclideanSpace_fin])

/-- The untwisted fiber vector of a boundary point. -/
def vecU (k : ℕ) [NeZero k] (y : BdPoly n k) : EuclideanSpace ℝ (Fin (k - 1)) :=
  LU k (fibU k (X y))

theorem continuous_vecU : Continuous (vecU (n := n) k) :=
  (LU k).continuous.comp (continuous_fibU.comp continuous_X)

theorem vecU_ne_zero (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hkn : Odd k ∨ Even n)
    (y : BdPoly n k) : vecU k y ≠ 0 := by
  obtain ⟨i₀, c, hc1, hck, hb⟩ := exists_lift hk hn y
  obtain ⟨hs, h0⟩ := hb 0
  obtain ⟨hx0, hx1⟩ := X_spec y
  obtain ⟨m, hm⟩ := lmass_zero hk hc1 hck h0
  have hF := fourier_ne_zero hk (sum_lmass_liftAt (by omega) hs hx1) hm
  intro h
  rw [vecU, (LU k).map_eq_zero_iff, fibU_eq (by omega) hkn hs hx1, ← twist_zero (k := k)
    (mean _ _)] at h
  exact hF (twist_injective _ h)

/-- The map `|∂N(n, k)| → S^{k-2} × S¹`. -/
def mapU (k : ℕ) [NeZero k] (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hkn : Odd k ∨ Even n)
    (y : BdPoly n k) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k - 1))) 1 × Circle :=
  (⟨‖vecU k y‖⁻¹ • vecU k y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (vecU_ne_zero hk hn hkn y))])⟩,
   ⟨circC (X y), mem_sphere_zero_iff_norm.2 (norm_circC hk hn y)⟩)

theorem continuous_mapU (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hkn : Odd k ∨ Even n) :
    Continuous (mapU (n := n) k hk hn hkn) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
  · exact (Continuous.inv₀ (continuous_norm.comp continuous_vecU)
      (fun y => norm_ne_zero_iff.2 (vecU_ne_zero hk hn hkn y))).smul continuous_vecU
  · exact continuous_circC.comp continuous_X

theorem eq_smul_of_normalize_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v v' : E}
    (hv' : v' ≠ 0) (h : ‖v‖⁻¹ • v = ‖v'‖⁻¹ • v') : v = (‖v‖ / ‖v'‖) • v' := by
  by_cases hv : v = 0
  · subst hv
    have : ‖v'‖⁻¹ • v' = 0 := by rw [← h]; simp
    rw [smul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd (inv_eq_zero.1 h1) (norm_ne_zero_iff.2 hv')
    · exact absurd h1 hv'
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    calc v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      _ = (‖v‖ / ‖v'‖) • v' := by rw [h, smul_smul, div_eq_mul_inv]

theorem mapU_injective (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hkn : Odd k ∨ Even n) :
    Function.Injective (mapU (n := n) k hk hn hkn) := by
  intro y y' h
  have h2k : 2 * k < n := by omega
  have hkn' : k < n := by omega
  have hv := congrArg (fun z => (z.1 : EuclideanSpace ℝ (Fin (k - 1)))) h
  have hc := congrArg (fun z => (z.2 : ℂ)) h
  simp only [mapU] at hv hc
  obtain ⟨i₀, c, hc1, hck, hb⟩ := exists_lift hk hn y
  obtain ⟨i₀', c', hc1', hck', hb'⟩ := exists_lift hk hn y'
  obtain ⟨hs, h0⟩ := hb 0
  obtain ⟨hx0, hx1⟩ := X_spec y
  obtain ⟨hx0', hx1'⟩ := X_spec y'
  obtain ⟨b, hM⟩ := exists_shift hkn' h2k hs (hb' 0).1 hx1 hx1' hc
  obtain ⟨hs', h0'⟩ := hb' b
  simp only [mul_zero, add_zero] at hs h0 hM
  have hv2 := eq_smul_of_normalize_eq (vecU_ne_zero hk hn hkn y') hv
  rw [vecU, vecU, ← map_smul, (LU k).injective.eq_iff, fibU_eq h2k hkn hs hx1,
    fibU_eq h2k hkn hs' hx1', ← hM, ← twist_smul] at hv2
  exact eq_of_lifts hk hn hc1 hck hc1' hck' hs hs' h0 h0' hM
    (div_nonneg (norm_nonneg _) (norm_nonneg _)) (twist_injective _ hv2)

theorem mapU_surjective (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hkn : Odd k ∨ Even n) :
    Function.Surjective (mapU (n := n) k hk hn hkn) := by
  rintro ⟨s, z⟩
  have h2k : 2 * k < n := by omega
  have hkn' : k < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hn0c : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  set t : ℝ := n * θ / (2 * π)
  have hs0 : (s : EuclideanSpace ℝ (Fin (k - 1))) ≠ 0 := by
    intro h
    have := mem_sphere_zero_iff_norm.1 s.2
    rw [h, norm_zero] at this
    norm_num at this
  set G := twist k (-t) ((LU k).symm s)
  have hG : G ≠ 0 := by
    intro h
    rw [← twist_zero (k := k) (-t)] at h
    exact hs0 ((LU k).symm.map_eq_zero_iff.1 (twist_injective (k := k) _ h))
  obtain ⟨p, hp0, hp1, ⟨m, hm⟩, μ, hμ, hpG⟩ := exists_boundary_fourier hk hG
  obtain ⟨i, ξ, c, hc1, hck, hw, hξ0, hξc, hξp, hξM⟩ := exists_of_lmass_mean hk p hp0 hp1 hm t
  have hξ1 : ∑ v ∈ win k i, ξ v = 1 := by rw [← sum_lmass (k := k)]; simp only [hξp]; exact hp1
  obtain ⟨y, hsy, hly⟩ := exists_of_window hk hn hc1 hck hw hξ0 hξc hξ1
  refine ⟨y, ?_⟩
  obtain ⟨hx0, hx1⟩ := X_spec y
  have hfib : fibU k (X y) = μ • (LU k).symm s := by
    rw [fibU_eq h2k hkn hsy hx1, hly, hξM, show lmass k (win k i) ξ = p from funext hξp, hpG,
      twist_smul, twist_neg]
  have hvec : vecU k y = μ • (s : EuclideanSpace ℝ (Fin (k - 1))) := by
    rw [vecU, hfib, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [mapU]
    rw [hvec, norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one, Real.norm_eq_abs,
      abs_of_pos hμ, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  · simp only [mapU]
    rw [circC_eq h2k hsy hx1, hly, hξM, Circle.coe_exp]
    congr 1
    simp only [t]
    push_cast
    field_simp

end Untwisted

section Twisted

variable [NeZero k]

theorem finrank_cmodes (hk : Even k) :
    Module.finrank ℝ (Fin (nC k) → ℂ) = k - 2 := by
  rw [Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  obtain ⟨r, rfl⟩ := hk
  unfold nC
  omega

/-- A linear isomorphism of the complex modes with `ℝ^{k-2}`, for even `k`. -/
def LT (k : ℕ) [NeZero k] (hk : Even k) : (Fin (nC k) → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k - 2)) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_cmodes hk, finrank_euclideanSpace_fin])

theorem mobC_sq (hk2 : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hk : Even k) (hno : Odd n)
    (y : BdPoly n k) : mobC (X y) ^ 2 = ((‖mobC (X y)‖ ^ 2 : ℝ) : ℂ) * circC (X y) := by
  obtain ⟨i₀, c, -, -, hb⟩ := exists_lift hk2 hn y
  have hs := (hb 0).1
  have hx1 := (X_spec y).2
  rw [mobC_eq (by omega) hk hno hs hx1, circC_eq (by omega) hs hx1, norm_mul]
  set M := mean (win k _) (liftAt k (X y) _)
  have he : ‖cexp (π * I * M / n)‖ = 1 := by
    rw [show (π : ℂ) * I * M / n = ((π * M / n : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_mul_I _
  rw [he, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_comm]
  congr 2
  ring

/-- The pair (Möbius coordinate, complex modes) of a boundary point. -/
def wT (y : BdPoly n k) : ℂ := mobC (X y)

def eT (k : ℕ) [NeZero k] (hk : Even k) (y : BdPoly n k) : EuclideanSpace ℝ (Fin (k - 2)) :=
  LT k hk (fibT k (X y))

/-- The norm of the fiber vector. -/
def NT (k : ℕ) [NeZero k] (hk : Even k) (y : BdPoly n k) : ℝ :=
  Real.sqrt (‖wT y‖ ^ 2 + ‖eT k hk y‖ ^ 2)

theorem lift_twisted (hn : 2 * k + 1 ≤ n) (hk : Even k) (hno : Odd n)
    {y : BdPoly n k} {i : ℤ} (hs : Supp k (X y) i) :
    wT y = cexp (π * I * mean (win k i) (liftAt k (X y) i) / n) *
        (smode (lmass k (win k i) (liftAt k (X y) i)) : ℂ) ∧
      fibT k (X y) = (twist k (mean (win k i) (liftAt k (X y) i))
        (fourier (lmass k (win k i) (liftAt k (X y) i)))).1 :=
  ⟨mobC_eq (by omega) hk hno hs (X_spec y).2, fibT_eq (by omega) hs (X_spec y).2⟩

theorem twist_snd (t : ℝ) (q : ZMod k → ℝ) (j : Fin (nS k)) :
    (twist k t (fourier q)).2 j = smode q := rfl

theorem NT_pos (hk2 : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hk : Even k) (hno : Odd n) (y : BdPoly n k) :
    0 < NT k hk y := by
  obtain ⟨i₀, c, hc1, hck, hb⟩ := exists_lift hk2 hn y
  obtain ⟨hs, h0⟩ := hb 0
  obtain ⟨hw, he⟩ := lift_twisted hn hk hno hs
  have hx1 := (X_spec y).2
  obtain ⟨m, hm⟩ := lmass_zero hk2 hc1 hck h0
  have hF := fourier_ne_zero hk2 (sum_lmass_liftAt (by omega) hs hx1) hm
  refine Real.sqrt_pos.2 ?_
  by_contra hle
  push Not at hle
  have h1 : ‖wT y‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖eT k hk y‖]) (sq_nonneg _)
  have h2 : ‖eT k hk y‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖wT y‖]) (sq_nonneg _)
  have hw0 : wT y = 0 := by simpa using h1
  have he0 : fibT k (X y) = 0 := by
    have : eT k hk y = 0 := by simpa using h2
    exact (LT k hk).map_eq_zero_iff.1 this
  apply hF
  apply twist_injective (mean (win k _) (liftAt k (X y) _))
  rw [twist_zero]
  refine Prod.ext ?_ (funext fun j => ?_)
  · rw [← he, he0]; rfl
  · rw [twist_snd]
    rw [hw0] at hw
    have := (mul_eq_zero.1 hw.symm).resolve_left (Complex.exp_ne_zero _)
    exact_mod_cast this

/-- The map `|∂N(n, k)| → S^{k-2} ×~ S¹`. -/
def mapT (k : ℕ) [NeZero k] (hk2 : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hk : Even k) (hno : Odd n)
    (y : BdPoly n k) : TwistedSphereProduct (k - 2) :=
  ⟨(((NT k hk y)⁻¹ : ℝ) * wT y, (NT k hk y)⁻¹ • eT k hk y,
    ⟨circC (X y), mem_sphere_zero_iff_norm.2 (norm_circC hk2 hn y)⟩), by
    have hN := NT_pos hk2 hn hk hno y
    have hN2 : NT k hk y ^ 2 = ‖wT y‖ ^ 2 + ‖eT k hk y‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    refine ⟨?_, ?_⟩
    · simp only
      rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hN,
        mul_pow, mul_pow, ← mul_add, ← hN2]
      field_simp
    · simp only
      rw [mul_pow, wT, mobC_sq hk2 hn hk hno y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos hN]
      push_cast
      ring⟩

theorem continuous_mapT (hk2 : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hk : Even k) (hno : Odd n) :
    Continuous (mapT (n := n) k hk2 hn hk hno) := by
  have hw : Continuous (wT (n := n) (k := k)) := continuous_mobC.comp continuous_X
  have he : Continuous (eT (n := n) k hk) := (LT k hk).continuous.comp
    (continuous_fibT.comp continuous_X)
  have hN : Continuous (NT (n := n) k hk) := Real.continuous_sqrt.comp
    (((continuous_norm.comp hw).pow 2).add ((continuous_norm.comp he).pow 2))
  have hNi : Continuous fun y : BdPoly n k => (NT k hk y)⁻¹ :=
    hN.inv₀ fun y => (NT_pos hk2 hn hk hno y).ne'
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ((continuous_ofReal.comp hNi).mul hw)
    (Continuous.prodMk (hNi.smul he) (Continuous.subtype_mk ?_ _))
  exact continuous_circC.comp continuous_X

theorem mapT_injective (hk2 : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hk : Even k) (hno : Odd n) :
    Function.Injective (mapT (n := n) k hk2 hn hk hno) := by
  intro y y' h
  have h2k : 2 * k < n := by omega
  have hkn' : k < n := by omega
  have hw := congrArg (fun z => (z.1.1 : ℂ)) h
  have he := congrArg (fun z => (z.1.2.1 : EuclideanSpace ℝ (Fin (k - 2)))) h
  have hc := congrArg (fun z => (z.1.2.2 : ℂ)) h
  simp only [mapT] at hw he hc
  obtain ⟨i₀, c, hc1, hck, hb⟩ := exists_lift hk2 hn y
  obtain ⟨i₀', c', hc1', hck', hb'⟩ := exists_lift hk2 hn y'
  obtain ⟨hs, h0⟩ := hb 0
  obtain ⟨hx0, hx1⟩ := X_spec y
  obtain ⟨hx0', hx1'⟩ := X_spec y'
  obtain ⟨b, hM⟩ := exists_shift hkn' h2k hs (hb' 0).1 hx1 hx1' hc
  obtain ⟨hs', h0'⟩ := hb' b
  simp only [mul_zero, add_zero] at hs h0 hM
  have hN := NT_pos hk2 hn hk hno y
  have hN' := NT_pos hk2 hn hk hno y'
  set lam := NT k hk y / NT k hk y'
  have hw2 : wT y = (lam : ℂ) * wT y' := by
    have : wT y = ((NT k hk y : ℝ) : ℂ) * ((((NT k hk y)⁻¹ : ℝ) : ℂ) * wT y) := by
      rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hN.ne', ofReal_one, one_mul]
    rw [this, hw, ← mul_assoc, ← ofReal_mul]
    rfl
  have he2 : eT k hk y = lam • eT k hk y' := by
    have : eT k hk y = NT k hk y • ((NT k hk y)⁻¹ • eT k hk y) := by
      rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
    rw [this, he, smul_smul]
    rfl
  obtain ⟨hwl, hel⟩ := lift_twisted hn hk hno hs
  obtain ⟨hwl', hel'⟩ := lift_twisted hn hk hno hs'
  have hsm : smode (lmass k (win k (i₀.val : ℤ)) (liftAt k (X y) (i₀.val : ℤ))) =
      lam * smode (lmass k (win k ((i₀'.val : ℤ) + n * b))
        (liftAt k (X y') ((i₀'.val : ℤ) + n * b))) := by
    rw [hwl, hwl', ← hM, mul_left_comm] at hw2
    have := mul_left_cancel₀ (Complex.exp_ne_zero _) hw2
    exact_mod_cast this
  have hfT : fibT k (X y) = lam • fibT k (X y') := by
    rw [eT, eT, ← map_smul] at he2
    exact (LT k hk).injective he2
  have htw : twist k (mean (win k (i₀.val : ℤ)) (liftAt k (X y) (i₀.val : ℤ)))
        (fourier (lmass k (win k (i₀.val : ℤ)) (liftAt k (X y) (i₀.val : ℤ)))) =
      twist k (mean (win k (i₀.val : ℤ)) (liftAt k (X y) (i₀.val : ℤ)))
        (lam • fourier (lmass k (win k ((i₀'.val : ℤ) + n * b))
          (liftAt k (X y') ((i₀'.val : ℤ) + n * b)))) := by
    rw [twist_smul]
    refine Prod.ext ?_ (funext fun j => ?_)
    · rw [← hel, hfT, hel', hM]; rfl
    · simp only [Prod.smul_snd, Pi.smul_apply, twist_snd, smul_eq_mul]
      exact hsm
  exact eq_of_lifts hk2 hn hc1 hck hc1' hck' hs hs' h0 h0' hM
    (div_nonneg hN.le hN'.le) (twist_injective _ htw)

theorem mapT_surjective (hk2 : 2 ≤ k) (hn : 2 * k + 1 ≤ n) (hk : Even k) (hno : Odd n) :
    Function.Surjective (mapT (n := n) k hk2 hn hk hno) := by
  rintro ⟨q, hq⟩
  have h2k : 2 * k < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hn0c : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨⟨a, e⟩, hae, t, rfl⟩ := twistedCover_surjective (k - 2) hq
  set G := twist k (-(n * t)) ((LT k hk).symm e, fun _ => a)
  have hG : G ≠ 0 := by
    intro h
    rw [← twist_zero (k := k) (-(n * t))] at h
    have h' := twist_injective (k := k) _ h
    have he0 : e = 0 := (LT k hk).symm.map_eq_zero_iff.1 (congrArg Prod.fst h')
    have ha0 : a = 0 := by
      have := congrFun (congrArg Prod.snd h') ⟨0, by rw [nS_eq_one_of_even hk]; omega⟩
      simpa using this
    simp only [he0, ha0, norm_zero] at hae
    norm_num at hae
  obtain ⟨p, hp0, hp1, ⟨m, hm⟩, μ, hμ, hpG⟩ := exists_boundary_fourier hk2 hG
  obtain ⟨i, ξ, c, hc1, hck, hw, hξ0, hξc, hξp, hξM⟩ :=
    exists_of_lmass_mean hk2 p hp0 hp1 hm (n * t)
  have hξ1 : ∑ v ∈ win k i, ξ v = 1 := by rw [← sum_lmass (k := k)]; simp only [hξp]; exact hp1
  obtain ⟨y, hsy, hly⟩ := exists_of_window hk2 hn hc1 hck hw hξ0 hξc hξ1
  refine ⟨y, ?_⟩
  obtain ⟨hwl, hel⟩ := lift_twisted hn hk hno hsy
  have hp : lmass k (win k i) ξ = p := funext hξp
  rw [hly, hξM, hp] at hwl hel
  have htw : twist k (n * t) (fourier p) = μ • ((LT k hk).symm e, fun _ => a) := by
    rw [hpG, twist_smul, twist_neg]
  have hsm : smode p = μ * a := by
    have := congrFun (congrArg Prod.snd htw) ⟨0, by rw [nS_eq_one_of_even hk]; omega⟩
    simpa [twist_snd] using this
  have hwv : wT y = μ * ((a : ℂ) * cexp (π * I * t)) := by
    rw [hwl, hsm]
    rw [show (π : ℂ) * I * ((n * t : ℝ) : ℂ) / n = π * I * t by
      push_cast; field_simp]
    push_cast
    ring
  have hev : eT k hk y = μ • e := by
    rw [eT, hel, htw, Prod.smul_fst, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hcexp : ‖cexp (π * I * t)‖ = 1 := by
    rw [show (π : ℂ) * I * t = ((π * t : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_cexp_mul_I _
  have hNT : NT k hk y = μ := by
    rw [NT, hwv, hev, norm_mul, norm_mul, norm_smul, hcexp, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ, mul_pow, mul_pow,
      ← mul_add, sq_abs, hae, mul_one, Real.sqrt_sq hμ.le]
  apply Subtype.ext
  simp only [mapT, twistedCover]
  refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
  · simp only
    rw [hNT, hwv, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hμ.ne', ofReal_one, one_mul]
  · simp only
    rw [hNT, hev, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  · simp only
    rw [circC_eq h2k hsy (X_spec y).2, hly, hξM, Circle.coe_exp]
    congr 1
    push_cast
    field_simp

end Twisted

end BdMap

open BdMap in
/-- **Remark 3.7 of arXiv:1410.4336.** For `k ≥ 2` and `n ≥ 2k + 1` the complex `N(n, k)` is pure
of dimension `k`, and its boundary (the subcomplex generated by the `(k - 1)`-faces in exactly one
maximal simplex) triangulates the sphere product `S^{k-2} × S¹` if `k` is odd or `n` is even, and
the twisted sphere product `S^{k-2} ×~ S¹` if `k` is even and `n` is odd: its polyhedron is
homeomorphic to these spaces. -/
theorem remark_3_7 {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    PreAbstractSimplicialComplex.IsPure (nervePre n k) k ∧
      ((Odd k ∨ Even n) → Nonempty (Poly (pureBoundary (nervePre n k) k) ≃ₜ
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k - 1))) 1 × Circle))) ∧
      ((Even k ∧ Odd n) → Nonempty (Poly (pureBoundary (nervePre n k) k) ≃ₜ
        TwistedSphereProduct (k - 2))) := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨isPure_nervePre (by omega), fun hkn => ?_, fun ⟨hke, hno⟩ => ?_⟩
  · exact ⟨(continuous_mapU hk hn hkn).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨mapU_injective hk hn hkn, mapU_surjective hk hn hkn⟩)⟩
  · exact ⟨(continuous_mapT hk hn hke hno).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨mapT_injective hk hn hke hno, mapT_surjective hk hn hke hno⟩)⟩

end NerveArcs
