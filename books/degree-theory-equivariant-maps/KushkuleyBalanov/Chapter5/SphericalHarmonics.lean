module

public import TopComb.CompactLie.HarmonicLowDegree
public import TopComb.Index.HarmonicSphereGenus

/-!
# Chapter 5, §5.2.4. The genus of subsets of the sphere of spherical harmonics

Let `n = 2m + 1`, `m ≥ 1`, and let `H(n, l)` be the space of the harmonic polynomials of degree `l`
in `n` variables, with the action `(g f)(u) = f(g⁻¹ u)` of `SO(n)`. Let `d(n, l)` be the largest
dimension of a fixed space `H(n, l)^g`, `g ≠ 1`. Theorem 5.3 is the bound
`gen(S ∖ A) ≥ ⌈γ(n, l)⌉` for the unit sphere `S` of `H(n, l)`, where

`γ(n, l) = (dim H(n, l) - d(n, l) - 2m²) / (m (2m + 1) + 1)`.

Remarks on the statements:

* The unit sphere belongs to an invariant inner product. Theorem 5.3 is stated for every orthogonal
  representation `V` with an equivariant linear isomorphism to `H(n, l)`; such representations exist
  (`exists_orthogonal_model`).
* The set `A` consists of the points with nontrivial isotropy group, so that `SO(n)` acts freely on
  `S ∖ A`. It is the union of the non-principal orbits if the principal isotropy group is trivial.
  For `l = 1, 2` it is the whole sphere (`freeLocus_eq_empty`).
* The number `d(n, l)` is defined as the largest dimension, as on p. 98. The closed formula is
  `dim P(2m, l)` for even `l`, as in (5.21), and `∑ i ≤ l / 2, (2i + 1) dim H(2m - 1, l - 2i)` for
  odd `l` (`d_of_even`, `d_of_odd`). For odd `l` the formula (5.21) has the summands
  `dim H(2m - 2, l - 2i)` instead; the numbers differ, for example `d(5, 3) = 16` (`d_five_three`),
  where the sum in (5.21) is `4`. The formula for odd `l` is the number of the solutions of the
  congruence in the proof of (5.21) for the case `p = 2`, `α = 1`.
* The properties 1) and 2) of `γ(n, l)` at the end of §5.2 hold with the closed formula for
  `d(n, l)` as stated here, for the rounded values `⌈γ(n, l)⌉`: `⌈γ(3, l)⌉ = [(l + 1) / 4]`,
  `⌈γ(n, 1)⌉ = ⌈γ(n, 2)⌉ = 0`, `⌈γ(n, 3)⌉ = 1` and `⌈γ(n, 4)⌉ = m - [m / 3]`.
-/

@[expose] public section

noncomputable section

open Module MulAction TopComb Matrix Finset
open TopComb.Harmonic (harmonics harmonicRep fixedHarmonics exponents maxFixedDim)

namespace KushkuleyBalanov.SphericalHarmonics

/-- The rotation group `SO(n)`. -/
abbrev SO (n : ℕ) : Type := specialOrthogonalGroup (Fin n) ℝ

/-- The space `H(n, l)` of the homogeneous harmonic polynomials of degree `l` in `n` variables. -/
abbrev H (n l : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) := harmonics (Fin n) ℝ l

/-- The elements of `H(n, l)` are the homogeneous polynomials `f` of degree `l` with `Δ f = 0`. -/
theorem mem_H {n l : ℕ} {f : MvPolynomial (Fin n) ℝ} : f ∈ H n l ↔
    f.IsHomogeneous l ∧ ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i f) = 0 := by
  rw [Harmonic.mem_harmonics, Harmonic.laplacian_apply]

/-- The representation of `SO(n)` on `H(n, l)`. -/
abbrev rep (n l : ℕ) : Representation ℝ (SO n) (H n l) := harmonicRep (Fin n) l

/-- The action of `SO(n)` on `H(n, l)` is `(g f)(u) = f(g⁻¹ u)`. -/
theorem eval_rep {n l : ℕ} (g : SO n) (f : H n l) (u : Fin n → ℝ) :
    MvPolynomial.eval u (rep n l g f).1 = MvPolynomial.eval ((g⁻¹).1 *ᵥ u) f.1 :=
  Harmonic.eval_harmonicRep g f u

/-- The definition of `d(n, l)` on p. 98: the largest dimension of a fixed space `H(n, l)^g`,
`g ≠ 1`. -/
def d (n l : ℕ) : ℕ := sSup {d | ∃ g : SO n, g ≠ 1 ∧ finrank ℝ (fixedHarmonics l g) = d}

/-- The number `γ(n, l)` of Theorem 5.3 for `n = 2m + 1`. -/
def gamma (m l : ℕ) : ℚ :=
  ((finrank ℝ (H (2 * m + 1) l) : ℚ) - d (2 * m + 1) l - 2 * m ^ 2) / (m * (2 * m + 1) + 1)

/-! ### Dimensions -/

/-- The coordinates of `ℝ²ᵐ⁺¹` as one distinguished coordinate and `m` pairs. -/
def coordEquiv (m : ℕ) : Fin (2 * m + 1) ≃ Option (Fin m × Bool) :=
  Fintype.equivOfCardEq (by simp [mul_comm])

/-- `dim P(n, l) = C(n + l - 1, l)`. -/
theorem finrank_P (n l : ℕ) : finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ l) =
    (n + l - 1).choose l := by
  rw [Harmonic.finrank_homogeneousSubmodule, Fintype.card_fin, Nat.multichoose_eq]

theorem finrank_H_eq_card (m l : ℕ) : finrank ℝ (H (2 * m + 1) l) = #(exponents m l) :=
  Harmonic.finrank_harmonics (σ := coordEquiv m) l

/-- `dim H(n, l) = dim P(n - 1, l) + dim P(n - 1, l - 1)` for `n = 2m + 1` and `l ≥ 1`. -/
theorem finrank_H (m : ℕ) {l : ℕ} (hl : 0 < l) : finrank ℝ (H (2 * m + 1) l) =
    finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin (2 * m)) ℝ l) +
      finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin (2 * m)) ℝ (l - 1)) := by
  rw [finrank_H_eq_card, Harmonic.card_exponents m hl, Harmonic.finrank_homogeneousSubmodule,
    Harmonic.finrank_homogeneousSubmodule, Fintype.card_fin]

theorem isGreatest_maxFixedDim {m : ℕ} (hm : 0 < m) (l : ℕ) :
    IsGreatest {d | ∃ g : SO (2 * m + 1), g ≠ 1 ∧ finrank ℝ (fixedHarmonics l g) = d}
      (maxFixedDim m l) := Harmonic.isGreatest_finrank_fixedHarmonics (coordEquiv m) hm l

theorem d_eq {m : ℕ} (hm : 0 < m) (l : ℕ) : d (2 * m + 1) l = maxFixedDim m l :=
  (isGreatest_maxFixedDim hm l).csSup_eq

/-- The number `d(n, l)` is the dimension of a fixed space, and it is the largest one. -/
theorem isGreatest_d {m : ℕ} (hm : 0 < m) (l : ℕ) :
    IsGreatest {d | ∃ g : SO (2 * m + 1), g ≠ 1 ∧ finrank ℝ (fixedHarmonics l g) = d}
      (d (2 * m + 1) l) := d_eq hm l ▸ isGreatest_maxFixedDim hm l

/-- **(5.21) for even `l`**: `d(n, l) = dim P(2m, l)`. -/
theorem d_of_even {m : ℕ} (hm : 0 < m) {l : ℕ} (hl : Even l) : d (2 * m + 1) l =
    finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin (2 * m)) ℝ l) := by
  rw [d_eq hm, maxFixedDim, ite_eq_left hl, Harmonic.finrank_homogeneousSubmodule, Fintype.card_fin]

/-- **The closed formula for `d(n, l)` for odd `l`**:
`d(n, l) = ∑ i ≤ l / 2, (2i + 1) dim H(2m - 1, l - 2i)`. The formula (5.21) has the summands
`dim H(2m - 2, l - 2i)` instead. -/
theorem d_of_odd {m : ℕ} (hm : 0 < m) {l : ℕ} (hl : Odd l) : d (2 * m + 1) l =
    ∑ i ∈ range (l / 2 + 1), (2 * i + 1) * finrank ℝ (H (2 * m - 1) (l - 2 * i)) := by
  rw [d_eq hm, maxFixedDim, ite_eq_right (Nat.not_even_iff_odd.2 hl),
    show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
  simp only [finrank_H_eq_card]

/-! ### Theorem 5.3 -/

private theorem ceil_div_le {a b k : ℕ} {q : ℚ} {g : ℕ∞} (h : (a : ℕ∞) ≤ g * (k + 1 : ℕ) + b)
    (hq : q = a - b) : (⌈q / (k + 1)⌉₊ : ℕ∞) ≤ g := by
  induction g using ENat.recTopCoe with
  | top => exact le_top
  | coe r =>
    have h1 : a ≤ r * (k + 1) + b := by exact_mod_cast h
    have h2 : (a : ℚ) ≤ r * (k + 1) + b := by exact_mod_cast h1
    refine Nat.cast_le.2 (Nat.ceil_le.2 ?_)
    rw [div_le_iff₀ (by positivity), hq]
    linarith

/-- There is an orthogonal representation of `SO(n)` isomorphic to `H(n, l)`. -/
theorem exists_orthogonal_model (n l : ℕ) :
    ∃ (N : ℕ) (ρ : SO n →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)))
      (e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] H n l), ∀ g v, e (ρ g v) = rep n l g (e v) :=
  Harmonic.exists_orthogonal_model l

/-- **Theorem 5.3.** Let `n = 2m + 1`, `m ≥ 1`, let `S` be the unit sphere of the representation of
`SO(n)` on `H(n, l)` for an invariant inner product, and let `A` be the set of the points of `S`
with nontrivial isotropy group. Then `gen(S ∖ A) ≥ ⌈γ(n, l)⌉`.

Here `gen` is the genus of the free action of `SO(n)` on `S ∖ A = freeLocus (SO n) S`, and `ρ` is an
orthogonal representation with an equivariant isomorphism `e` to `H(n, l)`. The number `d(n, l)` in
`γ(n, l)` is the largest dimension of a fixed space of a rotation `≠ 1`; see the remarks at the
beginning of the file for its closed formula. -/
theorem theorem_5_3 {m : ℕ} (hm : 0 < m) (l : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : SO (2 * m + 1) →* (V ≃ₗᵢ[ℝ] V)}
    (e : V ≃ₗ[ℝ] H (2 * m + 1) l) (he : ∀ g v, e (ρ g v) = rep (2 * m + 1) l g (e v)) :
    (⌈gamma m l⌉₊ : ℕ∞) ≤
      PrincipalGenus.genus (SO (2 * m + 1)) (freeLocus (SO (2 * m + 1)) (RepSphere ρ)) := by
  have h := Harmonic.finrank_harmonics_le_genus (coordEquiv m) hm e he
  rw [← d_eq hm] at h
  have h1 := ceil_div_le h (q := (finrank ℝ (H (2 * m + 1) l) : ℚ) - d (2 * m + 1) l - 2 * m ^ 2)
    (by push_cast; ring)
  rw [gamma]
  exact_mod_cast h1

/-! ### Properties of `γ(n, l)` -/

/-- Property 2): for `l = 1, 2` the set `A` is the whole sphere, that is, no point of the unit
sphere has a trivial isotropy group. -/
theorem freeLocus_eq_empty {m : ℕ} (hm : 0 < m) {l : ℕ} (hl : l = 1 ∨ l = 2) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : SO (2 * m + 1) →* (V ≃ₗᵢ[ℝ] V)}
    (e : V ≃ₗ[ℝ] H (2 * m + 1) l) (he : ∀ g v, e (ρ g v) = rep (2 * m + 1) l g (e v)) :
    (freeLocus (SO (2 * m + 1)) (RepSphere ρ) : Set (RepSphere ρ)) = ∅ := by
  have hcard : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1 := Fintype.card_fin _
  have h (f : H (2 * m + 1) l) : ∃ g : SO (2 * m + 1), g ≠ 1 ∧ rep (2 * m + 1) l g f = f := by
    rcases hl with rfl | rfl
    · exact Harmonic.exists_ne_one_harmonicRep_eq_of_one (by omega) f
    · exact Harmonic.exists_ne_one_harmonicRep_eq_of_two (by omega) f
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨g, hg, hgx⟩ := h (e x.1)
  have h1 : g ∈ stabilizer (SO (2 * m + 1)) x :=
    Subtype.ext (e.injective ((he g x.1).trans hgx))
  rw [mem_freeLocus.1 hx, Subgroup.mem_bot] at h1
  exact hg h1

theorem two_mul_multichoose_two (n : ℕ) : 2 * Nat.multichoose n 2 = n * (n + 1) := by
  induction n with
  | zero => rw [Nat.multichoose_zero_succ, mul_zero, zero_mul]
  | succ n ih =>
    rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right, mul_add, ih]
    ring

theorem six_mul_multichoose_three (n : ℕ) : 6 * Nat.multichoose n 3 = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => rw [Nat.multichoose_zero_succ, mul_zero, zero_mul, zero_mul]
  | succ n ih =>
    have h := two_mul_multichoose_two (n + 1)
    rw [Nat.multichoose_succ_succ, mul_add, ih]
    linear_combination 3 * h

theorem d_three_right {m : ℕ} (hm : 0 < m) : d (2 * m + 1) 3 =
    #(exponents (m - 1) 3) + 3 * #(exponents (m - 1) 1) := by
  rw [d_eq hm, maxFixedDim, ite_eq_right (by decide)]
  simp [sum_range_succ]

/-- The value `d(5, 3) = 16`. The sum `dim H(2, 3) + dim H(2, 1)` of (5.21) is `4`. -/
theorem d_five_three : d 5 3 = 16 := by
  rw [show d 5 3 = _ from d_three_right two_pos, Harmonic.card_exponents _ three_pos,
    Harmonic.card_exponents _ one_pos]
  simp [Nat.multichoose_two]

theorem d_one_right {m : ℕ} (hm : 0 < m) : d (2 * m + 1) 1 = 2 * m - 1 := by
  rw [d_eq hm, maxFixedDim, ite_eq_right (by decide)]
  simp [Harmonic.card_exponents]
  omega

private theorem ceil_gamma_eq {m l a b K : ℕ} (ha : finrank ℝ (H (2 * m + 1) l) = a)
    (hb : d (2 * m + 1) l = b) (h1 : a ≤ K * (m * (2 * m + 1) + 1) + (b + 2 * m ^ 2))
    (h2 : 0 < K → (K - 1) * (m * (2 * m + 1) + 1) + (b + 2 * m ^ 2) < a) :
    ⌈gamma m l⌉₊ = K := by
  have h1' : (a : ℚ) ≤ K * (m * (2 * m + 1) + 1) + (b + 2 * m ^ 2) := by exact_mod_cast h1
  rw [gamma, ha, hb]
  refine le_antisymm (Nat.ceil_le.2 ?_) ?_
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rcases K with _ | K
    · exact Nat.zero_le _
    · refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
      have h2' : (K : ℚ) * (m * (2 * m + 1) + 1) + (b + 2 * m ^ 2) < a := by
        exact_mod_cast h2 K.succ_pos
      rw [lt_div_iff₀ (by positivity)]
      linarith

/-- The dimensions for `n = 3`: `d(3, l) = l` for odd `l` and `d(3, l) = l + 1` for even `l`. -/
theorem d_three (l : ℕ) : d 3 l = if Even l then l + 1 else l := by
  rw [show d 3 l = _ from d_eq one_pos l, maxFixedDim]
  split_ifs with h
  · exact Nat.multichoose_two l
  · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.1 h
    rw [show (2 * r + 1) / 2 = r by omega, sum_range_succ, sum_eq_zero fun i hi => ?_]
    · rw [show 2 * r + 1 - 2 * r = 1 by omega, Harmonic.card_exponents _ one_pos]
      simp
    · have hi' := mem_range.1 hi
      obtain ⟨j, hj⟩ : ∃ j, 2 * r + 1 - 2 * i = j + 2 := ⟨2 * r - 1 - 2 * i, by omega⟩
      rw [hj, Harmonic.card_exponents _ (Nat.succ_pos _)]
      simp [Nat.multichoose_zero_succ]

/-- `dim H(3, l) = 2l + 1`. -/
theorem finrank_H_three (l : ℕ) : finrank ℝ (H 3 l) = 2 * l + 1 := by
  rw [show finrank ℝ (H 3 l) = _ from finrank_H_eq_card 1 l]
  rcases l with _ | l
  · exact Harmonic.card_exponents_zero 1
  · rw [Harmonic.card_exponents _ (Nat.succ_pos _), mul_one, Nat.multichoose_two,
      Nat.multichoose_two]
    omega

/-- Property 1) of `γ(n, l)`: `⌈γ(3, l)⌉ = [(l + 1) / 4]`. -/
theorem ceil_gamma_three (l : ℕ) : ⌈gamma 1 l⌉₊ = (l + 1) / 4 := by
  refine ceil_gamma_eq (finrank_H_three l) (d_three l) ?_ ?_ <;> split_ifs with h
  · rw [Nat.even_iff] at h; omega
  · rw [Nat.not_even_iff] at h; omega
  · rw [Nat.even_iff] at h; omega
  · rw [Nat.not_even_iff] at h; omega

/-- Property 2) of `γ(n, l)` for `l = 1`: `⌈γ(n, 1)⌉ = 0`. -/
theorem ceil_gamma_one {m : ℕ} (hm : 0 < m) : ⌈gamma m 1⌉₊ = 0 := by
  refine ceil_gamma_eq rfl (d_one_right hm) ?_ (fun h => absurd h (lt_irrefl 0))
  rw [finrank_H_eq_card, Harmonic.card_exponents m one_pos, Nat.multichoose_one_right,
    Nat.sub_self, Nat.multichoose_zero_right]
  have : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  omega

/-- Property 2) of `γ(n, l)` for `l = 2`: `⌈γ(n, 2)⌉ = 0`. -/
theorem ceil_gamma_two {m : ℕ} (hm : 0 < m) : ⌈gamma m 2⌉₊ = 0 := by
  refine ceil_gamma_eq rfl ((d_eq hm 2).trans (ite_eq_left even_two)) ?_
    (fun h => absurd h (lt_irrefl 0))
  rw [finrank_H_eq_card, Harmonic.card_exponents m two_pos, show 2 - 1 = 1 from rfl,
    Nat.multichoose_one_right]
  have : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  omega

/-- Property 2) of `γ(n, l)` for `l = 3`: `⌈γ(n, 3)⌉ = 1`. -/
theorem ceil_gamma_three_right {m : ℕ} (hm : 0 < m) : ⌈gamma m 3⌉₊ = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := two_mul_multichoose_two (2 * (k + 1))
  have h2 := six_mul_multichoose_three (2 * (k + 1))
  have h3 := two_mul_multichoose_two (2 * k)
  have h4 := six_mul_multichoose_three (2 * k)
  refine ceil_gamma_eq (finrank_H_eq_card _ _) (d_three_right hm) ?_ fun _ => ?_ <;>
    rw [Nat.add_sub_cancel, Harmonic.card_exponents _ three_pos,
      Harmonic.card_exponents _ three_pos, Harmonic.card_exponents _ one_pos,
      Nat.multichoose_one_right, Nat.sub_self,
      Nat.multichoose_zero_right, show 3 - 1 = 2 from rfl] <;>
    nlinarith

private theorem four_aux {m r K P : ℕ} (hK : 3 * (K + 1) = 2 * m + r) (hr : r ≤ 2)
    (hP : 6 * P = 2 * m * (2 * m + 1) * (2 * m + 2)) :
    P ≤ (K + 1) * (m * (2 * m + 1) + 1) + 2 * m ^ 2 ∧
      K * (m * (2 * m + 1) + 1) + 2 * m ^ 2 < P := by
  have hK' : (3 : ℤ) * (K + 1) = 2 * m + r := by exact_mod_cast hK
  have hr' : (r : ℤ) ≤ 2 := by exact_mod_cast hr
  have hP' : (6 : ℤ) * P = 2 * m * (2 * m + 1) * (2 * m + 2) := by exact_mod_cast hP
  have h1 : (6 : ℤ) * ((K + 1) * (m * (2 * m + 1) + 1)) =
      2 * ((2 * m + r) * (m * (2 * m + 1) + 1)) := by rw [← hK']; ring
  have h2 : (0 : ℤ) ≤ r * (m * (2 * m + 1) + 1) := by positivity
  have h3 : (r : ℤ) * (m * (2 * m + 1) + 1) ≤ 2 * (m * (2 * m + 1) + 1) :=
    mul_le_mul_of_nonneg_right hr' (by positivity)
  constructor
  · have : (P : ℤ) ≤ (K + 1) * (m * (2 * m + 1) + 1) + 2 * m ^ 2 := by nlinarith
    exact_mod_cast this
  · have : (K : ℤ) * (m * (2 * m + 1) + 1) + 2 * m ^ 2 < P := by nlinarith
    exact_mod_cast this

/-- Property 2) of `γ(n, l)` for `l = 4`: `⌈γ(n, 4)⌉ = m - [m / 3]`. -/
theorem ceil_gamma_four {m : ℕ} (hm : 0 < m) : ⌈gamma m 4⌉₊ = m - m / 3 := by
  obtain ⟨K, hK⟩ : ∃ K, m - m / 3 = K + 1 := ⟨m - m / 3 - 1, by omega⟩
  obtain ⟨h1, h2⟩ := four_aux (m := m) (r := 3 * (K + 1) - 2 * m) (K := K) (by omega) (by omega)
    (six_mul_multichoose_three (2 * m))
  rw [hK]
  refine ceil_gamma_eq (finrank_H_eq_card _ _) ((d_eq hm 4).trans (ite_eq_left (by decide))) ?_
    fun _ => ?_ <;>
    rw [Harmonic.card_exponents _ four_pos, show 4 - 1 = 3 from rfl]
  · omega
  · rw [Nat.add_sub_cancel]
    omega

end KushkuleyBalanov.SphericalHarmonics
