module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Invariant symmetric forms of an endomorphism of order fifteen

Let `V` be a vector space of dimension `8` over an ordered field and `h` an endomorphism with
`h¹⁵ = 1` without invariant subspaces except `0` and `V`. Let `g` be a symmetric bilinear form with
`g(hx, hy) = g(x, y)`, `g ≠ 0`. If there is a vector `e ≠ 0` with `g(e, hᵏ e) = 0` for
`k = 1, 2, 4`, then `g` or `-g` is positive definite (`TopComb.exists_pos_of_order_fifteen`).

For the proof: `1 + h⁵ + h¹⁰ = 0` and `1 + h³ + ⋯ + h¹² = 0`, and these relations determine the
numbers `g(e, hᵏ e)` up to a common factor. The matrix of `g` for the vectors `h⁵ⁱ⁺³ʲ e`, `i < 2`,
`j < 4`, is a multiple of a positive definite matrix with the determinant `1`.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h : V →ₗ[K] V}

/-- The exponents `5i + 3j` modulo `15`, `i < 2`, `j < 4`. -/
def fifteenExponents : Fin 8 → ℕ := ![0, 3, 6, 9, 5, 8, 11, 14]

/-- **An endomorphism without invariant subspaces** has no power `hᵃ = 1`, `0 < a < dim V`. -/
theorem pow_ne_one_of_irreducible (hirr : ∀ L : Submodule K V, (∀ x ∈ L, h x ∈ L) → L = ⊥ ∨ L = ⊤)
    {e : V} (he : e ≠ 0) {a : ℕ} (ha : 0 < a) (hd : a < finrank K V) : h ^ a ≠ 1 := fun h1 => by
  have hp : ∀ n, (h ^ (n + a)) e = (h ^ n) e := fun n => by rw [pow_add, h1, mul_one]
  let L := Submodule.span K (Set.range fun i : Fin a => (h ^ (i : ℕ)) e)
  have hm : ∀ i ≤ a, (h ^ i) e ∈ L := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [h1]
      exact Submodule.subset_span ⟨⟨0, ha⟩, rfl⟩
  have hL : ∀ x ∈ L, h x ∈ L := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := hm (i + 1) i.2
      rwa [pow_succ'] at this
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact L.smul_mem c hx
  rcases hirr L hL with h0 | h0
  · exact he ((Submodule.mem_bot K).1 (h0 ▸ hm 0 ha.le))
  · have h2 : finrank K L ≤ a := (finrank_range_le_card _).trans (Fintype.card_fin a).le
    rw [h0, finrank_top] at h2
    omega

/-- **The relation of an irreducible endomorphism**: if `h` has no invariant subspaces, `hᵃ ≠ 1` and
`(hᵃ - 1) q = 0` for a `q` that commutes with `h`, then `q = 0`. -/
theorem eq_zero_of_irreducible (hirr : ∀ L : Submodule K V, (∀ x ∈ L, h x ∈ L) → L = ⊥ ∨ L = ⊤)
    {a : ℕ} (h1 : h ^ a ≠ 1) {q : V →ₗ[K] V} (hq : (h ^ a - 1) * q = 0) : q = 0 := by
  have hc : (h ^ a - 1) * h = h * (h ^ a - 1) :=
    ((Commute.pow_self h a).sub_left (Commute.one_left h)).eq
  have hL : ∀ x ∈ LinearMap.ker (h ^ a - 1), h x ∈ LinearMap.ker (h ^ a - 1) := fun x hx => by
    refine LinearMap.mem_ker.2 ((LinearMap.congr_fun hc x).trans ?_)
    change h ((h ^ a - 1) x) = 0
    rw [LinearMap.mem_ker.1 hx, map_zero]
  rcases hirr _ hL with h0 | h0
  · refine LinearMap.ext fun x => ?_
    have : q x ∈ LinearMap.ker (h ^ a - 1) := LinearMap.congr_fun hq x
    rw [h0, Submodule.mem_bot] at this
    exact this
  · exact absurd (sub_eq_zero.1 (LinearMap.ker_eq_top.1 h0)) h1

variable (hN : h ^ 15 = 1) (h5 : ∀ x, x + (h ^ 5) x + (h ^ 10) x = 0)
  (h3 : ∀ x, x + (h ^ 3) x + (h ^ 6) x + (h ^ 9) x + (h ^ 12) x = 0)

include hN h5 h3 in
/-- **Generators**: under the two relations each `x` is a combination of the vectors `h⁵ⁱ⁺³ʲ e`. -/
theorem exists_sum_fifteenExponents
    (hirr : ∀ L : Submodule K V, (∀ x ∈ L, h x ∈ L) → L = ⊥ ∨ L = ⊤) {e : V} (he : e ≠ 0) (x : V) :
    ∃ a : Fin 8 → K, ∑ i, a i • (h ^ fifteenExponents i) e = x := by
  let L := Submodule.span K (Set.range fun i => (h ^ fifteenExponents i) e)
  have hm : ∀ i, (h ^ fifteenExponents i) e ∈ L := fun i => Submodule.subset_span ⟨i, rfl⟩
  have e0 : e ∈ L := hm 0
  have e3 : (h ^ 3) e ∈ L := hm 1
  have e6 : (h ^ 6) e ∈ L := hm 2
  have e9 : (h ^ 9) e ∈ L := hm 3
  have e5 : (h ^ 5) e ∈ L := hm 4
  have e8 : (h ^ 8) e ∈ L := hm 5
  have e11 : (h ^ 11) e ∈ L := hm 6
  have e14 : (h ^ 14) e ∈ L := hm 7
  have a5 : ∀ n, (h ^ n) e + (h ^ (n + 5)) e + (h ^ (n + 10)) e = 0 := fun n => by
    have := h5 ((h ^ n) e)
    simpa only [← mul_apply_eq_comp, ← pow_add, add_comm _ n] using this
  have a3 : ∀ n, (h ^ n) e + (h ^ (n + 3)) e + (h ^ (n + 6)) e + (h ^ (n + 9)) e +
      (h ^ (n + 12)) e = 0 := fun n => by
    have := h3 ((h ^ n) e)
    simpa only [← mul_apply_eq_comp, ← pow_add, add_comm _ n] using this
  have hp : ∀ n, (h ^ (n + 15)) e = (h ^ n) e := fun n => by rw [pow_add, hN, mul_one]
  have e10 : (h ^ 10) e ∈ L := by
    have := a5 0
    rw [show (h ^ 10) e = -(e + (h ^ 5) e) from eq_neg_of_add_eq_zero_right this]
    exact L.neg_mem (L.add_mem e0 e5)
  have e1 : (h ^ 1) e ∈ L := by
    have := a5 6
    rw [hp 1] at this
    rw [eq_neg_of_add_eq_zero_right this]
    exact L.neg_mem (L.add_mem e6 e11)
  have e4 : (h ^ 4) e ∈ L := by
    have := a5 9
    rw [hp 4] at this
    rw [eq_neg_of_add_eq_zero_right this]
    exact L.neg_mem (L.add_mem e9 e14)
  have e12 : (h ^ 12) e ∈ L := by
    have := a3 0
    rw [show (h ^ 12) e = -(e + (h ^ 3) e + (h ^ 6) e + (h ^ 9) e) from
      eq_neg_of_add_eq_zero_right this]
    exact L.neg_mem (L.add_mem (L.add_mem (L.add_mem e0 e3) e6) e9)
  have e7 : (h ^ 7) e ∈ L := by
    have := a5 7
    rw [hp 2] at this
    have h2 := a3 5
    rw [hp 2] at h2
    have h2' : (h ^ 2) e ∈ L := by
      rw [eq_neg_of_add_eq_zero_right h2]
      exact L.neg_mem (L.add_mem (L.add_mem (L.add_mem e5 e8) e11) e14)
    rw [show (h ^ 7) e = -((h ^ 12) e + (h ^ 2) e) from eq_neg_of_add_eq_zero_left
      ((add_assoc _ _ _).symm.trans this)]
    exact L.neg_mem (L.add_mem e12 h2')
  have hL : ∀ y ∈ L, h y ∈ L := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      change (h * h ^ fifteenExponents i) e ∈ L
      rw [← pow_succ']
      fin_cases i
      · exact e1
      · exact e4
      · exact e7
      · exact e10
      · exact e6
      · exact e9
      · exact e12
      · exact (hp 0).symm ▸ e0
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact L.smul_mem c hx
  have ht : L = ⊤ := (hirr L hL).resolve_left fun h0 =>
    he ((Submodule.mem_bot K).1 (h0 ▸ e0))
  exact Submodule.mem_span_range_iff_exists_fun K |>.1 (ht ▸ Submodule.mem_top : x ∈ L)

end

section Form

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

/-- The integral form of the matrix of `g`, as a function of the difference of two exponents. -/
def fifteenEntry (n : ℕ) : ℤ := ![2, 0, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, -1, 0, 0] (Fin.ofNat 15 n)

/-- The matrix `fifteenEntry (mⱼ - mᵢ)` for the exponents `m₀, …, m₇`. -/
theorem fifteenEntry_matrix : ∀ i j : Fin 8,
    fifteenEntry (fifteenExponents j + 14 * fifteenExponents i) =
      (![![2, -1, 0, 0, -1, 1, 0, 0], ![-1, 2, -1, 0, 0, -1, 1, 0], ![0, -1, 2, -1, 0, 0, -1, 1],
        ![0, 0, -1, 2, 0, 0, 0, -1], ![-1, 0, 0, 0, 2, -1, 0, 0], ![1, -1, 0, 0, -1, 2, -1, 0],
        ![0, 1, -1, 0, 0, -1, 2, -1], ![0, 0, 1, -1, 0, 0, -1, 2]] :
          Fin 8 → Fin 8 → ℤ) i j := by
  decide +kernel

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The form of the matrix as a sum of squares.** -/
theorem sum_fifteenEntry [CharZero K] (a : Fin 8 → K) :
    ∑ i, ∑ j, a i * a j * (fifteenEntry (fifteenExponents j + 14 * fifteenExponents i) : K) =
      2 * (a 0 - a 1 / 2 - a 4 / 2 + a 5 / 2) ^ 2 +
        3 / 2 * (a 1 - 2 / 3 * a 2 - a 4 / 3 - a 5 / 3 + 2 / 3 * a 6) ^ 2 +
        4 / 3 * (a 2 - 3 / 4 * a 3 - a 4 / 4 - a 5 / 4 - a 6 / 4 + 3 / 4 * a 7) ^ 2 +
        5 / 4 * (a 3 - a 4 / 5 - a 5 / 5 - a 6 / 5 - a 7 / 5) ^ 2 +
        6 / 5 * (a 4 - 2 / 3 * a 5 + a 6 / 6 + a 7 / 6) ^ 2 +
        2 / 3 * (a 5 - a 6 + a 7 / 2) ^ 2 + 1 / 2 * (a 6 - a 7) ^ 2 + 1 / 2 * a 7 ^ 2 := by
  simp only [fifteenEntry_matrix, Fin.sum_univ_eight, Matrix.cons_val, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Int.cast_ofNat]
  field_simp
  ring

/-- **The matrix with the entries `fifteenEntry` is positive definite.** -/
theorem fifteenEntry_pos {a : Fin 8 → K} (ha : a ≠ 0) :
    0 < ∑ i, ∑ j, a i * a j *
      (fifteenEntry (fifteenExponents j + 14 * fifteenExponents i) : K) := by
  rw [sum_fifteenEntry]
  by_contra! hle
  have s0 := sq_nonneg (a 0 - a 1 / 2 - a 4 / 2 + a 5 / 2)
  have s1 := sq_nonneg (a 1 - 2 / 3 * a 2 - a 4 / 3 - a 5 / 3 + 2 / 3 * a 6)
  have s2 := sq_nonneg (a 2 - 3 / 4 * a 3 - a 4 / 4 - a 5 / 4 - a 6 / 4 + 3 / 4 * a 7)
  have s3 := sq_nonneg (a 3 - a 4 / 5 - a 5 / 5 - a 6 / 5 - a 7 / 5)
  have s4 := sq_nonneg (a 4 - 2 / 3 * a 5 + a 6 / 6 + a 7 / 6)
  have s5 := sq_nonneg (a 5 - a 6 + a 7 / 2)
  have s6 := sq_nonneg (a 6 - a 7)
  have s7 := sq_nonneg (a 7)
  generalize hy0 : a 0 - a 1 / 2 - a 4 / 2 + a 5 / 2 = y0 at *
  generalize hy1 : a 1 - 2 / 3 * a 2 - a 4 / 3 - a 5 / 3 + 2 / 3 * a 6 = y1 at *
  generalize hy2 : a 2 - 3 / 4 * a 3 - a 4 / 4 - a 5 / 4 - a 6 / 4 + 3 / 4 * a 7 = y2 at *
  generalize hy3 : a 3 - a 4 / 5 - a 5 / 5 - a 6 / 5 - a 7 / 5 = y3 at *
  generalize hy4 : a 4 - 2 / 3 * a 5 + a 6 / 6 + a 7 / 6 = y4 at *
  generalize hy5 : a 5 - a 6 + a 7 / 2 = y5 at *
  generalize hy6 : a 6 - a 7 = y6 at *
  have hz : ∀ x : K, x ^ 2 ≤ 0 → x = 0 := fun x hx =>
    (pow_eq_zero_iff two_ne_zero).1 (hx.antisymm (sq_nonneg x))
  have z7 := hz (a 7) (by linarith)
  have z6 := hz y6 (by linarith)
  have z5 := hz y5 (by linarith)
  have z4 := hz y4 (by linarith)
  have z3 := hz y3 (by linarith)
  have z2 := hz y2 (by linarith)
  have z1 := hz y1 (by linarith)
  have z0 := hz y0 (by linarith)
  subst z0 z1 z2 z3 z4 z5 z6
  have x6 : a 6 = 0 := by linarith
  have x5 : a 5 = 0 := by linarith
  have x4 : a 4 = 0 := by linarith
  have x3 : a 3 = 0 := by linarith
  have x2 : a 2 = 0 := by linarith
  have x1 : a 1 = 0 := by linarith
  have x0 : a 0 = 0 := by linarith
  exact ha (funext fun i => by fin_cases i <;> assumption)

/-- **Definite forms**: let `h¹⁵ = 1`, let `h` have no invariant subspaces, `dim V = 8`, and let `g`
be a symmetric bilinear form with `g(hx, hy) = g(x, y)`, `g ≠ 0`. If `g(e, hᵏ e) = 0` for
`k = 1, 2, 4` and a vector `e ≠ 0`, then `g(x, x)` has the same sign for all `x ≠ 0`. -/
theorem exists_pos_of_order_fifteen {h : V →ₗ[K] V} (hN : h ^ 15 = 1) (hd : finrank K V = 8)
    (hirr : ∀ L : Submodule K V, (∀ x ∈ L, h x ∈ L) → L = ⊥ ∨ L = ⊤) {g : V →ₗ[K] V →ₗ[K] K}
    (hs : ∀ x y, g x y = g y x) (hh : ∀ x y, g (h x) (h y) = g x y) (hg : g ≠ 0) {e : V}
    (he : e ≠ 0) (h1 : g e ((h ^ 1) e) = 0) (h2 : g e ((h ^ 2) e) = 0)
    (h4 : g e ((h ^ 4) e) = 0) : ∃ c : K, c ≠ 0 ∧ ∀ x ≠ 0, 0 < c * g x x := by
  have h5' : 1 + h ^ 5 + h ^ 10 = 0 :=
    eq_zero_of_irreducible hirr (a := 5)
      (pow_ne_one_of_irreducible hirr he (by norm_num) (by omega)) (by
      rw [show (h ^ 5 - 1) * (1 + h ^ 5 + h ^ 10) = h ^ 15 - 1 by noncomm_ring, hN, sub_self])
  have h3' : 1 + h ^ 3 + h ^ 6 + h ^ 9 + h ^ 12 = 0 :=
    eq_zero_of_irreducible hirr (a := 3)
      (pow_ne_one_of_irreducible hirr he (by norm_num) (by omega)) (by
      rw [show (h ^ 3 - 1) * (1 + h ^ 3 + h ^ 6 + h ^ 9 + h ^ 12) = h ^ 15 - 1 by noncomm_ring,
        hN, sub_self])
  have h5 : ∀ x, x + (h ^ 5) x + (h ^ 10) x = 0 := LinearMap.congr_fun h5'
  have h3 : ∀ x, x + (h ^ 3) x + (h ^ 6) x + (h ^ 9) x + (h ^ 12) x = 0 := LinearMap.congr_fun h3'
  let c : ℕ → K := fun n => g e ((h ^ n) e)
  have hp : ∀ n, (h ^ (n + 15)) e = (h ^ n) e := fun n => by rw [pow_add, hN, mul_one]
  have hc : ∀ n, c (n + 15) = c n := fun n => congrArg (g e) (hp n)
  have hi : ∀ i x y, g ((h ^ i) x) ((h ^ i) y) = g x y := fun i => by
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih => intro x y; rw [pow_succ']; exact (hh _ _).trans (ih x y)
  have hij : ∀ i j, g ((h ^ i) e) ((h ^ j) e) = c (j + 14 * i) := fun i j => by
    refine Eq.trans ?_ (hi i _ _)
    have : (h ^ i) ((h ^ (j + 14 * i)) e) = (h ^ j) e := by
      rw [← mul_apply_eq_comp, ← pow_add, show i + (j + 14 * i) = j + 15 * i by ring, pow_add,
        pow_mul, hN, one_pow, mul_one]
    rw [this]
  have hev : ∀ n, c (14 * n) = c n := fun n => by
    have := hij n 0
    rw [zero_add] at this
    exact this.symm.trans (hs _ _)
  have q5 : ∀ n, c n + c (n + 5) + c (n + 10) = 0 := fun n => by
    have := congrArg (g e) (h5 ((h ^ n) e))
    simpa only [map_add, map_zero, ← mul_apply_eq_comp, ← pow_add, add_comm _ n] using this
  have q3 : ∀ n, c n + c (n + 3) + c (n + 6) + c (n + 9) + c (n + 12) = 0 := fun n => by
    have := congrArg (g e) (h3 ((h ^ n) e))
    simpa only [map_add, map_zero, ← mul_apply_eq_comp, ← pow_add, add_comm _ n] using this
  have hr : ∀ n q, c (n + 15 * q) = c n := fun n q => by
    induction q with
    | zero => rfl
    | succ q ih => exact (hc (n + 15 * q)).trans ih
  have e14 : c 14 = 0 := (hev 1).trans h1
  have e13 : c 13 = 0 := ((hr 13 1).symm.trans (hev 2)).trans h2
  have e11 : c 11 = 0 := ((hr 11 3).symm.trans (hev 4)).trans h4
  have e12 : c 12 = c 3 := (hr 12 2).symm.trans (hev 3)
  have e10 : c 10 = c 5 := (hr 10 4).symm.trans (hev 5)
  have e9 : c 9 = c 6 := (hr 9 5).symm.trans (hev 6)
  have e8 : c 8 = c 7 := (hr 8 6).symm.trans (hev 7)
  have a0 : c 0 + c 5 + c 10 = 0 := q5 0
  have a1 : c 1 + c 6 + c 11 = 0 := q5 1
  have a2 : c 2 + c 7 + c 12 = 0 := q5 2
  have b0 : c 0 + c 3 + c 6 + c 9 + c 12 = 0 := q3 0
  have z1 : c 1 = 0 := h1
  have z2 : c 2 = 0 := h2
  have z4 : c 4 = 0 := h4
  have hcv : ∀ i < 15, c i = c 0 / 2 * (fifteenEntry i : K) := fun i hi => by
    interval_cases i <;> simp only [fifteenEntry, Fin.ofNat] <;> norm_num <;> linarith
  have hce : ∀ n, c n = c 0 / 2 * (fifteenEntry n : K) := fun n => by
    have h' : fifteenEntry n = fifteenEntry (n % 15) := by
      simp only [fifteenEntry, Fin.ofNat, Nat.mod_mod]
    rw [h', ← hcv _ (Nat.mod_lt n (by norm_num)), ← hr (n % 15) (n / 15), Nat.mod_add_div]
  have hgx : ∀ a : Fin 8 → K, g (∑ i, a i • (h ^ fifteenExponents i) e)
      (∑ i, a i • (h ^ fifteenExponents i) e) = c 0 / 2 * ∑ i, ∑ j, a i * a j *
        (fifteenEntry (fifteenExponents j + 14 * fifteenExponents i) : K) := fun a => by
    rw [LinearMap.map_sum₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul₂, map_smul, hij, hce, smul_eq_mul, smul_eq_mul]
    ring
  have hgen := exists_sum_fifteenExponents hN h5 h3 hirr he
  have h0 : c 0 ≠ 0 := fun h0 => hg (by
    have hz : ∀ x, g x x = 0 := fun x => by
      obtain ⟨a, rfl⟩ := hgen x
      rw [hgx, h0, zero_div, zero_mul]
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have := hz (x + y)
    rw [LinearMap.map_add₂, map_add, map_add, hz, hz, hs y x, zero_add, add_zero] at this
    change g x y = 0
    linarith)
  refine ⟨c 0, h0, fun x hx => ?_⟩
  obtain ⟨a, rfl⟩ := hgen x
  have ha : a ≠ 0 := fun ha => hx (by simp [ha])
  rw [hgx, ← mul_assoc, show c 0 * (c 0 / 2) = c 0 ^ 2 / 2 by ring]
  exact mul_pos (div_pos ((sq_nonneg _).lt_of_ne' (pow_ne_zero 2 h0)) two_pos) (fifteenEntry_pos ha)

end Form

end TopComb
