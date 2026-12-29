module

public import TopComb.Incidences.KSets
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A perturbation of the integer lattice

The points of the integer lattice are moved in the direction of one vector `w` by small amounts
`H z` that are defined by the binary digits of the coordinates: the parities of the coordinates give
the largest contribution, the parities of the halves one that is smaller by the factor `ε`, and so
on. On the points `z₀ + t v` of a line in the lattice, where `v` has coprime coordinates, `H` is a
function of `t` whose values for even and for odd `t` are far apart, compared with the differences
of the values for even `t` and for odd `t`, which are functions of `t / 2` of the same kind.
Therefore no three points of the line stay on a line, and the graph of the function contains no cup
and no cap with more than about `2 log₂ ℓ` points with parameters in an interval of length `ℓ`.

## Main definitions and results

* `TopComb.ConvexPosition.IsDyadicPerturbation`: the functions of the kind described above.
* `TopComb.ConvexPosition.IsDyadicPerturbation.card_le`: cups in their graphs are small.
* `TopComb.ConvexPosition.latticeHeight`, `TopComb.ConvexPosition.latticePoint`: the perturbation.
* `TopComb.ConvexPosition.signedArea_latticePoint_ne_zero`: no three points lie on a line.
* `TopComb.ConvexPosition.abs_signedArea_latticePoint_sub_lt`: the orientation of three points that
  do not lie on a line in the lattice does not change.

## References

* P. Valtr, *Convex independent sets and 7-holes in restricted planar point sets*, Discrete Comput.
  Geom. 7 (1992), 135–152.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Functions defined by binary digits -/

/-- **Dyadic perturbations** with `K` levels: the constant functions for `K = 0`, and for `K + 1`
the functions whose values at `2 t + s` with `s = 0, 1` are `ε (c s + g s t)`, where `c 0` and `c 1`
differ by at least `1` and `g s` is a dyadic perturbation with `K` levels and values between `-4 ε`
and `4 ε`. -/
def IsDyadicPerturbation (ε : ℝ) : ℕ → (ℤ → ℝ) → Prop
  | 0, f => ∀ s t, f s = f t
  | K + 1, f => ∃ (c : ℤ → ℝ) (g : ℤ → ℤ → ℝ), 1 ≤ |c 0 - c 1| ∧ (∀ s t, |g s t| ≤ 4 * ε) ∧
      (∀ s, IsDyadicPerturbation ε K (g s)) ∧ ∀ t, f t = ε * (c (t % 2) + g (t % 2) (t / 2))

namespace IsDyadicPerturbation

variable {ε : ℝ} {K : ℕ} {f : ℤ → ℝ}

theorem neg (h : IsDyadicPerturbation ε K f) : IsDyadicPerturbation ε K fun t => -f t := by
  induction K generalizing f with
  | zero => exact fun s t => congrArg _ (h s t)
  | succ K ih =>
    obtain ⟨c, g, hc, hg, hgK, hf⟩ := h
    refine ⟨fun s => -c s, fun s t => -g s t, ?_, fun s t => by rw [abs_neg]; exact hg s t,
      fun s => ih (hgK s), fun t => ?_⟩
    · rwa [neg_sub_neg, abs_sub_comm]
    · dsimp only
      rw [hf]
      ring

/-- No three points of the graph with parameters in an interval of length less than `2 ^ K` lie on a
line. -/
theorem turn_ne_zero (h : IsDyadicPerturbation ε K f) (hε : 0 < ε) (hε' : ε ≤ 1 / 32) {x y z : ℤ}
    (hxy : x < y) (hyz : y < z) (hK : z - x < 2 ^ K) (hεz : 8 * ε * (z - x) ≤ 1 / 2) :
    (f y - f x) * (z - y) ≠ (f z - f y) * (y - x) := by
  induction K generalizing f x y z with
  | zero =>
    rw [pow_zero] at hK
    omega
  | succ K ih =>
    obtain ⟨c, g, hc, hg, hgK, hf⟩ := h
    have hxy' : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
    have hyz' : (y : ℝ) + 1 ≤ z := by exact_mod_cast hyz
    have hg1 (s t : ℤ) : g s t ≤ 1 / 8 ∧ -(1 / 8) ≤ g s t ∧ g s t ≤ 4 * ε ∧ -(4 * ε) ≤ g s t := by
      have h1 := abs_le.1 (hg s t)
      refine ⟨?_, ?_, h1.2, h1.1⟩ <;> linarith
    -- the difference of the values for different parities
    have hfar (s t : ℤ) (hst : s % 2 ≠ t % 2) :
        (c (s % 2) < c (t % 2) ∧ 3 / 4 * ε ≤ f t - f s) ∨
          (c (t % 2) < c (s % 2) ∧ 3 / 4 * ε ≤ f s - f t) := by
      have h1 := hg1 (s % 2) (s / 2)
      have h2 := hg1 (t % 2) (t / 2)
      have h3 : 1 ≤ |c (s % 2) - c (t % 2)| := by
        rcases Int.emod_two_eq_zero_or_one s with h3 | h3 <;>
          rcases Int.emod_two_eq_zero_or_one t with h4 | h4
        · exact absurd (h3.trans h4.symm) hst
        · rwa [h3, h4]
        · rwa [h3, h4, abs_sub_comm]
        · exact absurd (h3.trans h4.symm) hst
      rw [hf s, hf t]
      rcases le_abs.1 h3 with h3 | h3
      · right
        exact ⟨by linarith, by nlinarith⟩
      · left
        exact ⟨by linarith, by nlinarith⟩
    have hnear (s t : ℤ) (hst : s % 2 = t % 2) : |f s - f t| ≤ 8 * ε ^ 2 := by
      have h1 := hg1 (s % 2) (s / 2)
      have h2 := hg1 (t % 2) (t / 2)
      rw [hf s, hf t, ← hst] at *
      rw [abs_le]
      constructor <;> nlinarith
    have hzx : 8 * ε ^ 2 * (z - x) ≤ ε / 2 := by nlinarith
    by_cases h1 : x % 2 = y % 2
    · by_cases h2 : y % 2 = z % 2
      · -- the same parity
        have h3 := ih (hgK (x % 2)) (x := x / 2) (y := y / 2) (z := z / 2) (by omega) (by omega)
          (by rw [pow_succ] at hK; omega) (by
            have h4 : (((z / 2 : ℤ) : ℝ) - (x / 2 : ℤ)) * 2 = z - x := by
              exact_mod_cast (by omega : (z / 2 - x / 2) * 2 = z - x)
            nlinarith)
        have hx : (x : ℝ) = 2 * (x / 2 : ℤ) + (x % 2 : ℤ) := by
          exact_mod_cast (by omega : x = 2 * (x / 2) + x % 2)
        have hy : (y : ℝ) = 2 * (y / 2 : ℤ) + (x % 2 : ℤ) := by
          exact_mod_cast (by omega : y = 2 * (y / 2) + x % 2)
        have hz : (z : ℝ) = 2 * (z / 2 : ℤ) + (x % 2 : ℤ) := by
          exact_mod_cast (by omega : z = 2 * (z / 2) + x % 2)
        rw [hf x, hf y, hf z, ← h2, ← h1, hx, hy, hz]
        intro h4
        refine h3 (mul_left_cancel₀ (mul_ne_zero two_ne_zero hε.ne') ?_)
        linear_combination h4
      · have h3 := abs_le.1 (hnear y x h1.symm)
        rcases hfar y z h2 with ⟨-, h4⟩ | ⟨-, h4⟩ <;> intro h5 <;> nlinarith
    · by_cases h2 : y % 2 = z % 2
      · have h3 := abs_le.1 (hnear z y h2.symm)
        rcases hfar x y h1 with ⟨-, h4⟩ | ⟨-, h4⟩ <;> intro h5 <;> nlinarith
      · have h3 : x % 2 = z % 2 := by omega
        rcases hfar x y h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
          rcases hfar y z h2 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h3] at h4 <;> intro h8 <;> nlinarith

/-- **Cups are small.** A set of parameters in an interval of length less than `2 ^ j` such that the
points of the graph form a cup has at most `2 j + 2` elements. -/
theorem card_le (h : IsDyadicPerturbation ε K f) (hε : 0 < ε) (hε' : ε ≤ 1 / 32) {S : Finset ℤ}
    {j : ℕ} (hj : ∀ x ∈ S, ∀ y ∈ S, y - x < 2 ^ j)
    (hεS : ∀ x ∈ S, ∀ y ∈ S, 8 * ε * ((y : ℝ) - x) ≤ 1 / 2)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      (f y - f x) * (z - y) < (f z - f y) * (y - x)) : #S ≤ 2 * j + 2 := by
  induction K generalizing f S j with
  | zero =>
    by_contra! hc
    obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (by omega : 3 ≤ #S)
    let e := T.orderEmbOfFin hT
    have he (i : Fin 3) : e i ∈ S := hTS (orderEmbOfFin_mem T hT i)
    have h1 := hS _ (he 0) _ (he 1) _ (he 2) (e.strictMono (by decide)) (e.strictMono (by decide))
    rw [h (e 1) (e 0), h (e 2) (e 0)] at h1
    simp at h1
  | succ K ih =>
    obtain ⟨c, g, hc, hg, hgK, hf⟩ := h
    obtain _ | j := j
    · refine (card_le_one.2 fun x hx y hy => ?_).trans (by omega)
      have h1 := hj x hx y hy
      have h2 := hj y hy x hx
      rw [pow_zero] at h1 h2
      omega
    have hg1 (s t : ℤ) : g s t ≤ 1 / 8 ∧ -(1 / 8) ≤ g s t ∧ g s t ≤ 4 * ε ∧ -(4 * ε) ≤ g s t := by
      have h1 := abs_le.1 (hg s t)
      refine ⟨?_, ?_, h1.2, h1.1⟩ <;> linarith
    -- the elements of one parity
    have hpar (s : ℤ) : #{t ∈ S | t % 2 = s} ≤ 2 * j + 2 := by
      have hinj : Set.InjOn (fun t : ℤ => t / 2) ({t ∈ S | t % 2 = s} : Finset ℤ) := by
        intro x hx y hy hxy
        have hx := (mem_filter.1 (mem_coe.1 hx)).2
        have hy := (mem_filter.1 (mem_coe.1 hy)).2
        dsimp only at hxy
        omega
      rw [← card_image_of_injOn hinj]
      have hcast {x : ℤ} (hx : x % 2 = s) : (x : ℝ) = 2 * (x / 2 : ℤ) + s := by
        exact_mod_cast (by omega : x = 2 * (x / 2) + s)
      refine ih (hgK s) ?_ ?_ ?_
      · simp only [mem_image, mem_filter, forall_exists_index, and_imp]
        rintro _ x hx hxs rfl _ y hy hys rfl
        have h1 := hj x hx y hy
        rw [pow_succ] at h1
        omega
      · simp only [mem_image, mem_filter, forall_exists_index, and_imp]
        rintro _ x hx hxs rfl _ y hy hys rfl
        have h1 := hεS x hx y hy
        rw [hcast hxs, hcast hys] at h1
        linarith
      · simp only [mem_image, mem_filter, forall_exists_index, and_imp]
        rintro _ x hx hxs rfl _ y hy hys rfl _ z hz hzs rfl hxy hyz
        have h1 := hS x hx y hy z hz (by omega) (by omega)
        rw [hf x, hf y, hf z, hxs, hys, hzs, hcast hxs, hcast hys, hcast hzs] at h1
        refine lt_of_mul_lt_mul_left (a := 2 * ε) ?_ (by positivity)
        linarith
    -- the elements of the parity with the larger values, if there is one with the smaller values
    have hhigh (l s : ℤ) (hls : c l + 1 ≤ c s) (p : ℤ) (hp : p ∈ S) (hpl : p % 2 = l) :
        #{t ∈ S | t % 2 = s} ≤ 2 := by
      have hps : l ≠ s := by
        rintro rfl
        linarith
      have hfar (t : ℤ) (ht : t % 2 = s) : 3 / 4 * ε ≤ f t - f p := by
        have h1 := hg1 (t % 2) (t / 2)
        have h2 := hg1 (p % 2) (p / 2)
        rw [hf t, hf p, ht, hpl] at *
        nlinarith
      have hnear (x y : ℤ) (hx : x % 2 = s) (hy : y % 2 = s) : f x - f y ≤ 8 * ε ^ 2 := by
        have h1 := hg1 (x % 2) (x / 2)
        have h2 := hg1 (y % 2) (y / 2)
        rw [hf x, hf y, hx, hy] at *
        nlinarith
      have hright : ∀ x ∈ S, ∀ y ∈ S, x % 2 = s → y % 2 = s → p < x → x < y → False := by
        intro x hx y hy hxs hys hpx hxy
        have h1 := hS p hp x hx y hy hpx hxy
        have h2 := hfar x hxs
        have h3 := hnear y x hys hxs
        have h4 := hεS p hp x hx
        have h5 : (p : ℝ) + 1 ≤ x := by exact_mod_cast hpx
        have h6 : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
        nlinarith
      have hleft : ∀ x ∈ S, ∀ y ∈ S, x % 2 = s → y % 2 = s → y < p → x < y → False := by
        intro x hx y hy hxs hys hyp hxy
        have h1 := hS x hx y hy p hp hxy hyp
        have h2 := hfar y hys
        have h3 := hnear x y hxs hys
        have h4 := hεS y hy p hp
        have h5 : (y : ℝ) + 1 ≤ p := by exact_mod_cast hyp
        have h6 : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
        nlinarith
      have h1 : #{t ∈ {t ∈ S | t % 2 = s} | p < t} ≤ 1 := by
        refine card_le_one.2 fun x hx y hy => ?_
        simp only [mem_filter] at hx hy
        rcases lt_trichotomy x y with h1 | h1 | h1
        · exact (hright x hx.1.1 y hy.1.1 hx.1.2 hy.1.2 hx.2 h1).elim
        · exact h1
        · exact (hright y hy.1.1 x hx.1.1 hy.1.2 hx.1.2 hy.2 h1).elim
      have h2 : #{t ∈ {t ∈ S | t % 2 = s} | ¬ p < t} ≤ 1 := by
        refine card_le_one.2 fun x hx y hy => ?_
        simp only [mem_filter] at hx hy
        have h3 : x ≠ p := fun h => hps (by rw [← hpl, ← hx.1.2, h])
        have h4 : y ≠ p := fun h => hps (by rw [← hpl, ← hy.1.2, h])
        rcases lt_trichotomy x y with h1 | h1 | h1
        · exact (hleft x hx.1.1 y hy.1.1 hx.1.2 hy.1.2 (by omega) h1).elim
        · exact h1
        · exact (hleft y hy.1.1 x hx.1.1 hy.1.2 hx.1.2 (by omega) h1).elim
      rw [← card_filter_add_card_filter_not (p := fun t => p < t)]
      omega
    have hsum : #S = #{t ∈ S | t % 2 = 0} + #{t ∈ S | t % 2 = 1} := by
      rw [← card_filter_add_card_filter_not (s := S) (p := fun t => t % 2 = 0)]
      congr 2
      refine filter_congr fun t _ => ?_
      omega
    have hempty (s : ℤ) (h : ¬ ∃ p ∈ S, p % 2 = s) : #{t ∈ S | t % 2 = s} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t ht hts => h ⟨t, ht, hts⟩
    have h0 := hpar 0
    have h1 := hpar 1
    rcases le_abs.1 hc with hc | hc
    · by_cases h2 : ∃ p ∈ S, p % 2 = 1
      · obtain ⟨p, hp, hp1⟩ := h2
        have := hhigh 1 0 (by linarith) p hp hp1
        omega
      · have := hempty 1 h2
        omega
    · by_cases h2 : ∃ p ∈ S, p % 2 = 0
      · obtain ⟨p, hp, hp1⟩ := h2
        have := hhigh 0 1 (by linarith) p hp hp1
        omega
      · have := hempty 0 h2
        omega

end IsDyadicPerturbation

/-! ### The perturbation of the lattice -/

/-- The amount by which the lattice point `z` is moved, with `K` binary digits. -/
def latticeHeight (ε : ℝ) : ℕ → ℤ × ℤ → ℝ
  | 0, _ => 0
  | K + 1, z => ε * (((z.1 % 2 : ℤ) : ℝ) + 2 * ((z.2 % 2 : ℤ) : ℝ) +
      latticeHeight ε K (z.1 / 2, z.2 / 2))

/-- The perturbed lattice point `z + H z • (1, √2)`. -/
def latticePoint (ε : ℝ) (K : ℕ) (z : ℤ × ℤ) : ℝ² :=
  !₂[z.1 + latticeHeight ε K z, z.2 + √2 * latticeHeight ε K z]

/-- The determinant of two lattice vectors. -/
def latticeDet (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

variable {ε : ℝ}

theorem latticeHeight_mem (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 32) (K : ℕ) (z : ℤ × ℤ) :
    0 ≤ latticeHeight ε K z ∧ latticeHeight ε K z ≤ 4 * ε := by
  induction K generalizing z with
  | zero => exact ⟨le_rfl, by simp only [latticeHeight]; linarith⟩
  | succ K ih =>
    obtain ⟨h1, h2⟩ := ih (z.1 / 2, z.2 / 2)
    have h3 : (0 : ℝ) ≤ (z.1 % 2 : ℤ) ∧ ((z.1 % 2 : ℤ) : ℝ) ≤ 1 :=
      ⟨by exact_mod_cast (by omega : 0 ≤ z.1 % 2), by exact_mod_cast (by omega : z.1 % 2 ≤ 1)⟩
    have h4 : (0 : ℝ) ≤ (z.2 % 2 : ℤ) ∧ ((z.2 % 2 : ℤ) : ℝ) ≤ 1 :=
      ⟨by exact_mod_cast (by omega : 0 ≤ z.2 % 2), by exact_mod_cast (by omega : z.2 % 2 ≤ 1)⟩
    simp only [latticeHeight]
    constructor
    · exact mul_nonneg hε (by linarith)
    · nlinarith

/-- On a line in the lattice the perturbation is a dyadic perturbation. -/
theorem isDyadicPerturbation_latticeHeight (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 32) (K : ℕ) (z v : ℤ × ℤ)
    (hv : IsCoprime v.1 v.2) :
    IsDyadicPerturbation ε K fun t => latticeHeight ε K (z.1 + t * v.1, z.2 + t * v.2) := by
  induction K generalizing z with
  | zero => exact fun _ _ => rfl
  | succ K ih =>
    refine ⟨fun s => (((z.1 + s * v.1) % 2 : ℤ) : ℝ) + 2 * (((z.2 + s * v.2) % 2 : ℤ) : ℝ),
      fun s t => latticeHeight ε K ((z.1 + s * v.1) / 2 + t * v.1, (z.2 + s * v.2) / 2 + t * v.2),
      ?_, fun s t => ?_, fun s => ih ((z.1 + s * v.1) / 2, (z.2 + s * v.2) / 2), fun t => ?_⟩
    · -- the coordinates of `v` are not both even
      have h1 : v.1 % 2 ≠ 0 ∨ v.2 % 2 ≠ 0 := by
        by_contra! h
        obtain ⟨a, b, hab⟩ := hv
        obtain ⟨x, hx⟩ := Int.dvd_of_emod_eq_zero h.1
        obtain ⟨y, hy⟩ := Int.dvd_of_emod_eq_zero h.2
        have h2 : 2 * (a * x + b * y) = 1 := by
          rw [← hab, hx, hy]
          ring
        omega
      simp only [zero_mul, add_zero, one_mul]
      have h2 : 1 ≤ |z.1 % 2 + 2 * (z.2 % 2) - ((z.1 + v.1) % 2 + 2 * ((z.2 + v.2) % 2))| :=
        Int.one_le_abs (by omega)
      exact_mod_cast h2
    · obtain ⟨h1, h2⟩ := latticeHeight_mem hε hε' K
        ((z.1 + s * v.1) / 2 + t * v.1, (z.2 + s * v.2) / 2 + t * v.2)
      rwa [abs_of_nonneg h1]
    · simp only [latticeHeight]
      have h1 (a b : ℤ) : (a + t * b) % 2 = (a + t % 2 * b) % 2 ∧
          (a + t * b) / 2 = (a + t % 2 * b) / 2 + t / 2 * b := by
        have h2 : a + t * b = a + t % 2 * b + 2 * (t / 2 * b) := by
          conv_lhs => rw [← Int.emod_add_mul_ediv t 2]
          ring
        rw [h2]
        omega
      rw [(h1 z.1 v.1).1, (h1 z.2 v.2).1, (h1 z.1 v.1).2, (h1 z.2 v.2).2]

/-- The orientation of three points on a line in the lattice. -/
theorem signedArea_latticePoint_line (K : ℕ) (z v : ℤ × ℤ) (r s t : ℤ) :
    signedArea (latticePoint ε K (z.1 + r * v.1, z.2 + r * v.2))
      (latticePoint ε K (z.1 + s * v.1, z.2 + s * v.2))
      (latticePoint ε K (z.1 + t * v.1, z.2 + t * v.2)) =
    (v.1 * √2 - v.2) *
      ((latticeHeight ε K (z.1 + t * v.1, z.2 + t * v.2) -
          latticeHeight ε K (z.1 + s * v.1, z.2 + s * v.2)) * (s - r) -
        (latticeHeight ε K (z.1 + s * v.1, z.2 + s * v.2) -
          latticeHeight ε K (z.1 + r * v.1, z.2 + r * v.2)) * (t - s)) := by
  simp only [signedArea, latticePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- The number `v₁ √2 - v₂` does not vanish. -/
theorem mul_sqrt_two_sub_ne_zero {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) :
    (v.1 : ℝ) * √2 - v.2 ≠ 0 := by
  intro h
  by_cases h1 : v.1 = 0
  · rw [h1, Int.cast_zero, zero_mul, zero_sub, neg_eq_zero, Int.cast_eq_zero] at h
    rw [h1, h] at hv
    exact not_isCoprime_zero_zero hv
  · refine irrational_sqrt_two ⟨(v.2 : ℚ) / v.1, ?_⟩
    have h2 : (v.1 : ℝ) ≠ 0 := by exact_mod_cast h1
    push_cast
    rw [div_eq_iff h2]
    linarith

/-- A lattice vector that is parallel to a vector with coprime coordinates is a multiple of it. -/
theorem exists_eq_mul_of_latticeDet_eq_zero {u v : ℤ × ℤ} (hv : IsCoprime v.1 v.2)
    (h : latticeDet v u = 0) : ∃ t : ℤ, u.1 = t * v.1 ∧ u.2 = t * v.2 := by
  obtain ⟨a, b, hab⟩ := hv
  unfold latticeDet at h
  refine ⟨a * u.1 + b * u.2, ?_, ?_⟩
  · linear_combination (-u.1) * hab - b * h
  · linear_combination (-u.2) * hab + a * h

/-- Every lattice vector other than `0` is a positive multiple of a vector with coprime
coordinates. -/
theorem exists_isCoprime_mul {u : ℤ × ℤ} (hu : u ≠ 0) :
    ∃ (v : ℤ × ℤ) (t : ℕ), IsCoprime v.1 v.2 ∧ 0 < t ∧ u.1 = t * v.1 ∧ u.2 = t * v.2 := by
  obtain ⟨g, a, b, hg, hab, h1, h2⟩ := Int.exists_gcd_one' (m := u.1) (n := u.2)
    (Nat.pos_of_ne_zero fun h => hu (Prod.ext_iff.2 (Int.gcd_eq_zero_iff.1 h)))
  exact ⟨(a, b), g, Int.isCoprime_iff_gcd_eq_one.2 hab, hg, by rw [h1]; ring, by rw [h2]; ring⟩

/-- The parameters of two points of a square on a line in the lattice differ by less than its side.
-/
theorem sub_lt_of_mem_square {m : ℕ} {x v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) {a b : ℤ}
    (ha : (x.1 + a * v.1, x.2 + a * v.2) ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m)
    (hb : (x.1 + b * v.1, x.2 + b * v.2) ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m) : b - a < m := by
  simp only [mem_product, mem_Ico] at ha hb
  have hv0 : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! h
    rw [h.1, h.2] at hv
    exact not_isCoprime_zero_zero hv
  have h3 (w : ℤ) (hw : w ≠ 0) (h4 : |(b - a) * w| < m) : b - a < m := by
    rw [abs_mul] at h4
    have h5 := Int.one_le_abs hw
    have h6 := le_abs_self (b - a)
    nlinarith [abs_nonneg (b - a)]
  rcases hv0 with h4 | h4
  · refine h3 _ h4 (abs_lt.2 ⟨?_, ?_⟩) <;> linarith
  · refine h3 _ h4 (abs_lt.2 ⟨?_, ?_⟩) <;> linarith

/-- **The orientation of three points** changes by less than `1`, if the points lie in a square. -/
theorem abs_signedArea_latticePoint_sub_lt {m : ℕ} (hm : 1 ≤ m) (hε : 0 ≤ ε)
    (hεm : ε * (1000 * m) ≤ 1) (K : ℕ) {x y z : ℤ × ℤ} (hx : x ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m)
    (hy : y ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m) (hz : z ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m) :
    |signedArea (latticePoint ε K x) (latticePoint ε K y) (latticePoint ε K z) -
      latticeDet (y - x) (z - x)| < 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε1 : ε ≤ 1 / 1000 := by nlinarith
  have hdiff (a b : ℤ) (ha : a ∈ Ico (0 : ℤ) m) (hb : b ∈ Ico (0 : ℤ) m) :
      |((b - a : ℤ) : ℝ)| ≤ m := by
    rw [mem_Ico] at ha hb
    exact_mod_cast (abs_le.2 ⟨by omega, by omega⟩ : |b - a| ≤ (m : ℤ))
  rw [mem_product] at hx hy hz
  have hH (u w : ℤ × ℤ) : |latticeHeight ε K u - latticeHeight ε K w| ≤ 4 * ε := by
    have h1 := latticeHeight_mem hε (by linarith) K u
    have h2 := latticeHeight_mem hε (by linarith) K w
    rw [abs_le]
    constructor <;> linarith
  have hs : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have h1 : signedArea (latticePoint ε K x) (latticePoint ε K y) (latticePoint ε K z) -
      latticeDet (y - x) (z - x) =
      ((y.1 - x.1 : ℤ) : ℝ) * (√2 * (latticeHeight ε K z - latticeHeight ε K x)) +
      (latticeHeight ε K y - latticeHeight ε K x) * ((z.2 - x.2 : ℤ) : ℝ) -
      (((y.2 - x.2 : ℤ) : ℝ) * (latticeHeight ε K z - latticeHeight ε K x) +
      √2 * (latticeHeight ε K y - latticeHeight ε K x) * ((z.1 - x.1 : ℤ) : ℝ)) := by
    simp only [signedArea, latticePoint, latticeDet, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have key (a b s : ℝ) (ha : |a| ≤ m) (hb : |b| ≤ 4 * ε) (hs0 : 0 ≤ s) (hs : s ≤ 3 / 2) :
      |s * (a * b)| ≤ 6 * (ε * m) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    calc s * (|a| * |b|) ≤ 3 / 2 * (m * (4 * ε)) := by gcongr
      _ = 6 * (ε * m) := by ring
  have k1 := abs_le.1 (key _ _ (√2) (hdiff _ _ hx.1 hy.1) (hH z x) hs0 hs)
  have k2 := abs_le.1 (key _ _ 1 (hdiff _ _ hx.2 hz.2) (hH y x) zero_le_one (by norm_num))
  have k3 := abs_le.1 (key _ _ 1 (hdiff _ _ hx.2 hy.2) (hH z x) zero_le_one (by norm_num))
  have k4 := abs_le.1 (key _ _ (√2) (hdiff _ _ hx.1 hz.1) (hH y x) hs0 hs)
  rw [h1, abs_lt]
  constructor <;> nlinarith

/-- **No three points on a line.** -/
theorem signedArea_latticePoint_ne_zero {m : ℕ} (hm : 1 ≤ m) (hε : 0 < ε)
    (hεm : ε * (1000 * m) ≤ 1) {x y z : ℤ × ℤ} (hx : x ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m)
    (hy : y ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m) (hz : z ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    signedArea (latticePoint ε m x) (latticePoint ε m y) (latticePoint ε m z) ≠ 0 := by
  intro h0
  have h1 := abs_signedArea_latticePoint_sub_lt hm hε.le hεm m hx hy hz
  rw [h0, zero_sub, abs_neg] at h1
  have h2 : latticeDet (y - x) (z - x) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε' : ε ≤ 1 / 32 := by nlinarith
  obtain ⟨v, s, hv, hs, hs1, hs2⟩ := exists_isCoprime_mul (sub_ne_zero.2 hxy.symm)
  obtain ⟨t, ht1, ht2⟩ := exists_eq_mul_of_latticeDet_eq_zero (u := z - x) hv (by
    unfold latticeDet at h2 ⊢
    rw [hs1, hs2] at h2
    have h3 : (s : ℤ) * (v.1 * (z - x).2 - v.2 * (z - x).1) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left (by omega))
  rw [Prod.fst_sub] at hs1 ht1
  rw [Prod.snd_sub] at hs2 ht2
  -- the three points in terms of the parameters `0`, `s`, `t`
  let p : ℤ → ℤ × ℤ := fun r => (x.1 + r * v.1, x.2 + r * v.2)
  have hpx : p 0 = x := by simp [p]
  have hpy : p s = y := Prod.ext (by simp only [p]; linarith) (by simp only [p]; linarith)
  have hpz : p t = z := Prod.ext (by simp only [p]; linarith) (by simp only [p]; linarith)
  have hs0 : (s : ℤ) ≠ 0 := by omega
  have ht0 : t ≠ 0 := fun h => hxz (by rw [← hpx, ← hpz, h])
  have hst : (s : ℤ) ≠ t := fun h => hyz (by rw [← hpy, ← hpz, h])
  have hD := isDyadicPerturbation_latticeHeight hε.le hε' m x v hv
  -- the claim for parameters in increasing order
  have key (a b c : ℤ) (ha : p a ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m)
      (hc : p c ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m) (hab : a < b) (hbc : b < c) :
      signedArea (latticePoint ε m (p a)) (latticePoint ε m (p b)) (latticePoint ε m (p c)) ≠
        0 := by
    have h3 := sub_lt_of_mem_square hv ha hc
    have h4 : ((c : ℝ) - a) ≤ m := by exact_mod_cast h3.le
    have h5 := hD.turn_ne_zero hε hε' hab hbc
      (h3.trans (by exact_mod_cast Nat.lt_two_pow_self)) (by nlinarith)
    simp only [p]
    rw [signedArea_latticePoint_line]
    exact mul_ne_zero (mul_sqrt_two_sub_ne_zero hv) (sub_ne_zero.2 h5.symm)
  rw [← hpx, ← hpy, ← hpz] at h0
  rw [← hpx] at hx
  rw [← hpy] at hy
  rw [← hpz] at hz
  have hrot (a b c : ℝ²) (h : signedArea a b c = 0) :
      signedArea b c a = 0 ∧ signedArea c a b = 0 ∧ signedArea a c b = 0 ∧
        signedArea b a c = 0 ∧ signedArea c b a = 0 := by
    unfold signedArea at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨r1, r2, r3, r4, r5⟩ := hrot _ _ _ h0
  rcases lt_or_gt_of_ne hs0 with g1 | g1 <;> rcases lt_or_gt_of_ne ht0 with g2 | g2 <;>
    rcases lt_or_gt_of_ne hst with g3 | g3
  · exact key _ _ _ hy hx g3 g2 r1
  · exact key _ _ _ hz hx g3 g1 r5
  · exact key _ _ _ hy hz g1 g2 r4
  · omega
  · omega
  · exact key _ _ _ hz hy g2 g1 r2
  · exact key _ _ _ hx hz g1 g3 h0
  · exact key _ _ _ hx hy g2 g3 r3

end TopComb.ConvexPosition
