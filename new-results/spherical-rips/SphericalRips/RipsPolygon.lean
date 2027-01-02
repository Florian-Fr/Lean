import SphericalRips.RipsLift
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The regular odd polygon on the circle

For odd `p ≥ 3`, the vertices `(cos(2πk/p), sin(2πk/p))` of the regular `p`-gon on `S¹`:

* have pairwise inner products at least `-cos(π/p)` (diameter `π(1-1/p)`), with every vertex
  tight to its two opposite neighbours (`poly_pairBound`, `poly_allTight`);
* are pairwise distinct (`poly_injective`);
* form the entire compatible region at that bound: the forbidden open arcs about the antipodes
  of the vertices fill the gaps between consecutive vertices (`poly_rigid`; Lemma `lem:circle`,
  second assertion, and the base case of Lemma `lem:rigid`);
* carry the equilibrium stress `w = 1` on opposite pairs (`poly_posStressed`).
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-- The point of angle `2πk/p` on the unit circle. -/
def polyZ (p : ℕ) (k : ℤ) : Eu 2 := !₂[cos (2 * π * k / p), sin (2 * π * k / p)]

/-- The vertices of the regular `p`-gon. -/
def poly (p : ℕ) (i : Fin p) : Eu 2 := polyZ p i.val

theorem inner_two (a b c d : ℝ) : ⟪!₂[a, b], !₂[c, d]⟫ = a * c + b * d := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem inner_polyZ (p : ℕ) (k l : ℤ) :
    ⟪polyZ p k, polyZ p l⟫ = cos (2 * π * (k - l) / p) := by
  rw [polyZ, polyZ, inner_two, show 2 * π * ((k : ℝ) - l) / p = 2 * π * k / p - 2 * π * l / p
    by ring, cos_sub]

theorem norm_polyZ (p : ℕ) (k : ℤ) : ‖polyZ p k‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [← real_inner_self_eq_norm_sq, inner_polyZ, sub_self, mul_zero, zero_div, cos_zero]

theorem polyZ_add_mul (p : ℕ) (hp : 0 < p) (k q : ℤ) : polyZ p (k + p * q) = polyZ p k := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : 2 * π * ((k + p * q : ℤ) : ℝ) / p = 2 * π * k / p + q * (2 * π) := by
    push_cast; field_simp
  rw [polyZ, polyZ, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem polyZ_emod (p : ℕ) (hp : 0 < p) (k : ℤ) : polyZ p (k % p) = polyZ p k := by
  conv_rhs => rw [← Int.emod_add_mul_ediv k p]
  rw [polyZ_add_mul p hp]

theorem poly_eq_polyZ_emod (p : ℕ) (hp : 0 < p) (k : ℤ) :
    ∃ i : Fin p, poly p i = polyZ p k := by
  refine ⟨⟨(k % p).toNat, ?_⟩, ?_⟩
  · have h1 := Int.emod_nonneg k (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos k (by exact_mod_cast hp : (0 : ℤ) < p)
    omega
  · rw [poly, ← polyZ_emod p hp k]
    congr 1
    have h1 := Int.emod_nonneg k (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
    simp only
    omega

theorem poly_add (p : ℕ) [NeZero p] (i j : Fin p) :
    poly p (i + j) = polyZ p ((i.val : ℤ) + j.val) := by
  rw [poly, Fin.val_add]
  conv_rhs => rw [← polyZ_emod p (NeZero.pos p)]
  congr 1

theorem poly_sub (p : ℕ) [NeZero p] (i j : Fin p) :
    poly p (i - j) = polyZ p ((i.val : ℤ) - j.val) := by
  rw [poly, Fin.val_sub]
  have hj := j.isLt
  have : (((p - j.val + i.val) % p : ℕ) : ℤ) = ((i.val : ℤ) - j.val + p * 1) % p := by
    push_cast [Nat.cast_sub hj.le]; congr 1; ring
  rw [this, polyZ_emod p (NeZero.pos p), polyZ_add_mul p (NeZero.pos p)]

/-- `-cos(π/p) ≤ cos(2πm/p)` for odd `p` and every integer `m`. -/
theorem neg_cos_le_cos (p : ℕ) (hp : Odd p) (m : ℤ) :
    -cos (π / p) ≤ cos (2 * π * m / p) := by
  have hp0 : 0 < p := hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  -- reduce to `0 ≤ r < p`
  have hper : cos (2 * π * m / p) = cos (2 * π * (m % p : ℤ) / p) := by
    have := congrArg (fun v : Eu 2 => v 0) (polyZ_emod p hp0 m)
    simpa [polyZ] using this.symm
  rw [hper]
  set r := m % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by exact_mod_cast hp0.ne')
  have hr1 : r < p := Int.emod_lt_of_pos m (by exact_mod_cast hp0)
  obtain ⟨k, hk⟩ := hp
  have hneg : -cos (π / p) = cos (π - π / p) := by rw [cos_pi_sub]
  rw [hneg]
  have hpk : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  rcases le_or_gt r k with hrk | hrk
  · -- `0 ≤ 2πr/p ≤ π - π/p`
    apply cos_le_cos_of_nonneg_of_le_pi
    · have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
      positivity
    · have : 0 < π / p := by positivity
      linarith [pi_pos]
    · rw [div_le_iff₀ hpR, sub_mul, div_mul_cancel₀ _ hpR.ne']
      have : (2 * r : ℝ) ≤ p - 1 := by
        have : 2 * r ≤ (p : ℤ) - 1 := by omega
        exact_mod_cast this
      nlinarith [pi_pos]
  · -- reflect: `cos θ = cos (2π - θ)` with `2π - θ = 2π(p - r)/p`
    have e : cos (2 * π * (r : ℝ) / p) = cos (2 * π * ((p : ℝ) - r) / p) := by
      rw [show 2 * π * ((p : ℝ) - r) / p = -(2 * π * (r : ℝ) / p) + (1 : ℤ) * (2 * π) by
        field_simp; push_cast; ring, cos_add_int_mul_two_pi, cos_neg]
    rw [e]
    apply cos_le_cos_of_nonneg_of_le_pi
    · have : (r : ℝ) < p := by exact_mod_cast hr1
      have : (0 : ℝ) ≤ p - r := by linarith
      positivity
    · have : 0 < π / p := by positivity
      linarith [pi_pos]
    · rw [div_le_iff₀ hpR, sub_mul, div_mul_cancel₀ _ hpR.ne']
      have : (2 * ((p : ℝ) - r)) ≤ p - 1 := by
        have : 2 * ((p : ℤ) - r) ≤ (p : ℤ) - 1 := by omega
        exact_mod_cast this
      nlinarith [pi_pos]

variable {p : ℕ}

theorem poly_unit : IsUnit (poly p) := fun _ => norm_polyZ p _

theorem poly_pairBound (hp : Odd p) : PairBound (poly p) (cos (π / p)) := by
  intro _ _ _
  rw [poly, poly, inner_polyZ, ← Int.cast_sub]
  exact neg_cos_le_cos p hp _

/-- The half-turn index `ℓ = (p-1)/2`. -/
def halfIdx (p : ℕ) (hp : 2 < p) : Fin p := ⟨(p - 1) / 2, by omega⟩

theorem halfIdx_ne_zero {p : ℕ} [NeZero p] (hp : 2 < p) : halfIdx p hp ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [halfIdx] at this; omega

theorem cos_half (hp : Odd p) : cos (2 * π * (((p - 1) / 2 : ℕ) : ℤ) / p) = -cos (π / p) := by
  obtain ⟨k, rfl⟩ := hp
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk, ← cos_pi_sub]
  congr 1
  push_cast
  field_simp
  ring

theorem cos_neg_half (hp : Odd p) :
    cos (2 * π * (-(((p - 1) / 2 : ℕ) : ℤ)) / p) = -cos (π / p) := by
  rw [← cos_half hp, ← cos_neg]; congr 1; push_cast; ring

theorem poly_allTight (hp : Odd p) (hp3 : 2 < p) : AllTight (poly p) (cos (π / p)) := by
  have : NeZero p := ⟨by omega⟩
  intro i
  refine ⟨i + halfIdx p hp3, ?_, ?_⟩
  · intro h
    have : halfIdx p hp3 = 0 := by
      have := congrArg (· - i) h; simpa using this
    exact halfIdx_ne_zero hp3 this
  · rw [poly_add, poly, inner_polyZ]
    rw [show ((i.val : ℤ) : ℝ) - (((i.val : ℤ) + ((halfIdx p hp3).val : ℤ) : ℤ) : ℝ) =
      ((-(((p - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) by simp [halfIdx]]
    exact cos_neg_half hp

theorem poly_injective (hp : 0 < p) : Function.Injective (poly p) := by
  intro i j hij
  have h1 : ⟪poly p i, poly p j⟫ = 1 := by
    rw [hij, real_inner_self_eq_norm_sq, poly_unit j, one_pow]
  rw [poly, poly, inner_polyZ] at h1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hi := i.isLt; have hj := j.isLt
  have hlt : |((i.val : ℤ) : ℝ) - ((j.val : ℤ) : ℝ)| < p := by
    push_cast; rw [abs_lt]; constructor <;> linarith [(by exact_mod_cast hi : (i.val : ℝ) < p),
      (by exact_mod_cast hj : (j.val : ℝ) < p), (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val),
      (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]
  rw [abs_lt] at hlt
  have := (cos_eq_one_iff_of_lt_of_lt (x := 2 * π * (((i.val : ℤ) : ℝ) - ((j.val : ℤ) : ℝ)) / p)
    (by rw [lt_div_iff₀ hpR]; nlinarith [pi_pos])
    (by rw [div_lt_iff₀ hpR]; nlinarith [pi_pos])).mp h1
  have h2 : (((i.val : ℤ) : ℝ) - ((j.val : ℤ) : ℝ)) = 0 := by
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hpR.ne') with h | h
    · exact absurd h (by positivity)
    · exact h
  push_cast at h2
  exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp h2))

/-- Rigidity of the compatible region of the regular odd polygon: a unit vector whose inner
products with all vertices are at least `-cos(π/p)` is a vertex. -/
theorem poly_rigid (hp : Odd p) (hp3 : 2 < p) : Rigid (poly p) (cos (π / p)) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  intro y hy hcomp
  -- all integer angles are compatible
  have hcompZ : ∀ k : ℤ, -cos (π / p) ≤ ⟪y, polyZ p k⟫ := by
    intro k; obtain ⟨i, hi⟩ := poly_eq_polyZ_emod p hp0 k; rw [← hi]; exact hcomp i
  -- polar angle of `y`
  set z : ℂ := ⟨y 0, y 1⟩
  have hy2 : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hy
    simp only [one_pow] at h
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simpa [sq] using h
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]; rw [← Real.sqrt_one]; congr 1; nlinarith
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  set φ := Complex.arg z
  have hc : cos φ = y 0 := by rw [Complex.cos_arg hz0, hz, div_one]
  have hs : sin φ = y 1 := by rw [Complex.sin_arg, hz, div_one]
  have hyeq : y = !₂[cos φ, sin φ] := by
    ext i; fin_cases i <;> simp [hc, hs]
  have hinner : ∀ k : ℤ, ⟪y, polyZ p k⟫ = cos (φ - 2 * π * k / p) := by
    intro k; rw [hyeq, polyZ, inner_two, cos_sub]
  -- reduce the angle
  set q : ℤ := ⌊φ * p / (2 * π)⌋
  have hq1 : (q : ℝ) ≤ φ * p / (2 * π) := Int.floor_le _
  have hq2 : φ * p / (2 * π) < q + 1 := Int.lt_floor_add_one _
  set δ := φ - 2 * π * q / p
  have hδ0 : 0 ≤ δ := by
    have : 2 * π * q / p ≤ φ := by
      rw [div_le_iff₀ hpR]; rw [le_div_iff₀ (by positivity)] at hq1; linarith
    linarith
  have hδ1 : δ < 2 * π / p := by
    have : φ < 2 * π * (q + 1) / p := by
      rw [lt_div_iff₀ hpR]; rw [div_lt_iff₀ (by positivity)] at hq2; linarith
    have e : 2 * π * ((q : ℝ) + 1) / p = 2 * π * q / p + 2 * π / p := by ring
    linarith
  rcases eq_or_lt_of_le hδ0 with hδ | hδ
  · -- `y` is the vertex of angle `2πq/p`
    obtain ⟨i, hi⟩ := poly_eq_polyZ_emod p hp0 q
    refine ⟨i, ?_⟩
    rw [hi, hyeq, polyZ]
    have : φ = 2 * π * q / p := by linarith
    rw [this]
  · exfalso
    obtain ⟨k, hk⟩ := hp
    have hkR : (p : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    have h := hcompZ (q + (k + 1))
    rw [hinner] at h
    have e : φ - 2 * π * ((q + (k + 1) : ℤ) : ℝ) / p = (δ - π / p) - π := by
      push_cast; rw [show δ = φ - 2 * π * q / p from rfl]; field_simp; rw [hkR]; ring
    rw [e, cos_sub_pi] at h
    -- `|δ - π/p| < π/p`, hence `cos (δ - π/p) > cos (π/p)`
    have hlt : cos (π / p) < cos (δ - π / p) := by
      rw [← cos_abs (δ - π / p)]
      apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
      · have : π / p ≤ π := div_le_self pi_pos.le (by
          have : (1 : ℝ) ≤ p := by exact_mod_cast hp0
          exact this)
        exact this
      · rw [abs_lt]; constructor
        · have : 0 < π / p := by positivity
          linarith
        · have : 2 * π / p = 2 * (π / p) := by ring
          linarith
    linarith

/-- The opposite-pair stress on the regular odd polygon. -/
def polyStress (p : ℕ) (hp : 2 < p) (i j : Fin p) : ℝ :=
  haveI : NeZero p := ⟨by omega⟩
  (if j = i + halfIdx p hp then 1 else 0) + (if j = i - halfIdx p hp then 1 else 0)

/-- The regular odd polygon is a positively stressed configuration (stress `1` on each pair of
opposite vertices, degree `2`). -/
theorem poly_posStressed (hp : Odd p) (hp3 : 2 < p) : PosStressed (poly p) (cos (π / p)) := by
  have : NeZero p := ⟨by omega⟩
  set ℓ := halfIdx p hp3
  have hdeg : ∀ i, ∑ j, polyStress p hp3 i j = 2 := by
    intro i; simp [polyStress, sum_add_distrib]; norm_num
  refine ⟨polyStress p hp3, ⟨?_, ?_, ?_, ?_⟩, fun i => by rw [hdeg]; norm_num⟩
  · intro i j
    simp only [polyStress]
    rw [add_comm]
    congr 1
    · congr 1; apply propext; constructor <;> intro h <;> subst h <;> simp
    · congr 1; apply propext; constructor <;> intro h <;> subst h <;> simp
  · intro i j; simp only [polyStress]; split_ifs <;> norm_num
  · intro i j hij
    have hne : ℓ ≠ 0 := halfIdx_ne_zero hp3
    simp only [polyStress] at hij
    by_cases h1 : j = i + ℓ
    · subst h1
      refine ⟨fun h => hne (by simpa using congrArg (· - i) h.symm), ?_⟩
      rw [poly_add, poly, inner_polyZ]
      rw [show ((i.val : ℤ) : ℝ) - (((i.val : ℤ) + (ℓ.val : ℤ) : ℤ) : ℝ) =
        ((-(((p - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) by simp [ℓ, halfIdx]]
      exact cos_neg_half hp
    · have h2 : j = i - ℓ := by
        by_contra h2
        change ((if j = i + ℓ then (1 : ℝ) else 0) + (if j = i - ℓ then 1 else 0)) ≠ 0 at hij
        simp [h1, h2] at hij
      subst h2
      refine ⟨fun h => hne (by simpa using congrArg (fun t => i - t) h.symm), ?_⟩
      rw [poly_sub, poly, inner_polyZ]
      rw [show ((i.val : ℤ) : ℝ) - (((i.val : ℤ) - (ℓ.val : ℤ) : ℤ) : ℝ) =
        (((((p - 1) / 2 : ℕ) : ℤ) : ℤ) : ℝ) by simp [ℓ, halfIdx]]
      exact cos_half hp
  · intro i
    rw [hdeg]
    simp only [polyStress, add_smul, sum_add_distrib, ite_smul, one_smul, zero_smul,
      sum_ite_eq', mem_univ, ite_true]
    rw [poly_add, poly_sub, poly]
    set A := 2 * π * ((i.val : ℤ) : ℝ) / p
    set B := 2 * π * (((p - 1) / 2 : ℕ) : ℤ) / p
    have hB : cos B = -cos (π / p) := cos_half hp
    have e1 : 2 * π * (((i.val : ℤ) + (ℓ.val : ℤ) : ℤ) : ℝ) / p = A + B := by
      simp only [A, B, ℓ, halfIdx]; push_cast; ring
    have e2 : 2 * π * (((i.val : ℤ) - (ℓ.val : ℤ) : ℤ) : ℝ) / p = A - B := by
      simp only [A, B, ℓ, halfIdx]; push_cast; ring
    rw [polyZ, polyZ, polyZ, e1, e2]
    ext k; fin_cases k
    · simp [A, cos_add, cos_sub, hB]; ring
    · simp [A, sin_add, sin_sub, hB]; ring

end SphericalRips
