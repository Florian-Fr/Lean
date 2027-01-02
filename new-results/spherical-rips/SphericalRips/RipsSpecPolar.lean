import SphericalRips.RipsCardinalEq
import SphericalRips.RipsCardinalEqStack

/-!
# Polar representations of the tight neighbours on `S²` (Section `sec:s2stat`)

Manuscript, §`sec:s2stat`, "An area bound": for a point `x` of a positively stressed set `S` on
`S²` at pair bound `-a`, the tight neighbours of `x` lie on the circle `⟪x, ·⟫ = -a`; ordered by
azimuth around `x`, consecutive ones span the apex angles `Δ` of the polar triangles, whose areas
`triArea a Δ` tile the sphere.

This module makes the apex angles concrete and proves everything about them that does not
concern the convex hull:

* `PolarRep S a x`: an isometry `L` with `L x = zN` and the strictly increasing azimuths
  `θ₀ < ⋯ < θ_{k-1} < θ₀ + 2π` of the tight neighbours (`ringPt a θ` is the point of azimuth `θ`
  on the tight circle of `zN`); `exists_polarRep` constructs one.
* `PolarRep.gap`: the cyclic gaps `Δᵢ = θᵢ₊₁ - θᵢ`; they are positive and sum to `2π`
  (`gap_sum`), each is at most `π` by the equilibrium equation at `x` (`gap_le_pi`), and
  consecutive neighbours have inner product `a² + (1 - a²) cos Δᵢ` (`inner_next`).
* `HasPolarTiling`: the **named proposition** of the area bound, stated for these actual
  angles: Katz's count (the tight degrees sum to `4q - 4`) and the separation estimate (MW4),
  results of other authors, and the tiling of `S²` by the polar triangles (the areas of all gaps
  sum to `4π`), a step of the manuscript's own proof. It follows from Katz's tiling lemma
  `KatzTiling` (`hasPolarTiling_of_katzTiling`, module `RipsAreaTiling`).
* `hasPolarPartition_of_tiling`: `HasPolarTiling` implies the abstract `HasPolarPartition`
  used by `card_le_of_stressedSet`, so it refines that input.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The tight circle of the north pole -/

/-- The point at azimuth `θ` of the circle `⟪zN, ·⟫ = -a`. -/
def ringPt (a θ : ℝ) : Eu 3 := !₂[√(1 - a ^ 2) * cos θ, √(1 - a ^ 2) * sin θ, -a]

theorem sqrt_one_sub_sq_sq {a : ℝ} (ha : a ^ 2 ≤ 1) : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
  Real.sq_sqrt (by linarith)

theorem inner_ringPt {a : ℝ} (ha : a ^ 2 ≤ 1) (θ θ' : ℝ) :
    ⟪ringPt a θ, ringPt a θ'⟫ = a ^ 2 + (1 - a ^ 2) * cos (θ - θ') := by
  rw [ringPt, ringPt, inner_three, cos_sub]
  have := sqrt_one_sub_sq_sq ha
  linear_combination (cos θ * cos θ' + sin θ * sin θ') * this

theorem inner_zN_ringPt (a θ : ℝ) : ⟪zN, ringPt a θ⟫ = -a := by
  rw [zN, ringPt, inner_three]; ring

theorem inner_ringPt_zN (a θ : ℝ) : ⟪ringPt a θ, zN⟫ = -a := by
  rw [real_inner_comm, inner_zN_ringPt]

theorem norm_ringPt {a : ℝ} (ha : a ^ 2 ≤ 1) (θ : ℝ) : ‖ringPt a θ‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [← real_inner_self_eq_norm_sq, inner_ringPt ha, sub_self, cos_zero]; ring

theorem ringPt_add_two_pi (a θ : ℝ) (n : ℕ) : ringPt a (θ + 2 * π * n) = ringPt a θ := by
  have h1 : cos (θ + 2 * π * n) = cos θ := by
    rw [show 2 * π * (n : ℝ) = n * (2 * π) by ring]; exact cos_add_nat_mul_two_pi θ n
  have h2 : sin (θ + 2 * π * n) = sin θ := by
    rw [show 2 * π * (n : ℝ) = n * (2 * π) by ring]; exact sin_add_nat_mul_two_pi θ n
  rw [ringPt, ringPt, h1, h2]

/-- Two points of the tight circle whose azimuths differ by less than `2π` in absolute value
and which coincide have equal azimuths. -/
theorem ringPt_inj {a θ θ' : ℝ} (ha : a ^ 2 < 1) (h : ringPt a θ = ringPt a θ')
    (h1 : θ - θ' < 2 * π) (h2 : θ' - θ < 2 * π) : θ = θ' := by
  have e := congrArg (fun v => ⟪v, ringPt a θ'⟫) h
  rw [inner_ringPt ha.le, inner_ringPt ha.le, sub_self, cos_zero] at e
  have hc : cos (θ - θ') = 1 := by
    have : (1 - a ^ 2) * (cos (θ - θ') - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp hc
  have hpi := pi_pos
  have hn1 : (n : ℝ) < 1 := by
    by_contra hc'; push Not at hc'; nlinarith
  have hn2 : (-1 : ℝ) < n := by
    by_contra hc'; push Not at hc'; nlinarith
  have : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast hn1
    have a2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [this] at hn; simp at hn; linarith

/-- The unit horizontal vector at azimuth `ψ`. -/
def hDir (ψ : ℝ) : Eu 3 := !₂[cos ψ, sin ψ, 0]

theorem inner_ringPt_hDir (a θ ψ : ℝ) :
    ⟪ringPt a θ, hDir ψ⟫ = √(1 - a ^ 2) * cos (θ - ψ) := by
  rw [ringPt, hDir, inner_three, cos_sub]; ring

theorem inner_zN_hDir (ψ : ℝ) : ⟪zN, hDir ψ⟫ = 0 := by
  rw [zN, hDir, inner_three]; ring

/-- A point of the tight circle of `zN` is `ringPt a θ` for its azimuth `θ ∈ (-π, π]`. -/
theorem exists_ringPt {a : ℝ} (ha : a ^ 2 < 1) {y : Eu 3} (hy : ‖y‖ = 1) (hz : ⟪y, zN⟫ = -a) :
    ∃ θ, -π < θ ∧ θ ≤ π ∧ y = ringPt a θ := by
  have h2 : y 2 = -a := by
    rw [zN, inner_eu3] at hz; linarith
  have hn := norm_sq_eu3 y
  rw [hy, h2] at hn
  set s := √(1 - a ^ 2)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 1 - a ^ 2 := sqrt_one_sub_sq_sq ha.le
  set z : ℂ := ⟨y 0, y 1⟩
  have hzn : ‖z‖ = s := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1; nlinarith
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith
  refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_⟩
  have hc : cos (Complex.arg z) = y 0 / s := by rw [Complex.cos_arg hz0, hzn]
  have hsn : sin (Complex.arg z) = y 1 / s := by rw [Complex.sin_arg, hzn]
  ext i
  fin_cases i
  · simp [ringPt, hc]; field_simp; rfl
  · simp [ringPt, hsn]; field_simp; rfl
  · simp [ringPt, h2]

/-! ## Tight neighbours and polar representations -/

/-- The tight neighbours of `x` in `S` at pair bound `-a`. -/
def tightNbrs (S : Finset (Eu 3)) (a : ℝ) (x : Eu 3) : Finset (Eu 3) :=
  S.filter (fun y => y ≠ x ∧ ⟪x, y⟫ = -a)

theorem mem_tightNbrs {S : Finset (Eu 3)} {a : ℝ} {x y : Eu 3} :
    y ∈ tightNbrs S a x ↔ y ∈ S ∧ y ≠ x ∧ ⟪x, y⟫ = -a := by
  unfold tightNbrs; rw [mem_filter]

/-- A polar representation of the tight neighbours of `x`: an isometry `L` moving `x` to the
north pole, and the strictly increasing azimuths `θ₀ < ⋯ < θ_{k-1} < θ₀ + 2π` of the images of
the tight neighbours on the tight circle of the north pole. -/
structure PolarRep (S : Finset (Eu 3)) (a : ℝ) (x : Eu 3) where
  L : Eu 3 ≃ₗᵢ[ℝ] Eu 3
  hL : L x = zN
  k : ℕ
  θ : Fin k → ℝ
  mono : StrictMono θ
  spread : ∀ i j, θ j - θ i < 2 * π
  img : tightNbrs S a x = univ.image (fun i => L.symm (ringPt a (θ i)))

/-- Every point of a set of unit vectors has a polar representation (no stress needed). -/
theorem exists_polarRep {S : Finset (Eu 3)} (hS : ∀ y ∈ S, ‖y‖ = 1) {a : ℝ} (ha : a ^ 2 < 1)
    {x : Eu 3} (hx : ‖x‖ = 1) : Nonempty (PolarRep S a x) := by
  classical
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_inner_eq (fun _ : Unit => x)
    (fun _ => zN) (fun _ _ => by
      rw [real_inner_self_eq_norm_sq, hx, inner_zN_zN]; norm_num)
  have hLx : L x = zN := hL ()
  set N := tightNbrs S a x with hN
  have hang : ∀ y ∈ N, ∃ θ, -π < θ ∧ θ ≤ π ∧ L y = ringPt a θ := by
    intro y hy
    obtain ⟨hyS, -, hxy⟩ := mem_tightNbrs.mp hy
    refine exists_ringPt ha (by rw [LinearIsometryEquiv.norm_map]; exact hS y hyS) ?_
    rw [← hLx, LinearIsometryEquiv.inner_map_map, real_inner_comm, hxy]
  choose! ang hang1 hang2 hang3 using hang
  have hinj : Set.InjOn ang N := by
    intro y hy y' hy' e
    apply L.injective; rw [hang3 y hy, hang3 y' hy', e]
  set Θ := N.image ang with hΘ
  have hcard : Θ.card = Θ.card := rfl
  set θ := Θ.orderEmbOfFin hcard with hθ
  have hmem : ∀ i, θ i ∈ Θ := fun i => Θ.orderEmbOfFin_mem hcard i
  have hrange : ∀ t ∈ Θ, ∃ i, θ i = t := by
    intro t ht
    have : t ∈ Set.range θ := by rw [hθ, Finset.range_orderEmbOfFin]; exact ht
    exact this
  have hbd : ∀ i, -π < θ i ∧ θ i ≤ π := by
    intro i
    obtain ⟨y, hy, e⟩ := mem_image.mp (hmem i)
    rw [← e]; exact ⟨hang1 y hy, hang2 y hy⟩
  have hspread : ∀ i j, θ j - θ i < 2 * π := fun i j => by
    linarith [(hbd i).1, (hbd j).2, pi_pos]
  refine ⟨⟨L, hLx, Θ.card, θ, θ.strictMono, hspread, ?_⟩⟩
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := hrange (ang y) (mem_image_of_mem _ hy)
    refine ⟨i, ?_⟩
    rw [hi, ← hang3 y hy, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨i, rfl⟩
    obtain ⟨y, hy, e⟩ := mem_image.mp (hmem i)
    rw [← e, ← hang3 y hy, LinearIsometryEquiv.symm_apply_apply]; exact hy

namespace PolarRep

variable {S : Finset (Eu 3)} {a : ℝ} {x : Eu 3} (R : PolarRep S a x)

/-- The azimuths, extended periodically: `θN (q k + r) = θ r + 2π q`. -/
def θN (n : ℕ) : ℝ :=
  if h : 0 < R.k then R.θ ⟨n % R.k, Nat.mod_lt n h⟩ + 2 * π * (n / R.k : ℕ) else 0

/-- The cyclic gaps `Δᵢ = θᵢ₊₁ - θᵢ` (with `θ_k = θ₀ + 2π`): the apex angles of the polar
triangles at `x`. -/
def gap (i : Fin R.k) : ℝ := R.θN (i + 1) - R.θN i

theorem θN_of_lt {n : ℕ} (hn : n < R.k) : R.θN n = R.θ ⟨n, hn⟩ := by
  have h : 0 < R.k := by omega
  simp only [θN, h, ↓reduceDIte, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]; simp

theorem θN_eq (h : 0 < R.k) (n : ℕ) : R.θN n = R.θN (n % R.k) + 2 * π * (n / R.k : ℕ) := by
  rw [R.θN_of_lt (Nat.mod_lt n h)]; simp only [θN, h, ↓reduceDIte]

theorem θN_add_k (h : 0 < R.k) (n : ℕ) : R.θN (n + R.k) = R.θN n + 2 * π := by
  rw [R.θN_eq h (n + R.k), R.θN_eq h n, Nat.add_mod_right, Nat.add_div_right _ h]
  push_cast; ring

theorem θN_succ_sub (h : 0 < R.k) (n : ℕ) :
    R.θN (n + 1) - R.θN n = R.gap ⟨n % R.k, Nat.mod_lt n h⟩ := by
  have hn : n = n % R.k + R.k * (n / R.k) := (Nat.mod_add_div n R.k).symm
  have e1 : R.θN (n + 1) = R.θN (n % R.k + 1) + 2 * π * (n / R.k : ℕ) := by
    rw [R.θN_eq h (n + 1), R.θN_eq h (n % R.k + 1)]
    have : n + 1 = (n % R.k + 1) + R.k * (n / R.k) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ h]
    push_cast; ring
  rw [e1, R.θN_eq h n, gap]
  rw [R.θN_eq h (n % R.k), Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt n h)]
  push_cast; ring

theorem gap_pos (i : Fin R.k) : 0 < R.gap i := by
  have hk : 0 < R.k := by have := i.2; omega
  unfold gap
  rcases Nat.lt_or_ge (i + 1) R.k with h | h
  · rw [R.θN_of_lt h, R.θN_of_lt i.2]
    simpa using R.mono (show i < ⟨i + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
  · have e : (i : ℕ) + 1 = 0 + R.k := by have := i.2; omega
    rw [e, R.θN_add_k hk, R.θN_of_lt hk, R.θN_of_lt i.2]
    have := R.spread ⟨0, hk⟩ i
    linarith

theorem θN_strictMono (h : 0 < R.k) : StrictMono R.θN := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := R.θN_succ_sub h n
  have := R.gap_pos ⟨n % R.k, Nat.mod_lt n h⟩
  linarith

theorem ringPt_θN (h : 0 < R.k) (n : ℕ) :
    ringPt a (R.θN n) = ringPt a (R.θ ⟨n % R.k, Nat.mod_lt n h⟩) := by
  simp only [θN, h, ↓reduceDIte]; rw [ringPt_add_two_pi]

theorem mem_tightNbrs_θ (i : Fin R.k) : R.L.symm (ringPt a (R.θ i)) ∈ tightNbrs S a x := by
  rw [R.img]; exact mem_image_of_mem _ (mem_univ i)

theorem mem_tightNbrs_θN (h : 0 < R.k) (n : ℕ) :
    R.L.symm (ringPt a (R.θN n)) ∈ tightNbrs S a x := by
  rw [R.ringPt_θN h]; exact R.mem_tightNbrs_θ _

theorem exists_of_mem {y : Eu 3} (hy : y ∈ tightNbrs S a x) :
    ∃ i, R.L.symm (ringPt a (R.θ i)) = y := by
  rw [R.img] at hy; simpa using hy

/-- The gaps sum to `2π`. -/
theorem gap_sum (h : 0 < R.k) : ∑ i, R.gap i = 2 * π := by
  have e : ∑ i, R.gap i = ∑ n ∈ range R.k, (R.θN (n + 1) - R.θN n) := by
    simp only [gap]; exact Fin.sum_univ_eq_sum_range (fun n => R.θN (n + 1) - R.θN n) R.k
  rw [e, sum_range_sub, show R.k = 0 + R.k by ring, R.θN_add_k h]; ring

/-- Consecutive tight neighbours. -/
theorem inner_next (ha : a ^ 2 ≤ 1) (i : Fin R.k) :
    ⟪R.L.symm (ringPt a (R.θN i)), R.L.symm (ringPt a (R.θN (i + 1)))⟫ =
      a ^ 2 + (1 - a ^ 2) * cos (R.gap i) := by
  rw [LinearIsometryEquiv.inner_map_map, inner_ringPt ha, gap, ← cos_neg]; ring_nf

theorem injective_θ (ha : a ^ 2 < 1) :
    Function.Injective (fun i => R.L.symm (ringPt a (R.θ i))) := by
  intro i j e
  have e' : ringPt a (R.θ i) = ringPt a (R.θ j) := R.L.symm.injective e
  exact R.mono.injective (ringPt_inj ha e' (R.spread j i) (R.spread i j))

/-- The number of azimuths is the tight degree. -/
theorem k_eq (ha : a ^ 2 < 1) : R.k = (tightNbrs S a x).card := by
  rw [R.img, card_image_of_injective _ (R.injective_θ ha)]; simp

/-- **Each gap is at most `π`**: otherwise all tight neighbours of `x` lie in an open half
circle, against the equilibrium equation at `x`. -/
theorem gap_le_pi (hS : IsStressedSet S a) (hx : x ∈ S) (ha0 : 0 < a) (ha1 : a < 1)
    (i : Fin R.k) : R.gap i ≤ π := by
  classical
  obtain ⟨-, -, -, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  have hk : 0 < R.k := by have := i.2; omega
  by_contra hg
  push Not at hg
  set ψ := (R.θN (i + 1) + R.θN (i + R.k)) / 2
  have hmono := R.θN_strictMono hk
  have hwidth : R.θN (i + R.k) - R.θN (i + 1) = 2 * π - R.gap i := by
    rw [R.θN_add_k hk, gap]; ring
  have hcos : ∀ j : Fin R.k, 0 < cos (R.θ j - ψ) := by
    intro j
    obtain ⟨n, hn1, hn2, hnθ⟩ : ∃ n : ℕ, (i : ℕ) + 1 ≤ n ∧ n ≤ (i : ℕ) + R.k ∧
        cos (R.θN n - ψ) = cos (R.θ j - ψ) := by
      rcases Nat.lt_or_ge (i : ℕ) j with hij | hij
      · exact ⟨j, by omega, by omega, by rw [R.θN_of_lt j.2]⟩
      · refine ⟨j + R.k, by omega, by omega, ?_⟩
        rw [R.θN_add_k hk, R.θN_of_lt j.2, show R.θ ⟨j, j.2⟩ + 2 * π - ψ = (R.θ j - ψ) + 2 * π by
          simp; ring, cos_add_two_pi]
    rw [← hnθ]
    have l1 := hmono.monotone hn1
    have l2 := hmono.monotone hn2
    have hψ : 2 * ψ = R.θN (i + 1) + R.θN (i + R.k) := by simp only [ψ]; ring
    apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]
  set v := R.L.symm (hDir ψ)
  have hsum : ∑ u ∈ S, W x u * ⟪u, v⟫ = 0 := by
    have e := congrArg (fun z => ⟪z, v⟫) (hWeq x hx)
    simp only [sum_inner, real_inner_smul_left] at e
    rw [e, show ⟪x, v⟫ = ⟪R.L x, R.L v⟫ from (LinearIsometryEquiv.inner_map_map _ _ _).symm,
      R.hL, LinearIsometryEquiv.apply_symm_apply, inner_zN_hDir, mul_zero]
  have hs0 : 0 < √(1 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hpos : ∀ u ∈ S, W x u ≠ 0 → 0 < ⟪u, v⟫ := by
    intro u hu hW
    obtain ⟨-, hxu, htu⟩ := hWt x u hW
    obtain ⟨j, hj⟩ := R.exists_of_mem (mem_tightNbrs.mpr ⟨hu, Ne.symm hxu, htu⟩)
    rw [← hj, LinearIsometryEquiv.inner_map_map, inner_ringPt_hDir]
    exact mul_pos hs0 (hcos j)
  have hnn : ∀ u ∈ S, 0 ≤ W x u * ⟪u, v⟫ := by
    intro u hu
    by_cases hW : W x u = 0
    · rw [hW, zero_mul]
    · exact mul_nonneg (hW0 x u) (hpos u hu hW).le
  have hall := (sum_eq_zero_iff_of_nonneg hnn).mp hsum
  obtain ⟨u, hu, hWu⟩ := exists_ne_zero_of_sum_ne_zero (hWdeg x hx).ne'
  have := hall u hu
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hWu h0
  · exact (hpos u hu hWu).ne' h0

/-- Consecutive tight neighbours are distinct points of `S`, so the pair bound and (MW4) apply
to them: `-a ≤ a² + (1 - a²) cos Δᵢ ≤ 4a²/(1 - a) - 1`. -/
theorem gap_sep (hS : IsStressedSet S a) (hx : x ∈ S) (ha0 : 0 < a) (ha1 : a < 1)
    (hMW : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1) (i : Fin R.k) :
    -a ≤ a ^ 2 + (1 - a ^ 2) * cos (R.gap i) ∧
      a ^ 2 + (1 - a ^ 2) * cos (R.gap i) ≤ 4 * a ^ 2 / (1 - a) - 1 := by
  have hk : 0 < R.k := by have := i.2; omega
  have ha2 : a ^ 2 < 1 := by nlinarith
  have h1 := (mem_tightNbrs.mp (R.mem_tightNbrs_θN hk i)).1
  have h2 := (mem_tightNbrs.mp (R.mem_tightNbrs_θN hk (i + 1))).1
  have hin := R.inner_next ha2.le i
  have hg0 := R.gap_pos i
  have hgπ := R.gap_le_pi hS hx ha0 ha1 i
  have hne : R.L.symm (ringPt a (R.θN i)) ≠ R.L.symm (ringPt a (R.θN (i + 1))) := by
    intro e
    rw [← e, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map, norm_ringPt ha2.le]
      at hin
    have hc : cos (R.gap i) = 1 := by
      have : (1 - a ^ 2) * (cos (R.gap i) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp hc
    linarith
  rw [← hin]
  exact ⟨hS.2.2.1 _ h1 _ h2 hne, hMW _ h1 _ h2 hne⟩

/-- **(eq:angle) for the actual gaps**: at `0 < a ≤ a_p`, given (MW4), every gap lies in
`[2π/p, π - π/p]`. -/
theorem gap_bounds (hS : IsStressedSet S a) (hx : x ∈ S) {p : ℕ} (hp3 : 2 < p) (ha0 : 0 < a)
    (ha : a ≤ aP p) (hMW : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1)
    (i : Fin R.k) : 2 * π / p ≤ R.gap i ∧ R.gap i ≤ π - π / p := by
  have ha1 : a < 1 := by linarith [aP_lt_half hp3]
  obtain ⟨h1, h2⟩ := R.gap_sep hS hx ha0 ha1 hMW i
  exact angle_bounds hp3 ha0 ha (R.gap_pos i).le (R.gap_le_pi hS hx ha0 ha1 i) h1 h2

end PolarRep

/-! ## The named proposition -/

/-- **Named proposition** (manuscript, §`sec:s2stat`, "An area bound"), for the actual apex
angles. Its first two clauses are results of other authors; the third is a step of the
manuscript's own proof.
For every positively stressed set `S` of `q` points on `S²` at pair bound `-a`,
`1/3 ≤ a < 1/2`:
* (Katz, *Diameter-extremal subsets of spheres*, Theorem 1: `2q - 2` tight pairs) the tight
  degrees sum to `4q - 4`;
* (MW4, Mémoli–Wang Lemma 5.2) distinct points have inner product at most `4a²/(1-a) - 1`;
* (the faces `F_x` are all the facets of `conv S` by Euler's formula; their triangulations from
  `-a x`, projected radially, tile `S²`; solid angle formula) for every choice of polar
  representations, the areas `triArea a Δ` of all gaps `Δ` at all points sum to `4π`.
The gaps themselves, their sum `2π` at each point and the bound `Δ ≤ π` are proved
(`PolarRep.gap_sum`, `PolarRep.gap_le_pi`). The proposition follows from Katz's tiling lemma
`KatzTiling` (`hasPolarTiling_of_katzTiling`, module `RipsAreaTiling`: Katz's count from
`KatzTiling`, (MW4) as a theorem `hasPolarTiling_clause_mw4`, and the area clause by discrete
Gauss–Bonnet). The theorems stated here take it as an explicit hypothesis, never an axiom. -/
def HasPolarTiling : Prop :=
  ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 → IsStressedSet S a →
    (∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4) ∧
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1) ∧
    ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π

/-- A choice of polar representations at all points of a positively stressed set. -/
theorem IsStressedSet.exists_polarReps {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (ha : a ^ 2 < 1) : Nonempty ((x : S) → PolarRep S a x) :=
  ⟨fun x => Classical.choice (exists_polarRep hS.2.1 ha (hS.2.1 x x.2))⟩

/-- **`HasPolarTiling` refines `HasPolarPartition`**: the gaps of the polar representations,
listed in any order, are polar area partition data. -/
theorem hasPolarPartition_of_tiling (hT : HasPolarTiling) : HasPolarPartition := by
  classical
  intro S a h13 h12 hS
  obtain ⟨hK, hMW, hA⟩ := hT S a h13 h12 hS
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have ha2 : a ^ 2 < 1 := by nlinarith
  obtain ⟨R⟩ := hS.exists_polarReps ha2
  have hcard : Fintype.card (Σ x : S, Fin (R x).k) = 4 * S.card - 4 := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [← hK, ← Finset.sum_coe_sort S]
    exact sum_congr rfl fun x _ => (R x).k_eq ha2
  set e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨fun j => (R (e j).1).gap (e j).2,
    fun j => ((R (e j).1).gap_pos _).le,
    fun j => (R (e j).1).gap_le_pi hS (e j).1.2 ha0 ha1 _,
    fun j => ((R (e j).1).gap_sep hS (e j).1.2 ha0 ha1 hMW _).1,
    fun j => ((R (e j).1).gap_sep hS (e j).1.2 ha0 ha1 hMW _).2, ?_⟩⟩
  calc ∑ j, triArea a ((R (e j).1).gap (e j).2)
      = ∑ σ : (Σ x : S, Fin (R x).k), triArea a ((R σ.1).gap σ.2) :=
        Fintype.sum_equiv e _ _ (fun j => rfl)
    _ = ∑ x : S, ∑ i, triArea a ((R x).gap i) :=
        Fintype.sum_sigma (fun σ : (Σ x : S, Fin (R x).k) => triArea a ((R σ.1).gap σ.2))
    _ = 4 * π := hA R

end SphericalRips
