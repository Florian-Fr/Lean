module

public import AdmissiblePrescribable.PLTop.PLKit.PLOps
public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# The PL cone over a polygon, on a rectangle (C2♭)

Let `ℓ` be the polygon through `P 0, …, P N` at parameters `b 0 < ⋯ < b N`, and `c` an apex.
With `θ_i(t) = (t - b i) / (b (i+1) - b i)` and `f(θ, r) = max 0 (min (θ - r) (1 - r))`,

`coneRect b P c (t, r) = (1 - r) P 0 + r c + Σ_i f(θ_i t, r) (P (i+1) - P i)`

is PL in `(t, r)` (one global formula: no gluing), equals the polygon at `r = 0` and `c` at
`r = 1`, and lies in the cone from `c` over the polygon: on the slab of `t`, it is
`lineMap c x (1 - r)` for a point `x` of the polygon.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slab coordinate. -/
def slabθ (b : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ := (t - b i) / (b (i + 1) - b i)

/-- The weight of slab `i` at `(θ, r)`. -/
def slabW (θ r : ℝ) : ℝ := max 0 (min (θ - r) (1 - r))

/-- The polygon through `P 0, …, P N` at parameters `b`. -/
def polygon (N : ℕ) (b : ℕ → ℝ) (P : ℕ → E) (t : ℝ) : E :=
  P 0 + ∑ i ∈ Finset.range N, max 0 (min (slabθ b i t) 1) • (P (i + 1) - P i)

/-- The PL cone over the polygon from `c`. -/
def coneRect (N : ℕ) (b : ℕ → ℝ) (P : ℕ → E) (c : E) (x : ℝ × ℝ) : E :=
  (1 - x.2) • P 0 + x.2 • c + ∑ i ∈ Finset.range N, slabW (slabθ b i x.1) x.2 • (P (i + 1) - P i)

theorem coneRect_zero (N : ℕ) (b : ℕ → ℝ) (P : ℕ → E) (c : E) (t : ℝ) :
    coneRect N b P c (t, 0) = polygon N b P t := by
  simp [coneRect, polygon, slabW]

theorem coneRect_one (N : ℕ) (b : ℕ → ℝ) (P : ℕ → E) (c : E) (t : ℝ) :
    coneRect N b P c (t, 1) = c := by
  simp [coneRect, slabW]

theorem isPL_coneRect (N : ℕ) (b : ℕ → ℝ) (P : ℕ → E) (c : E) :
    TauCeti.IsPiecewiseAffineOn (coneRect N b P c) univ := by
  have ht : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × ℝ => x.1) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap univ
  have hr : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × ℝ => x.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap univ
  have hθ : ∀ i, TauCeti.IsPiecewiseAffineOn (fun x : ℝ × ℝ => slabθ b i x.1) univ := by
    intro i
    have := (ht.sub (TauCeti.isPiecewiseAffineOn_const (b i) _)).clm_comp
      ((b (i + 1) - b i)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    refine this.congr fun x _ => ?_
    simp [slabθ, div_eq_inv_mul]
  have h1r : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × ℝ => 1 - x.2) univ :=
    (TauCeti.isPiecewiseAffineOn_const 1 _).sub hr
  refine ((h1r.smul_const (P 0)).vadd (hr.smul_const c)).vadd
    (TauCeti.IsPiecewiseAffineOn.finset_sum _ fun i _ => ?_)
  exact ((TauCeti.isPiecewiseAffineOn_const 0 _).max (((hθ i).sub hr).min h1r)).smul_const _

section Slab

variable {N : ℕ} {b : ℕ → ℝ} (hb : ∀ i < N, b i < b (i + 1))
include hb

theorem mono_of_lt {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : b i ≤ b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hb j (by omega)).le

theorem slabθ_ge_one {i j : ℕ} (hij : i < j) (hj : j < N) {t : ℝ} (ht : b j ≤ t) :
    1 ≤ slabθ b i t := by
  have h1 := hb i (by omega)
  have h2 := mono_of_lt hb (show i + 1 ≤ j by omega) hj.le
  rw [slabθ, le_div_iff₀ (by linarith)]
  linarith

theorem slabθ_le_zero {i j : ℕ} (hij : j < i) (hi : i < N) {t : ℝ} (ht : t ≤ b (j + 1)) :
    slabθ b i t ≤ 0 := by
  have h1 := hb i hi
  have h2 := mono_of_lt hb (show j + 1 ≤ i by omega) hi.le
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- On slab `j`, the sum telescopes. -/
theorem sum_slab {j : ℕ} (hj : j < N) {t : ℝ} (ht : t ∈ Icc (b j) (b (j + 1))) (g : ℝ → ℝ)
    (h1 : ∀ θ, 1 ≤ θ → g θ = 1) (h0 : ∀ θ, θ ≤ 0 → g θ = 0) (P : ℕ → E) (κ : ℝ) :
    ∑ i ∈ Finset.range N, (κ * g (slabθ b i t)) • (P (i + 1) - P i) =
      κ • (P j - P 0) + (κ * g (slabθ b j t)) • (P (j + 1) - P j) := by
  classical
  have hterm : ∀ i ∈ Finset.range N, (κ * g (slabθ b i t)) • (P (i + 1) - P i) =
      (if i < j then κ • (P (i + 1) - P i) else 0) +
        (if i = j then (κ * g (slabθ b j t)) • (P (j + 1) - P j) else 0) := by
    intro i hi
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, hlt.ne, h1 _ (slabθ_ge_one hb hlt hj ht.1)]
    · simp
    · simp [hgt.ne', not_lt.2 hgt.le,
        h0 _ (slabθ_le_zero hb hgt (Finset.mem_range.1 hi) ht.2)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ j,
    ite_eq_left (Finset.mem_range.2 hj), ← Finset.sum_filter,
    show (Finset.range N).filter (· < j) = Finset.range j by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    ← Finset.smul_sum, Finset.sum_range_sub (fun i => P i) j]

theorem polygon_eq {j : ℕ} (hj : j < N) {t : ℝ} (ht : t ∈ Icc (b j) (b (j + 1))) (P : ℕ → E) :
    polygon N b P t = P j + slabθ b j t • (P (j + 1) - P j) := by
  have hθ : slabθ b j t ∈ Icc (0 : ℝ) 1 := by
    have := hb j hj
    constructor
    · exact div_nonneg (by linarith [ht.1]) (by linarith)
    · rw [slabθ, div_le_one (by linarith)]; linarith [ht.2]
  have := sum_slab hb hj ht (fun θ => max 0 (min θ 1))
    (fun θ h => by simp [min_eq_right h]) (fun θ h => by simp [h.trans zero_le_one, h]) P 1
  simp only [one_mul, one_smul] at this
  rw [polygon, this, max_eq_right (le_min hθ.1 zero_le_one), min_eq_left hθ.2]
  abel

/-- **The cone over the polygon.** -/
theorem coneRect_mem {j : ℕ} (hj : j < N) {t : ℝ} (ht : t ∈ Icc (b j) (b (j + 1))) (P : ℕ → E)
    (c : E) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    coneRect N b P c (t, r) ∈ coneOver c (polygon N b P '' Icc (b j) (b (j + 1))) := by
  have hbj := hb j hj
  set θ := slabθ b j t
  have hθ : θ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [ht.1]) (by linarith)
    · rw [show θ = slabθ b j t from rfl, slabθ, div_le_one (by linarith)]; linarith [ht.2]
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · refine ⟨polygon N b P (b j), ⟨b j, ⟨le_rfl, hbj.le⟩, rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [coneRect_one, AffineMap.lineMap_apply_zero]
  -- the weights on slab `j`
  have hsum := sum_slab hb hj ht (fun θ' => slabW θ' r / (1 - r))
    (fun θ' h => by
      simp only [slabW]
      rw [min_eq_right (by linarith), max_eq_right (by linarith), div_self (by linarith)])
    (fun θ' h => by
      simp only [slabW]
      rw [max_eq_left (le_trans (min_le_left _ _) (by linarith [hr.1])), zero_div]) P (1 - r)
  have hw : ∀ θ', (1 - r) * (slabW θ' r / (1 - r)) = slabW θ' r := fun θ' =>
    mul_div_cancel₀ _ (by linarith)
  simp only [hw] at hsum
  set μ := slabW θ r / (1 - r)
  have hμ : μ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (le_max_left _ _) (by linarith)
    · rw [div_le_one (by linarith)]
      exact max_le (by linarith) (min_le_right _ _)
  -- the point of the polygon
  set s := b j + μ * (b (j + 1) - b j)
  have hs : s ∈ Icc (b j) (b (j + 1)) := ⟨by nlinarith [hμ.1], by nlinarith [hμ.2]⟩
  have hθs : slabθ b j s = μ := by
    simp only [slabθ, s]
    field_simp
    ring
  refine ⟨polygon N b P s, ⟨s, hs, rfl⟩, 1 - r, ⟨by linarith, by linarith [hr.1]⟩, ?_⟩
  rw [polygon_eq hb hj hs, hθs, coneRect, hsum, AffineMap.lineMap_apply_module']
  have e : (1 - r) * μ = slabW θ r := mul_div_cancel₀ _ (by linarith)
  rw [← e]
  simp only [smul_add, smul_sub, sub_smul, one_smul, mul_smul]
  abel

end Slab

end AdmissiblePrescribable
