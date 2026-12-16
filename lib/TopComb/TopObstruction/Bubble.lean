module

public import TopComb.TopObstruction.Alternating
public import TopComb.TopObstruction.Extension

@[expose] public section

/-!
# Bubbles

Step 3 of the proof of Özaydin's theorem in arXiv:1605.05141, §3.2: a simplexwise linear map
`F = linMap y` is changed near finitely many points of faces with `m + 1` vertices so that the
obstruction cochain changes by a prescribed coboundary.

A *bubble* sits on a face `τ` (`m + 1` vertices) at a centre `c` in its relative interior. In the
coordinates `t = 1 - ∑_{u ∈ τ} p u` (the mass off `τ`) and `q = p|_τ - (∑_{u ∈ τ} p u) c`
(`dispL`), with `κ = clamp (t / ε)`, `N = clamp (2 ‖q‖₁ / r - 1)` and the weight
`w = 2 (1 - κ) (1 - N)` (`bwt`), the bubble adds `w • (q' / r - F p)` (`bterm`), where
`q' = ∑ᵤ q u • y (σ u)` for a permutation `σ` of `τ` (the identity or a transposition). Outside
the region `t < ε`, `‖q‖₁ < r` the weight vanishes. A family of bubbles (`Bubbles`) with `n τ`
bubbles on each face `τ` of a finite set `T`, centres `cen τ k` along a segment, and the
quantitative conditions `Bubbles.Good`, gives the map `Bubbles.map y = F + ∑ bubbles`. This file
proves:

* `Bubbles.Good.eq_of_active`: at a point of the simplex at most one bubble is active;
* `Bubbles.Good.lt_of_active`: an active bubble's face lies in the support of the point;
* `Bubbles.Good.eq_of_map_eq_zero`: in an active bubble the only zero is at `q = 0`, `t = ε / 2`;
* `Bubbles.map_pAct`, `Bubbles.continuous_map`, `Bubbles.Good.map_ne_zero`: equivariance,
  continuity, and no zeros on faces with at most `m + 1` vertices.
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

/-! ## Clamping to `[0, 1]` (`Set.projIcc 0 1`) -/

private theorem projIcc01_of_le_zero {s : ℝ} (h : s ≤ 0) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = 0 := by
  rw [Set.projIcc_of_le_left _ h]

private theorem projIcc01_of_one_le {s : ℝ} (h : 1 ≤ s) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = 1 := by
  rw [Set.projIcc_of_right_le _ h]

private theorem eq_of_projIcc01_eq {s a : ℝ} (h : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = a)
    (ha0 : 0 < a) (ha1 : a < 1) : s = a := by
  rcases le_or_gt s 0 with h0 | h0
  · rw [projIcc01_of_le_zero h0] at h
    linarith
  rcases le_or_gt 1 s with h1 | h1
  · rw [projIcc01_of_one_le h1] at h
    linarith
  rwa [Set.projIcc_of_mem _ ⟨h0.le, h1.le⟩] at h

/-! ## Mass, displacement, `ℓ¹` norm -/

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The mass of `p` on `τ`. -/
def massOn (τ : Finset U) (p : U → ℝ) : ℝ := ∑ u ∈ τ, p u

/-- The restriction to `τ`, as a linear map. -/
def restrL (τ : Finset U) : (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
  LinearMap.pi fun u => if u ∈ τ then LinearMap.proj u else 0

/-- The mass on `τ`, as a linear map. -/
def massL (τ : Finset U) : (U → ℝ) →ₗ[ℝ] ℝ := ∑ u ∈ τ, LinearMap.proj u

/-- The displacement `p|_τ - (∑_{u ∈ τ} p u) c`. -/
def dispL (τ : Finset U) (c : U → ℝ) : (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
  restrL τ - (massL τ).smulRight c

omit [Fintype U] [DecidableEq U] in
theorem massL_apply (τ : Finset U) (p : U → ℝ) : massL τ p = massOn τ p := by
  simp [massL, massOn, LinearMap.sum_apply]

omit [Fintype U] in
theorem dispL_apply (τ : Finset U) (c p : U → ℝ) (u : U) :
    dispL τ c p u = (if u ∈ τ then p u else 0) - massOn τ p * c u := by
  by_cases hu : u ∈ τ <;> simp [dispL, restrL, hu, massL_apply]

omit [Fintype U] [DecidableEq U] in
theorem continuous_massOn (τ : Finset U) : Continuous (massOn τ) :=
  continuous_finsetSum _ fun u _ => continuous_apply u

/-- The `ℓ¹` norm. -/
def l1 (q : U → ℝ) : ℝ := ∑ u, |q u|

omit [DecidableEq U] in
private theorem abs_le_l1 (q : U → ℝ) (u : U) : |q u| ≤ l1 q :=
  Finset.single_le_sum (f := fun v => |q v|) (fun v _ => abs_nonneg (q v)) (mem_univ u)

omit [DecidableEq U] in
theorem continuous_l1 : Continuous (l1 : (U → ℝ) → ℝ) :=
  continuous_finsetSum _ fun u _ => (continuous_apply u).abs

theorem one_sub_massOn {p : U → ℝ} (hp1 : ∑ u, p u = 1) (τ : Finset U) :
    1 - massOn τ p = ∑ u ∈ τᶜ, p u := by
  rw [← hp1, ← Finset.sum_add_sum_compl τ p, massOn]
  ring

theorem le_one_sub_massOn {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {τ : Finset U} {u : U} (hu : u ∉ τ) : p u ≤ 1 - massOn τ p := by
  rw [one_sub_massOn hp1]
  exact Finset.single_le_sum (fun v _ => hp0 v) (mem_compl.2 hu)

/-! ## The linear map of vertex values -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `linMap y` as a linear map. -/
def linMapL (y : U → V) : (U → ℝ) →ₗ[ℝ] V := ∑ u, (LinearMap.proj u).smulRight (y u)

omit [DecidableEq U] in
theorem linMapL_apply (y : U → V) (p : U → ℝ) : linMapL y p = linMap y p := by
  simp [linMapL, linMap, LinearMap.sum_apply]

omit [DecidableEq U] in
theorem continuous_linMap (y : U → V) : Continuous (linMap y) :=
  continuous_finsetSum _ fun u _ => (continuous_apply u).smul continuous_const

omit [DecidableEq U] in
theorem linMap_comp_perm (y : U → V) (σ : Equiv.Perm U) (q : U → ℝ) :
    linMap (fun u => y (σ u)) q = linMap y fun u => q (σ.symm u) := by
  unfold linMap
  rw [← Equiv.sum_comp σ (fun u => q (σ.symm u) • y u)]
  simp

omit [DecidableEq U] in
theorem linMap_pAct {G : Type*} [Group G] [MulAction G U] (ρ : G →* (V ≃L[ℝ] V)) {y : U → V}
    (hy : ∀ (g : G) u, y (g • u) = ρ g (y u)) (g : G) (q : U → ℝ) :
    linMap y (AKS.pAct g q) = ρ g (linMap y q) := by
  unfold linMap AKS.pAct
  rw [map_sum]
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun v => ?_).symm
  simp [hy]

/-! ## One bubble -/

/-- The weight `2 (1 - κ) (1 - N)` of a bubble. -/
def bwt (τ : Finset U) (c : U → ℝ) (ε r : ℝ) (p : U → ℝ) : ℝ :=
  2 * (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - massOn τ p) / ε) : ℝ)) *
    (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * l1 (dispL τ c p) / r - 1) : ℝ))

/-- The term added by a bubble. -/
def bterm (y : U → V) (σ : Equiv.Perm U) (τ : Finset U) (c : U → ℝ) (ε r : ℝ) (p : U → ℝ) :
    V :=
  bwt τ c ε r p • ((1 / r) • linMap (fun u => y (σ u)) (dispL τ c p) - linMap y p)

theorem continuous_bterm (y : U → V) (σ : Equiv.Perm U) (τ : Finset U) (c : U → ℝ) (ε r : ℝ) :
    Continuous (bterm y σ τ c ε r) := by
  have hd : Continuous (dispL τ c) := LinearMap.continuous_of_finiteDimensional _
  have hw : Continuous (bwt τ c ε r) := by
    have hc : Continuous fun s : ℝ => (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    unfold bwt
    exact (continuous_const.mul (continuous_const.sub (hc.comp
      ((continuous_const.sub (continuous_massOn τ)).div_const _)))).mul
      (continuous_const.sub (hc.comp
        (((continuous_const.mul (continuous_l1.comp hd)).div_const _).sub continuous_const)))
  exact hw.smul ((continuous_const.smul ((continuous_linMap _).comp hd)).sub
    (continuous_linMap _))

theorem bwt_eq_zero {τ : Finset U} {c : U → ℝ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {p : U → ℝ} (h : ¬ (1 - massOn τ p < ε ∧ l1 (dispL τ c p) < r)) : bwt τ c ε r p = 0 := by
  unfold bwt
  rcases not_and_or.1 h with h | h
  · rw [projIcc01_of_one_le ((one_le_div hε).2 (not_lt.1 h))]
    ring
  · have : 1 ≤ 2 * l1 (dispL τ c p) / r - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hr]
      linarith [not_lt.1 h]
    rw [projIcc01_of_one_le this]
    ring

/-! ## Families of bubbles -/

/-- A family of bubbles: `n τ` bubbles on each face `τ ∈ T`, centred on a segment from the
barycentre towards `v₁ τ`, with the transposition of `v₁ τ` and `v₂ τ` if `flip τ`. -/
structure Bubbles (U : Type*) where
  T : Finset (Finset U)
  n : Finset U → ℕ
  flip : Finset U → Bool
  v₁ : Finset U → U
  v₂ : Finset U → U
  h : ℝ
  ε : ℝ
  r : ℝ

namespace Bubbles

variable (B : Bubbles U)

/-- The permutation of the bubbles on `τ`. -/
def perm (τ : Finset U) : Equiv.Perm U :=
  if B.flip τ then Equiv.swap (B.v₁ τ) (B.v₂ τ) else 1

/-- The centre of the `k`-th bubble on `τ`. -/
def cen (τ : Finset U) (k : ℕ) : U → ℝ := fun u =>
  if u ∈ τ then (1 - B.h * k) / τ.card + (if u = B.v₁ τ then B.h * k else 0) else 0

/-- The index set of the bubbles. -/
def idx : Finset (Σ _ : Finset U, ℕ) := B.T.sigma fun τ => range (B.n τ)

/-- The bubble `d` is active at `p`. -/
def Active (d : Σ _ : Finset U, ℕ) (p : U → ℝ) : Prop :=
  1 - massOn d.1 p < B.ε ∧ l1 (dispL d.1 (B.cen d.1 d.2) p) < B.r

/-- The term of the bubble `d`. -/
def term (y : U → V) (d : Σ _ : Finset U, ℕ) (p : U → ℝ) : V :=
  bterm y (B.perm d.1) d.1 (B.cen d.1 d.2) B.ε B.r p

/-- The simplexwise linear map with the bubbles inserted. -/
def map (y : U → V) (p : U → ℝ) : V :=
  linMap y p + ∑ d ∈ B.idx, B.term y d p

/-- The quantitative conditions on a family of bubbles. -/
structure Good (m : ℕ) : Prop where
  one_le : 1 ≤ m
  card : ∀ τ ∈ B.T, τ.card = m + 1
  v₁_mem : ∀ τ ∈ B.T, B.v₁ τ ∈ τ
  v₂_mem : ∀ τ ∈ B.T, B.v₂ τ ∈ τ
  v_ne : ∀ τ ∈ B.T, B.v₁ τ ≠ B.v₂ τ
  h_pos : 0 < B.h
  h_le : ∀ τ ∈ B.T, B.h * B.n τ ≤ 1 / 2
  r_pos : 0 < B.r
  r_le : B.r ≤ 1 / (8 * ((m : ℝ) + 1))
  r_le_h : B.r ≤ B.h / 16
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / (8 * ((m : ℝ) + 1))

variable {B}

omit [Fintype U] [DecidableEq U] in
theorem mem_idx {d : Σ _ : Finset U, ℕ} : d ∈ B.idx ↔ d.1 ∈ B.T ∧ d.2 < B.n d.1 := by
  simp [idx]

omit [Fintype U] in
theorem cen_of_notMem {τ : Finset U} (k : ℕ) {u : U} (hu : u ∉ τ) : B.cen τ k u = 0 := by
  simp [cen, hu]

omit [Fintype U] in
theorem perm_mem {τ : Finset U} {m : ℕ} (hB : B.Good m) (hτ : τ ∈ B.T) {u : U} (hu : u ∈ τ) :
    B.perm τ u ∈ τ := by
  unfold perm
  split_ifs
  · rw [Equiv.swap_apply_def]
    split_ifs
    · exact hB.v₂_mem τ hτ
    · exact hB.v₁_mem τ hτ
    · exact hu
  · exact hu

omit [Fintype U] in
theorem perm_symm_mem {τ : Finset U} {m : ℕ} (hB : B.Good m) (hτ : τ ∈ B.T) {u : U}
    (hu : u ∈ τ) : (B.perm τ).symm u ∈ τ := by
  unfold perm
  split_ifs
  · rw [Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs
    · exact hB.v₂_mem τ hτ
    · exact hB.v₁_mem τ hτ
    · exact hu
  · exact hu

section Good

variable {m : ℕ} (hB : B.Good m)
include hB

omit [Fintype U] [DecidableEq U] in
theorem Good.hk {d : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) : B.h * d.2 ≤ 1 / 2 := by
  have hd' := mem_idx.1 hd
  refine le_trans ?_ (hB.h_le _ hd'.1)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd'.2.le) hB.h_pos.le

omit [Fintype U] in
theorem Good.cen_ge {d : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) {u : U} (hu : u ∈ d.1) :
    1 / (2 * ((m : ℝ) + 1)) ≤ B.cen d.1 d.2 u := by
  have hk := hB.hk hd
  have hc : ((d.1.card : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [hB.card _ (mem_idx.1 hd).1]
    push_cast
    ring
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h0 : 0 ≤ (if u = B.v₁ d.1 then B.h * d.2 else 0) := by
    split_ifs
    · exact mul_nonneg hB.h_pos.le (Nat.cast_nonneg _)
    · exact le_rfl
  simp only [cen, hu, ↓reduceIte, hc]
  have : 1 / (2 * ((m : ℝ) + 1)) ≤ (1 - B.h * d.2) / ((m : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) hm]
    nlinarith
  linarith

omit [Fintype U] in
theorem Good.massOn_cen {d : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) :
    massOn d.1 (B.cen d.1 d.2) = 1 := by
  have hτ := (mem_idx.1 hd).1
  have hc : ((d.1.card : ℕ) : ℝ) ≠ 0 := by
    rw [hB.card _ hτ]
    positivity
  unfold massOn cen
  rw [Finset.sum_congr rfl fun u hu => by rw [ite_eq_left hu], Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_ite_eq' d.1 (B.v₁ d.1), ite_eq_left (hB.v₁_mem _ hτ), nsmul_eq_mul]
  field_simp
  ring

omit [Fintype U] in
theorem Good.massOn_dispL {d : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) (p : U → ℝ) :
    massOn d.1 (dispL d.1 (B.cen d.1 d.2) p) = 0 := by
  unfold massOn
  rw [Finset.sum_congr rfl fun u hu => by rw [dispL_apply, ite_eq_left hu], Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  change massOn d.1 p - massOn d.1 p * massOn d.1 (B.cen d.1 d.2) = 0
  rw [hB.massOn_cen hd]
  ring

omit hB [Fintype U] in
theorem dispL_cen_of_notMem {d : Σ _ : Finset U, ℕ} (p : U → ℝ) {u : U} (hu : u ∉ d.1) :
    dispL d.1 (B.cen d.1 d.2) p u = 0 := by
  rw [dispL_apply, ite_eq_right hu, cen_of_notMem _ hu]
  ring

omit [Fintype U] [DecidableEq U] in
theorem Good.ε_le_half : B.ε ≤ 1 / 8 := by
  have := hB.ε_le
  have h1 : 1 / (8 * ((m : ℝ) + 1)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  linarith

/-- **An active bubble's face lies in the support**, with mass more than `ε` at each vertex. -/
theorem Good.lt_of_active {d : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) {p : U → ℝ}
    (ha : B.Active d p) {u : U} (hu : u ∈ d.1) : B.ε < p u := by
  obtain ⟨ht, hq⟩ := ha
  have hc := hB.cen_ge hd hu
  have hpu : p u = dispL d.1 (B.cen d.1 d.2) p u + massOn d.1 p * B.cen d.1 d.2 u := by
    rw [dispL_apply, ite_eq_left hu]
    ring
  have hq' : -B.r < dispL d.1 (B.cen d.1 d.2) p u :=
    neg_lt_of_abs_lt ((abs_le_l1 _ u).trans_lt hq)
  have hε := hB.ε_le
  have hε8 := hB.ε_le_half
  have hr := hB.r_le
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmass : 1 / 2 ≤ massOn d.1 p := by linarith
  have hprod : 1 / 2 * (1 / (2 * ((m : ℝ) + 1))) ≤ massOn d.1 p * B.cen d.1 d.2 u :=
    mul_le_mul hmass hc (by positivity) (by linarith)
  have heq : 1 / 2 * (1 / (2 * ((m : ℝ) + 1))) = 2 * (1 / (8 * ((m : ℝ) + 1))) := by
    field_simp
    ring
  linarith

/-- **At most one bubble is active** at a point of the simplex. -/
theorem Good.eq_of_active {d d' : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) (hd' : d' ∈ B.idx)
    {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1) (ha : B.Active d p)
    (ha' : B.Active d' p) : d = d' := by
  obtain ⟨τ, k⟩ := d
  obtain ⟨τ', k'⟩ := d'
  by_cases hττ : τ = τ'
  · subst hττ
    by_contra hkk
    have hkk' : k ≠ k' := fun h => hkk (by rw [h])
    have hτ := (mem_idx.1 hd).1
    set v := B.v₁ τ
    have hv : v ∈ τ := hB.v₁_mem τ hτ
    have hc : ((τ.card : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [hB.card _ hτ]
      push_cast
      ring
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    -- the difference of the two displacements at `v`
    have hD : dispL τ (B.cen τ k) p v - dispL τ (B.cen τ k') p v =
        massOn τ p * (B.h * ((k' : ℝ) - k) * ((m : ℝ) / ((m : ℝ) + 1))) := by
      simp only [dispL_apply, ite_eq_left hv, cen, ↓reduceIte, hc, v]
      field_simp
      ring
    have h1 : 1 ≤ |(k' : ℝ) - k| := by
      rcases Nat.lt_or_gt_of_ne hkk' with h | h
      · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hmm : 1 / 2 ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hm]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hB.one_le
      linarith
    have hmass : 1 / 2 ≤ massOn τ p := by
      have := ha.1
      have := hB.ε_le_half
      linarith
    have hlow : B.h / 4 ≤ |dispL τ (B.cen τ k) p v - dispL τ (B.cen τ k') p v| := by
      rw [hD, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < massOn τ p),
        abs_of_pos hB.h_pos, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1))]
      have hh := hB.h_pos
      have e1 : B.h ≤ B.h * |(k' : ℝ) - k| := le_mul_of_one_le_right hh.le h1
      have e2 : B.h / 2 ≤ B.h * |(k' : ℝ) - k| * ((m : ℝ) / ((m : ℝ) + 1)) := by
        nlinarith
      nlinarith
    have hup : |dispL τ (B.cen τ k) p v - dispL τ (B.cen τ k') p v| < 2 * B.r := by
      refine (abs_sub _ _).trans_lt ?_
      have := (abs_le_l1 _ v).trans_lt ha.2
      have := (abs_le_l1 _ v).trans_lt ha'.2
      simp only at *
      linarith
    have := hB.r_le_h
    have := hB.h_pos
    linarith
  · exfalso
    have hτ := (mem_idx.1 hd).1
    have hτ' := (mem_idx.1 hd').1
    have hns : ¬ τ ⊆ τ' := fun hs => hττ (Finset.eq_of_subset_of_card_le hs
      (by rw [hB.card _ hτ, hB.card _ hτ']))
    obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hns
    have h1 := hB.lt_of_active hd ha hu
    have h2 := le_one_sub_massOn hp0 hp1 hu'
    have h3 := ha'.1
    simp only at h1 h3
    linarith

variable (y : U → V)

theorem Good.term_eq_zero {d : Σ _ : Finset U, ℕ} {p : U → ℝ} (h : ¬ B.Active d p) :
    B.term y d p = 0 := by
  unfold term bterm
  rw [bwt_eq_zero hB.ε_pos hB.r_pos h, zero_smul]

theorem Good.map_eq_of_active {d : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) {p : U → ℝ}
    (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1) (ha : B.Active d p) :
    B.map y p = linMap y p + B.term y d p := by
  unfold map
  rw [Finset.sum_eq_single d (fun d' hd' hne => hB.term_eq_zero y fun ha' =>
    hne (hB.eq_of_active hd hd' hp0 hp1 ha ha').symm) (fun h => absurd hd h)]

theorem Good.map_eq_of_forall {p : U → ℝ} (h : ∀ d ∈ B.idx, ¬ B.Active d p) :
    B.map y p = linMap y p := by
  unfold map
  rw [Finset.sum_eq_zero fun d hd => hB.term_eq_zero y (h d hd), add_zero]

omit hB in
/-- The functional `ℓ` (equal to `1` on the values at `τ`) is positive near `τ`. -/
theorem pos_of_one_sub_massOn_le {τ : Finset U} {ℓ : V →ₗ[ℝ] ℝ}
    (hℓ : ∀ u ∈ τ, ℓ (y u) = 1) {ε : ℝ} (hε : ε * (1 + ∑ u, |ℓ (y u)|) < 1) {p : U → ℝ}
    (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1) (ht : 1 - massOn τ p ≤ ε) :
    0 < ℓ (linMap y p) := by
  set t := 1 - massOn τ p with htdef
  set M := ∑ u, |ℓ (y u)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun u _ => abs_nonneg _
  have ht0 : 0 ≤ t := by
    rw [htdef, one_sub_massOn hp1]
    exact Finset.sum_nonneg fun u _ => hp0 u
  have hsplit : ℓ (linMap y p) = massOn τ p + ∑ u ∈ τᶜ, p u * ℓ (y u) := by
    unfold linMap massOn
    rw [map_sum, ← Finset.sum_add_sum_compl τ]
    congr 1
    · exact Finset.sum_congr rfl fun u hu => by rw [map_smul, hℓ u hu, smul_eq_mul, mul_one]
    · exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  have hbound : -(t * M) ≤ ∑ u ∈ τᶜ, p u * ℓ (y u) := by
    have h1 : ∀ u ∈ τᶜ, -(t * |ℓ (y u)|) ≤ p u * ℓ (y u) := by
      intro u hu
      have hpu : p u ≤ t := le_one_sub_massOn hp0 hp1 (mem_compl.1 hu)
      have h2 : -(p u * |ℓ (y u)|) ≤ p u * ℓ (y u) := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _) (hp0 u)
      have h3 : p u * |ℓ (y u)| ≤ t * |ℓ (y u)| := mul_le_mul_of_nonneg_right hpu (abs_nonneg _)
      linarith
    have h4 : -(t * M) ≤ ∑ u ∈ τᶜ, -(t * |ℓ (y u)|) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun u => abs_nonneg _)
        ht0
    exact h4.trans (Finset.sum_le_sum h1)
  have : t * (1 + M) ≤ ε * (1 + M) := mul_le_mul_of_nonneg_right ht (by linarith)
  have hmass : massOn τ p = 1 - t := by rw [htdef]; ring
  rw [hsplit, hmass]
  nlinarith

/-- **The zero of an active bubble** is at `q = 0`, `t = ε / 2`. -/
theorem Good.eq_of_map_eq_zero {d : Σ _ : Finset U, ℕ} (hd : d ∈ B.idx) {p : U → ℝ}
    (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1) (ha : B.Active d p)
    (hind : ∀ q : U → ℝ, (∀ u, u ∉ d.1 → q u = 0) → linMap y q = 0 → q = 0)
    {ℓ : V →ₗ[ℝ] ℝ} (hℓ : ∀ u ∈ d.1, ℓ (y u) = 1) (hℓp : 0 < ℓ (linMap y p))
    (h0 : B.map y p = 0) :
    dispL d.1 (B.cen d.1 d.2) p = 0 ∧ 1 - massOn d.1 p = B.ε / 2 := by
  have hτ := (mem_idx.1 hd).1
  rw [hB.map_eq_of_active y hd hp0 hp1 ha] at h0
  set q := dispL d.1 (B.cen d.1 d.2) p with hqdef
  set w := bwt d.1 (B.cen d.1 d.2) B.ε B.r p with hw
  have h0' : (1 - w) • linMap y p + (w / B.r) • linMap (fun u => y (B.perm d.1 u)) q = 0 := by
    have : B.term y d p = w • ((1 / B.r) • linMap (fun u => y (B.perm d.1 u)) q - linMap y p) :=
      rfl
    rw [this] at h0
    rw [← h0, smul_sub, smul_smul, sub_smul, one_smul]
    rw [show w * (1 / B.r) = w / B.r by ring]
    abel
  -- `ℓ` kills the displacement term
  have hℓq : ℓ (linMap (fun u => y (B.perm d.1 u)) q) = 0 := by
    have hterm : ∀ u, ℓ (q u • y (B.perm d.1 u)) = q u := by
      intro u
      by_cases hu : u ∈ d.1
      · rw [map_smul, hℓ _ (perm_mem hB hτ hu), smul_eq_mul, mul_one]
      · have : q u = 0 := dispL_cen_of_notMem (B := B) p hu
        rw [this, zero_smul, map_zero]
    unfold linMap
    rw [map_sum, Finset.sum_congr rfl fun u _ => hterm u, ← Finset.sum_add_sum_compl d.1,
      Finset.sum_eq_zero (s := d.1ᶜ) fun u hu =>
        (dispL_cen_of_notMem (B := B) p (mem_compl.1 hu) : q u = 0), add_zero]
    exact hB.massOn_dispL hd p
  have hw1 : w = 1 := by
    have := congrArg ℓ h0'
    rw [map_add, map_smul, map_smul, hℓq, smul_zero, add_zero, map_zero, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hℓp.ne'
  rw [hw1, sub_self, zero_smul, zero_add] at h0'
  have hq0 : q = 0 := by
    have h1 : linMap (fun u => y (B.perm d.1 u)) q = 0 := by
      rcases smul_eq_zero.1 h0' with h | h
      · exact absurd h (by have := hB.r_pos; positivity)
      · exact h
    rw [linMap_comp_perm] at h1
    have h2 := hind _ (fun u hu => dispL_cen_of_notMem (B := B) p fun h => hu
      (by simpa using perm_mem hB hτ h)) h1
    funext u
    have := congrFun h2 (B.perm d.1 u)
    simpa using this
  refine ⟨hq0, ?_⟩
  -- solve for `t`
  have hN : (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * l1 q / B.r - 1) : ℝ) = 0 := by
    rw [hq0]
    exact projIcc01_of_le_zero (by simp [l1])
  have hκ : (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - massOn d.1 p) / B.ε) : ℝ) = 1 / 2 := by
    have : w = 2 * (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - massOn d.1 p) / B.ε) : ℝ)) *
        (1 - 0) := by
      rw [hw, bwt, ← hqdef, hN]
    rw [hw1] at this
    linarith
  have := eq_of_projIcc01_eq hκ (by norm_num) (by norm_num)
  have hε := hB.ε_pos
  field_simp at this
  linarith

end Good

/-! ## Equivariance and continuity -/

section Equivariance

variable {G : Type*} [Group G] [MulAction G U]

omit [Fintype U] [DecidableEq U] in
theorem massOn_fAct (g : G) (τ : Finset U) (p : U → ℝ) :
    massOn (AKS.fAct g τ) (AKS.pAct g p) = massOn τ p := by
  simp [massOn, AKS.fAct, AKS.pAct, Finset.sum_map]

omit [DecidableEq U] in
theorem l1_pAct (g : G) (q : U → ℝ) : l1 (AKS.pAct g q) = l1 q :=
  Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl

omit [Fintype U] in
theorem dispL_fAct (g : G) (τ : Finset U) (c p : U → ℝ) :
    dispL (AKS.fAct g τ) (AKS.pAct g c) (AKS.pAct g p) = AKS.pAct g (dispL τ c p) := by
  funext u
  rw [dispL_apply, massOn_fAct]
  simp only [AKS.mem_fAct, AKS.pAct, dispL_apply]

omit [Fintype U] in
theorem cen_fAct {g : G} {τ : Finset U} (hv₁ : B.v₁ (AKS.fAct g τ) = g • B.v₁ τ) (k : ℕ) :
    B.cen (AKS.fAct g τ) k = AKS.pAct g (B.cen τ k) := by
  funext u
  have hiff : u = g • B.v₁ τ ↔ g⁻¹ • u = B.v₁ τ :=
    ⟨fun h => by rw [h, inv_smul_smul], fun h => by rw [← h, smul_inv_smul]⟩
  simp only [cen, AKS.pAct, AKS.mem_fAct, AKS.card_fAct, hv₁]
  by_cases hv : g⁻¹ • u = B.v₁ τ
  · rw [ite_eq_left (hiff.2 hv), ite_eq_left hv]
  · rw [ite_eq_right (fun h => hv (hiff.1 h)), ite_eq_right hv]

omit [Fintype U] in
theorem perm_fAct {g : G} {τ : Finset U} (hfl : B.flip (AKS.fAct g τ) = B.flip τ)
    (hv₁ : B.v₁ (AKS.fAct g τ) = g • B.v₁ τ) (hv₂ : B.v₂ (AKS.fAct g τ) = g • B.v₂ τ) (v : U) :
    B.perm (AKS.fAct g τ) (g • v) = g • B.perm τ v := by
  unfold perm
  rw [hfl, hv₁, hv₂]
  split_ifs
  · exact ((MulAction.injective g).map_swap _ _ _).symm
  · rfl

omit [DecidableEq U] in
theorem linMap_pAct' (ρ : G →* (V ≃L[ℝ] V)) {y y' : U → V} {g : G}
    (hy : ∀ v, y (g • v) = ρ g (y' v)) (q : U → ℝ) :
    linMap y (AKS.pAct g q) = ρ g (linMap y' q) := by
  unfold linMap AKS.pAct
  rw [map_sum]
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun v => ?_).symm
  simp [hy]

theorem term_fAct (ρ : G →* (V ≃L[ℝ] V)) {y : U → V} (hy : ∀ (g : G) u, y (g • u) = ρ g (y u))
    {g : G} {τ : Finset U} (hfl : B.flip (AKS.fAct g τ) = B.flip τ)
    (hv₁ : B.v₁ (AKS.fAct g τ) = g • B.v₁ τ) (hv₂ : B.v₂ (AKS.fAct g τ) = g • B.v₂ τ) (k : ℕ)
    (p : U → ℝ) :
    B.term y ⟨AKS.fAct g τ, k⟩ (AKS.pAct g p) = ρ g (B.term y ⟨τ, k⟩ p) := by
  unfold term bterm bwt
  simp only
  rw [cen_fAct hv₁, massOn_fAct, dispL_fAct, l1_pAct, linMap_pAct' ρ (fun v => hy g v),
    linMap_pAct' ρ (y' := fun u => y (B.perm τ u)) (fun v => by
      rw [perm_fAct hfl hv₁ hv₂, hy]), map_smul, map_sub, map_smul]

/-- **Equivariance** of the map with bubbles. -/
theorem map_pAct (ρ : G →* (V ≃L[ℝ] V)) {y : U → V} (hy : ∀ (g : G) u, y (g • u) = ρ g (y u))
    (hT : ∀ (g : G) τ, AKS.fAct g τ ∈ B.T ↔ τ ∈ B.T)
    (hn : ∀ (g : G), ∀ τ ∈ B.T, B.n (AKS.fAct g τ) = B.n τ)
    (hfl : ∀ (g : G), ∀ τ ∈ B.T, B.flip (AKS.fAct g τ) = B.flip τ)
    (hv₁ : ∀ (g : G), ∀ τ ∈ B.T, B.v₁ (AKS.fAct g τ) = g • B.v₁ τ)
    (hv₂ : ∀ (g : G), ∀ τ ∈ B.T, B.v₂ (AKS.fAct g τ) = g • B.v₂ τ) (g : G) (p : U → ℝ) :
    B.map y (AKS.pAct g p) = ρ g (B.map y p) := by
  unfold map
  rw [map_add, linMap_pAct ρ hy, map_sum]
  congr 1
  refine (Finset.sum_nbij' (fun d => ⟨AKS.fAct g d.1, d.2⟩) (fun d => ⟨AKS.fAct g⁻¹ d.1, d.2⟩)
    ?_ ?_ ?_ ?_ ?_).symm
  · intro d hd
    rw [mem_idx] at hd ⊢
    exact ⟨(hT g _).2 hd.1, by rw [hn g _ hd.1]; exact hd.2⟩
  · intro d hd
    rw [mem_idx] at hd ⊢
    have h1 : AKS.fAct g⁻¹ d.1 ∈ B.T := (hT g⁻¹ _).2 hd.1
    refine ⟨h1, ?_⟩
    have := hn g _ h1
    rw [← AKS.fAct_mul, mul_inv_cancel, AKS.fAct_one] at this
    simp only
    rw [← this]
    exact hd.2
  · intro d _
    simp [AKS.fAct_inv_fAct]
  · intro d _
    simp only
    rw [← AKS.fAct_mul, mul_inv_cancel, AKS.fAct_one]
  · intro d hd
    have hτ := (mem_idx.1 hd).1
    exact (term_fAct ρ hy (hfl g _ hτ) (hv₁ g _ hτ) (hv₂ g _ hτ) d.2 p).symm

theorem continuous_map (y : U → V) : Continuous (B.map y) :=
  (continuous_linMap y).add (continuous_finsetSum _ fun _ _ => continuous_bterm _ _ _ _ _ _)

end Equivariance

/-- **No zeros on the faces with at most `m + 1` vertices.** -/
theorem Good.map_ne_zero {m : ℕ} (hB : B.Good m) {y : U → V} {p : U → ℝ} (hp0 : ∀ u, 0 ≤ p u)
    (hp1 : ∑ u, p u = 1) (hcard : (supp p).card ≤ m + 1) (hF : linMap y p ≠ 0)
    (hind : ∀ τ ∈ B.T, ∀ q : U → ℝ, (∀ u, u ∉ τ → q u = 0) → linMap y q = 0 → q = 0)
    (hℓ : ∀ τ ∈ B.T, ∃ ℓ : V →ₗ[ℝ] ℝ, (∀ u ∈ τ, ℓ (y u) = 1) ∧
      B.ε * (1 + ∑ u, |ℓ (y u)|) < 1) :
    B.map y p ≠ 0 := by
  by_cases h : ∃ d ∈ B.idx, B.Active d p
  · obtain ⟨d, hd, ha⟩ := h
    have hτ := (mem_idx.1 hd).1
    have hsub : d.1 ⊆ supp p := fun u hu =>
      mem_supp.2 (ne_of_gt (hB.ε_pos.trans (hB.lt_of_active hd ha hu)))
    have heq : d.1 = supp p :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hB.card _ hτ]; exact hcard)
    have hmass : massOn d.1 p = 1 := by
      rw [heq, massOn, supp, Finset.sum_filter_ne_zero, hp1]
    obtain ⟨ℓ, hℓ1, hℓε⟩ := hℓ _ hτ
    have hpos := pos_of_one_sub_massOn_le y hℓ1 hℓε hp0 hp1
      (by rw [hmass, sub_self]; exact hB.ε_pos.le)
    intro h0
    have := (hB.eq_of_map_eq_zero y hd hp0 hp1 ha (hind _ hτ) hℓ1 hpos h0).2
    rw [hmass, sub_self] at this
    linarith [hB.ε_pos]
  · push Not at h
    rw [hB.map_eq_of_forall y h]
    exact hF

end Bubbles

end TopComb.TopObstruction
