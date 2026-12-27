module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Convex.Topology
public import TopComb.ManyMeasures.ConvexPartition

/-!
# Convex fans

Let `e₁, e₂` be orthonormal vectors of a real inner product space `E` and let `a` be a point. The
affine subspace `A = {x | ⟪x - a, e₁⟫ = ⟪x - a, e₂⟫ = 0}` has codimension two. For an angle `θ`,
`halfHyperplane a e₁ e₂ θ` is the closed half-hyperplane bounded by `A` in the direction
`cos θ • e₁ + sin θ • e₂`, and `sector a e₁ e₂ α β` is the union of these half-hyperplanes for
`α ≤ θ ≤ β`.

A *convex `n`-fan* (`IsConvexFan`) consists of the `n` sectors between consecutive half-hyperplanes
for angles `θ₀ < θ₁ < … < θₙ = θ₀ + 2π` whose differences are at most `π`.

* `mem_sector_iff`: for `0 < β - α ≤ π` the sector is the intersection of two closed half-spaces.
* `IsConvexFan.isConvexPartition`: the parts of a convex fan form a convex partition of `E`.

Convex fans are used in P. V. M. Blagojević, N. Palić, P. Soberón, G. M. Ziegler, *Cutting a part
from many measures*, arXiv:1710.05118, Theorem 1.3, without a formal definition; `IsConvexFan` is
the usual meaning of the word.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped RealInnerProductSpace Topology

namespace TopComb.ManyMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a e₁ e₂ x : E} {α β θ : ℝ}

/-- The closed half-hyperplane bounded by the affine subspace
`{x | ⟪x - a, e₁⟫ = ⟪x - a, e₂⟫ = 0}` in the direction `cos θ • e₁ + sin θ • e₂`. -/
def halfHyperplane (a e₁ e₂ : E) (θ : ℝ) : Set E :=
  {x | ∃ r : ℝ, 0 ≤ r ∧ ⟪x - a, e₁⟫ = r * cos θ ∧ ⟪x - a, e₂⟫ = r * sin θ}

/-- The closed sector swept out by the half-hyperplanes with angles between `α` and `β`. -/
def sector (a e₁ e₂ : E) (α β : ℝ) : Set E :=
  ⋃ θ ∈ Icc α β, halfHyperplane a e₁ e₂ θ

/-- A *convex `n`-fan*: the `n` closed sectors between cyclically consecutive half-hyperplanes that
are bounded by a common affine subspace of codimension two, where all angles are at most `π`
(as in arXiv:1710.05118, Theorem 1.3). The affine subspace is `{x | ⟪x - a, e₁⟫ = ⟪x - a, e₂⟫ = 0}` for orthonormal
vectors `e₁, e₂`. -/
def IsConvexFan {n : ℕ} (C : Fin n → Set E) : Prop :=
  ∃ (a e₁ e₂ : E) (θ : Fin (n + 1) → ℝ), Orthonormal ℝ ![e₁, e₂] ∧ StrictMono θ ∧
    θ (Fin.last n) = θ 0 + 2 * π ∧ (∀ i : Fin n, θ i.succ - θ i.castSucc ≤ π) ∧
    ∀ i : Fin n, C i = sector a e₁ e₂ (θ i.castSucc) (θ i.succ)

/-- The signed distance to the hyperplane that contains the half-hyperplane with angle `θ`. It is
positive for the directions with angles between `θ` and `θ + π`. -/
def fanSide (a e₁ e₂ : E) (θ : ℝ) (x : E) : ℝ :=
  ⟪x - a, e₂⟫ * cos θ - ⟪x - a, e₁⟫ * sin θ

theorem mem_sector : x ∈ sector a e₁ e₂ α β ↔ ∃ θ, (α ≤ θ ∧ θ ≤ β) ∧
    ∃ r : ℝ, 0 ≤ r ∧ ⟪x - a, e₁⟫ = r * cos θ ∧ ⟪x - a, e₂⟫ = r * sin θ := by
  simp only [sector, halfHyperplane, mem_iUnion, mem_ofPred_eq, mem_Icc, exists_prop]

/-- The common boundary of the half-hyperplanes is contained in every sector. -/
theorem mem_sector_of_inner_eq_zero (h : α ≤ β) (h₁ : ⟪x - a, e₁⟫ = 0) (h₂ : ⟪x - a, e₂⟫ = 0) :
    x ∈ sector a e₁ e₂ α β :=
  mem_sector.mpr ⟨α, ⟨le_rfl, h⟩, 0, le_rfl, by simpa using h₁, by simpa using h₂⟩

theorem fanSide_eq {r : ℝ} (h₁ : ⟪x - a, e₁⟫ = r * cos θ) (h₂ : ⟪x - a, e₂⟫ = r * sin θ) :
    fanSide a e₁ e₂ α x = r * sin (θ - α) := by
  rw [fanSide, h₁, h₂, sin_sub]
  ring

@[fun_prop]
theorem continuous_fanSide (a e₁ e₂ : E) (θ : ℝ) : Continuous (fanSide a e₁ e₂ θ) := by
  unfold fanSide
  fun_prop

/-- Polar coordinates with an angle in a prescribed half-open interval of length `2π`. -/
theorem exists_polar (α x y : ℝ) :
    ∃ θ, (α ≤ θ ∧ θ < α + 2 * π) ∧ ∃ r : ℝ, 0 ≤ r ∧ x = r * cos θ ∧ y = r * sin θ := by
  set z : ℂ := ⟨x, y⟩
  have hθ := toIcoMod_mem_Ico two_pi_pos α z.arg
  refine ⟨toIcoMod two_pi_pos α z.arg, hθ, ‖z‖, norm_nonneg z, ?_, ?_⟩
  · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, cos_sub_int_mul_two_pi, Complex.norm_mul_cos_arg]
  · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sin_sub_int_mul_two_pi, Complex.norm_mul_sin_arg]

private theorem angle_mem {s : ℝ} (h0 : 0 < β - α) (h' : s < α + 2 * π) (hα : 0 ≤ sin (s - α))
    (hβ : sin (s - β) ≤ 0) : s ≤ β := by
  by_contra! hs
  have h1 : s - α ≤ π := by
    by_contra! h1
    have := sin_pos_of_pos_of_lt_pi (x := s - α - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this
    linarith
  have := sin_pos_of_pos_of_lt_pi (x := s - β) (by linarith) (by linarith)
  linarith

/-- A sector with an angle in `(0, π]` is the intersection of two closed half-spaces. -/
theorem mem_sector_iff (h0 : 0 < β - α) (hπ : β - α ≤ π) :
    x ∈ sector a e₁ e₂ α β ↔ 0 ≤ fanSide a e₁ e₂ α x ∧ fanSide a e₁ e₂ β x ≤ 0 := by
  constructor
  · rw [mem_sector]
    rintro ⟨s, ⟨h1, h2⟩, r, hr, hx, hy⟩
    rw [fanSide_eq hx hy, fanSide_eq hx hy]
    exact ⟨mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
      mul_nonpos_of_nonneg_of_nonpos hr
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))⟩
  · rintro ⟨hα, hβ⟩
    obtain ⟨s, ⟨h1, h2⟩, r, hr, hx, hy⟩ := exists_polar α ⟪x - a, e₁⟫ ⟪x - a, e₂⟫
    rcases hr.eq_or_lt with rfl | hr
    · exact mem_sector_of_inner_eq_zero (by linarith) (by simpa using hx) (by simpa using hy)
    rw [fanSide_eq hx hy] at hα hβ
    exact mem_sector.mpr ⟨s, ⟨h1, angle_mem h0 h2 (nonneg_of_mul_nonneg_right hα hr)
      (nonpos_of_mul_nonpos_right hβ hr)⟩, r, hr.le, hx, hy⟩

theorem exists_angle_of_fanSide_pos (h0 : 0 < β - α) (hπ : β - α ≤ π)
    (hα : 0 < fanSide a e₁ e₂ α x) (hβ : fanSide a e₁ e₂ β x < 0) :
    ∃ θ, (α < θ ∧ θ < β) ∧ ∃ r : ℝ, 0 < r ∧ ⟪x - a, e₁⟫ = r * cos θ ∧ ⟪x - a, e₂⟫ = r * sin θ := by
  obtain ⟨s, ⟨h1, h2⟩, r, hr, hx, hy⟩ := mem_sector.mp ((mem_sector_iff h0 hπ).mpr ⟨hα.le, hβ.le⟩)
  rw [fanSide_eq hx hy] at hα hβ
  refine ⟨s, ⟨h1.lt_of_ne ?_, h2.lt_of_ne ?_⟩, r, hr.lt_of_ne ?_, hx, hy⟩
  · rintro rfl
    simp at hα
  · rintro rfl
    simp at hβ
  · rintro rfl
    simp at hα

theorem sector_eq (h0 : 0 < β - α) (hπ : β - α ≤ π) :
    sector a e₁ e₂ α β = {x | 0 ≤ fanSide a e₁ e₂ α x} ∩ {x | fanSide a e₁ e₂ β x ≤ 0} :=
  ext fun _ => mem_sector_iff h0 hπ

theorem isClosed_sector (h0 : 0 < β - α) (hπ : β - α ≤ π) : IsClosed (sector a e₁ e₂ α β) := by
  rw [sector_eq h0 hπ]
  exact (isClosed_le continuous_const (continuous_fanSide a e₁ e₂ α)).inter
    (isClosed_le (continuous_fanSide a e₁ e₂ β) continuous_const)

theorem fanSide_add_smul (y : E) (s t : ℝ) (hst : s + t = 1) :
    fanSide a e₁ e₂ θ (s • x + t • y) = s * fanSide a e₁ e₂ θ x + t * fanSide a e₁ e₂ θ y := by
  have h : s • x + t • y - a = s • (x - a) + t • (y - a) := by
    obtain rfl : s = 1 - t := by linarith
    module
  simp only [fanSide, h, inner_add_left, real_inner_smul_left]
  ring

theorem convex_sector (h0 : 0 < β - α) (hπ : β - α ≤ π) : Convex ℝ (sector a e₁ e₂ α β) := by
  intro x hx y hy s t hs ht hst
  rw [mem_sector_iff h0 hπ] at hx hy ⊢
  rw [fanSide_add_smul y s t hst, fanSide_add_smul y s t hst]
  exact ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1),
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx.2) (mul_nonpos_of_nonneg_of_nonpos ht hy.2)⟩

theorem fanSide_add_direction (he : Orthonormal ℝ ![e₁, e₂]) (x : E) (s : ℝ) :
    fanSide a e₁ e₂ α (x + s • (cos θ • e₁ + sin θ • e₂)) =
      fanSide a e₁ e₂ α x + s * sin (θ - α) := by
  have h1 : ⟪e₁, e₁⟫ = 1 := by simpa using inner_self_eq_one_of_norm_eq_one (𝕜 := ℝ) (he.1 0)
  have h2 : ⟪e₂, e₂⟫ = 1 := by simpa using inner_self_eq_one_of_norm_eq_one (𝕜 := ℝ) (he.1 1)
  have h3 : ⟪e₁, e₂⟫ = 0 := by simpa using he.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h4 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h3]
  have h : x + s • (cos θ • e₁ + sin θ • e₂) - a =
    (x - a) + s • (cos θ • e₁ + sin θ • e₂) := by abel
  simp only [fanSide, h, inner_add_left, real_inner_smul_left, h1, h2, h3, h4, sin_sub]
  ring

theorem interior_sector_nonempty (he : Orthonormal ℝ ![e₁, e₂]) (h0 : 0 < β - α)
    (hπ : β - α ≤ π) : (interior (sector a e₁ e₂ α β)).Nonempty := by
  have hsub : {x | 0 < fanSide a e₁ e₂ α x} ∩ {x | fanSide a e₁ e₂ β x < 0} ⊆
      interior (sector a e₁ e₂ α β) := by
    refine interior_maximal ?_ ((isOpen_lt continuous_const (continuous_fanSide a e₁ e₂ α)).inter
      (isOpen_lt (continuous_fanSide a e₁ e₂ β) continuous_const))
    rintro x ⟨h1, h2⟩
    exact (mem_sector_iff h0 hπ).mpr ⟨le_of_lt h1, le_of_lt h2⟩
  refine ⟨a + (1 : ℝ) • (cos ((α + β) / 2) • e₁ + sin ((α + β) / 2) • e₂), hsub ⟨?_, ?_⟩⟩
  · have h : fanSide a e₁ e₂ α a = 0 := by simp [fanSide]
    rw [mem_ofPred_eq, fanSide_add_direction he, h, zero_add, one_mul]
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  · have h : fanSide a e₁ e₂ β a = 0 := by simp [fanSide]
    rw [mem_ofPred_eq, fanSide_add_direction he, h, zero_add, one_mul]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])

/-- The defining inequalities are strict on the interior of a sector. -/
theorem fanSide_pos_of_mem_interior (he : Orthonormal ℝ ![e₁, e₂]) (h0 : 0 < β - α)
    (hπ : β - α ≤ π) (hx : x ∈ interior (sector a e₁ e₂ α β)) :
    0 < fanSide a e₁ e₂ α x ∧ fanSide a e₁ e₂ β x < 0 := by
  have key : ∀ θ : ℝ, ∃ s : ℝ, 0 < s ∧ x + s • (cos θ • e₁ + sin θ • e₂) ∈ sector a e₁ e₂ α β := by
    intro θ
    have hc : Continuous fun s : ℝ => x + s • (cos θ • e₁ + sin θ • e₂) := by fun_prop
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • (cos θ • e₁ + sin θ • e₂) ∈ sector a e₁ e₂ α β :=
      hc.continuousAt.eventually_mem (by
        rw [zero_smul, add_zero]
        exact mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨s, h2, h3⟩ :=
      ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨s, h3, h2⟩
  constructor
  · obtain ⟨s, hs, h⟩ := key (α - π / 2)
    have h1 := ((mem_sector_iff h0 hπ).mp h).1
    rw [fanSide_add_direction he, show α - π / 2 - α = -(π / 2) by ring, sin_neg,
      sin_pi_div_two] at h1
    linarith
  · obtain ⟨s, hs, h⟩ := key (β + π / 2)
    have h1 := ((mem_sector_iff h0 hπ).mp h).2
    rw [fanSide_add_direction he, show β + π / 2 - β = π / 2 by ring, sin_pi_div_two] at h1
    linarith

/-- Two angles in polar coordinates of the same point of the plane, other than the origin, differ
by a multiple of `2π`. -/
theorem cos_sub_eq_one_of_polar_eq {s t r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r')
    (h1 : r * cos s = r' * cos t) (h2 : r * sin s = r' * sin t) : cos (t - s) = 1 := by
  have h3 : r = r' := by
    have h : r ^ 2 = r' ^ 2 := by
      calc r ^ 2 = (r * cos s) ^ 2 + (r * sin s) ^ 2 := by
            linear_combination -(r ^ 2) * sin_sq_add_cos_sq s
        _ = r' ^ 2 := by
            rw [h1, h2]
            linear_combination (r' ^ 2) * sin_sq_add_cos_sq t
    exact (sq_eq_sq₀ hr.le hr').mp h
  subst h3
  rw [cos_sub, mul_left_cancel₀ hr.ne' h1, mul_left_cancel₀ hr.ne' h2]
  linear_combination sin_sq_add_cos_sq t

/-- The parts of a convex fan form a convex partition. -/
theorem IsConvexFan.isConvexPartition {n : ℕ} {C : Fin n → Set E} (hC : IsConvexFan C) :
    IsConvexPartition C := by
  obtain ⟨a, e₁, e₂, θ, he, hθ, hθn, hπ, hCθ⟩ := hC
  obtain rfl : C = fun i => sector a e₁ e₂ (θ i.castSucc) (θ i.succ) := funext hCθ
  have h0 : ∀ i : Fin n, 0 < θ i.succ - θ i.castSucc := fun i =>
    sub_pos.mpr (hθ i.castSucc_lt_succ)
  refine ⟨fun i => isClosed_sector (h0 i) (hπ i), fun i => convex_sector (h0 i) (hπ i),
    fun i => interior_sector_nonempty he (h0 i) (hπ i), ?_, ?_⟩
  · refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    obtain ⟨s, ⟨h1, h2⟩, r, hr, hx, hy⟩ := exists_polar (θ 0) ⟪x - a, e₁⟫ ⟪x - a, e₂⟫
    have key : ∀ k : Fin (n + 1), s ≤ θ k → ∃ i : Fin n, θ i.castSucc ≤ s ∧ s ≤ θ i.succ := by
      intro k
      induction k using Fin.induction with
      | zero =>
        intro h
        have hn : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · have h3 : θ (Fin.last 0) = θ 0 := rfl
            linarith [pi_pos]
          · exact hn
        exact ⟨⟨0, hn⟩, h1, h.trans (hθ.monotone (Fin.zero_le _))⟩
      | succ i ih =>
        intro h
        rcases le_total s (θ i.castSucc) with h' | h'
        · exact ih h'
        · exact ⟨i, h', h⟩
    obtain ⟨i, hi⟩ := key (Fin.last n) (by linarith)
    exact ⟨i, mem_sector.mpr ⟨s, hi, r, hr, hx, hy⟩⟩
  · have key : ∀ i j : Fin n, i < j → Disjoint
        (interior (sector a e₁ e₂ (θ i.castSucc) (θ i.succ)))
        (interior (sector a e₁ e₂ (θ j.castSucc) (θ j.succ))) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      have hi := fanSide_pos_of_mem_interior he (h0 i) (hπ i) hi
      have hj := fanSide_pos_of_mem_interior he (h0 j) (hπ j) hj
      obtain ⟨s, ⟨h1, h2⟩, r, hr, hx, hy⟩ := exists_angle_of_fanSide_pos (h0 i) (hπ i) hi.1 hi.2
      obtain ⟨t, ⟨h3, h4⟩, r', hr', hx', hy'⟩ :=
        exists_angle_of_fanSide_pos (h0 j) (hπ j) hj.1 hj.2
      have h5 : θ i.succ ≤ θ j.castSucc := hθ.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      have h6 : θ 0 ≤ θ i.castSucc := hθ.monotone (Fin.zero_le _)
      have h7 : θ j.succ ≤ θ (Fin.last n) := hθ.monotone (Fin.le_last _)
      have h8 := cos_sub_eq_one_of_polar_eq hr hr'.le (hx.symm.trans hx') (hy.symm.trans hy')
      have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith)).mp h8
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm

end TopComb.ManyMeasures
