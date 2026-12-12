module

public import ReayThrackles.Thrackle.PlanarSegments
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# Intersecting rays based on a convex set

Three cyclically oriented rays with pairwise forward intersections have an intersection
in the convex hull of their starting points. Consequently, a finite family whose
pairwise intersections lie outside that hull has an extremal ray. This supplies the
polygon selection argument in Theorem 4.3 of arXiv:1608.04279.
-/

noncomputable section

namespace ReayThrackles

theorem planeCross_linear_combination (x y z : PlanarPoint) :
    planeCross z y • x + planeCross x z • y = planeCross x y • z := by
  ext i
  fin_cases i
  · change (z 0 * y 1 - z 1 * y 0) * x 0 + (x 0 * z 1 - x 1 * z 0) * y 0 =
      (x 0 * y 1 - x 1 * y 0) * z 0
    ring
  · change (z 0 * y 1 - z 1 * y 0) * x 1 + (x 0 * z 1 - x 1 * z 0) * y 1 =
      (x 0 * y 1 - x 1 * y 0) * z 1
    ring

/-- Coordinates relative to two nonparallel planar directions. -/
theorem planeCross_decomposition {x y : PlanarPoint} (hxy : planeCross x y ≠ 0)
    (z : PlanarPoint) :
    z = (planeCross z y / planeCross x y) • x +
      (planeCross x z / planeCross x y) • y := by
  apply (smul_right_injective PlanarPoint hxy)
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ hxy]
  exact (planeCross_linear_combination x y z).symm

private theorem mem_convex_of_three_ray_coefficients {C : Set PlanarPoint} (hC : Convex ℝ C)
    {u v w q x y : PlanarPoint} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hqa : q = u + a • x) (hqb : q = v + b • y)
    (hwq : w - q = A • x + B • y) : q ∈ C := by
  let z : Fin 3 → PlanarPoint := ![u, v, w]
  let weights : Fin 3 → ℝ := ![A * b, B * a, a * b]
  have hweights : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ weights i := by
    intro i _
    fin_cases i
    · exact (mul_pos hA hb).le
    · exact (mul_pos hB ha).le
    · exact (mul_pos ha hb).le
  have hsum : 0 < ∑ i ∈ (Finset.univ : Finset (Fin 3)), weights i := by
    simp only [Fin.sum_univ_three]
    change 0 < A * b + B * a + a * b
    positivity
  have hmem := hC.centerMass_mem hweights hsum (z := z) (by
    intro i _
    fin_cases i
    · exact hu
    · exact hv
    · exact hw)
  have huq : u = q - a • x := by rw [hqa]; abel
  have hvq : v = q - b • y := by rw [hqb]; abel
  have hwq' : w = q + A • x + B • y := by rw [add_assoc, ← hwq]; abel
  have he : (A * b) • u + (B * a) • v + (a * b) • w =
      (A * b + B * a + a * b) • q := by
    rw [huq, hvq, hwq']
    module
  have hden : A * b + B * a + a * b ≠ 0 := by positivity
  simp only [Finset.centerMass, Fin.sum_univ_three] at hmem
  change (A * b + B * a + a * b)⁻¹ •
    ((A * b) • u + (B * a) • v + (a * b) • w) ∈ C at hmem
  simpa only [he, smul_smul, inv_mul_cancel₀ hden, one_smul] using hmem

/-- A cyclic triple of directions forces its pairwise intersection into the convex hull
of the starting points. -/
theorem cyclic_rays_inter_mem_convex {C : Set PlanarPoint} (hC : Convex ℝ C)
    {u v w x y z : PlanarPoint} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (hxy : planeCross x y < 0) (hyz : planeCross y z < 0)
    (hzx : planeCross z x < 0) {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hab : u + a • x = v + b • y)
    (hcd : u + c • x = w + d • z)
    (hef : v + e • y = w + f • z) : u + a • x ∈ C := by
  let q := u + a • x
  have hrx : w - q = (c - a) • x - d • z := by
    dsimp [q]
    calc
      _ = (w + d • z) - (u + a • x) - d • z := by abel
      _ = _ := by rw [← hcd]; module
  have hry : w - q = (e - b) • y - f • z := by
    dsimp [q]
    rw [hab]
    calc
      _ = (w + f • z) - (v + b • y) - f • z := by abel
      _ = _ := by rw [← hef]; module
  have hA : 0 < planeCross (w - q) y / planeCross x y := by
    apply div_pos_of_neg_of_neg _ hxy
    rw [hry, planeCross_sub_left, planeCross_smul_left, planeCross_smul_left,
      planeCross_self, mul_zero, zero_sub, planeCross_swap z y]
    nlinarith [mul_pos hf (neg_pos.mpr hyz)]
  have hB : 0 < planeCross x (w - q) / planeCross x y := by
    apply div_pos_of_neg_of_neg _ hxy
    rw [hrx, planeCross_sub_right, planeCross_smul_right, planeCross_smul_right,
      planeCross_self, mul_zero, zero_sub, planeCross_swap x z]
    nlinarith [mul_pos hd (neg_pos.mpr hzx)]
  exact mem_convex_of_three_ray_coefficients hC hu hv hw ha hb hA hB rfl hab
    (planeCross_decomposition hxy.ne (w - q))

/-- A finite determinant tournament with no cyclic triples has an extremal direction. -/
theorem exists_clockwise_extreme {ι : Type*} [Finite ι] [Nonempty ι]
    (d : ι → PlanarPoint)
    (hne : ∀ i j, i ≠ j → planeCross (d i) (d j) ≠ 0)
    (hcycle : ∀ i j k, planeCross (d i) (d j) < 0 →
      planeCross (d j) (d k) < 0 → ¬planeCross (d k) (d i) < 0) :
    ∃ i, ∀ j, i ≠ j → planeCross (d i) (d j) < 0 := by
  let R : ι → ι → Prop := fun i j => planeCross (d i) (d j) < 0
  have htrans : ∀ i j k, R i j → R j k → R i k := by
    intro i j k hij hjk
    have hik : i ≠ k := by
      intro he
      subst k
      dsimp [R] at hij hjk
      rw [planeCross_swap] at hij
      linarith
    have hnot := hcycle i j k hij hjk
    have hh := hne i k hik
    dsimp [R]
    rw [planeCross_swap (d k) (d i)] at hnot
    exact lt_of_le_of_ne (by linarith) hh
  let : IsTrans ι R := ⟨htrans⟩
  let : Std.Irrefl R := ⟨fun i => by simp [R]⟩
  obtain ⟨i, -, hi⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min
    Set.univ Set.univ_nonempty
  refine ⟨i, fun j hij => ?_⟩
  have hh := hi j (Set.mem_univ j)
  have hn := hne i j hij
  dsimp [R] at hh
  rw [planeCross_swap (d j) (d i)] at hh
  exact lt_of_le_of_ne (by linarith) hn

private theorem segment_parameter_pos {C : Set PlanarPoint} {u x q : PlanarPoint}
    (hu : u ∈ C) (hq : q ∉ C) (hqu : q ∈ segment ℝ u x) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ u + a • (x - u) = q := by
  rw [segment_eq_image'] at hqu
  obtain ⟨a, ha, he⟩ := hqu
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, ha.2, he⟩
  intro hz
  have hqu : q = u := by simpa [← hz] using he.symm
  exact hq (hqu ▸ hu)

/-- Segments with an intersection outside a convex set and with distinct starting
vertices in that set cannot have parallel directions. -/
theorem planeCross_ne_zero_of_segment_meet_outside {C : Set PlanarPoint}
    (hC : Convex ℝ C) {u v x y q : PlanarPoint} (hu : u ∈ C) (hv : v ∈ C)
    (hqx : q ∈ segment ℝ u x) (hqy : q ∈ segment ℝ v y) (hq : q ∉ C)
    (hvx : v ∉ segment ℝ u x) (huy : u ∉ segment ℝ v y) :
    planeCross (x - u) (y - v) ≠ 0 := by
  intro hzero
  obtain ⟨a, ha, ha1, hqa⟩ := segment_parameter_pos hu hq hqx
  obtain ⟨b, hb, hb1, hqb⟩ := segment_parameter_pos hv hq hqy
  have hx : x - u ≠ 0 := by
    intro he
    have hqu : q = u := by simpa [he] using hqa.symm
    exact hq (hqu ▸ hu)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_planeCross_eq_zero hx hzero
  have hv' : v = u + (a - b * t) • (x - u) := by
    calc
      v = (v + b • (y - v)) - b • (y - v) := by abel
      _ = _ := by rw [hqb, ← hqa, ht]; module
  by_cases htpos : 0 < t
  · by_cases hr : 0 ≤ a - b * t
    · apply hvx
      rw [segment_eq_image']
      refine ⟨a - b * t, ⟨hr, ?_⟩, hv'.symm⟩
      nlinarith [mul_pos hb htpos]
    · apply huy
      rw [segment_eq_image']
      refine ⟨-(a - b * t) / t, ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) htpos.le
      · apply (div_le_iff₀ htpos).mpr
        nlinarith [mul_le_mul_of_nonneg_right hb1 htpos.le]
      · change v + (-(a - b * t) / t) • (y - v) = u
        rw [ht, smul_smul, div_mul_cancel₀ _ htpos.ne', hv']
        module
  · have ht0 : t ≤ 0 := le_of_not_gt htpos
    have hr : 0 < a - b * t := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le ht0]
    apply hq
    apply hC.segment_subset hu hv
    rw [segment_eq_image']
    refine ⟨a / (a - b * t), ⟨div_nonneg ha.le hr.le, ?_⟩, ?_⟩
    · apply (div_le_one hr).mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le ht0]
    · change u + (a / (a - b * t)) • (v - u) = q
      rw [hv', add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr.ne', hqa]

/-- Pairwise intersecting segments that start on a convex set and meet outside it have
a segment whose directed line leaves all other starting points strictly on its left. -/
theorem exists_supporting_ray {ι : Type*} [Finite ι] [Nonempty ι]
    {C : Set PlanarPoint} (hC : Convex ℝ C) (v x : ι → PlanarPoint)
    (hv : ∀ i, v i ∈ C)
    (havoid : ∀ i j, i ≠ j → v j ∉ segment ℝ (v i) (x i))
    (hmeet : ∀ i j, i ≠ j → ∃ q, q ∈ segment ℝ (v i) (x i) ∧
      q ∈ segment ℝ (v j) (x j) ∧ q ∉ C) :
    ∃ i, ∀ j, i ≠ j → 0 < planeCross (x i - v i) (v j - v i) := by
  let d : ι → PlanarPoint := fun i => x i - v i
  have hne : ∀ i j, i ≠ j → planeCross (d i) (d j) ≠ 0 := by
    intro i j hij
    obtain ⟨q, hqi, hqj, hqC⟩ := hmeet i j hij
    exact planeCross_ne_zero_of_segment_meet_outside hC (hv i) (hv j) hqi hqj hqC
      (havoid i j hij) (havoid j i hij.symm)
  have hcycle : ∀ i j k, planeCross (d i) (d j) < 0 →
      planeCross (d j) (d k) < 0 → ¬planeCross (d k) (d i) < 0 := by
    intro i j k hij hjk hki
    have hij' : i ≠ j := by intro he; subst j; simp at hij
    have hjk' : j ≠ k := by intro he; subst k; simp at hjk
    have hik' : i ≠ k := by intro he; subst k; simp at hki
    obtain ⟨qij, hqij_i, hqij_j, hqij_C⟩ := hmeet i j hij'
    obtain ⟨qik, hqik_i, hqik_k, hqik_C⟩ := hmeet i k hik'
    obtain ⟨qjk, hqjk_j, hqjk_k, hqjk_C⟩ := hmeet j k hjk'
    obtain ⟨a, ha, -, hqa⟩ := segment_parameter_pos (hv i) hqij_C hqij_i
    obtain ⟨b, hb, -, hqb⟩ := segment_parameter_pos (hv j) hqij_C hqij_j
    obtain ⟨c, -, -, hqc⟩ := segment_parameter_pos (hv i) hqik_C hqik_i
    obtain ⟨d', hd', -, hqd⟩ := segment_parameter_pos (hv k) hqik_C hqik_k
    obtain ⟨e, -, -, hqe⟩ := segment_parameter_pos (hv j) hqjk_C hqjk_j
    obtain ⟨f, hf, -, hqf⟩ := segment_parameter_pos (hv k) hqjk_C hqjk_k
    apply hqij_C
    rw [← hqa]
    exact cyclic_rays_inter_mem_convex hC (hv i) (hv j) (hv k) hij hjk hki ha hb hd' hf
      (hqa.trans hqb.symm) (hqc.trans hqd.symm) (hqe.trans hqf.symm)
  obtain ⟨i, hi⟩ := exists_clockwise_extreme d hne hcycle
  refine ⟨i, fun j hij => ?_⟩
  obtain ⟨q, hqi, hqj, hqC⟩ := hmeet i j hij
  obtain ⟨a, -, -, hqa⟩ := segment_parameter_pos (hv i) hqC hqi
  obtain ⟨b, hb, -, hqb⟩ := segment_parameter_pos (hv j) hqC hqj
  have he : v j - v i = a • d i - b • d j := by
    dsimp [d]
    calc
      _ = (v j + b • (x j - v j)) - v i - b • (x j - v j) := by abel
      _ = _ := by rw [hqb, ← hqa]; abel
  change 0 < planeCross (d i) (v j - v i)
  rw [he, planeCross_sub_right, planeCross_smul_right, planeCross_smul_right,
    planeCross_self, mul_zero, zero_sub]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hb (hi j hij))

end ReayThrackles
