module

public import TopComb.Geometry.AlmostDisjointTrianglesAngles
public import TopComb.Geometry.AlmostDisjointTrianglesArray
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed triangles in the diagonal array

For Theorem 1.1 of Hexagon 2612.06757v2 we normalize the homogeneous coordinates
before taking the convex hull. The coefficient of the right vertex is then divided
by its normalizing factor. This restores the linear equations of the cone.
-/

@[expose] public section

noncomputable section

namespace TopComb.AlmostDisjointTriangles

open scoped Real

/-- The closed convex hulls meet at most at one common vertex. -/
def AlmostDisjoint (S T : Set Point) : Prop :=
  ∀ v ∈ convexHull ℝ S ∩ convexHull ℝ T,
    v ∈ S ∧ v ∈ T ∧ ∀ w ∈ convexHull ℝ S ∩ convexHull ℝ T, w = v

def vertices (m r : ℕ) (u : ℝ) (i : Cell) : Set Point :=
  {apex r i.1 u, left m r (row r i) u, right m (col r i) u}

private theorem coefficients {m r t j k : ℕ} {u : ℝ} (hu : 0 < u) {v : Point}
    (hv : v ∈ convexHull ℝ ({apex r t u, left m r j u, right m k u} : Set Point)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + (1 + width m k u) * c = 1 ∧
      v 0 = offset u k * c - offset u j * b ∧
      v 1 = √3 * (a + width m k u * c) ∧
      v 2 = slope r t u * a + u * depth m r j u * b := by
  let S : Set Point := {w | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a + b + (1 + width m k u) * c = 1 ∧
    w 0 = offset u k * c - offset u j * b ∧
    w 1 = √3 * (a + width m k u * c) ∧
    w 2 = slope r t u * a + u * depth m r j u * b}
  suffices convexHull ℝ ({apex r t u, left m r j u, right m k u} : Set Point) ⊆ S from this hv
  apply convexHull_min
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · refine ⟨1, 0, 0, ?_⟩
      simp [apex]
    · refine ⟨0, 1, 0, ?_⟩
      simp [left]
    · have h : 0 < 1 + width m k u := by unfold width; positivity
      refine ⟨0, 0, 1 / (1 + width m k u), le_rfl, le_rfl, by positivity, ?_⟩
      simp [right, h.ne', div_eq_mul_inv]
  · rintro v ⟨a, b, c, ha, hb, hc, h, hx, hy, hz⟩ w
      ⟨a', b', c', ha', hb', hc', h', hx', hy', hz'⟩ s t hs ht hst
    refine ⟨s * a + t * a', s * b + t * b', s * c + t * c',
      by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · linarith only [congrArg (fun z => s * z) h, congrArg (fun z => t * z) h', hst]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hx']
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy, hy']
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz, hz']
      ring

private theorem product_eq {m r t j k : ℕ} (u : ℝ)
    (ht : t < r) (hk : k < m) (ho : j + r / 2 = t + k) :
    slope r t u * width m k u = depth m r j u := by
  unfold slope width depth
  rw [← pow_add]
  congr 1
  omega

private theorem offset_le {u : ℝ} {m : ℕ} (hu : 0 < u) (hm : 16 * u * m ≤ 1)
    {j : ℕ} (hj : j < m) : offset u j ≤ 2 := by
  unfold offset
  have h : (j : ℝ) ≤ m := by exact_mod_cast hj.le
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 16 * u by positivity), hm]

/-- For cells ordered by increasing diagonal, breaking ties by decreasing column,
there are three possibilities for a common point. -/
private theorem intersection_ordered {m r t j k t' j' k' : ℕ}
    {u : ℝ} (hu : 0 < u) (hu' : 16 * u ≤ 1) (hm : 16 * u * m ≤ 1)
    (ht : t < r) (hj : j < m) (hk : k < m) (ho : j + r / 2 = t + k)
    (ht' : t' < r) (hj' : j' < m) (hk' : k' < m) (ho' : j' + r / 2 = t' + k')
    (hord : t < t' ∨ t = t' ∧ k' < k)
    {v : Point}
    (hv : v ∈ convexHull ℝ ({apex r t u, left m r j u, right m k u} : Set Point))
    (hv' : v ∈ convexHull ℝ ({apex r t' u, left m r j' u, right m k' u} : Set Point)) :
    (t = t' ∧ v = apex r t u) ∨ (j = j' ∧ v = left m r j u) ∨ (k = k' ∧ v = right m k u) := by
  obtain ⟨a, b, c, ha, hb, hc, h, hv₀, hv₁, hv₂⟩ := coefficients hu hv
  obtain ⟨a', b', c', ha', hb', hc', h', hv₀', hv₁', hv₂'⟩ := coefficients hu hv'
  have hh := mul_left_cancel₀ (by positivity : (√3 : ℝ) ≠ 0) (hv₁.symm.trans hv₁')
  have hs := hv₀.symm.trans hv₀'
  have hz := hv₂.symm.trans hv₂'
  have hw' : b + c = b' + c' := by linarith only [h, h', hh]
  have hul : u ≤ 1 := by linarith only [hu']
  have gap (e : t < t') : slope r t u ≤ u ^ 2 * slope r t' u := by
    unfold slope
    rw [← pow_add]
    exact pow_le_pow_of_le_one hu.le hul (by omega)
  have strict (e : t < t') : slope r t u < slope r t' u := by
    apply (gap e).trans_lt
    apply mul_lt_of_lt_one_left (by unfold slope; positivity)
    nlinarith only [hu, hu']
  rcases (add_nonneg hb hc).eq_or_lt with hw | hw
  · have eb : b = 0 := by linarith only [hb, hc, hw]
    have ec : c = 0 := by linarith only [hb, hc, hw]
    have eb' : b' = 0 := by linarith only [hb', hc', hw, hw']
    have ec' : c' = 0 := by linarith only [hb', hc', hw, hw']
    subst b c b' c'
    simp only [mul_zero, add_zero] at h h'
    subst a a'
    simp only [mul_zero, add_zero, mul_one] at hz
    have e : t = t' := hord.elim (fun ht => False.elim ((strict ht).ne hz)) And.left
    refine Or.inl ⟨e, ?_⟩
    apply PiLp.ext
    intro l
    fin_cases l <;> simp [apex, hv₀, hv₁, hv₂]
  have hsep := separate hu hu' (offset_le hu hm hj) (offset_le hu hm hk)
    (offset_le hu hm hj') (offset_le hu hm hk') ha hb hc ha' hb' hc' hw hw' hs hh hz
    (by unfold slope; positivity) (by unfold slope; positivity) (by unfold width; positivity)
    (by unfold depth; positivity) (by unfold depth; positivity)
    (product_eq u ht hk ho) (product_eq u ht' hk' ho') (by omega)
    (by unfold slope; exact pow_le_pow_of_le_one hu.le hul (by omega))
    (by
      intro hlt
      unfold width
      rw [← pow_add]
      exact pow_le_pow_of_le_one hu.le hul (by omega))
    (by
      intro hlt
      refine ⟨?_, gap (by omega)⟩
      unfold depth
      rw [← pow_add]
      exact pow_le_pow_of_le_one hu.le hul (by omega))
    (by rintro rfl; exact ⟨rfl, strict (by omega)⟩)
    (by rintro rfl; exact ⟨rfl, strict (by omega)⟩)
  rcases hsep with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨e, ?_⟩)
    simp only [zero_add, mul_zero, add_zero] at h
    subst b
    apply PiLp.ext
    intro l
    fin_cases l <;> simp [left, hv₀, hv₁, hv₂]
  · refine Or.inr (Or.inr ⟨e, ?_⟩)
    have he : c = 1 / (1 + width m k u) := by
      apply (eq_div_iff (by unfold width; positivity)).mpr
      simpa only [zero_add, mul_comm] using h
    subst c
    apply PiLp.ext
    intro l
    fin_cases l <;> simp [right, hv₀, hv₁, hv₂, div_eq_mul_inv]

private theorem intersection_cases {m r : ℕ} {u : ℝ} (hu : 0 < u) (hu' : 16 * u ≤ 1)
    (hm : 16 * u * m ≤ 1) {i i' : Cell} (hi : i ∈ cells m r) (hi' : i' ∈ cells m r)
    (hne : i ≠ i') {v : Point}
    (h : v ∈ convexHull ℝ (vertices m r u i) ∩ convexHull ℝ (vertices m r u i')) :
    (i.1 = i'.1 ∧ v = apex r i.1 u) ∨
    (row r i = row r i' ∧ v = left m r (row r i) u) ∨
    (col r i = col r i' ∧ v = right m (col r i) u) := by
  obtain ⟨ht, hj, hk, ho⟩ := cell_bounds hi
  obtain ⟨ht', hj', hk', ho'⟩ := cell_bounds hi'
  have hdiff : row r i ≠ row r i' ∨ col r i ≠ col r i' := by
    by_contra! he
    exact hne (cell_ext he.1 he.2)
  by_cases hord : i.1 < i'.1 ∨ i.1 = i'.1 ∧ col r i' < col r i
  · exact intersection_ordered hu hu' hm ht hj hk ho ht' hj' hk' ho' hord h.1 h.2
  rcases intersection_ordered hu hu' hm ht' hj' hk' ho' ht hj hk ho (by omega) h.2 h.1 with
    ⟨e, hv⟩ | ⟨e, hv⟩ | ⟨e, hv⟩
  · exact Or.inl ⟨e.symm, by rwa [e] at hv⟩
  · exact Or.inr (Or.inl ⟨e.symm, by rwa [e] at hv⟩)
  · exact Or.inr (Or.inr ⟨e.symm, by rwa [e] at hv⟩)

/-- Distinct cells give almost disjoint closed triangles in the construction
of Theorem 1.1 of Hexagon 2612.06757v2. -/
theorem almostDisjoint_cells {m r : ℕ} {u : ℝ} (hu : 0 < u) (hu' : 16 * u ≤ 1)
    (hm : 16 * u * m ≤ 1) {i i' : Cell} (hi : i ∈ cells m r) (hi' : i' ∈ cells m r)
    (hne : i ≠ i') : AlmostDisjoint (vertices m r u i) (vertices m r u i') := by
  have hdiff : row r i ≠ row r i' ∨ col r i ≠ col r i' := by
    by_contra! he
    exact hne (cell_ext he.1 he.2)
  have ho := (cell_bounds hi).2.2.2
  have ho' := (cell_bounds hi').2.2.2
  intro v hv
  rcases intersection_cases hu hu' hm hi hi' hne hv with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
  all_goals
    refine ⟨by simp [vertices], by simp [vertices, e], ?_⟩
    intro w hw
    rcases intersection_cases hu hu' hm hi hi' hne hw with ⟨d, hw⟩ | ⟨d, hw⟩ | ⟨d, hw⟩
    all_goals first | exact hw | omega

end TopComb.AlmostDisjointTriangles
