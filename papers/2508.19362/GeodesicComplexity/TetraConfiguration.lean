module

public import GeodesicComplexity.TetraGeodesics

@[expose] public section

/-! # Four nearest lifts on the tetrahedron

The coordinates are the Face 0 coordinates of Section 3.2, translated to put a tiling vertex
at the origin. We use the same four sites as the paper. Near the midpoint configuration all
other lifts are further away. A nearby point of the fourfold locus admits independent local
coordinates for the three squared distance differences.
-/

noncomputable section

namespace GeodesicComplexity.Tetrahedron

open Set Topology

private theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

private theorem point_dist_sq (a b c d : ℝ) :
    dist (point a b) (point c d) ^ 2 = 3 * (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, point_zero_coord, point_one_coord]
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem point_add (a b c d : ℝ) :
    point a b + point c d = point (a + c) (b + d) := by
  ext i
  fin_cases i
  · simp [PiLp.add_apply, mul_add]
  · simp [PiLp.add_apply]

private theorem point_neg (a b : ℝ) : -point a b = point (-a) (-b) := by
  ext i
  fin_cases i <;> simp [PiLp.neg_apply]

private theorem point_half (a b : ℝ) :
    (1 / 2 : ℝ) • point a b = point (a / 2) (b / 2) := by
  ext i
  fin_cases i <;> simp [PiLp.smul_apply] <;> ring

private theorem continuous_point_of {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => point (a x) (b x)) :=
  continuous_point.comp (ha.prodMk hb)

private def initialX : Plane := point (1 / 2) (-3 / 2)
private def initialY : Plane := point (-1 / 2) (-9 / 2)

private def site (y : Plane) : Fin 4 → Plane :=
  ![-y + translation 1 (-1), y + translation 0 1,
    -y + translation 0 (-1), y]

private theorem site_orbit (y : Plane) (i : Fin 4) : SameOrbit y (site y i) := by
  fin_cases i
  · exact ⟨1, -1, Or.inr rfl⟩
  · exact ⟨0, 1, Or.inl rfl⟩
  · exact ⟨0, -1, Or.inr rfl⟩
  · exact SameOrbit.refl y

private theorem continuous_site (i : Fin 4) : Continuous fun y => site y i := by
  fin_cases i
  · exact continuous_id.neg.add continuous_const
  · exact continuous_id.add continuous_const
  · exact continuous_id.neg.add continuous_const
  · exact continuous_id

private theorem site_at (w h : ℝ) :
    site (point (-1 / 2 + w) (-9 / 2 + h)) =
      ![point (5 / 2 - w) (-3 / 2 - h), point (3 / 2 + w) (3 / 2 + h),
        point (-3 / 2 - w) (-3 / 2 - h), point (-1 / 2 + w) (-9 / 2 + h)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [site, translation, PiLp.add_apply, PiLp.neg_apply] <;> ring

private theorem initial_site_zero_dist : dist initialX (site initialY 0) < 4 := by
  have hd : dist initialX (site initialY 0) ^ 2 = 12 := by
    unfold initialY
    have he := congrFun (site_at 0 0) (0 : Fin 4)
    simp only [add_zero, sub_zero] at he
    rw [he, initialX]
    norm_num [point_dist_sq]
  nlinarith [dist_nonneg (x := initialX) (y := site initialY 0)]

private theorem positive_lifts (m n : ℤ)
    (h : dist initialX (initialY + translation m n) < 5) :
    (m = 0 ∧ n = 0) ∨ (m = 0 ∧ n = 1) := by
  have hsq := pow_lt_pow_left₀ h dist_nonneg (by norm_num : (2 : ℕ) ≠ 0)
  rw [initialX, initialY, translation, point_add, point_dist_sq] at hsq
  have hv : (-5 : ℝ) < 3 - 6 * (n : ℝ) ∧ 3 - 6 * (n : ℝ) < 5 := by
    constructor <;> nlinarith [sq_nonneg ((1 : ℝ) - 4 * m - 2 * n)]
  have hn0 : (-1 : ℝ) < n := by linarith
  have hn0' : (-1 : ℤ) < n := by exact_mod_cast hn0
  have hn1 : (n : ℝ) < 2 := by linarith
  have hn1' : n < 2 := by exact_mod_cast hn1
  interval_cases n <;> norm_num at hsq ⊢
  · have hb : (-4 : ℝ) < 1 - 4 * (m : ℝ) ∧ 1 - 4 * (m : ℝ) < 4 := by
      constructor <;> nlinarith
    have hlow : (-1 : ℝ) < m := by linarith
    have hhigh : (m : ℝ) < 2 := by linarith
    have hl : (-1 : ℤ) < m := by exact_mod_cast hlow
    have hh : m < 2 := by exact_mod_cast hhigh
    interval_cases m <;> first | rfl | norm_num at hsq
  · have hb : (-4 : ℝ) < -1 - 4 * (m : ℝ) ∧ -1 - 4 * (m : ℝ) < 4 := by
      constructor <;> nlinarith
    have hlow : (-2 : ℝ) < m := by linarith
    have hhigh : (m : ℝ) < 1 := by linarith
    have hl : (-2 : ℤ) < m := by exact_mod_cast hlow
    have hh : m < 1 := by exact_mod_cast hhigh
    interval_cases m <;> first | rfl | norm_num at hsq

private theorem negative_lifts (m n : ℤ)
    (h : dist initialX (-initialY + translation m n) < 5) :
    (m = 1 ∧ n = -1) ∨ (m = 0 ∧ n = -1) := by
  have hsq := pow_lt_pow_left₀ h dist_nonneg (by norm_num : (2 : ℕ) ≠ 0)
  rw [initialX, initialY, point_neg, translation, point_add, point_dist_sq] at hsq
  have hv : (-5 : ℝ) < -6 - 6 * (n : ℝ) ∧ -6 - 6 * (n : ℝ) < 5 := by
    constructor <;> nlinarith [sq_nonneg (4 * (m : ℝ) + 2 * n)]
  have hlow : (-2 : ℝ) < n := by linarith
  have hhigh : (n : ℝ) < 0 := by linarith
  have hl : (-2 : ℤ) < n := by exact_mod_cast hlow
  have hh : n < 0 := by exact_mod_cast hhigh
  have hn : n = -1 := by omega
  subst n
  norm_num at hsq ⊢
  have hb : (-4 : ℝ) < 2 - 4 * (m : ℝ) ∧ 2 - 4 * (m : ℝ) < 4 := by
    constructor <;> nlinarith
  have hlow : (-1 : ℝ) < m := by linarith
  have hhigh : (m : ℝ) < 2 := by linarith
  have hl : (-1 : ℤ) < m := by exact_mod_cast hlow
  have hh : m < 2 := by exact_mod_cast hhigh
  omega

private theorem nearest_is_site {x y z : Plane}
    (hx : dist x initialX < 1 / 4) (hy : dist y initialY < 1 / 4)
    (hz : SameOrbit y z) (hd : dist x z = dist (mk x) (mk y)) :
    ∃ i, z = site y i := by
  have hy0 : dist (site y 0) (site initialY 0) = dist y initialY := by
    change dist (-y + translation 1 (-1)) (-initialY + translation 1 (-1)) = _
    rw [dist_add_right, dist_neg_neg]
  have hd0 := dist_mk_le_of_sameOrbit x (site_orbit y 0)
  have hnear : dist x z < 4 + 1 / 2 := by
    rw [hd]
    linarith [dist_triangle x initialX (site initialY 0),
      dist_triangle x (site initialY 0) (site y 0),
      (dist_comm (site initialY 0) (site y 0)).trans hy0, initial_site_zero_dist]
  obtain ⟨m, n, rfl | rfl⟩ := hz
  · have hh : dist initialX (initialY + translation m n) < 5 := by
      linarith [dist_comm initialX x, dist_triangle initialX x (initialY + translation m n),
        dist_triangle x (y + translation m n) (initialY + translation m n),
        dist_add_right y initialY (translation m n)]
    rcases positive_lifts m n hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, by simp [site, translation, show point 0 0 = 0 by
        ext j; fin_cases j <;> simp]⟩
    · exact ⟨1, rfl⟩
  · have hh : dist initialX (-initialY + translation m n) < 5 := by
      have he : dist (-y + translation m n) (-initialY + translation m n) =
          dist y initialY := by rw [dist_add_right, dist_neg_neg]
      linarith [dist_comm initialX x, dist_triangle initialX x (-initialY + translation m n),
        dist_triangle x (-y + translation m n) (-initialY + translation m n)]
    rcases negative_lifts m n hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩


private theorem point_eq_iff {a b c d : ℝ} : point a b = point c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 : Real.sqrt 3 * a = Real.sqrt 3 * c := congrArg (fun x : Plane => x 0) h
    exact ⟨mul_left_cancel₀ sqrt_three_pos.ne' h0, congrArg (fun x : Plane => x 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem point_orbit_iff {a b c d : ℝ} :
    SameOrbit (point a b) (point c d) ↔ ∃ m n : ℤ,
      (c = a + (4 * m + 2 * n) ∧ d = b + 6 * n) ∨
      (c = -a + (4 * m + 2 * n) ∧ d = -b + 6 * n) := by
  simp only [SameOrbit, translation, point_neg, point_add, point_eq_iff]

private def middleX₂ : Fin 4 → ℤ := ![3, 2, -1, 0]
private def middleY₂ : Fin 4 → ℤ := ![-3, 0, -3, -6]

private def middleX (i : Fin 4) : ℝ := (middleX₂ i : ℝ) / 2
private def middleY (i : Fin 4) : ℝ := (middleY₂ i : ℝ) / 2

private theorem initial_midpoint (i : Fin 4) :
    projectedMidpoint initialX (site initialY i) = mk (point (middleX i) (middleY i)) := by
  have he := congrFun (site_at 0 0) i
  simp only [add_zero, sub_zero] at he
  change site initialY i = _ at he
  rw [he, projectedMidpoint, initialX]
  have hhalf (a b : ℝ) := point_half a b
  simp only [one_div] at hhalf
  fin_cases i <;> simp [middleX, middleY, middleX₂, middleY₂, point_add, hhalf] <;> norm_num

private theorem initial_midpoints_injective :
    Function.Injective fun i => projectedMidpoint initialX (site initialY i) := by
  intro i j he
  change projectedMidpoint initialX (site initialY i) = projectedMidpoint initialX (site initialY j) at he
  rw [initial_midpoint, initial_midpoint, mk_eq_mk_iff, point_orbit_iff] at he
  obtain ⟨m, n, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := he
  · have hx' : middleX₂ j = middleX₂ i + (8 * m + 4 * n) := by
      exact_mod_cast (show (middleX₂ j : ℝ) = (middleX₂ i : ℝ) + (8 * m + 4 * n) by
        unfold middleX at hx
        linarith)
    have hy' : middleY₂ j = middleY₂ i + 12 * n := by
      exact_mod_cast (show (middleY₂ j : ℝ) = (middleY₂ i : ℝ) + 12 * n by
        unfold middleY at hy
        linarith)
    fin_cases i <;> fin_cases j <;> norm_num [middleX₂, middleY₂] at hx' hy' ⊢ <;> omega
  · have hx' : middleX₂ j = -middleX₂ i + (8 * m + 4 * n) := by
      exact_mod_cast (show (middleX₂ j : ℝ) = -(middleX₂ i : ℝ) + (8 * m + 4 * n) by
        unfold middleX at hx
        linarith)
    have hy' : middleY₂ j = -middleY₂ i + 12 * n := by
      exact_mod_cast (show (middleY₂ j : ℝ) = -(middleY₂ i : ℝ) + 12 * n by
        unfold middleY at hy
        linarith)
    fin_cases i <;> fin_cases j <;> norm_num [middleX₂, middleY₂] at hx' hy' ⊢ <;> omega

private def midpointBranch (p : Plane × Plane) (i : Fin 4) : Tetrahedron :=
  projectedMidpoint p.1 (site p.2 i)

@[fun_prop] private theorem continuous_midpointBranch (i : Fin 4) :
    Continuous (fun p => midpointBranch p i) :=
  continuous_projectedMidpoint.comp
    (continuous_fst.prodMk ((continuous_site i).comp continuous_snd))

private def goodPairs : Set (Plane × Plane) :=
  {p | dist p.1 initialX < 1 / 4} ∩ {p | dist p.2 initialY < 1 / 4} ∩
    (⋂ (i : Fin 4), ⋂ (j : Fin 4), ⋂ (_ : i ≠ j), {p | midpointBranch p i ≠ midpointBranch p j})

private theorem goodPairs_open : IsOpen goodPairs := by
  unfold goodPairs
  have hx : Continuous (fun p : Plane × Plane => dist p.1 initialX) :=
    continuous_fst.dist continuous_const
  have hy : Continuous (fun p : Plane × Plane => dist p.2 initialY) :=
    continuous_snd.dist continuous_const
  refine ((isOpen_lt hx continuous_const).inter (isOpen_lt hy continuous_const)).inter ?_
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
    isOpen_ne_fun (continuous_midpointBranch i) (continuous_midpointBranch j)

private theorem initial_mem_goodPairs : (initialX, initialY) ∈ goodPairs := by
  simp only [goodPairs, mem_inter_iff, mem_ofPred_eq, dist_self, mem_iInter]
  refine ⟨⟨by norm_num, by norm_num⟩, fun i j hij he => hij ?_⟩
  exact initial_midpoints_injective he

private theorem goodPairs_injective {p : Plane × Plane} (hp : p ∈ goodPairs) :
    Function.Injective (midpointBranch p) := by
  intro i j he
  by_contra hne
  have hh := hp.2
  simp only [mem_iInter, mem_ofPred_eq] at hh
  exact hh i j hne he

private def centeredPair (h : ℝ) : Plane × Plane :=
  (point (1 / 2 - h) (-3 / 2 + 3 * h), point (-1 / 2 + h) (-9 / 2 + h))

private theorem centeredPair_zero : centeredPair 0 = (initialX, initialY) := by
  simp [centeredPair, initialX, initialY]

private theorem exists_centered_mem : ∃ h > 0, centeredPair h ∈ goodPairs := by
  have hc : Continuous centeredPair := by
    unfold centeredPair
    exact (continuous_point_of (by fun_prop) (by fun_prop)).prodMk
      (continuous_point_of (by fun_prop) (by fun_prop))
  have h0 : (0 : ℝ) ∈ centeredPair ⁻¹' goodPairs := by
    change centeredPair 0 ∈ goodPairs
    rw [centeredPair_zero]
    exact initial_mem_goodPairs
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (goodPairs_open.preimage hc) 0 h0
  refine ⟨r / 2, by linarith, hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < r / 2)]
  linarith

/-- Coordinates representing the four squared costs up to a common additive constant. -/
abbrev Costs := Fin 4 → ℝ

private def difference (t : Costs) (i : Fin 4) : ℝ := t i - t 0

private def linearCoeff (h : ℝ) (t : Costs) : ℝ := 48 * h + 3 * difference t 2

private def constantCoeff (h : ℝ) (t : Costs) : ℝ :=
  2 * difference t 1 * h - 3 * difference t 1 + difference t 2 * h +
    3 * difference t 2 - 2 * difference t 3 * h - 3 * difference t 3 - 24 * h ^ 2

private def discriminant (h : ℝ) (t : Costs) : ℝ :=
  linearCoeff h t ^ 2 - 288 * constantCoeff h t

private def displacement (h : ℝ) (t : Costs) : ℝ :=
  (linearCoeff h t + Real.sqrt (discriminant h t)) / 144

private def horizontal (h : ℝ) (t : Costs) : ℝ := difference t 2 / 24 - displacement h t

private def vertical (h : ℝ) (t : Costs) : ℝ :=
  (-2 * difference t 1 - difference t 2 + 2 * difference t 3 +
    24 * h + 48 * displacement h t) / 24

private def chart (h : ℝ) (t : Costs) : Plane × Plane :=
  (point (1 / 2 + horizontal h t) (-3 / 2 + vertical h t),
    point (-1 / 2 + displacement h t) (-9 / 2 + h))

@[fun_prop] private theorem continuous_discriminant (h : ℝ) :
    Continuous (discriminant h) := by
  unfold discriminant linearCoeff constantCoeff difference
  fun_prop

@[fun_prop] private theorem continuous_chart (h : ℝ) : Continuous (chart h) := by
  unfold chart
  refine (continuous_point_of ?_ ?_).prodMk (continuous_point_of ?_ continuous_const)
  all_goals simp only [horizontal, vertical, displacement, linearCoeff, difference]; fun_prop

private theorem discriminant_zero (h : ℝ) :
    discriminant h 0 = (96 * h) ^ 2 := by
  simp [discriminant, linearCoeff, constantCoeff, difference]
  ring

private theorem chart_zero {h : ℝ} (hh : 0 < h) : chart h 0 = centeredPair h := by
  have hsq : Real.sqrt (discriminant h 0) = 96 * h := by
    rw [discriminant_zero, Real.sqrt_sq (by positivity)]
  have hw : displacement h 0 = h := by
    rw [displacement, hsq]
    simp [linearCoeff, difference]
    ring
  unfold chart centeredPair
  dsimp only [horizontal, vertical]
  rw [hw]
  simp only [difference, Pi.zero_apply, sub_self]
  congr 2 <;> ring

private theorem displacement_eq {h : ℝ} {t : Costs} (ht : 0 ≤ discriminant h t) :
    72 * displacement h t ^ 2 - linearCoeff h t * displacement h t +
      constantCoeff h t = 0 := by
  have hs := Real.sq_sqrt ht
  unfold displacement
  unfold discriminant at hs ⊢
  linear_combination hs / 288

private def cost (h : ℝ) (t : Costs) (i : Fin 4) : ℝ :=
  dist (chart h t).1 (site (chart h t).2 i) ^ 2

private theorem cost_difference {h : ℝ} {t : Costs} (ht : 0 ≤ discriminant h t) (i : Fin 4) :
    cost h t i - cost h t 0 = difference t i := by
  have hw := displacement_eq ht
  unfold linearCoeff constantCoeff at hw
  fin_cases i
  · change cost h t 0 - cost h t 0 = difference t 0
    simp [difference]
  · change cost h t 1 - cost h t 0 = difference t 1
    simp [cost, chart, site_at, point_dist_sq, horizontal, vertical]
    linear_combination hw / 6
  · change cost h t 2 - cost h t 0 = difference t 2
    simp [cost, chart, site_at, point_dist_sq, horizontal]
    ring
  · change cost h t 3 - cost h t 0 = difference t 3
    simp [cost, chart, site_at, point_dist_sq, horizontal, vertical]
    linear_combination hw / 6

/-- A local family of pairs for which each geodesic midpoint selects a minimum-cost branch. -/
theorem exists_midpoint_chart :
    ∃ (U : Set Costs) (ends : Costs → Tetrahedron × Tetrahedron)
      (branch : Fin 4 → Costs → Tetrahedron),
      IsOpen U ∧ (0 : Costs) ∈ U ∧ Continuous ends ∧ (∀ i, Continuous (branch i)) ∧
      (∀ t ∈ U, Function.Injective fun i => branch i t) ∧
      ∀ t ∈ U, ∀ γ : GX Tetrahedron, π γ = ends t →
        ∃ i, γ.1 halfTime = branch i t ∧ ∀ j, t i ≤ t j := by
  obtain ⟨h, hh, hhgood⟩ := exists_centered_mem
  let U : Set Costs := chart h ⁻¹' goodPairs ∩ {t | 0 < discriminant h t}
  let ends : Costs → Tetrahedron × Tetrahedron := fun t => (mk (chart h t).1, mk (chart h t).2)
  let branch : Fin 4 → Costs → Tetrahedron := fun i t => midpointBranch (chart h t) i
  have hU : IsOpen U := (goodPairs_open.preimage (continuous_chart h)).inter
    (isOpen_lt continuous_const (continuous_discriminant h))
  have h0 : (0 : Costs) ∈ U := by
    refine ⟨?_, ?_⟩
    · change chart h 0 ∈ goodPairs
      rwa [chart_zero hh]
    · change 0 < discriminant h 0
      rw [discriminant_zero]
      positivity
  refine ⟨U, ends, branch, hU, h0, ?_, ?_, fun t ht => goodPairs_injective ht.1, ?_⟩
  · exact (continuous_mk.comp (continuous_chart h).fst).prodMk
      (continuous_mk.comp (continuous_chart h).snd)
  · exact fun i => (continuous_midpointBranch i).comp (continuous_chart h)
  intro t ht γ hγ
  obtain ⟨z, hz, hdist, hmid⟩ := exists_nearest_midpoint γ hγ
  obtain ⟨i, rfl⟩ := nearest_is_site ht.1.1.1 ht.1.1.2 hz hdist
  refine ⟨i, hmid, fun j => ?_⟩
  have hle : cost h t i ≤ cost h t j := by
    unfold cost
    rw [hdist]
    exact pow_le_pow_left₀ dist_nonneg (dist_mk_le_of_sameOrbit _ (site_orbit _ j)) _
  have ht' : 0 ≤ discriminant h t := le_of_lt ht.2
  have hi := cost_difference ht' i
  have hj := cost_difference ht' j
  unfold difference at hi hj
  linarith

end GeodesicComplexity.Tetrahedron
