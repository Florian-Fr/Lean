module

public import GeodesicComplexity.FlatTorus
public import GeodesicComplexity.Theorem21
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-! # The geodesic complexity of the flat torus (Section 3.1)

Section 3.1 of arXiv:2508.19362 applies Theorem 2.1 to the flat torus `ℝⁿ/ℤⁿ`: every geodesic
motion planner needs at least `n + 1` sets, so `GC ≥ n`.

The base point is `p = 0` and `q = (1/2, …, 1/2)` is its antipode; `ε = 1/4`. For an injective
`d : Fin i → Fin n` (the coordinate directions of the simplex, in order) and signs
`σ : Fin n → Bool` (`true`: the simplex extends upwards from `q` in that direction), the embedded
`i`-simplex `torusSimplex d hd σ` is `t ↦ (p, q + ε ∑ⱼ ±t_{j+1} e_{d j})`, the corner simplex
of the paper's box `B_{D,M}` at `q`. Its facet `t_i = 0` is the simplex of the first `i - 1`
directions.

A geodesic from `p` to a point `mk y` with `y` near `q` is `t ↦ mk (t • (y - m))` for a vector
`m ∈ {0,1}ⁿ` (`m k = 1`: the geodesic goes "down" from `p` in direction `k`); `m k` is
determined by `y k` unless `y k = 1/2`. A GMPR on a simplex of the family chooses one `m` throughout
(`TorusBound.exists_dir`), and two geodesics whose `m` differ in one coordinate are at sup
distance at least `1/4` (`TorusBound.quarter_le_dist`). This gives hypotheses (a)–(c) of
Theorem 2.1 with `k₀ = 0` and `k = n`.

* `torus_planner_card`: every partition of `FlatTorus n × FlatTorus n` into sets with GMPRs has
  at least `n + 1` parts.
* `torus_GC`: `n ≤ GC (FlatTorus n)`.
-/

noncomputable section
namespace GeodesicComplexity

open Set Topology Function FlatTorus

namespace TorusBound

variable {n : ℕ}

/-! ### Directions and the geodesics from `p` to points near `q` -/

/-- The sign `±1` of a direction. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- `1` for `true` and `0` for `false`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- The points near the antipode `q = (1/2, …, 1/2)`. -/
def NearQ (y : EuclideanSpace ℝ (Fin n)) : Prop := ∀ k, |y k - 1 / 2| ≤ 1 / 4

/-- The lift `y - m` of `mk y` for the directions `m` (`m k = true`: subtract `1`). -/
def lift (y : EuclideanSpace ℝ (Fin n)) (m : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => y k - ind (m k)

@[simp] lemma lift_apply (y : EuclideanSpace ℝ (Fin n)) (m : Fin n → Bool) (k : Fin n) :
    lift y m k = y k - ind (m k) := rfl

lemma mk_lift (y : EuclideanSpace ℝ (Fin n)) (m : Fin n → Bool) : mk (lift y m) = mk y := by
  rw [mk_eq_mk_iff]
  intro k
  refine ⟨if m k then -1 else 0, ?_⟩
  cases h : m k <;> simp [ind, h]

lemma continuous_lift (m : Fin n → Bool) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) => lift y m :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => ((PiLp.continuous_apply 2 _ k).sub continuous_const))

/-- The base point `p = 0` of the torus. -/
abbrev base : FlatTorus n := mk 0

/-- The geodesic `t ↦ mk (t • w)` from `p`, for `w` with coordinates in `[-1/2, 1/2]`. -/
def geod (w : EuclideanSpace ℝ (Fin n)) (hw : ∀ k, |w k| ≤ 1 / 2) : GX (FlatTorus n) :=
  ⟨segment 0 w, ‖w‖, segment_dist hw⟩

lemma π_geod (w : EuclideanSpace ℝ (Fin n)) (hw : ∀ k, |w k| ≤ 1 / 2) :
    π (geod w hw) = (base, mk w) := by
  simp [π_apply, geod]

/-- Every geodesic from `p` to a point `mk y` with `y` near `q` is `t ↦ mk (t • (y - m))` for
some directions `m`. -/
lemma eq_geod {γ : GX (FlatTorus n)} {y : EuclideanSpace ℝ (Fin n)} (hy : NearQ y)
    (hγ : π γ = (base, mk y)) :
    ∃ m : Fin n → Bool, (∀ k, |lift y m k| ≤ 1 / 2) ∧ γ.1 = segment 0 (lift y m) := by
  obtain ⟨c, hc⟩ := γ.2
  have h0 : mk 0 = γ.1 0 := (congrArg Prod.fst hγ).symm
  have h1 : γ.1 1 = mk y := congrArg Prod.snd hγ
  obtain ⟨w, hw, hγw⟩ := eq_segment hc h0
  have hwy : mk w = mk y := by
    rw [← h1, hγw]; simp
  rw [mk_eq_mk_iff] at hwy
  have hz : ∀ k, w k = y k ∨ w k = y k - 1 := fun k => by
    obtain ⟨z, hz⟩ := hwy k
    have h1 := hw k
    have h2 := hy k
    rw [abs_le] at h1 h2
    have hz1 : (z : ℝ) ≤ 1 / 4 := by linarith
    have hz2 : (-5 / 4 : ℝ) ≤ z := by linarith
    have hz3 : z ≤ 0 := by
      by_contra h
      have : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
      linarith
    have hz4 : -1 ≤ z := by
      by_contra h
      have : (z : ℝ) ≤ -2 := by exact_mod_cast (show z ≤ -2 by omega)
      linarith
    rcases (show z = 0 ∨ z = -1 by omega) with rfl | rfl
    · left; simpa [sub_eq_zero] using hz
    · right; push_cast at hz; linarith
  refine ⟨fun k => decide (w k = y k - 1 ∧ w k ≠ y k), ?_, ?_⟩
  · have hwl : lift y (fun k => decide (w k = y k - 1 ∧ w k ≠ y k)) = w := by
      ext k
      rcases hz k with h | h
      · simp [ind, h]
      · by_cases h' : w k = y k
        · simp [ind, h']
        · simp [ind, h]
    rw [hwl]; exact hw
  · rw [hγw]
    congr 1
    ext k
    rcases hz k with h | h
    · simp [ind, h]
    · by_cases h' : w k = y k
      · simp [ind, h']
      · simp [ind, h]

lemma quarter_le_abs_sub_round {v : ℝ} (h1 : 1 / 4 ≤ |v|) (h2 : |v| ≤ 3 / 4) :
    1 / 4 ≤ |v - round v| := by
  rcases eq_or_ne (round v) 0 with h | h
  · simpa [h] using h1
  · have : (1 : ℝ) ≤ |(round v : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    have := abs_sub_abs_le_abs_sub (round v : ℝ) v
    rw [abs_sub_comm] at this
    linarith

/-- Two geodesics from `p` to points near `q` that go in different directions in one coordinate
are at sup distance at least `1/4`. -/
lemma quarter_le_dist {y y' : EuclideanSpace ℝ (Fin n)} (hy : NearQ y) (hy' : NearQ y')
    {m m' : Fin n → Bool} {k : Fin n} (hk : m k ≠ m' k) :
    1 / 4 ≤ dist (segment 0 (lift y m)) (segment 0 (lift y' m')) := by
  have hI : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  refine le_trans ?_ (ContinuousMap.dist_apply_le_dist ⟨1 / 2, hI⟩)
  rw [segment_apply, segment_apply, dist_mk]
  refine le_trans ?_ (abs_sub_round_le_norm_mk _ k)
  have e : ((0 + (1 / 2 : ℝ) • lift y m) - (0 + (1 / 2 : ℝ) • lift y' m')) k =
      (y k - y' k - (ind (m k) - ind (m' k))) / 2 := by
    simp only [zero_add, PiLp.sub_apply, PiLp.smul_apply, lift_apply, smul_eq_mul]
    ring
  change 1 / 4 ≤ |((0 + (1 / 2 : ℝ) • lift y m) - (0 + (1 / 2 : ℝ) • lift y' m')) k -
    round (((0 + (1 / 2 : ℝ) • lift y m) - (0 + (1 / 2 : ℝ) • lift y' m')) k)|
  rw [e]
  have h1 := hy k
  have h2 := hy' k
  rw [abs_le] at h1 h2
  have hd : ind (m k) - ind (m' k) = 1 ∨ ind (m k) - ind (m' k) = -1 := by
    cases hm : m k <;> cases hm' : m' k <;> simp_all [ind]
  apply quarter_le_abs_sub_round
  · rcases hd with hd | hd <;> rw [hd] <;>
      [exact le_abs.2 (Or.inr (by linarith)); exact le_abs.2 (Or.inl (by linarith))]
  · rcases hd with hd | hd <;> rw [hd, abs_le] <;> constructor <;> linarith

/-! ### The simplices -/

/-- The weight of coordinate `k` in the point `t` of the simplex with directions `d`. -/
def coef {i : ℕ} (d : Fin i → Fin n) (t : Fin (i + 1) → ℝ) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => d j = k), t j.succ

lemma coef_apply_of_injective {i : ℕ} {d : Fin i → Fin n} (hd : Injective d)
    (t : Fin (i + 1) → ℝ) (j : Fin i) : coef d t (d j) = t j.succ := by
  unfold coef
  rw [show Finset.univ.filter (fun j' => d j' = d j) = {j} by
    ext j'; simp [hd.eq_iff], Finset.sum_singleton]

lemma coef_of_notMem {i : ℕ} {d : Fin i → Fin n} {k : Fin n} (hk : k ∉ range d)
    (t : Fin (i + 1) → ℝ) : coef d t k = 0 := by
  unfold coef
  rw [show Finset.univ.filter (fun j => d j = k) = ∅ by
    ext j; simpa using fun h => hk ⟨j, h⟩, Finset.sum_empty]

lemma coef_nonneg {i : ℕ} (d : Fin i → Fin n) {t : Fin (i + 1) → ℝ} (ht : t ∈ Δ i)
    (k : Fin n) : 0 ≤ coef d t k :=
  Finset.sum_nonneg fun _ _ => ht.1 _

lemma coef_le_one {i : ℕ} (d : Fin i → Fin n) {t : Fin (i + 1) → ℝ} (ht : t ∈ Δ i)
    (k : Fin n) : coef d t k ≤ 1 := by
  calc coef d t k ≤ ∑ j : Fin i, t j.succ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => ht.1 _
    _ ≤ t 0 + ∑ j : Fin i, t j.succ := le_add_of_nonneg_left (ht.1 0)
    _ = 1 := by rw [← Fin.sum_univ_succ, ht.2]

lemma continuous_coef {i : ℕ} (d : Fin i → Fin n) (k : Fin n) :
    Continuous fun t : Fin (i + 1) → ℝ => coef d t k :=
  continuous_finsetSum _ fun _ _ => continuous_apply _

/-- The point `q + ε ∑ⱼ ±t_{j+1} e_{d j}` of the corner simplex with directions `d` and signs
`σ`, with `ε = 1/4`. -/
def corner {i : ℕ} (d : Fin i → Fin n) (σ : Fin n → Bool) (t : Fin (i + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => 1 / 2 + sgn (σ k) * coef d t k / 4

@[simp] lemma corner_apply {i : ℕ} (d : Fin i → Fin n) (σ : Fin n → Bool)
    (t : Fin (i + 1) → ℝ) (k : Fin n) : corner d σ t k = 1 / 2 + sgn (σ k) * coef d t k / 4 :=
  rfl

lemma continuous_corner {i : ℕ} (d : Fin i → Fin n) (σ : Fin n → Bool) :
    Continuous (corner d σ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
    continuous_const.add ((continuous_const.mul (continuous_coef d k)).div_const _))

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma nearQ_corner {i : ℕ} (d : Fin i → Fin n) (σ : Fin n → Bool) {t : Fin (i + 1) → ℝ}
    (ht : t ∈ Δ i) : NearQ (corner d σ t) := fun k => by
  rw [corner_apply, add_sub_cancel_left, abs_div, abs_mul, abs_sgn, one_mul,
    abs_of_nonneg (coef_nonneg d ht k)]
  have := coef_le_one d ht k
  norm_num
  linarith

/-- The embedded simplex `t ↦ (p, corner d σ t)`. -/
def torusSimplex {i : ℕ} (d : Fin i → Fin n) (hd : Injective d) (σ : Fin n → Bool) :
    EmbSimplex (FlatTorus n) i where
  toFun t := (base, mk (corner d σ t.1))
  isEmbedding := by
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuous_const.prodMk
        (continuous_mk.comp ((continuous_corner d σ).comp continuous_subtype_val))
    · intro t t' h
      simp only [Prod.mk.injEq, true_and] at h
      rw [mk_eq_mk_iff] at h
      -- the coordinates of the two corners differ by integers of absolute value `≤ 1/2`
      have hc : ∀ k, coef d t.1 k = coef d t'.1 k := fun k => by
        obtain ⟨z, hz⟩ := h k
        simp only [corner_apply] at hz
        have h1 := coef_nonneg d t.2 k
        have h2 := coef_le_one d t.2 k
        have h3 := coef_nonneg d t'.2 k
        have h4 := coef_le_one d t'.2 k
        have hs := abs_sgn (σ k)
        have hz' : |(z : ℝ)| ≤ 1 / 2 := by
          rw [← hz]
          have : 1 / 2 + sgn (σ k) * coef d t.1 k / 4 - (1 / 2 + sgn (σ k) * coef d t'.1 k / 4)
              = sgn (σ k) * (coef d t.1 k - coef d t'.1 k) / 4 := by ring
          rw [this, abs_div, abs_mul, hs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            div_le_iff₀ (by norm_num), abs_le]
          constructor <;> linarith
        have hz0 : z = 0 := by
          have : |z| ≤ 0 := by
            have : ((|z| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith
            have : |z| < 1 := by exact_mod_cast this
            omega
          exact abs_nonpos_iff.1 this
        rw [hz0, Int.cast_zero, sub_eq_zero] at hz
        have hs0 : sgn (σ k) ≠ 0 := fun h0 => by simp [h0] at hs
        have := hz
        field_simp at this
        rcases mul_eq_mul_left_iff.1 (by linarith : sgn (σ k) * coef d t.1 k =
          sgn (σ k) * coef d t'.1 k) with h' | h'
        · exact h'
        · exact absurd h' hs0
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · have e1 := t.2.2
        have e2 := t'.2.2
        rw [Fin.sum_univ_succ] at e1 e2
        have : ∑ j : Fin i, t.1 j.succ = ∑ j : Fin i, t'.1 j.succ :=
          Finset.sum_congr rfl fun j _ => by
            rw [← coef_apply_of_injective hd t.1 j, ← coef_apply_of_injective hd t'.1 j, hc]
        linarith
      · rw [← coef_apply_of_injective hd t.1 j, ← coef_apply_of_injective hd t'.1 j, hc]

@[simp] lemma torusSimplex_apply {i : ℕ} (d : Fin i → Fin n) (hd : Injective d)
    (σ : Fin n → Bool) (t : Δ i) : torusSimplex d hd σ t = (base, mk (corner d σ t.1)) := rfl

/-- The family `𝓕_i` of Section 3.1: the corner simplices of dimension `i` at `q`. -/
def torusFamily (n i : ℕ) : Set (EmbSimplex (FlatTorus n) i) :=
  {F | ∃ (d : Fin i → Fin n) (hd : Injective d) (σ : Fin n → Bool), F = torusSimplex d hd σ}

/-! ### GMPRs on the simplices -/

/-- The point `F t` as a point of `range F`. -/
def pt {i : ℕ} (F : EmbSimplex (FlatTorus n) i) (t : Δ i) : range F := ⟨F t, mem_range_self t⟩

lemma continuous_pt {i : ℕ} (F : EmbSimplex (FlatTorus n) i) : Continuous (pt F) :=
  F.continuous.subtype_mk _

/-- A GMPR on a corner simplex follows one set of directions throughout. -/
lemma exists_dir {i : ℕ} {d : Fin i → Fin n} {hd : Injective d} {σ : Fin n → Bool}
    (Γ : GMPR (FlatTorus n) (range (torusSimplex d hd σ))) :
    ∃ m : Fin n → Bool, ∀ t : Δ i, (∀ k, |lift (corner d σ t.1) m k| ≤ 1 / 2) ∧
      (Γ (pt _ t)).1 = segment 0 (lift (corner d σ t.1) m) := by
  have hform : ∀ t : Δ i, ∃ m : Fin n → Bool, (∀ k, |lift (corner d σ t.1) m k| ≤ 1 / 2) ∧
      (Γ (pt _ t)).1 = segment 0 (lift (corner d σ t.1) m) := fun t =>
    eq_geod (nearQ_corner d σ t.2) (by rw [Γ.π_apply]; rfl)
  choose f hf using hform
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hc : Continuous fun t => Γ (pt _ t) := Γ.continuous.comp (continuous_pt _)
    filter_upwards [Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4) |>
      (hc.tendsto t₀).eventually_mem] with t ht
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, f t k ≠ f t₀ k := by
      by_contra h; push Not at h; exact hne (funext h)
    have := quarter_le_dist (nearQ_corner d σ t.2) (nearQ_corner d σ t₀.2) hk
    rw [← (hf t).2, ← (hf t₀).2, ← Subtype.dist_eq] at this
    rw [Metric.mem_ball] at ht
    linarith
  obtain ⟨t₀⟩ : Nonempty (Δ i) := ⟨barycenter i⟩
  refine ⟨f t₀, fun t => ?_⟩
  have : PreconnectedSpace (Δ i) :=
    Subtype.preconnectedSpace (TopComb.convex_simplex _).isPreconnected
  have := hf t
  rwa [hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ t₀)] at this

/-- In the relative interior, the directions in the coordinates `d j` are forced. -/
lemma dir_eq_of_mem_openSimplex {i : ℕ} {d : Fin i → Fin n} (hd : Injective d)
    {σ : Fin n → Bool} {t : Δ i} (ht : t ∈ openSimplex i) {m : Fin n → Bool}
    (hm : ∀ k, |lift (corner d σ t.1) m k| ≤ 1 / 2) (j : Fin i) : m (d j) = σ (d j) := by
  have h := hm (d j)
  have hpos : 0 < coef d t.1 (d j) := by rw [coef_apply_of_injective hd]; exact ht _
  rw [lift_apply, corner_apply] at h
  cases hσ : σ (d j) <;> cases hm' : m (d j) <;> simp only [hσ, hm', sgn, ind] at h ⊢ <;>
    rw [abs_le] at h <;> norm_num at h <;> linarith [h.1, h.2]

/-- Directions that agree with the signs on the coordinates `d j` give nearest lifts on the
whole simplex. -/
lemma abs_lift_le {i : ℕ} {d : Fin i → Fin n} {σ m : Fin n → Bool}
    (hm : ∀ j, m (d j) = σ (d j)) {t : Fin (i + 1) → ℝ} (ht : t ∈ Δ i) (k : Fin n) :
    |lift (corner d σ t) m k| ≤ 1 / 2 := by
  rw [lift_apply, corner_apply]
  have h1 := coef_nonneg d ht k
  have h2 := coef_le_one d ht k
  by_cases hk : k ∈ range d
  · obtain ⟨j, rfl⟩ := hk
    rw [hm j]
    cases σ (d j) <;> simp only [sgn, ind] <;> rw [abs_le] <;> constructor <;> norm_num <;>
      linarith
  · rw [coef_of_notMem hk]
    cases m k <;> norm_num [ind]

/-- The GMPR on a corner simplex with given directions. -/
def gmprOf {i : ℕ} (d : Fin i → Fin n) (hd : Injective d) (σ m : Fin n → Bool)
    (hm : ∀ j, m (d j) = σ (d j)) : GMPR (FlatTorus n) (range (torusSimplex d hd σ)) where
  toFun e :=
    let t := (torusSimplex d hd σ).isEmbedding.toHomeomorph.symm e
    geod (lift (corner d σ t.1) m) (abs_lift_le hm t.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_segment 0).comp ((continuous_lift m).comp ((continuous_corner d σ).comp
      (continuous_subtype_val.comp
        (torusSimplex d hd σ).isEmbedding.toHomeomorph.symm.continuous)))
  π_toFun e := by
    obtain ⟨_, t, rfl⟩ := e
    have := (torusSimplex d hd σ).isEmbedding.toHomeomorph_symm_apply t
    simp only [π_geod, mk_lift]
    rw [show (⟨torusSimplex d hd σ t, _⟩ : range (torusSimplex d hd σ)) =
      ⟨(torusSimplex d hd σ).toFun t, mem_range_self t⟩ from rfl, this]
    rfl

lemma gmprOf_apply {i : ℕ} (d : Fin i → Fin n) (hd : Injective d) (σ m : Fin n → Bool)
    (hm : ∀ j, m (d j) = σ (d j)) (t : Δ i) :
    (gmprOf d hd σ m hm (pt _ t)).1 = segment 0 (lift (corner d σ t.1) m) := by
  have h : (torusSimplex d hd σ).isEmbedding.toHomeomorph.symm (pt _ t) = t :=
    (torusSimplex d hd σ).isEmbedding.toHomeomorph_symm_apply t
  change segment 0 (lift (corner d σ
    ((torusSimplex d hd σ).isEmbedding.toHomeomorph.symm (pt _ t)).1) m) = _
  rw [h]

/-! ### Hypotheses (a)–(c) of Theorem 2.1 -/

/-- Hypothesis (a): the families are nonempty. -/
lemma torusFamily_nonempty {i : ℕ} (hi : i ≤ n) : (torusFamily n i).Nonempty :=
  ⟨_, Fin.castLE hi, Fin.castLE_injective hi, fun _ => true, rfl⟩

/-- Hypothesis (b): every geodesic over the relative interior extends to a GMPR. -/
lemma torusFamily_extends {i : ℕ} {F : EmbSimplex (FlatTorus n) i} (hF : F ∈ torusFamily n i)
    (γ : GX (FlatTorus n)) (hγ : π γ ∈ relint F) :
    ∃ Γ : GMPR (FlatTorus n) (range F), Γ.Extends {γ} := by
  obtain ⟨d, hd, σ, rfl⟩ := hF
  obtain ⟨t, ht, hπ⟩ := hγ
  obtain ⟨m, hm, hγm⟩ := eq_geod (nearQ_corner d σ t.2) hπ.symm
  have hmd := dir_eq_of_mem_openSimplex hd ht hm
  refine ⟨gmprOf d hd σ m hmd, ?_⟩
  rw [GMPR.extends_singleton_iff]
  refine ⟨⟨t, hπ⟩, ?_⟩
  apply Subtype.ext
  rw [hγm, ← gmprOf_apply d hd σ m hmd t]
  congr 2
  exact Subtype.ext hπ.symm

/-- The GMPRs on a corner simplex correspond to directions: there are finitely many. -/
lemma finite_gmpr {i : ℕ} (d : Fin i → Fin n) (hd : Injective d) (σ : Fin n → Bool) :
    Finite (GMPR (FlatTorus n) (range (torusSimplex d hd σ))) := by
  refine Finite.of_injective (fun Γ => (exists_dir Γ).choose) fun Γ Γ' h => ?_
  ext ⟨_, t, rfl⟩ : 2
  have e1 := ((exists_dir Γ).choose_spec t).2
  have e2 := ((exists_dir Γ').choose_spec t).2
  simp only at h
  rw [h] at e1
  exact congrArg (fun G : C(unitInterval, FlatTorus n) => G) (e1.trans e2.symm) ▸ rfl

/-- Hypothesis (c) of Theorem 2.1 for the corner simplices. -/
lemma torusFamily_face {i : ℕ} (hi : i < n) {F : EmbSimplex (FlatTorus n) i}
    (hF : F ∈ torusFamily n i) (Γ : GMPR (FlatTorus n) (range F)) :
    ∃ F' ∈ torusFamily n (i + 1), IsFace F F' ∧
      Disjoint (range Γ) (closure (π ⁻¹' relint F')) ∧ Finite (GMPR (FlatTorus n) (range F')) := by
  obtain ⟨d, hd, σ, rfl⟩ := hF
  obtain ⟨m, hm⟩ := exists_dir Γ
  -- a direction `k` not used by `d`
  obtain ⟨k, hk⟩ : ∃ k, k ∉ range d := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective d (fun k => h k)
    simp at this
    omega
  have hd' : Injective (Fin.snoc d k : Fin (i + 1) → Fin n) := by
    intro a b hab
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
    · rfl
    · exact absurd ⟨_, hab.symm⟩ hk
    · exact absurd ⟨_, hab⟩ hk
    · rw [hd hab]
  set σ' := Function.update σ k (!m k)
  refine ⟨torusSimplex (Fin.snoc d k) hd' σ', ⟨_, hd', σ', rfl⟩, ?_, ?_, finite_gmpr _ _ _⟩
  · -- the face `t_{i+1} = 0`
    refine IsFace.of_faceMap (Fin.last (i + 1)) fun t => ?_
    simp only [torusSimplex_apply, Prod.mk.injEq, true_and]
    congr 1
    ext k'
    simp only [corner_apply]
    have hcoef : coef (Fin.snoc d k : Fin (i + 1) → Fin n) (faceMap (Fin.last (i + 1)) t).1 k' =
        coef d t.1 k' := by
      unfold coef
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [faceMap, Fin.insertNth_last', Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last]
      simp only [ite_self, add_zero, Fin.succ_castSucc]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.snoc_castSucc]
    rw [hcoef]
    by_cases hkk : k' = k
    · subst hkk; rw [coef_of_notMem hk]; simp
    · simp [σ', Function.update_of_ne hkk]
  · -- the separation
    rw [Set.disjoint_left]
    rintro _ ⟨⟨_, t, rfl⟩, rfl⟩ hcl
    obtain ⟨G, hG, hdist⟩ := Metric.mem_closure_iff.1 hcl (1 / 4) (by norm_num)
    obtain ⟨t', ht', hπ⟩ := hG
    obtain ⟨m', hm', hGm⟩ := eq_geod (nearQ_corner _ σ' t'.2) hπ.symm
    have hk' : m' k = σ' k := by
      have := dir_eq_of_mem_openSimplex hd' ht' hm' (Fin.last i)
      simpa using this
    have hne : m k ≠ m' k := by
      rw [hk']; simp [σ']
    have := quarter_le_dist (nearQ_corner d σ t.2) (nearQ_corner (Fin.snoc d k) σ' t'.2) hne
    rw [← (hm t).2, ← hGm, ← Subtype.dist_eq] at this
    exact absurd hdist (not_lt.2 (by simpa [pt] using this))

end TorusBound

open TorusBound

/-- **Section 3.1.** Every partition of `ℝⁿ/ℤⁿ × ℝⁿ/ℤⁿ` into sets with geodesic motion planning
rules has at least `n + 1` parts. -/
theorem torus_planner_card (n : ℕ) {m : ℕ} (E : Fin m → Set (FlatTorus n × FlatTorus n))
    (hE : IsPartition E) (σ : ∀ j, GMPR (FlatTorus n) (E j)) : n + 1 ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j, -⟩ := Set.mem_iUnion.1 (hE.2.symm ▸ mem_univ ((0, 0) : FlatTorus 0 × FlatTorus 0))
    exact Nat.succ_le_of_lt j.pos
  · have := theorem_2_1_card (k₀ := 0) (k := n) hn (torusFamily n)
      (fun i hi => torusFamily_nonempty hi.2)
      (fun i _ F hF γ hγ => torusFamily_extends hF γ hγ)
      (fun i _ hi F hF Γ => torusFamily_face hi hF Γ) E hE σ
    simpa using this

/-- **Section 3.1.** The geodesic complexity of the flat torus `ℝⁿ/ℤⁿ` is at least `n`. -/
theorem torus_GC (n : ℕ) : (n : ℕ∞) ≤ GC (FlatTorus n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := theorem_2_1 (k₀ := 0) (k := n) hn (torusFamily n)
      (fun i hi => torusFamily_nonempty hi.2)
      (fun i _ F hF γ hγ => torusFamily_extends hF γ hγ)
      (fun i _ hi F hF Γ => torusFamily_face hi hF Γ)
    simpa using this

end GeodesicComplexity
