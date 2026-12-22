module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Piecewise
public import Mathlib.Order.UpperLower.Basic

/-!
# Spindle neighbourhoods

The spindle maps of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Section V.1, p. 225. For a space `Y`, put `J = [0, 1)` and let `μ : Y → [0, 1]` be
a map. The **spindle neighbourhood** `S_μ = {(b, t) | t < μ(b)}` of `U_μ × {0}` in `Y × J`, where
`U_μ = {b | μ(b) > 0}`, is open. The map `φ_μ : Y × J → Y × J` of the book is the identity off
`S_μ`, collapses `S_{μ/2}` onto the zero slice and stretches `S_μ - S_{μ/2}` onto `S_μ`; here it
is `TopComb.Collaring.collapse μ`, given by `(b, t) ↦ (b, max 0 (min t (2t - μ(b))))`. Its inverse
on `Y × J - S_{μ/2}` is `TopComb.Collaring.expand μ`, `(b, s) ↦ (b, max s ((s + μ(b)) / 2))`.
Both preserve the verticals `{b} × J`.

* `TopComb.Collaring.exists_spindle_subset`: for a paracompact normal `Y`, a cozero set
  `U = {ρ > 0}` and an open neighbourhood `N` of `U × {0}`, there is `μ` with `U_μ = U` and
  `S_μ ⊆ N` (the spindle neighbourhoods of `U × {0}` form a neighbourhood basis, p. 225).
* `TopComb.Collaring.straighten`: the map `f' = φ_μ⁻¹ f φ_μ` off `S_{μ/2}`, the identity on
  `S_{μ/2}`, of the proof of Lemma V.1.1; `TopComb.Collaring.straighten_continuousOn`,
  `TopComb.Collaring.straighten_straighten` and `TopComb.Collaring.mapsTo_straighten` show that
  it is again a homeomorphism between the given sets.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function

namespace TopComb

namespace Collaring

/-- The zero of the depth parameter `J = [0, 1)`. -/
def zeroJ : Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩

@[simp] theorem coe_zeroJ : ((zeroJ : Ico (0 : ℝ) 1) : ℝ) = 0 := rfl

theorem zeroJ_le (t : Ico (0 : ℝ) 1) : zeroJ ≤ t := t.2.1

variable {Y : Type*}

/-- **Spindle neighbourhood** (Bredon, *Introduction to Compact Transformation Groups*, p. 225).
`S_μ = {(b, t) | t < μ(b)}`. -/
def spindle (μ : Y → ℝ) : Set (Y × Ico (0 : ℝ) 1) := {p | (p.2 : ℝ) < μ p.1}

theorem mem_spindle {μ : Y → ℝ} {p : Y × Ico (0 : ℝ) 1} : p ∈ spindle μ ↔ (p.2 : ℝ) < μ p.1 :=
  Iff.rfl

theorem isOpen_spindle [TopologicalSpace Y] {μ : Y → ℝ} (hμ : Continuous μ) : IsOpen (spindle μ) :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) (hμ.comp continuous_fst)

theorem spindle_mono {μ ν : Y → ℝ} (h : ∀ y, μ y ≤ ν y) : spindle μ ⊆ spindle ν :=
  fun p hp => lt_of_lt_of_le hp (h p.1)

/-- A spindle is closed downwards along the verticals. -/
theorem mem_spindle_of_le {μ : Y → ℝ} {p : Y × Ico (0 : ℝ) 1} (hp : p ∈ spindle μ)
    {s : Ico (0 : ℝ) 1} (hs : s ≤ p.2) : (p.1, s) ∈ spindle μ :=
  show (s : ℝ) < μ p.1 from lt_of_le_of_lt (show (s : ℝ) ≤ p.2 from hs) hp

theorem mk_zero_mem_spindle {μ : Y → ℝ} {y : Y} : (y, zeroJ) ∈ spindle μ ↔ 0 < μ y := Iff.rfl

theorem closure_spindle_subset [TopologicalSpace Y] {μ : Y → ℝ} (hμ : Continuous μ) :
    closure (spindle μ) ⊆ {p | (p.2 : ℝ) ≤ μ p.1} :=
  closure_minimal (fun q hq => show (q.2 : ℝ) ≤ μ q.1 from le_of_lt hq)
    (isClosed_le (continuous_subtype_val.comp continuous_snd) (hμ.comp continuous_fst))

theorem fst_mem_closure_of_mem_closure_spindle [TopologicalSpace Y] {μ : Y → ℝ}
    {p : Y × Ico (0 : ℝ) 1}
    (hp : p ∈ closure (spindle μ)) : p.1 ∈ closure {y | 0 < μ y} := by
  have h : MapsTo Prod.fst (spindle μ) {y | 0 < μ y} := fun q hq => lt_of_le_of_lt q.2.2.1 hq
  exact map_mem_closure continuous_fst hp h

/-- **The book's map `φ_μ`.** `(b, t) ↦ (b, max 0 (min t (2t - μ(b))))`: the identity where
`t ≥ μ(b)`, the zero slice where `t ≤ μ(b)/2`, and linear in between. -/
def collapse (μ : Y → ℝ) (p : Y × Ico (0 : ℝ) 1) : Y × Ico (0 : ℝ) 1 :=
  (p.1, ⟨max 0 (min (p.2 : ℝ) (2 * p.2 - μ p.1)), le_max_left _ _,
    max_lt zero_lt_one ((min_le_left _ _).trans_lt p.2.2.2)⟩)

/-- **The inverse of `φ_μ` off `S_{μ/2}`.** `(b, s) ↦ (b, max s ((s + μ(b)) / 2))` (with `μ`
capped at `1`). -/
def expand (μ : Y → ℝ) (p : Y × Ico (0 : ℝ) 1) : Y × Ico (0 : ℝ) 1 :=
  (p.1, ⟨max (p.2 : ℝ) ((p.2 + min (μ p.1) 1) / 2), le_max_of_le_left p.2.2.1,
    max_lt p.2.2.2 (by linarith [p.2.2.2, min_le_right (μ p.1) 1])⟩)

@[simp] theorem collapse_fst (μ : Y → ℝ) (p : Y × Ico (0 : ℝ) 1) : (collapse μ p).1 = p.1 := rfl

@[simp] theorem expand_fst (μ : Y → ℝ) (p : Y × Ico (0 : ℝ) 1) : (expand μ p).1 = p.1 := rfl

theorem coe_collapse_snd (μ : Y → ℝ) (p : Y × Ico (0 : ℝ) 1) :
    ((collapse μ p).2 : ℝ) = max 0 (min (p.2 : ℝ) (2 * p.2 - μ p.1)) := rfl

variable {μ : Y → ℝ}

theorem coe_expand_snd (hμ1 : ∀ y, μ y ≤ 1) (p : Y × Ico (0 : ℝ) 1) :
    ((expand μ p).2 : ℝ) = max (p.2 : ℝ) ((p.2 + μ p.1) / 2) := by
  simp only [expand, min_eq_left (hμ1 p.1)]

theorem collapse_snd_le (p : Y × Ico (0 : ℝ) 1) : (collapse μ p).2 ≤ p.2 := by
  change ((collapse μ p).2 : ℝ) ≤ p.2
  rw [coe_collapse_snd]
  exact max_le p.2.2.1 (min_le_left _ _)

theorem le_expand_snd (p : Y × Ico (0 : ℝ) 1) : p.2 ≤ (expand μ p).2 :=
  le_max_left (p.2 : ℝ) _

theorem expand_snd_le (hμ1 : ∀ y, μ y ≤ 1) (p : Y × Ico (0 : ℝ) 1) :
    ((expand μ p).2 : ℝ) ≤ max (p.2 : ℝ) (μ p.1) := by
  rw [coe_expand_snd hμ1]
  refine max_le (le_max_left _ _) ?_
  rcases le_total (p.2 : ℝ) (μ p.1) with h | h
  · exact (by linarith : ((p.2 : ℝ) + μ p.1) / 2 ≤ μ p.1).trans (le_max_right _ _)
  · exact (by linarith : ((p.2 : ℝ) + μ p.1) / 2 ≤ p.2).trans (le_max_left _ _)

/-- `φ_μ` is monotone along each vertical. -/
theorem collapse_snd_mono {y : Y} {s t : Ico (0 : ℝ) 1} (h : s ≤ t) :
    (collapse μ (y, s)).2 ≤ (collapse μ (y, t)).2 := by
  change ((collapse μ (y, s)).2 : ℝ) ≤ (collapse μ (y, t)).2
  rw [coe_collapse_snd, coe_collapse_snd]
  have h' : (s : ℝ) ≤ t := h
  exact max_le_max le_rfl (min_le_min h' (by linarith))

theorem collapse_of_le {p : Y × Ico (0 : ℝ) 1} (h : μ p.1 ≤ p.2) : collapse μ p = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_collapse_snd, min_eq_left (by linarith), max_eq_right p.2.2.1]

theorem collapse_of_le_half {p : Y × Ico (0 : ℝ) 1} (h : (p.2 : ℝ) ≤ μ p.1 / 2) :
    collapse μ p = (p.1, zeroJ) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_collapse_snd, max_eq_left]
  · rfl
  · exact (min_le_right _ _).trans (by linarith)

theorem expand_of_le (hμ1 : ∀ y, μ y ≤ 1) {p : Y × Ico (0 : ℝ) 1} (h : μ p.1 ≤ p.2) :
    expand μ p = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_expand_snd hμ1, max_eq_left (by linarith)]

theorem expand_zero (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∀ y, μ y ≤ 1) (y : Y) :
    ((expand μ (y, zeroJ)).2 : ℝ) = μ y / 2 := by
  rw [coe_expand_snd hμ1]
  simp only [coe_zeroJ, zero_add]
  exact max_eq_right (by linarith [hμ0 y])

theorem collapse_expand (hμ1 : ∀ y, μ y ≤ 1) (p : Y × Ico (0 : ℝ) 1) :
    collapse μ (expand μ p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_collapse_snd, coe_expand_snd hμ1, expand_fst]
  have h0 := p.2.2.1
  rcases le_total (μ p.1) p.2 with h | h
  · rw [max_eq_left (by linarith : ((p.2 : ℝ) + μ p.1) / 2 ≤ p.2),
      min_eq_left (by linarith : (p.2 : ℝ) ≤ 2 * p.2 - μ p.1), max_eq_right h0]
  · rw [max_eq_right (by linarith : (p.2 : ℝ) ≤ (p.2 + μ p.1) / 2),
      show 2 * (((p.2 : ℝ) + μ p.1) / 2) - μ p.1 = p.2 by ring,
      min_eq_right (by linarith : (p.2 : ℝ) ≤ (p.2 + μ p.1) / 2), max_eq_right h0]

theorem expand_collapse (hμ1 : ∀ y, μ y ≤ 1) {p : Y × Ico (0 : ℝ) 1}
    (h : μ p.1 / 2 ≤ p.2) : expand μ (collapse μ p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_expand_snd hμ1, coe_collapse_snd, collapse_fst]
  have h0 := p.2.2.1
  rcases le_total (μ p.1) p.2 with h' | h'
  · rw [min_eq_left (by linarith : (p.2 : ℝ) ≤ 2 * p.2 - μ p.1), max_eq_right h0,
      max_eq_left (by linarith : ((p.2 : ℝ) + μ p.1) / 2 ≤ p.2)]
  · rw [min_eq_right (by linarith : 2 * (p.2 : ℝ) - μ p.1 ≤ p.2),
      max_eq_right (by linarith : (0 : ℝ) ≤ 2 * p.2 - μ p.1),
      max_eq_right (by linarith : 2 * (p.2 : ℝ) - μ p.1 ≤ (2 * p.2 - μ p.1 + μ p.1) / 2)]
    ring

/-- The **half spindle** `S_{μ/2}`. -/
def halfSpindle (μ : Y → ℝ) : Set (Y × Ico (0 : ℝ) 1) := spindle fun y => μ y / 2

theorem mem_halfSpindle {p : Y × Ico (0 : ℝ) 1} : p ∈ halfSpindle μ ↔ (p.2 : ℝ) < μ p.1 / 2 :=
  Iff.rfl

theorem isOpen_halfSpindle [TopologicalSpace Y] (hμ : Continuous μ) : IsOpen (halfSpindle μ) :=
  isOpen_spindle (hμ.div_const 2)

theorem halfSpindle_subset_spindle (hμ0 : ∀ y, 0 ≤ μ y) : halfSpindle μ ⊆ spindle μ :=
  spindle_mono fun y => by linarith [hμ0 y]

theorem expand_notMem_halfSpindle (hμ1 : ∀ y, μ y ≤ 1) (p : Y × Ico (0 : ℝ) 1) :
    expand μ p ∉ halfSpindle μ := by
  rw [mem_halfSpindle, not_lt, coe_expand_snd hμ1, expand_fst]
  exact le_max_of_le_right (by linarith [p.2.2.1])

theorem collapse_mem_spindle {p : Y × Ico (0 : ℝ) 1} (hp : p ∈ spindle μ) :
    collapse μ p ∈ spindle μ :=
  show ((collapse μ p).2 : ℝ) < μ p.1 from
    lt_of_le_of_lt (show ((collapse μ p).2 : ℝ) ≤ p.2 from collapse_snd_le p) hp

theorem expand_mem_spindle (hμ1 : ∀ y, μ y ≤ 1) {p : Y × Ico (0 : ℝ) 1} (hp : p ∈ spindle μ) :
    expand μ p ∈ spindle μ := by
  rw [mem_spindle, coe_expand_snd hμ1, expand_fst]
  exact max_lt hp (by linarith [show (p.2 : ℝ) < μ p.1 from hp])

/-- `φ_μ` maps a set containing `S_μ` into itself. -/
theorem collapse_mem {A : Set (Y × Ico (0 : ℝ) 1)} (hA : spindle μ ⊆ A) {p : Y × Ico (0 : ℝ) 1}
    (hp : p ∈ A) : collapse μ p ∈ A := by
  by_cases h : p ∈ spindle μ
  · exact hA (collapse_mem_spindle h)
  · rwa [collapse_of_le (not_lt.1 h)]

theorem expand_mem (hμ1 : ∀ y, μ y ≤ 1) {A : Set (Y × Ico (0 : ℝ) 1)} (hA : spindle μ ⊆ A)
    {p : Y × Ico (0 : ℝ) 1} (hp : p ∈ A) : expand μ p ∈ A := by
  by_cases h : p ∈ spindle μ
  · exact hA (expand_mem_spindle hμ1 h)
  · rwa [expand_of_le hμ1 (not_lt.1 h)]

theorem continuous_collapse [TopologicalSpace Y] (hμ : Continuous μ) : Continuous (collapse μ) := by
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  have h2 : Continuous fun p : Y × Ico (0 : ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_const.max (h2.min ((continuous_const.mul h2).sub (hμ.comp continuous_fst)))

theorem continuous_expand [TopologicalSpace Y] (hμ : Continuous μ) : Continuous (expand μ) := by
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  have h2 : Continuous fun p : Y × Ico (0 : ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact h2.max ((h2.add ((hμ.comp continuous_fst).min continuous_const)).div_const 2)

/-! ### The map `f'` of Lemma V.1.1 -/

open scoped Classical in
/-- **The straightened map** of the proof of Lemma V.1.1 (p. 226): the identity on `S_{μ/2}` and
`φ_μ⁻¹ f φ_μ` elsewhere. -/
def straighten (μ : Y → ℝ) (f : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1) :
    Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1 :=
  (halfSpindle μ).piecewise id (expand μ ∘ f ∘ collapse μ)

theorem straighten_of_mem {f : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1} {p : Y × Ico (0 : ℝ) 1}
    (hp : p ∈ halfSpindle μ) : straighten μ f p = p := by
  classical
  exact (halfSpindle μ).piecewise_eq_of_mem _ _ hp

theorem straighten_of_notMem {f : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1}
    {p : Y × Ico (0 : ℝ) 1} (hp : p ∉ halfSpindle μ) :
    straighten μ f p = expand μ (f (collapse μ p)) := by
  classical
  exact (halfSpindle μ).piecewise_eq_of_notMem _ _ hp

/-- The straightened map fixes `(b, 0)` when `f` does. -/
theorem straighten_zero (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∀ y, μ y ≤ 1)
    {f : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1} {y : Y} (hf : f (y, zeroJ) = (y, zeroJ)) :
    straighten μ f (y, zeroJ) = (y, zeroJ) := by
  rcases (hμ0 y).lt_or_eq with h | h
  · exact straighten_of_mem (show ((zeroJ : Ico (0 : ℝ) 1) : ℝ) < μ y / 2 by
      rw [coe_zeroJ]; linarith)
  · have hle : μ (y, zeroJ).1 ≤ ((y, zeroJ).2 : ℝ) := by simp [← h]
    rw [straighten_of_notMem (fun hm => absurd hm (not_lt.2 (by
      change μ y / 2 ≤ ((zeroJ : Ico (0 : ℝ) 1) : ℝ); rw [coe_zeroJ, ← h]; norm_num))),
      collapse_of_le hle, hf, expand_of_le hμ1 hle]

theorem fst_mem_closure_of_mem_closure_halfSpindle [TopologicalSpace Y]
    {p : Y × Ico (0 : ℝ) 1} (hp : p ∈ closure (halfSpindle μ)) :
    p.1 ∈ closure {y | 0 < μ y} := by
  have h := fst_mem_closure_of_mem_closure_spindle hp
  have he : {y | 0 < μ y / 2} = {y | 0 < μ y} := by
    ext y; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rwa [he] at h

/-- Off `S_μ`, where also `f` avoids `S_μ`, the straightened map is `f`. -/
theorem straighten_eq_self (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∀ y, μ y ≤ 1)
    {f : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1} {p : Y × Ico (0 : ℝ) 1} (hp : p ∉ spindle μ)
    (hfp : f p ∉ spindle μ) : straighten μ f p = f p := by
  rw [straighten_of_notMem fun h => hp (halfSpindle_subset_spindle hμ0 h),
    collapse_of_le (not_lt.1 hp), expand_of_le hμ1 (not_lt.1 hfp)]

/-- The straightened map preserves the first coordinate whenever `f` does. -/
theorem straighten_fst {f : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1} (p : Y × Ico (0 : ℝ) 1) :
    (straighten μ f p).1 = p.1 ∨ (straighten μ f p).1 = (f (collapse μ p)).1 := by
  by_cases hp : p ∈ halfSpindle μ
  · exact Or.inl (by rw [straighten_of_mem hp])
  · exact Or.inr (by rw [straighten_of_notMem hp, expand_fst])

variable (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∀ y, μ y ≤ 1)
  {A₁ A₂ : Set (Y × Ico (0 : ℝ) 1)} {f g : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1}
include hμ0 hμ1

theorem mapsTo_straighten (hA₁ : spindle μ ⊆ A₁) (hA₂ : spindle μ ⊆ A₂) (hf : MapsTo f A₁ A₂) :
    MapsTo (straighten μ f) A₁ A₂ := by
  intro p hp
  by_cases h : p ∈ halfSpindle μ
  · rw [straighten_of_mem h]
    exact hA₂ (halfSpindle_subset_spindle hμ0 h)
  · rw [straighten_of_notMem h]
    exact expand_mem hμ1 hA₂ (hf (collapse_mem hA₁ hp))

omit hμ0 in
/-- The straightened maps of mutually inverse maps are mutually inverse. -/
theorem straighten_straighten (hA₁ : spindle μ ⊆ A₁) (hgf : ∀ p ∈ A₁, g (f p) = p) {p}
    (hp : p ∈ A₁) : straighten μ g (straighten μ f p) = p := by
  by_cases h : p ∈ halfSpindle μ
  · rw [straighten_of_mem h, straighten_of_mem h]
  · rw [straighten_of_notMem h, straighten_of_notMem (expand_notMem_halfSpindle hμ1 _),
      collapse_expand hμ1, hgf _ (collapse_mem hA₁ hp), expand_collapse hμ1 (not_lt.1 h)]

/-- **Continuity of the straightened map.** If `f` fixes the points `(b, 0)` of `A₁` in the
closure of `S_{μ/2}`, then `f'` is continuous on `A₁` when `f` is. -/
theorem straighten_continuousOn [TopologicalSpace Y] (hμc : Continuous μ) (hA₁ : spindle μ ⊆ A₁)
    (hfc : ContinuousOn f A₁)
    (hfix : ∀ y, (y, zeroJ) ∈ A₁ → (y, zeroJ) ∈ closure (halfSpindle μ) →
      f (y, zeroJ) = (y, zeroJ)) :
    ContinuousOn (straighten μ f) A₁ := by
  classical
  have hcl : IsClosed (halfSpindle μ)ᶜ := (isOpen_halfSpindle hμc).isClosed_compl
  refine ContinuousOn.piecewise (fun p hp => ?_) continuousOn_id ?_
  · -- on the frontier `t = μ(b)/2`, the map `φ_μ` sends `p` to `(b, 0)`
    obtain ⟨hpA, hpcl, hpint⟩ := hp
    have hpn : p ∉ halfSpindle μ := by
      rwa [(isOpen_halfSpindle hμc).interior_eq] at hpint
    have hle : (p.2 : ℝ) ≤ μ p.1 / 2 :=
      closure_spindle_subset (hμc.div_const 2) hpcl
    have hc : collapse μ p = (p.1, zeroJ) := collapse_of_le_half hle
    have heq : (p.2 : ℝ) = μ p.1 / 2 := le_antisymm hle (not_lt.1 hpn)
    have hcA : (p.1, zeroJ) ∈ A₁ := hc ▸ collapse_mem hA₁ hpA
    have hccl : (p.1, zeroJ) ∈ closure (halfSpindle μ) := by
      rcases (hμ0 p.1).lt_or_eq with h | h
      · exact subset_closure (show (0 : ℝ) < μ p.1 / 2 by linarith)
      · have : p = (p.1, zeroJ) := Prod.ext rfl (Subtype.ext (by rw [heq, ← h]; simp))
        exact this ▸ hpcl
    change p = expand μ (f (collapse μ p))
    rw [hc, hfix _ hcA hccl]
    exact Prod.ext rfl (Subtype.ext (by rw [expand_zero hμ0 hμ1, heq]))
  · rw [hcl.closure_eq]
    refine (continuous_expand hμc).comp_continuousOn
      (hfc.comp (continuous_collapse hμc).continuousOn fun p hp => collapse_mem hA₁ hp.1)

omit hμ0 hμ1

/-! ### Spindle neighbourhoods form a neighbourhood basis -/

/-- The convex set of admissible depths at `y` for the `n`-th step. -/
private def depthSet (ρ : Y → ℝ) (N : Set (Y × Ico (0 : ℝ) 1)) (n : ℕ) (y : Y) : Set ℝ :=
  {r | 0 ≤ r ∧ r ≤ 1 ∧ (∀ s : Ico (0 : ℝ) 1, (s : ℝ) < r → (y, s) ∈ N) ∧
    (1 / ((n : ℝ) + 1) ≤ ρ y → 0 < r) ∧ (ρ y ≤ 0 → r = 0)}

private theorem convex_depthSet (ρ : Y → ℝ) (N : Set (Y × Ico (0 : ℝ) 1)) (n : ℕ) (y : Y) :
    Convex ℝ (depthSet ρ N n y) := by
  refine OrdConnected.convex ⟨fun a ha b hb r hr => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ha.1.trans hr.1
  · exact hr.2.trans hb.2.1
  · exact fun s hs => hb.2.2.1 s (hs.trans_le hr.2)
  · exact fun h => (ha.2.2.2.1 h).trans_le hr.1
  · intro h
    have h1 := ha.2.2.2.2 h
    have h2 := hb.2.2.2.2 h
    exact le_antisymm (h2 ▸ hr.2) (h1 ▸ hr.1)

/-- **The spindle neighbourhoods of `U × {0}` form a neighbourhood basis** (Bredon,
*Introduction to Compact Transformation Groups*, p. 225). Let `Y` be paracompact and normal, `U`
the cozero set `{ρ > 0}` of a map `ρ`, and `N` an open neighbourhood of `U × {0}` in `Y × J`.
Then there is a map `μ : Y → [0, 1]` with `U_μ = U` and `S_μ ⊆ N`. -/
theorem exists_spindle_subset [TopologicalSpace Y] [NormalSpace Y] [ParacompactSpace Y] {ρ : Y → ℝ}
    (hρ : Continuous ρ) {N : Set (Y × Ico (0 : ℝ) 1)} (hN : IsOpen N)
    (hUN : ∀ y, 0 < ρ y → (y, zeroJ) ∈ N) :
    ∃ μ : Y → ℝ, Continuous μ ∧ (∀ y, 0 ≤ μ y) ∧ (∀ y, μ y ≤ 1) ∧
      (∀ y, 0 < μ y ↔ 0 < ρ y) ∧ spindle μ ⊆ N := by
  have hloc : ∀ n : ℕ, ∃ ε : C(Y, ℝ), ∀ y, ε y ∈ depthSet ρ N n y := fun n =>
    exists_continuous_forall_mem_convex_of_local (convex_depthSet ρ N n) fun y₀ => by
      by_cases hy₀ : 0 < ρ y₀
      · -- a product neighbourhood of `(y₀, 0)` inside `N`
        have hN0 : N ∈ 𝓝 (y₀, zeroJ) := hN.mem_nhds (hUN y₀ hy₀)
        rw [nhds_prod_eq] at hN0
        obtain ⟨W, hW, V, hV, hWV⟩ := mem_prod_iff.1 hN0
        obtain ⟨ε, hε, hεV⟩ : ∃ ε > (0 : ℝ), ∀ s : Ico (0 : ℝ) 1, (s : ℝ) < ε → s ∈ V := by
          have hV' : V ∈ 𝓝 (zeroJ : Ico (0 : ℝ) 1) := hV
          rw [nhds_subtype, mem_comap] at hV'
          obtain ⟨T, hT, hTV⟩ := hV'
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
          refine ⟨ε, hε, fun s hs => hTV (hball ?_)⟩
          rw [Metric.mem_ball, Real.dist_eq, coe_zeroJ, sub_zero, abs_of_nonneg s.2.1]
          exact hs
        refine ⟨W ∩ {y | 0 < ρ y}, inter_mem hW ((isOpen_lt continuous_const hρ).mem_nhds hy₀),
          fun _ => min ε 1, continuousOn_const, fun y hy => ⟨le_min hε.le zero_le_one,
            min_le_right _ _, fun s hs => hWV ⟨hy.1, hεV s (hs.trans_le (min_le_left _ _))⟩,
            fun _ => lt_min hε zero_lt_one, fun h => absurd hy.2 (not_lt.2 h)⟩⟩
      · refine ⟨{y | ρ y < 1 / ((n : ℝ) + 1)}, (isOpen_lt hρ continuous_const).mem_nhds
          ((not_lt.1 hy₀).trans_lt (by positivity)), fun _ => 0, continuousOn_const,
          fun y hy => ⟨le_rfl, zero_le_one, fun s hs => absurd s.2.1 (not_le.2 hs), fun h =>
            absurd hy (not_lt.2 h), fun _ => rfl⟩⟩
  choose ε hε using hloc
  set μ : Y → ℝ := fun y => ∑' n : ℕ, ε n y / 2 / 2 ^ n with hμdef
  have hterm0 : ∀ n y, 0 ≤ ε n y / 2 / 2 ^ n := fun n y => by
    have := (hε n y).1
    positivity
  have htermle : ∀ n y, ε n y / 2 / 2 ^ n ≤ 1 / 2 / 2 ^ n := fun n y => by
    have := (hε n y).2.1
    gcongr
  have hsum : ∀ y, Summable fun n : ℕ => ε n y / 2 / 2 ^ n := fun y =>
    (summable_geometric_two' 1).of_nonneg_of_le (hterm0 · y) (htermle · y)
  refine ⟨μ, ?_, fun y => tsum_nonneg (hterm0 · y), fun y => ?_, fun y => ⟨fun h => ?_, ?_⟩, ?_⟩
  · refine continuous_tsum (fun n => (ε n).continuous.div_const _ |>.div_const _)
      (summable_geometric_two' 1) fun n y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm0 n y)]
    exact htermle n y
  · calc μ y ≤ ∑' n : ℕ, (1 : ℝ) / 2 / 2 ^ n :=
          (hsum y).tsum_le_tsum (htermle · y) (summable_geometric_two' 1)
      _ = 1 := tsum_geometric_two' 1
  · by_contra hρy
    have h0 : ∀ n, ε n y = 0 := fun n => (hε n y).2.2.2.2 (not_lt.1 hρy)
    simp [hμdef, h0] at h
  · intro hρy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρy
    have hpos : 0 < ε n y := (hε n y).2.2.2.1 hn.le
    exact (hsum y).tsum_pos (hterm0 · y) n (by positivity)
  · intro p hp
    by_contra hpN
    have hle : ∀ n, ε n p.1 ≤ p.2 := fun n => by
      by_contra h
      exact hpN ((hε n p.1).2.2.1 p.2 (not_le.1 h))
    have : μ p.1 ≤ p.2 := by
      calc μ p.1 ≤ ∑' n : ℕ, (p.2 : ℝ) / 2 / 2 ^ n :=
            (hsum p.1).tsum_le_tsum (fun n => by gcongr; exact hle n)
              (summable_geometric_two' _)
        _ = p.2 := tsum_geometric_two' _
    exact absurd hp (not_lt.2 this)

end Collaring

end TopComb
