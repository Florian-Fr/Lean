module

public import TopComb.LengthStructures.FiniteDistance
public import TopComb.MetricGluing.Family

/-!
# Spaces glued from cells

A set `P` is covered by *cells*, that is, by the images of injective charts from metric spaces, such
that the metrics of two cells agree on their intersection. The *shape* of a cell is a subset
`D t ⊆ X t` of a metric space, for instance a convex polyhedron in a model space; many cells may
have the same shape. This is the structure `CellAtlas P D A`, where `A t` is the set of the cells of
the shape `D t`.

* `CellAtlas.Carries C a p x`: the chart of the cell `a` sends the point `p` of the shape to `x`.
* `CellAtlas.Space`: the set `P` with the largest semi-metric for which no chart increases
  distances. `CellAtlas.IsGlued`: a given distance on `P` is this semi-metric.
* `CellAtlas.Joined C n x y L`: `x` and `y` are joined by a *string* with `n` steps, each within one
  cell, of total length at most `L`. `CellAtlas.IsGlued.edist_lt_iff`: the distance is the infimum
  of the lengths of strings.
* `CellAtlas.IsStarRadius C x ε`: a cell that comes closer to `x` than `ε`, measured in a cell that
  contains `x`, contains `x`. At distances less than `ε` from `x` the distance is the distance in
  any cell (`CellAtlas.IsStarRadius.edist_eq`).
* `CellAtlas.IsGlued.isStrictlyIntrinsic`: shortest strings give shortest paths.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.2.1.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.7.
-/

@[expose] public section

open Set TauCeti TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal

namespace TopComb.PolyhedralSpaces

/-- An **atlas of cells** on a set `P`. The shapes of the cells are the subsets `D t` of the metric
spaces `X t`, and `A t` is the set of the cells of the shape `D t`. The charts cover `P`, and two
charts give the same distance to every two points in their common image. -/
structure CellAtlas (P : Type*) {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)]
    (D : ∀ t, Set (X t)) (A : T → Type*) where
  /-- The chart of a cell. -/
  chart : ∀ {t}, A t → D t → P
  /-- The cells cover `P`. -/
  exists_chart_eq : ∀ x : P, ∃ (t : T) (a : A t) (p : D t), chart a p = x
  /-- The metrics of two cells agree on their intersection. -/
  dist_eq : ∀ {s t} {a : A s} {b : A t} {p p' : D s} {q q' : D t},
    chart a p = chart b q → chart a p' = chart b q' → dist p p' = dist q q'

namespace CellAtlas

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} (C : CellAtlas P D A) {r s t : T} {x y z : P} {L L' ε : ℝ} {m n : ℕ}

/-! ### Points of cells -/

theorem chart_injective (a : A t) : Function.Injective (C.chart a) := fun _ p' h =>
  dist_eq_zero.1 ((C.dist_eq h (rfl : C.chart a p' = _)).trans (dist_self p'))

/-- The chart of the cell `a` sends the point `p` of its shape to `x`. -/
def Carries (a : A t) (p : X t) (x : P) : Prop := ∃ h : p ∈ D t, C.chart a ⟨p, h⟩ = x

variable {C} {a : A s} {b : A t} {c : A r} {p p' : X s} {q q' : X t}

theorem carries_chart (p : D s) : C.Carries a p (C.chart a p) := ⟨p.2, rfl⟩

theorem Carries.mem (h : C.Carries a p x) : p ∈ D s := h.1

theorem Carries.eq (h : C.Carries a p x) (h' : C.Carries a p y) : x = y := by
  obtain ⟨_, rfl⟩ := h
  exact h'.2

/-- The metrics of two cells agree on their intersection. -/
theorem Carries.dist_eq (h : C.Carries a p x) (h' : C.Carries b q x) (g : C.Carries a p' y)
    (g' : C.Carries b q' y) : dist p p' = dist q q' :=
  C.dist_eq (h.2.trans h'.2.symm) (g.2.trans g'.2.symm)

theorem Carries.unique (h : C.Carries a p x) (h' : C.Carries a p' x) : p = p' :=
  dist_eq_zero.1 ((h.dist_eq h h' h).trans (dist_self _))

theorem exists_carries (hp : p ∈ D s) (a : A s) : ∃ x, C.Carries a p x := ⟨_, hp, rfl⟩

variable (C) in
theorem exists_eq_carries (x : P) : ∃ (t : T) (a : A t) (p : X t), C.Carries a p x := by
  obtain ⟨t, a, p, h⟩ := C.exists_chart_eq x
  exact ⟨t, a, p, p.2, h⟩

variable (C) in
/-- The change of charts between two cells: the pairs of points with the same image. -/
def trans (a : A s) (b : A t) : Set (X s × X t) :=
  {p | ∃ x, C.Carries a p.1 x ∧ C.Carries b p.2 x}

theorem mk_mem_trans_iff : (p, q) ∈ C.trans a b ↔ ∃ x, C.Carries a p x ∧ C.Carries b q x := Iff.rfl

theorem Carries.trans_right (h : C.Carries a p x) (h' : (p, q) ∈ C.trans a b) :
    C.Carries b q x := by
  obtain ⟨y, hy, hy'⟩ := h'
  exact h.eq hy ▸ hy'

theorem Carries.mem_trans (h : C.Carries a p x) (h' : C.Carries b q x) : (p, q) ∈ C.trans a b :=
  ⟨x, h, h'⟩

/-! ### Strings -/

variable (C) in
/-- The points `x` and `y` are joined by a **string** with `n` steps: a sequence of points from `x`
to `y`, consecutive ones in a common cell, such that the sum of their distances in the cells is at
most `L`. -/
def Joined : ℕ → P → P → ℝ → Prop
  | 0, x, y, L => x = y ∧ 0 ≤ L
  | n + 1, x, y, L => ∃ (t : T) (a : A t) (p q : X t) (z : P), C.Carries a p x ∧ C.Carries a q z ∧
      Joined n z y (L - dist p q)

theorem Joined.nonneg (h : C.Joined n x y L) : 0 ≤ L := by
  induction n generalizing x L with
  | zero => exact h.2
  | succ n ih =>
    obtain ⟨t, a, p, q, z, -, -, h⟩ := h
    linarith [ih h, dist_nonneg (x := p) (y := q)]

theorem Joined.mono (h : C.Joined n x y L) (hL : L ≤ L') : C.Joined n x y L' := by
  induction n generalizing x L L' with
  | zero => exact ⟨h.1, h.2.trans hL⟩
  | succ n ih =>
    obtain ⟨t, a, p, q, z, h1, h2, h⟩ := h
    exact ⟨t, a, p, q, z, h1, h2, ih h (by linarith)⟩

theorem joined_refl (n : ℕ) (x : P) (hL : 0 ≤ L) : C.Joined n x x L := by
  induction n with
  | zero => exact ⟨rfl, hL⟩
  | succ n ih =>
    obtain ⟨t, a, p, h⟩ := C.exists_eq_carries x
    exact ⟨t, a, p, p, x, h, h, by simpa using ih⟩

theorem Joined.trans (h : C.Joined m x y L) (h' : C.Joined n y z L') :
    C.Joined (m + n) x z (L + L') := by
  induction m generalizing x L with
  | zero =>
    obtain ⟨rfl, h⟩ := h
    rw [zero_add]
    exact h'.mono (by linarith)
  | succ m ih =>
    obtain ⟨t, a, p, q, w, h1, h2, h⟩ := h
    rw [Nat.succ_add]
    exact ⟨t, a, p, q, w, h1, h2, (ih h).mono (by linarith)⟩

theorem Joined.mono_left (h : C.Joined m x y L) (hmn : m ≤ n) : C.Joined n x y L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact (h.trans (joined_refl k y le_rfl)).mono (by simp)

/-- One step in a cell. -/
theorem Carries.joined (h : C.Carries a p x) (h' : C.Carries a p' y) (hL : dist p p' ≤ L) :
    C.Joined 1 x y L :=
  ⟨s, a, p, p', y, h, h', rfl, sub_nonneg.2 hL⟩

theorem Joined.symm (h : C.Joined n x y L) : C.Joined n y x L := by
  induction n generalizing x L with
  | zero => exact ⟨h.1.symm, h.2⟩
  | succ n ih =>
    obtain ⟨t, a, p, q, w, h1, h2, h⟩ := h
    exact ((ih h).trans (h2.joined h1 (dist_comm q p).le)).mono (by linarith)

/-! ### The glued metric -/

variable (C) in
/-- All charts as one family of maps. -/
def charts (i : Σ t, A t) : D i.1 → P := C.chart i.2

variable (C) in
/-- The set `P` with the **glued metric**: the largest semi-metric, with values in `[0, ∞]`, for
which no chart increases distances. -/
abbrev Space : Type _ := ChainSpace (familyCost C.charts)

variable (C) in
/-- The distance on `P` is the largest semi-metric for which no chart increases distances. -/
def IsGlued [PseudoEMetricSpace P] : Prop := ∀ x y : P, edist x y = familyEDist C.charts x y

/-- A semi-metric is bounded by the length of a string if it is bounded by the distances in the
cells. -/
theorem Joined.le_of_forall {d : P → P → ℝ≥0∞} (h0 : ∀ x, d x x = 0)
    (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (h : ∀ {t} (a : A t) (p q : X t) (x y : P), C.Carries a p x → C.Carries a q y →
      d x y ≤ ENNReal.ofReal (dist p q)) (hL : C.Joined n x y L) :
    d x y ≤ ENNReal.ofReal L := by
  induction n generalizing x L with
  | zero => simp [hL.1, h0]
  | succ n ih =>
    obtain ⟨t, a, p, q, w, h1, h2, hL⟩ := hL
    refine (ht x w y).trans ((add_le_add (h a p q x w h1 h2) (ih hL)).trans_eq ?_)
    rw [← ENNReal.ofReal_add dist_nonneg hL.nonneg]
    congr 1
    ring

theorem familyEDist_lt_iff {ρ : ℝ≥0∞} : familyEDist C.charts x y < ρ ↔
    ∃ n L, C.Joined n x y L ∧ ENNReal.ofReal L < ρ := by
  constructor
  · intro h
    let d (x y : P) : ℝ≥0∞ := ⨅ (n : ℕ) (L : ℝ) (_ : C.Joined n x y L), ENNReal.ofReal L
    have hle {n x y L} (h : C.Joined n x y L) : d x y ≤ ENNReal.ofReal L :=
      iInf₂_le_of_le n L (iInf_le _ h)
    have hd : d x y ≤ familyEDist C.charts x y := by
      refine le_familyEDist (fun x => ?_) (fun x y => ?_) (fun x y z => ?_) ?_ x y
      · exact nonpos_iff_eq_zero.1 ((hle (n := 0) ⟨rfl, le_rfl⟩).trans_eq ENNReal.ofReal_zero)
      · have key (x y : P) : d x y ≤ d y x :=
          le_iInf₂ fun n L => le_iInf fun h => hle h.symm
        exact le_antisymm (key x y) (key y x)
      · simp only [d, ENNReal.iInf_add, ENNReal.add_iInf]
        refine le_iInf₂ fun m L => le_iInf fun h => le_iInf₂ fun n L' => le_iInf fun h' => ?_
        rw [add_comm, ← ENNReal.ofReal_add h.nonneg h'.nonneg, add_comm]
        exact hle (h'.trans h)
      · intro i p q
        rw [edist_dist]
        exact hle ((carries_chart p).joined (carries_chart q) le_rfl)
    obtain ⟨n, hn⟩ := iInf_lt_iff.1 (hd.trans_lt h)
    obtain ⟨L, hL⟩ := iInf_lt_iff.1 hn
    obtain ⟨hL, hρ⟩ := iInf_lt_iff.1 hL
    exact ⟨n, L, hL, hρ⟩
  · rintro ⟨n, L, h, hρ⟩
    refine lt_of_le_of_lt (h.le_of_forall (chainEDist_self _) (chainEDist_triangle _) ?_) hρ
    rintro t a p q _ _ ⟨hp, rfl⟩ ⟨hq, rfl⟩
    rw [← edist_dist]
    exact familyEDist_map_le C.charts ⟨t, a⟩ ⟨p, hp⟩ ⟨q, hq⟩

namespace IsGlued

variable [PseudoEMetricSpace P] (hC : C.IsGlued)
include hC

/-- **The glued metric by strings**: the distance is the infimum of the lengths of the strings
between two points. -/
theorem edist_lt_iff {ρ : ℝ≥0∞} : edist x y < ρ ↔
    ∃ n L, C.Joined n x y L ∧ ENNReal.ofReal L < ρ := by
  rw [hC, familyEDist_lt_iff]

theorem edist_le (h : C.Joined n x y L) : edist x y ≤ ENNReal.ofReal L :=
  le_of_forall_gt fun _ hρ => hC.edist_lt_iff.2 ⟨n, L, h, hρ⟩

theorem exists_joined (h : edist x y ≠ ∞) (hL : (edist x y).toReal < L) :
    ∃ n, C.Joined n x y L := by
  obtain ⟨n, L', h', hlt⟩ := hC.edist_lt_iff.1
    ((ENNReal.lt_ofReal_iff_toReal_lt h).2 hL)
  exact ⟨n, h'.mono (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le⟩

theorem exists_joined_of_lt {ρ : ℝ} (h : edist x y < ENNReal.ofReal ρ) :
    ∃ n L, C.Joined n x y L ∧ L < ρ := by
  obtain ⟨n, L', h', hlt⟩ := hC.edist_lt_iff.1 h
  exact ⟨n, L', h', (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1⟩

/-- The charts do not increase distances. -/
theorem edist_le_dist (h : C.Carries a p x) (h' : C.Carries a p' y) :
    edist x y ≤ ENNReal.ofReal (dist p p') :=
  hC.edist_le (h.joined h' le_rfl)

theorem lipschitzWith_chart (a : A t) : LipschitzWith 1 (C.chart a) := fun p q => by
  rw [ENNReal.coe_one, one_mul, edist_dist]
  exact hC.edist_le_dist (carries_chart p) (carries_chart q)

/-- **Universal property**: a map from a glued space is `1`-Lipschitz if its compositions with the
charts are. -/
theorem lipschitzWith_one_iff {Z : Type*} [PseudoEMetricSpace Z] {g : P → Z} :
    LipschitzWith 1 g ↔ ∀ {t} (a : A t), LipschitzWith 1 (g ∘ C.chart a) := by
  refine ⟨fun h t a => by simpa using h.comp (hC.lipschitzWith_chart a), fun h x y => ?_⟩
  rw [ENNReal.coe_one, one_mul, hC]
  exact le_familyEDist (d := fun x y => edist (g x) (g y)) (fun _ => edist_self _)
    (fun _ _ => edist_comm _ _) (fun _ _ _ => edist_triangle _ _ _)
    (fun i p q => by simpa using! h i.2 p q) x y

/-- A glued space is a length space if its shapes are. -/
theorem isLengthSpace [∀ t, IsLengthSpace (D t)] : IsLengthSpace P := by
  let e : P ≃ᵢ C.Space := ⟨toChainSpace _, fun x y => (hC x y).symm⟩
  exact isLengthSpace_of_isometryEquiv e

end IsGlued

theorem isGlued_iff_isometry [PseudoEMetricSpace P] :
    C.IsGlued ↔ Isometry (toChainSpace (familyCost C.charts) : P → C.Space) :=
  forall₂_congr fun _ _ => eq_comm

/-- The canonical atlas of the space `C.Space`. -/
noncomputable def onSpace (C : CellAtlas P D A) : CellAtlas C.Space D A where
  chart a p := toChainSpace _ (C.chart a p)
  exists_chart_eq x := by
    obtain ⟨t, a, p, h⟩ := C.exists_chart_eq ((toChainSpace _).symm x)
    exact ⟨t, a, p, by rw [h, Equiv.apply_symm_apply]⟩
  dist_eq h h' := C.dist_eq ((toChainSpace _).injective h) ((toChainSpace _).injective h')

theorem isGlued_onSpace (C : CellAtlas P D A) : C.onSpace.IsGlued := fun _ _ => rfl

/-! ### Stars -/

variable (C) in
/-- The number `ε` is a **star radius** at `x`: if a cell `a` contains `x` and a point at distance
less than `ε` from `x` in the metric of `a`, then every cell that contains this point contains
`x`. -/
def IsStarRadius (x : P) (ε : ℝ) : Prop :=
  ∀ ⦃s t⦄ (a : A s) (b : A t) (p p' : X s) (q : X t) (y : P), C.Carries a p x → C.Carries a p' y →
    C.Carries b q y → dist p p' < ε → ∃ q', C.Carries b q' x

theorem IsStarRadius.mono (h : C.IsStarRadius x ε) {δ : ℝ} (hδ : δ ≤ ε) : C.IsStarRadius x δ :=
  fun _ _ a b p p' q y h1 h2 h3 h4 => h a b p p' q y h1 h2 h3 (h4.trans_le hδ)

namespace IsStarRadius

variable (hx : C.IsStarRadius x ε)
include hx

/-- A string that starts at the distance `L` from `x` in the star of `x` and is shorter than
`ε - L` stays in the star of `x`. -/
theorem exists_carries_of_joined (hy : ∀ {t} (b : A t) q, C.Carries b q y →
      ∃ p, C.Carries b p x ∧ dist p q ≤ L) (h : C.Joined n y z L') (hε : L + L' < ε)
    {b : A t} {q : X t} (hb : C.Carries b q z) :
    ∃ p, C.Carries b p x ∧ dist p q ≤ L + L' := by
  induction n generalizing y L L' with
  | zero =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨p, hp, hpq⟩ := hy b q hb
    exact ⟨p, hp, by linarith⟩
  | succ n ih =>
    obtain ⟨s, a, u, v, w, hu, hv, h⟩ := h
    obtain ⟨p, hp, hpu⟩ := hy a u hu
    have h0 := h.nonneg
    have h1 := dist_triangle p u v
    obtain ⟨q', hq', hd⟩ := ih (L := L + dist u v) (L' := L' - dist u v) (fun b w' hw' => by
      obtain ⟨q', hq'⟩ := hx a b p v w' w hp hv hw' (by linarith)
      exact ⟨q', hq', by linarith [hq'.dist_eq hp hw' hv]⟩) h (by linarith)
    exact ⟨q', hq', by linarith⟩

/-- A cell that contains a point at distance less than `ε` from `x` contains `x`, and the distance
is at least the distance in the cell. -/
theorem exists_carries (h : C.Joined n x z L) (hε : L < ε) (hb : C.Carries b q z) :
    ∃ p, C.Carries b p x ∧ dist p q ≤ L := by
  have h1 := hx.exists_carries_of_joined (L := 0) (y := x)
    (fun b q hq => ⟨q, hq, (dist_self q).le⟩) h (by rwa [zero_add]) hb
  rwa [zero_add] at h1

variable [PseudoEMetricSpace P] (hC : C.IsGlued)
include hC

theorem exists_carries_of_edist_lt (h : edist x y < ENNReal.ofReal ε) (hb : C.Carries b q y) :
    ∃ p, C.Carries b p x := by
  obtain ⟨n, L, h, hL⟩ := hC.exists_joined_of_lt h
  obtain ⟨p, hp, -⟩ := hx.exists_carries h hL hb
  exact ⟨p, hp⟩

/-- **Distances near a point** (M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive
Curvature*, 1999, Lemma I.7.9): if the distance of `x` and `y` is less than a star radius at `x`,
then it is the distance in any cell that contains both points. -/
theorem edist_eq (h : edist x y < ENNReal.ofReal ε) (ha : C.Carries a p x)
    (ha' : C.Carries a p' y) : edist x y = ENNReal.ofReal (dist p p') := by
  refine le_antisymm (hC.edist_le_dist ha ha') (le_of_forall_gt fun ρ hρ => ?_)
  obtain ⟨n, L, h, hL⟩ := hC.edist_lt_iff.1 (lt_min h hρ)
  obtain ⟨u, hu, hd⟩ := hx.exists_carries h
    (ENNReal.ofReal_lt_ofReal_iff'.1 (hL.trans_le (min_le_left _ _))).1 ha'
  rw [ha.unique hu]
  exact (ENNReal.ofReal_le_ofReal hd).trans_lt (hL.trans_le (min_le_right _ _))

/-- A point that has a star radius has positive distance from all other points. -/
theorem eq_of_edist_eq_zero (hε : 0 < ε) (h : edist x y = 0) : x = y := by
  have hlt : edist x y < ENNReal.ofReal ε := h ▸ ENNReal.ofReal_pos.2 hε
  obtain ⟨t, b, q, hb⟩ := C.exists_eq_carries y
  obtain ⟨p, hp⟩ := hx.exists_carries_of_edist_lt hC hlt hb
  have h1 := hx.edist_eq hC hlt hp hb
  rw [h, eq_comm, ENNReal.ofReal_eq_zero] at h1
  rw [dist_le_zero.1 h1] at hp
  exact hp.eq hb

end IsStarRadius

variable (C) in
/-- The glued semi-metric is a metric if every point has a star radius. -/
@[instance_reducible] def emetricSpace [PseudoEMetricSpace P] (hC : C.IsGlued)
    (h : ∀ x, ∃ ε > 0, C.IsStarRadius x ε) : EMetricSpace P where
  __ := ‹PseudoEMetricSpace P›
  eq_of_edist_eq_zero {x _} hxy := by
    obtain ⟨ε, hε, hx⟩ := h x
    exact hx.eq_of_edist_eq_zero hC hε hxy

/-! ### Strings and curves -/

/-- If the shapes have shortest paths, then a string of length `L` gives a curve of length at most
`L`. -/
theorem Joined.exists_path [∀ t, IsStrictlyIntrinsic (D t)] [PseudoEMetricSpace P]
    (hC : C.IsGlued) (h : C.Joined n x y L) :
    ∃ γ : Path x y, eVariationOn γ univ ≤ ENNReal.ofReal L := by
  induction n generalizing x L with
  | zero =>
    obtain ⟨rfl, -⟩ := h
    exact ⟨Path.refl x, (eVariationOn.constant_on (by simp [Set.Subsingleton])).trans_le zero_le⟩
  | succ n ih =>
    obtain ⟨t, a, p, q, z, h1, h2, h⟩ := h
    obtain ⟨δ, hδ⟩ := ih h
    obtain ⟨hp, rfl⟩ := h1
    obtain ⟨hq, rfl⟩ := h2
    obtain ⟨γ, hγ, hlen⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq (⟨p, hp⟩ : D t) ⟨q, hq⟩
      (edist_ne_top _ _)
    let g : Path (⟨p, hp⟩ : D t) ⟨q, hq⟩ :=
      { toFun := (Icc (0 : ℝ) 1).domRestrict γ
        continuous_toFun := hγ.continuousOn.domRestrict
        source' := hγ.source
        target' := hγ.target }
    have hg : eVariationOn g univ = ENNReal.ofReal (dist p q) := by
      rw [← g.eVariationOn_extend, eVariationOn.eq_of_eqOn (f' := γ)
        fun t ht => g.extend_apply ht, hlen, edist_dist]
      rfl
    refine ⟨(g.map (hC.lipschitzWith_chart a).continuous).trans δ, ?_⟩
    rw [Path.eVariationOn_trans]
    calc _ ≤ ENNReal.ofReal (dist p q) + ENNReal.ofReal (L - dist p q) := by
            refine add_le_add ?_ hδ
            have := (hC.lipschitzWith_chart a).lipschitzOnWith (s := univ)
              |>.comp_eVariationOn_le (g := g) (s := univ) fun _ _ => mem_univ _
            simpa [hg] using this
      _ = _ := by
            rw [← ENNReal.ofReal_add dist_nonneg h.nonneg]
            congr 1
            ring

/-- **Shortest strings give shortest paths**: if the shapes have shortest paths and if the distance
of any two points at finite distance is the length of a string, then points at finite distance are
joined by shortest paths. -/
theorem IsGlued.isStrictlyIntrinsic [∀ t, IsStrictlyIntrinsic (D t)] [PseudoEMetricSpace P]
    (hC : C.IsGlued)
    (h : ∀ x y : P, edist x y ≠ ∞ → ∃ n, C.Joined n x y (edist x y).toReal) :
    IsStrictlyIntrinsic P where
  exists_eVariationOn_eq x y hxy := by
    obtain ⟨n, hn⟩ := h x y hxy
    obtain ⟨γ, hγ⟩ := hn.exists_path hC
    rw [ENNReal.ofReal_toReal hxy] at hγ
    exact ⟨γ.extend, isCurveJoining_extend γ, le_antisymm (γ.eVariationOn_extend.trans_le hγ)
      (isCurveJoining_extend γ).edist_le⟩

end CellAtlas

end TopComb.PolyhedralSpaces
