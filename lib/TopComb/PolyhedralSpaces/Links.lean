module

public import TopComb.MetricCones.ShortestPaths
public import TopComb.PolyhedralSpaces.CellAtlas
public import TopComb.PolyhedralSpaces.PolyhedralSets

/-!
# Links of points in spaces glued from cells

Let `C` be an atlas of cells on a set `P` whose shapes `D t` lie in spaces `X t` with polar
coordinates at every point (`ConeCharts κ (X t)`), for instance in model spaces of curvature `κ`.
The *link* of a point `x` of `P` consists of the directions at `x` in all cells that contain `x`;
two directions are identified if the points in these directions near `x` are equal. The link has an
atlas of cells itself. Its shapes are the sets of the directions of the shapes `D t`, with the
angles as distances, so the shapes of the link of a polyhedral space are polyhedral sets in
spheres. The distance on the link is the glued metric.

* `CellAtlas.Link`, `CellAtlas.linkAtlas`, `CellAtlas.isGlued_linkAtlas`: the link of a point.
* `CellAtlas.IsConeRadius`: a radius at `x` such that all cells that contain `x`, and their
  intersections, are cones with the apex `x` up to this radius.
* `CellAtlas.IsConeRadius.joined_link`, `CellAtlas.IsConeRadius.joined_of_link`: strings near `x`
  project to strings in the link, and strings in the link of length less than `π` lift.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.6.
* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.7.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.LengthStructures TopComb.MetricGluing TopComb.MetricCones
open scoped ENNReal Topology

namespace TopComb.PolyhedralSpaces

/-! ### Subdivision of a side of a triangle -/

/-- Let two sides `r`, `s` of a triangle in the plane of curvature `κ` form the angle `θ < π`. The
ray in the angle `α ≤ θ` with the first side meets the third side in a point at distance `t > 0`
from the vertex. -/
theorem exists_sideDist_add_sideDist {κ r s α θ : ℝ} (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s)
    (hs' : √κ * s < π) (hrs : √κ * (r + s) ≤ π) (hα : 0 ≤ α) (hαθ : α ≤ θ) (hθ : θ < π) :
    ∃ t, 0 < t ∧ √κ * t ≤ π ∧
      sideDist κ r t α + sideDist κ t s (θ - α) = sideDist κ r s θ := by
  have hθ0 : 0 ≤ θ := hα.trans hαθ
  let u : Icc 0 θ := ⟨0, le_rfl, hθ0⟩
  let v : Icc 0 θ := ⟨θ, hθ0, le_rfl⟩
  have := KCone.isGeodesicSpace_interval κ hθ0
  obtain ⟨Γ, hΓ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (KCone.mk κ r u) (KCone.mk κ s v)
  have hang (a b : Icc 0 θ) : angDist a b = |(a : ℝ) - b| :=
    angDist_Icc (by simpa using hθ.le) a b
  have huv : edist u v < ENNReal.ofReal π := by
    rw [edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff pi_pos).2 ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa [u, v, abs_of_nonneg hθ0] using hθ
  obtain ⟨γ, hγ, -, hproj⟩ := KCone.exists_projection hr hr' hs hs' huv hΓ
  -- the angle takes the value `α`
  obtain ⟨c, hc, hcα⟩ : α ∈ (fun c => (γ c : ℝ)) '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one
      (continuous_subtype_val.comp_continuousOn hγ.continuousOn) ⟨?_, ?_⟩
    · simpa [hγ.source, u] using hα
    · simpa [hγ.target, v] using hαθ
  have h0 := KCone.radius_nonneg (Γ c)
  have h1 := KCone.sqrt_mul_radius_le (Γ c)
  have hsum : dist (KCone.mk κ r u) (Γ c) + dist (Γ c) (KCone.mk κ s v) =
      dist (KCone.mk κ r u) (KCone.mk κ s v) := by
    have h2 := hΓ.dist_eq 0 (by simp) c hc
    have h3 := hΓ.dist_eq c hc 1 (by simp)
    rw [hΓ.source, zero_sub, abs_neg, abs_of_nonneg hc.1] at h2
    rw [hΓ.target, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hc.2)] at h3
    rw [h2, h3]
    ring
  refine ⟨KCone.radius (Γ c), lt_of_le_of_ne h0 fun h => ?_, h1, ?_⟩
  · rw [eq_comm, KCone.radius_eq_zero_iff] at h
    rw [h, KCone.dist_apex_right, KCone.dist_apex_left, KCone.radius_mk hr.le hr'.le,
      KCone.radius_mk hs.le hs'.le, eq_comm, KCone.dist_eq_radius_add_radius_iff hr hs hrs] at hsum
    exact absurd huv (not_lt.2 hsum)
  · have hcα : (γ c : ℝ) = α := hcα
    rw [hproj c hc, KCone.dist_mk_mk hr.le hr'.le h0 h1, KCone.dist_mk_mk h0 h1 hs.le hs'.le,
      KCone.dist_mk_mk hr.le hr'.le hs.le hs'.le, hang, hang, hang, hcα] at hsum
    simpa [u, v, abs_of_nonneg hα, abs_of_nonneg hθ0, abs_sub_comm α θ,
      abs_of_nonneg (sub_nonneg.2 hαθ)] using hsum

namespace CellAtlas

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} (C : CellAtlas P D A) {κ : ℝ} (K : ∀ t, ConeCharts κ (X t)) (x : P)

/-! ### The link -/

/-- The set of the cells that contain `x` as the point `i.2` of their shape `D i.1`. -/
def LinkCell (i : Σ t, X t) : Type _ := {a : A i.1 // C.Carries a i.2 x}

/-- The space of the directions at the point `i.2` of the space `X i.1`. -/
abbrev LinkBase (i : Σ t, X t) : Type _ := (K i.1).Base i.2

variable (D) in
/-- The directions at the point `i.2` of the shape `D i.1`. -/
def linkShape (i : Σ t, X t) : Set (LinkBase K i) := (K i.1).directions (D i.1) i.2

variable {C x} in
/-- Two directions `v`, `w` at `x` in cells `a`, `b` have the same **germ**: the points in these
directions sufficiently near to `x` are equal. -/
def SameGerm {i j : Σ t, X t} (a : C.LinkCell x i) (b : C.LinkCell x j) (v : LinkBase K i)
    (w : LinkBase K j) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ((K i.1).exp i.2 r v, (K j.1).exp j.2 r w) ∈ C.trans a.1 b.1

/-- The directions at `x` in all cells that contain `x`. -/
def CellDirection : Type _ := Σ (i : Σ t, X t) (_ : C.LinkCell x i), linkShape D K i

/-- The identification of directions in different cells. -/
instance linkSetoid : Setoid (C.CellDirection K x) where
  r d e := SameGerm K d.2.1 e.2.1 (d.2.2 : LinkBase K d.1) (e.2.2 : LinkBase K e.1)
  iseqv :=
    { refl := fun ⟨i, a, v, hv⟩ => by
        filter_upwards [hv] with r hr
        obtain ⟨y, hy⟩ := C.exists_carries hr a.1
        exact ⟨y, hy, hy⟩
      symm := fun h => by
        filter_upwards [h] with r hr
        obtain ⟨y, h1, h2⟩ := hr
        exact ⟨y, h2, h1⟩
      trans := fun h h' => by
        filter_upwards [h, h'] with r hr hr'
        obtain ⟨y, h1, h2⟩ := hr
        exact ⟨y, h1, h2.trans_right hr'⟩ }

/-- The **link** of the point `x`: the directions at `x` in all cells that contain `x`, where
directions with the same germ are identified. -/
def Link : Type _ := Quotient (C.linkSetoid K x)

/-- The atlas of cells of the link. -/
def linkAtlas : CellAtlas (C.Link K x) (linkShape D K) (C.LinkCell x) where
  chart {i} a v := Quotient.mk (C.linkSetoid K x) ⟨i, a, v⟩
  exists_chart_eq ξ := by
    obtain ⟨⟨i, a, v⟩, rfl⟩ := Quotient.exists_rep ξ
    exact ⟨i, a, v, rfl⟩
  dist_eq {i j a b v v' w w'} h h' := by
    have h1 : SameGerm K a b v.1 w.1 := Quotient.exact h
    have h2 : SameGerm K a b v'.1 w'.1 := Quotient.exact h'
    obtain ⟨r, hr, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := ((eventually_radius κ).and (h1.and h2)).exists
    have hd := hy.dist_eq hy' hz hz'
    simp only [(K _).dist_exp_exp hr.1.le hr.2.le hr.1.le hr.2.le] at hd
    exact (sideDist_inj hr.1 hr.2 hr.1 hr.2 ⟨dist_nonneg, (K i.1).dist_le_pi _ _⟩
      ⟨dist_nonneg, (K j.1).dist_le_pi _ _⟩).1 hd

/-- The link with the glued metric: the largest semi-metric that is at most the angle for every two
directions in one cell. -/
noncomputable instance : PseudoEMetricSpace (C.Link K x) :=
  inferInstanceAs (PseudoEMetricSpace (C.linkAtlas K x).Space)

theorem isGlued_linkAtlas : (C.linkAtlas K x).IsGlued := fun _ _ => rfl

variable {C K x} {i j : Σ t, X t} {a : C.LinkCell x i} {b : C.LinkCell x j} {v v' : LinkBase K i}
  {w : LinkBase K j} {ξ η : C.Link K x} {y z : P} {r s ρ θ ℓ L : ℝ} {m n N : ℕ}

theorem mem_trans_linkAtlas_iff : (v, w) ∈ (C.linkAtlas K x).trans a b ↔ SameGerm K a b v w := by
  constructor
  · rintro ⟨ξ, ⟨hv, h⟩, ⟨hw, h'⟩⟩
    exact Quotient.exact (h.trans h'.symm)
  · intro h
    have hv : v ∈ linkShape D K i := by
      filter_upwards [h] with r hr using hr.choose_spec.1.mem
    have hw : w ∈ linkShape D K j := by
      filter_upwards [h] with r hr using hr.choose_spec.2.mem
    exact ⟨_, ⟨hv, rfl⟩, ⟨hw, Quotient.sound (a := (⟨j, b, w, hw⟩ : C.CellDirection K x))
      (b := ⟨i, a, v, hv⟩) ((C.linkSetoid K x).symm h)⟩⟩

/-! ### Cone radii -/

variable (C K x) in
/-- The number `ρ` is a **cone radius** at `x`: it is a star radius, and all cells that contain `x`
and all changes of charts between them are cones with the apex `x` up to the distance `ρ`. -/
structure IsConeRadius (ρ : ℝ) : Prop where
  pos : 0 < ρ
  sqrt_mul_le : √κ * (2 * ρ) ≤ π
  isStarRadius : C.IsStarRadius x ρ
  mem_iff : ∀ ⦃i⦄, C.LinkCell x i → ∀ r ∈ Ioo 0 ρ, ∀ v,
    (K i.1).exp i.2 r v ∈ D i.1 ↔ v ∈ linkShape D K i
  trans_iff : ∀ ⦃i j⦄ (a : C.LinkCell x i) (b : C.LinkCell x j), ∀ r ∈ Ioo 0 ρ, ∀ v w,
    ((K i.1).exp i.2 r v, (K j.1).exp j.2 r w) ∈ C.trans a.1 b.1 ↔ SameGerm K a b v w

variable (C K x) in
/-- The point `y` has the **polar coordinates** `r` and `ξ` at `x`: in some cell it is the point at
distance `r` from `x` in the direction `ξ`. -/
def HasPolar (r : ℝ) (ξ : C.Link K x) (y : P) : Prop :=
  ∃ (i : Σ t, X t) (a : C.LinkCell x i) (v : LinkBase K i), (C.linkAtlas K x).Carries a v ξ ∧
    C.Carries a.1 ((K i.1).exp i.2 r v) y

namespace IsConeRadius

variable (h : C.IsConeRadius K x ρ)
include h

theorem mono {δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : C.IsConeRadius K x δ where
  pos := hδ
  sqrt_mul_le := le_trans (by gcongr) h.sqrt_mul_le
  isStarRadius := h.isStarRadius.mono hδρ
  mem_iff _ a r hr := h.mem_iff a r ⟨hr.1, hr.2.trans_le hδρ⟩
  trans_iff _ _ a b r hr := h.trans_iff a b r ⟨hr.1, hr.2.trans_le hδρ⟩

theorem sqrt_mul_lt (hr : r ∈ Ioo 0 ρ) : √κ * r < π := by
  rcases (Real.sqrt_nonneg κ).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact pi_pos
  · have := mul_lt_mul_of_pos_left hr.2 h0
    have := mul_pos h0 h.pos
    linarith [h.sqrt_mul_le]

theorem sqrt_mul_add_le (hr : r < ρ) (hs : s < ρ) : √κ * (r + s) ≤ π :=
  (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg κ)).trans h.sqrt_mul_le

/-- The position of `y` in any cell that contains the direction `ξ`. -/
theorem carries (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y)
    (hb : (C.linkAtlas K x).Carries b w ξ) : C.Carries b.1 ((K j.1).exp j.2 r w) y := by
  obtain ⟨i, a, v, hv, hy⟩ := hy
  exact hy.trans_right ((h.trans_iff a b r hr v w).2 (mem_trans_linkAtlas_iff.1 (hv.mem_trans hb)))

theorem exists_hasPolar (hr : r ∈ Ioo 0 ρ) (ξ : C.Link K x) : ∃ y, C.HasPolar K x r ξ y := by
  obtain ⟨i, a, v, hv⟩ := (C.linkAtlas K x).exists_eq_carries ξ
  obtain ⟨y, hy⟩ := C.exists_carries ((h.mem_iff a r hr v).2 hv.mem) a.1
  exact ⟨y, i, a, v, hv, hy⟩

theorem hasPolar_unique (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y)
    (hz : C.HasPolar K x r ξ z) : y = z := by
  obtain ⟨i, a, v, hv, hz⟩ := hz
  exact (h.carries hr hy hv).eq hz

/-- Polar coordinates in a given cell. -/
theorem exists_hasPolar_of_carries (a : C.LinkCell x i) {p : X i.1} (hp : C.Carries a.1 p y)
    (hne : x ≠ y) (hd : dist i.2 p < ρ) : ∃ v ξ, dist i.2 p ∈ Ioo 0 ρ ∧
      (C.linkAtlas K x).Carries a v ξ ∧ (K i.1).exp i.2 (dist i.2 p) v = p ∧
      C.HasPolar K x (dist i.2 p) ξ y := by
  have hne' : i.2 ≠ p := by
    rintro rfl
    exact hne (a.2.eq hp)
  have hr : dist i.2 p ∈ Ioo 0 ρ := ⟨dist_pos.2 hne', hd⟩
  obtain ⟨v, hv⟩ := (K i.1).exists_exp_eq hne' (h.sqrt_mul_lt hr)
  have hv' : v ∈ linkShape D K i := (h.mem_iff a _ hr v).1 (hv.symm ▸ hp.mem)
  obtain ⟨ξ, hξ⟩ := (C.linkAtlas K x).exists_carries hv' a
  exact ⟨v, ξ, hr, hξ, hv, i, a, v, hξ, hv.symm ▸ hp⟩

/-- Polar coordinates in any cell that contains the point. -/
theorem exists_carries_of_hasPolar (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y) {t : T}
    {b : A t} {q : X t} (hb : C.Carries b q y) : ∃ (q₀ : X t) (hq : C.Carries b q₀ x)
      (w : LinkBase K ⟨t, q₀⟩),
        (C.linkAtlas K x).Carries (⟨b, hq⟩ : C.LinkCell x ⟨t, q₀⟩) w ξ ∧
          (K t).exp q₀ r w = q := by
  obtain ⟨i, a, v, hv, hy⟩ := hy
  have hrv := (K i.1).dist_exp hr.1.le (h.sqrt_mul_lt hr).le v
  obtain ⟨q₀, hq₀⟩ := h.isStarRadius a.1 b _ _ q y a.2 hy hb (hrv.trans_lt hr.2)
  have hd : dist q₀ q = r := (hq₀.dist_eq a.2 hb hy).trans hrv
  have hne : q₀ ≠ q := dist_pos.1 (hd.symm ▸ hr.1)
  obtain ⟨w, hw⟩ := (K t).exists_exp_eq hne (hd.symm ▸ h.sqrt_mul_lt hr)
  rw [hd] at hw
  refine ⟨q₀, hq₀, w, ?_, hw⟩
  refine hv.trans_right (mem_trans_linkAtlas_iff.2 ?_)
  have hb' : C.Carries b ((K t).exp q₀ r w) y := hw.symm ▸ hb
  exact (h.trans_iff a (⟨b, hq₀⟩ : C.LinkCell x ⟨t, q₀⟩) r hr v w).1 (hy.mem_trans hb')

theorem hasPolar_inj (hr : r ∈ Ioo 0 ρ) (hs : s ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y)
    (hy' : C.HasPolar K x s η y) : r = s ∧ ξ = η := by
  obtain ⟨i, a, v, hv, hy'⟩ := hy'
  obtain ⟨q₀, hq₀, w, hw, hq⟩ := h.exists_carries_of_hasPolar hr hy hy'
  obtain rfl := hq₀.unique a.2
  obtain ⟨rfl, rfl⟩ := ((K i.1).exp_inj hr.1 (h.sqrt_mul_lt hr) hs.1 (h.sqrt_mul_lt hs)).1 hq
  exact ⟨rfl, hw.eq hv⟩

theorem ne_of_hasPolar (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, a, v, hv, hy⟩ := hy
  have h1 := (K i.1).dist_exp hr.1.le (h.sqrt_mul_lt hr).le v
  rw [← a.2.unique hy, dist_self] at h1
  exact hr.1.ne h1

/-- The string from `x` to `y` along the ray. -/
theorem joined_of_hasPolar (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y) : C.Joined 1 x y r := by
  obtain ⟨i, a, v, hv, hy⟩ := hy
  exact a.2.joined hy ((K i.1).dist_exp hr.1.le (h.sqrt_mul_lt hr).le v).le

/-- A point that is joined to `x` by a short string has polar coordinates. -/
theorem exists_hasPolar_of_joined (hy : C.Joined n x y ℓ) (hℓ : ℓ < ρ) (hne : x ≠ y) :
    ∃ r ∈ Ioo 0 ρ, r ≤ ℓ ∧ ∃ ξ, C.HasPolar K x r ξ y := by
  obtain ⟨t, b, q, hb⟩ := C.exists_eq_carries y
  obtain ⟨p, hp, hd⟩ := h.isStarRadius.exists_carries hy hℓ hb
  obtain ⟨v, ξ, hr, -, -, hξ⟩ := h.exists_hasPolar_of_carries (i := ⟨t, p⟩) ⟨b, hp⟩ hb hne
    (hd.trans_lt hℓ)
  exact ⟨_, hr, hd, ξ, hξ⟩

theorem le_of_joined (hr : r ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y) (hj : C.Joined n x y ℓ) :
    r ≤ ℓ := by
  by_contra! hlt
  obtain ⟨s, hs, hsℓ, η, hη⟩ := h.exists_hasPolar_of_joined hj (hlt.trans hr.2)
    (h.ne_of_hasPolar hr hy)
  linarith [(h.hasPolar_inj hr hs hy hη).1]

/-! ### Strings near a point and strings in the link -/

/-- **Projection of strings to the link**: a string near `x` of length `ℓ` between points with the
polar coordinates `(r, ξ)` and `(s, η)` gives a string in the link of a length `θ` such that `ℓ` is
at least the third side of the triangle with the sides `r`, `s` and the angle `min θ π`, or it is at
least as long as the way through `x`. -/
theorem joined_link (hr : r ∈ Ioo 0 ρ) (hs : s ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y)
    (hz : C.HasPolar K x s η z) (hj : C.Joined n y z ℓ) (hℓ : r + ℓ < ρ) :
    (∃ θ, (C.linkAtlas K x).Joined n ξ η θ ∧ sideDist κ r s (min θ π) ≤ ℓ) ∨ r + s ≤ ℓ := by
  induction n generalizing y r ξ ℓ with
  | zero =>
    obtain ⟨rfl, h0⟩ := hj
    obtain ⟨rfl, rfl⟩ := h.hasPolar_inj hr hs hy hz
    refine .inl ⟨0, ⟨rfl, le_rfl⟩, ?_⟩
    have hπ := (h.sqrt_mul_lt hr).le
    rwa [min_eq_left pi_pos.le, sideDist_of_mul_eq_zero hr.1.le hπ hr.1.le hπ (by simp), sub_self,
      abs_zero]
  | succ n ih =>
    obtain ⟨t, a, p, q, y₁, hp, hq, hj⟩ := hj
    obtain ⟨p₀, hp₀, v, hv, rfl⟩ := h.exists_carries_of_hasPolar hr hy hp
    have hℓ' := hj.nonneg
    have hr0 := (K t).dist_exp hr.1.le (h.sqrt_mul_lt hr).le v
    have htri := dist_triangle p₀ ((K t).exp p₀ r v) q
    by_cases hne : x = y₁
    · subst hne
      obtain rfl := hp₀.unique hq
      rw [dist_comm, hr0] at hj
      right
      linarith [h.le_of_joined hs hz hj]
    · obtain ⟨w, ξ₁, hr₁, hw, hwq, hy₁⟩ := h.exists_hasPolar_of_carries (i := ⟨t, p₀⟩) ⟨a, hp₀⟩ hq
        hne (by linarith)
      have hdr : dist ((K t).exp p₀ r v) q = sideDist κ r (dist p₀ q) (dist v w) := by
        conv_lhs => rw [← show (K t).exp p₀ (dist p₀ q) w = q from hwq]
        exact (K t).dist_exp_exp hr.1.le (h.sqrt_mul_lt hr).le hr₁.1.le (h.sqrt_mul_lt hr₁).le v w
      have htri' := dist_triangle_right p₀ ((K t).exp p₀ r v) q
      rcases ih hr₁ hy₁ hj (show dist p₀ q + (ℓ - dist ((K t).exp p₀ r v) q) < ρ by linarith) with
        ⟨θ, hθ, hle⟩ | hle
      · left
        refine ⟨dist v w + θ, ⟨_, _, v, w, ξ₁, hv, hw, hθ.mono (by linarith)⟩, ?_⟩
        have hθ0 := hθ.nonneg
        have hvw := (K t).dist_le_pi v w
        refine (sideDist_triangle (α := dist v w) (β := min θ π) hr.1.le (h.sqrt_mul_lt hr).le
          hr₁.1.le (h.sqrt_mul_lt hr₁).le hs.1.le (h.sqrt_mul_lt hs).le ⟨dist_nonneg, hvw⟩
          ⟨le_min hθ0 pi_pos.le, min_le_right _ _⟩
          ⟨le_min (add_nonneg dist_nonneg hθ0) pi_pos.le, min_le_right _ _⟩ ?_).trans ?_
        · rcases le_total θ π with h1 | h1
          · rw [min_eq_left h1]
            exact min_le_left _ _
          · rw [min_eq_right h1]
            exact (min_le_right _ _).trans (by linarith [dist_nonneg (x := v) (y := w)])
        · rw [← hdr]
          have hle : sideDist κ (dist p₀ q) s (min θ π) ≤ ℓ - dist ((K t).exp p₀ r v) q := hle
          linarith
      · right
        have hle : dist p₀ q + s ≤ ℓ - dist ((K t).exp p₀ r v) q := hle
        linarith

/-- **Lifting of strings from the link**: a string in the link of length `θ < π` from `ξ` to `η`
gives a string between the points with the polar coordinates `(r, ξ)` and `(s, η)` whose length is
the third side of the triangle with the sides `r`, `s` and the angle `θ`. -/
theorem joined_of_link (hr : r ∈ Ioo 0 ρ) (hs : s ∈ Ioo 0 ρ) (hy : C.HasPolar K x r ξ y)
    (hz : C.HasPolar K x s η z) (hj : (C.linkAtlas K x).Joined n ξ η θ) (hθ : θ < π)
    (hρ : r + sideDist κ r s θ < ρ) : C.Joined (n + 1) y z (sideDist κ r s θ) := by
  induction n generalizing y r ξ θ with
  | zero =>
    obtain ⟨rfl, h0⟩ := hj
    obtain ⟨i, a, v, hv, hy⟩ := hy
    refine hy.joined (h.carries hs hz hv) ?_
    rw [(K i.1).dist_exp_exp hr.1.le (h.sqrt_mul_lt hr).le hs.1.le (h.sqrt_mul_lt hs).le, dist_self]
    exact sideDist_le_sideDist hr.1.le (h.sqrt_mul_lt hr).le hs.1.le (h.sqrt_mul_lt hs).le le_rfl
      h0 hθ.le
  | succ n ih =>
    obtain ⟨i, a, v, w, ξ₁, hv, hw, hj⟩ := hj
    have h0 := hj.nonneg
    obtain ⟨t, ht, ht', hsum⟩ := exists_sideDist_add_sideDist hr.1 (h.sqrt_mul_lt hr) hs.1
      (h.sqrt_mul_lt hs) (h.sqrt_mul_add_le hr.2 hs.2) (dist_nonneg (x := v) (y := w))
      (by linarith) hθ
    have h1 := abs_sub_le_sideDist hr.1.le (h.sqrt_mul_lt hr).le ht.le ht' (dist v w)
    have h2 := (abs_le.1 h1).1
    have h3 := sideDist_nonneg κ t s (θ - dist v w)
    have htρ : t ∈ Ioo 0 ρ := ⟨ht, by linarith⟩
    obtain ⟨y₁, hy₁⟩ := h.exists_hasPolar htρ ξ₁
    have hstep : C.Joined 1 y y₁ (sideDist κ r t (dist v w)) :=
      (h.carries hr hy hv).joined (h.carries htρ hy₁ hw)
        ((K i.1).dist_exp_exp hr.1.le (h.sqrt_mul_lt hr).le ht.le ht' v w).le
    have hrest := ih htρ hy₁ hj (by linarith [dist_nonneg (x := v) (y := w)]) (by linarith)
    rw [← hsum, add_comm (n + 1)]
    exact hstep.trans hrest

/-- If strings in the link of length less than `π` can be replaced by strings with `N` steps that
are not longer, then strings near `x` can be replaced by strings with `N + 2` steps that are not
longer. -/
theorem joined_add_two (hN : ∀ (n : ℕ) (ξ η : C.Link K x) (θ : ℝ), θ < π →
      (C.linkAtlas K x).Joined n ξ η θ → (C.linkAtlas K x).Joined N ξ η θ)
    (hy : C.Joined m x y L) (hj : C.Joined n y z ℓ) (hρ : L + ℓ < ρ) :
    C.Joined (N + 2) y z ℓ := by
  have hL := hy.nonneg
  have hℓ := hj.nonneg
  by_cases hxz : x = z
  · subst hxz
    by_cases hxy : x = y
    · subst hxy
      exact joined_refl _ _ hℓ
    · obtain ⟨r, hr, hrℓ, ξ, hξ⟩ := h.exists_hasPolar_of_joined hj.symm (by linarith) hxy
      exact ((h.joined_of_hasPolar hr hξ).symm.mono hrℓ).mono_left (by lia)
  obtain ⟨s, hs, hsL, η, hη⟩ := h.exists_hasPolar_of_joined (hy.trans hj) hρ hxz
  by_cases hxy : x = y
  · subst hxy
    exact ((h.joined_of_hasPolar hs hη).mono (h.le_of_joined hs hη hj)).mono_left (by lia)
  obtain ⟨r, hr, hrL, ξ, hξ⟩ := h.exists_hasPolar_of_joined hy (by linarith) hxy
  have hthrough (hle : r + s ≤ ℓ) : C.Joined (N + 2) y z ℓ :=
    (((h.joined_of_hasPolar hr hξ).symm.trans (h.joined_of_hasPolar hs hη)).mono hle).mono_left
      (by lia)
  rcases h.joined_link hr hs hξ hη hj (by linarith) with ⟨θ, hθ, hle⟩ | hle
  · rcases lt_or_ge θ π with hθπ | hθπ
    · rw [min_eq_left hθπ.le] at hle
      exact ((h.joined_of_link hr hs hξ hη (hN n ξ η θ hθπ hθ) hθπ (by linarith)).mono
        hle).mono_left (by lia)
    · rw [min_eq_right hθπ, sideDist_pi hr.1.le (h.sqrt_mul_lt hr).le hs.1.le (h.sqrt_mul_lt hs).le
        (h.sqrt_mul_add_le hr.2 hs.2)] at hle
      exact hthrough hle
  · exact hthrough hle

end IsConeRadius

end CellAtlas

end TopComb.PolyhedralSpaces
