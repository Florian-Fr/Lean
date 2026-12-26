module

public import TopComb.MetricCones.Topology

/-!
# Polyhedral sets in model spaces

A closed half-space in a Euclidean space, a sphere or a hyperbolic space is the set of the points
that are not farther from a point `a` than from a point `b`. This describes half-spaces in all model
spaces in the same way, without coordinates. A *polyhedral set* is the intersection of finitely many
half-spaces.

A model space looks at each of its points `p` like a cone with the apex `p`; a family of such polar
coordinates is a structure `ConeCharts κ X`. The base at `p` is the sphere of the directions at `p`,
with the angular metric, and `ConeCharts.exp p r w` is the point at distance `r` from `p` in the
direction `w`.

* `IsPolyhedralSet`: finite intersections of half-spaces.
* `ConeCharts.HasDirections C p V`: near `p` the set `C` is the cone over the set `V` of directions.
* `ConeCharts.exists_hasDirections`: a polyhedral set is near each of its points `p` the cone over
  a set of directions, which is a polyhedral set in the sphere of the directions at `p`.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapters I.2 and I.7.
-/

@[expose] public section

open Set Filter Real TopComb.MetricCones
open scoped Topology

namespace TopComb.PolyhedralSpaces

/-! ### Half-spaces and polyhedral sets -/

section PolyhedralSet

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {C C' : Set X} {a b p : X}

/-- The closed **half-space** of the points that are not farther from `a` than from `b`. -/
def halfSpace (a b : X) : Set X := {q | dist q a ≤ dist q b}

theorem mem_halfSpace {q : X} : q ∈ halfSpace a b ↔ dist q a ≤ dist q b := Iff.rfl

theorem isClosed_halfSpace (a b : X) : IsClosed (halfSpace a b) :=
  isClosed_le (by fun_prop) (by fun_prop)

@[simp] theorem halfSpace_self (a : X) : halfSpace a a = univ := by
  ext q
  simp [halfSpace]

/-- A **polyhedral set** is the intersection of finitely many half-spaces. -/
def IsPolyhedralSet (C : Set X) : Prop := ∃ H : Set (X × X), H.Finite ∧
  C = ⋂ h ∈ H, halfSpace h.1 h.2

theorem isPolyhedralSet_univ : IsPolyhedralSet (univ : Set X) := ⟨∅, finite_empty, by simp⟩

theorem isPolyhedralSet_halfSpace (a b : X) : IsPolyhedralSet (halfSpace a b) :=
  ⟨{(a, b)}, finite_singleton _, by simp⟩

theorem IsPolyhedralSet.inter (h : IsPolyhedralSet C) (h' : IsPolyhedralSet C') :
    IsPolyhedralSet (C ∩ C') := by
  obtain ⟨H, hH, rfl⟩ := h
  obtain ⟨H', hH', rfl⟩ := h'
  exact ⟨H ∪ H', hH.union hH', biInter_union _ _ _ |>.symm⟩

theorem IsPolyhedralSet.biInter {ι : Type*} {s : Set ι} (hs : s.Finite) {F : ι → Set X}
    (h : ∀ i ∈ s, IsPolyhedralSet (F i)) : IsPolyhedralSet (⋂ i ∈ s, F i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using isPolyhedralSet_univ
  | insert _ _ ih =>
    rw [biInter_insert]
    exact (h _ (mem_insert _ _)).inter (ih fun i hi => h i (mem_insert_of_mem _ hi))

theorem IsPolyhedralSet.isClosed (h : IsPolyhedralSet C) : IsClosed C := by
  obtain ⟨H, -, rfl⟩ := h
  exact isClosed_biInter fun h _ => isClosed_halfSpace _ _

/-- The set of the points at the same distance from `a` and `b`, a hyperplane if `a ≠ b`. -/
theorem isPolyhedralSet_setOf_dist_eq (a b : X) : IsPolyhedralSet {q | dist q a = dist q b} := by
  convert (isPolyhedralSet_halfSpace a b).inter (isPolyhedralSet_halfSpace b a) using 1
  ext q
  exact le_antisymm_iff

theorem _root_.IsometryEquiv.image_halfSpace (e : X ≃ᵢ Y) (a b : X) :
    e '' halfSpace a b = halfSpace (e a) (e b) := by
  ext q
  obtain ⟨p, rfl⟩ := e.surjective q
  rw [e.injective.mem_set_image, mem_halfSpace, mem_halfSpace, e.dist_eq, e.dist_eq]

theorem IsPolyhedralSet.image (h : IsPolyhedralSet C) (e : X ≃ᵢ Y) : IsPolyhedralSet (e '' C) := by
  obtain ⟨H, hH, rfl⟩ := h
  refine ⟨Prod.map e e '' H, hH.image _, ?_⟩
  rw [image_iInter₂ e.bijective, biInter_image]
  simp only [IsometryEquiv.image_halfSpace, Prod.map_fst, Prod.map_snd]

theorem IsPolyhedralSet.preimage {C : Set Y} (h : IsPolyhedralSet C) (e : X ≃ᵢ Y) :
    IsPolyhedralSet (e ⁻¹' C) := by
  have := h.image e.symm
  rwa [e.image_symm] at this

end PolyhedralSet

/-! ### Polar coordinates at every point -/

/-- **Polar coordinates** at every point of a metric space `X`: for every point `p` an isometry from
the cone of curvature `κ` over a space of diameter at most `π` to `X` that sends the apex to `p`.
The model spaces of curvature `κ` have this structure, with unit spheres as bases. -/
structure ConeCharts (κ : ℝ) (X : Type*) [MetricSpace X] where
  /-- The space of the directions at `p`. -/
  Base : X → Type*
  [metric : ∀ p, MetricSpace (Base p)]
  dist_le_pi : ∀ {p} (v w : Base p), dist v w ≤ π
  /-- The polar coordinates at `p`. -/
  chart : ∀ p, KCone κ (Base p) ≃ᵢ X
  chart_apex : ∀ p, chart p KCone.apex = p

attribute [instance] ConeCharts.metric

namespace ConeCharts

variable {κ : ℝ} {X : Type*} [MetricSpace X] (K : ConeCharts κ X) {p q : X} {r s : ℝ}
  {v w : K.Base p} {C C' : Set X} {V V' : Set (K.Base p)}

/-- The point at distance `r` from `p` in the direction `w`. -/
noncomputable def exp (p : X) (r : ℝ) (w : K.Base p) : X := K.chart p (KCone.mk κ r w)

theorem dist_exp_exp (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (hs : 0 ≤ s) (hs' : √κ * s ≤ π)
    (v w : K.Base p) : dist (K.exp p r v) (K.exp p s w) = sideDist κ r s (dist v w) := by
  rw [exp, exp, (K.chart p).dist_eq, KCone.dist_mk_mk hr hr' hs hs',
    angDist_eq_dist (K.dist_le_pi v w)]

theorem dist_exp (hr : 0 ≤ r) (hr' : √κ * r ≤ π) (w : K.Base p) : dist p (K.exp p r w) = r := by
  have h : dist (K.chart p KCone.apex) (K.exp p r w) = r := by
    rw [exp, (K.chart p).dist_eq, KCone.dist_apex_left, KCone.radius_mk hr hr']
  rwa [K.chart_apex] at h

theorem exp_inj (hr : 0 < r) (hr' : √κ * r < π) (hs : 0 < s) (hs' : √κ * s < π) :
    K.exp p r v = K.exp p s w ↔ r = s ∧ v = w := by
  rw [exp, exp, (K.chart p).injective.eq_iff, KCone.mk_eq_mk_iff hr.le hr'.le hs.le hs'.le]
  simp [hr.ne', hr'.ne]

/-- Every point at a distance less than `π / √κ` from `p` has polar coordinates at `p`. -/
theorem exists_exp_eq (hq : p ≠ q) (hd : √κ * dist p q < π) : ∃ w, K.exp p (dist p q) w = q := by
  have hrad : KCone.radius ((K.chart p).symm q) = dist p q := by
    rw [← KCone.dist_apex_left, ← (K.chart p).dist_eq, K.chart_apex, IsometryEquiv.apply_symm_apply]
  have hpos := dist_pos.2 hq
  rcases KCone.eq_apex_or_eq_coapex_or_exists ((K.chart p).symm q) with h | h | ⟨r, x, h0, h1, h⟩
  · rw [h, KCone.radius_apex] at hrad
    exact absurd hrad hpos.ne
  · rw [h, KCone.radius_coapex] at hrad
    rw [← hrad] at hd hpos
    have : √κ ≠ 0 := fun h => by simp [h] at hpos
    rw [mul_div_cancel₀ _ this] at hd
    exact absurd hd (lt_irrefl _)
  · rw [h, KCone.radius_mk h0.le h1.le] at hrad
    exact ⟨x, by rw [exp, ← hrad, ← h, IsometryEquiv.apply_symm_apply]⟩

theorem exp_zero (w : K.Base p) : K.exp p 0 w = p := by
  rw [exp, KCone.mk_zero, K.chart_apex]

theorem continuous_exp (p : X) : Continuous fun z : ℝ × K.Base p => K.exp p z.1 z.2 :=
  (K.chart p).continuous.comp KCone.continuous_mk

theorem tendsto_exp (w : K.Base p) : Tendsto (fun r => K.exp p r w) (𝓝[>] 0) (𝓝 p) := by
  have h : Continuous fun r : ℝ => K.exp p r w :=
    (K.continuous_exp p).comp (by fun_prop : Continuous fun r : ℝ => (r, w))
  have h0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [K.exp_zero] at h0

/-- All sufficiently small positive radii are less than `π / √κ`. -/
theorem _root_.TopComb.PolyhedralSpaces.eventually_radius (κ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ √κ * r < π := by
  have h : Tendsto (fun r : ℝ => √κ * r) (𝓝 0) (𝓝 (√κ * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at h
  exact (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((h.eventually_lt_const pi_pos).filter_mono nhdsWithin_le_nhds)

/-! ### Directions of a set -/

/-- Near the point `p` the set `C` is the cone over the set `V` of directions at `p`. -/
def HasDirections (C : Set X) (p : X) (V : Set (K.Base p)) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w, K.exp p r w ∈ C ↔ w ∈ V

/-- The **directions** at `p` of a set `C`: the points in the direction `w` that are sufficiently
near to `p` belong to `C`. -/
def directions (C : Set X) (p : X) : Set (K.Base p) := {w | ∀ᶠ r in 𝓝[>] (0 : ℝ), K.exp p r w ∈ C}

variable {K}

theorem HasDirections.directions_eq (h : K.HasDirections C p V) : K.directions C p = V := by
  ext w
  constructor
  · intro hw
    obtain ⟨r, h1, h2⟩ := (h.and hw).exists
    exact (h1 w).1 h2
  · intro hw
    filter_upwards [h] with r hr using (hr w).2 hw

theorem HasDirections.inter (h : K.HasDirections C p V) (h' : K.HasDirections C' p V') :
    K.HasDirections (C ∩ C') p (V ∩ V') := by
  filter_upwards [h, h'] with r h1 h2 w using and_congr (h1 w) (h2 w)

/-- Near an interior point a set is the cone over all directions. -/
theorem hasDirections_of_mem_nhds (h : C ∈ 𝓝 p) : K.HasDirections C p univ := by
  obtain ⟨ε, hε, hC⟩ := Metric.mem_nhds_iff.1 h
  filter_upwards [eventually_radius κ, Ioo_mem_nhdsGT hε] with r hr hr' w
  refine iff_of_true (hC ?_) (mem_univ _)
  rw [Metric.mem_ball', K.dist_exp hr.1.le hr.2.le]
  exact hr'.2

variable (K)

/-- A hyperplane through `p`: if `p` has the same distance from two different points `a` and `b`,
then the half-spaces of `a` and `b` are cones with the apex `p` over half-spaces in the space of the
directions at `p`. -/
theorem exists_halfSpace_directions {a b : X} (heq : dist p a = dist p b) (hab : a ≠ b) :
    ∃ a' b' : K.Base p, ∀ r, 0 < r → √κ * r < π → ∀ w : K.Base p,
      (K.exp p r w ∈ halfSpace a b ↔ dist w a' ≤ dist w b') ∧
        (K.exp p r w ∈ halfSpace b a ↔ dist w b' ≤ dist w a') := by
  have ha : p ≠ a := fun h => hab (by
    rw [← h, dist_self, eq_comm, dist_eq_zero] at heq
    exact h.symm.trans heq)
  have hb : p ≠ b := fun h => by
    rw [← h, dist_self, dist_eq_zero] at heq
    exact ha heq
  have hrad (x : X) : KCone.radius ((K.chart p).symm x) = dist p x := by
    rw [← KCone.dist_apex_left, ← (K.chart p).dist_eq, K.chart_apex, IsometryEquiv.apply_symm_apply]
  have hlt : √κ * dist p a < π := by
    refine lt_of_le_of_ne (hrad a ▸ KCone.sqrt_mul_radius_le _) fun h => hab ?_
    have h1 : KCone.radius ((K.chart p).symm a) = π / √κ := by rw [hrad, eq_pi_div_sqrt h]
    have h2 : KCone.radius ((K.chart p).symm b) = π / √κ := by rw [hrad, ← heq, eq_pi_div_sqrt h]
    rw [KCone.radius_eq_pi_div_iff] at h1 h2
    exact (K.chart p).symm.injective (h1.trans h2.symm)
  obtain ⟨a', ha'⟩ := K.exists_exp_eq ha hlt
  obtain ⟨b', hb'⟩ := K.exists_exp_eq hb (heq ▸ hlt)
  rw [← heq] at hb'
  have hpos := dist_pos.2 ha
  refine ⟨a', b', fun r hr hr' w => ?_⟩
  have h1 := K.dist_exp_exp hr.le hr'.le hpos.le hlt.le w a'
  have h2 := K.dist_exp_exp hr.le hr'.le hpos.le hlt.le w b'
  rw [ha'] at h1
  rw [hb'] at h2
  have key (c d : K.Base p) : sideDist κ r (dist p a) (dist w c) ≤
      sideDist κ r (dist p a) (dist w d) ↔ dist w c ≤ dist w d := by
    constructor
    · intro h
      by_contra! hcon
      exact absurd h (not_le.2 (sideDist_lt_sideDist hr hr' hpos hlt dist_nonneg hcon
        (K.dist_le_pi _ _)))
    · exact fun h => sideDist_le_sideDist hr.le hr'.le hpos.le hlt.le dist_nonneg h
        (K.dist_le_pi _ _)
  rw [mem_halfSpace, mem_halfSpace, h1, h2]
  exact ⟨key a' b', key b' a'⟩

/-- A half-space is near each of its points `p` the cone over the set of all directions at `p` or
over a half-space in the space of the directions at `p`. -/
theorem exists_hasDirections_halfSpace {a b : X} (hp : p ∈ halfSpace a b) :
    ∃ V, IsPolyhedralSet V ∧ K.HasDirections (halfSpace a b) p V := by
  rcases (mem_halfSpace.1 hp).lt_or_eq with hlt | heq
  · refine ⟨univ, isPolyhedralSet_univ, hasDirections_of_mem_nhds ?_⟩
    have : IsOpen {q : X | dist q a < dist q b} := isOpen_lt (by fun_prop) (by fun_prop)
    exact mem_of_superset (this.mem_nhds hlt) fun q hq => mem_halfSpace.2 (le_of_lt hq)
  by_cases hab : a = b
  · subst hab
    exact ⟨univ, isPolyhedralSet_univ, by simpa using hasDirections_of_mem_nhds univ_mem⟩
  obtain ⟨a', b', h⟩ := K.exists_halfSpace_directions heq hab
  refine ⟨halfSpace a' b', isPolyhedralSet_halfSpace _ _, ?_⟩
  filter_upwards [eventually_radius κ] with r hr w using (h r hr.1 hr.2 w).1

/-- **Polyhedral sets are cones near each of their points**, over polyhedral sets of directions. -/
theorem exists_hasDirections (hC : IsPolyhedralSet C) (hp : p ∈ C) :
    ∃ V, IsPolyhedralSet V ∧ K.HasDirections C p V := by
  obtain ⟨H, hH, rfl⟩ := hC
  have hp' : ∀ h ∈ H, p ∈ halfSpace h.1 h.2 := fun h hh => mem_iInter₂.1 hp h hh
  choose! V hV hV' using fun h hh => K.exists_hasDirections_halfSpace (hp' h hh)
  refine ⟨⋂ h ∈ H, V h, IsPolyhedralSet.biInter hH hV, ?_⟩
  filter_upwards [hH.eventually_all.2 hV'] with r hr w
  simp only [mem_iInter]
  exact forall₂_congr fun h hh => hr h hh w

theorem hasDirections_directions (hC : IsPolyhedralSet C) (hp : p ∈ C) :
    K.HasDirections C p (K.directions C p) := by
  obtain ⟨V, -, hV⟩ := K.exists_hasDirections hC hp
  rwa [hV.directions_eq]

theorem isPolyhedralSet_directions (hC : IsPolyhedralSet C) (hp : p ∈ C) :
    IsPolyhedralSet (K.directions C p) := by
  obtain ⟨V, h, hV⟩ := K.exists_hasDirections hC hp
  rwa [hV.directions_eq]

end ConeCharts

end TopComb.PolyhedralSpaces
