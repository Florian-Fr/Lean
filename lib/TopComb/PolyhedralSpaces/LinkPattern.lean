module

public import TopComb.PolyhedralSpaces.ConeNeighborhoods
public import TopComb.PolyhedralSpaces.GluingPattern

/-!
# Existence of cone radii, and gluing patterns of links

A space that is glued from polyhedral sets along polyhedral sets is near each of its points `x` a
cone, if only finitely many cells contain `x` or if there are finitely many shapes and finitely many
changes of charts. In the second case the cone radius depends only on the position of `x` in a
shape, and the links of all points with the same position have a common gluing pattern.

* `GluingPattern.IsPolyhedral`: the shapes and the domains of the partial isometries of the pattern
  are polyhedral sets.
* `GluingPattern.linkPattern`: the pattern of the links at the points with a given position. It is
  polyhedral again (`GluingPattern.IsPolyhedral.linkPattern`).
* `CellAtlas.HasPattern.isConeRadius`: cone radii that depend only on the position.
* `CellAtlas.eventually_isConeRadius_of_finite`: cone radii for a point in finitely many cells.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.7.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones
open scoped Topology

namespace TopComb.PolyhedralSpaces

theorem eventually_forall_mem_Ioo {Q : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Q r) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ r ∈ Ioo 0 ρ, Q r := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hu] with ρ hρ r hr
  exact hs ⟨hr.1, hr.2.trans hρ.2⟩

/-! ### Partial isometries between polyhedral sets -/

section PartialIsometry

variable {κ : ℝ} {X Y : Type*} [MetricSpace X] [MetricSpace Y] (K : ConeCharts κ X)
  (K' : ConeCharts κ Y) {R : Set (X × Y)} {p : X} {q : Y}

/-- The pairs of directions at `p` and `q` that correspond under the partial isometry `R`. -/
def germRel (R : Set (X × Y)) (p : X) (q : Y) : Set (K.Base p × K'.Base q) :=
  {z | ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.exp p r z.1, K'.exp q r z.2) ∈ R}

variable {K K'}
variable (hR : ∀ {p p' q q'}, (p, q) ∈ R → (p', q') ∈ R → dist p p' = dist q q')
  (hpq : (p, q) ∈ R)
include hR hpq

private theorem exists_exp_mem {r : ℝ} (hr : 0 < r ∧ √κ * r < π) {v : K.Base p}
    (hv : K.exp p r v ∈ Prod.fst '' R) : ∃ w, (K.exp p r v, K'.exp q r w) ∈ R := by
  obtain ⟨⟨z, y⟩, hz, hzv⟩ := hv
  have hzv : z = K.exp p r v := hzv
  subst hzv
  have hd : dist q y = r := (hR hpq hz).symm.trans (K.dist_exp hr.1.le hr.2.le v)
  obtain ⟨w, hw⟩ := K'.exists_exp_eq (dist_pos.1 (hd.symm ▸ hr.1)) (hd.symm ▸ hr.2)
  rw [hd] at hw
  exact ⟨w, hw ▸ hz⟩

variable (h1 : IsPolyhedralSet (Prod.fst '' R)) (h2 : IsPolyhedralSet (Prod.snd '' R))
include h1

/-- A partial isometry between polyhedral sets is a cone over a partial isometry between the spaces
of directions. -/
theorem eventually_mem_iff_germRel : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ r ∈ Ioo 0 ρ, ∀ (v : K.Base p)
    (w : K'.Base q), (K.exp p r v, K'.exp q r w) ∈ R ↔ (v, w) ∈ germRel K K' R p q := by
  have hdir := K.hasDirections_directions h1 ⟨_, hpq, rfl⟩
  filter_upwards [eventually_forall_mem_Ioo (hdir.and (eventually_radius κ)),
    self_mem_nhdsWithin] with ρ hρ hρ0 r hr v w
  have key : ∀ r ∈ Ioo 0 ρ, ∀ s ∈ Ioo 0 ρ, (K.exp p r v, K'.exp q r w) ∈ R →
      (K.exp p s v, K'.exp q s w) ∈ R := by
    intro r hr s hs hmem
    have hs' := (hρ s hs).2
    have hr' := (hρ r hr).2
    obtain ⟨w', hw'⟩ := exists_exp_mem (K' := K') hR hpq hs'
      (((hρ s hs).1 v).2 (((hρ r hr).1 v).1 ⟨_, hmem, rfl⟩))
    have hd := hR hmem hw'
    rw [K.dist_exp_exp hr'.1.le hr'.2.le hs'.1.le hs'.2.le,
      K'.dist_exp_exp hr'.1.le hr'.2.le hs'.1.le hs'.2.le, dist_self,
      sideDist_inj hr'.1 hr'.2 hs'.1 hs'.2 ⟨le_rfl, pi_pos.le⟩ ⟨dist_nonneg, K'.dist_le_pi _ _⟩]
      at hd
    rwa [dist_eq_zero.1 hd.symm]
  constructor
  · intro h
    filter_upwards [Ioo_mem_nhdsGT hρ0] with s hs using key r hr s hs h
  · intro h
    obtain ⟨s, hs, hs'⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.exp p r v, K'.exp q r w) ∈ R from h).and
      (Ioo_mem_nhdsGT hρ0)).exists
    exact key s hs' r hr hs

theorem fst_image_germRel :
    Prod.fst '' germRel K K' R p q = K.directions (Prod.fst '' R) p := by
  ext v
  constructor
  · rintro ⟨⟨v, w⟩, h, rfl⟩
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.exp p r v, K'.exp q r w) ∈ R := h
    exact h.mono fun r hr => ⟨_, hr, rfl⟩
  · intro hv
    obtain ⟨ρ, h1, hρ0⟩ := ((eventually_mem_iff_germRel (K := K) (K' := K') hR hpq h1).and
      self_mem_nhdsWithin).exists
    obtain ⟨r, ⟨hr, hr'⟩, hrρ⟩ :=
      ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), K.exp p r v ∈ Prod.fst '' R from hv).and
        (eventually_radius κ) |>.and (Ioo_mem_nhdsGT hρ0)).exists
    obtain ⟨w, hw⟩ := exists_exp_mem (K' := K') hR hpq hr' hr
    exact ⟨(v, w), (h1 r hrρ v w).1 hw, rfl⟩

omit h1
include h2

theorem snd_image_germRel :
    Prod.snd '' germRel K K' R p q = K'.directions (Prod.snd '' R) q := by
  have hswap : Prod.fst '' (Prod.swap '' R) = Prod.snd '' R := by
    rw [image_image]
    rfl
  have h := fst_image_germRel (K := K') (K' := K) (R := Prod.swap '' R) (p := q) (q := p)
    (by
      rintro _ _ _ _ ⟨⟨_, _⟩, h, h'⟩ ⟨⟨_, _⟩, g, g'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj g'
      exact (hR h g).symm) ⟨(p, q), hpq, rfl⟩ (by rwa [hswap])
  rw [hswap] at h
  rw [← h]
  have hmem (a : X) (b : Y) : (b, a) ∈ Prod.swap '' R ↔ (a, b) ∈ R := by simp
  ext w
  constructor
  · rintro ⟨⟨v, w⟩, h, rfl⟩
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.exp p r v, K'.exp q r w) ∈ R := h
    exact ⟨(w, v), h.mono fun r hr => (hmem _ _).2 hr, rfl⟩
  · rintro ⟨⟨w, v⟩, h, rfl⟩
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), (K'.exp q r w, K.exp p r v) ∈ Prod.swap '' R := h
    exact ⟨(v, w), h.mono fun r hr => (hmem _ _).1 hr, rfl⟩

omit h2 hpq in
theorem dist_eq_of_mem_germRel {v v' : K.Base p} {w w' : K'.Base q}
    (h : (v, w) ∈ germRel K K' R p q) (h' : (v', w') ∈ germRel K K' R p q) :
    dist v v' = dist w w' := by
  obtain ⟨r, ⟨hr, hr'⟩, h0⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.exp p r v, K'.exp q r w) ∈ R from h).and
      (show ∀ᶠ r in 𝓝[>] (0 : ℝ), (K.exp p r v', K'.exp q r w') ∈ R from h') |>.and
        (eventually_radius κ)).exists
  have hd := hR hr hr'
  rwa [K.dist_exp_exp h0.1.le h0.2.le h0.1.le h0.2.le,
    K'.dist_exp_exp h0.1.le h0.2.le h0.1.le h0.2.le,
    sideDist_inj h0.1 h0.2 h0.1 h0.2 ⟨dist_nonneg, K.dist_le_pi _ _⟩
      ⟨dist_nonneg, K'.dist_le_pi _ _⟩] at hd

end PartialIsometry

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {κ : ℝ}

namespace GluingPattern

variable (𝓡 : GluingPattern D)

/-- A gluing pattern is **polyhedral** if its shapes and the domains and the images of its nonempty
partial isometries are polyhedral sets. -/
structure IsPolyhedral : Prop where
  shape : ∀ t ∈ 𝓡.types, IsPolyhedralSet (D t)
  fst : ∀ {s t} {R}, R ∈ 𝓡.rel s t → R.Nonempty → IsPolyhedralSet (Prod.fst '' R)
  snd : ∀ {s t} {R}, R ∈ 𝓡.rel s t → R.Nonempty → IsPolyhedralSet (Prod.snd '' R)

variable {𝓡} (h𝓡 : 𝓡.IsPolyhedral) (K : ∀ t, ConeCharts κ (X t)) {t : T} (u : X t)

/-- The **pattern of the links** at the points with the position `u`. -/
def linkPattern : GluingPattern (CellAtlas.linkShape D K) where
  types := 𝓡.positions u
  finite_types := 𝓡.finite_positions u
  rel i j := (fun R => germRel (K i.1) (K j.1) R i.2 j.2) '' {R ∈ 𝓡.rel i.1 j.1 | (i.2, j.2) ∈ R}
  finite_rel i j := ((𝓡.finite_rel i.1 j.1).subset (sep_subset _ _)).image _
  subset_prod := by
    rintro i j _ ⟨R, ⟨hR, -⟩, rfl⟩ ⟨v, w⟩ h
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((K i.1).exp i.2 r v, (K j.1).exp j.2 r w) ∈ R := h
    exact ⟨h.mono fun r hr => (𝓡.subset_prod hR hr).1, h.mono fun r hr => (𝓡.subset_prod hR hr).2⟩
  dist_eq := by
    rintro i j _ ⟨R, ⟨hR, -⟩, rfl⟩ v v' w w' h h'
    exact dist_eq_of_mem_germRel (𝓡.dist_eq hR) h h'
  isClosed_fst := by
    rintro i j _ ⟨R, ⟨hR, hij⟩, rfl⟩
    rw [fst_image_germRel (𝓡.dist_eq hR) hij (h𝓡.fst hR ⟨_, hij⟩)]
    exact ((K i.1).isPolyhedralSet_directions (h𝓡.fst hR ⟨_, hij⟩) ⟨_, hij, rfl⟩).isClosed
  isClosed_snd := by
    rintro i j _ ⟨R, ⟨hR, hij⟩, rfl⟩
    rw [snd_image_germRel (𝓡.dist_eq hR) hij (h𝓡.snd hR ⟨_, hij⟩)]
    exact ((K j.1).isPolyhedralSet_directions (h𝓡.snd hR ⟨_, hij⟩) ⟨_, hij, rfl⟩).isClosed

theorem IsPolyhedral.linkPattern : (linkPattern h𝓡 K u).IsPolyhedral where
  shape i hi := (K i.1).isPolyhedralSet_directions (h𝓡.shape i.1 hi.1) (𝓡.mem_of_mem_positions hi)
  fst := by
    rintro i j _ ⟨R, ⟨hR, hij⟩, rfl⟩ -
    rw [fst_image_germRel (𝓡.dist_eq hR) hij (h𝓡.fst hR ⟨_, hij⟩)]
    exact (K i.1).isPolyhedralSet_directions (h𝓡.fst hR ⟨_, hij⟩) ⟨_, hij, rfl⟩
  snd := by
    rintro i j _ ⟨R, ⟨hR, hij⟩, rfl⟩ -
    rw [snd_image_germRel (𝓡.dist_eq hR) hij (h𝓡.snd hR ⟨_, hij⟩)]
    exact (K j.1).isPolyhedralSet_directions (h𝓡.snd hR ⟨_, hij⟩) ⟨_, hij, rfl⟩

variable (𝓡) in
/-- The number `ρ` is a **cone radius** of the pattern at the point `u` of a shape: a star radius
such that the shapes and the partial isometries are cones at all positions of `u` up to the
distance `ρ`. -/
structure IsConeRadius (ρ : ℝ) : Prop where
  pos : 0 < ρ
  sqrt_mul_le : √κ * (2 * ρ) ≤ π
  isStarRadius : 𝓡.IsStarRadius u ρ
  mem_iff : ∀ i ∈ 𝓡.positions u, ∀ r ∈ Ioo 0 ρ, ∀ v,
    (K i.1).exp i.2 r v ∈ D i.1 ↔ v ∈ CellAtlas.linkShape D K i
  rel_iff : ∀ i ∈ 𝓡.positions u, ∀ j ∈ 𝓡.positions u, ∀ R ∈ 𝓡.rel i.1 j.1, (i.2, j.2) ∈ R →
    ∀ r ∈ Ioo 0 ρ, ∀ v w, ((K i.1).exp i.2 r v, (K j.1).exp j.2 r w) ∈ R ↔
      (v, w) ∈ germRel (K i.1) (K j.1) R i.2 j.2

theorem _root_.TopComb.PolyhedralSpaces.eventually_sqrt_mul_le (κ : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), √κ * (2 * ρ) ≤ π := by
  have h : Tendsto (fun r : ℝ => √κ * (2 * r)) (𝓝 0) (𝓝 (√κ * (2 * 0))) :=
    (by fun_prop : Continuous fun r : ℝ => √κ * (2 * r)).tendsto 0
  rw [mul_zero, mul_zero] at h
  exact (h.eventually_lt_const pi_pos).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le

include h𝓡 in
/-- All sufficiently small positive numbers are cone radii. -/
theorem eventually_isConeRadius : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 𝓡.IsConeRadius K u ρ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i ∈ 𝓡.positions u, ∀ r ∈ Ioo 0 ρ, ∀ v,
      (K i.1).exp i.2 r v ∈ D i.1 ↔ v ∈ CellAtlas.linkShape D K i :=
    (𝓡.finite_positions u).eventually_all.2 fun i hi => eventually_forall_mem_Ioo
      ((K i.1).hasDirections_directions (h𝓡.shape i.1 hi.1) (𝓡.mem_of_mem_positions hi))
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i ∈ 𝓡.positions u, ∀ j ∈ 𝓡.positions u,
      ∀ R ∈ 𝓡.rel i.1 j.1, (i.2, j.2) ∈ R → ∀ r ∈ Ioo 0 ρ, ∀ v w,
        ((K i.1).exp i.2 r v, (K j.1).exp j.2 r w) ∈ R ↔
          (v, w) ∈ germRel (K i.1) (K j.1) R i.2 j.2 := by
    refine (𝓡.finite_positions u).eventually_all.2 fun i _ =>
      (𝓡.finite_positions u).eventually_all.2 fun j _ =>
        (𝓡.finite_rel i.1 j.1).eventually_all.2 fun R hR => eventually_all.2 fun hij => ?_
    exact eventually_mem_iff_germRel (𝓡.dist_eq hR) hij (h𝓡.fst hR ⟨_, hij⟩)
  filter_upwards [h1, h2, 𝓡.eventually_isStarRadius u, eventually_sqrt_mul_le κ,
    self_mem_nhdsWithin] with ρ h1 h2 h3 h4 h5 using ⟨h5, h4, h3, h1, h2⟩

end GluingPattern

namespace CellAtlas

variable {C : CellAtlas P D A} {𝓡 : GluingPattern D} {K : ∀ t, ConeCharts κ (X t)} {t : T}
  {a : A t} {u : X t} {x : P} {ρ : ℝ}

theorem HasPattern.mem_positions_linkCell (h : C.HasPattern 𝓡) (hx : C.Carries a u x)
    {i : Σ t, X t} (b : C.LinkCell x i) : i ∈ 𝓡.positions u :=
  h.mem_positions hx b.2

theorem HasPattern.isConeRadius (h : C.HasPattern 𝓡) (hρ : 𝓡.IsConeRadius K u ρ)
    (hx : C.Carries a u x) : C.IsConeRadius K x ρ where
  pos := hρ.pos
  sqrt_mul_le := hρ.sqrt_mul_le
  isStarRadius := h.isStarRadius hρ.isStarRadius hx
  mem_iff i b := hρ.mem_iff i (h.mem_positions_linkCell hx b)
  trans_iff i j b c := hρ.rel_iff i (h.mem_positions_linkCell hx b) j
    (h.mem_positions_linkCell hx c) _ (h.trans_mem b.1 c.1) (b.2.mem_trans c.2)

/-- The links of all points with the same position have the same pattern. -/
theorem HasPattern.linkAtlas (h : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral)
    (hx : C.Carries a u x) : (C.linkAtlas K x).HasPattern (GluingPattern.linkPattern h𝓡 K u) where
  mem_types b := h.mem_positions_linkCell hx b
  trans_mem {i j} b c := ⟨C.trans b.1 c.1, ⟨h.trans_mem b.1 c.1, b.2.mem_trans c.2⟩, by
    ext ⟨v, w⟩
    exact mem_trans_linkAtlas_iff.symm⟩

theorem HasPattern.exists_isConeRadius (h : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral)
    (K : ∀ t, ConeCharts κ (X t)) (x : P) : ∃ ρ, C.IsConeRadius K x ρ := by
  obtain ⟨t, a, u, hx⟩ := C.exists_eq_carries x
  obtain ⟨ρ, hρ⟩ := (GluingPattern.eventually_isConeRadius h𝓡 K u).exists
  exact ⟨ρ, h.isConeRadius hρ hx⟩

/-! ### Points in finitely many cells -/

theorem dist_eq_of_mem_trans {s : T} {a : A s} {b : A t} {p p' : X s} {q q' : X t}
    (h : (p, q) ∈ C.trans a b) (h' : (p', q') ∈ C.trans a b) : dist p p' = dist q q' := by
  obtain ⟨y, h1, h2⟩ := h
  obtain ⟨z, h3, h4⟩ := h'
  exact h1.dist_eq h2 h3 h4

variable (C) in
/-- The subset of the shape of the cell `a` that corresponds to the intersection with the cell
`b`. -/
def overlap {s : T} (a : A s) (b : A t) : Set (X s) :=
  {p | ∃ x, C.Carries a p x ∧ ∃ q, C.Carries b q x}

theorem fst_image_trans {s : T} (a : A s) (b : A t) :
    Prod.fst '' C.trans a b = C.overlap a b := by
  ext p
  constructor
  · rintro ⟨⟨p, q⟩, ⟨x, h, h'⟩, rfl⟩
    exact ⟨x, h, q, h'⟩
  · rintro ⟨x, h, q, h'⟩
    exact ⟨(p, q), ⟨x, h, h'⟩, rfl⟩

theorem snd_image_trans {s : T} (a : A s) (b : A t) :
    Prod.snd '' C.trans a b = C.overlap b a := by
  ext p
  constructor
  · rintro ⟨⟨p, q⟩, ⟨x, h, h'⟩, rfl⟩
    exact ⟨x, h', p, h⟩
  · rintro ⟨x, h, q, h'⟩
    exact ⟨(q, p), ⟨x, h', h⟩, rfl⟩

/-- Let `x` be a point of finitely many cells. If each of them has only finitely many different
intersections with other cells, and if these are closed, then all sufficiently small numbers are
star radii at `x`. -/
theorem eventually_isStarRadius_of_finite
    (hfin : {a : Σ t, A t | ∃ p, C.Carries a.2 p x}.Finite)
    (hfaces : ∀ ⦃s⦄ (a : A s), (∃ p, C.Carries a p x) →
      (range fun b : Σ t, A t => C.overlap a b.2).Finite)
    (hcl : ∀ ⦃s t⦄ (a : A s) (b : A t), (∃ p, C.Carries a p x) → IsClosed (C.overlap a b)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsStarRadius x ε := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ {a : Σ t, A t | ∃ p, C.Carries a.2 p x},
      ∀ F ∈ range fun b : Σ t, A t => C.overlap a.2 b.2, ∀ p, C.Carries a.2 p x →
        ∀ q ∈ F, dist p q < ε → p ∈ F := by
    refine hfin.eventually_all.2 fun a ha => (hfaces a.2 ha).eventually_all.2 fun F hF => ?_
    obtain ⟨p, hp⟩ := ha
    obtain ⟨b, rfl⟩ := hF
    by_cases hmem : p ∈ C.overlap a.2 b.2
    · exact Eventually.of_forall fun ε p' hp' _ _ _ => hp.unique hp' ▸ hmem
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hcl a.2 b.2 ⟨p, hp⟩).isOpen_compl p hmem
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ p' hp' q hq hd
      rw [← hp.unique hp'] at hd
      exact absurd hq (hball (Metric.mem_ball'.2 (hd.trans hδ.2)))
  filter_upwards [key] with ε hε s t a b p p' q y h1 h2 h3 hd
  obtain ⟨z, hz, q', hq'⟩ := hε ⟨s, a⟩ ⟨p, h1⟩ _ ⟨⟨t, b⟩, rfl⟩ p h1 p' ⟨y, h2, q, h3⟩ hd
  exact ⟨q', h1.eq hz ▸ hq'⟩

/-- **Cone radii at a point in finitely many cells**: let the cells that contain `x` be polyhedral
sets, let their nonempty intersections with all cells be polyhedral sets, and for each of them let
there be only finitely many different intersections. Then all sufficiently small numbers are cone
radii at `x`. -/
theorem eventually_isConeRadius_of_finite (K : ∀ t, ConeCharts κ (X t))
    (hfin : {a : Σ t, A t | ∃ p, C.Carries a.2 p x}.Finite)
    (hfaces : ∀ ⦃s⦄ (a : A s), (∃ p, C.Carries a p x) →
      (range fun b : Σ t, A t => C.overlap a b.2).Finite)
    (hD : ∀ ⦃s⦄ (a : A s), (∃ p, C.Carries a p x) → IsPolyhedralSet (D s))
    (hF : ∀ ⦃s t⦄ (a : A s) (b : A t), (∃ p, C.Carries a p x) → (C.overlap a b).Nonempty →
      IsPolyhedralSet (C.overlap a b)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C.IsConeRadius K x ρ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ a ∈ {a : Σ t, A t | ∃ p, C.Carries a.2 p x}, ∀ p,
      C.Carries a.2 p x → ∀ r ∈ Ioo 0 ρ, ∀ v,
        (K a.1).exp p r v ∈ D a.1 ↔ v ∈ linkShape D K ⟨a.1, p⟩ := by
    refine hfin.eventually_all.2 fun a ha => ?_
    obtain ⟨p, hp⟩ := ha
    filter_upwards [eventually_forall_mem_Ioo
      ((K a.1).hasDirections_directions (hD a.2 ⟨p, hp⟩) hp.mem)] with ρ hρ p' hp'
    obtain rfl := hp.unique hp'
    exact hρ
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ a ∈ {a : Σ t, A t | ∃ p, C.Carries a.2 p x},
      ∀ b ∈ {a : Σ t, A t | ∃ p, C.Carries a.2 p x}, ∀ p q, C.Carries a.2 p x → C.Carries b.2 q x →
        ∀ r ∈ Ioo 0 ρ, ∀ v w, ((K a.1).exp p r v, (K b.1).exp q r w) ∈ C.trans a.2 b.2 ↔
          (v, w) ∈ germRel (K a.1) (K b.1) (C.trans a.2 b.2) p q := by
    refine hfin.eventually_all.2 fun a ha => hfin.eventually_all.2 fun b hb => ?_
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    filter_upwards [eventually_mem_iff_germRel (K := K a.1) (K' := K b.1) dist_eq_of_mem_trans
      (hp.mem_trans hq) (by rw [fst_image_trans]; exact hF a.2 b.2 ⟨p, hp⟩ ⟨p, x, hp, q, hq⟩)]
      with ρ hρ p' q' hp' hq'
    obtain rfl := hp.unique hp'
    obtain rfl := hq.unique hq'
    exact hρ
  filter_upwards [h1, h2, eventually_isStarRadius_of_finite hfin hfaces
    fun s t a b ha => (C.overlap a b).eq_empty_or_nonempty.elim (fun h => h ▸ isClosed_empty)
      fun h => (hF a b ha h).isClosed, eventually_sqrt_mul_le κ,
    self_mem_nhdsWithin] with ρ h1 h2 h3 h4 h5
  exact ⟨h5, h4, h3, fun i a => h1 ⟨i.1, a.1⟩ ⟨_, a.2⟩ i.2 a.2,
    fun i j a b => h2 ⟨i.1, a.1⟩ ⟨_, a.2⟩ ⟨j.1, b.1⟩ ⟨_, b.2⟩ i.2 j.2 a.2 b.2⟩

end CellAtlas

end TopComb.PolyhedralSpaces
