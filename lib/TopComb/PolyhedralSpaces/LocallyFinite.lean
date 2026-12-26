module

public import TopComb.PolyhedralSpaces.PolyhedralAtlas

/-!
# Locally finite polyhedral spaces

* `CellAtlas.IsPolyhedral.locallyFinite_iff`: a polyhedral space is locally finite if and only if
  every point belongs to only finitely many cells.
* `CellAtlas.IsPolyhedral.exists_hasPattern_linkAtlas`: the link of a point that belongs to only
  finitely many cells has a finite polyhedral pattern, for any number of isometry types of cells.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.2.6.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones
open scoped Topology ENNReal

namespace TopComb.PolyhedralSpaces.CellAtlas

universe u

variable {P T : Type*} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {H : ∀ t, Set (X t × X t)} {A : T → Type*} {κ : ℝ} {C : CellAtlas P D A} {x : P}

theorem mem_range_chart_iff {t : T} {a : A t} : x ∈ range (C.chart a) ↔ ∃ p, C.Carries a p x :=
  ⟨fun ⟨p, hp⟩ => ⟨p, p.2, hp⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩

theorem IsPolyhedral.finite_range_overlap (h : C.IsPolyhedral κ H) {s : T} (a : A s) :
    (range fun b : Σ t, A t => C.overlap a b.2).Finite := by
  refine (finite_setOf_isFace (h.finite s)).subset ?_
  rintro _ ⟨b, rfl⟩
  exact h.isFace_overlap a b.2

theorem IsPolyhedral.isPolyhedralSet_overlap (h : C.IsPolyhedral κ H) {s t : T} (a : A s) (b : A t)
    (hne : (C.overlap a b).Nonempty) : IsPolyhedralSet (C.overlap a b) := by
  obtain ⟨H', hH', he⟩ := (h.isFace_overlap a b).exists_eq_polyhedron (h.finite s) hne
  exact he ▸ isPolyhedralSet_polyhedron hH'

/-- A point that belongs to only finitely many cells has a star radius. -/
theorem IsPolyhedral.exists_isStarRadius (h : C.IsPolyhedral κ H)
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) : ∃ ε > 0, C.IsStarRadius x ε := by
  simp only [mem_range_chart_iff] at hx
  obtain ⟨ε, h1, h2⟩ := ((eventually_isStarRadius_of_finite hx
    (fun s a _ => h.finite_range_overlap a) fun s t a b _ =>
      (C.overlap a b).eq_empty_or_nonempty.elim (fun h => h ▸ isClosed_empty)
        fun hne => (h.isPolyhedralSet_overlap a b hne).isClosed).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- **Locally finite polyhedral spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.2.6): every point of a polyhedral space has a neighbourhood that meets
only finitely many cells if and only if every point belongs to only finitely many cells. -/
theorem IsPolyhedral.locallyFinite_iff [PseudoEMetricSpace P] (h : C.IsPolyhedral κ H)
    (hC : C.IsGlued) : LocallyFinite (fun a : Σ t, A t => range (C.chart a.2)) ↔
      ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite := by
  refine ⟨fun hf x => hf.point_finite x, fun hf x => ?_⟩
  obtain ⟨ε, hε, hx⟩ := h.exists_isStarRadius (hf x)
  refine ⟨Metric.eball x (ENNReal.ofReal ε), Metric.eball_mem_nhds x (ENNReal.ofReal_pos.2 hε),
    (hf x).subset ?_⟩
  rintro a ⟨y, hy, hyx⟩
  obtain ⟨q, hq⟩ := mem_range_chart_iff.1 hy
  rw [Metric.mem_eball'] at hyx
  exact mem_range_chart_iff.2 (hx.exists_carries_of_edist_lt hC hyx hq)

/-- The glued semi-metric of a locally finite polyhedral space is a metric. -/
theorem IsPolyhedral.eq_of_edist_eq_zero_of_finite [PseudoEMetricSpace P] (h : C.IsPolyhedral κ H)
    (hC : C.IsGlued) {y : P} (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite)
    (hxy : edist x y = 0) : x = y := by
  obtain ⟨ε, hε, hε'⟩ := h.exists_isStarRadius hx
  exact hε'.eq_of_edist_eq_zero hC hε hxy

/-- **Links at points in finitely many cells**: such a link has a finite polyhedral pattern. -/
theorem IsPolyhedral.exists_hasPattern_linkAtlas (h : C.IsPolyhedral κ H)
    (K : ∀ t, ConeCharts κ (X t)) (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    ∃ 𝓡 : GluingPattern (linkShape D K), 𝓡.IsPolyhedral ∧ (C.linkAtlas K x).HasPattern 𝓡 := by
  have hcells : (univ : Set (Σ i, C.LinkCell x i)).Finite := by
    refine Set.Finite.of_injOn (f := fun a : Σ i, C.LinkCell x i => (⟨a.1.1, a.2.1⟩ : Σ t, A t))
      (t := {a | x ∈ range (C.chart a.2)}) (fun a _ => mem_range_chart_iff.2 ⟨_, a.2.2⟩) ?_ hx
    rintro ⟨⟨s, p⟩, a, ha⟩ - ⟨⟨t, q⟩, b, hb⟩ - hab
    obtain ⟨rfl, hab⟩ := Sigma.mk.inj hab
    obtain rfl := eq_of_heq hab
    obtain rfl := ha.unique hb
    rfl
  have := Set.finite_univ_iff.1 hcells
  have hcell (i : Σ t, X t) : Finite (C.LinkCell x i) :=
    Finite.of_injective (fun a => (⟨i, a⟩ : Σ i, C.LinkCell x i)) sigma_mk_injective
  have htrans {i j : Σ t, X t} (a : C.LinkCell x i) (b : C.LinkCell x j) :
      (C.linkAtlas K x).trans a b = germRel (K i.1) (K j.1) (C.trans a.1 b.1) i.2 j.2 := by
    ext ⟨v, w⟩
    exact mem_trans_linkAtlas_iff
  have hfst {i j : Σ t, X t} (a : C.LinkCell x i) (b : C.LinkCell x j) :
      IsPolyhedralSet (Prod.fst '' (C.linkAtlas K x).trans a b) := by
    have hmem : i.2 ∈ C.overlap a.1 b.1 := ⟨x, a.2, j.2, b.2⟩
    have h1 := h.isPolyhedralSet_overlap a.1 b.1 ⟨_, hmem⟩
    rw [htrans, fst_image_germRel dist_eq_of_mem_trans (a.2.mem_trans b.2)
      (by rwa [fst_image_trans]), fst_image_trans]
    exact (K i.1).isPolyhedralSet_directions h1 hmem
  have hsnd {i j : Σ t, X t} (a : C.LinkCell x i) (b : C.LinkCell x j) :
      IsPolyhedralSet (Prod.snd '' (C.linkAtlas K x).trans a b) := by
    rw [snd_image_trans, ← fst_image_trans]
    exact hfst b a
  let 𝓡 : GluingPattern (linkShape D K) :=
    { types := range fun a : Σ i, C.LinkCell x i => a.1
      finite_types := finite_range _
      rel := fun i j => range fun ab : C.LinkCell x i × C.LinkCell x j =>
        (C.linkAtlas K x).trans ab.1 ab.2
      finite_rel := fun i j => finite_range _
      subset_prod := by
        rintro i j _ ⟨⟨a, b⟩, rfl⟩ ⟨v, w⟩ ⟨ξ, hv, hw⟩
        exact ⟨hv.mem, hw.mem⟩
      dist_eq := by
        rintro i j _ ⟨⟨a, b⟩, rfl⟩ v v' w w' h1 h2
        exact dist_eq_of_mem_trans h1 h2
      isClosed_fst := by
        rintro i j _ ⟨⟨a, b⟩, rfl⟩
        exact (hfst a b).isClosed
      isClosed_snd := by
        rintro i j _ ⟨⟨a, b⟩, rfl⟩
        exact (hsnd a b).isClosed }
  refine ⟨𝓡, ⟨?_, ?_, ?_⟩, ⟨fun {i} a => ⟨⟨i, a⟩, rfl⟩, fun a b => ⟨(a, b), rfl⟩⟩⟩
  · rintro i ⟨⟨i, a⟩, rfl⟩
    exact (K i.1).isPolyhedralSet_directions
      (h.shape_eq i.1 ▸ isPolyhedralSet_polyhedron (h.finite i.1)) a.2.mem
  · rintro i j _ ⟨⟨a, b⟩, rfl⟩ -
    exact hfst a b
  · rintro i j _ ⟨⟨a, b⟩, rfl⟩ -
    exact hsnd a b

end TopComb.PolyhedralSpaces.CellAtlas
