module

public import TopComb.PolyhedralSpaces.LocallyFinite
public import TopComb.PolyhedralSpaces.OneDimensional

/-!
# Links in two-dimensional polyhedral spaces are graphs

* `CellAtlas.HasPattern.exists_equiv_metricGraph_angDist`: a space glued in finitely many ways from
  compact polyhedral subsets of one-dimensional spaces of curvature `1`, such as arcs of circles, is
  a metric graph up to distances of at least `π`.
* `CellAtlas.HasPattern.exists_isometryEquiv_metricGraph`: one-dimensional polyhedral spaces of
  curvature `κ ≤ 0`, for instance spaces glued from segments, are metric graphs.
* `CellAtlas.IsPolyhedral.exists_link_equiv_metricGraph`,
  `CellAtlas.IsPolyhedral.exists_ballEquiv_metricGraph`: in a polyhedral space of dimension at most
  `2` small balls are balls in the cone over a metric graph.
* `CellAtlas.linkEquivShape`: the link of a point that belongs to one cell only is the set of the
  directions in this cell. For an interior point it is the whole space of directions.

The link carries the metric that is glued from the angles in the cells. Directions at a point in the
interior of an edge that belongs to no triangle have the distance `π` in the link, but infinite
distance in the graph. The cones are isometric because cones depend on the distances up to `π` only.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Proposition 3.6.20.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones TopComb.MetricGraphs TopComb.Discontinuity
open scoped Topology ENNReal NNReal

namespace TopComb.PolyhedralSpaces

universe u v w

/-- The restriction of an isometry to balls of the same radius around corresponding points. -/
def ballIsometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {x : X}
    {y : Y} (h : e x = y) (r : ℝ) : Metric.ball x r ≃ᵢ Metric.ball y r where
  toEquiv := e.toEquiv.subtypeEquiv fun z => by
    rw [Metric.mem_ball, Metric.mem_ball, ← h]
    exact (e.dist_eq z x).symm ▸ Iff.rfl
  isometry_toFun z w := e.isometry z w

namespace CellAtlas

section OneDimensional

variable {P : Type v} {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas P D A} {𝓡 : GluingPattern D}

/-- The nonempty intersections of cells in a space with a polyhedral pattern are polyhedral. -/
theorem HasPattern.isPolyhedralSet_overlap (h : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral) {s t : T}
    (a : A s) (b : A t) (hne : (C.overlap a b).Nonempty) : IsPolyhedralSet (C.overlap a b) := by
  rw [← fst_image_trans] at hne ⊢
  exact h𝓡.fst (h.trans_mem a b) (image_nonempty.1 hne)

variable [EMetricSpace P]

/-- **One-dimensional polyhedral spaces are metric graphs**, for shapes in spaces with polar
coordinates of curvature `κ ≤ 0`. In particular a space that is glued from segments with finitely
many different lengths is a metric graph. -/
theorem HasPattern.exists_isometryEquiv_metricGraph {κ : ℝ} (hκ : κ ≤ 0) (h : C.HasPattern 𝓡)
    (h𝓡 : 𝓡.IsPolyhedral) (hC : C.IsGlued) (K : ∀ t, ConeCharts κ (X t))
    (hK : ∀ t, (K t).IsOneDimensional) (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) :
    ∃ (V E : Type v) (Γ : Multigraph V E) (ℓ : E → ℝ≥0), Nonempty (P ≃ᵢ MetricGraph Γ ℓ) := by
  obtain ⟨V, hV⟩ := h.exists_isVertexSet h𝓡 K hK hD
  obtain ⟨E, Γ, ℓ, Φ, -, h1, h2⟩ := exists_equiv_metricGraph hV
    (fun _ _ a b => h.isPolyhedralSet_overlap h𝓡 a b) hC hK
  refine ⟨V, E, Γ, ℓ, ⟨⟨Φ.symm, fun x y => le_antisymm ?_ ?_⟩⟩⟩
  · rw [hC x y]
    refine MetricGluing.le_familyEDist (d := fun x y => edist (Φ.symm x) (Φ.symm y))
      (fun _ => edist_self _) (fun _ _ => edist_comm _ _) (fun _ _ _ => edist_triangle _ _ _)
      (fun i p q => ?_) x y
    exact (h2 i.2 p q _ _ (carries_chart p) (carries_chart q)
      (by simpa [Real.sqrt_eq_zero_of_nonpos hκ] using pi_pos)).trans_eq (edist_dist _ _).symm
  · simpa using h1 (Φ.symm x) (Φ.symm y)

/-- A space glued in finitely many ways from polyhedral subsets of one-dimensional spaces with polar
coordinates of curvature `1`, for instance from arcs of circles, corresponds to a metric graph such
that the distances truncated at `π` are equal. -/
theorem HasPattern.exists_equiv_metricGraph_angDist (h : C.HasPattern 𝓡)
    (h𝓡 : 𝓡.IsPolyhedral) (hC : C.IsGlued) (K : ∀ t, ConeCharts 1 (X t))
    (hK : ∀ t, (K t).IsOneDimensional) (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) :
    ∃ (V E : Type v) (Γ : Multigraph V E) (ℓ : E → ℝ≥0) (Φ : P ≃ MetricGraph Γ ℓ),
      ∀ x y, angDist (Φ x) (Φ y) = angDist x y := by
  obtain ⟨V, hV⟩ := h.exists_isVertexSet h𝓡 K hK hD
  obtain ⟨E, Γ, ℓ, Φ, -, h1, h2⟩ := exists_equiv_metricGraph hV
    (fun _ _ a b => h.isPolyhedralSet_overlap h𝓡 a b) hC hK
  refine ⟨V, E, Γ, ℓ, Φ.symm, fun x y => le_antisymm ?_ ?_⟩
  · have key : ENNReal.ofReal (angDist (Φ.symm x) (Φ.symm y)) ≤ edist x y := by
      rw [hC x y]
      refine MetricGluing.le_familyEDist
        (d := fun x y => ENNReal.ofReal (angDist (Φ.symm x) (Φ.symm y)))
        (fun _ => by simp) (fun _ _ => by rw [angDist_comm]) (fun x y z => ?_) (fun i p q => ?_) x y
      · rw [← ENNReal.ofReal_add (angDist_nonneg _ _) (angDist_nonneg _ _)]
        exact ENNReal.ofReal_le_ofReal (angDist_triangle _ _ _)
      · rw [edist_dist]
        rcases lt_or_ge (dist p q) π with hlt | hle
        · exact (ofReal_angDist_le _ _).trans
            (h2 i.2 p q _ _ (carries_chart p) (carries_chart q)
              (by rw [Real.sqrt_one, one_mul]; exact hlt))
        · exact ENNReal.ofReal_le_ofReal ((angDist_le_pi _ _).trans hle)
    rw [← ENNReal.ofReal_le_ofReal_iff (angDist_nonneg _ _), ofReal_angDist x y]
    exact le_min key (ENNReal.ofReal_le_ofReal (angDist_le_pi _ _))
  · have h3 : edist x y ≤ edist (Φ.symm x) (Φ.symm y) := by
      simpa using h1 (Φ.symm x) (Φ.symm y)
    rw [← ENNReal.ofReal_le_ofReal_iff (angDist_nonneg _ _), ofReal_angDist, ofReal_angDist]
    exact min_le_min_right _ h3

end OneDimensional

/-! ### Two-dimensional polyhedral spaces -/

section TwoDimensional

variable {P : Type*} {T : Type v} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {H : ∀ t, Set (X t × X t)} {A : T → Type w} {κ : ℝ} {C : CellAtlas P D A}

private theorem exists_link_equiv_metricGraph_aux {K : ∀ t, ConeCharts.{u, u} κ (X t)} {x : P}
    {𝓡 : GluingPattern (linkShape D K)} (hL : (C.linkAtlas K x).HasPattern 𝓡)
    (h𝓡 : 𝓡.IsPolyhedral) (hK : ∀ t p, IsSphereLike 2 ((K t).Base p)) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0)
      (Φ : C.Link K x ≃ MetricGraph Γ ℓ), ∀ ξ η, angDist (Φ ξ) (Φ η) = angDist ξ η := by
  let _ : EMetricSpace (C.Link K x) := hL.emetricSpace (C.isGlued_linkAtlas K x)
  choose hc K' hK' using fun i : Σ t, X t => hK i.1 i.2
  exact hL.exists_equiv_metricGraph_angDist h𝓡 (C.isGlued_linkAtlas K x) K'
    (fun i => isOneDimensional_of_isSphereLike (hK' i))
    fun i hi => (h𝓡.shape i hi).isClosed.isCompact

/-- **Links are graphs**: let `P` be a polyhedral space with finitely many isometry types of cells
of dimension at most `2`. Then the link of a point corresponds to a metric graph such that the
distances truncated at `π` are equal. -/
theorem IsPolyhedral.exists_link_equiv_metricGraph (h : C.IsPolyhedral κ H) [Finite T]
    [∀ t, IsModelSpace κ (X t)] (K : ∀ t, ConeCharts.{u, u} κ (X t))
    (hK : ∀ t p, IsSphereLike 2 ((K t).Base p)) (x : P) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0)
      (Φ : C.Link K x ≃ MetricGraph Γ ℓ), ∀ ξ η, angDist (Φ ξ) (Φ η) = angDist ξ η := by
  obtain ⟨𝓡, -, h𝓡, hP⟩ := h.exists_hasPattern
  obtain ⟨t, a, p, hx⟩ := C.exists_eq_carries x
  exact exists_link_equiv_metricGraph_aux (hP.linkAtlas h𝓡 hx) (h𝓡.linkPattern K p) hK

/-- **Links are graphs** at a point of a two-dimensional polyhedral space that belongs to only
finitely many cells. -/
theorem IsPolyhedral.exists_link_equiv_metricGraph_of_finite (h : C.IsPolyhedral κ H)
    (K : ∀ t, ConeCharts.{u, u} κ (X t)) (hK : ∀ t p, IsSphereLike 2 ((K t).Base p)) {x : P}
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0)
      (Φ : C.Link K x ≃ MetricGraph Γ ℓ), ∀ ξ η, angDist (Φ ξ) (Φ η) = angDist ξ η := by
  obtain ⟨𝓡, h𝓡, hL⟩ := h.exists_hasPattern_linkAtlas K hx
  exact exists_link_equiv_metricGraph_aux hL h𝓡 hK

private theorem exists_ballEquiv_metricGraph_aux [EMetricSpace P] (hC : C.IsGlued)
    {K : ∀ t, ConeCharts.{u, u} κ (X t)} {x : P} {ρ : ℝ} (hρ : C.IsConeRadius K x ρ)
    (h : ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0)
      (Φ : C.Link K x ≃ MetricGraph Γ ℓ), ∀ ξ η, angDist (Φ ξ) (Φ η) = angDist ξ η) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0), ∃ R > 0, ∀ r ≤ R,
      Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
        Metric.ball (KCone.apex : KCone κ (MetricGraph Γ ℓ)) r) := by
  obtain ⟨V, E, Γ, ℓ, Φ, hΦ⟩ := h
  exact ⟨V, E, Γ, ℓ, ρ / 3, by linarith [hρ.pos], fun r hr => ⟨(hρ.ballEquiv hC hr).trans
    (ballIsometryEquiv (KCone.congr κ Φ hΦ) (KCone.congr_apex Φ hΦ) r)⟩⟩

/-- **Small balls in two-dimensional polyhedral spaces are balls in cones over graphs** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 3.6.20): for a polyhedral
space of curvature `κ` with finitely many isometry types of cells of dimension at most `2` and a
point `x` there is a metric graph such that all sufficiently small balls around `x` are isometric to
the balls of the same radius around the apex of the cone of curvature `κ` over the graph. -/
theorem IsPolyhedral.exists_ballEquiv_metricGraph [EMetricSpace P] (h : C.IsPolyhedral κ H)
    (hC : C.IsGlued) [Finite T] [∀ t, IsModelSpace κ (X t)] (K : ∀ t, ConeCharts.{u, u} κ (X t))
    (hK : ∀ t p, IsSphereLike 2 ((K t).Base p)) (x : P) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0), ∃ R > 0, ∀ r ≤ R,
      Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
        Metric.ball (KCone.apex : KCone κ (MetricGraph Γ ℓ)) r) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius K x
  exact exists_ballEquiv_metricGraph_aux hC hρ (h.exists_link_equiv_metricGraph K hK x)

/-- **Small balls are balls in cones over graphs** at a point of a two-dimensional polyhedral space
that belongs to only finitely many cells, for any number of isometry types. -/
theorem IsPolyhedral.exists_ballEquiv_metricGraph_of_finite [EMetricSpace P]
    (h : C.IsPolyhedral κ H) (hC : C.IsGlued) (K : ∀ t, ConeCharts.{u, u} κ (X t))
    (hK : ∀ t p, IsSphereLike 2 ((K t).Base p)) {x : P}
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    ∃ (V E : Type (max u v w)) (Γ : Multigraph V E) (ℓ : E → ℝ≥0), ∃ R > 0, ∀ r ≤ R,
      Nonempty (Metric.eball x (ENNReal.ofReal r) ≃ᵢ
        Metric.ball (KCone.apex : KCone κ (MetricGraph Γ ℓ)) r) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius_of_finite K (by simpa only [mem_range_chart_iff] using hx)
  exact exists_ballEquiv_metricGraph_aux hC hρ (h.exists_link_equiv_metricGraph_of_finite K hK hx)

end TwoDimensional

/-! ### Points in one cell -/

section OneCell

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {κ : ℝ} {C : CellAtlas P D A} {K : ∀ t, ConeCharts κ (X t)} {t : T} {a : A t}
  {p : X t} {x : P}

/-- The link of a point that belongs to one cell only is isometric to the set of the directions in
this cell with the metric of the angles. -/
noncomputable def linkEquivShape (hx : C.Carries a p x)
    (h : ∀ (b : Σ t, A t) (q : X b.1), C.Carries b.2 q x → b = ⟨t, a⟩) :
    linkShape D K ⟨t, p⟩ ≃ᵢ C.Link K x := by
  let i : Σ t, X t := ⟨t, p⟩
  let c : C.LinkCell x i := ⟨a, hx⟩
  have hcell : ∀ (j : Σ t, X t) (b : C.LinkCell x j) (w : LinkBase K j) (ξ : C.Link K x),
      (C.linkAtlas K x).Carries b w ξ → ∃ v, (C.linkAtlas K x).Carries c v ξ := by
    rintro ⟨s, q⟩ ⟨b, hb⟩ w ξ hw
    obtain ⟨rfl, hb'⟩ := Sigma.mk.inj (h ⟨s, b⟩ q hb)
    obtain rfl := eq_of_heq hb'
    obtain rfl := hb.unique hx
    exact ⟨w, hw⟩
  refine ⟨.ofBijective ((C.linkAtlas K x).chart c) ⟨(C.linkAtlas K x).chart_injective c, ?_⟩, ?_⟩
  · intro ξ
    obtain ⟨j, b, w, hw⟩ := (C.linkAtlas K x).exists_eq_carries ξ
    obtain ⟨v, hv, h⟩ := hcell j b w ξ hw
    exact ⟨⟨v, hv⟩, h⟩
  · intro v w
    refine le_antisymm ?_ ?_
    · have h1 := (C.isGlued_linkAtlas K x).lipschitzWith_chart c v w
      rw [ENNReal.coe_one, one_mul] at h1
      exact h1
    · -- each string has at least the length of the segment in the cell
      refine le_of_forall_gt fun ρ hρ => ?_
      obtain ⟨n, L, hj, hL⟩ := (C.isGlued_linkAtlas K x).edist_lt_iff.1 hρ
      refine lt_of_le_of_lt ?_ hL
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have key : ∀ (n : ℕ) (v w : LinkBase K i) (ξ η : C.Link K x) (L : ℝ),
          (C.linkAtlas K x).Carries c v ξ → (C.linkAtlas K x).Carries c w η →
            (C.linkAtlas K x).Joined n ξ η L → dist v w ≤ L := by
        intro n
        induction n with
        | zero =>
          rintro v w ξ _ L hv hw ⟨rfl, hL⟩
          rwa [hv.unique hw, dist_self]
        | succ n ih =>
          rintro v w ξ η L hv hw ⟨j, b, u, u', ζ, hu, hu', hj⟩
          obtain ⟨v', hv'⟩ := hcell j b u' ζ hu'
          have h1 := ih v' w ζ η _ hv' hw hj
          have h2 := hv.dist_eq hu hv' hu'
          linarith [dist_triangle v v' w]
      exact key n v w _ _ L (carries_chart v) (carries_chart w) hj

/-- At an interior point of a shape all directions belong to the shape. -/
theorem linkShape_eq_univ (h : D t ∈ 𝓝 p) : linkShape D K ⟨t, p⟩ = univ :=
  eq_univ_of_forall fun v => ((K t).tendsto_exp v).eventually h

end OneCell

end CellAtlas

end TopComb.PolyhedralSpaces
