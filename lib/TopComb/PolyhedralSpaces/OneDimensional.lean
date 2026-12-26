module

public import TopComb.MetricGraphs.Basic
public import TopComb.PolyhedralSpaces.Arcs

/-!
# One-dimensional polyhedral spaces are metric graphs

Let a space be glued from compact polyhedral subsets of one-dimensional spaces with polar
coordinates, for instance from segments, or from arcs of circles as in the link of a point of a
two-dimensional polyhedral space. If the gluing pattern is finite and polyhedral, then the space is
a metric graph: there are a multigraph `Γ` with lengths `ℓ` and a bijection to `MetricGraph Γ ℓ`
that preserves distances up to the bound `π / √κ`.

* `CellAtlas.IsVertexSet`: a set `V` of points that divides every cell and every intersection of two
  cells into finitely many segments.
* `CellAtlas.HasPattern.exists_isVertexSet`.
* `CellAtlas.exists_equiv_metricGraph`: the metric graph with the vertices `V`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.2.2, 3.6.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones TopComb.MetricGraphs
open scoped Topology ENNReal NNReal

namespace TopComb.PolyhedralSpaces.CellAtlas

universe v

variable {P : Type v} {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas P D A} {κ : ℝ} {V : Set P} {s t : T} {a : A s} {b : A t}
  {x y z : P}

variable (C V) in
/-- The positions of the points of `V` in the cell `a`. -/
def trace (a : A s) : Set (X s) := {p | ∃ x ∈ V, C.Carries a p x}

theorem Carries.mem_trace_iff {p : X s} (h : C.Carries a p x) : p ∈ C.trace V a ↔ x ∈ V :=
  ⟨fun ⟨_, hy, h'⟩ => h.eq h' ▸ hy, fun hx => ⟨x, hx, h⟩⟩

variable (C κ V) in
/-- The points of `V` divide every intersection of two cells, in particular every cell, into
segments that are shorter than `π / √κ`, and every cell contains only finitely many of them. -/
structure IsVertexSet : Prop where
  finite_trace : ∀ ⦃s⦄ (a : A s), (C.trace V a).Finite
  exists_between : ∀ ⦃s t⦄ (a : A s) (b : A t), ∀ w ∈ C.overlap a b,
    ∃ p ∈ C.trace V a, p ∈ C.overlap a b ∧ ∃ q ∈ C.trace V a, q ∈ C.overlap a b ∧
      √κ * dist p q < π ∧ dist p w + dist w q = dist p q

/-- A space with a finite polyhedral pattern of compact one-dimensional shapes has a set of
vertices. -/
theorem HasPattern.exists_isVertexSet {𝓡 : GluingPattern D} (h : C.HasPattern 𝓡)
    (h𝓡 : 𝓡.IsPolyhedral) (K : ∀ t, ConeCharts κ (X t)) (hK : ∀ t, (K t).IsOneDimensional)
    (hD : ∀ t ∈ 𝓡.types, IsCompact (D t)) : ∃ V : Set P, C.IsVertexSet κ V := by
  have h1 : ∀ i j, i ∈ 𝓡.types → ∀ R ∈ 𝓡.rel i j, ∃ N ⊆ Prod.fst '' R, N.Finite ∧
      ∀ w ∈ Prod.fst '' R, ∃ p ∈ N, ∃ q ∈ N, √κ * dist p q < π ∧
        dist p w + dist w q = dist p q := by
    intro i j hi R hR
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, finite_empty, by simp⟩
    refine (hK i).exists_finite_net (h𝓡.fst hR hne)
      ((hD i hi).of_isClosed_subset (𝓡.isClosed_fst hR) ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (𝓡.subset_prod hR hz).1
  choose! N hNR hN hN' using h1
  let M (i : T) : Set (X i) := ⋃ j ∈ 𝓡.types, ⋃ R ∈ 𝓡.rel i j, N i j R
  have hM : ∀ i ∈ 𝓡.types, (M i).Finite := fun i hi =>
    𝓡.finite_types.biUnion fun j _ => (𝓡.finite_rel i j).biUnion fun R hR => hN i j hi R hR
  refine ⟨{x | ∃ (i : T) (a : A i) (p : X i), C.Carries a p x ∧ p ∈ M i}, ?_, ?_⟩
  · intro s a
    refine Set.Finite.subset (𝓡.finite_types.biUnion fun j hj => (𝓡.finite_rel s j).biUnion
      (t := fun R => {v | ∃ w ∈ M j, (v, w) ∈ R}) fun R hR => ?_) ?_
    · refine Set.Finite.subset ((hM j hj).biUnion (t := fun w => {v | (v, w) ∈ R}) fun w _ => ?_)
        fun v ⟨w, hw, hv⟩ => mem_biUnion hw hv
      refine Set.Subsingleton.finite fun v hv v' hv' => dist_eq_zero.1 ?_
      rw [𝓡.dist_eq hR hv hv', dist_self]
    · rintro p ⟨x, ⟨j, b, q, hq, hqM⟩, hp⟩
      exact mem_biUnion (h.mem_types b) (mem_biUnion (h.trans_mem a b) ⟨q, hqM, hp.mem_trans hq⟩)
  · intro s t a b w hw
    have hs := h.mem_types a
    have hR := h.trans_mem a b
    rw [← fst_image_trans] at hw ⊢
    obtain ⟨p, hp, q, hq, h1⟩ := hN' s t hs _ hR w hw
    have key {p : X s} (hp : p ∈ N s t (C.trans a b)) :
        p ∈ C.trace {x | ∃ (i : T) (a : A i) (p : X i), C.Carries a p x ∧ p ∈ M i} a := by
      obtain ⟨⟨p, q⟩, ⟨x, hx, -⟩, rfl⟩ := hNR s t hs _ hR hp
      exact ⟨x, ⟨s, a, p, hx, mem_biUnion (h.mem_types b) (mem_biUnion hR hp)⟩, hx⟩
    exact ⟨p, key hp, hNR s t hs _ hR hp, q, key hq, hNR s t hs _ hR hq, h1⟩

section Segments

variable {K : ∀ t, ConeCharts κ (X t)} (hV : C.IsVertexSet κ V)
  (hO : ∀ ⦃s t⦄ (a : A s) (b : A t), (C.overlap a b).Nonempty → IsPolyhedralSet (C.overlap a b))

include hO in
/-- A segment between two points of a cell `a` that belong to a cell `b` lies in `b`. -/
theorem exists_carries_of_between (K : ∀ t, ConeCharts κ (X t)) {p q m : X s} {p' q' : X t}
    (hp : C.Carries a p x) (hp' : C.Carries b p' x) (hq : C.Carries a q y)
    (hq' : C.Carries b q' y) (hpq : √κ * dist p q < π) (hm : dist p m + dist m q = dist p q) :
    ∃ z m', C.Carries a m z ∧ C.Carries b m' z ∧ dist p' m' = dist p m ∧
      dist m' q' = dist m q := by
  have hpO : p ∈ C.overlap a b := ⟨x, hp, p', hp'⟩
  obtain ⟨z, hz, m', hm'⟩ :=
    (K s).mem_of_between (hO a b ⟨p, hpO⟩) hpO ⟨y, hq, q', hq'⟩ hpq hm
  exact ⟨z, m', hz, hm', hp'.dist_eq hp hm' hz, hm'.dist_eq hz hq' hq⟩

include hO in
/-- Being neighbours does not depend on the cell. -/
theorem isAdjacent_trace (K : ∀ t, ConeCharts κ (X t)) {p q : X s} {p' q' : X t}
    (hp : C.Carries a p x) (hp' : C.Carries b p' x) (hq : C.Carries a q y)
    (hq' : C.Carries b q' y) (h : IsAdjacent κ (C.trace V a) p q) :
    IsAdjacent κ (C.trace V b) p' q' := by
  have hd : dist p' q' = dist p q := hp'.dist_eq hp hq' hq
  refine ⟨hp'.mem_trace_iff.2 (hp.mem_trace_iff.1 h.left_mem),
    hq'.mem_trace_iff.2 (hq.mem_trace_iff.1 h.right_mem), fun he => h.ne ?_, hd ▸ h.lt, ?_⟩
  · rw [← dist_eq_zero, ← hd, he, dist_self]
  · rintro m' ⟨z, hz, hm'⟩ h1
    obtain ⟨z', m, hm'z, hm, h2, h3⟩ :=
      exists_carries_of_between hO K hp' hp hq' hq (hd ▸ h.lt) h1
    obtain rfl := hm'.eq hm'z
    rcases h.eq_or_eq m ⟨z, hz, hm⟩ (by linarith) with rfl | rfl
    · exact .inl (hm'.unique (hm.eq hp ▸ hp'))
    · exact .inr (hm'.unique (hm.eq hq ▸ hq'))

include hV hO in
/-- If a cell `b` contains a point strictly between two neighbours in the cell `a`, then it contains
the neighbours. -/
theorem exists_carries_of_isAdjacent (hK : ∀ t, (K t).IsOneDimensional) {p q w : X s} {w' : X t}
    (hp : C.Carries a p x) (hq : C.Carries a q y) (h : IsAdjacent κ (C.trace V a) p q)
    (hw : dist p w + dist w q = dist p q) (hwp : w ≠ p) (hwq : w ≠ q) (hwz : C.Carries a w z)
    (hwz' : C.Carries b w' z) : (∃ p', C.Carries b p' x) ∧ ∃ q', C.Carries b q' y := by
  have hwO : w ∈ C.overlap a b := ⟨z, hwz, w', hwz'⟩
  obtain ⟨n, hn, hnO, n', hn', hnO', h1, h2⟩ := hV.exists_between a b w hwO
  obtain ⟨⟨x', hx', p', hp'⟩, y', hy', q', hq'⟩ :=
    (hK s).mem_and_mem h hw hwp hwq (hO a b ⟨w, hwO⟩) hwO hn hn' hnO hnO' h1 h2
  exact ⟨⟨p', hx'.eq hp ▸ hp'⟩, q', hy'.eq hq ▸ hq'⟩

include hV hO in
/-- **One-dimensional glued spaces are metric graphs**: a space that is glued from polyhedral
subsets of one-dimensional spaces with polar coordinates of curvature `κ`, with a set of vertices
`V`, is mapped bijectively onto a metric graph such that distances are not decreased and distances
less than `π / √κ` in the cells are not increased. -/
theorem exists_equiv_metricGraph [EMetricSpace P] (hC : C.IsGlued)
    (hK : ∀ t, (K t).IsOneDimensional) :
    ∃ (E : Type v) (Γ : Multigraph V E) (ℓ : E → ℝ≥0) (Φ : MetricGraph Γ ℓ ≃ P),
      (∀ v, Φ (.vertex Γ ℓ v) = v) ∧ LipschitzWith 1 Φ ∧
      ∀ ⦃t⦄ (b : A t) (p q : X t) (x y : P), C.Carries b p x → C.Carries b q y →
        √κ * dist p q < π → edist (Φ.symm x) (Φ.symm y) ≤ ENNReal.ofReal (dist p q) := by
  classical
  -- an edge is a pair of neighbours, in the order of a well-ordering
  let E : Type v := {e : P × P // WellOrderingRel e.1 e.2 ∧ ∃ (t : T) (a : A t) (p q : X t),
    C.Carries a p e.1 ∧ C.Carries a q e.2 ∧ IsAdjacent κ (C.trace V a) p q}
  choose ty a p q hp hq hadj using fun e : E => e.2.2
  have hord (e : E) : WellOrderingRel e.1.1 e.1.2 := e.2.1
  -- the points of the edges
  have hpt : ∀ (e : E) (r : ℝ), ∃ (z : P) (m : X (ty e)), r ∈ Icc 0 (dist (p e) (q e)) →
      C.Carries (a e) m z ∧ dist (p e) m = r ∧ dist m (q e) = dist (p e) (q e) - r := by
    intro e r
    by_cases hr : r ∈ Icc 0 (dist (p e) (q e))
    swap
    · exact ⟨e.1.1, p e, fun h => absurd h hr⟩
    obtain ⟨m, h1, h2⟩ := (K (ty e)).exists_between (hadj e).lt hr
    obtain ⟨z, -, hz, -⟩ := exists_carries_of_between hO K (hp e) (hp e) (hq e) (hq e) (hadj e).lt
      (m := m) (by linarith)
    exact ⟨z, m, fun _ => ⟨hz, h1, h2⟩⟩
  choose g m hgm using hpt
  have hg (e : E) (r : ℝ) (hr : r ∈ Icc 0 (dist (p e) (q e))) := (hgm e r hr).1
  have hm1 (e : E) (r : ℝ) (hr : r ∈ Icc 0 (dist (p e) (q e))) := (hgm e r hr).2.1
  have hm2 (e : E) (r : ℝ) (hr : r ∈ Icc 0 (dist (p e) (q e))) := (hgm e r hr).2.2
  let ℓ (e : E) : ℝ≥0 := nndist (p e) (q e)
  have hℓ (e : E) : (ℓ e : ℝ) = dist (p e) (q e) := rfl
  have hmem (e : E) : (0 : ℝ) ∈ Icc 0 (dist (p e) (q e)) ∧
      dist (p e) (q e) ∈ Icc 0 (dist (p e) (q e)) := ⟨⟨le_rfl, dist_nonneg⟩, dist_nonneg, le_rfl⟩
  let Γ : Multigraph V E :=
    { ends := fun e b => if b then ⟨e.1.2, (hq e).mem_trace_iff.1 (hadj e).right_mem⟩
        else ⟨e.1.1, (hp e).mem_trace_iff.1 (hadj e).left_mem⟩ }
  -- the position of a point of an edge in an arbitrary cell
  have hG : ∀ (e : E) {t : T} (b : A t) (p' q' w : X t) (z : P), C.Carries b p' e.1.1 →
      C.Carries b q' e.1.2 → C.Carries b w z → dist p' w + dist w q' = dist p' q' →
        dist p' w ∈ Icc 0 (ℓ e : ℝ) ∧ g e (dist p' w) = z := by
    intro e t b p' q' w z hp' hq' hw h1
    have hd : dist p' q' = dist (p e) (q e) := hp'.dist_eq (hp e) hq' (hq e)
    obtain ⟨z', w', hwz', hw', h2, h3⟩ := exists_carries_of_between hO K hp' (hp e) hq' (hq e)
      (hd ▸ (hadj e).lt) h1
    obtain rfl := hw.eq hwz'
    have hr : dist p' w ∈ Icc 0 (dist (p e) (q e)) :=
      ⟨dist_nonneg, by linarith [dist_nonneg (x := w) (y := q')]⟩
    refine ⟨hr, (hg e _ hr).eq ?_⟩
    have h4 := (K (ty e)).eq_of_between (q := w') (q' := m e (dist p' w)) (hadj e).lt
      (by linarith) (by rw [hm1 e _ hr, h2]) (by rw [hm2 e _ hr]; linarith)
    exact h4 ▸ hw'
  have hgl : ∀ e, LipschitzOnWith 1 (g e) (Icc 0 (ℓ e : ℝ)) := by
    intro e r hr r' hr'
    rw [ENNReal.coe_one, one_mul, edist_dist r r']
    refine (hC.edist_le_dist (hg e r hr) (hg e r' hr')).trans_eq (congrArg _ ?_)
    have h1 := hm1 e r hr
    have h2 := hm2 e r hr
    have h1' := hm1 e r' hr'
    have h2' := hm2 e r' hr'
    rw [Real.dist_eq]
    rcases le_total r r' with hle | hle
    · rw [(K (ty e)).dist_eq_sub_of_between (hadj e).lt (by linarith) (by linarith) (by linarith),
        h1, h1', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    · rw [dist_comm, (K (ty e)).dist_eq_sub_of_between (hadj e).lt (by linarith) (by linarith)
        (by linarith), h1, h1', abs_of_nonneg (sub_nonneg.2 hle)]
  have hg0 (e : E) : g e 0 = e.1.1 := by
    have := (hG e (a e) (p e) (q e) (p e) _ (hp e) (hq e) (hp e) (by simp)).2
    rwa [dist_self] at this
  have hg1 (e : E) : g e (ℓ e) = e.1.2 :=
    (hG e (a e) (p e) (q e) (q e) _ (hp e) (hq e) (hq e) (by simp)).2
  let Φ : MetricGraph Γ ℓ → P := MetricGraph.lift Γ ℓ (fun v => (v : P)) g hgl hg0 hg1
  have hΦv (v : V) : Φ (.vertex Γ ℓ v) = v := MetricGraph.lift_vertex ..
  have hΦe (e : E) {r : ℝ} (hr : r ∈ Icc 0 (ℓ e : ℝ)) : Φ (.point Γ ℓ e r) = g e r :=
    MetricGraph.lift_point e hr
  have hΦl : LipschitzWith 1 Φ :=
    MetricGraph.lipschitzWith_lift (hg := hgl) (h0 := hg0) (h1 := hg1)
  -- interior points
  have hstrict (e : E) {r : ℝ} (hr : r ∈ Ioo 0 (ℓ e : ℝ)) :
      dist (p e) (m e r) + dist (m e r) (q e) = dist (p e) (q e) ∧ m e r ≠ p e ∧ m e r ≠ q e := by
    have hr' := Ioo_subset_Icc_self hr
    have h1 := hm1 e r hr'
    have h2 := hm2 e r hr'
    refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
    · rw [h, dist_self] at h1
      exact hr.1.ne h1
    · rw [h, dist_self] at h2
      linarith [hr.2, hℓ e]
  have hintV (e : E) {r : ℝ} (hr : r ∈ Ioo 0 (ℓ e : ℝ)) : g e r ∉ V := fun h => by
    obtain ⟨h1, h2, h3⟩ := hstrict e hr
    exact (hadj e).notMem h1 h2 h3 ((hg e r (Ioo_subset_Icc_self hr)).mem_trace_iff.2 h)
  have hint (e e' : E) {r r' : ℝ} (hr : r ∈ Ioo 0 (ℓ e : ℝ)) (hr' : r' ∈ Ioo 0 (ℓ e' : ℝ))
      (h : g e r = g e' r') : e = e' ∧ r = r' := by
    obtain ⟨h1, h2, h3⟩ := hstrict e hr
    obtain ⟨h1', h2', h3'⟩ := hstrict e' hr'
    have hz := hg e r (Ioo_subset_Icc_self hr)
    have hz' := hg e' r' (Ioo_subset_Icc_self hr')
    rw [← h] at hz'
    obtain ⟨⟨p', hp'⟩, q', hq'⟩ :=
      exists_carries_of_isAdjacent hV hO hK (hp e) (hq e) (hadj e) h1 h2 h3 hz hz'
    have hadj' := isAdjacent_trace hO K (hp e) hp' (hq e) hq' (hadj e)
    have e1 : dist p' (m e' r') = r :=
      (hp'.dist_eq (hp e) hz' hz).trans (hm1 e r (Ioo_subset_Icc_self hr))
    have e2 : dist p' (m e' r') + dist (m e' r') q' = dist p' q' := by
      rw [hp'.dist_eq (hp e) hz' hz, hz'.dist_eq hz hq' (hq e), hp'.dist_eq (hp e) hq' (hq e), h1]
    have h4 : m e' r' ≠ p' := fun he => by
      rw [he, dist_self] at e1
      exact hr.1.ne e1
    have h5 : m e' r' ≠ q' := fun he => by
      have := hz'.dist_eq hz hq' (hq e)
      rw [he, dist_self, eq_comm, dist_eq_zero] at this
      exact h3 this
    rcases (hK _).eq_and_eq_or hadj' e2 h4 h5 (hadj e') h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Subtype.ext (Prod.ext (hp'.eq (hp e')) (hq'.eq (hq e'))), ?_⟩
      rw [← e1, hm1 e' r' (Ioo_subset_Icc_self hr')]
    · have h6 := hord e'
      rw [(hp e').eq hq', (hq e').eq hp'] at h6
      exact absurd h6 (asymm (hord e))
  have hinj : Function.Injective Φ := by
    intro x y hxy
    rcases x.eq_vertex_or_eq_point with ⟨v, rfl⟩ | ⟨e, r, hr, rfl⟩ <;>
      rcases y.eq_vertex_or_eq_point with ⟨v', rfl⟩ | ⟨e', r', hr', rfl⟩
    · rw [hΦv, hΦv] at hxy
      rw [Subtype.ext hxy]
    · rw [hΦv, hΦe e' (Ioo_subset_Icc_self hr')] at hxy
      exact absurd (hxy ▸ v.2) (hintV e' hr')
    · rw [hΦv, hΦe e (Ioo_subset_Icc_self hr)] at hxy
      exact absurd (hxy ▸ v'.2) (hintV e hr)
    · rw [hΦe e (Ioo_subset_Icc_self hr), hΦe e' (Ioo_subset_Icc_self hr')] at hxy
      obtain ⟨rfl, rfl⟩ := hint e e' hr hr' hxy
      rfl
  -- neighbours are the ends of an edge
  have hedge : ∀ {t : T} (b : A t) (p' q' : X t) (x y : P), C.Carries b p' x → C.Carries b q' y →
      IsAdjacent κ (C.trace V b) p' q' → (∃ e : E, e.1 = (x, y)) ∨ ∃ e : E, e.1 = (y, x) := by
    intro t b p' q' x y hx hy h
    rcases trichotomous_of WellOrderingRel x y with hlt | rfl | hlt
    · exact .inl ⟨⟨(x, y), hlt, t, b, p', q', hx, hy, h⟩, rfl⟩
    · exact absurd (hx.unique hy) h.ne
    · exact .inr ⟨⟨(y, x), hlt, t, b, q', p', hy, hx, h.symm⟩, rfl⟩
  -- the positions of points between two neighbours
  have hseg : ∀ {t : T} (b : A t) (p' q' : X t), IsAdjacent κ (C.trace V b) p' q' →
      ∃ e : E, ∀ u v : X t, dist p' u + dist u q' = dist p' q' →
        dist p' v + dist v q' = dist p' q' → ∀ x y, C.Carries b u x → C.Carries b v y →
          ∃ r ∈ Icc 0 (ℓ e : ℝ), ∃ r' ∈ Icc 0 (ℓ e : ℝ), g e r = x ∧ g e r' = y ∧
            |r - r'| = dist u v := by
    intro t b p' q' h
    have key {p' q' : X t} (h : IsAdjacent κ (C.trace V b) p' q') (e : E)
        (hp' : C.Carries b p' e.1.1) (hq' : C.Carries b q' e.1.2) (u v : X t)
        (hu : dist p' u + dist u q' = dist p' q') (hv : dist p' v + dist v q' = dist p' q')
        (x y : P) (hx : C.Carries b u x) (hy : C.Carries b v y) :
        ∃ r ∈ Icc 0 (ℓ e : ℝ), ∃ r' ∈ Icc 0 (ℓ e : ℝ), g e r = x ∧ g e r' = y ∧
          |r - r'| = dist u v := by
      obtain ⟨h1, h2⟩ := hG e b p' q' u x hp' hq' hx hu
      obtain ⟨h1', h2'⟩ := hG e b p' q' v y hp' hq' hy hv
      refine ⟨_, h1, _, h1', h2, h2', ?_⟩
      rcases le_total (dist p' u) (dist p' v) with hle | hle
      · rw [(K t).dist_eq_sub_of_between h.lt hu hv hle, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hle)]
      · rw [dist_comm u v, (K t).dist_eq_sub_of_between h.lt hv hu hle,
          abs_of_nonneg (sub_nonneg.2 hle)]
    obtain ⟨x, -, hx⟩ := h.left_mem
    obtain ⟨y, -, hy⟩ := h.right_mem
    rcases hedge b p' q' x y hx hy h with ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨e, key h e (he ▸ hx) (he ▸ hy)⟩
    · refine ⟨e, fun u v hu hv => key h.symm e (he ▸ hy) (he ▸ hx) u v ?_ ?_⟩
      · rw [dist_comm q' u, dist_comm u p', dist_comm q' p']
        linarith
      · rw [dist_comm q' v, dist_comm v p', dist_comm q' p']
        linarith
  have hnet : ∀ {t : T} (b : A t) (w : X t) (z : P), C.Carries b w z → ∃ p ∈ C.trace V b,
      ∃ q ∈ C.trace V b, √κ * dist p q < π ∧ dist p w + dist w q = dist p q := by
    intro t b w z hw
    obtain ⟨n, hn, -, n', hn', -, h⟩ := hV.exists_between b b w ⟨z, hw, w, hw⟩
    exact ⟨n, hn, n', hn', h⟩
  have hsurj : Function.Surjective Φ := by
    intro z
    by_cases hz : z ∈ V
    · exact ⟨_, hΦv ⟨z, hz⟩⟩
    obtain ⟨t, b, w, hw⟩ := C.exists_eq_carries z
    obtain ⟨p', q', h, h1⟩ := (K t).exists_isAdjacent (hV.finite_trace b)
      (fun h => hz (hw.mem_trace_iff.1 h)) (hnet b w z hw)
    obtain ⟨e, he⟩ := hseg b p' q' h
    obtain ⟨r, hr, -, -, h2, -⟩ := he w w h1 h1 z z hw hw
    exact ⟨_, (hΦe e hr).trans h2⟩
  refine ⟨E, Γ, ℓ, .ofBijective Φ ⟨hinj, hsurj⟩, hΦv, hΦl, ?_⟩
  -- distances in the cells are bounded below by distances in the graph
  let Ψ := (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).symm
  have hΨ (w : MetricGraph Γ ℓ) : Ψ (Φ w) = w := Equiv.ofBijective_symm_apply_apply Φ _ w
  intro t b
  have main : ∀ (n : ℕ) (u v : X t) (x y : P), C.Carries b u x → C.Carries b v y →
      √κ * dist u v < π →
      {k ∈ C.trace V b | dist u k + dist k v = dist u v ∧ k ≠ u ∧ k ≠ v}.ncard = n →
        edist (Ψ x) (Ψ y) ≤ ENNReal.ofReal (dist u v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v x y hx hy huv hn
      have hfin (u v : X t) :
          {k ∈ C.trace V b | dist u k + dist k v = dist u v ∧ k ≠ u ∧ k ≠ v}.Finite :=
        (hV.finite_trace b).subset (sep_subset _ _)
      by_cases hne : u = v
      · subst hne
        rw [hx.eq hy, edist_self]
        exact zero_le
      by_cases hk : ∃ k ∈ C.trace V b, dist u k + dist k v = dist u v ∧ k ≠ u ∧ k ≠ v
      · obtain ⟨k, hkV, hk, hku, hkv⟩ := hk
        obtain ⟨z, hz, hkz⟩ := hkV
        have h1 := dist_nonneg (x := u) (y := k)
        have h2 := dist_nonneg (x := k) (y := v)
        have hlt₁ : {j ∈ C.trace V b | dist u j + dist j k = dist u k ∧ j ≠ u ∧ j ≠ k}.ncard <
            n := by
          rw [← hn]
          refine ncard_lt_ncard ⟨?_, fun h => ?_⟩ (hfin u v)
          · rintro j ⟨hj, hj1, hj2, hj3⟩
            refine ⟨hj, le_antisymm ?_ (dist_triangle _ _ _), hj2, ?_⟩
            · linarith [dist_triangle j k v]
            · rintro rfl
              linarith [dist_pos.2 hkv, dist_comm j k, dist_nonneg (x := j) (y := k)]
          · exact (h (a := k) ⟨⟨z, hz, hkz⟩, hk, hku, hkv⟩).2.2.2 rfl
        have hlt₂ : {j ∈ C.trace V b | dist k j + dist j v = dist k v ∧ j ≠ k ∧ j ≠ v}.ncard <
            n := by
          rw [← hn]
          refine ncard_lt_ncard ⟨?_, fun h => ?_⟩ (hfin u v)
          · rintro j ⟨hj, hj1, hj2, hj3⟩
            refine ⟨hj, le_antisymm ?_ (dist_triangle _ _ _), ?_, hj3⟩
            · linarith [dist_triangle u k j]
            · rintro rfl
              linarith [dist_pos.2 hku, dist_comm j k, dist_nonneg (x := j) (y := k)]
          · exact (h (a := k) ⟨⟨z, hz, hkz⟩, hk, hku, hkv⟩).2.2.1 rfl
        have h3 := ih _ hlt₁ u k x z hx hkz (ConeCharts.sqrt_mul_lt_of_le (by linarith) huv) rfl
        have h4 := ih _ hlt₂ k v z y hkz hy (ConeCharts.sqrt_mul_lt_of_le (by linarith) huv) rfl
        refine (edist_triangle _ (Ψ z) _).trans ((add_le_add h3 h4).trans_eq ?_)
        rw [← ENNReal.ofReal_add h1 h2, hk]
      · push Not at hk
        obtain ⟨p', q', h, h1, h2⟩ := (hK t).exists_isAdjacent_of_forall huv hne
          (fun j hj h => or_iff_not_imp_left.2 (hk j hj h)) (hnet b u x hx) (hnet b v y hy)
          (hV.finite_trace b)
        obtain ⟨e, he⟩ := hseg b p' q' h
        obtain ⟨r, hr, r', hr', rfl, rfl, h3⟩ := he u v h1 h2 x y hx hy
        rw [← hΦe e hr, ← hΦe e hr', hΨ, hΨ, ← h3, ← Real.dist_eq, ← edist_dist]
        exact MetricGraph.edist_point_point_le e r r'
  exact fun p q x y hp hq hpq => main _ p q x y hp hq hpq rfl

end Segments

end TopComb.PolyhedralSpaces.CellAtlas
