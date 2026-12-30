module

public import TopComb.GraphDiagrams.Product
public import TopComb.GraphDiagrams.Intervals

/-!
# A finite exceptional set for a distance function

Endpoint and crossing heights of affine functions on each edge, together
with the vertex heights, suffice to trivialize every regular band in the
length-metric realization.
-/

@[expose] public section

noncomputable section

open Set TopComb.MetricGraphs

universe u

namespace TopComb.GraphDiagrams.Network

attribute [local instance] finiteV finiteE

variable (G : Network.{u}) (u : G.Space)

/-- Affine functions describing the distance on edge `e`. -/
def forms (e : G.E) := (edge_lines G.connected (ℓ := G.length) u e).choose

theorem appears (e : G.E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (G.length e)) :
    ∃ m ∈ G.forms u e, m.eval t = dist (G.edge e t) u :=
  (edge_lines G.connected (ℓ := G.length) u e).choose_spec t ht

/-- A finite set containing the critical values. -/
def exceptional : Set ℝ :=
  range (fun v => dist (G.vertex v) u) ∪
    ⋃ e, Line.cuts (G.forms u e) (G.length e)

theorem exceptional_finite : (G.exceptional u).Finite :=
  (finite_range _).union (finite_iUnion (fun _ => Line.cuts_finite _ _))

/-- On a regular interval keep precisely the branches that are realized
somewhere on the interval. -/
def sheets (I : Set ℝ) : Set (Σ e, ↥(G.forms u e)) :=
  {p | ∃ r ∈ I, p.2.val.atHeight r ∈ Icc 0 (G.length p.1 : ℝ) ∧
    dist (G.edge p.1 (p.2.val.atHeight r)) u = r}

variable {I : Set ℝ} (hI : IsPreconnected I) (hc : Disjoint I (G.exceptional u))

include hc in
theorem away (e : G.E) (r : ℝ) (hr : r ∈ I) :
    r ∉ Line.cuts (G.forms u e) (G.length e) :=
  fun hm => disjoint_left.mp hc hr (.inr (mem_iUnion.mpr ⟨e,hm⟩))

include hI hc in
theorem all_interior (p : G.sheets u I) (t : ℝ) (ht : t ∈ I) :
    p.val.2.val.atHeight t ∈ Ioo 0 (G.length p.val.1 : ℝ) := by
  obtain ⟨_,hr,hp,_⟩ := p.property
  exact Line.stays hI (G.away u hc _) p.val.2.property hr hp ht

include hI hc in
theorem all_levels (p : G.sheets u I) (t : ℝ) (ht : t ∈ I) :
    dist (G.edge p.val.1 (p.val.2.val.atHeight t)) u = t := by
  obtain ⟨_,hr,hp,he⟩ := p.property
  have h : Continuous (G.edge p.val.1) := MetricGraph.continuous_point _
  exact Line.continues hI (G.away u hc _) (h.dist continuous_const) (G.appears u _)
    p.val.2.property hr hp he ht

include hI hc in
theorem same_sheet (p q : G.sheets u I) (t : ℝ) (ht : t ∈ I)
    (he : G.edge p.val.1 (p.val.2.val.atHeight t) = G.edge q.val.1 (q.val.2.val.atHeight t)) :
    p = q := by
  have hi := G.all_interior u hI hc p t ht
  have hj := G.all_interior u hI hc q t ht
  obtain ⟨⟨e,m⟩,hp⟩ := p
  obtain ⟨⟨e',m'⟩,hq⟩ := q
  change G.edge e (m.val.atHeight t) = G.edge e' (m'.val.atHeight t) at he
  obtain ⟨h₁,h₂⟩ := (MetricGraph.point_eq_point_iff (Γ := G.graph) (ℓ := G.length) hi hj).mp he
  change e = e' at h₁
  subst e'
  have heq : m = m' := Subtype.ext (Line.separated (G.away u hc e t ht) m.2 m'.2 h₂)
  subst m'
  rfl

include hc in
theorem covered (x : G.Space) (hx : dist x u ∈ I) :
    ∃ p : G.sheets u I, G.edge p.val.1 (p.val.2.val.atHeight (dist x u)) = x := by
  have hm := G.cover ▸ mem_univ x
  rcases hm with ⟨v,rfl⟩ | h
  · exact (disjoint_left.mp hc hx (.inl ⟨v,rfl⟩)).elim
  obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp h
  obtain ⟨m,hm,he⟩ := G.appears u e t ht
  have hq : m.atHeight (dist (G.edge e t) u) = t := by rw [← he,Line.atHeight_eval]
  have hs : (⟨e,⟨m,hm⟩⟩ : Σ e, ↥(G.forms u e)) ∈ G.sheets u I :=
    ⟨_,hx,hq.symm ▸ ht,by simp only [hq]⟩
  exact ⟨⟨_,hs⟩,congrArg (G.edge e) hq⟩

/-- Branches of the distance function above a regular band. -/
def regular (hI : IsPreconnected I) (hc : Disjoint I (G.exceptional u)) :
    Branches (fun x => dist x u) I where
  Tag := G.sheets u I
  finite := (Set.toFinite _).to_subtype
  curve p t := G.edge p.val.1 (p.val.2.val.atHeight t)
  continuous p := (show Continuous (G.edge p.val.1) from MetricGraph.continuous_point _).comp
    p.val.2.val.continuous_atHeight
  right := G.all_levels u hI hc
  unique := G.same_sheet u hI hc
  cover := G.covered u hc

end TopComb.GraphDiagrams.Network
