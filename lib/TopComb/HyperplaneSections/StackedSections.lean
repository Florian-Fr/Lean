module

public import TopComb.HyperplaneSections.ConnectivityGaps
public import TopComb.HyperplaneSections.FacetStacking

/-!
# Hyperplane sections of polytopes with stacked facets

Let `Q` arise from the polytope `P` of dimension at least three by stacking pyramids onto a set `𝒢`
of facets. The numbers of vertices of the sections of `P` and `Q` by the same hyperplane are
compared.

* `TopComb.HyperplaneSections.crossings P l c`: the vertices on the hyperplane, as pairs `(v, v)`,
  and the edges with ends on different sides, as pairs of vertices.
* `TopComb.HyperplaneSections.crossedFacets 𝒢 l c`: the members of `𝒢` with vertices strictly on
  both sides of the hyperplane.
* `TopComb.HyperplaneSections.IsFacetStacking.ncard_crossings_add_le`: **every crossed facet gives a
  further vertex of the section**.
* `TopComb.HyperplaneSections.IsFacetStacking.crossings_eq`: if the hyperplane separates two
  vertices of `P` and no member of `𝒢` is crossed, then the sections of `P` and `Q` have the same
  vertices.
* `TopComb.HyperplaneSections.IsFacetStacking.exists_of_not_separated`: if the hyperplane does not
  separate two vertices of `P`, then the section of `Q` is a proper face of `Q`, or it has at most
  as many vertices as some member of `𝒢`.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 3.1.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope

namespace TopComb.HyperplaneSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q F : Set E}
  {y : Set E → E} {𝒢 : Set (Set E)} {l : E →ₗ[ℝ] ℝ} {c : ℝ} {v w : E}

/-- The vertices of `P` on the hyperplane `l = c`, as pairs `(v, v)`, and the edges of `P` with ends
on different sides of the hyperplane, as pairs of vertices. -/
def crossings (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ) : Set (E × E) :=
  {p | p.1 ∈ P.extremePoints ℝ ∧ p.2 ∈ P.extremePoints ℝ ∧ IsFace P (segment ℝ p.1 p.2) ∧
    (p.1 = p.2 ∧ l p.1 = c ∨ l p.1 < c ∧ c < l p.2)}

/-- The members of a set of facets with vertices strictly on both sides of the hyperplane. -/
def crossedFacets (𝒢 : Set (Set E)) (l : E →ₗ[ℝ] ℝ) (c : ℝ) : Set (Set E) :=
  {F ∈ 𝒢 | (∃ a ∈ F.extremePoints ℝ, l a < c) ∧ ∃ b ∈ F.extremePoints ℝ, c < l b}

section

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem finite_crossings (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) : (crossings P l c).Finite :=
  (hP.extremePoints_finite.prod hP.extremePoints_finite).subset fun _ hp => ⟨hp.1, hp.2.1⟩

/-- The number of crossings is the number of vertices of the section. -/
theorem ncard_crossings (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    (crossings P l c).ncard = cutNumber (graph P) (fun v => l v) c := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have h1 : crossings P l c = (fun v : P.extremePoints ℝ => ((v : E), (v : E))) '' {v | l v = c} ∪
      Prod.map Subtype.val Subtype.val '' {p : P.extremePoints ℝ × P.extremePoints ℝ |
        (graph P).Adj p.1 p.2 ∧ l p.1 < c ∧ c < l p.2} := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hu, hv, hF, ⟨h1, h2⟩ | h1⟩
      · obtain rfl : u = v := h1
        exact Or.inl ⟨⟨u, hu⟩, h2, rfl⟩
      · refine Or.inr ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨⟨fun h => ?_, hF⟩, h1⟩, rfl⟩
        have h2 : u = v := congrArg Subtype.val h
        subst h2
        exact lt_asymm h1.1 h1.2
    · rintro (⟨w, hw, h⟩ | ⟨p, hp, h⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨w.2, w.2, ?_, Or.inl ⟨rfl, hw⟩⟩
        rw [segment_same]
        exact (isFace_singleton_iff hP).2 w.2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨p.1.2, p.2.2, hp.1.2, Or.inr hp.2⟩
  rw [h1, ncard_union_eq _ (toFinite _) (toFinite _), ncard_image_of_injective _ fun u v h =>
    Subtype.ext (Prod.mk.inj h).1, ncard_image_of_injective _
      (Subtype.val_injective.prodMap Subtype.val_injective), cutNumber]
  rw [disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨p, hp, h⟩
  obtain ⟨h2, h3⟩ := Prod.mk.inj h
  have h4 : l p.1 < l p.2 := hp.2.1.trans hp.2.2
  rw [h2, h3] at h4
  exact lt_irrefl _ h4

theorem ncard_crossings_neg (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    (crossings P (-l) (-c)).ncard = (crossings P l c).ncard := by
  rw [ncard_crossings hP, ncard_crossings hP]
  exact cutNumber_neg (graph P) _ c

/-- A vertex on or below the hyperplane has a neighbor below the hyperplane if there is a further
vertex below it. -/
theorem exists_edge_lt (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) (hvc : l v ≤ c)
    (hw : w ∈ P.extremePoints ℝ) (hwc : l w < c) (hne : w ≠ v) :
    ∃ u ∈ P.extremePoints ℝ, u ≠ v ∧ IsFace P (segment ℝ v u) ∧ l u < c := by
  rcases hvc.eq_or_lt with hvc | hvc
  · obtain ⟨u, hu, huc⟩ := exists_adj_lt_level hP ⟨w, hw.1, hwc⟩ (v := ⟨v, hv⟩) hvc
    exact ⟨u, u.2, fun h => hu.1 (Subtype.ext h.symm), hu.2, huc⟩
  · obtain ⟨p⟩ := (connected_induce_lt hP ⟨w, hw.1, hwc⟩).preconnected ⟨⟨v, hv⟩, hvc⟩
      ⟨⟨w, hw⟩, hwc⟩
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ u _ h _ =>
      have h' : (graph P).Adj ⟨v, hv⟩ u.1 := h
      exact ⟨u.1, u.1.2, fun h1 => h'.1 (Subtype.ext h1.symm), h'.2, u.2⟩

theorem exists_edge_gt (hP : IsPolytope P) (hv : v ∈ P.extremePoints ℝ) (hvc : c ≤ l v)
    (hw : w ∈ P.extremePoints ℝ) (hwc : c < l w) (hne : w ≠ v) :
    ∃ u ∈ P.extremePoints ℝ, u ≠ v ∧ IsFace P (segment ℝ v u) ∧ c < l u := by
  simpa using exists_edge_lt (l := -l) (c := -c) hP hv (by simpa using hvc) hw
    (by simpa using hwc) hne

namespace IsFacetStacking

variable (hP : IsPolytope P) (h : IsFacetStacking P y 𝒢 Q) (hd : 3 ≤ affineDim P)

include hP h hd

omit hd in
private theorem mem_extremePoints_facet (hF : F ∈ 𝒢) (hv : v ∈ Q.extremePoints ℝ) (hvF : v ∈ F) :
    v ∈ F.extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset
    ((h.isFacet hP hF).1.subset.trans (h.subset hP)) ⟨hvF, hv⟩

/-- An apex on or below the hyperplane is joined with a vertex below it, if there is one. -/
private theorem exists_lt_of_apex (hF : F ∈ 𝒢) (hyc : l (y F) ≤ c) (hw : w ∈ Q.extremePoints ℝ)
    (hwc : l w < c) (hne : w ≠ y F) : ∃ u ∈ F.extremePoints ℝ, l u < c := by
  obtain ⟨u, hu, hne, hface, huc⟩ := exists_edge_lt (h.isPolytope hP)
    (h.apex_mem_extremePoints hP (by omega) hF) hyc hw hwc hne
  exact ⟨u, h.mem_extremePoints_facet hP hF hu
    ((h.isFace_segment_apex_iff hP hd hF hu hne).1 hface), huc⟩

private theorem exists_gt_of_apex (hF : F ∈ 𝒢) (hyc : c ≤ l (y F)) (hw : w ∈ Q.extremePoints ℝ)
    (hwc : c < l w) (hne : w ≠ y F) : ∃ u ∈ F.extremePoints ℝ, c < l u := by
  simpa using h.exists_lt_of_apex (l := -l) (c := -c) hP hd hF (by simpa using hyc) hw
    (by simpa using hwc) hne

theorem crossings_subset : crossings P l c ⊆ crossings Q l c := fun _ hp =>
  ⟨h.extremePoints_subset hP (by omega) hp.1, h.extremePoints_subset hP (by omega) hp.2.1,
    (h.isFace_segment_iff hP hd hp.1.1 hp.2.1.1).2 hp.2.2.1, hp.2.2.2⟩

/-- **Every crossed facet gives a further vertex of the section.** -/
theorem ncard_crossings_add_le (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    (crossings P l c).ncard + (crossedFacets 𝒢 l c).ncard ≤ (crossings Q l c).ncard := by
  have hQ := h.isPolytope hP
  -- a crossing at the apex over a crossed facet
  have key : ∀ F ∈ crossedFacets 𝒢 l c, ∃ p ∈ crossings Q l c,
      (p.1 = y F ∧ (p.2 = y F ∨ p.2 ∈ P)) ∨ (p.1 ∈ P ∧ p.2 = y F) := by
    rintro F ⟨hF, ⟨a, ha, hac⟩, b, hb, hbc⟩
    have hy := h.apex_mem_extremePoints hP (by omega) hF
    have hFP := (h.isFacet hP hF).1
    have hsub {v : E} (hv : v ∈ F.extremePoints ℝ) : v ∈ Q.extremePoints ℝ ∧ v ∈ P ∧
        IsFace Q (segment ℝ (y F) v) := by
      have h1 := h.extremePoints_subset hP (by omega) ((mem_extremePoints_face hFP).1 hv).1
      have h2 : v ∈ P := hFP.subset hv.1
      exact ⟨h1, h2, (h.isFace_segment_apex_iff hP hd hF h1 fun h3 =>
        h.apex_notMem hP hF (h3 ▸ h2)).2 hv.1⟩
    rcases lt_trichotomy (l (y F)) c with h1 | h1 | h1
    · exact ⟨(y F, b), ⟨hy, (hsub hb).1, (hsub hb).2.2, Or.inr ⟨h1, hbc⟩⟩,
        Or.inl ⟨rfl, Or.inr (hsub hb).2.1⟩⟩
    · refine ⟨(y F, y F), ⟨hy, hy, ?_, Or.inl ⟨rfl, h1⟩⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      rw [segment_same]
      exact (isFace_singleton_iff hQ).2 hy
    · refine ⟨(a, y F), ⟨(hsub ha).1, hy, ?_, Or.inr ⟨hac, h1⟩⟩, Or.inr ⟨(hsub ha).2.1, rfl⟩⟩
      change IsFace Q (segment ℝ a (y F))
      rw [segment_symm]
      exact (hsub ha).2.2
  choose! k hk hk' using key
  have hinj : InjOn k (crossedFacets 𝒢 l c) := by
    intro F hF G hG hFG
    have h1 := hk' F hF
    have h2 := hk' G hG
    rw [hFG] at h1
    have h3 := h.apex_notMem hP hF.1
    have h4 := h.apex_notMem hP hG.1
    refine h.injOn hP hF.1 hG.1 ?_
    rcases h1 with ⟨h5, -⟩ | ⟨h5, h6⟩ <;> rcases h2 with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · exact h5.symm.trans h7
    · exact absurd (h5 ▸ h7) h3
    · exact absurd (h7 ▸ h5) h4
    · exact h6.symm.trans h8
  have hfin := finite_crossings hQ l c
  rw [← hinj.ncard_image, ← ncard_union_eq ?_
    (hfin.subset (h.crossings_subset hP hd)) (hfin.subset (image_subset_iff.2 hk))]
  · exact ncard_le_ncard (union_subset (h.crossings_subset hP hd) (image_subset_iff.2 hk)) hfin
  · rw [disjoint_left]
    rintro _ hp ⟨F, hF, rfl⟩
    have h3 := h.apex_notMem hP hF.1
    rcases hk' F hF with h1 | h1
    · exact h3 (h1.1 ▸ hp.1.1)
    · exact h3 (h1.2 ▸ hp.2.1.1)

/-- If the hyperplane separates two vertices of `P` and no member of `𝒢` is crossed, then the
sections of `P` and `Q` have the same vertices. -/
theorem crossings_eq (ha : ∃ a ∈ P.extremePoints ℝ, l a < c)
    (hb : ∃ b ∈ P.extremePoints ℝ, c < l b) (hc : crossedFacets 𝒢 l c = ∅) :
    crossings Q l c = crossings P l c := by
  refine Subset.antisymm (fun p hp => ?_) (h.crossings_subset hP hd)
  obtain ⟨a, ha, hac⟩ := ha
  obtain ⟨b, hb, hbc⟩ := hb
  have hsub := h.extremePoints_subset hP (by omega)
  -- the apices do not belong to crossings
  have key {F : Set E} (hF : F ∈ 𝒢) (h1 : l (y F) ≤ c ∨ ∃ u ∈ F.extremePoints ℝ, l u < c)
      (h2 : c ≤ l (y F) ∨ ∃ u ∈ F.extremePoints ℝ, c < l u) : False := by
    have hne {v : E} (hv : v ∈ P.extremePoints ℝ) : v ≠ y F := fun h3 =>
      h.apex_notMem hP hF (h3 ▸ hv.1)
    refine (eq_empty_iff_forall_notMem.1 hc F) ⟨hF, ?_, ?_⟩
    · exact h1.elim (fun h1 => h.exists_lt_of_apex hP hd hF h1 (hsub ha) hac (hne ha)) id
    · exact h2.elim (fun h2 => h.exists_gt_of_apex hP hd hF h2 (hsub hb) hbc (hne hb)) id
  obtain ⟨u, v⟩ := p
  obtain ⟨hu, hv, hface, huv⟩ := hp
  have hu' := (h.extremePoints_eq hP (by omega)).subset hu
  have hv' := (h.extremePoints_eq hP (by omega)).subset hv
  simp only at huv hface
  rcases hu' with hu' | ⟨F, hF, rfl⟩
  · rcases hv' with hv' | ⟨F, hF, rfl⟩
    · exact ⟨hu', hv', (h.isFace_segment_iff hP hd hu'.1 hv'.1).1 hface, huv⟩
    · have hne : u ≠ y F := fun h3 => h.apex_notMem hP hF (h3 ▸ hu'.1)
      rw [segment_symm] at hface
      have huF := h.mem_extremePoints_facet hP hF hu
        ((h.isFace_segment_apex_iff hP hd hF hu hne).1 hface)
      rcases huv with huv | huv
      · exact absurd huv.1 hne
      · exact (key hF (Or.inr ⟨u, huF, huv.1⟩) (Or.inl huv.2.le)).elim
  · rcases huv with ⟨-, huv⟩ | huv
    · exact (key hF (Or.inl huv.le) (Or.inl huv.ge)).elim
    · have hne : v ≠ y F := by
        rintro rfl
        exact lt_asymm huv.1 huv.2
      have hvF := h.mem_extremePoints_facet hP hF hv
        ((h.isFace_segment_apex_iff hP hd hF hv hne).1 hface)
      exact (key hF (Or.inl huv.1.le) (Or.inr ⟨v, hvF, huv.2⟩)).elim

private theorem exists_of_forall_le (hne : ∃ x ∈ Q, l x ≠ c)
    (hle : ∀ v ∈ P.extremePoints ℝ, c ≤ l v) :
    (∃ G, IsFace Q G ∧ G ≠ Q ∧ (crossings Q l c).ncard = (G.extremePoints ℝ).ncard) ∨
      ∃ F ∈ 𝒢, (crossings Q l c).ncard ≤ (F.extremePoints ℝ).ncard := by
  have hQ := h.isPolytope hP
  by_cases hlow : ∃ w ∈ Q.extremePoints ℝ, l w < c
  · -- the hyperplane cuts off one apex
    obtain ⟨w, hw, hwc⟩ := hlow
    have hnot {v : E} (hv : v ∈ P.extremePoints ℝ) : ¬ l v < c := (hle v hv).not_gt
    obtain ⟨F, hF, rfl⟩ := ((h.extremePoints_eq hP (by omega)).subset hw).resolve_left
      fun h1 => hnot h1 hwc
    have hext {u : E} (hu : u ∈ F.extremePoints ℝ) : u ∈ P.extremePoints ℝ :=
      ((mem_extremePoints_face (h.isFacet hP hF).1).1 hu).1
    have huniq {v : E} (hv : v ∈ Q.extremePoints ℝ) (hvc : l v < c) : v = y F := by
      by_contra hne
      obtain ⟨u, hu, huc⟩ := h.exists_lt_of_apex hP hd hF hwc.le hv hvc hne
      exact hnot (hext hu) huc
    refine Or.inr ⟨F, hF, ?_⟩
    refine ncard_le_ncard_of_injOn Prod.snd ?_ ?_
      (hP.of_isFace (h.isFacet hP hF).1).extremePoints_finite
    · rintro ⟨u, v⟩ ⟨hu, hv, hface, ⟨huv, huc⟩ | huv⟩
      · obtain rfl : u = v := huv
        have hne : y F ≠ u := by rintro rfl; exact hwc.ne huc
        obtain ⟨z, hz, -, hface, hzc⟩ := exists_edge_lt hQ hv (le_of_eq huc) hw hwc hne
        rw [huniq hz hzc, segment_symm] at hface
        exact h.mem_extremePoints_facet hP hF hv
          ((h.isFace_segment_apex_iff hP hd hF hv hne.symm).1 hface)
      · obtain rfl : u = y F := huniq hu huv.1
        have hne : v ≠ y F := by rintro rfl; exact lt_asymm huv.1 huv.2
        exact h.mem_extremePoints_facet hP hF hv
          ((h.isFace_segment_apex_iff hP hd hF hv hne).1 hface)
    · rintro ⟨u, v⟩ ⟨hu, -, -, huv⟩ ⟨u', v'⟩ ⟨hu', -, -, huv'⟩ hvv
      obtain rfl : v = v' := hvv
      rcases huv with ⟨h1, h2⟩ | h1 <;> rcases huv' with ⟨h3, h4⟩ | h3
      · exact Prod.ext (h1.trans h3.symm) rfl
      · obtain rfl : u = v := h1
        exact absurd h2 h3.2.ne'
      · obtain rfl : u' = v := h3
        exact absurd h4 h1.2.ne'
      · exact Prod.ext ((huniq hu h1.1).trans (huniq hu' h3.1).symm) rfl
  · -- the hyperplane supports `Q`
    push Not at hlow
    have h2 : Q ⊆ {x | c ≤ l x} := by
      refine hQ.convexHull_extremePoints.subset.trans ?_
      exact convexHull_min hlow (convex_halfSpace_ge l.isLinear c)
    refine Or.inl ⟨{x ∈ Q | l x = c}, ?_, fun h3 => ?_, ?_⟩
    · have h3 := isFace_setOf_eq_zero (P := Q) (functionalSub (-l.toContinuousLinearMap) (-c))
        fun x hx => by simpa using h2 hx
      have h4 (x : E) : functionalSub (-l.toContinuousLinearMap) (-c) x = 0 ↔ l x = c := by
        simp [neg_add_eq_zero]
      simpa only [h4] using h3
    · obtain ⟨x, hx, hxc⟩ := hne
      exact hxc (h3.symm.subset hx).2
    · rw [ncard_crossings hQ, ncard_extremePoints_section hQ]

/-- If the hyperplane does not separate two vertices of `P` and does not contain `Q`, then the
section of `Q` is a proper face of `Q`, or it cuts off an apex and has at most as many vertices as
the facet below the apex. -/
theorem exists_of_not_separated (hne : ∃ x ∈ Q, l x ≠ c)
    (hsep : ¬ ((∃ a ∈ P.extremePoints ℝ, l a < c) ∧ ∃ b ∈ P.extremePoints ℝ, c < l b)) :
    (∃ G, IsFace Q G ∧ G ≠ Q ∧ (crossings Q l c).ncard = (G.extremePoints ℝ).ncard) ∨
      ∃ F ∈ 𝒢, (crossings Q l c).ncard ≤ (F.extremePoints ℝ).ncard := by
  rcases not_and_or.1 hsep with h1 | h1
  · push Not at h1
    exact h.exists_of_forall_le hP hd hne h1
  · push Not at h1
    rw [← ncard_crossings_neg (h.isPolytope hP)]
    exact h.exists_of_forall_le hP hd (by simpa using hne) (by simpa using h1)

end IsFacetStacking

/-! ### Crossed facets -/

/-- A facet that contains an edge that crosses the hyperplane is not the only one: in dimension at
least three a further facet contains the edge. -/
theorem two_le_ncard_crossedFacets (hP : IsPolytope P) (hd : 3 ≤ affineDim P)
    (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (hface : IsFace P (segment ℝ v w))
    (hvc : l v < c) (hwc : c < l w) : 2 ≤ (crossedFacets {F | IsFacet P F} l c).ncard := by
  have h1 : affineDim (segment ℝ v w) ≤ 1 := affineDim_segment_le v w
  have hne : (segment ℝ v w).Nonempty := ⟨v, left_mem_segment ℝ v w⟩
  have hnP : segment ℝ v w ≠ P := by intro h; rw [h] at h1; omega
  have hcross {F : Set E} (hF : IsFacet P F) (h2 : segment ℝ v w ⊆ F) :
      F ∈ crossedFacets {F | IsFacet P F} l c :=
    ⟨hF, ⟨v, (mem_extremePoints_face hF.1).2 ⟨hv, h2 (left_mem_segment ℝ v w)⟩, hvc⟩,
      w, (mem_extremePoints_face hF.1).2 ⟨hw, h2 (right_mem_segment ℝ v w)⟩, hwc⟩
  obtain ⟨F, hF, hFs⟩ := exists_isFacet_superset hP hface hne hnP
  have h2 : ∃ x ∈ F, x ∉ segment ℝ v w := by
    by_contra! h2
    have h3 := hF.2.2.2
    rw [Subset.antisymm h2 hFs] at h3
    omega
  obtain ⟨x, hxF, hx⟩ := h2
  obtain ⟨G, hG, hGs, hxG⟩ := exists_isFacet_notMem hP hface hne (hF.1.subset hxF) hx
  have hFG : F ≠ G := by rintro rfl; exact hxG hxF
  rw [← ncard_pair hFG]
  exact ncard_le_ncard (pair_subset (hcross hF hFs) (hcross hG hGs))
    ((finite_facets hP).subset fun _ h => h.1)

end

end TopComb.HyperplaneSections
