module

public import TopComb.Incidences.CrossingLemma
public import TopComb.Prescribable.Exact

@[expose] public section

/-!
# Straight-line drawings

* `TopComb.Incidences.segmentDrawing`: the drawing of a graph `G` in a real vector space with
  straight edges, for an injective map `p` of the vertices to points such that no point of a vertex
  lies in the interior of an edge. In such a drawing edges with a common end do not cross
  (`TopComb.Incidences.isProper_segmentDrawing`).
* `TopComb.Incidences.card_edgeSet_pow_three_le_segmentDrawing`: the crossing lemma for
  straight-line drawings.
* `TopComb.Incidences.ncard_crossingPairs_affMap`: **comparison with the crossing pairs of a map of
  a simplicial complex**. For a complex `K` with vertices in `{0, …, N}` and points `p i` as above
  in `ℝ^m`, the crossing pairs of the affine map of `K` in dimension one
  (`TopComb.EmbeddedComplexes.crossingPairs`) are the crossing pairs of the straight-line drawing of
  the graph of the edges of `K`.

`TopComb.EmbeddedComplexes.crossingPairs` counts pairs of disjoint closed edges whose images meet
and allows points in special position, but it needs a map defined on the realization of a complex;
the inequality for it in dimension one is
`TopComb.EmbeddedComplexes.faceCount_pow_le_crossingPairs_affMap` and concerns affine maps.
`TopComb.Incidences.CrossingDrawing` allows arbitrary curves as edges, and multigraphs.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb.Incidences

variable {V X : Type*} [AddCommGroup X] [Module ℝ X] {G : SimpleGraph V} {p : V → X}

/-- No point `p c` of a vertex lies in the interior of the segment of an edge of `G`. -/
def AvoidsVertices (G : SimpleGraph V) (p : V → X) : Prop :=
  ∀ a b c, G.Adj a b → p c ∉ openSegment ℝ (p a) (p b)

theorem image_lineMap_Ioo (x y : X) :
    (fun t : I => AffineMap.lineMap x y (t : ℝ)) '' Ioo 0 1 = openSegment ℝ x y := by
  rw [openSegment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1, ht.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl⟩

theorem openSegment_out {a b : V} {z : Sym2 V} (h : z = s(a, b)) :
    openSegment ℝ (p z.out.1) (p z.out.2) = openSegment ℝ (p a) (p b) := by
  have h1 : s(z.out.1, z.out.2) = s(a, b) := (Quot.out_eq z).trans h
  rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, openSegment_symm]

/-- Two different edges with a common end have no common interior point. -/
theorem AvoidsVertices.disjoint (hv : AvoidsVertices G p) (hp : Function.Injective p) {a b c : V}
    (hb : G.Adj a b) (hc : G.Adj a c) (hbc : b ≠ c) :
    Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p a) (p c)) := by
  rw [disjoint_left]
  intro w hw hw'
  rw [openSegment_eq_image_lineMap] at hw hw'
  obtain ⟨t, ht, rfl⟩ := hw
  obtain ⟨s, hs, h⟩ := hw'
  simp only [AffineMap.lineMap_apply_module'] at h
  have h : s • (p c - p a) = t • (p b - p a) := add_right_cancel h
  -- the end nearer to `p a` lies in the interior of the other edge
  have key {b c : V} {s t : ℝ} (hc : G.Adj a c) (hs : 0 < s) (ht : 0 < t) (hst : s < t)
      (h : s • (p c - p a) = t • (p b - p a)) : False := by
    refine hv a c b hc ?_
    rw [openSegment_eq_image_lineMap]
    refine ⟨s / t, ⟨div_pos hs ht, (div_lt_one ht).2 hst⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module']
    rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ ht.ne', sub_add_cancel]
  rcases lt_trichotomy s t with hst | hst | hst
  · exact key hc hs.1 ht.1 hst h
  · subst hst
    exact hbc (hp (sub_left_injective (smul_right_injective X hs.1.ne' h)).symm)
  · exact key hb ht.1 hs.1 hst h.symm

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- **The straight-line drawing** of a graph `G` with the points `p a`. -/
@[simps point]
def segmentDrawing (G : SimpleGraph V) (p : V → X) (hp : Function.Injective p)
    (hv : AvoidsVertices G p) : CrossingDrawing (Subtype.val : G.edgeSet → Sym2 V) X where
  point := p
  arc e := ⟨fun t => AffineMap.lineMap (p e.1.out.1) (p e.1.out.2) (t : ℝ), by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop⟩
  point_injective := hp
  arc_ends e := by
    have h1 : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq _
    conv_rhs => rw [← h1]
    simp
  arc_injOn e t _ t' _ h := by
    have h1 : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq _
    have h2 : G.Adj e.1.out.1 e.1.out.2 := by
      rw [← SimpleGraph.mem_edgeSet, h1]
      exact e.2
    exact Subtype.ext (AffineMap.lineMap_injective ℝ (hp.ne h2.ne) h)
  arc_ne_point e t ht c h := by
    have h1 : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq _
    refine hv e.1.out.1 e.1.out.2 c (by rw [← SimpleGraph.mem_edgeSet, h1]; exact e.2) ?_
    rw [← image_lineMap_Ioo]
    exact ⟨t, ht, h⟩

variable {hp : Function.Injective p} {hv : AvoidsVertices G p}

theorem interior_segmentDrawing {e : G.edgeSet} {a b : V} (h : e.1 = s(a, b)) :
    (segmentDrawing G p hp hv).interior e = openSegment ℝ (p a) (p b) := by
  rw [← openSegment_out h, ← image_lineMap_Ioo]
  rfl

/-- In a straight-line drawing edges with a common end do not cross. -/
theorem isProper_segmentDrawing : (segmentDrawing G p hp hv).IsProper := by
  rintro ⟨e, he⟩ ⟨e', he'⟩ ⟨hne, x, hx, hx'⟩ a ha ha'
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 ha
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 ha'
  rw [interior_segmentDrawing rfl] at hx hx'
  exact disjoint_left.1 (hv.disjoint hp he he' fun h => hne (Subtype.ext
    (congrArg (fun x => s(a, x)) h))) hx hx'

/-- **The crossing lemma for straight-line drawings**: let a graph with `v` vertices and `e ≥ 4 v`
edges be drawn in the Euclidean plane with straight edges, such that no vertex lies in the interior
of an edge. Then `e³ ≤ 64 v² cr`, where `cr` is the number of pairs of edges that cross. -/
theorem card_edgeSet_pow_three_le_segmentDrawing [Finite V] {p : V → EuclideanSpace ℝ (Fin 2)}
    {hp : Function.Injective p} {hv : AvoidsVertices G p}
    (he : 4 * Nat.card V ≤ G.edgeSet.ncard) :
    G.edgeSet.ncard ^ 3 ≤
      64 * Nat.card V ^ 2 * (segmentDrawing G p hp hv).crossingPairs.ncard :=
  CrossingDrawing.card_edgeSet_pow_three_le isProper_segmentDrawing he

/-! ### Comparison with affine maps of complexes -/

section Comparison

open EmbeddedComplexes

variable {N m : ℕ} (K : Cx N)

/-- The graph of the edges of a simplicial complex. -/
def oneSkeletonGraph : SimpleGraph (Fin (N + 1)) where
  Adj a b := a ≠ b ∧ ({a, b} : Finset (Fin (N + 1))) ∈ K.faces
  symm := ⟨fun a b h => ⟨h.1.symm, Finset.pair_comm a b ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {K}

/-- **The two notions of crossing pairs agree.** Let `K` be a simplicial complex on `{0, …, N}` and
let `p i` be different points of `ℝ^m` such that none of them lies in the interior of an edge. The
number of crossing pairs of the affine map of `K` in dimension one is the number of crossing pairs
of the straight-line drawing of the graph of `K`. -/
theorem ncard_crossingPairs_affMap {p : Fin (N + 1) → Fin m → ℝ} (hp : Function.Injective p)
    (hv : AvoidsVertices (oneSkeletonGraph K) p) :
    (crossingPairs K 1 (affMap p)).ncard =
      (segmentDrawing (oneSkeletonGraph K) p hp hv).crossingPairs.ncard := by
  classical
  let φ : (oneSkeletonGraph K).edgeSet → Finset (Fin (N + 1)) := fun e => e.1.toFinset
  have hφ : Function.Injective φ := fun e e' h =>
    Subtype.ext (Sym2.ext fun x => by
      rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
      exact Finset.ext_iff.1 h x)
  have himg (a b : Fin (N + 1)) : affMap p '' face {a, b} = segment ℝ (p a) (p b) := by
    rw [affMap_image_face, Finset.coe_pair, image_pair, convexHull_pair]
  rw [← ncard_image_of_injective _ (Sym2.map.injective hφ)]
  congr 1
  ext z
  constructor
  · intro hz
    induction z using Sym2.ind with | _ S T => ?_
    obtain ⟨hS, hT, h1, h2, hd, hi⟩ := mk_mem_crossingPairs.1 hz
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h1
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 h2
    rw [himg, himg, not_disjoint_iff] at hi
    obtain ⟨w, hw, hw'⟩ := hi
    have hd' (x) (h : x = a ∨ x = b) (h' : x = c ∨ x = d) : False :=
      Finset.disjoint_left.1 hd (by simpa using h) (by simpa using h')
    -- the common point is not a vertex
    have key {a b c : Fin (N + 1)} (hG : (oneSkeletonGraph K).Adj a b)
        (h : p c ∈ segment ℝ (p a) (p b)) : c = a ∨ c = b := by
      rw [← insert_endpoints_openSegment] at h
      rcases h with h | h | h
      · exact Or.inl (hp h)
      · exact Or.inr (hp h)
      · exact (hv _ _ _ hG h).elim
    have hG : (oneSkeletonGraph K).Adj a b := ⟨hab, hS⟩
    have hG' : (oneSkeletonGraph K).Adj c d := ⟨hcd, hT⟩
    have hwo : w ∈ openSegment ℝ (p a) (p b) := by
      have h := hw
      rw [← insert_endpoints_openSegment] at h
      rcases h with rfl | rfl | h
      · exact (hd' a (Or.inl rfl) (key hG' hw')).elim
      · exact (hd' b (Or.inr rfl) (key hG' hw')).elim
      · exact h
    have hwo' : w ∈ openSegment ℝ (p c) (p d) := by
      have h := hw'
      rw [← insert_endpoints_openSegment] at h
      rcases h with rfl | rfl | h
      · exact (hd' c (key hG hw) (Or.inl rfl)).elim
      · exact (hd' d (key hG hw) (Or.inr rfl)).elim
      · exact h
    refine ⟨s(⟨s(a, b), hG⟩, ⟨s(c, d), hG'⟩), ⟨fun h => ?_, w, ?_, ?_⟩, ?_⟩
    · have h : s(a, b) = s(c, d) := congrArg Subtype.val h
      exact hd' a (Or.inl rfl) (Sym2.mem_iff.1 (h ▸ Sym2.mem_mk_left a b))
    · rwa [interior_segmentDrawing rfl]
    · rwa [interior_segmentDrawing rfl]
    · simp only [Sym2.map_mk, φ, Sym2.toFinset_mk_eq]
  · rintro ⟨z, hz, rfl⟩
    induction z using Sym2.ind with | _ e e' => ?_
    have hprop := isProper_segmentDrawing e e' hz
    obtain ⟨e, he⟩ := e
    obtain ⟨e', he'⟩ := e'
    obtain ⟨-, w, hw, hw'⟩ := hz
    induction e using Sym2.ind with | _ a b => ?_
    induction e' using Sym2.ind with | _ c d => ?_
    rw [interior_segmentDrawing rfl] at hw hw'
    simp only [Sym2.map_mk, φ, Sym2.toFinset_mk_eq]
    refine mk_mem_crossingPairs.2 ⟨he.2, he'.2, Finset.card_pair he.1, Finset.card_pair he'.1,
      Finset.disjoint_left.2 fun x hx hx' => hprop x (by simpa using hx) (by simpa using hx'), ?_⟩
    rw [himg, himg, not_disjoint_iff]
    exact ⟨w, openSegment_subset_segment ℝ _ _ hw, openSegment_subset_segment ℝ _ _ hw'⟩

end Comparison

end TopComb.Incidences
