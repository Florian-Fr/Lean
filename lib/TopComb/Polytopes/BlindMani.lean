module

public import TopComb.Polytopes.Graph
public import TopComb.Polytopes.SimpleFaceSystem
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Simple polytopes are determined by their graphs

A polytope of dimension `d` is *simple* if every vertex has exactly `d` neighbors.

* `TopComb.Polytopes.exists_generic_perturbation`: a functional may be perturbed to a functional with
  distinct values on the vertices.
* `TopComb.Polytopes.IsSimple.existsUnique_face`: in a simple polytope every set of edges at a vertex
  spans a face.
* `TopComb.Polytopes.exists_orderIso_of_graph_iso`: **the theorem of Blind and Mani**: an isomorphism
  between the graphs of two simple polytopes extends to an isomorphism of the face lattices.

## References

* G. Kalai, *A simple way to tell a simple polytope from its graph*, J. Combin. Theory Ser. A 49 (1988),
  381–383.
* R. Blind and P. Mani-Levitska, *Puzzles and polytope isomorphisms*, Aequationes Math. 34 (1987),
  287–297.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-- A polytope of dimension `d` is simple if every vertex has exactly `d` neighbors. -/
def IsSimple {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) : Prop :=
  ∀ v ∈ P.extremePoints ℝ, (neighbors P v).ncard = affineDim P

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P F G : Set E} {v w x : E}

omit [FiniteDimensional ℝ E] in
/-- A linear functional may be perturbed such that it has distinct values on the vertices of `P`,
while the strict inequalities between the values on the vertices are preserved. -/
theorem exists_generic_perturbation (hP : IsPolytope P) (l : E →ₗ[ℝ] ℝ) :
    ∃ h : E →ₗ[ℝ] ℝ, InjOn h (P.extremePoints ℝ) ∧
      ∀ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, l v < l w → h v < h w := by
  have hfin := hP.extremePoints_finite
  have hfin' : Finite (P.extremePoints ℝ) := hfin
  let I := {p : P.extremePoints ℝ × P.extremePoints ℝ // p.1 ≠ p.2}
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : I => (p.1.1 : E) - p.1.2) fun p => sub_ne_zero.2 fun h => p.2 (Subtype.ext h)
  have h1 : ∀ p : I, ∀ᶠ N : ℝ in Filter.atTop, g p.1.1 + N * l p.1.1 ≠ g p.1.2 + N * l p.1.2 := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hgab := hg ⟨(a, b), hab⟩
    dsimp only at hgab ⊢
    rw [map_sub] at hgab
    rcases eq_or_ne (l a) (l b) with h | h
    · exact .of_forall fun N hN => hgab (by rw [h] at hN; linarith)
    · filter_upwards [Filter.eventually_ne_atTop (-(g a - g b) / (l a - l b))] with N hN h'
      refine hN ?_
      rw [eq_div_iff (sub_ne_zero.2 h)]
      linarith
  have h2 : ∀ p : I, ∀ᶠ N : ℝ in Filter.atTop, l p.1.1 < l p.1.2 →
      g p.1.1 + N * l p.1.1 < g p.1.2 + N * l p.1.2 := by
    rintro ⟨⟨a, b⟩, hab⟩
    dsimp only
    by_cases h : l a < l b
    · filter_upwards [Filter.eventually_gt_atTop ((g a - g b) / (l b - l a))] with N hN _
      rw [div_lt_iff₀ (sub_pos.2 h)] at hN
      linarith
    · exact .of_forall fun N h' => absurd h' h
  obtain ⟨N, hN1, hN2⟩ := ((Filter.eventually_all.2 h1).and (Filter.eventually_all.2 h2)).exists
  refine ⟨g + N • l, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · by_contra hne
    exact hN1 ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h => hne (congrArg Subtype.val h)⟩ hab
  · exact hN2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h => hab.ne (congrArg l (congrArg Subtype.val h))⟩ hab

/-- A face `F` is contained in a face `G` with a common vertex `v` if `G` contains the neighbors of `v`
in `F`. -/
theorem face_subset_of_neighbors (hP : IsPolytope P) (hF : IsFace P F) (hG : IsFace P G)
    (hv : v ∈ P.extremePoints ℝ) (hvF : v ∈ F) (hvG : v ∈ G) (h : neighbors P v ∩ F ⊆ G) :
    F ⊆ G := by
  intro x hx
  obtain ⟨l, rfl⟩ := hG ⟨v, hvG⟩
  by_contra hxG
  have hlt : l v < l x ∨ l x < l v := by
    rcases lt_trichotomy (l v) (l x) with h | h | h
    · exact Or.inl h
    · exact absurd ⟨hF.subset hx, fun y hy => (hvG.2 y hy).trans h.le⟩ hxG
    · exact Or.inr h
  rcases hlt with hlt | hlt
  · exact absurd (hvG.2 x (hF.subset hx)) (not_le.2 hlt)
  · obtain ⟨w, hw, hvw⟩ := exists_adj_lt (hP.of_isFace hF)
      ((mem_extremePoints_face hF).2 ⟨hv, hvF⟩) (-l.toLinearMap) hx (neg_lt_neg hlt)
    rw [neighbors_face hP hF hvF] at hw
    exact absurd ((h hw).2 v hvG.1) (not_le.2 (neg_lt_neg_iff.1 hvw))

omit [FiniteDimensional ℝ E] in
/-- A face is contained in another face if it is so for the vertices. -/
theorem face_subset_iff (hP : IsPolytope P) (hF : IsFace P F) (hG : IsFace P G) :
    F ⊆ G ↔ ∀ v ∈ P.extremePoints ℝ, v ∈ F → v ∈ G := by
  refine ⟨fun h v _ hv => h hv, fun h => ?_⟩
  rw [hF.eq_convexHull_extremePoints hP, hG.eq_convexHull_extremePoints hP]
  exact convexHull_mono fun v hv => ⟨hv.1, h v hv.1 hv.2⟩

/-! ### Faces of simple polytopes -/

theorem IsSimple.linearIndepOn (hP : IsPolytope P) (hs : IsSimple P) (hv : v ∈ P.extremePoints ℝ) :
    LinearIndepOn ℝ (fun w => w - v) (neighbors P v) := by
  have := (finite_neighbors hP v).fintype
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, hs v hv, affineDim, ← span_neighbors hP hv, image_eq_range]
  rfl

/-- The number of the neighbors in a face of a simple polytope is the dimension of the face. -/
theorem IsSimple.ncard_neighbors_face (hP : IsPolytope P) (hs : IsSimple P) (hF : IsFace P F)
    (hv : v ∈ P.extremePoints ℝ) (hvF : v ∈ F) : (neighbors P v ∩ F).ncard = affineDim F := by
  have hli := (hs.linearIndepOn hP hv).mono (inter_subset_left (t := F))
  have := ((finite_neighbors hP v).inter_of_left F).fintype
  rw [affineDim, ← span_neighbors (hP.of_isFace hF) ((mem_extremePoints_face hF).2 ⟨hv, hvF⟩),
    neighbors_face hP hF hvF, image_eq_range]
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hli
  exact hli

/-- **The faces of a simple polytope are simple.** -/
theorem IsSimple.of_isFace (hP : IsPolytope P) (hs : IsSimple P) (hF : IsFace P F) :
    IsSimple F := by
  intro v hv
  rw [mem_extremePoints_face hF] at hv
  rw [neighbors_face hP hF hv.2, hs.ncard_neighbors_face hP hF hv.1 hv.2]

/-- In a simple polytope every set `T` of neighbors of a vertex `v` gives a face that contains `v` and
the elements of `T`, but no other neighbors of `v`; it is unique by `face_subset_of_neighbors`. -/
theorem IsSimple.exists_face (hP : IsPolytope P) (hs : IsSimple P) (hv : v ∈ P.extremePoints ℝ)
    {T : Set E} (hT : T ⊆ neighbors P v) :
    ∃ F, IsFace P F ∧ v ∈ F ∧ neighbors P v ∩ F = T := by
  classical
  have hli := hs.linearIndepOn hP hv
  let b := Module.Basis.span hli
  let g₀ := b.constr ℝ fun w : neighbors P v => if (w : E) ∈ T then (0 : ℝ) else -1
  obtain ⟨g, hg⟩ := LinearMap.exists_extend g₀
  have hgw : ∀ w ∈ neighbors P v, g (w - v) = if w ∈ T then 0 else -1 := by
    intro w hw
    have h1 : g₀ (b ⟨w, hw⟩) = if w ∈ T then 0 else -1 := by
      rw [Module.Basis.constr_basis]
    rw [← h1, ← hg]
    exact congrArg g (congrArg Subtype.val (Module.Basis.span_apply hli ⟨w, hw⟩)).symm
  have hvmax : ∀ x ∈ P, g x ≤ g v := by
    by_contra! hcon
    obtain ⟨x, hx, hlt⟩ := hcon
    obtain ⟨w, hw, hvw⟩ := exists_adj_lt hP hv g hx hlt
    have := hgw w hw
    rw [map_sub] at this
    split_ifs at this <;> linarith
  refine ⟨{x ∈ P | ∀ y ∈ P, g y ≤ g x}, fun _ => ⟨g.toContinuousLinearMap, rfl⟩, ⟨hv.1, hvmax⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, -, hw'⟩
    by_contra hwT
    have h1 := hgw w hw
    rw [ite_eq_right hwT, map_sub] at h1
    linarith [hw' v hv.1]
  · intro hw
    have h1 := hgw w (hT hw)
    rw [ite_eq_left hw, map_sub, sub_eq_zero] at h1
    exact ⟨hT hw, (hT hw).1.1, fun y hy => h1 ▸ hvmax y hy⟩

/-! ### The theorem of Blind and Mani -/

/-- The vertex sets of the nonempty faces, as sets of vertices of the graph. -/
def faceSystem (P : Set E) : Set (Set (P.extremePoints ℝ)) :=
  {S | ∃ F, IsFace P F ∧ F.Nonempty ∧ S = Subtype.val ⁻¹' F}

omit [FiniteDimensional ℝ E] in
private theorem neighborSet_inter (v : P.extremePoints ℝ) (F : Set E) :
    (graph P).neighborSet v ∩ Subtype.val ⁻¹' F = Subtype.val ⁻¹' (neighbors P v ∩ F) := by
  ext w
  exact and_congr_left fun _ => graph_adj_iff_mem_neighbors

theorem isSimpleFaceSystem (hP : IsPolytope P) (hs : IsSimple P) :
    IsSimpleFaceSystem (graph P) (faceSystem P) := by
  have hnc : ∀ (v : P.extremePoints ℝ) (F : Set E), IsFace P F → (v : E) ∈ F →
      ((graph P).neighborSet v ∩ Subtype.val ⁻¹' F).ncard = affineDim F := by
    intro v F hF hv
    rw [neighborSet_inter, ncard_preimage_of_injective_subset_range Subtype.val_injective,
      hs.ncard_neighbors_face hP hF v.2 hv]
    rw [Subtype.range_coe]
    exact fun w hw => hw.1.1
  have hgood : ∀ g : E →ₗ[ℝ] ℝ, IsGood (graph P) (faceSystem P) fun v => g v := by
    rintro g _ ⟨F, hF, -, rfl⟩ v hv hloc w hw
    by_contra! hlt
    obtain ⟨u, hu, hvu⟩ := exists_adj_lt (hP.of_isFace hF) ((mem_extremePoints_face hF).2 ⟨v.2, hv⟩)
      g hw hlt
    rw [neighbors_face hP hF hv] at hu
    exact lt_asymm hvu (hloc ⟨u, hu.1.1⟩ hu.2 (graph_adj_iff_mem_neighbors.2 hu.1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨F, hF, -, rfl⟩ v w
    exact reachable_of_isFace hP hF (fun _ h => h) v.2 w.2
  · rintro _ ⟨F, hF, -, rfl⟩ v hv w hw
    rw [hnc v F hF hv, hnc w F hF hw]
  · intro v T hT
    obtain ⟨F, hF, hvF, hFT⟩ := hs.exists_face hP v.2 (T := Subtype.val '' T) (by
      rintro _ ⟨w, hw, rfl⟩
      exact graph_adj_iff_mem_neighbors.1 (hT hw))
    refine ⟨Subtype.val ⁻¹' F, ⟨⟨F, hF, ⟨v, hvF⟩, rfl⟩, hvF, ?_⟩, ?_⟩
    · rw [neighborSet_inter, hFT, preimage_image_eq _ Subtype.val_injective]
    · rintro _ ⟨⟨G, hG, -, rfl⟩, hvG, hGT⟩
      rw [neighborSet_inter] at hGT
      have hGT' : neighbors P v ∩ G = neighbors P v ∩ F := by
        rw [hFT, ← hGT, Subtype.image_preimage_coe]
        exact (inter_eq_right.2 fun w (hw : w ∈ neighbors P v ∩ G) => hw.1.1).symm
      rw [(face_subset_of_neighbors hP hG hF v.2 hvG hvF
        (hGT'.le.trans inter_subset_right)).antisymm (face_subset_of_neighbors hP hF hG v.2 hvF hvG
        (hGT'.ge.trans inter_subset_right))]
  · rintro _ ⟨F, hF, hne, rfl⟩
    obtain ⟨u, hu, -⟩ := exists_vertex_max (hP.of_isFace hF) hne 0
    rw [mem_extremePoints_face hF] at hu
    obtain ⟨l, hl⟩ := hF hne
    obtain ⟨h, hinj, hlt⟩ := exists_generic_perturbation hP (-l.toLinearMap)
    refine ⟨⟨⟨u, hu.1⟩, hu.2⟩, fun v => h v, fun a b hab => Subtype.ext (hinj a.2 b.2 hab), hgood h,
      fun a ha b hb => hlt a a.2 b b.2 (neg_lt_neg ?_)⟩
    change (a : E) ∈ F at ha
    change (b : E) ∉ F at hb
    rw [hl] at ha hb
    by_contra! hle
    exact hb ⟨b.2.1, fun y hy => (ha.2 y hy).trans hle⟩

/-- **The theorem of Blind and Mani**, with the proof of Kalai (G. Kalai, *A simple way to tell a simple
polytope from its graph*, 1988): every isomorphism `e` between the graphs of two simple polytopes
extends to an isomorphism of their face lattices. So the graph of a simple polytope determines its
combinatorial type. -/
theorem exists_orderIso_of_graph_iso {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hPs : IsSimple P) (hQ : IsPolytope Q)
    (hQs : IsSimple Q) (e : graph P ≃g graph Q) :
    ∃ φ : {F : Set E // IsFace P F} ≃o {G : Set E' // IsFace Q G},
      ∀ F (v : P.extremePoints ℝ), (e v : E') ∈ (φ F).1 ↔ (v : E) ∈ F.1 := by
  have hfin : Finite (Q.extremePoints ℝ) := hQ.extremePoints_finite
  have heq : image e '' faceSystem P = faceSystem Q :=
    ((isSimpleFaceSystem hP hPs).image e).unique (isSimpleFaceSystem hQ hQs)
  have h1 : ∀ F : {F : Set E // IsFace P F}, ∃ G : {G : Set E' // IsFace Q G},
      ∀ v : P.extremePoints ℝ, (e v : E') ∈ G.1 ↔ (v : E) ∈ F.1 := by
    rintro ⟨F, hF⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨∅, isFace_empty Q⟩, fun v => Iff.rfl⟩
    · obtain ⟨G, hG, -, hFG⟩ : e '' (Subtype.val ⁻¹' F) ∈ faceSystem Q :=
        heq ▸ mem_image_of_mem _ ⟨F, hF, hne, rfl⟩
      refine ⟨⟨G, hG⟩, fun v => ?_⟩
      rw [← mem_preimage, ← hFG, e.injective.mem_set_image, mem_preimage]
  have h2 : ∀ G : {G : Set E' // IsFace Q G}, ∃ F : {F : Set E // IsFace P F},
      ∀ v : P.extremePoints ℝ, (e v : E') ∈ G.1 ↔ (v : E) ∈ F.1 := by
    rintro ⟨G, hG⟩
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨∅, isFace_empty P⟩, fun v => Iff.rfl⟩
    · obtain ⟨_, ⟨F, hF, -, rfl⟩, hFG⟩ : Subtype.val ⁻¹' G ∈ image e '' faceSystem P :=
        heq ▸ ⟨G, hG, hne, rfl⟩
      refine ⟨⟨F, hF⟩, fun v => ?_⟩
      rw [← mem_preimage, ← hFG, e.injective.mem_set_image, mem_preimage]
  choose φ hφ using h1
  choose ψ hψ using h2
  have hle : ∀ F F', φ F ≤ φ F' ↔ F ≤ F' := by
    intro F F'
    change (φ F).1 ⊆ (φ F').1 ↔ F.1 ⊆ F'.1
    rw [face_subset_iff hQ (φ F).2 (φ F').2, face_subset_iff hP F.2 F'.2]
    constructor
    · intro h v hv hvF
      exact (hφ F' ⟨v, hv⟩).1 (h _ (e ⟨v, hv⟩).2 ((hφ F ⟨v, hv⟩).2 hvF))
    · intro h w hw hwF
      obtain ⟨v, hv⟩ := e.surjective ⟨w, hw⟩
      have hv' : (e v : E') = w := congrArg Subtype.val hv
      rw [← hv'] at hwF ⊢
      exact (hφ F' v).2 (h v v.2 ((hφ F v).1 hwF))
  have hright : ∀ G, φ (ψ G) = G := by
    intro G
    have : ∀ w ∈ Q.extremePoints ℝ, w ∈ (φ (ψ G)).1 ↔ w ∈ G.1 := by
      intro w hw
      obtain ⟨v, hv⟩ := e.surjective ⟨w, hw⟩
      have hv' : (e v : E') = w := congrArg Subtype.val hv
      rw [← hv', hφ, hψ]
    exact Subtype.ext (((face_subset_iff hQ (φ (ψ G)).2 G.2).2 fun w hw => (this w hw).1).antisymm
      ((face_subset_iff hQ G.2 (φ (ψ G)).2).2 fun w hw => (this w hw).2))
  let Φ : {F : Set E // IsFace P F} ↪o {G : Set E' // IsFace Q G} := OrderEmbedding.ofMapLEIff φ hle
  exact ⟨RelIso.ofSurjective Φ fun G => ⟨ψ G, hright G⟩, hφ⟩

end TopComb.Polytopes
