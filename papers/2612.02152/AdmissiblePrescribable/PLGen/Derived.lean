module

public import AdmissiblePrescribable.PLGen.Triangulate
public import TauCeti.Analysis.Convex.SimplicialComplex.Barycentric
public import TauCeti.Analysis.Convex.OpenSimplex

@[expose] public section

/-!
# Centroid subdivisions: fullness and shared tails

`IsCentroidSub L K`: every simplex `t` of `L` has the centroid of a simplex `s` of `K` as a vertex,
and its open simplex lies in that of `s`. TauCeti's `exists_subdivision_centroid_mem` (the
barycentric subdivision, built by coning) provides such an `L` with `|L| = |K|`
(`exists_centroidSub`). These two properties are all that is used; no chains are built.

* `IsCentroidSub.isSubOf`: subcomplexes of `K` stay subcomplexes of `L`.
* `IsCentroidSub.full`: a subcomplex `X` of `K` is *full* in `L`:
  `conv t ∩ X ⊆ conv (t ∩ X)` and `conv (t ∩ X) ⊆ X`.
* `shared_tail`: in a second centroid subdivision `L₂` of `L₁` of `K`, two simplices with the same
  nonempty set of vertices outside `X` have their vertices in `X` inside one simplex of `K` that
  lies in `X`. This gives hypothesis (Disj) of `RelCore/Deduction.lean` (`disjoint_openCone_heads`).
-/

noncomputable section

open Set Geometry

namespace AdmissiblePrescribable.PLGen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open simplex of `s`. -/
abbrev openS (s : Finset E) : Set E := intrinsicInterior ℝ (convexHull ℝ (s : Set E))

/-- `L` is a centroid subdivision of `K`. -/
def IsCentroidSub (L K : SimplicialComplex ℝ E) : Prop :=
  ∀ t ∈ L.faces, ∃ s ∈ K.faces, s.centroid ℝ id ∈ t ∧ openS t ⊆ openS s

theorem centroid_mem_openS {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ openS s := by
  have : Nonempty s := (K.nonempty_of_mem_faces hs).coe_sort
  rw [openS, ← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  exact (K.indep hs).centroid_mem_intrinsicInterior_convexHull

variable [FiniteDimensional ℝ E]

theorem openS_nonempty {t : Finset E} (ht : t.Nonempty) : (openS t).Nonempty :=
  (intrinsicInterior_nonempty (convex_convexHull ℝ _)).2 ((Finset.coe_nonempty.2 ht).convexHull)

/-- A closed set containing the open simplex contains the simplex. -/
theorem convexHull_subset_of_openS_subset {t : Finset E} (ht : t.Nonempty) {S : Set E}
    (hS : IsClosed S) (h : openS t ⊆ S) : convexHull ℝ (t : Set E) ⊆ S := by
  obtain ⟨c, hc⟩ := openS_nonempty ht
  intro x hx
  have hseg : openSegment ℝ c x ⊆ S := fun y hy =>
    h (Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (convex_convexHull ℝ (t : Set E)) hc (subset_intrinsicClosure hx) hy)
  have := segment_subset_closure_openSegment (𝕜 := ℝ) (right_mem_segment ℝ c x)
  exact hS.closure_subset_iff.2 hseg this

theorem convexHull_subset_of_openS_subset_openS {t s : Finset E} (ht : t.Nonempty)
    (h : openS t ⊆ openS s) : convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) :=
  convexHull_subset_of_openS_subset ht ((s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
    (h.trans intrinsicInterior_subset)

/-- **Existence of a finite centroid subdivision.** -/
theorem exists_centroidSub (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∧ IsCentroidSub L K := by
  have : Finite K.faces := hK.to_subtype
  obtain ⟨L, hsp, hres, hcen, -⟩ :=
    SimplicialComplex.exists_subdivision_centroid_mem K (locallyFinite_of_finite _)
  refine ⟨L, ?_, hsp, hcen⟩
  refine (hK.biUnion fun s _ => (hres s ‹_›).2).subset fun t ht => ?_
  obtain ⟨s, hs, -, hts⟩ := hcen t ht
  refine mem_iUnion₂.2 ⟨s, hs, SimplicialComplex.mem_restrict_faces.2 ⟨ht, ?_⟩⟩
  exact (subset_convexHull ℝ _).trans
    (convexHull_subset_of_openS_subset_openS (L.nonempty_of_mem_faces ht) hts)

namespace IsCentroidSub

variable {L K : SimplicialComplex ℝ E}

theorem hull (h : IsCentroidSub L K) {t : Finset E} (ht : t ∈ L.faces) :
    ∃ s ∈ K.faces, convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧ openS t ⊆ openS s := by
  obtain ⟨s, hs, -, hts⟩ := h t ht
  exact ⟨s, hs, convexHull_subset_of_openS_subset_openS (L.nonempty_of_mem_faces ht) hts, hts⟩

/-- Subcomplexes of `K` are subcomplexes of `L`. -/
theorem isSubOf (h : IsCentroidSub L K) {X : Set E} (hX : IsSubOf K X) : IsSubOf L X := by
  intro t ht ⟨x, hxt, hxX⟩
  obtain ⟨s, hs, hts, hos⟩ := h.hull ht
  exact hts.trans (hX s hs ⟨x, hos hxt, hxX⟩)

/-- **Fullness.** -/
theorem full (h : IsCentroidSub L K) {X : Set E} (hX : IsSubOf K X) {t : Finset E}
    (ht : t ∈ L.faces) [DecidablePred (· ∈ X)] :
    convexHull ℝ (t : Set E) ∩ X ⊆ convexHull ℝ ((t.filter (· ∈ X) : Finset E) : Set E) ∧
      convexHull ℝ ((t.filter (· ∈ X) : Finset E) : Set E) ⊆ X := by
  constructor
  · rintro x ⟨hxt, hxX⟩
    obtain ⟨u, hu, hut, hxu⟩ := SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior ht hxt
    have huX := h.isSubOf hX u hu ⟨x, hxu, hxX⟩
    have hsub : u ⊆ t.filter (· ∈ X) := fun v hv =>
      Finset.mem_filter.2 ⟨hut hv, huX (subset_convexHull ℝ _ hv)⟩
    exact convexHull_mono (Finset.coe_subset.2 hsub) (intrinsicInterior_subset hxu)
  · rcases (t.filter (· ∈ X)).eq_empty_or_nonempty with he | hne
    · simp [he]
    have hf : t.filter (· ∈ X) ∈ L.faces := L.down_closed ht (Finset.filter_subset _ _) hne
    obtain ⟨s, hs, hcs, hos⟩ := h _ hf
    obtain ⟨-, hts, -⟩ := h.hull hf
    have hcX : s.centroid ℝ id ∈ X := (Finset.mem_filter.1 hcs).2
    exact (convexHull_subset_of_openS_subset_openS hne hos).trans
      (hX s hs ⟨_, centroid_mem_openS hs, hcX⟩)

end IsCentroidSub

omit [FiniteDimensional ℝ E] in
/-- A point of an open simplex lying in the hull of a subset of its vertices forces the subset to
be everything. -/
theorem eq_of_mem_openS_of_mem_convexHull {L : SimplicialComplex ℝ E} {s u : Finset E}
    (hs : s ∈ L.faces) (hus : u ⊆ s) {x : E} (hxs : x ∈ openS s)
    (hxu : x ∈ convexHull ℝ (u : Set E)) : u = s := by
  rcases u.eq_empty_or_nonempty with rfl | hne
  · simp at hxu
  have hu : u ∈ L.faces := L.down_closed hs hus hne
  obtain ⟨u', hu', hu'u, hxu'⟩ := SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hu hxu
  have := SimplicialComplex.eq_of_mem_intrinsicInterior hu' hs hxu' hxs
  exact le_antisymm hus (this ▸ hu'u)

/-- **Shared tails (Disj).** In a second centroid subdivision, two simplices with the same
nonempty set of vertices outside a subcomplex `X` of `K` have their vertices in `X` inside one
simplex of `K` lying in `X`. -/
theorem shared_tail {K L₁ L₂ : SimplicialComplex ℝ E} (h₁ : IsCentroidSub L₁ K)
    (h₂ : IsCentroidSub L₂ L₁) {X : Set E} [DecidablePred (· ∈ X)] (hX : IsSubOf K X)
    {t t' : Finset E} (ht : t ∈ L₂.faces) (ht' : t' ∈ L₂.faces)
    (hG : t.filter (· ∉ X) = t'.filter (· ∉ X)) (hGne : (t.filter (· ∉ X)).Nonempty)
    (hH : (t.filter (· ∈ X)).Nonempty) :
    ∃ s₀ ∈ K.faces, convexHull ℝ (s₀ : Set E) ⊆ X ∧
      ((t.filter (· ∈ X) : Finset E) : Set E) ⊆ convexHull ℝ (s₀ : Set E) ∧
      ((t'.filter (· ∈ X) : Finset E) : Set E) ⊆ convexHull ℝ (s₀ : Set E) := by
  classical
  have hX₁ := h₁.isSubOf hX
  -- the top simplex of `L₁` of a simplex of `L₂` with a vertex outside `X`
  have htop : ∀ {t : Finset E}, t ∈ L₂.faces → (t.filter (· ∉ X)).Nonempty →
      ∃ s ∈ L₁.faces, s.centroid ℝ id ∈ t.filter (· ∉ X) ∧
        convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) := by
    intro t ht hne
    obtain ⟨s, hs, hct, hos⟩ := h₂ t ht
    refine ⟨s, hs, Finset.mem_filter.2 ⟨hct, fun hcX => ?_⟩,
      convexHull_subset_of_openS_subset_openS (L₂.nonempty_of_mem_faces ht) hos⟩
    have hsX := hX₁ s hs ⟨_, centroid_mem_openS hs, hcX⟩
    obtain ⟨v, hv⟩ := hne
    exact (Finset.mem_filter.1 hv).2 (hsX (convexHull_subset_of_openS_subset_openS
      (L₂.nonempty_of_mem_faces ht) hos (subset_convexHull ℝ _ (Finset.mem_filter.1 hv).1)))
  obtain ⟨s, hs, hcs, hts⟩ := htop ht hGne
  obtain ⟨s', hs', hcs', hts'⟩ := htop ht' (hG ▸ hGne)
  -- the two top simplices agree
  have hsub : ∀ {s s' : Finset E} {t : Finset E}, s ∈ L₁.faces → s' ∈ L₁.faces →
      s'.centroid ℝ id ∈ t → convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) → s' ⊆ s := by
    intro s s' t hs hs' hc hts
    have hx : s'.centroid ℝ id ∈ convexHull ℝ (s : Set E) := hts (subset_convexHull ℝ _ hc)
    have hx' : s'.centroid ℝ id ∈ convexHull ℝ ((s ∩ s' : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact L₁.inter_subset_convexHull hs hs' ⟨hx, (intrinsicInterior_subset
        (centroid_mem_openS hs'))⟩
    have := eq_of_mem_openS_of_mem_convexHull hs' Finset.inter_subset_right
      (centroid_mem_openS hs') hx'
    exact this ▸ Finset.inter_subset_left
  have hc't : s'.centroid ℝ id ∈ t := by
    have : s'.centroid ℝ id ∈ t.filter (· ∉ X) := by rw [hG]; exact hcs'
    exact (Finset.mem_filter.1 this).1
  have hct' : s.centroid ℝ id ∈ t' := by
    have : s.centroid ℝ id ∈ t'.filter (· ∉ X) := by rw [← hG]; exact hcs
    exact (Finset.mem_filter.1 this).1
  have hss' : s = s' := le_antisymm (hsub hs' hs hct' hts') (hsub hs hs' hc't hts)
  subst hss'
  -- the heads lie in the face of `s` spanned by its vertices in `X`
  have hfull := h₁.full hX hs
  set σ := s.filter (· ∈ X)
  have hσne : σ.Nonempty := by
    obtain ⟨v, hv⟩ := hH
    have hvX := (Finset.mem_filter.1 hv).2
    have hvs := hts (subset_convexHull ℝ _ (Finset.mem_filter.1 hv).1)
    obtain ⟨w, hw⟩ := Finset.coe_nonempty.1 (Set.nonempty_of_mem (hfull.1 ⟨hvs, hvX⟩) |>
      fun h => (convexHull_nonempty_iff.1 h))
    exact ⟨w, hw⟩
  have hσ : σ ∈ L₁.faces := L₁.down_closed hs (Finset.filter_subset _ _) hσne
  obtain ⟨s₀, hs₀, hσs₀, hoσ⟩ := h₁.hull hσ
  have hσX := hfull.2
  obtain ⟨y, hy⟩ := openS_nonempty hσne
  refine ⟨s₀, hs₀, hX s₀ hs₀ ⟨y, hoσ hy, hσX (intrinsicInterior_subset hy)⟩, ?_, ?_⟩
  · intro v hv
    have hv' := Finset.mem_filter.1 hv
    exact hσs₀ (hfull.1 ⟨hts (subset_convexHull ℝ _ hv'.1), hv'.2⟩)
  · intro v hv
    have hv' := Finset.mem_filter.1 hv
    exact hσs₀ (hfull.1 ⟨hts' (subset_convexHull ℝ _ hv'.1), hv'.2⟩)

end AdmissiblePrescribable.PLGen
