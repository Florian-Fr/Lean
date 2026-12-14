module

public import TopComb.Unknot.OpenFace

@[expose] public section

/-!
# Vertical collapses between envelopes of graph pieces

Zeeman's prismwise collapses (*Seminar on combinatorial topology*, Ch. IV, proof of Lemma 20) in
the form used twice in the proof of Lemma 20.

Work in `F × ℝ`, with `ℝ` vertical. A **graph piece** is the graph of a continuous affine
function `g : F → ℝ` over a cell `D ⊆ Q`. For a finite family of pieces, `under Q lo D g` is the
set of points `(y, t)` with `y ∈ Q` and `lo ≤ t ≤ g j y` for some piece `j` over `y`: the region
between the level `lo` and the upper envelope of the pieces.

`collapses_under`: let `(D, g)` ("bottom pieces") and `(E, f)` ("top pieces") be finite
families of graph pieces over a cell `Q`, the bottom ones `≥ lo` and covering `Q`, and let `Y`
be closed. If
`under Q lo D g ⊆ Y` and `under Q lo E f \ under Q lo D g` misses `Y`, then
`Y ∪ under Q lo E f ↘ Y`.

Uses:
* `I^q ↘ base ∪ ↓X`: the top piece is the top of the cube, the bottom pieces are the base and the
  simplices of `X`;
* Zeeman's `T ↘ Lᵢ`: the top pieces are the simplices of `abḂ`, the bottom pieces are the base
  and the simplices of `Kᵢ`.

**Proof.** Triangulate `Q` adapted to all pieces and to all pairwise comparison half-spaces
(`exists_isSubdivision_adapted`). On each simplex `s` one bottom piece and one top piece
dominate the others (`exists_dominating`). This gives affine envelopes `bot s ≤ top s`
(`exists_sweep_under`, shared with the annotated sweep `TopComb.L20Contact.chainC_under`). Then
`collapses_prismComplex` applies to the prisms between them over the simplices where they
differ.
-/

noncomputable section

open Set Finset Geometry TauCeti

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The region between the level `lo` and the upper envelope of a family of graph pieces. -/
def under {J : Type*} (Q : Set F) (lo : ℝ) (D : J → Set F) (g : J → F →ᴬ[ℝ] ℝ) :
    Set (F × ℝ) :=
  {q | q.1 ∈ Q ∧ lo ≤ q.2 ∧ ∃ j, q.1 ∈ D j ∧ q.2 ≤ g j q.1}

/-! ### Adapted triangulations -/

/-- A triangulation of a cell adapted to finitely many convex polyhedra: a simplex whose open face
meets one of them lies in it. -/
theorem exists_triangulation_adapted [FiniteDimensional ℝ F] {Q : Set F} (hQ : IsConvexCell Q)
    {ι : Type*} [Finite ι] {H : ι → Set F} (hH : ∀ i, IsConvexPolyhedron (H i)) :
    ∃ L : SimplicialComplex ℝ F, L.faces.Finite ∧ L.space = Q ∧
      ∀ s ∈ L.faces, ∀ i, (openHull s ∩ H i).Nonempty → convexHull ℝ (s : Set F) ⊆ H i := by
  obtain ⟨K, hKf, hKQ⟩ := hQ.isCompactPolyhedron
  obtain ⟨L, hLK, hLf, hadapt, -⟩ := exists_isSubdivision_adapted (F := ℝ) hKf hH
    (X := univ) (f := (Empty.elim : Empty → F → ℝ)) (fun m => m.elim)
  refine ⟨L, hLf, hLK.space_eq.trans hKQ, fun s hs i hi => hadapt s hs i ?_⟩
  obtain ⟨y, hy, hyH⟩ := hi
  exact ⟨y, openFace_subset_intrinsicInterior (L.indep hs) hy, hyH⟩

/-! ### Dominating functions on a simplex -/

/-- An affine function `≥ 0` on a simplex vanishing at a point of its open face vanishes on the
simplex. -/
theorem le_zero_on_convexHull_of_eq_zero [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) {u : F →ᵃ[ℝ] ℝ}
    (hu : ∀ y ∈ convexHull ℝ (s : Set F), 0 ≤ u y) {y₀ : F} (hy₀ : y₀ ∈ openHull s)
    (h₀ : u y₀ = 0) : ∀ y ∈ convexHull ℝ (s : Set F), u y ≤ 0 := by
  refine le_on_convexHull fun v hv => ?_
  by_contra hpos
  push Not at hpos
  have := lt_on_openFace_of_exists_vertex_lt hs (f := -u) (c := 0)
    (fun w hw => by simpa using hu w (subset_convexHull ℝ _ hw)) ⟨v, hv, by simpa using hpos⟩ hy₀
  simp [h₀] at this

theorem nonempty_openFace [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) (hne : s.Nonempty) : (openHull s).Nonempty := by
  rw [openFace_eq_intrinsicInterior hs]
  obtain ⟨v, hv⟩ := hne
  exact Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) ⟨v, subset_convexHull ℝ _ hv⟩

/-- **A dominating function.** On a simplex adapted to all comparison half-spaces of a finite
nonempty family of affine functions, one member of the family dominates all others on the whole
simplex. -/
theorem exists_dominating [FiniteDimensional ℝ F] {s : Finset F}
    (hs : AffineIndependent ℝ ((↑) : s → F)) (hne : s.Nonempty) {ι : Type*} (T : Finset ι)
    (hT : T.Nonempty) (u : ι → F →ᴬ[ℝ] ℝ)
    (hcmp : ∀ i ∈ T, ∀ j ∈ T, (openHull s ∩ {y | u i y ≤ u j y}).Nonempty →
      ∀ y ∈ convexHull ℝ (s : Set F), u i y ≤ u j y) :
    ∃ i ∈ T, ∀ j ∈ T, ∀ y ∈ convexHull ℝ (s : Set F), u j y ≤ u i y := by
  obtain ⟨y₀, hy₀⟩ := nonempty_openFace hs hne
  obtain ⟨i, hiT, hmax⟩ := T.exists_max_image (fun j => u j y₀) hT
  refine ⟨i, hiT, fun j hjT y hy => ?_⟩
  by_cases hji : u j y₀ < u i y₀
  · -- `u i ≤ u j` fails at `y₀`, so the other comparison holds on the simplex
    have : (openHull s ∩ {y | u j y ≤ u i y}).Nonempty := ⟨y₀, hy₀, hji.le⟩
    exact hcmp j hjT i hiT this y hy
  · have heq : u j y₀ = u i y₀ := le_antisymm (hmax j hjT) (not_lt.1 hji)
    have hle : ∀ y ∈ convexHull ℝ (s : Set F), u i y ≤ u j y :=
      hcmp i hiT j hjT ⟨y₀, hy₀, heq.ge⟩
    have := le_zero_on_convexHull_of_eq_zero hs
      (u := (u j).toAffineMap - (u i).toAffineMap)
      (fun y hy => by simpa using hle y hy) hy₀ (by simp [heq]) y hy
    simpa using this

/-! ### The vertical collapse -/

/-- A point of `Q` lies in the open face of a simplex of a triangulation of `Q`. -/
theorem exists_mem_openFace_of_space {L : SimplicialComplex ℝ F} {y : F} (hy : y ∈ L.space) :
    ∃ s ∈ L.faces, y ∈ openHull s := by
  obtain ⟨t, ht, hyt⟩ := L.mem_space_iff.1 hy
  obtain ⟨s, hst, hne, hs⟩ := exists_mem_openFace hyt
  exact ⟨s, L.down_closed ht hst hne, hs⟩

/-- **The sweep below the top pieces** (the common preparation of `collapses_under` and
`TopComb.L20Contact.chainC_under`). Let `(D, g)` and `(E, f)` be finite families of graph pieces
over a cell `Q`, the bottom ones `≥ lo` and covering `Q`, and let `Y` contain `under Q lo D g`
and miss `under Q lo E f \ under Q lo D g`. Then `Y ∪ under Q lo E f` is `Y` together with the
prisms `cell (β s) (γ s) s` over a finite set `A` of simplices of a triangulation `L` of `Q`,
satisfying the hypotheses of `collapses_prismComplex`; the bottoms `β s` are `≥ lo` and each top
`γ s` is one of the top pieces `f l`, over a simplex inside `E l`. -/
theorem exists_sweep_under [FiniteDimensional ℝ F] {Q : Set F} (hQ : IsConvexCell Q) (lo : ℝ)
    {J M : Type*} [Finite J] [Finite M] (D : J → Set F) (g : J → F →ᴬ[ℝ] ℝ)
    (E : M → Set F) (f : M → F →ᴬ[ℝ] ℝ) (hD : ∀ j, IsConvexCell (D j))
    (hE : ∀ l, IsConvexCell (E l))
    (hglo : ∀ j, ∀ y ∈ D j, lo ≤ g j y)
    (hcov : ∀ y ∈ Q, ∃ j, y ∈ D j) {Y : Set (F × ℝ)}
    (hunder : under Q lo D g ⊆ Y) (hdisj : (under Q lo E f \ under Q lo D g) ∩ Y = ∅) :
    ∃ (L : SimplicialComplex ℝ F) (A : Set (Finset F)) (β γ : Finset F → F →ᵃ[ℝ] ℝ),
      A.Finite ∧ A ⊆ L.faces ∧ Y ∪ under Q lo E f = Y ∪ ⋃ s ∈ A, cell (β s) (γ s) s ∧
      (∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), β s y ≤ γ s y) ∧
      (∀ s ∈ A, ∀ y ∈ openHull s, β s y < γ s y) ∧
      (∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), (y, β s y) ∈ Y) ∧
      (∀ s ∈ A, ∀ q ∈ cell (β s) (γ s) s, q.1 ∉ openHull s →
        q ∈ Y ∪ ⋃ (s' ∈ A) (_ : s'.card < s.card), cell (β s') (γ s') s') ∧
      (∀ s ∈ A, ∀ q ∈ cell (β s) (γ s) s, q.1 ∈ openHull s → β s q.1 < q.2 → q ∉ Y) ∧
      (∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), lo ≤ β s y) ∧
      (∀ s ∈ A, ∃ l, convexHull ℝ (s : Set F) ⊆ E l ∧ γ s = (f l).toAffineMap) := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite M
  -- degenerate cases: no top pieces, or no bottom pieces (then `Q` is empty)
  have hempty : (¬ Nonempty M ∨ ¬ Nonempty J) → under Q lo E f = ∅ := by
    rintro h
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨hq, _, l, _⟩ => ?_
    rcases h with h | h
    · exact h ⟨l⟩
    · obtain ⟨j, -⟩ := hcov q.1 hq
      exact h ⟨j⟩
  by_cases hMJ : Nonempty M ∧ Nonempty J
  swap
  · refine ⟨⊥, ∅, fun _ => 0, fun _ => 0, ?_⟩
    simp [hempty (by tauto)]
  obtain ⟨_, _⟩ := hMJ
  -- all pieces as one family
  let u : J ⊕ M → F →ᴬ[ℝ] ℝ := Sum.elim g f
  let dom : J ⊕ M → Set F := Sum.elim D E
  let H : ((J ⊕ M) × (J ⊕ M)) ⊕ (J ⊕ M) → Set F :=
    Sum.elim (fun p => {y | u p.1 y ≤ u p.2 y}) dom
  have hH : ∀ i, IsConvexPolyhedron (H i) := by
    rintro (⟨a, b⟩ | (j | l))
    · have : {y | u a y ≤ u b y} = {y | (u a - u b) y ≤ 0} := by
        ext y
        simp
      simp only [H, Sum.elim_inl]
      rw [this]
      exact isConvexPolyhedron_setOf_le _
    · exact (hD j).1
    · exact (hE l).1
  obtain ⟨L, hLf, hLQ, hadapt⟩ := exists_triangulation_adapted hQ hH
  have hsQ : ∀ s ∈ L.faces, convexHull ℝ (s : Set F) ⊆ Q := fun s hs =>
    hLQ ▸ L.convexHull_subset_space hs
  have hcmp : ∀ s ∈ L.faces, ∀ a b : J ⊕ M,
      (openHull s ∩ {y | u a y ≤ u b y}).Nonempty →
        ∀ y ∈ convexHull ℝ (s : Set F), u a y ≤ u b y :=
    fun s hs a b h y hy => hadapt s hs (Sum.inl (a, b)) h hy
  have hdomD : ∀ s ∈ L.faces, ∀ j, ∀ y ∈ openHull s, y ∈ D j →
      convexHull ℝ (s : Set F) ⊆ D j :=
    fun s hs j y hy hyD => hadapt s hs (Sum.inr (Sum.inl j)) ⟨y, hy, hyD⟩
  have hdomE : ∀ s ∈ L.faces, ∀ l, ∀ y ∈ openHull s, y ∈ E l →
      convexHull ℝ (s : Set F) ⊆ E l :=
    fun s hs l y hy hyE => hadapt s hs (Sum.inr (Sum.inr l)) ⟨y, hy, hyE⟩
  -- dominating bottom piece on each simplex
  have hbotex : ∀ s ∈ L.faces, ∃ jb, convexHull ℝ (s : Set F) ⊆ D jb ∧
      ∀ j, convexHull ℝ (s : Set F) ⊆ D j → ∀ y ∈ convexHull ℝ (s : Set F), g j y ≤ g jb y := by
    intro s hs
    have hne := L.nonempty_of_mem_faces hs
    obtain ⟨y₀, hy₀⟩ := nonempty_openFace (L.indep hs) hne
    obtain ⟨j₀, hj₀⟩ := hcov y₀ (hsQ s hs (openFace_subset s hy₀))
    let T := Finset.univ.filter fun j => convexHull ℝ (s : Set F) ⊆ D j
    have hT : T.Nonempty := ⟨j₀, by simpa [T] using hdomD s hs j₀ y₀ hy₀ hj₀⟩
    obtain ⟨jb, hjbT, hjb⟩ := exists_dominating (L.indep hs) hne T hT g
      (fun i _ j _ h y hy => hcmp s hs (Sum.inl i) (Sum.inl j) h y hy)
    exact ⟨jb, by simpa [T] using hjbT, fun j hj => hjb j (by simpa [T] using hj)⟩
  have htopex : ∀ s ∈ L.faces, (∃ l, convexHull ℝ (s : Set F) ⊆ E l) → ∃ lt,
      convexHull ℝ (s : Set F) ⊆ E lt ∧
      ∀ l, convexHull ℝ (s : Set F) ⊆ E l → ∀ y ∈ convexHull ℝ (s : Set F), f l y ≤ f lt y := by
    intro s hs ⟨l₀, hl₀⟩
    have hne := L.nonempty_of_mem_faces hs
    let T := Finset.univ.filter fun l => convexHull ℝ (s : Set F) ⊆ E l
    have hT : T.Nonempty := ⟨l₀, by simpa [T] using hl₀⟩
    obtain ⟨lt, hltT, hlt⟩ := exists_dominating (L.indep hs) hne T hT f
      (fun i _ j _ h y hy => hcmp s hs (Sum.inr i) (Sum.inr j) h y hy)
    exact ⟨lt, by simpa [T] using hltT, fun l hl => hlt l (by simpa [T] using hl)⟩
  choose! jb hjbD hjb using hbotex
  choose! lt hltE hlt using htopex
  let HasTop : Finset F → Prop := fun s => ∃ l, convexHull ℝ (s : Set F) ⊆ E l
  let β : Finset F → F →ᵃ[ℝ] ℝ := fun s => (g (jb s)).toAffineMap
  let γ : Finset F → F →ᵃ[ℝ] ℝ := fun s => (f (lt s)).toAffineMap
  let A : Set (Finset F) := {s | s ∈ L.faces ∧ HasTop s ∧ ∃ v ∈ s, β s v < γ s v}
  -- bottoms and tops are `≥ lo`
  have hβlo : ∀ s ∈ L.faces, ∀ y ∈ convexHull ℝ (s : Set F), lo ≤ β s y := fun s hs y hy =>
    hglo _ y (hjbD s hs hy)
  -- the envelopes over open faces
  have hunderD : ∀ s ∈ L.faces, ∀ y ∈ openHull s, ∀ t,
      (y, t) ∈ under Q lo D g ↔ lo ≤ t ∧ t ≤ β s y := by
    intro s hs y hy t
    have hyc := openFace_subset s hy
    constructor
    · rintro ⟨-, hlo, j, hyD, hjt⟩
      exact ⟨hlo, hjt.trans (hjb s hs j (hdomD s hs j y hy hyD) y hyc)⟩
    · rintro ⟨hlo, ht⟩
      exact ⟨hsQ s hs hyc, hlo, jb s, hjbD s hs hyc, ht⟩
  have hunderE : ∀ s ∈ L.faces, ∀ y ∈ openHull s, ∀ t,
      (y, t) ∈ under Q lo E f ↔ lo ≤ t ∧ HasTop s ∧ t ≤ γ s y := by
    intro s hs y hy t
    have hyc := openFace_subset s hy
    constructor
    · rintro ⟨-, hlo, l, hyE, hlt'⟩
      have hl := hdomE s hs l y hy hyE
      exact ⟨hlo, ⟨l, hl⟩, hlt'.trans (hlt s hs ⟨l, hl⟩ l hl y hyc)⟩
    · rintro ⟨hlo, htop, ht⟩
      exact ⟨hsQ s hs hyc, hlo, lt s, hltE s hs htop hyc, ht⟩
  -- monotonicity under passing to a face
  have hβmono : ∀ s ∈ L.faces, ∀ s' ⊆ s, s' ∈ L.faces → ∀ y ∈ convexHull ℝ (s' : Set F),
      β s y ≤ β s' y := fun s hs s' hs's hs' y hy =>
    hjb s' hs' (jb s) ((convexHull_mono (Finset.coe_subset.2 hs's)).trans (hjbD s hs)) y hy
  have hγmono : ∀ s ∈ L.faces, HasTop s → ∀ s' ⊆ s, s' ∈ L.faces →
      ∀ y ∈ convexHull ℝ (s' : Set F), HasTop s' ∧ γ s y ≤ γ s' y := by
    intro s hs htop s' hs's hs' y hy
    have hsub := (convexHull_mono (Finset.coe_subset.2 hs's)).trans (hltE s hs htop)
    exact ⟨⟨lt s, hsub⟩, hlt s' hs' ⟨lt s, hsub⟩ (lt s) hsub y hy⟩
  -- on active simplices, bottom ≤ top, strictly on the open face
  have hle : ∀ s ∈ A, ∀ y ∈ convexHull ℝ (s : Set F), β s y ≤ γ s y := by
    rintro s ⟨hs, htop, v, hv, hvlt⟩
    by_cases h : (openHull s ∩ {y | u (Sum.inl (jb s)) y ≤ u (Sum.inr (lt s)) y}).Nonempty
    · exact hcmp s hs _ _ h
    · exfalso
      obtain ⟨y₀, hy₀⟩ := nonempty_openFace (L.indep hs) (L.nonempty_of_mem_faces hs)
      have h' : (openHull s ∩ {y | u (Sum.inr (lt s)) y ≤ u (Sum.inl (jb s)) y}).Nonempty := by
        refine ⟨y₀, hy₀, ?_⟩
        by_contra hc
        exact h ⟨y₀, hy₀, show u (Sum.inl (jb s)) y₀ ≤ u (Sum.inr (lt s)) y₀ from (not_le.1 hc).le⟩
      have := hcmp s hs _ _ h' v (subset_convexHull ℝ _ hv)
      exact absurd this (not_le.2 hvlt)
  have hlt' : ∀ s ∈ A, ∀ y ∈ openHull s, β s y < γ s y := by
    intro s hsA y hy
    obtain ⟨hs, -, v, hv, hvlt⟩ := id hsA
    have := lt_on_openFace_of_exists_vertex_lt (L.indep hs) (f := β s - γ s) (c := 0)
      (fun w hw => by simpa using hle s hsA w (subset_convexHull ℝ _ hw))
      ⟨v, hv, by simpa using hvlt⟩ hy
    simpa using this
  -- the cells cover `under E` outside `Y`
  have hcover : Y ∪ under Q lo E f = Y ∪ ⋃ s ∈ A, cell (β s) (γ s) s := by
    apply Set.Subset.antisymm
    · rintro q (hq | hq)
      · exact Or.inl hq
      · by_cases hqY : q ∈ Y
        · exact Or.inl hqY
        right
        obtain ⟨s, hs, hy⟩ := exists_mem_openFace_of_space (hLQ ▸ hq.1 : q.1 ∈ L.space)
        obtain ⟨hlo, htop, htq⟩ := (hunderE s hs q.1 hy q.2).1 hq
        have hbq : β s q.1 < q.2 := by
          by_contra hc
          exact hqY (hunder ((hunderD s hs q.1 hy q.2).2 ⟨hlo, not_lt.1 hc⟩))
        have hsA : s ∈ A := by
          refine ⟨hs, htop, ?_⟩
          by_contra hc
          push Not at hc
          have := ge_on_convexHull (f := β s - γ s) (c := 0) (fun v hv => by
            simpa using hc v hv) q.1 (openFace_subset s hy)
          simp only [FunLike.coe_sub, Pi.sub_apply, sub_nonneg] at this
          linarith
        exact mem_iUnion₂.2 ⟨s, hsA, openFace_subset s hy, hbq.le, htq⟩
    · rintro q (hq | hq)
      · exact Or.inl hq
      · obtain ⟨s, hsA, hqc⟩ := mem_iUnion₂.1 hq
        obtain ⟨hs, htop, -⟩ := hsA
        exact Or.inr ⟨hsQ s hs hqc.1, (hβlo s hs q.1 hqc.1).trans hqc.2.1, lt s,
          hltE s hs htop hqc.1, hqc.2.2⟩
  refine ⟨L, A, β, γ, hLf.subset fun s hs => hs.1, fun s hs => hs.1, hcover, hle, hlt', ?_, ?_,
    ?_, fun s hsA y hy => hβlo s hsA.1 y hy, fun s hsA => ⟨lt s, hltE s hsA.1 hsA.2.1, rfl⟩⟩
  · -- bottoms lie in `under D ⊆ Y`
    intro s hsA y hy
    exact hunder ⟨hsQ s hsA.1 hy, hβlo s hsA.1 y hy, jb s, hjbD s hsA.1 hy, le_rfl⟩
  · -- walls
    intro s hsA q hq hqo
    obtain ⟨hs, htop, -⟩ := hsA
    obtain ⟨s', hs's, hne', hy'⟩ := exists_mem_openFace hq.1
    have hs' : s' ∈ L.faces := L.down_closed hs hs's hne'
    have hss' : s' ≠ s := by
      rintro rfl
      exact hqo hy'
    have hyc' := openFace_subset s' hy'
    obtain ⟨htop', hγ'⟩ := hγmono s hs htop s' hs's hs' q.1 hyc'
    by_cases hqb : q.2 ≤ β s' q.1
    · left
      exact hunder ((hunderD s' hs' q.1 hy' q.2).2
        ⟨(hβlo s hs q.1 hq.1).trans hq.2.1, hqb⟩)
    · right
      push Not at hqb
      have hsA' : s' ∈ A := by
        refine ⟨hs', htop', ?_⟩
        by_contra hc
        push Not at hc
        have := ge_on_convexHull (f := β s' - γ s') (c := 0) (fun v hv => by
          simpa using hc v hv) q.1 hyc'
        simp only [FunLike.coe_sub, Pi.sub_apply, sub_nonneg] at this
        linarith [hq.2.2]
      refine mem_iUnion₂.2 ⟨s', hsA', mem_iUnion.2 ⟨?_, hyc', hqb.le, hq.2.2.trans hγ'⟩⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs's, hss'⟩)
  · -- free parts miss `Y`
    intro s hsA q hq hy hbq hqY
    obtain ⟨hs, htop, -⟩ := hsA
    have hqE : q ∈ under Q lo E f :=
      (hunderE s hs q.1 hy q.2).2 ⟨(hβlo s hs q.1 hq.1).trans hq.2.1, htop, hq.2.2⟩
    have hqD : q ∉ under Q lo D g := fun h =>
      absurd ((hunderD s hs q.1 hy q.2).1 h).2 (not_le.2 hbq)
    exact (hdisj.subset ⟨⟨hqE, hqD⟩, hqY⟩ : q ∈ (∅ : Set (F × ℝ)))

/-- **Vertical collapse (Zeeman's prismwise collapse).** Let `(D, g)` and `(E, f)` be finite
families of graph pieces over a cell `Q`, the bottom ones `≥ lo` and covering `Q`. Let
`Y` be closed with `under Q lo D g ⊆ Y` and `(under Q lo E f \ under Q lo D g) ∩ Y = ∅`. Then
`Y ∪ under Q lo E f ↘ Y`. -/
theorem collapses_under [FiniteDimensional ℝ F] {Q : Set F} (hQ : IsConvexCell Q) (lo : ℝ)
    {J M : Type*} [Finite J] [Finite M] (D : J → Set F) (g : J → F →ᴬ[ℝ] ℝ)
    (E : M → Set F) (f : M → F →ᴬ[ℝ] ℝ) (hD : ∀ j, IsConvexCell (D j)) (hE : ∀ l, IsConvexCell (E l))
    (hglo : ∀ j, ∀ y ∈ D j, lo ≤ g j y)
    (hcov : ∀ y ∈ Q, ∃ j, y ∈ D j) {Y : Set (F × ℝ)} (hY : IsClosed Y)
    (hunder : under Q lo D g ⊆ Y) (hdisj : (under Q lo E f \ under Q lo D g) ∩ Y = ∅) :
    Collapses (Y ∪ under Q lo E f) Y := by
  obtain ⟨L, A, β, γ, hAfin, hA, hcover, hle, hlt, hbot, hwall, hfree, -, -⟩ :=
    exists_sweep_under hQ lo D g E f hD hE hglo hcov hunder hdisj
  rw [hcover]
  exact collapses_prismComplex L A hAfin hA β γ hY hle hlt hbot hwall hfree

end TopComb
