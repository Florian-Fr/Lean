module

public import TopComb.Polytopes.CompleteGraphs
public import TopComb.Polytopes.CyclicTypes
public import TopComb.Polytopes.DiagramRealizations
public import TopComb.Polytopes.NonpolytopalDiagrams
public import TopComb.Polytopes.SimpleForms

/-!
# Diagrams in space whose cells are pairwise adjacent

* `TopComb.Polytopes.affineDim_inter_of_isNeighborly`: **if `P` is combinatorially polar to a
  `2`-neighborly polytope, then any two facets of `P` have a common facet.**
* `TopComb.GeometricPolyhedralComplex.affineDim_inter_of_latticeIso`: the same for the cells of
  greatest dimension of a diagram with the face lattice of `P`.
* `TopComb.Polytopes.exists_isSchlegel_pairwise_adjacent`: **for every `n ≥ 5` a polar of the cyclic
  polytope `C₄(n)` has a simple Schlegel diagram in space.** It has `n - 1` cells of dimension
  three, and any two of them have a common facet.
* `TopComb.Polytopes.exists_isSchlegel_not_colorable`: **for every `k` there is a simple Schlegel
  diagram in space whose cells of dimension three cannot be colored with `k` colors** such that
  cells with a common facet have different colors.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 5.3.
-/

@[expose] public section

open Set Convex OrderDual TopComb.PolytopeTverberg TopComb.Polytope

namespace TopComb.Polytopes

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {P : Set V} {Q : Set W}

/-- **Two facets of a polytope that is combinatorially polar to a `2`-neighborly polytope have a
common facet**: their intersection has codimension two. -/
theorem affineDim_inter_of_isNeighborly (hP : IsPolytope P) (hQ : IsPolytope Q)
    (hQP : IsCombinatoriallyPolar Q P) (hQn : IsNeighborly Q 2) {F G : Set V} (hF : IsFacet P F)
    (hG : IsFacet P G) (hFG : F ≠ G) (hd : 2 ≤ affineDim P) :
    (F ∩ G).Nonempty ∧ affineDim (F ∩ G) + 2 = affineDim P := by
  classical
  obtain ⟨e⟩ := hQP
  have hd' : 1 ≤ affineDim P := by omega
  have key : ∀ {F}, IsFacet P F → ∃ (v : W) (hv : IsFace Q {v}) (hF : IsFace P F),
      e ⟨{v}, hv⟩ = toDual ⟨F, hF⟩ := fun {F} hF => by
    obtain ⟨v, -, hv⟩ := (isFacet_orderIso_dual_iff hQ hP hd' e (e.symm (toDual ⟨F, hF.1⟩))).1 (by
      rw [e.apply_symm_apply]
      exact hF)
    have hv' : IsFace Q {v} := hv ▸ (e.symm (toDual ⟨F, hF.1⟩)).2
    refine ⟨v, hv', hF.1, ?_⟩
    rw [← e.apply_symm_apply (toDual ⟨F, hF.1⟩)]
    exact congrArg e (Subtype.ext hv.symm)
  obtain ⟨v, hv, hF1, hev⟩ := key hF
  obtain ⟨w, hw, hG1, hew⟩ := key hG
  have hvw : v ≠ w := by
    rintro rfl
    exact hFG (congrArg Subtype.val (toDual.injective (hev.symm.trans hew)))
  have hS : IsFace Q (segment ℝ v w) := by
    have h1 := hQn {v, w} (by
      rw [Finset.coe_pair]
      rintro x (rfl | rfl)
      exacts [(isFace_singleton_iff hQ).1 hv, (isFace_singleton_iff hQ).1 hw]) Finset.card_le_two
    rwa [Finset.coe_pair, convexHull_pair] at h1
  let S : FaceLattice Q := ⟨segment ℝ v w, hS⟩
  let K : FaceLattice P := ⟨F ∩ G, hF.1.inter hG.1⟩
  have h1 : ofDual (e S) = K := by
    refine le_antisymm (subset_inter ?_ ?_) ?_
    · have h2 : e ⟨{v}, hv⟩ ≤ e S := e.monotone (singleton_subset_iff.2 (left_mem_segment ℝ v w))
      rw [hev] at h2
      exact h2
    · have h2 : e ⟨{w}, hw⟩ ≤ e S := e.monotone (singleton_subset_iff.2 (right_mem_segment ℝ v w))
      rw [hew] at h2
      exact h2
    · have h2 : (⟨{v}, hv⟩ : FaceLattice Q) ≤ e.symm (toDual K) := by
        rw [e.le_symm_apply, hev]
        exact inter_subset_left (s := F) (t := G)
      have h3 : (⟨{w}, hw⟩ : FaceLattice Q) ≤ e.symm (toDual K) := by
        rw [e.le_symm_apply, hew]
        exact inter_subset_right (s := F) (t := G)
      have h4 : S ≤ e.symm (toDual K) :=
        ((e.symm (toDual K)).2.convex hQ.convex).segment_subset (h2 rfl) (h3 rfl)
      exact e.le_symm_apply.1 h4
  have h2 := faceRank_add_faceRank_of_orderIso_dual hQ hP e S
  have h3 : faceRank S.1 = 2 := by
    rw [faceRank_of_nonempty (F := segment ℝ v w) ⟨v, left_mem_segment ℝ v w⟩,
      affineDim_segment hvw]
  have h4 : faceRank P = affineDim P + 1 := faceRank_of_nonempty (hF.2.1.mono hF.1.subset)
  have h5 : (ofDual (e S)).1 = F ∩ G := congrArg Subtype.val h1
  rw [h3, h4, h5] at h2
  have h6 : (F ∩ G).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h'
    rw [h', faceRank_empty] at h2
    omega
  rw [faceRank_of_nonempty h6] at h2
  exact ⟨h6, by omega⟩

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice Polytopes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Γ : GeometricPolyhedralComplex E} {P : Set V} {d : ℕ}

/-- **Two cells of greatest dimension of a diagram** with the face lattice of a polytope, any two
facets of which have a common facet, have a common facet. -/
theorem IsDiagram.affineDim_inter_of_latticeIso (h : Γ.IsDiagram d) (hP : IsPolytope P)
    (hd : 1 ≤ affineDim P) (φ : DiagramLattice Γ ≃o FaceLattice P)
    (hadj : ∀ F G, IsFacet P F → IsFacet P G → F ≠ G →
      (F ∩ G).Nonempty ∧ affineDim (F ∩ G) + 2 = affineDim P) {C D : Set E} (hC : C ∈ Γ.cells)
    (hD : D ∈ Γ.cells) (hdC : affineDim C = d) (hdD : affineDim D = d) (hCD : C ≠ D) :
    C ∩ D ∈ Γ.cells ∧ affineDim (C ∩ D) + 2 = affineDim P := by
  have hco : ∀ {C} (hC : C ∈ Γ.cells), affineDim C = d → IsFacet P (φ (cellElement hC)).1 :=
    fun hC hdC => isFacet_latticeIso hP hd φ (h.isCoatom_ofFace_iff.2 ⟨hC, hdC⟩)
  have hFC := hco hC hdC
  have hFD := hco hD hdD
  have hne : (φ (cellElement hC)).1 ≠ (φ (cellElement hD)).1 := fun h' =>
    hCD (congrArg Subtype.val (DiagramLattice.ofFace.inj (φ.injective (Subtype.ext h'))))
  obtain ⟨h1, h2⟩ := hadj _ _ hFC hFD hne
  let K : FaceLattice P := ⟨_, hFC.1.inter hFD.1⟩
  have hKC : φ.symm K ≤ cellElement hC := φ.symm_apply_le.2 (inter_subset_left
    (s := (φ (cellElement hC)).1) (t := (φ (cellElement hD)).1))
  have hKD : φ.symm K ≤ cellElement hD := φ.symm_apply_le.2 (inter_subset_right
    (s := (φ (cellElement hC)).1) (t := (φ (cellElement hD)).1))
  obtain ⟨H, hH⟩ : ∃ H, φ.symm K = ofFace H := by
    cases hx : φ.symm K with
    | ofFace H => exact ⟨H, rfl⟩
    | base => exact (hx ▸ hKC : (base : DiagramLattice Γ) ≤ cellElement hC).elim
    | top => exact (hx ▸ hKC : (top : DiagramLattice Γ) ≤ cellElement hC).elim
  have hKH : K = φ (ofFace H) := by rw [← hH, φ.apply_symm_apply]
  rw [hH] at hKC hKD
  have hHΓ : H.1 ∈ Γ.cells := H.2.resolve_left fun h0 => by
    have h3 : H = ⊥ := Subtype.ext h0
    rw [h3, ← bot_eq, φ.map_bot] at hKH
    exact h1.ne_empty (congrArg Subtype.val hKH)
  have hHC : H.1 = C ∩ D := by
    refine Subset.antisymm (subset_inter hKC hKD) ?_
    let I : Γ.FacePoset := (.ofCell ⟨C, hC⟩ : Γ.FacePoset) ⊓ .ofCell ⟨D, hD⟩
    have h3 : (ofFace I : DiagramLattice Γ) ≤ cellElement hC := inf_le_left (α := Γ.FacePoset)
    have h4 : (ofFace I : DiagramLattice Γ) ≤ cellElement hD := inf_le_right (α := Γ.FacePoset)
    have h5 : φ (ofFace I) ≤ K := subset_inter (φ.monotone h3) (φ.monotone h4)
    rw [hKH] at h5
    exact φ.le_iff_le.1 h5
  have h3 := affineDim_cellElement hP φ hHΓ
  have h4 : (φ (cellElement hHΓ)).1 = (φ (cellElement hC)).1 ∩ (φ (cellElement hD)).1 :=
    (congrArg Subtype.val hKH).symm
  rw [h4] at h3
  rw [← hHC, ← h3]
  exact ⟨hHΓ, h2⟩

/-- In the situation of the preceding theorem the intersection of two cells of dimension
`d = dim P - 1` is a facet of both. -/
theorem IsDiagram.isFacet_inter_of_latticeIso (h : Γ.IsDiagram d) (hP : IsPolytope P)
    (hd : 1 ≤ affineDim P) (φ : DiagramLattice Γ ≃o FaceLattice P)
    (hadj : ∀ F G, IsFacet P F → IsFacet P G → F ≠ G →
      (F ∩ G).Nonempty ∧ affineDim (F ∩ G) + 2 = affineDim P) (hdP : affineDim P = d + 1)
    {C D : Set E} (hC : C ∈ Γ.cells) (hD : D ∈ Γ.cells) (hdC : affineDim C = d)
    (hdD : affineDim D = d) (hCD : C ≠ D) :
    C ∩ D ∈ Γ.cells ∧ IsFacet C (C ∩ D) ∧ IsFacet D (C ∩ D) := by
  obtain ⟨h1, h2⟩ := h.affineDim_inter_of_latticeIso hP hd φ hadj hC hD hdC hdD hCD
  have hne := Γ.nonempty h1
  refine ⟨h1, ⟨Γ.isFace_inter hC hD, hne, fun h' => ?_, by omega⟩,
    ⟨inter_comm C D ▸ Γ.isFace_inter hD hC, hne, fun h' => ?_, by omega⟩⟩
  · rw [h'] at h2
    omega
  · rw [h'] at h2
    omega

/-- **The number of the cells of greatest dimension of a diagram** with the face lattice of a
polytope is the number of the facets minus one. -/
theorem IsDiagram.ncard_cells_add_one_of_latticeIso (h : Γ.IsDiagram d) (hP : IsPolytope P)
    (hd : 1 ≤ affineDim P) (φ : DiagramLattice Γ ≃o FaceLattice P) :
    {C ∈ Γ.cells | affineDim C = d}.ncard + 1 = {F | IsFacet P F}.ncard := by
  have hbase : IsFacet P (φ base).1 := isFacet_latticeIso hP hd φ isCoatom_base
  have hfin : {F | IsFacet P F}.Finite := hP.finite_faces.subset fun F hF => hF.1
  have h1 : {C ∈ Γ.cells | affineDim C = d}.ncard = ({F | IsFacet P F} \ {(φ base).1}).ncard := by
    refine ncard_congr (fun C hC => (φ (cellElement hC.1)).1) ?_ ?_ ?_
    · intro C hC
      refine ⟨isFacet_latticeIso hP hd φ (h.isCoatom_ofFace_iff.2 hC), fun h' => ?_⟩
      exact nomatch φ.injective (Subtype.ext h')
    · intro C D hC hD h'
      exact congrArg Subtype.val (DiagramLattice.ofFace.inj (φ.injective (Subtype.ext h')))
    · rintro F ⟨hF, hF'⟩
      have h2 : IsCoatom (φ.symm ⟨F, hF.1⟩) :=
        (φ.symm.isCoatom_iff _).2 ((isCoatom_iff_isFacet hP hd).2 hF)
      have h3 : φ (φ.symm ⟨F, hF.1⟩) = ⟨F, hF.1⟩ := φ.apply_symm_apply _
      cases hx : φ.symm ⟨F, hF.1⟩ with
      | ofFace G =>
        rw [hx] at h2 h3
        exact ⟨G.1, h.isCoatom_ofFace_iff.1 h2, congrArg Subtype.val h3⟩
      | base =>
        rw [hx] at h3
        exact (hF' (congrArg Subtype.val h3).symm).elim
      | top =>
        rw [hx] at h2
        exact (h2.1 rfl).elim
  rw [h1, ncard_sdiff_singleton_add_one hbase hfin]

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

open GeometricPolyhedralComplex

/-- **A polar of a cyclic polytope of dimension four** with `N + 1` vertices is a simple polytope
with `N + 1` facets, any two of which have a common face of dimension two. -/
theorem polar_cyclicPolytope_four {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (hN : 4 ≤ N)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Set V}
    (hP : IsPolytope P) (h : IsCombinatoriallyPolar (cyclicPolytope 4 t) P) :
    affineDim P = 4 ∧ IsSimple P ∧ {F | IsFacet P F}.ncard = N + 1 ∧
      ∀ F G, IsFacet P F → IsFacet P G → F ≠ G → (F ∩ G).Nonempty ∧ affineDim (F ∩ G) = 2 := by
  have hC := isPolytope_cyclicPolytope 4 t
  have hdC : affineDim (cyclicPolytope 4 t) = 4 :=
    FaceNumbers.finrank_vectorSpan_hull_cyclicPts ht hN
  have hdP : affineDim P = 4 := (h.affineDim_eq hC hP).symm.trans hdC
  refine ⟨hdP, (h.isSimplicial_iff hC hP).1 (FaceNumbers.isSimplicial_hull_cyclicPts ht), ?_,
    fun F G hF hG hFG => ?_⟩
  · rw [← ncard_extremePoints_cyclicPolytope ht (D := 4) (by norm_num)]
    obtain ⟨e⟩ := h
    symm
    refine ncard_congr (fun v hv => (ofDual (e ⟨{v}, (isFace_singleton_iff hC).2 hv⟩)).1) ?_ ?_ ?_
    · exact fun v hv => (isFacet_orderIso_dual_iff hC hP (by omega) e _).2 ⟨v, hv, rfl⟩
    · intro v w hv hw h'
      exact singleton_injective
        (congrArg Subtype.val (e.injective (ofDual.injective (Subtype.ext h'))))
    · intro F hF
      obtain ⟨v, hv, hvF⟩ := (isFacet_orderIso_dual_iff hC hP (by omega) e
        (e.symm (toDual ⟨F, hF.1⟩))).1 (by rw [e.apply_symm_apply]; exact hF)
      refine ⟨v, hv, ?_⟩
      have h1 : (⟨{v}, (isFace_singleton_iff hC).2 hv⟩ : FaceLattice (cyclicPolytope 4 t)) =
        e.symm (toDual ⟨F, hF.1⟩) := Subtype.ext hvF.symm
      change (ofDual (e _)).1 = F
      rw [h1, e.apply_symm_apply]
      rfl
  · have h1 := affineDim_inter_of_isNeighborly hP hC h
      (isNeighborly_cyclicPolytope ht (by norm_num))
      hF hG hFG (by omega)
    exact ⟨h1.1, by omega⟩

/-- **A simple Schlegel diagram in space with pairwise adjacent cells.** For every `n ≥ 5` there is
a simple polytope `P` of dimension four, combinatorially polar to the cyclic polytopes `C₄(n)`, with
a Schlegel diagram in space. The diagram has `n - 1` cells of dimension three, and the intersection
of any two of them is a common facet. -/
theorem exists_isSchlegel_pairwise_adjacent {n : ℕ} (hn : 5 ≤ n) :
    ∃ Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)), Γ.IsSchlegel ∧ Γ.IsDiagram 3 ∧
      Γ.IsSimpleDiagram 3 ∧ {C ∈ Γ.cells | affineDim C = 3}.ncard = n - 1 ∧
      (∀ C ∈ Γ.cells, ∀ D ∈ Γ.cells, affineDim C = 3 → affineDim D = 3 → C ≠ D →
        C ∩ D ∈ Γ.cells ∧ IsFacet C (C ∩ D) ∧ IsFacet D (C ∩ D)) ∧
      ∀ t : Fin (n - 1 + 1) → ℝ, StrictMono t →
        Nonempty (DiagramLattice Γ ≃o (FaceLattice (cyclicPolytope 4 t))ᵒᵈ) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 4 ≤ N := by omega
  let t₀ : Fin (N + 1) → ℝ := fun i => i
  have ht₀ : StrictMono t₀ := fun i j hij => Nat.cast_lt.2 hij
  have hC := isPolytope_cyclicPolytope 4 t₀
  have hCne : (cyclicPolytope 4 t₀).Nonempty := (range_nonempty _).convexHull
  obtain ⟨P, hP, -, -, hpol⟩ := exists_isCombinatoriallyPolar hC hCne
  obtain ⟨hd, hs, hcard, hadj⟩ := polar_cyclicPolytope_four ht₀ hN hP hpol
  obtain ⟨F, hF⟩ : {F | IsFacet P F}.Nonempty := by
    refine nonempty_of_ncard_ne_zero ?_
    omega
  obtain ⟨Γ, hΓ, hdΓ, φ, -⟩ := exists_isSchlegel_of_isFacet (E := EuclideanSpace ℝ (Fin 3)) hP hF
    (by rw [hd, finrank_euclideanSpace_fin])
  have hdΓ' : affineDim (⋃₀ Γ.cells) = 3 := by omega
  have hD := hΓ.isDiagram
  rw [hdΓ'] at hD
  refine ⟨Γ, hΓ, hD, ?_, ?_, fun C hCΓ D hDΓ hdC hdD hCD => ?_, fun t ht => ?_⟩
  · rw [hD.isSimpleDiagram_iff (by norm_num)]
    intro x hx
    exact (isBooleanPoset_congr (orderIsoIci φ x)).2 ((isSimple_iff_isBooleanPoset hP).1 hs (φ x)
      fun h' => hx ((map_eq_bot_iff φ).1 h'))
  · have := hD.ncard_cells_add_one_of_latticeIso hP (by omega) φ
    rw [hcard] at this
    omega
  · exact hD.isFacet_inter_of_latticeIso hP (by omega) φ (fun F G hF hG hFG => by
      rw [hd, (hadj F G hF hG hFG).2]
      exact ⟨(hadj F G hF hG hFG).1, rfl⟩) hd hCΓ hDΓ hdC hdD hCD
  · obtain ⟨e⟩ := hpol
    obtain ⟨e', -⟩ := exists_orderIso_cyclicPolytope (d := 4) ht ht₀ (by norm_num) hN
    exact ⟨(φ.trans ((OrderIso.dualDual _).trans e.symm.dual)).trans e'.symm.dual⟩

/-- **No bound for the number of colors.** For every `k` there is a simple Schlegel diagram in space
such that for every coloring of its cells of dimension three with `k` colors two different cells
with a common facet have the same color. -/
theorem exists_isSchlegel_not_colorable (k : ℕ) :
    ∃ Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)), Γ.IsSchlegel ∧ Γ.IsDiagram 3 ∧
      Γ.IsSimpleDiagram 3 ∧ ∀ color : Set (EuclideanSpace ℝ (Fin 3)) → Fin k,
        ∃ C ∈ Γ.cells, ∃ D ∈ Γ.cells, affineDim C = 3 ∧ affineDim D = 3 ∧ C ≠ D ∧
          IsFacet C (C ∩ D) ∧ IsFacet D (C ∩ D) ∧ color C = color D := by
  obtain ⟨Γ, h1, h2, h3, h4, h5, -⟩ := exists_isSchlegel_pairwise_adjacent
    (n := k + 5) (Nat.le_add_left 5 k)
  refine ⟨Γ, h1, h2, h3, fun color => ?_⟩
  obtain ⟨C, hC, D, hD, hne, hcol⟩ := exists_ne_map_eq_of_ncard_lt_of_maps_to
    (s := {C ∈ Γ.cells | affineDim C = 3}) (t := (univ : Set (Fin k))) (f := color)
    (by rw [h4, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    fun _ _ => mem_univ _
  obtain ⟨-, h6, h7⟩ := h5 C hC.1 D hD.1 hC.2 hD.2 hne
  exact ⟨C, hC.1, D, hD.1, hC.2, hD.2, hne, h6, h7, hcol⟩

end TopComb.Polytopes
