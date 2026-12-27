module

public import TopComb.Polytopes.DiagramRealizations
public import TopComb.Polytopes.BooleanCoatoms
public import TopComb.Polytopes.SimpleForms
public import TopComb.Polytopes.SimplicialForms

/-!
# Simplicial and simple diagrams

* `TopComb.GeometricPolyhedralComplex.IsSimplicialDiagram`: the underlying set and all cells are
  simplices.
* `TopComb.GeometricPolyhedralComplex.IsSimpleDiagram Γ d`: every vertex of the underlying polytope
  lies in exactly `d` cells of dimension `d`, and every other vertex lies in exactly `d + 1` cells
  of dimension `d`.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.isSimplicialDiagram_iff`: **a diagram is simplicial
  if and only if all intervals below elements `≠ ⊤` of its face lattice are boolean.**
* `TopComb.GeometricPolyhedralComplex.IsDiagram.isSimpleDiagram_iff`: **a diagram is simple if and
  only if all intervals above elements `≠ ⊥` of its face lattice are boolean.**
* `TopComb.Polytopes.isSimplicialDiagram_schlegelDiagram_iff`,
  `TopComb.Polytopes.isSimpleDiagram_schlegelDiagram_iff`: **a Schlegel diagram of `P` is
  simplicial, respectively simple, if and only if the polytope `P` is.**
* `TopComb.GeometricPolyhedralComplex.IsDiagram.exists_coatom_of_covBy`: in the face lattice of a
  diagram every element of corank two lies below exactly two coatoms.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Definition 5.7 and the remarks after it.
-/

@[expose] public section

open Set Convex TopComb.Polytopes OrderDual

namespace TopComb.Polytopes

variable {X : Type*} [PartialOrder X]

/-- Coverings in an upper interval are coverings in the ordered set. -/
theorem covBy_Ici_iff {a : X} {x y : Set.Ici a} : x ⋖ y ↔ x.1 ⋖ y.1 :=
  ⟨fun h => ⟨h.1, fun z hz hz' => h.2 (c := ⟨z, x.2.trans hz.le⟩) hz hz'⟩,
    fun h => ⟨h.1, fun _ hz hz' => h.2 hz hz'⟩⟩

theorem isCoatom_Ici_iff [OrderTop X] {a : X} {x : Set.Ici a} : IsCoatom x ↔ IsCoatom x.1 := by
  rw [← covBy_top_iff, ← covBy_top_iff, covBy_Ici_iff]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
  {d : ℕ}

/-- **Lower covers of `c` above an atom `a`**, if the elements below `c` form the face lattice of a
polytope `K` of dimension `d ≥ 1`: there are at least `d` of them, with equality if and only if the
interval between `a` and `c` is boolean. -/
theorem ncard_covBy_of_faceLattice [OrderBot X] {a c : X} (ha : IsAtom a) (hac : a ≤ c)
    (hK : IsPolytope K) (hd : 1 ≤ d) (hdK : affineDim K = d) (e : Set.Iic c ≃o FaceLattice K) :
    d ≤ {r : Set.Ici a | r ⋖ ⟨c, hac⟩}.ncard ∧
      ({r : Set.Ici a | r ⋖ ⟨c, hac⟩}.ncard = d ↔
        IsBooleanPoset (Set.Iic (⟨c, hac⟩ : Set.Ici a))) := by
  obtain ⟨v, hv, hva⟩ := (isAtom_iff hK).1 ((e.isAtom_iff _).2 (ha.Iic hac))
  have hva' : e ⟨a, hac⟩ = vertexFace hK hv := Subtype.ext hva
  have h1 : {r : Set.Ici a | r ⋖ ⟨c, hac⟩}.ncard = {H | IsFacet K H ∧ v ∈ H}.ncard := by
    have key : ∀ r : Set.Iic c, r.1 ⋖ c ↔ IsFacet K (e r).1 := fun r => by
      rw [← isCoatom_iff_isFacet hK (hdK ▸ hd), e.isCoatom_iff, Set.Iic.isCoatom_iff]
    have key' : ∀ r : Set.Iic c, a ≤ r.1 ↔ v ∈ (e r).1 := fun r => by
      rw [← singleton_subset_iff, ← hva]
      exact (e.le_iff_le (x := ⟨a, hac⟩) (y := r)).symm
    refine ncard_congr (fun r hr => (e ⟨r.1, (covBy_Ici_iff.1 hr).le⟩).1) (fun r hr => ?_)
      (fun r s hr hs h => ?_) (fun H hH => ?_)
    · exact ⟨(key _).1 (covBy_Ici_iff.1 hr), (key' _).1 r.2⟩
    · exact Subtype.ext (congrArg (fun z : Set.Iic c => z.1) (e.injective (Subtype.ext h)))
    · have h2 : e (e.symm ⟨H, hH.1.1⟩) = ⟨H, hH.1.1⟩ := e.apply_symm_apply _
      refine ⟨⟨(e.symm ⟨H, hH.1.1⟩).1, (key' _).2 (h2.symm ▸ hH.2)⟩,
        covBy_Ici_iff.2 ((key _).2 (h2.symm ▸ hH.1)), congrArg Subtype.val h2⟩
  let e' : Set.Iic (⟨c, hac⟩ : Set.Ici a) ≃o Set.Ici (e ⟨a, hac⟩) :=
    { toFun := fun x => ⟨e ⟨x.1.1, x.2⟩, e.monotone (a := ⟨a, hac⟩) x.1.2⟩
      invFun := fun y => ⟨⟨(e.symm y.1).1, e.le_symm_apply.2 y.2⟩, (e.symm y.1).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext
        (congrArg (fun z : Set.Iic c => z.1) (e.symm_apply_apply ⟨x.1.1, x.2⟩)))
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} => e.le_iff_le (x := ⟨x.1.1, x.2⟩) (y := ⟨y.1.1, y.2⟩) }
  rw [h1, isBooleanPoset_congr e', hva', ← isSimpleVertex_iff_isBooleanPoset hK hv,
    isSimpleVertex_iff_ncard_facets hK hv, hdK]
  exact ⟨hdK ▸ affineDim_le_ncard_facets_vertex hK hv, Iff.rfl⟩

end TopComb.Polytopes

namespace TopComb.GeometricPolyhedralComplex

open DiagramLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Γ : GeometricPolyhedralComplex E} {d : ℕ}

/-- **A simplicial diagram**: the underlying set and all cells are simplices (G. M. Ziegler,
*Lectures on Polytopes*, Definition 5.7). -/
def IsSimplicialDiagram (Γ : GeometricPolyhedralComplex E) : Prop :=
  IsSimplex (⋃₀ Γ.cells) ∧ ∀ C ∈ Γ.cells, IsSimplex C

/-- **A simple diagram** of dimension `d`: every vertex of the underlying polytope lies in exactly
`d` cells of dimension `d`, and every other vertex of the complex lies in exactly `d + 1` cells of
dimension `d` (G. M. Ziegler, *Lectures on Polytopes*, Definition 5.7). -/
def IsSimpleDiagram (Γ : GeometricPolyhedralComplex E) (d : ℕ) : Prop :=
  (∀ v ∈ (⋃₀ Γ.cells).extremePoints ℝ, {C ∈ Γ.cells | v ∈ C ∧ affineDim C = d}.ncard = d) ∧
    ∀ v ∈ Γ.vertices, v ∉ (⋃₀ Γ.cells).extremePoints ℝ →
      {C ∈ Γ.cells | v ∈ C ∧ affineDim C = d}.ncard = d + 1

/-- The elements below a cell form its face lattice. -/
def iicOfFaceIso (G : Γ.FacePoset) : Set.Iic (ofFace G : DiagramLattice Γ) ≃o FaceLattice G.1 where
  toFun
    | ⟨ofFace H, h⟩ => FacePoset.iicOrderIso G ⟨H, h⟩
    | ⟨base, h⟩ => (h : False).elim
    | ⟨top, h⟩ => (h : False).elim
  invFun F := ⟨ofFace ((FacePoset.iicOrderIso G).symm F).1, ((FacePoset.iicOrderIso G).symm F).2⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    cases x with
    | ofFace H => rfl
    | base => exact (hx : False).elim
    | top => exact (hx : False).elim
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    cases x with
    | ofFace H =>
      cases y with
      | ofFace H' => exact Iff.rfl
      | base => exact (hy : False).elim
      | top => exact (hy : False).elim
    | base => exact (hx : False).elim
    | top => exact (hx : False).elim

variable [FiniteDimensional ℝ E]

/-- **The elements below the base of a diagram of positive dimension form the face lattice of the
underlying polytope.** -/
theorem IsDiagram.nonempty_iicBaseIso (h : Γ.IsDiagram d) (hd : 1 ≤ d) :
    ∃ e : Set.Iic (base : DiagramLattice Γ) ≃o FaceLattice (⋃₀ Γ.cells),
      ∀ G hG, (e ⟨ofFace G, hG⟩).1 = G.1 := by
  let g : Set.Iic (base : DiagramLattice Γ) → FaceLattice (⋃₀ Γ.cells) := fun x =>
    match x with
    | ⟨ofFace G, hG⟩ => ⟨G.1, (h.face_le_base_iff hd).1 hG⟩
    | ⟨base, _⟩ => ⊤
    | ⟨top, hx⟩ => (hx : False).elim
  have hg : ∀ x y, g x ≤ g y ↔ x ≤ y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    cases x with
    | ofFace G =>
      cases y with
      | ofFace H => exact Iff.rfl
      | base => exact iff_of_true le_top hx
      | top => exact (hy : False).elim
    | base =>
      cases y with
      | ofFace H =>
        refine iff_of_false (fun h' => ?_) not_base_le_face
        have h1 : H.1 = ⋃₀ Γ.cells := congrArg Subtype.val (top_le_iff.1 h')
        rcases H.2 with h2 | h2
        · exact (sUnion_cells_nonempty h.nonempty).ne_empty (h1.symm.trans h2)
        · exact h.sUnion_notMem hd (h1 ▸ h2)
      | base => exact iff_of_true le_rfl le_rfl
      | top => exact (hy : False).elim
    | top => exact (hx : False).elim
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff g hg) fun F => ?_, fun G hG => rfl⟩
  by_cases hF : F = ⊤
  · exact ⟨⟨base, le_refl (base : DiagramLattice Γ)⟩, hF.symm⟩
  · have h1 : F.1 = ∅ ∨ F.1 ∈ Γ.cells := F.1.eq_empty_or_nonempty.imp_right fun hne =>
      (h.mem_cells_and_subset_iff.2 ⟨F.2, hne, fun h' => hF (Subtype.ext h')⟩).1
    exact ⟨⟨ofFace ⟨F.1, h1⟩, (h.face_le_base_iff hd).2 F.2⟩, rfl⟩

/-- **The coatoms of the face lattice of a `d`-diagram** are the base and the cells of dimension
`d`. -/
theorem IsDiagram.isCoatom_ofFace_iff (h : Γ.IsDiagram d) {G : Γ.FacePoset} :
    IsCoatom (ofFace G : DiagramLattice Γ) ↔ G.1 ∈ Γ.cells ∧ affineDim G.1 = d := by
  constructor
  · intro hG
    have hGΓ : G.1 ∈ Γ.cells := G.2.resolve_left fun h0 => by
      have h1 : (ofFace G : DiagramLattice Γ) ≤ base := by
        rw [face_le_base, h0]
        exact empty_subset _
      rcases hG.le_iff.1 h1 with h2 | h2
      · exact base_ne_top h2
      · exact nomatch h2
    obtain ⟨C, hC, hGC, hdC⟩ :=
      exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hGΓ
    have h1 : (ofFace G : DiagramLattice Γ) ≤ ofFace (.ofCell ⟨C, hC⟩) := hGC
    rcases hG.le_iff.1 h1 with h2 | h2
    · exact nomatch h2
    · have h3 : C = G.1 := congrArg Subtype.val (DiagramLattice.ofFace.inj h2)
      exact ⟨hGΓ, (congrArg affineDim h3).symm.trans hdC⟩
  · rintro ⟨hG, hdG⟩
    refine ⟨face_ne_top G, fun x hx => ?_⟩
    cases x with
    | ofFace H =>
      have hGH : G.1 ⊆ H.1 := hx.1
      have hH : H.1 ∈ Γ.cells := H.2.resolve_left fun h0 =>
        (Γ.nonempty hG).ne_empty (subset_empty_iff.1 (hGH.trans h0.subset))
      have hne : G.1 ≠ H.1 := fun h' => hx.2 h'.symm.subset
      have h1 := affineDim_lt_of_isFace_ne (convex_of_mem hH)
        (Polytopes.isFace_of_subset (F := G.1) (G := H.1)
          (isFace_of_subset hG hH hGH) (isFace_self _) hGH) (Γ.nonempty hG) hne
      have h2 := (affineDim_mono (subset_sUnion_of_mem hH)).trans_eq h.affineDim_eq
      omega
    | base =>
      have h1 := h.mem_cells_and_subset_iff.1 ⟨hG, face_le_base.1 hx.1⟩
      have h2 := affineDim_lt_of_isFace_ne h.isPolytope.convex h1.1 h1.2.1 h1.2.2
      have := h.affineDim_eq
      omega
    | top => rfl

/-- Every element `≠ ⊤` lies below a coatom. -/
theorem IsDiagram.exists_coatom_ge (h : Γ.IsDiagram d) {x : DiagramLattice Γ} (hx : x ≠ ⊤) :
    ∃ c, IsCoatom c ∧ x ≤ c := by
  cases x with
  | ofFace G =>
    rcases G.2 with h0 | hG
    · refine ⟨base, isCoatom_base, ?_⟩
      rw [face_le_base, h0]
      exact empty_subset _
    · obtain ⟨C, hC, hGC, hdC⟩ :=
        exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hG
      exact ⟨ofFace (.ofCell ⟨C, hC⟩), h.isCoatom_ofFace_iff.2 ⟨hC, hdC⟩, hGC⟩
  | base => exact ⟨base, isCoatom_base, le_rfl⟩
  | top => exact (hx rfl).elim

/-- The elements below a coatom form the face lattice of a polytope of dimension `d`. -/
theorem IsDiagram.exists_polytope_of_isCoatom (h : Γ.IsDiagram d) (hd : 1 ≤ d)
    {c : DiagramLattice Γ} (hc : IsCoatom c) :
    ∃ K : Set E, IsPolytope K ∧ affineDim K = d ∧ Nonempty (Set.Iic c ≃o FaceLattice K) := by
  cases c with
  | ofFace G =>
    obtain ⟨h1, h2⟩ := h.isCoatom_ofFace_iff.1 hc
    exact ⟨G.1, Γ.isPolytope h1, h2, ⟨iicOfFaceIso G⟩⟩
  | base => exact ⟨_, h.isPolytope, h.affineDim_eq, ⟨(h.nonempty_iicBaseIso hd).choose⟩⟩
  | top => exact (hc.1 rfl).elim

/-- **Every element of corank two in the face lattice of a diagram of positive dimension lies below
exactly two coatoms.** -/
theorem IsDiagram.exists_coatom_of_covBy (h : Γ.IsDiagram d) (hd : 1 ≤ d) {c r : DiagramLattice Γ}
    (hc : IsCoatom c) (hr : r ⋖ c) : ∃ c', IsCoatom c' ∧ c' ≠ c ∧ r ≤ c' ∧
      ∀ b, IsCoatom b → r ≤ b → b = c ∨ b = c' := by
  have hcell : ∀ {C} (hC : C ∈ Γ.cells), affineDim C = d →
      IsCoatom (ofFace (.ofCell ⟨C, hC⟩) : DiagramLattice Γ) := fun hC hdC =>
    h.isCoatom_ofFace_iff.2 ⟨hC, hdC⟩
  have hext : ∀ {G : Γ.FacePoset} {C} (hC : C ∈ Γ.cells), G.1 = C →
      (ofFace G : DiagramLattice Γ) = ofFace (.ofCell ⟨C, hC⟩) := fun _ hG =>
    congrArg ofFace (Subtype.ext hG)
  cases c with
  | ofFace C =>
    obtain ⟨hC, hdC⟩ := h.isCoatom_ofFace_iff.1 hc
    cases r with
    | ofFace R =>
      have hRC : IsFacet C.1 R.1 :=
        (isCoatom_iff_isFacet (Γ.isPolytope hC) (hdC ▸ hd) (F := iicOfFaceIso C ⟨_, hr.le⟩)).1
          (((iicOfFaceIso C).isCoatom_iff _).2 (Set.Iic.isCoatom_iff.2 hr))
      have hR : R.1 ∈ Γ.cells := R.2.resolve_left hRC.2.1.ne_empty
      have hdR : affineDim R.1 + 1 = d := hRC.2.2.2.trans hdC
      by_cases hb : R.1 ⊆ ⋃₀ Γ.cells \ intrinsicInterior ℝ (⋃₀ Γ.cells)
      · refine ⟨base, isCoatom_base, fun h' => (nomatch h'), hb, fun b hbc hRb => ?_⟩
        cases b with
        | ofFace D =>
          obtain ⟨hD, hdD⟩ := h.isCoatom_ofFace_iff.1 hbc
          obtain ⟨h1, h2, h3⟩ := h.mem_cells_and_subset_iff.1 ⟨hR, hb⟩
          have h4 : IsFacet (⋃₀ Γ.cells) R.1 := ⟨h1, h2, h3, hdR.trans h.affineDim_eq.symm⟩
          exact .inl (congrArg ofFace (Subtype.ext
            (eq_of_isFacet_ridge h.affineDim_eq hR h4 hD hRb hdD hC hRC.1.subset hdC)))
        | base => exact .inr rfl
        | top => exact (hbc.1 rfl).elim
      · obtain ⟨C₁, hC₁, C₂, hC₂, hne, hR₁, hR₂, hd₁, hd₂⟩ :=
          exists_ne_of_ridge h.finite h.isPolytope h.affineDim_eq hR hdR hb
        have key : ∀ D ∈ Γ.cells, R.1 ⊆ D → affineDim D = d → D = C₁ ∨ D = C₂ :=
          fun D hD hRD hdD => eq_or_eq_of_ridge h.affineDim_eq hR hdR hC₁ hR₁ hd₁ hC₂ hR₂ hd₂ hne
            hD hRD hdD
        -- the other cell
        obtain ⟨C', hC', hRC', hdC', hne', key'⟩ : ∃ C' ∈ Γ.cells, R.1 ⊆ C' ∧ affineDim C' = d ∧
            C' ≠ C.1 ∧ ∀ D ∈ Γ.cells, R.1 ⊆ D → affineDim D = d → D = C.1 ∨ D = C' := by
          rcases key C.1 hC hRC.1.subset hdC with h1 | h1
          · exact ⟨C₂, hC₂, hR₂, hd₂, h1 ▸ hne.symm, h1 ▸ key⟩
          · exact ⟨C₁, hC₁, hR₁, hd₁, h1 ▸ hne, fun D hD hRD hdD => h1 ▸ (key D hD hRD hdD).symm⟩
        refine ⟨_, hcell hC' hdC', fun h' => hne' ?_, hRC', fun b hbc hRb => ?_⟩
        · exact congrArg Subtype.val (DiagramLattice.ofFace.inj h')
        · cases b with
          | ofFace D =>
            obtain ⟨hD, hdD⟩ := h.isCoatom_ofFace_iff.1 hbc
            exact (key' D.1 hD hRb hdD).imp (fun h' => congrArg ofFace (Subtype.ext h')) (hext hC')
          | base => exact (hb hRb).elim
          | top => exact (hbc.1 rfl).elim
    | base => exact (hr.le : False).elim
    | top => exact (hr.le : False).elim
  | base =>
    cases r with
    | ofFace R =>
      obtain ⟨e, he⟩ := h.nonempty_iicBaseIso hd
      have hRQ : IsFacet (⋃₀ Γ.cells) R.1 := by
        have h1 := (isCoatom_iff_isFacet h.isPolytope (h.affineDim_eq.symm ▸ hd)).1
          ((e.isCoatom_iff ⟨ofFace R, hr.le⟩).2 (Set.Iic.isCoatom_iff.2 hr))
        rwa [he] at h1
      have hR : R.1 ∈ Γ.cells := R.2.resolve_left hRQ.2.1.ne_empty
      obtain ⟨C, hC, hRC, hdC⟩ :=
        exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hR
      refine ⟨_, hcell hC hdC, fun h' => (nomatch h'), hRC, fun b hbc hRb => ?_⟩
      cases b with
      | ofFace D =>
        obtain ⟨hD, hdD⟩ := h.isCoatom_ofFace_iff.1 hbc
        exact .inr (hext hC (eq_of_isFacet_ridge h.affineDim_eq hR hRQ hD hRb hdD hC hRC hdC))
      | base => exact .inl rfl
      | top => exact (hbc.1 rfl).elim
    | base => exact (hr.ne rfl).elim
    | top => exact (hr.le : False).elim
  | top => exact (hc.1 rfl).elim

/-- Two different coatoms of the face lattice of a diagram have a greatest lower bound. -/
theorem IsDiagram.exists_isGLB_coatoms (h : Γ.IsDiagram d) {c c' : DiagramLattice Γ}
    (hc : IsCoatom c) (hc' : IsCoatom c') (hne : c' ≠ c) :
    ∃ m, m ≤ c ∧ m ≤ c' ∧ ∀ x, x ≤ c → x ≤ c' → x ≤ m := by
  -- a cell and the base
  have key : ∀ G : Γ.FacePoset, G.1 ∈ Γ.cells → ∃ m : DiagramLattice Γ, m ≤ ofFace G ∧ m ≤ base ∧
      ∀ x, x ≤ ofFace G → x ≤ base → x ≤ m := fun G hG => by
    have h1 := (h.isFace_inter G.1 hG).inter_of_subset (subset_sUnion_of_mem hG)
    rw [inter_eq_left.2 inter_subset_left] at h1
    refine ⟨ofFace ⟨_, G.mem_of_isFace h1⟩, inter_subset_left,
      inter_subset_right, fun x hx hx' => ?_⟩
    cases x with
    | ofFace H => exact subset_inter hx hx'
    | base => exact (hx : False).elim
    | top => exact (hx : False).elim
  cases c with
  | ofFace G =>
    obtain ⟨hG, -⟩ := h.isCoatom_ofFace_iff.1 hc
    cases c' with
    | ofFace H =>
      obtain ⟨hH, -⟩ := h.isCoatom_ofFace_iff.1 hc'
      refine ⟨ofFace ⟨_, G.mem_of_isFace (Γ.isFace_inter hG hH)⟩, inter_subset_left,
        inter_subset_right, fun x hx hx' => ?_⟩
      cases x with
      | ofFace K => exact subset_inter hx hx'
      | base => exact (hx : False).elim
      | top => exact (hx : False).elim
    | base => exact key G hG
    | top => exact (hc'.1 rfl).elim
  | base =>
    cases c' with
    | ofFace H =>
      obtain ⟨m, h1, h2, h3⟩ := key H (h.isCoatom_ofFace_iff.1 hc').1
      exact ⟨m, h2, h1, fun x hx hx' => h3 x hx' hx⟩
    | base => exact (hne rfl).elim
    | top => exact (hc'.1 rfl).elim
  | top => exact (hc.1 rfl).elim

/-- **The coatoms above an atom.** An atom of the face lattice of a `d`-diagram, `d ≥ 1`, lies below
exactly `d + 1` coatoms if and only if the interval above the atom is boolean. -/
theorem IsDiagram.ncard_coatoms_eq_iff (h : Γ.IsDiagram d) (hd : 1 ≤ d) {a : DiagramLattice Γ}
    (ha : IsAtom a) :
    {c | IsCoatom c ∧ a ≤ c}.ncard = d + 1 ↔ IsBooleanPoset (Set.Ici a) := by
  have := DiagramLattice.finite h.finite
  have hatop : a ≠ ⊤ := by
    rintro rfl
    exact nomatch (ha.2 base isCoatom_base.lt_top : base = (ofFace ⊥ : DiagramLattice Γ))
  have h1 : {c | IsCoatom c ∧ a ≤ c} = Subtype.val '' {c : Set.Ici a | IsCoatom c} := by
    ext c
    constructor
    · exact fun ⟨hc, hac⟩ => ⟨⟨c, hac⟩, isCoatom_Ici_iff.2 hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨isCoatom_Ici_iff.1 hc, c.2⟩
  rw [h1, ncard_image_of_injective _ Subtype.val_injective]
  have hcount : ∀ c : Set.Ici a, IsCoatom c → d ≤ {r | r ⋖ c}.ncard ∧
      ({r | r ⋖ c}.ncard = d ↔ IsBooleanPoset (Set.Iic c)) := fun c hc => by
    obtain ⟨K, hK, hdK, ⟨e⟩⟩ := h.exists_polytope_of_isCoatom hd (isCoatom_Ici_iff.1 hc)
    exact ncard_covBy_of_faceLattice ha c.2 hK hd hdK e
  have hbelow : ∀ x : Set.Ici a, x ≠ ⊤ → ∃ c, IsCoatom c ∧ x ≤ c := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := h.exists_coatom_ge (x := x.1) fun h' => hx (Subtype.ext h')
    exact ⟨⟨c, x.2.trans hxc⟩, isCoatom_Ici_iff.2 hc, hxc⟩
  refine ncard_coatoms_eq_iff_isBooleanPoset ?_ hbelow ?_ ?_ (fun c hc => (hcount c hc).1)
    fun c hc => (hcount c hc).2
  · obtain ⟨c, hc, -⟩ := hbelow ⟨a, le_refl a⟩ fun h' => hatop (congrArg Subtype.val h')
    exact ⟨c, hc⟩
  · intro c hc r hr
    obtain ⟨c', h2, h3, h4, h5⟩ :=
      h.exists_coatom_of_covBy hd (isCoatom_Ici_iff.1 hc) (covBy_Ici_iff.1 hr)
    exact ⟨⟨c', r.2.trans h4⟩, isCoatom_Ici_iff.2 h2, fun h' => h3 (congrArg Subtype.val h'), h4,
      fun b hb hrb => (h5 b (isCoatom_Ici_iff.1 hb) hrb).imp Subtype.ext Subtype.ext⟩
  · intro c c' hc hc' hne r hr hrc' x hxc hxc'
    obtain ⟨m, h2, h3, h4⟩ := h.exists_isGLB_coatoms (isCoatom_Ici_iff.1 hc)
      (isCoatom_Ici_iff.1 hc') fun h' => hne (Subtype.ext h')
    have hrm : r.1 ≤ m := h4 _ hr.le hrc'
    have hmc : m ≠ c.1 := by
      rintro rfl
      rcases (isCoatom_Ici_iff.1 hc).le_iff.1 h3 with h' | h'
      · exact (isCoatom_Ici_iff.1 hc').1 h'
      · exact hne (Subtype.ext h')
    have h5 : m = r.1 := ((covBy_Ici_iff.1 hr).eq_or_eq hrm h2).resolve_right hmc
    exact (h4 x.1 hxc hxc').trans h5.le

/-- The number of the coatoms above a vertex: the cells of dimension `d` that contain the vertex,
and the base if the vertex is a vertex of the underlying polytope. -/
theorem IsDiagram.ncard_coatoms_ofFace (h : Γ.IsDiagram d) (hd : 1 ≤ d) {v : E}
    (hv : {v} ∈ Γ.cells) [Decidable (v ∈ (⋃₀ Γ.cells).extremePoints ℝ)] :
    {c | IsCoatom c ∧ (ofFace (.ofCell ⟨{v}, hv⟩) : DiagramLattice Γ) ≤ c}.ncard =
      {C ∈ Γ.cells | v ∈ C ∧ affineDim C = d}.ncard +
        if v ∈ (⋃₀ Γ.cells).extremePoints ℝ then 1 else 0 := by
  have := DiagramLattice.finite h.finite
  set S := {c | IsCoatom c ∧ (ofFace (.ofCell ⟨{v}, hv⟩) : DiagramLattice Γ) ≤ c}
  have h1 : {C ∈ Γ.cells | v ∈ C ∧ affineDim C = d}.ncard = (S \ {base}).ncard := by
    refine ncard_congr (fun C hC => ofFace (.ofCell ⟨C, hC.1⟩)) (fun C hC => ?_)
      (fun C D hC hD hCD => ?_) fun c hc => ?_
    · exact ⟨⟨h.isCoatom_ofFace_iff.2 ⟨hC.1, hC.2.2⟩, singleton_subset_iff.2 hC.2.1⟩,
        fun h' => nomatch h'⟩
    · exact congrArg Subtype.val (DiagramLattice.ofFace.inj hCD)
    · obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
      cases c with
      | ofFace G =>
        obtain ⟨hG, hdG⟩ := h.isCoatom_ofFace_iff.1 hc1
        exact ⟨G.1, ⟨hG, singleton_subset_iff.1 hc2, hdG⟩, rfl⟩
      | base => exact (hc3 rfl).elim
      | top => exact (hc1.1 rfl).elim
  have h2 : base ∈ S ↔ v ∈ (⋃₀ Γ.cells).extremePoints ℝ := by
    rw [h.mem_extremePoints_iff hd, mem_vertices_iff]
    refine ⟨fun h' => ⟨hv, (singleton_subset_iff.1 h'.2).2⟩, fun h' => ⟨isCoatom_base, ?_⟩⟩
    exact singleton_subset_iff.2 ⟨⟨{v}, hv, rfl⟩, h'.2⟩
  rw [h1]
  split_ifs with hve
  · exact (ncard_sdiff_singleton_add_one (h2.2 hve) (toFinite _)).symm
  · rw [sdiff_singleton_eq_self (fun h' => hve (h2.1 h')), add_zero]

/-- **Simple diagrams in terms of the face lattice**: a diagram of positive dimension is simple if
and only if all intervals above elements `≠ ⊥` of its face lattice are boolean (G. M. Ziegler,
*Lectures on Polytopes*, Section 5.3). -/
theorem IsDiagram.isSimpleDiagram_iff (h : Γ.IsDiagram d) (hd : 1 ≤ d) :
    Γ.IsSimpleDiagram d ↔ ∀ x : DiagramLattice Γ, x ≠ ⊥ → IsBooleanPoset (Set.Ici x) := by
  classical
  have h1 : Γ.IsSimpleDiagram d ↔ ∀ (v : E) (hv : {v} ∈ Γ.cells),
      IsBooleanPoset (Set.Ici (ofFace (.ofCell ⟨{v}, hv⟩) : DiagramLattice Γ)) := by
    have h2 : ∀ (v : E) (hv : {v} ∈ Γ.cells),
        IsBooleanPoset (Set.Ici (ofFace (.ofCell ⟨{v}, hv⟩) : DiagramLattice Γ)) ↔
        {C ∈ Γ.cells | v ∈ C ∧ affineDim C = d}.ncard +
          (if v ∈ (⋃₀ Γ.cells).extremePoints ℝ then 1 else 0) = d + 1 := fun v hv => by
      rw [← h.ncard_coatoms_eq_iff hd (isAtom_ofFace_singleton hv), h.ncard_coatoms_ofFace hd hv]
    constructor
    · intro hs v hv
      rw [h2]
      split_ifs with hve
      · rw [hs.1 v hve]
      · rw [hs.2 v (mem_vertices_iff.2 hv) hve]
    · refine fun hs => ⟨fun v hv => ?_, fun v hv hve => ?_⟩
      · have := (h2 v _).1 (hs v (mem_vertices_iff.1 ((h.mem_extremePoints_iff hd).1 hv).1))
        rw [ite_eq_left hv] at this
        omega
      · have := (h2 v _).1 (hs v (mem_vertices_iff.1 hv))
        rwa [ite_eq_right hve] at this
  rw [h1]
  constructor
  · intro hs x hx
    obtain ⟨v, hv, hvx⟩ : ∃ (v : E) (hv : ({v} : Set E) ∈ Γ.cells),
        (ofFace (.ofCell ⟨{v}, hv⟩) : DiagramLattice Γ) ≤ x := by
      cases x with
      | ofFace G =>
        have hG : G.1 ∈ Γ.cells := G.2.resolve_left fun h0 =>
          hx (congrArg ofFace (Subtype.ext h0))
        obtain ⟨v, hvG, hv⟩ := exists_singleton_mem_cells hG
        exact ⟨v, hv, singleton_subset_iff.2 hvG⟩
      | base =>
        obtain ⟨v, hv, -⟩ := exists_extremePoint_mem h.isPolytope (isFace_self _)
          (sUnion_cells_nonempty h.nonempty)
        have hv' := (h.mem_extremePoints_iff hd).1 hv
        have hvΓ := mem_vertices_iff.1 hv'.1
        exact ⟨v, hvΓ, singleton_subset_iff.2 ⟨⟨{v}, hvΓ, rfl⟩, hv'.2⟩⟩
      | top =>
        obtain ⟨C, hC⟩ := h.nonempty
        obtain ⟨v, -, hv⟩ := exists_singleton_mem_cells hC
        exact ⟨v, hv, le_top⟩
    exact ((hs v hv).Ici ⟨x, hvx⟩).congr (orderIsoIciIci _)
  · exact fun hs v hv => hs _ (isAtom_ofFace_singleton hv).1

/-- **Simplicial diagrams in terms of the face lattice**: a diagram of positive dimension is
simplicial if and only if all intervals below elements `≠ ⊤` of its face lattice are boolean (G. M.
Ziegler, *Lectures on Polytopes*, Section 5.3). -/
theorem IsDiagram.isSimplicialDiagram_iff (h : Γ.IsDiagram d) (hd : 1 ≤ d) :
    Γ.IsSimplicialDiagram ↔ ∀ x : DiagramLattice Γ, x ≠ ⊤ → IsBooleanPoset (Set.Iic x) := by
  obtain ⟨e, -⟩ := h.nonempty_iicBaseIso hd
  constructor
  · rintro ⟨h1, h2⟩ x hx
    cases x with
    | ofFace G =>
      rw [isBooleanPoset_congr (iicOfFaceIso G)]
      rcases G.2 with h0 | hG
      · rw [h0]
        exact (isSimplex_of_affineDim_le_one isPolytope_empty (by simp)).isBooleanPoset
      · exact (h2 _ hG).isBooleanPoset
    | base => exact h1.isBooleanPoset.congr e.symm
    | top => exact (hx rfl).elim
  · refine fun hs => ⟨(isSimplex_iff_isBooleanPoset h.isPolytope).2 ((hs base base_ne_top).congr e),
      fun C hC => (isSimplex_iff_isBooleanPoset (Γ.isPolytope hC)).2 ?_⟩
    exact (hs _ (face_ne_top (.ofCell ⟨C, hC⟩))).congr (iicOfFaceIso (.ofCell ⟨C, hC⟩))

end TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

open GeometricPolyhedralComplex DiagramLattice TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set E} {y : E}

/-- **The Schlegel diagram of `P` is simplicial if and only if `P` is simplicial** (G. M. Ziegler,
*Lectures on Polytopes*, Section 5.3). -/
theorem isSimplicialDiagram_schlegelDiagram_iff (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) : (schlegelDiagram hP hF hy).IsSimplicialDiagram ↔ IsSimplicial P := by
  have hcell : ∀ G : (deletedFaceComplex hP hF).cells,
      IsSimplex (schlegelOrderIso hP hF hy G).1 ↔ IsSimplex G.1 := fun G => by
    let e := FacePoset.congr (schlegelOrderIso hP hF hy)
    have h1 : e (.ofCell G) = .ofCell (schlegelOrderIso hP hF hy G) := FacePoset.congr_ofCell _ G
    have h2 := ((FacePoset.iicOrderIso (.ofCell G)).symm.trans (orderIsoIic e (.ofCell G))).trans
      (FacePoset.iicOrderIso (e (.ofCell G)))
    rw [h1] at h2
    exact (isSimplex_iff_of_orderIso (hP.of_isFace G.2.1)
      ((schlegelDiagram hP hF hy).isPolytope (schlegelOrderIso hP hF hy G).2) h2).symm
  rw [isSimplicial_iff_isSimplex hP, IsSimplicialDiagram, sUnion_cells_schlegelDiagram hP hF hy]
  constructor
  · rintro ⟨h1, h2⟩ G hG hGP
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact isSimplex_of_affineDim_le_one isPolytope_empty (by simp)
    by_cases hGF : G = F
    · exact hGF ▸ h1
    · exact (hcell ⟨G, hG, hne, hGP, hGF⟩).1 (h2 _ (Subtype.prop _))
  · refine fun h => ⟨h F hF.1 hF.2.2.1, fun C hC => ?_⟩
    obtain ⟨G, hG⟩ := (schlegelOrderIso hP hF hy).surjective ⟨C, hC⟩
    have h1 := (hcell G).2 (h G.1 G.2.1 G.2.2.2.1)
    rwa [hG] at h1

/-- **The Schlegel diagram of `P` is simple if and only if `P` is simple**, for polytopes of
dimension `d + 1 ≥ 2` (G. M. Ziegler, *Lectures on Polytopes*, Section 5.3). -/
theorem isSimpleDiagram_schlegelDiagram_iff {d : ℕ} (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) (hd : 1 ≤ d) (hdP : affineDim P = d + 1) :
    (schlegelDiagram hP hF hy).IsSimpleDiagram d ↔ IsSimple P := by
  rw [(isDiagram_schlegelDiagram hP hF hy hdP).isSimpleDiagram_iff hd,
    isSimple_iff_isBooleanPoset hP,
    ← (schlegelLatticeIso hP hF hy).toEquiv.forall_congr_right]
  exact forall_congr' fun x => imp_congr
    (not_congr (map_eq_bot_iff (schlegelLatticeIso hP hF hy)).symm)
    (isBooleanPoset_congr (orderIsoIci (schlegelLatticeIso hP hF hy) x))

end TopComb.Polytopes
