module

public import TopComb.CohenMacaulay.Sphere
public import TopComb.ComplexPolytopes.Complexification
public import TopComb.ComplexPolytopes.GradedFamilies
public import TopComb.Polytopes.Eulerian
public import PaperLib.Analysis.PolyhedralBanach.FacePoly

/-!
# The complexification of a real convex polytope

Let `P` be a full-dimensional convex polytope in `ℝ^n`. The complexifications of the affine spans of
its faces, with the empty set, form a complex polytope in `ℂ^n` with the face lattice of `P`. If `P`
is a regular polytope, this is a regular complex polytope.

* `TopComb.ComplexPolytopes.complexification`: the family of the complexified affine spans of the
  faces of `P`.
* `TopComb.ComplexPolytopes.isComplexPolytope_complexification`,
  `TopComb.ComplexPolytopes.isRegularComplexPolytope_complexification`: it is a complex polytope,
  and regular if `P` is regular.
* `TopComb.ComplexPolytopes.complexificationIso`: its poset of faces is the face lattice of `P`.
* `TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_complexification`: **the flag complex is
  homotopy Cohen–Macaulay**. It is a combinatorial sphere, by the theorem of Bruggesser and Mani.
-/

@[expose] public section

open Convex Module PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TopComb.Polytopes

namespace TopComb.ComplexPolytopes

variable {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}

/-- **The complexification of a convex polytope**: the complexifications of the affine spans of the
faces of `P`. The empty face gives the empty set. -/
def complexification (P : Set (EuclideanSpace ℝ (Fin n))) :
    Set (AffineSubspace ℂ (EuclideanSpace ℂ (Fin n))) :=
  {A | ∃ F, IsFace P F ∧ A = complexify (affineSpan ℝ F)}

/-- A point of `P` in the affine span of a face is in the face. -/
theorem mem_of_mem_affineSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F : Set E}
    (hF : IsFace P F) {x : E} (hx : x ∈ P) (h : x ∈ affineSpan ℝ F) : x ∈ F := by
  have hne : F.Nonempty := (affineSpan_nonempty ℝ).1 ⟨x, h⟩
  obtain ⟨l, hl⟩ := hF hne
  obtain ⟨y, hy⟩ := hne
  have hle : affineSpan ℝ F ≤ (AffineSubspace.mk' (l y) (⊥ : Submodule ℝ ℝ)).comap
      l.toLinearMap.toAffineMap := by
    refine affineSpan_le.2 fun z hz => ?_
    rw [hl] at hy hz
    have h : l z = l y := le_antisymm (hy.2 z hz.1) (hz.2 y hy.1)
    change l z ∈ AffineSubspace.mk' (l y) (⊥ : Submodule ℝ ℝ)
    rw [h]
    exact AffineSubspace.self_mem_mk' _ _
  have h₁ : l x = l y := by
    have h₂ : l x ∈ AffineSubspace.mk' (l y) (⊥ : Submodule ℝ ℝ) := hle h
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at h₂
    exact h₂
  rw [hl] at hy ⊢
  exact ⟨hx, fun z hz => (hy.2 z hz).trans_eq h₁.symm⟩

theorem affineSpan_le_affineSpan_iff {F G : FaceLattice P} :
    affineSpan ℝ F.1 ≤ affineSpan ℝ G.1 ↔ F ≤ G :=
  ⟨fun h _ hx => mem_of_mem_affineSpan G.2 (F.2.subset hx) (h (subset_affineSpan ℝ _ hx)),
    fun h => affineSpan_mono ℝ h⟩

theorem nonempty_of_isFullDimensional (hd : IsFullDimensional P) : P.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  rw [isFullDimensional_iff, AffineSubspace.span_empty] at hd
  exact AffineSubspace.bot_ne_top ℝ _ _ hd

theorem faceRank_eq_of_isFullDimensional (hd : IsFullDimensional P) : faceRank P = n + 1 := by
  rw [faceRank_of_nonempty (nonempty_of_isFullDimensional hd),
    affineDim_eq_finrank_direction_affineSpan, (isFullDimensional_iff).1 hd,
    AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- The faces of the complexification, indexed by the face lattice of the polytope. -/
noncomputable def realFamily (hP : IsPolytope P) (hd : IsFullDimensional P) :
    GradedFamily (FaceLattice P) (EuclideanSpace ℂ (Fin n)) where
  toEmbedding := OrderEmbedding.ofMapLEIff (fun F => complexify (affineSpan ℝ F.1))
    fun _ _ => complexify_le_iff.trans affineSpan_le_affineSpan_iff
  rank F := faceRank F.1
  map_bot := by
    change complexify (affineSpan ℝ (∅ : Set _)) = ⊥
    rw [AffineSubspace.span_empty, complexify_bot]
  map_top := by
    change complexify (affineSpan ℝ P) = ⊤
    rw [(isFullDimensional_iff).1 hd, complexify_top]
  rank_bot := faceRank_empty
  rank_top := by
    change faceRank P = _
    rw [faceRank_eq_of_isFullDimensional hd, finrank_euclideanSpace_fin]
  rank_strictMono _ _ h := faceRank_lt hP h
  exists_between x y h hr := by
    by_contra! hcon
    have := faceRank_covBy hP ⟨h, fun {z} h₁ h₂ => hcon z h₁ h₂⟩
    omega

theorem faces_realFamily (hP : IsPolytope P) (hd : IsFullDimensional P) :
    (realFamily hP hd).faces = complexification P := by
  ext A
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.1, F.2, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨⟨F, hF⟩, rfl⟩

/-- The proper part of the face lattice of a polytope is homotopy Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_faceLattice [DecidableEq (FaceLattice P)] (hP : IsPolytope P) :
    IsHomotopyCohenMacaulay (orderComplex
      (Set.Ioo (⊥ : FaceLattice P) ⊤)).toPreAbstractSimplicialComplex := by
  classical
  rcases P.eq_empty_or_nonempty with hne | hne
  · have h (x : Set.Ioo (⊥ : FaceLattice P) ⊤) : False := by
      have h := x.2.1.trans x.2.2
      exact (FaceLattice.ne_bot_iff.1 h.ne').ne_empty hne
    intro σ _ τ hτ
    obtain ⟨x, -⟩ := (link (orderComplex _).toPreAbstractSimplicialComplex σ).isRelLowerSet_faces
      hτ |>.1
    exact (h x).elim
  rcases Nat.eq_zero_or_pos (affineDim P) with h0 | h0
  · intro σ _ τ hτ
    obtain ⟨x, -⟩ := (link (orderComplex _).toPreAbstractSimplicialComplex σ).isRelLowerSet_faces
      hτ |>.1
    have h₁ := faceRank_lt hP x.2.1
    have h₂ := faceRank_lt hP x.2.2
    rw [FaceLattice.coe_bot, faceRank_empty] at h₁
    rw [FaceLattice.coe_top, faceRank_of_nonempty hne] at h₂
    omega
  · have key (_ : DecidableEq (Set.Ioo (⊥ : FaceLattice P) ⊤)) {d : ℕ} (h : IsCombinatorialSphere
        (orderComplex (Set.Ioo (⊥ : FaceLattice P) ⊤)).toPreAbstractSimplicialComplex d) :
        IsHomotopyCohenMacaulay
          (orderComplex (Set.Ioo (⊥ : FaceLattice P) ⊤)).toPreAbstractSimplicialComplex :=
      isHomotopyCohenMacaulay_of_isCombinatorialSphere h
    have h := key _ (isCombinatorialSphere_Ioo hP (F := ⊥) (G := ⊤) (d := affineDim P - 1)
        (lt_of_le_of_ne bot_le fun h => hne.ne_empty (congrArg Subtype.val h).symm) (by
          rw [FaceLattice.coe_bot, FaceLattice.coe_top, faceRank_empty, faceRank_of_nonempty hne]
          omega))
    convert h

/-- **The complexification of a full-dimensional convex polytope is a complex polytope.** -/
theorem isComplexPolytope_complexification (hP : IsPolytope P) (hd : IsFullDimensional P) :
    IsComplexPolytope (complexification P) := by
  classical
  have := Fact.mk hP
  rw [← faces_realFamily hP hd]
  refine (realFamily hP hd).isComplexPolytope_of_isHomotopyCohenMacaulay (fun x y h hr => ?_)
    (isHomotopyCohenMacaulay_faceLattice hP)
  obtain ⟨u, v, huv, hoo⟩ := (Order.isThinPoset_iff_exists_Ioo_eq_pair.1
    (isThinPoset_faceLattice (P := P))) x y h.le (by
      rw [grade_faceLattice, grade_faceLattice]
      exact hr)
  exact ⟨u, v, huv, hoo.symm.subset (Set.mem_insert u {v}),
    hoo.symm.subset (Set.mem_insert_of_mem u rfl)⟩

/-- An isometry that maps the polytope onto itself permutes the faces. -/
noncomputable def faceLatticeIso (g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (hg : g '' P = P) : FaceLattice P ≃o FaceLattice P where
  toEquiv := Equiv.ofBijective
    (fun F => ⟨g '' F.1, by simpa only [AffineIsometryEquiv.coe_toAffineEquiv, hg] using
      (isFace_image_affineEquiv_iff g.toAffineEquiv P F.1).2 F.2⟩)
    ⟨fun F G h => Subtype.ext (Set.image_injective.2 g.injective (congrArg Subtype.val h)),
      fun G => by
        have h : g '' (g ⁻¹' G.1) = G.1 := Set.image_preimage_eq _ g.surjective
        refine ⟨⟨g ⁻¹' G.1, (isFace_image_affineEquiv_iff g.toAffineEquiv P _).1 ?_⟩,
          Subtype.ext h⟩
        rw [AffineIsometryEquiv.coe_toAffineEquiv, h, hg]
        exact G.2⟩
  map_rel_iff' := Set.image_subset_image_iff g.injective

/-- A maximal chain of the face lattice is a flag. -/
theorem isFlag_of_isMaxChain {C : Set (FaceLattice P)} (hC : IsMaxChain (· ≤ ·) C) :
    Convex.IsFlag P (Subtype.val '' C) := by
  refine ⟨?_, ?_, fun C' hC' hch hsub => ?_⟩
  · rintro _ ⟨F, -, rfl⟩
    exact F.2
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ h
    exact hC.1 hF hG fun h' => h (congrArg _ h')
  · have h := hC.2 (t := Subtype.val ⁻¹' C')
      (fun F hF G hG h => hch hF hG fun h' => h (Subtype.ext h'))
      fun F hF => hsub ⟨F, hF, rfl⟩
    rw [h]
    exact Set.image_preimage_eq_of_subset (hC'.trans Subtype.range_coe.symm.subset)

/-- **The complexification of a full-dimensional regular convex polytope is a regular complex
polytope.** -/
theorem isRegularComplexPolytope_complexification (hP : IsRegularPolytope P)
    (hd : IsFullDimensional P) : IsRegularComplexPolytope (complexification P) := by
  obtain ⟨hP, -, hreg⟩ := hP
  have hcx := isComplexPolytope_complexification hP hd
  rw [← faces_realFamily hP hd] at hcx ⊢
  refine (realFamily hP hd).isRegularComplexPolytope hcx fun C D hC hD => ?_
  obtain ⟨g, hg, hCD⟩ := hreg _ _ (isFlag_of_isMaxChain hC) (isFlag_of_isMaxChain hD)
  refine ⟨complexifyIsometry g, faceLatticeIso g hg, fun F => ?_, ?_⟩
  · refine map_eq_of_forall_mem_iff _ fun x => ?_
    change x ∈ complexify _ ↔ _ ∈ complexify (affineSpan ℝ (g '' F.1))
    rw [mem_complexify_iff_complexifyIsometry_mem g, AffineSubspace.map_span]
    rfl
  · apply Set.image_injective.2 Subtype.val_injective
    rw [← hCD, Set.image_image, Set.image_image]
    rfl

/-- **The poset of the faces of the complexification is the face lattice of the polytope.** -/
noncomputable def complexificationIso (P : Set (EuclideanSpace ℝ (Fin n))) :
    FaceLattice P ≃o complexification P where
  toEquiv := Equiv.ofBijective (fun F => ⟨complexify (affineSpan ℝ F.1), F.1, F.2, rfl⟩)
    ⟨fun F G h => le_antisymm
      (affineSpan_le_affineSpan_iff.1 (complexify_le_iff.1 (congrArg Subtype.val h).le))
      (affineSpan_le_affineSpan_iff.1 (complexify_le_iff.1 (congrArg Subtype.val h).ge)), by
      rintro ⟨_, F, hF, rfl⟩
      exact ⟨⟨F, hF⟩, rfl⟩⟩
  map_rel_iff' := complexify_le_iff.trans affineSpan_le_affineSpan_iff

/-- **The flag complex of the complexification of a full-dimensional convex polytope is homotopy
Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_complexification [DecidableEq (ProperFace (complexification P))]
    (hP : IsPolytope P) (hd : IsFullDimensional P) :
    IsHomotopyCohenMacaulay (flagComplex (complexification P)) := by
  classical
  have h := (realFamily hP hd).isHomotopyCohenMacaulay_flagComplex_iff.2
    (isHomotopyCohenMacaulay_faceLattice hP)
  convert h <;> rw [faces_realFamily]

end TopComb.ComplexPolytopes
