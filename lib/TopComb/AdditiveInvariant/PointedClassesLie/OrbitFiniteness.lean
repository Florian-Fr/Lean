module

public import TopComb.AdditiveInvariant.PointedClassesLie.BalancedTheory
public import TopComb.CompactClassifyingFiltration.ClassifyingHomology
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinRepresentation
public import TopComb.EquivariantHomotopy.HomotopyRepLie.RetractComplexes
public import TopComb.TransformationGroups.FamilyExercises.FiniteSubcomplex

/-!
# Finitely generated homology groups of compact equivariant neighborhood retracts

Let `G` be a compact Lie group.

* `IsGENR.exists_finite_domination`: a compact `G`-ENR `C` is dominated by a finite `G`-complex:
  there are a finite `G`-complex `E` and `G`-maps `C → E → C` whose composite is `G`-homotopic to
  the identity.
* `GHomologyTheory.isFinitelyGenerated_of_finite_cells`: if the groups `h_*(G/H)` of a homology
  theory are finitely generated for the finitely many cells `G/H × Dⁿ` of `(X, A)`, then so are the
  groups `h_*(X, A)`.
* `IsGENR.isFinitelyGenerated`: let `C` be a compact `G`-ENR such that `h_*(G/H)` is finitely
  generated for all isotropy groups `H` of `G`-spaces over `C`. Then `h_*(C)` is finitely generated.
* `IsGENR.finite_singH_balancedOrbits`: if `C` is a compact free `W`-ENR and `F` a `W`-space with
  finitely generated homology groups `H_n(F; ℤ)`, then the homology groups of `(C × F)/W` are
  finitely generated.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction Function

namespace TopComb

open GTopPair

universe u v

/-! ### Finite domination -/

/-- **Compact `G`-ENRs are dominated by finite `G`-complexes**, for a compact Lie group `G`. -/
theorem IsGENR.exists_finite_domination {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {C : Type u}
    [TopologicalSpace C] [CompactSpace C] [MulAction G C] (hC : IsGENR G C) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (K : GCWComplex G (univ : Set E)) (i : GMap G C E) (r : GMap G E C), Finite K.Cells ∧
        IsGHomotopic G (r.1.comp i.1) (ContinuousMap.id C) := by
  have := hG.isTopologicalGroup
  obtain ⟨E, _, _, _, K, f, g, hgf, -⟩ := hC.hasComplexType_of_compactSpace hG
  obtain ⟨E', hE, hfE, hfin⟩ := K.exists_isSubcomplex_of_isCompact
    (isCompact_range f.1.continuous) (subset_univ _)
  obtain ⟨e, -⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hE.toSubMulAction)
    hE.toRelGCWComplex
  obtain ⟨e', -⟩ := hE.exists_cellsEquiv
  have : Finite {p : K.Cells // p.openCell ⊆ E'} := hfin
  let L : GCWComplex G (univ : Set hE.toSubMulAction) :=
    (RelGCWComplex.toSubtype (S := hE.toSubMulAction) hE.toRelGCWComplex).copy rfl
      preimage_empty.symm
  refine ⟨hE.toSubMulAction, inferInstance, inferInstance, inferInstance, L,
    ⟨⟨fun x ↦ ⟨f.1 x, hfE (mem_range_self x)⟩, f.1.continuous.subtype_mk _⟩,
      fun a x ↦ Subtype.ext (f.2 a x)⟩,
    ⟨⟨fun x ↦ g.1 x, g.1.continuous.comp continuous_subtype_val⟩, fun a x ↦ g.2 a x⟩,
    Finite.of_equiv _ (e.trans e').symm, hgf⟩

/-! ### Complexes with finitely many cells -/

namespace GHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G] {h : GHomologyTheory.{v} G}

/-- For `A ⊆ B ⊆ C`: if the groups of `(B, A)` and `(C, B)` are finitely generated, then so are the
groups of `(C, A)`. -/
theorem IsFinitelyGenerated.within_trans {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] {A B C : SubMulAction G Z} (hAB : A ≤ B) (hBC : B ≤ C)
    (h₁ : h.IsFinitelyGenerated (within B A)) (h₂ : h.IsFinitelyGenerated (within C B)) :
    h.IsFinitelyGenerated (within C A) := by
  intro q
  have hAB' : preimageSub (inclMap C) A ≤ preimageSub (inclMap C) B := fun _ hx => hAB hx
  have h4 : Module.Finite ℤ ((h.h q).obj (within (preimageSub (inclMap C) B)
      (preimageSub (inclMap C) A))) :=
    (IsFinitelyGenerated.congr _ fun q ↦ h.bijective_map_nested (A := A) hBC q).2 h₁ q
  have h5 := h₂ q
  exact .of_exact_int (h.exact_incl_proj hAB' q)

/-- **Finite complexes.** Let `(X, A)` be a relative `G`-complex with finitely many cells. If the
groups `h_*(G/H)` are finitely generated for the cells `G/H × Dⁿ`, then so are the groups
`h_*(X, A)`. -/
theorem isFinitelyGenerated_of_finite_cells [IsTopologicalGroup G] {P : GTopPair G}
    (K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier)) [Finite K.Cells]
    (hK : ∀ n j, h.IsFinitelyGenerated (ofSpace (G ⧸ K.isotropy n j))) :
    h.IsFinitelyGenerated P := by
  have key : ∀ n, h.IsFinitelyGenerated (within (K.skel n) P.sub) := by
    intro n
    induction n with
    | zero =>
      intro q
      have := K.subsingleton_skel_zero (h := h) q
      infer_instance
    | succ n ih =>
      refine ih.within_trans (K.sub_le_skel n) (K.skel_mono n.le_succ) fun q ↦ ?_
      have hfin : Finite (K.cell n) :=
        Finite.of_injective (fun j ↦ (⟨n, j⟩ : K.Cells)) sigma_mk_injective
      have := fun j ↦ hK n j (q - n)
      classical
      have : Module.Finite ℤ (DirectSum (K.cell n)
          fun j ↦ (h.h (q - n)).obj (ofSpace (G ⧸ K.isotropy n j))) := by
        have := Fintype.ofFinite (K.cell n)
        exact Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℤ _ _).symm
      exact (Module.Finite.congr_int (K.layerEquiv h n q (h.hasSum_of_finite _ _))).2 this
  obtain ⟨n, hn⟩ : ∃ n, K.skeletonLT n = univ := by
    obtain ⟨N, hN⟩ := (finite_range (Sigma.fst : K.Cells → ℕ)).bddAbove
    refine ⟨N + 1, eq_univ_of_forall fun x ↦ ?_⟩
    have hm : ∀ m, K.skeletonLT m ⊆ K.skeletonLT (N + 1) := fun m ↦ by
      induction m with
      | zero => exact K.skeletonLT_mono (Nat.zero_le _)
      | succ m ih =>
        intro y hy
        by_cases hym : y ∈ K.skeletonLT m
        · exact ih hym
        · obtain ⟨j, -⟩ := (K.cells m).exists_eq y hy hym
          exact K.skeletonLT_mono (Nat.succ_le_succ (hN ⟨⟨m, j⟩, rfl⟩)) hy
    have hx : x ∈ ⋃ n, K.skeletonLT n := K.iUnion_skeletonLT.symm.subset (mem_univ x)
    obtain ⟨m, hxm⟩ := mem_iUnion.1 hx
    exact hm m hxm
  have hs : ∀ x, x ∈ K.skel n := fun x ↦ hn.symm.subset (mem_univ x)
  let e : within (K.skel n) P.sub ⟶ P := withinToPair (K.skel n) P.sub
  refine (IsFinitelyGenerated.congr e fun q ↦ h.bijective_map_of_inverse q e
    ⟨⟨⟨fun x ↦ ⟨x, hs x⟩, continuous_id.subtype_mk _⟩, fun _ _ ↦ rfl⟩, fun _ hx ↦ hx⟩
    (fun _ ↦ rfl) fun _ ↦ rfl).1 (key n)

/-- Finite generation passes to homotopy retracts. -/
theorem IsFinitelyGenerated.of_domination {X Y : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (i : GMap G X Y) (r : GMap G Y X) (hri : IsGHomotopic G (r.1.comp i.1) (ContinuousMap.id X))
    (hY : h.IsFinitelyGenerated (ofSpace Y)) : h.IsFinitelyGenerated (ofSpace X) := by
  intro q
  have := hY q
  let i' : (ofSpace X : GTopPair G) ⟶ ofSpace Y := ofMap ⟨i.1, i.2⟩
  let r' : (ofSpace Y : GTopPair G) ⟶ ofSpace X := ofMap ⟨r.1, r.2⟩
  obtain ⟨F, hF, h0, h1⟩ := hri
  have H : GHomotopic (i' ≫ r') (𝟙 _) := ⟨F, h0, h1, fun t g x ↦ hF g t x, fun _ _ h ↦ h.elim⟩
  exact Module.Finite.of_surjective (h.map q r').toIntLinearMap
    fun z ↦ ⟨h.map q i' z, h.map_map_of_gHomotopic q H z⟩

/-- **Homology groups of compact `G`-ENRs.** Let `G` be a compact Lie group and `C` a compact
`G`-ENR. If `h_*(G/H)` is finitely generated for every closed subgroup `H` of an isotropy group of
`C`, then `h_*(C)` is finitely generated. -/
theorem _root_.TopComb.IsGENR.isFinitelyGenerated [IsTopologicalGroup G]
    [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {C : Type u} [TopologicalSpace C]
    [CompactSpace C] [MulAction G C] [ContinuousSMul G C] (hC : IsGENR G C)
    (hh : ∀ H : Subgroup G, IsClosed (H : Set G) → (∃ x : C, H ≤ stabilizer G x) →
      h.IsFinitelyGenerated (ofSpace (G ⧸ H))) :
    h.IsFinitelyGenerated (ofSpace C) := by
  obtain ⟨E, _, _, _, K, i, r, hfin, hri⟩ := hC.exists_finite_domination hG
  refine IsFinitelyGenerated.of_domination i r hri
    (isFinitelyGenerated_of_finite_cells (P := ofSpace E) K fun n j ↦ ?_)
  refine hh _ ((K.cells n).isClosed_isotropy j)
    ⟨r.1 (K.charMap n j (CubeDisk.center n)), fun g hg ↦ ?_⟩
  have hg : g ∈ K.isotropy n j := hg
  rw [← K.stabilizer_charMap_center] at hg
  exact (r.2 g _).symm.trans (congrArg r.1 hg)

end GHomologyTheory

/-! ### Orbit spaces of free products -/

/-- **Homology of `(C × F)/W`.** Let `W` be a compact Lie group, `C` a compact free `W`-ENR and `F`
a `W`-space with finitely generated integral homology groups. Then the integral homology groups of
`(C × F)/W` are finitely generated. -/
theorem IsGENR.finite_singH_balancedOrbits {W : Type} [Group W] [TopologicalSpace W]
    [CompactSpace W] (hW : TopologicalGroup.IsFiniteDimRealLieGroup W) {C : Type}
    [TopologicalSpace C] [CompactSpace C] [MulAction W C] (hC : IsGENR W C)
    (hfree : ∀ x : C, stabilizer W x = ⊥) (F : Type) [TopologicalSpace F] [MulAction W F]
    [ContinuousSMul W F] (hF : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of F))) (n : ℕ) :
    Module.Finite ℤ ((singH n).obj (TopCat.of (BalancedOrbits W C F))) := by
  have := hW.isTopologicalGroup
  have := hC.continuousSMul
  refine (isFinitelyGenerated_balancedHomology_iff F C).1
    (hC.isFinitelyGenerated hW fun H _ hH ↦ ?_) n
  obtain ⟨x, hx⟩ := hH
  have hbot : H = ⊥ := le_bot_iff.1 (hx.trans (hfree x).le)
  exact (GHomologyTheory.IsFinitelyGenerated.congr (orbitBotIso hbot).hom
    fun q ↦ (balancedHomology F).bijective_map_iso q _).2
      (isFinitelyGenerated_balancedHomology_group F hF)

end TopComb
