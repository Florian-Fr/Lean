module

public import TopComb.Cohomology.DualityDirectedUnion

@[expose] public section

/-!
# Compactly supported duality on unions of open subspaces

Naturality along a homeomorphism compares the duality maps for the two induced
orientations. A directed family of ambient opens covers its union by relative
opens. The comparison transports duality and cohomology vanishing to this union.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set TopologicalSpace Topology TopCat TauCeti

namespace TopComb

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

section Homeomorphism

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] [T2Space U] [T2Space V]

private theorem compactSupportCohomologyExtend_comp_eq_id
    {X Y : TopCat.{0}} [T2Space X] [T2Space Y] {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hfg : f ≫ g = 𝟙 X)
    (L : ModuleCat.{0} ℤ) (p : ℕ) :
    TopCat.compactSupportCohomologyExtend (R := ℤ₀) (k := ℤ) (M := L) hf p ≫
        TopCat.compactSupportCohomologyExtend hg p = 𝟙 _ := by
  have hid : IsOpenEmbedding (𝟙 X) := by simpa using IsOpenEmbedding.id
  let hcomp : IsOpenEmbedding (f ≫ g) := by rw [hfg]; exact hid
  exact (TopCat.compactSupportCohomologyExtend_comp hf hg p hcomp).symm.trans
    ((TopCat.compactSupportCohomologyExtend_congr hfg hcomp hid p).trans
      (TopCat.compactSupportCohomologyExtend_id p hid))

/-- Extension along a homeomorphism gives an isomorphism on compactly supported cohomology. -/
@[no_expose] def compactSupportCohomologyIsoOfHomeomorph
    (e : U ≃ₜ V) (L : ModuleCat.{0} ℤ) (p : ℕ) :
    (TopCat.of U).compactSupportCohomology ℤ₀ ℤ L p ≅
      (TopCat.of V).compactSupportCohomology ℤ₀ ℤ L p where
  hom := TopCat.compactSupportCohomologyExtend
    (f := (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).hom) e.isOpenEmbedding p
  inv := TopCat.compactSupportCohomologyExtend
    (f := (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).inv) e.symm.isOpenEmbedding p
  hom_inv_id := compactSupportCohomologyExtend_comp_eq_id
    (f := (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).hom)
    (g := (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).inv)
    e.isOpenEmbedding e.symm.isOpenEmbedding
    (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).hom_inv_id L p
  inv_hom_id := compactSupportCohomologyExtend_comp_eq_id
    (f := (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).inv)
    (g := (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).hom)
    e.symm.isOpenEmbedding e.isOpenEmbedding
    (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e).inv_hom_id L p

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E U] [ChartedSpace E V]

/-- Bijectivity of the cap duality map is invariant under transport of the orientation by a
homeomorphism. -/
theorem bijective_dualityMap_comap_homeomorph_iff {n : ℕ}
    (o : HomologicalOrientation V E n) (e : U ≃ₜ V) (hn : finrank ℝ E = n)
    (L : ModuleCat.{0} ℤ) {p q : ℕ} (h : p + q = n) :
    Function.Bijective ((o.comap e.isOpenEmbedding).dualityMap hn L p q h) ↔
      Function.Bijective (o.dualityMap hn L p q h) := by
  let C := compactSupportCohomologyIsoOfHomeomorph e L p
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L
  let B := H.mapIso (TopCat.isoOfHomeo (X := TopCat.of U) (Y := TopCat.of V) e)
  have hnat : C.hom ≫ o.dualityMap hn L p q h =
      (o.comap e.isOpenEmbedding).dualityMap hn L p q h ≫ B.hom := by
    unfold C compactSupportCohomologyIsoOfHomeomorph
    exact o.compactSupportCohomologyExtend_dualityMap hn L (j := (e : C(U, V)))
      e.isOpenEmbedding p q h
  rw [← ConcreteCategory.isIso_iff_bijective, ← ConcreteCategory.isIso_iff_bijective]
  calc
    _ ↔ IsIso ((o.comap e.isOpenEmbedding).dualityMap hn L p q h ≫ B.hom) :=
      (isIso_comp_right_iff _ _).symm
    _ ↔ IsIso (C.hom ≫ o.dualityMap hn L p q h) := by rw [hnat]
    _ ↔ _ := isIso_comp_left_iff _ _

end Homeomorphism

section RelativeOpens

variable {M : Type} [TopologicalSpace M] {A W : Opens M}

/-- The preimage of an ambient open in an open subspace. -/
def opensComapSubtype (W A : Opens M) : Opens W :=
  Opens.comap (α := W) (β := M) (ContinuousMap.subtypeVal (W : Set M)) A

/-- An open subset of an open subspace is homeomorphic to the corresponding relative open. -/
def opensComapSubtypeHomeomorph (hAW : A ≤ W) :
    A ≃ₜ opensComapSubtype W A :=
  (Opens.isOpenEmbedding_of_le hAW).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Set.range_inclusion hAW))

/-- Vanishing on an ambient open is equivalent to vanishing on the corresponding relative open. -/
theorem isZero_compactSupportCohomology_comap_opens_iff [T2Space M]
    (L : ModuleCat.{0} ℤ) (p : ℕ) (hAW : A ≤ W) :
    IsZero ((TopCat.of A).compactSupportCohomology ℤ₀ ℤ L p) ↔
      IsZero (TopCat.compactSupportCohomology (TopCat.of (opensComapSubtype W A)) ℤ₀ ℤ L p) :=
  let e := compactSupportCohomologyIsoOfHomeomorph (opensComapSubtypeHomeomorph hAW) L p
  ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

/-- The cap duality map is bijective on an ambient open exactly when it is bijective on the
corresponding relative open with the induced orientation. -/
theorem bijective_dualityMap_comap_opens_iff [T2Space M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n : ℕ} (o : HomologicalOrientation M E n)
    (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ) {p q : ℕ} (h : p + q = n) (hAW : A ≤ W) :
    Function.Bijective ((o.comap A.isOpenEmbedding').dualityMap hn L p q h) ↔
      Function.Bijective (((o.comap W.isOpenEmbedding').comap
        (opensComapSubtype W A).isOpenEmbedding').dualityMap hn L p q h) := by
  let V : Opens W := opensComapSubtype W A
  let e : A ≃ₜ V := opensComapSubtypeHomeomorph hAW
  let oV := (o.comap W.isOpenEmbedding').comap V.isOpenEmbedding'
  have he : oV.comap e.isOpenEmbedding = o.comap A.isOpenEmbedding' :=
    calc
      _ = (o.comap W.isOpenEmbedding').comap (V.isOpenEmbedding'.comp e.isOpenEmbedding) :=
        HomologicalOrientation.comap_comap _ _ _
      _ = _ := HomologicalOrientation.comap_comap_of_comp_eq _ W.isOpenEmbedding'
        (V.isOpenEmbedding'.comp e.isOpenEmbedding) A.isOpenEmbedding' rfl
  simpa only [he] using bijective_dualityMap_comap_homeomorph_iff oV e hn L h

private def opensTopHomeomorph (M : Type) [TopologicalSpace M] : (⊤ : Opens M) ≃ₜ M :=
  (⊤ : Opens M).isOpenEmbedding'.isEmbedding.toHomeomorphOfSurjective
    (fun x => ⟨⟨x, trivial⟩, rfl⟩)

/-- Vanishing of compactly supported cohomology on the top open is equivalent to vanishing on
the ambient space. -/
theorem isZero_compactSupportCohomology_top_iff [T2Space M] (L : ModuleCat.{0} ℤ) (p : ℕ) :
    IsZero ((TopCat.of (⊤ : Opens M)).compactSupportCohomology ℤ₀ ℤ L p) ↔
      IsZero ((TopCat.of M).compactSupportCohomology ℤ₀ ℤ L p) :=
  let e := compactSupportCohomologyIsoOfHomeomorph (opensTopHomeomorph M) L p
  ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

/-- Bijectivity of the duality map on the top open with the induced orientation is equivalent
to bijectivity on the ambient manifold. -/
theorem bijective_dualityMap_comap_top_iff [T2Space M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n : ℕ} (o : HomologicalOrientation M E n)
    (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ) {p q : ℕ} (h : p + q = n) :
    Function.Bijective ((o.comap (⊤ : Opens M).isOpenEmbedding').dualityMap hn L p q h) ↔
      Function.Bijective (o.dualityMap hn L p q h) :=
  bijective_dualityMap_comap_homeomorph_iff o (opensTopHomeomorph M) hn L h

end RelativeOpens

section DirectedUnion

variable {M : Type} [TopologicalSpace M]
  {ι : Type} {U : ι → Opens (TopCat.of M)}

private theorem iSup_toRelativeOpen_eq_top :
    (⨆ i, opensComapSubtype (iSup U) (U i)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

variable [Preorder ι]

/-- Compactly supported cohomology vanishes on a directed union if it vanishes on each member. -/
theorem isZero_compactSupportCohomology_iSup_of_monotone [T2Space M]
    [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (hU : Monotone U) (L : ModuleCat.{0} ℤ) (p : ℕ)
    (hzero : ∀ i, IsZero ((TopCat.of (U i)).compactSupportCohomology ℤ₀ ℤ L p)) :
    IsZero ((TopCat.of (↑(iSup U) : Type)).compactSupportCohomology ℤ₀ ℤ L p) := by
  let W : Opens (TopCat.of M) := iSup U
  let V (i : ι) : Opens W := opensComapSubtype W (U i)
  have hV : Monotone V := fun _ _ hij => Opens.comap_mono _ (hU hij)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply _root_.subsingleton_of_forall_eq 0
  intro x
  obtain ⟨i, z, rfl⟩ := TopCat.exists_compactSupportCohomologyExtend_eq_of_iSup_eq_top
    hV (iSup_toRelativeOpen_eq_top (U := U)) x
  have hVi : IsZero ((TopCat.of (V i)).compactSupportCohomology ℤ₀ ℤ L p) :=
    (isZero_compactSupportCohomology_comap_opens_iff L p (le_iSup U i)).mp (hzero i)
  let g := compactSupportCohomologyExtend (R := ℤ₀) (k := ℤ) (M := L)
    (f := Opens.inclusion' (X := TopCat.of W) (V i))
    (Opens.isOpenEmbedding (X := TopCat.of W) (V i)) p
  change g.hom z = 0
  exact (congrArg (fun a => g.hom a) ((ModuleCat.subsingleton_of_isZero hVi).elim z 0)).trans
    (map_zero g.hom)

/-- The duality map is bijective on a directed union if it is bijective on each member with
the induced orientation. -/
theorem bijective_dualityMap_iSup_of_monotone [T2Space M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n : ℕ} (o : HomologicalOrientation M E n)
    (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ) {p q : ℕ} (h : p + q = n)
    [IsDirected ι (· ≤ ·)] [Nonempty ι] (hU : Monotone U)
    (hdual : ∀ i, Function.Bijective ((o.comap (U i).isOpenEmbedding').dualityMap hn L p q h)) :
    Function.Bijective ((o.comap (iSup U).isOpenEmbedding').dualityMap hn L p q h) := by
  let W : Opens (TopCat.of M) := iSup U
  let V (i : ι) : Opens W := opensComapSubtype W (U i)
  have hV : Monotone V := fun _ _ hij => Opens.comap_mono _ (hU hij)
  refine bijective_dualityMap_of_directed_open_cover (M := W) (o.comap W.isOpenEmbedding')
    hn L h hV (iSup_toRelativeOpen_eq_top (U := U)) fun i => ?_
  exact (bijective_dualityMap_comap_opens_iff o hn L h (le_iSup U i)).mp (hdual i)

end DirectedUnion

end TopComb
