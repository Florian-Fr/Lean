module

public import TopComb.BurnsideRing.FamilyHomology.FamilyTorsion
public import TopComb.BurnsideRing.FamilyHomology.TorsionBlocks
public import TopComb.EquivariantHomotopy.LocalizationFamilies.FamilyExcision

/-!
# Restriction to a family and passage to the relative groups

Let `h` be an additive stable equivariant homology theory for the finite group `G`, `D` a
multiplicative subset of the Burnside ring `A(G)`, and `E = (E₁, E₂)` a pair of classifying spaces
for the families `𝔉₁` and `𝔉₂`. We consider the maps

`h_*(S⁺ ∧ X) ← h_*(S⁺ ∧ (E₁⁺ ∧ X)) → h_*(S⁺ ∧ (E ∧ X))`

for the finite `G`-sets `S`.

* `isTorsionIso_familyProjection`: if for each subgroup `K ∉ 𝔉₁` there is `y ∈ D` with
  `φ_K(y) = 0`, then the kernel and the cokernel of the first map are `D`-torsion.
* `isTorsionIso_relativeMap`: if for each `K ∈ 𝔉₂` there is `y ∈ D` with `φ_K(y) = 0`, then the
  kernel and the cokernel of the second map are `D`-torsion.
* `bijective_familyProjection`: the first map is an isomorphism if the isotropy groups of `S` belong
  to `𝔉₁`.

Compare the proof of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(10.17), p. 290.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti Topology unitInterval

universe u

namespace TopComb

open PointedGSpace BurnsideCat MackeyFunctor FinGSet BurnsideRing

namespace StableHomologyTheory

section Maps

variable {G : Type u} [Group G] [TopologicalSpace G] {E : GTopPair G} (X : PointedGSpace.{u} G)

/-- For a map of pairs `φ` from `E` to the cone `(F * pt, F)` the map
`E ∧ X → (F * pt, F) ∧ (E₁⁺ ∧ X)`, `e ∧ x ↦ φ(e) ∧ e ∧ x`. -/
def coneGraph {F : Type u} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (φ : E ⟶ conePair (G := G) F) : relSmash E X ⟶
      relSmash (conePair (G := G) F) (relSmash (GTopPair.ofSpace E.carrier) X) :=
  RelSmash.desc (fun e x ↦ RelSmash.mk _ _ (φ.toMap e)
      (RelSmash.mk (GTopPair.ofSpace E.carrier) X e x))
    ((φ.toMap.continuous.comp continuous_fst).relSmash_mk
      (continuous_fst.relSmash_mk (E := GTopPair.ofSpace E.carrier) continuous_snd))
    (fun g e x ↦ by rw [φ.toMap.map_smul]; rfl) (fun e he x ↦ RelSmash.mk_of_mem (φ.mapsTo e he) _)
    fun e ↦ (congrArg (RelSmash.mk _ _ (φ.toMap e))
      (RelSmash.mk_pt (E := GTopPair.ofSpace E.carrier) e)).trans (RelSmash.mk_pt _)

variable {F : Type u} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  (φ : E ⟶ conePair (G := G) F)

/-- The composite `E₁⁺ ∧ X → E ∧ X → (F * pt, F) ∧ (E₁⁺ ∧ X)` is homotopic to the inclusion at the
apex. -/
theorem toPair_comp_coneGraph : Homotopic
    (RelSmash.map (GTopPair.toPair E) (𝟙 X) ≫ coneGraph X φ)
    (RelSmash.point (conePair (G := G) F) (conePair.apex F) (conePair.smul_apex F)
      (relSmash (GTopPair.ofSpace E.carrier) X)) := by
  obtain ⟨K, h0, h1, hG⟩ := conePair.exists_contraction (G := G) (E := F)
  refine .symm (RelSmash.homotopic_of (fun t e x ↦ RelSmash.mk _ _ (K (t, φ.toMap e))
      (RelSmash.mk (GTopPair.ofSpace E.carrier) X e x))
    ((K.continuous.comp (continuous_fst.prodMk (φ.toMap.continuous.comp
      (continuous_fst.comp continuous_snd)))).relSmash_mk
        ((continuous_fst.comp continuous_snd).relSmash_mk (E := GTopPair.ofSpace E.carrier)
          (continuous_snd.comp continuous_snd)))
    (fun g t e x ↦ ?_) (fun _ _ h ↦ h.elim)
    (fun t e ↦ (congrArg (RelSmash.mk _ _ _) (RelSmash.mk_pt e)).trans (RelSmash.mk_pt _))
    (fun e x ↦ congrArg (RelSmash.mk (conePair (G := G) F) _ · _) (h0 (φ.toMap e)))
    fun e x ↦ congrArg (RelSmash.mk (conePair (G := G) F) _ · _) (h1 (φ.toMap e)))
  rw [φ.toMap.map_smul, hG]
  rfl

/-- The composite `E ∧ X → (F * pt, F) ∧ (E₁⁺ ∧ X) → (F * pt, F) ∧ (E ∧ X)` is homotopic to the
inclusion at the apex. -/
theorem coneGraph_comp_map : Homotopic
    (coneGraph X φ ≫ RelSmash.map (𝟙 (conePair (G := G) F))
      (RelSmash.map (GTopPair.toPair E) (𝟙 X)))
    (RelSmash.point (conePair (G := G) F) (conePair.apex F) (conePair.smul_apex F)
      (relSmash E X)) := by
  obtain ⟨K, h0, h1, hG⟩ := conePair.exists_contraction (G := G) (E := F)
  refine .symm (RelSmash.homotopic_of (fun t e x ↦ RelSmash.mk _ _ (K (t, φ.toMap e))
      (RelSmash.mk E X e x))
    ((K.continuous.comp (continuous_fst.prodMk (φ.toMap.continuous.comp
      (continuous_fst.comp continuous_snd)))).relSmash_mk
        ((continuous_fst.comp continuous_snd).relSmash_mk (continuous_snd.comp continuous_snd)))
    (fun g t e x ↦ ?_) (fun t e he x ↦
      (congrArg (RelSmash.mk _ _ _) (RelSmash.mk_of_mem he x)).trans (RelSmash.mk_pt _))
    (fun t e ↦ (congrArg (RelSmash.mk _ _ _) (RelSmash.mk_pt e)).trans (RelSmash.mk_pt _))
    (fun e x ↦ congrArg (RelSmash.mk (conePair (G := G) F) _ · _) (h0 (φ.toMap e)))
    fun e x ↦ congrArg (RelSmash.mk (conePair (G := G) F) _ · _) (h1 (φ.toMap e)))
  rw [φ.toMap.map_smul, hG]
  rfl

end Maps

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C)
  {D : Submonoid (BurnsideRing G)}

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- An element whose image under the second map of an exact sequence is torsion comes from the first
term up to a multiple. -/
theorem exists_app_eq_smul {M N P : MackeyFunctor.{u, u, u} G} (φ : MackeyFunctor.Hom M N)
    (ψ : MackeyFunctor.Hom N P) (S : Action FintypeCat.{u} G)
    (h : Function.Exact (φ.app S) (ψ.app S)) {y : N.obj S}
    (hy : ψ.app S y ∈ P.torsionPart D S) : ∃ d ∈ D, ∃ x, φ.app S x = d • y := by
  obtain ⟨d, hd, h1⟩ := mem_torsionPart.1 hy
  exact ⟨d, hd, (h (d • y)).1 (((ψ.linear S).map_smul d y).trans h1)⟩

/-- **Maps with torsion mapping cone.** If the groups `h_*(S⁺ ∧ C(f))` are `D`-torsion, then so are
the kernels and the cokernels of the maps `h_a(S⁺ ∧ X) → h_a(S⁺ ∧ Y)`. -/
theorem isTorsionIso_mackeyMap_of_cone {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (h : T.IsBurnsideTorsion hC D (hC.coneObj f)) (a : A) :
    (T.mackeyMap hC.isTransferStable a f).IsTorsionIso D := fun S ↦ by
  refine ⟨fun x hx ↦ ?_, fun y ↦ exists_app_eq_smul _ _ S (exact_mackeyMap_coneIncl hC f a S)
    (h a S _)⟩
  let T' := T.smashSet hC.isTransferStable S.V
  have h1 : (T'.h (a + T.ι 1)).map (lineHom hC f) ((T.mackeyLine hC.isTransferStable a X
      (hC.lineObj X).property).app S x) = 0 := by
    have h2 := ConcreteCategory.congr_hom (T'.σ_naturality a f (hC.lineObj X).property
      (hC.lineObj Y).property) x
    refine h2.symm.trans ((congrArg (T'.σ a Y (hC.lineObj Y).property).hom hx).trans ?_)
    exact map_zero _
  obtain ⟨z, hz⟩ := (T'.exact_collapse_suspension hC _ f _).1 h1
  have h3 : (T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property).app S x ∈
      (T.mackeyFunctor hC.isTransferStable (a + T.ι 1) (hC.lineObj X)).torsionPart D S :=
    hz ▸ Hom.map_mem_torsionPart (T.mackeyMap hC.isTransferStable _ (coneToLineHom hC f)) (h _ S z)
  obtain ⟨d, hd, h4⟩ := mem_torsionPart.1 h3
  refine mem_torsionPart.2 ⟨d, hd, (T.bijective_mackeyLine hC.isTransferStable a
    (hC.lineObj X).property S).1 ?_⟩
  exact (((T.mackeyLine hC.isTransferStable a X (hC.lineObj X).property).linear S).map_smul d
    x).trans (h4.trans (map_zero _).symm)

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier))

/-- **Restriction to a family.** Let `F` be a classifying space of `𝔉`. If for each `K ∉ 𝔉` there is
`y ∈ D` with `φ_K(y) = 0`, then the kernels and the cokernels of the projections
`h_a(S⁺ ∧ (F⁺ ∧ X)) → h_a(S⁺ ∧ X)` are `D`-torsion. -/
theorem isTorsionIso_familyProjection (hT : T.IsAdditive) {𝔉 : Set (Subgroup G)} {F : Type u}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (hF : IsFamilyClassifying 𝔉 F)
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉)
    (hD : ∀ K ∉ 𝔉, ∃ y ∈ D, mark K y = 0) (X : C.FullSubcategory) (a : A) :
    (T.mackeyMap hC.isTransferStable a (projHom hC F X)).IsTorsionIso D := by
  refine isTorsionIso_mackeyMap_of_cone hC _ ?_ a
  exact (isBurnsideTorsion_smashObj hC (isGCofibration_conePair G F) hT (isFamilyPair_conePair hF)
    (fun _ _ ↦ mem_univ _) h𝔉 (fun K _ hK ↦ hD K hK) X).of_retract hC
      (ObjectProperty.homMk (ConePair.ofCone F X.obj))
      (ObjectProperty.homMk (ConePair.toCone F X.obj)) ConePair.ofCone_comp_toCone

/-- The morphism `E₁⁺ ∧ X → E ∧ X` of `C`. -/
abbrev toPairHom (X : C.FullSubcategory) : hC.halfObj E.carrier X ⟶ hC.smashObj E hcof X :=
  ObjectProperty.homMk (RelSmash.map (GTopPair.toPair E) (𝟙 X.obj))

/-- **Passage to the relative groups.** Let `E` be a pair of classifying spaces for `𝔉₁` and `𝔉₂`.
If for each `K ∈ 𝔉₂` there is `y ∈ D` with `φ_K(y) = 0`, then the kernels and the cokernels of the
maps `h_a(S⁺ ∧ (E₁⁺ ∧ X)) → h_a(S⁺ ∧ (E ∧ X))` are `D`-torsion. -/
theorem isTorsionIso_relativeMap (hT : T.IsAdditive) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
    (hD : ∀ K ∈ 𝔉₂, ∃ y ∈ D, mark K y = 0) (X : C.FullSubcategory) (a : A) :
    (T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)).IsTorsionIso D := fun S ↦ by
  let W := conePair (G := G) E.sub
  have hW : IsFamilyPair univ 𝔉₂ W := isFamilyPair_conePair hE.sub
  have hWc := isGCofibration_conePair G E.sub
  let e := conePair.apex (G := G) E.sub
  have he := conePair.smul_apex (G := G) E.sub
  obtain ⟨φ⟩ : Nonempty (E ⟶ W) := hW.nonempty_hom
    (hE.space.isFamilyNumerable.mono (subset_univ _)) hE.sub.isFamilyNumerable hE.halo
  have hW2 (Y : C.FullSubcategory) : T.IsBurnsideTorsion hC D (hC.halfObj W.sub Y) :=
    isBurnsideTorsion_halfObj hC hT hW.sub h𝔉₂ hD Y
  let j := T.mackeyMap hC.isTransferStable a (toPairHom hC hcof X)
  let T' := T.smashSet hC.isTransferStable S.V
  let Y₁ := hC.halfObj E.carrier X
  let Y := hC.smashObj E hcof X
  let q (Y : C.FullSubcategory) := T.mackeyMap hC.isTransferStable a (pointHom hC hWc e he Y)
  let θ : Y ⟶ hC.smashObj W hWc Y₁ := ObjectProperty.homMk (coneGraph X.obj φ)
  -- an element of the kernel of the inclusion at the apex is torsion
  have hq (Y : C.FullSubcategory) (y) (hy : (q Y).app S y = 0) :
      y ∈ (T.mackeyFunctor hC.isTransferStable a Y).torsionPart D S := by
    obtain ⟨z, hz⟩ := (T'.exact_proj_point hC hWc hW e he Y a y).1 hy
    exact hz ▸ Hom.map_mem_torsionPart (T.mackeyMap hC.isTransferStable a (projHom hC W.sub Y))
      (hW2 Y a S z)
  refine ⟨fun x hx ↦ hq Y₁ x ?_, fun y ↦ ?_⟩
  · have h1 := mackeyMap_congr (T := T) (f := toPairHom hC hcof X ≫ θ)
      (g := pointHom hC hWc e he Y₁) hC (toPair_comp_coneGraph X.obj φ) a S x
    refine h1.symm.trans ((mackeyMap_comp hC _ _ a S x).trans ?_)
    exact (congrArg _ hx).trans (map_zero _)
  · obtain ⟨d, hd, w, hw⟩ := exists_app_eq_smul (q Y₁)
      (T.mackeyMap hC.isTransferStable a (familyBoundaryHom hC hWc hW Y₁)) S
      (T'.exact_point_familyBoundary hC hWc hW e he Y₁ a) ((hW2 Y₁).line hC a S _ : _ ∈ _)
      (y := (T.mackeyMap hC.isTransferStable a θ).app S y)
    let i := T.mackeyMap hC.isTransferStable a (smashHom hC hWc (toPairHom hC hcof X))
    have h1 : i.app S ((T.mackeyMap hC.isTransferStable a θ).app S y) = (q Y).app S y :=
      (mackeyMap_comp hC _ _ a S y).symm.trans (mackeyMap_congr (T := T)
        (f := θ ≫ smashHom hC hWc (toPairHom hC hcof X))
        (g := pointHom hC hWc e he Y) hC (coneGraph_comp_map X.obj φ) a S y)
    have h2 : i.app S ((q Y₁).app S w) = (q Y).app S (j.app S w) :=
      (mackeyMap_comp hC _ _ a S w).symm.trans ((congrArg (fun f ↦
        (T.mackeyMap hC.isTransferStable a f).app S w) (ObjectProperty.hom_ext _
          (RelSmash.point_naturality e he _).symm)).trans (mackeyMap_comp hC _ _ a S w))
    have h3 : (q Y).app S (d • y - j.app S w) = 0 := by
      rw [map_sub, sub_eq_zero, ← h2, hw]
      refine (((q Y).linear S).map_smul d y).trans (Eq.trans ?_ ((i.linear S).map_smul d _).symm)
      exact congrArg (d • ·) h1.symm
    obtain ⟨d', hd', h4⟩ := mem_torsionPart.1 (hq Y _ h3)
    refine ⟨d' * d, D.mul_mem hd' hd, d' • w, ?_⟩
    refine ((j.linear S).map_smul d' w).trans ?_
    rw [mul_smul]
    exact (sub_eq_zero.1 ((smul_sub d' _ _).symm.trans h4)).symm

/-- **Orbits of the family.** If the isotropy groups of `S` belong to `𝔉`, then the projection
`h_a(S⁺ ∧ (F⁺ ∧ X)) → h_a(S⁺ ∧ X)` is an isomorphism for each classifying space `F` of `𝔉`. -/
theorem bijective_familyProjection {𝔉 : Set (Subgroup G)} {F : Type u}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (hF : IsFamilyClassifying 𝔉 F)
    (X : C.FullSubcategory) (a : A) (S : Action FintypeCat.{u} G)
    (hS : ∀ s : S.V, MulAction.stabilizer G s ∈ 𝔉) : Function.Bijective
      ((T.mackeyMap hC.isTransferStable a (projHom hC F X)).app S) := by
  obtain ⟨j, h1, h2⟩ := SetSmash.exists_inverse_mapRight_proj X.obj hF hS
  exact bijective_map_of_homotopic (T := T)
    (hC.isTransferStable.mapRightHom S.V (projHom hC F X)) (ObjectProperty.homMk j) h2 (.of_eq h1) a

end StableHomologyTheory

end TopComb
