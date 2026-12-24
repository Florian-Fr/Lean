module

public import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeClass
public import TopComb.AdditiveInvariant.ProjectiveClasses.ActionTriangle
public import TopComb.AdditiveInvariant.ProjectiveClasses.RelativeCoefficients

/-!
# Singular chains of pairs of `G`-spaces over the group ring

For a pair `(X, A)` of `G`-spaces, the relative singular chains `S(X, A; ℤ)` are an object of the
derived category of `ℤ[G]`-modules (`GTopPair.chains`). Maps which induce isomorphisms of the
integral homology groups of the pairs induce isomorphisms, and the class of perfect objects in the
Grothendieck group of finitely generated projective `ℤ[G]`-modules is additive for triples
(`GTopPair.perfectClass_triple`). For the mapping cone of a pointed map `f : X → Y` this gives
`[C(f)] = [Y] - [X]` (`PointedGSpace.perfectClass_cone`), where the class of a pointed `G`-space is
the class of the reduced singular chains `S(X, *)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory MonoidAlgebra TauCeti
  TauCeti.DerivedDeRham Function Topology

universe w

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

namespace GTopPair

/-- The pair of spaces underlying a pair of `G`-spaces. -/
abbrev spacePair (P : GTopPair.{0} G) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of P.carrier) (P.sub : Set P.carrier)

/-- The map of pairs of spaces underlying a map of pairs of `G`-spaces. -/
abbrev spacePairMap {P P' : GTopPair.{0} G} (f : P ⟶ P') : spacePair P ⟶ spacePair P' :=
  TopPair.ofHom (TopCat.ofHom ⟨f.toMap, f.toMap.continuous⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨f.toMap x.1, f.mapsTo x.1 x.2⟩,
      (f.toMap.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

/-- The action of `G` on the underlying pair of spaces. -/
def spaceAction (P : GTopPair.{0} G) : PairAction G (spacePair P) where
  toHom g := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ g • x, continuous_const_smul g⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨g • x.1, P.sub.smul_mem g x.2⟩,
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩) rfl
  map_one := by
    ext x : 2
    · exact Subtype.ext (one_smul G x.1)
    · exact one_smul G (show P.carrier from x)
  map_mul g h := by
    ext x : 2
    · exact Subtype.ext (mul_smul g h x.1)
    · exact mul_smul g h (show P.carrier from x)

theorem spaceAction_comm {P P' : GTopPair.{0} G} (f : P ⟶ P') (g : G) :
    (spaceAction P).toHom g ≫ spacePairMap f = spacePairMap f ≫ (spaceAction P').toHom g := by
  ext x : 2
  · exact Subtype.ext (f.toMap.map_smul g x.1)
  · exact f.toMap.map_smul g x

/-- The fixed point pair of the trivial subgroup is the pair itself. -/
def fixedPairIso (P : GTopPair.{0} G) :
    FixedPointHomology.fixedPair (⊥ : Subgroup G) P ≅ spacePair P :=
  have ht (x : P.carrier) : x ∈ MulAction.fixedPoints (⊥ : Subgroup G) P.carrier := fun g ↦ by
    rw [Subsingleton.elim g 1, one_smul]
  { hom := TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, x.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) rfl
    inv := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, ht x⟩, continuous_id.subtype_mk _⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨⟨x.1, ht x.1⟩, x.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩) rfl
    hom_inv_id := by ext : 2 <;> rfl
    inv_hom_id := by ext : 2 <;> rfl }

/-- A map of pairs which induces isomorphisms of the integral homology groups is a quasi-isomorphism
on relative singular chains. -/
theorem quasiIso_spacePairMap {P P' : GTopPair.{0} G} (f : P ⟶ P')
    (h : ∀ q, Bijective ((integralFixedPointHomology (⊥ : Subgroup G)).map q f)) :
    QuasiIso (TopPair.singularChainComplexMap (spacePairMap f) (ModuleCat.of ℤ ℤ)) := by
  have hf : QuasiIso (TopPair.singularChainComplexMap (FixedPointHomology.fixedPairMap ⊥ f)
      ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ ℤ))) := by
    refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
    exact (ConcreteCategory.isIso_iff_bijective _).2 (h n)
  rw [TopPair.quasiIso_singularChainComplexMap_iff] at hf
  have h₁ : TopPair.singularChainComplexMap (FixedPointHomology.fixedPairMap ⊥ f)
      (ModuleCat.of ℤ ℤ) ≫ TopPair.singularChainComplexMap (fixedPairIso P').hom _ =
        TopPair.singularChainComplexMap (fixedPairIso P).hom _ ≫
          TopPair.singularChainComplexMap (spacePairMap f) (ModuleCat.of ℤ ℤ) := by
    rw [← singularChainComplexMap_comp_eq, ← singularChainComplexMap_comp_eq]
    rfl
  have hi (P : GTopPair.{0} G) : IsIso (TopPair.singularChainComplexMap (fixedPairIso P).hom
      (ModuleCat.of ℤ ℤ)) :=
    ⟨TopPair.singularChainComplexMap (fixedPairIso P).inv _, by
      rw [← singularChainComplexMap_comp_eq, Iso.hom_inv_id, singularChainComplexMap_id_eq], by
      rw [← singularChainComplexMap_comp_eq, Iso.inv_hom_id, singularChainComplexMap_id_eq]⟩
  have := hi P
  have := hi P'
  rw [← quasiIso_iff_comp_left (TopPair.singularChainComplexMap (fixedPairIso P).hom _), ← h₁]
  infer_instance

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[G])]

/-- **The relative singular chains `S(X, A; ℤ)` of a pair of `G`-spaces**, in the derived category
of `ℤ[G]`-modules. -/
def chains (P : GTopPair.{0} G) : DerivedCategory (ModuleCat.{0} ℤ[G]) :=
  (spaceAction P).derivedChains

/-- The isomorphism of singular chains given by a map which induces isomorphisms on homology. -/
theorem nonempty_chains_iso {P P' : GTopPair.{0} G} (f : P ⟶ P')
    (h : ∀ q, Bijective ((integralFixedPointHomology (⊥ : Subgroup G)).map q f)) :
    Nonempty (chains P ≅ chains P') :=
  ⟨@asIso _ _ _ _ _ (PairAction.isIso_derivedMap (spacePairMap f) (spaceAction_comm f)
    (quasiIso_spacePairMap f h))⟩

/-- **The distinguished triangle of a triple** `(Z, B, A)` of `G`-spaces. -/
theorem exists_triangle {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (A B : SubMulAction G Z) (hAB : A ≤ B) :
    ∃ T ∈ distTriang (DerivedCategory (ModuleCat.{0} ℤ[G])),
      T.obj₁ = chains (within B A) ∧ Nonempty (T.obj₂ ≅ chains (⟨Z, A⟩ : GTopPair G)) ∧
        T.obj₃ = chains (⟨Z, B⟩ : GTopPair G) := by
  let i : TopCat.of {b : B | b.1 ∈ A} ⟶ TopCat.of B :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : TopCat.of B ⟶ TopCat.of Z := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let T : TopTriple.{0} := TopTriple.of i j IsEmbedding.subtypeVal IsEmbedding.subtypeVal
  let ψ : TopTriple.totalPair.obj T ≅ spacePair (⟨Z, A⟩ : GTopPair G) :=
    { hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, x.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) rfl
      inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨⟨x.1, hAB x.2⟩, x.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩) rfl
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  let σ₁ : PairAction G (TopTriple.innerPair.obj T) := spaceAction (within B A)
  let σ₃ : PairAction G (TopTriple.outerPair.obj T) := spaceAction (⟨Z, B⟩ : GTopPair G)
  let σ₂ : PairAction G (TopTriple.totalPair.obj T) :=
    { toHom := fun g ↦ ψ.hom ≫ (spaceAction (⟨Z, A⟩ : GTopPair G)).toHom g ≫ ψ.inv
      map_one := by rw [PairAction.map_one, Category.id_comp, Iso.hom_inv_id]
      map_mul := fun g h ↦ by simp [PairAction.map_mul] }
  have hψ (g : G) : σ₂.toHom g ≫ ψ.hom = ψ.hom ≫ (spaceAction (⟨Z, A⟩ : GTopPair G)).toHom g := by
    simp [σ₂]
  obtain ⟨δ, hδ⟩ := PairAction.exists_triangle T σ₁ σ₂ σ₃
    (fun g ↦ by ext : 2 <;> rfl) fun g ↦ by ext : 2 <;> rfl
  exact ⟨_, hδ, rfl, ⟨@asIso _ _ _ _ _ (PairAction.isIso_derivedMap_of_iso ψ hψ)⟩, rfl⟩

/-- **The class of the singular chains is additive for triples** `(Z, B, A)`: the case in which the
chains of `(B, A)` and `(Z, A)` are perfect. -/
theorem perfectClass_outer {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (A B : SubMulAction G Z) (hAB : A ≤ B) (h₁ : IsPerfect ℤ[G] (chains (within B A)))
    (h₂ : IsPerfect ℤ[G] (chains (⟨Z, A⟩ : GTopPair G))) :
    IsPerfect ℤ[G] (chains (⟨Z, B⟩ : GTopPair G)) ∧ perfectClass (chains (⟨Z, A⟩ : GTopPair G)) =
      perfectClass (chains (within B A)) + perfectClass (chains (⟨Z, B⟩ : GTopPair G)) := by
  obtain ⟨T, hT, e₁, ⟨e₂⟩, e₃⟩ := exists_triangle A B hAB
  have h := perfectClass_of_distinguished T hT (e₁ ▸ h₁) (h₂.of_iso e₂.symm)
  rwa [perfectClass_congr e₂, e₁, e₃] at h

/-- **The class of the singular chains is additive for triples** `(Z, B, A)`: the case in which the
chains of `(B, A)` and `(Z, B)` are perfect. -/
theorem perfectClass_total {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (A B : SubMulAction G Z) (hAB : A ≤ B) (h₁ : IsPerfect ℤ[G] (chains (within B A)))
    (h₃ : IsPerfect ℤ[G] (chains (⟨Z, B⟩ : GTopPair G))) :
    IsPerfect ℤ[G] (chains (⟨Z, A⟩ : GTopPair G)) ∧ perfectClass (chains (⟨Z, A⟩ : GTopPair G)) =
      perfectClass (chains (within B A)) + perfectClass (chains (⟨Z, B⟩ : GTopPair G)) := by
  obtain ⟨T, hT, e₁, ⟨e₂⟩, e₃⟩ := exists_triangle A B hAB
  have h := perfectClass_middle T hT (e₁ ▸ h₁) (e₃ ▸ h₃)
  rw [perfectClass_congr e₂, e₁, e₃] at h
  exact ⟨h.1.of_iso e₂, h.2⟩

/-- The chains of a pair `(Z, Z)` vanish. -/
theorem isZero_chains_of_forall_mem (P : GTopPair.{0} G) (hP : ∀ x, x ∈ P.sub) :
    IsZero (chains P) := by
  let T : TopTriple.{0} := TopTriple.of (𝟙 (TopCat.of P.carrier)) (𝟙 (TopCat.of P.carrier))
    IsEmbedding.id IsEmbedding.id
  let act (g : G) : TopCat.of P.carrier ⟶ TopCat.of P.carrier :=
    TopCat.ofHom ⟨fun x ↦ g • x, continuous_const_smul g⟩
  have h1 : act 1 = 𝟙 _ := by ext x; exact one_smul G (show P.carrier from x)
  have hm (g h : G) : act (g * h) = act h ≫ act g := by
    ext x; exact mul_smul g h (show P.carrier from x)
  let σ₁ : PairAction G (TopTriple.innerPair.obj T) :=
    { toHom := fun g ↦ TopPair.ofHom (act g) (act g) rfl
      map_one := by ext : 1 <;> exact h1
      map_mul := fun g h ↦ by ext : 1 <;> exact hm g h }
  let σ₂ : PairAction G (TopTriple.totalPair.obj T) :=
    { toHom := fun g ↦ TopPair.ofHom (act g) (act g) rfl
      map_one := by ext : 1 <;> exact h1
      map_mul := fun g h ↦ by ext : 1 <;> exact hm g h }
  let σ₃ : PairAction G (TopTriple.outerPair.obj T) :=
    { toHom := fun g ↦ TopPair.ofHom (act g) (act g) rfl
      map_one := by ext : 1 <;> exact h1
      map_mul := fun g h ↦ by ext : 1 <;> exact hm g h }
  let ψ : TopTriple.innerPair.obj T ≅ TopTriple.totalPair.obj T :=
    { hom := TopTriple.innerToTotal.app T
      inv := TopPair.ofHom (𝟙 _) (𝟙 _) rfl
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  have h₁ (g : G) : σ₁.toHom g ≫ TopTriple.innerToTotal.app T =
    TopTriple.innerToTotal.app T ≫ σ₂.toHom g := by ext : 2 <;> rfl
  obtain ⟨δ, hδ⟩ := PairAction.exists_triangle T σ₁ σ₂ σ₃ h₁ fun g ↦ by ext : 2 <;> rfl
  have hi := PairAction.isIso_derivedMap_of_iso ψ h₁
  have h0 : IsZero σ₃.derivedChains := Triangle.isZero₃_of_isIso₁ _ hδ hi
  let ψ' : TopTriple.outerPair.obj T ≅ spacePair P :=
    { hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x, hP x⟩, continuous_id.subtype_mk _⟩) rfl
      inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  exact h0.of_iso (@asIso _ _ _ _ _ (PairAction.isIso_derivedMap_of_iso (σ' := spaceAction P) ψ'
    fun g ↦ by ext : 2 <;> rfl)).symm

end GTopPair

namespace PointedGSpace

open GTopPair GHomologyTheory

/-- The base point as a `G`-subspace. -/
def ptSub (X : PointedGSpace.{0} G) : SubMulAction G X where
  carrier := {X.pt}
  smul_mem' g x hx := by
    obtain rfl : x = X.pt := hx
    exact X.smul_pt g

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[G])]

/-- **The reduced singular chains `S(X, *; ℤ)` of a pointed `G`-space**, in the derived category of
`ℤ[G]`-modules. -/
def chains (X : PointedGSpace.{0} G) [ContinuousSMul G X] :
    DerivedCategory (ModuleCat.{0} ℤ[G]) :=
  GTopPair.chains (⟨X, ptSub X⟩ : GTopPair G)

variable {X Y : PointedGSpace.{0} G} [ContinuousSMul G X] [ContinuousSMul G Y]

theorem nonempty_chains_iso (e : HomotopyEquivalent X Y) : Nonempty (chains X ≅ chains Y) := by
  obtain ⟨f, g, ⟨K, hK⟩, ⟨L, hL⟩⟩ := e
  let f' : (⟨X, ptSub X⟩ : GTopPair G) ⟶ ⟨Y, ptSub Y⟩ :=
    ⟨(PointedGSpace.map f).1, by rintro _ rfl; exact (PointedGSpace.map f).2⟩
  let g' : (⟨Y, ptSub Y⟩ : GTopPair G) ⟶ ⟨X, ptSub X⟩ :=
    ⟨(PointedGSpace.map g).1, by rintro _ rfl; exact (PointedGSpace.map g).2⟩
  refine GTopPair.nonempty_chains_iso f' fun q ↦
    (integralFixedPointHomology ⊥).bijective_map_of_gHomotopic q f' g' ?_ ?_
  · exact ⟨⟨K, K.continuous⟩, K.apply_zero, K.apply_one, K.map_smul, by
      rintro t _ rfl; exact hK t⟩
  · exact ⟨⟨L, L.continuous⟩, L.apply_zero, L.apply_one, L.map_smul, by
      rintro t _ rfl; exact hL t⟩

omit [ContinuousSMul G X] in
/-- The reduced singular chains of `Y` and of its image in the mapping cone of `f : X → Y`. -/
theorem nonempty_chains_iso_coneBase (hpc : IsClosed ({X.pt} : Set X)) (f : X ⟶ Y)
    [ContinuousSMul G (cone f)] :
    Nonempty (chains Y ≅ GTopPair.chains (within (coneBase f) (ptSub (cone f)))) := by
  let e := coneBaseHomeomorph hpc f
  have he : (e Y.pt).1 = (cone f).pt := (PointedGSpace.map (coneIncl f)).2
  let a : (⟨Y, ptSub Y⟩ : GTopPair G) ⟶ within (coneBase f) (ptSub (cone f)) :=
    ⟨⟨⟨e, e.continuous⟩, coneBaseHomeomorph_smul hpc f⟩, by rintro _ rfl; exact he⟩
  let b : within (coneBase f) (ptSub (cone f)) ⟶ (⟨Y, ptSub Y⟩ : GTopPair G) :=
    ⟨⟨⟨e.symm, e.symm.continuous⟩, coneBaseHomeomorph_symm_smul hpc f⟩, fun z hz ↦
      e.symm_apply_eq.2 (Subtype.ext ((show z.1 = (cone f).pt from hz).trans he.symm))⟩
  exact GTopPair.nonempty_chains_iso a fun q ↦
    (integralFixedPointHomology ⊥).bijective_map_of_inverse q a b
      (fun x ↦ e.symm_apply_apply x) fun x ↦ e.apply_symm_apply x

theorem isZero_chains_point [ContinuousSMul G (point.{0} G)] : IsZero (chains (point.{0} G)) :=
  isZero_chains_of_forall_mem _ fun x ↦ Subsingleton.elim (α := point.{0} G) x _

variable [LocallyCompactSpace G]

/-- **The class of a mapping cone** is the difference of the classes: if the reduced singular
chains of `X` and `Y` are perfect complexes of `ℤ[G]`-modules, then so are those of the mapping
cone of `f : X → Y`, and `[C(f)] = [Y] - [X]`. -/
theorem perfectClass_cone (f : X ⟶ Y) [ContinuousSMul G (cone f)]
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)))
    (hX : IsPerfect ℤ[G] (chains X)) (hY : IsPerfect ℤ[G] (chains Y)) :
    IsPerfect ℤ[G] (chains (cone f)) ∧
      perfectClass (chains (cone f)) = perfectClass (chains Y) - perfectClass (chains X) := by
  have : ContinuousSMul G (point.{0} G) := ⟨(continuous_const (y := (point G).pt)).congr
    fun _ ↦ Subsingleton.elim (α := point.{0} G) _ _⟩
  have : ContinuousSMul G (cone (𝟙 X)) := continuousSMul_cone _
  have hpc := isClosed_pt_of_isGCofibration hcof
  have hle {Z : PointedGSpace.{0} G} (k : X ⟶ Z) : ptSub (cone k) ≤ coneBase k := by
    rintro _ rfl
    exact ⟨Z.pt, (PointedGSpace.map (coneIncl k)).2⟩
  have hz : IsZero (chains (cone (𝟙 X))) := by
    obtain ⟨e⟩ := nonempty_chains_iso (homotopyEquivalent_cone_id X)
    exact isZero_chains_point.of_iso e.symm
  have hzp : IsPerfect ℤ[G] (chains (cone (𝟙 X))) :=
    ObjectProperty.prop_of_isZero (IsPerfect ℤ[G]) hz
  obtain ⟨eX⟩ := nonempty_chains_iso_coneBase hpc (𝟙 X)
  obtain ⟨eY⟩ := nonempty_chains_iso_coneBase hpc f
  obtain ⟨h₁, h₂⟩ := perfectClass_outer _ _ (hle (𝟙 X)) (hX.of_iso eX) hzp
  obtain ⟨e⟩ := GTopPair.nonempty_chains_iso (conePairMap f) (bijective_map_conePairMap f hcof)
  obtain ⟨h₃, h₄⟩ := perfectClass_total _ _ (hle f) (hY.of_iso eY) (h₁.of_iso e)
  refine ⟨h₃, h₄.trans ?_⟩
  rw [← perfectClass_congr eY, ← perfectClass_congr e]
  rw [← perfectClass_congr eX] at h₂
  have h0 : perfectClass (chains (cone (𝟙 X))) = 0 := perfectClass_of_isZero hz
  rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_right (h₂.symm.trans h0)]

end PointedGSpace

end TopComb
