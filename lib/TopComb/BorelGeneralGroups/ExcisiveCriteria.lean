module

public import TopComb.BorelGeneralGroups.SmallFamilies
public import TopComb.SerreSecondPage.UnionPairs

/-!
# Criteria for excisive families of subspaces

* `TopComb.isExcisiveFamily_pair_of_isIso`: the sets `U`, `V ⊆ Z` form an excisive pair for `Z`, if
  the inclusion induces isomorphisms `Hₙ(U, U ∩ V) ≅ Hₙ(Z, V)`;
* `TopComb.isIso_singularHomologyMap_of_deformation`: this is the case if `Z = U ∪ V`, the set `V`
  is closed in `Z`, and a homotopy of the identity of `Z` that preserves `U` and `V` moves a
  neighbourhood of `V` into `V`;
* `TopComb.isExcisiveFamily_pair_of_deformation`: the resulting criterion for a pair `U`, `V`;
* `TopComb.isExcisiveFamily_pair_of_embeddings`: the first criterion for images of embeddings;
* `TopComb.isExcisiveFamily_triple`: a criterion for three sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Set Topology TopCat

universe w v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {X : TopCat.{w}}

/-- The inclusion of a subspace into a larger one. -/
abbrev subspaceInclusion {U Z : Set X} (h : U ⊆ Z) : TopCat.of U ⟶ TopCat.of Z :=
  TopCat.ofHom (ContinuousMap.inclusion h)

section UnionSequence

variable (T : C) (U V : Set X)

/-- The sequence of the chains of `(U, U ∩ V)`, of `(X, V)` and of `X` modulo `U` and `V`. -/
def unionSequence : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk _ _ (unionPair_comp_eq_zero T
    (Z := ∅) (S := Subtype.val ⁻¹' V) (Z₁ := ∅) (S₁ := V) (Z' := U) (S' := V)
    (TopCat.ofHom ⟨(Subtype.val : U → X), continuous_subtype_val⟩) (mapsTo_empty _ _)
    (mapsTo_preimage _ V) (empty_subset U) subset_rfl (.inl (by
      rintro _ ⟨x, rfl⟩
      exact x.2)))

/-- The sequence of the chains of `(U, U ∩ V)`, of `(X, V)` and of `X` modulo `U` and `V` is short
exact. -/
theorem unionSequence_shortExact : (unionSequence T U V).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (nonempty_unionPairSplitting T (TopCat.ofHom ⟨(Subtype.val : U → X), continuous_subtype_val⟩)
      IsEmbedding.subtypeVal (mapsTo_empty _ _) (mapsTo_preimage _ V) (empty_subset U) subset_rfl
      n _ (.inl (by
        rintro _ ⟨x, rfl⟩
        exact x.2)) (fun _ h ↦ h) (fun _ h ↦ h) (.inr (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩))
      (.inl subset_rfl)).some.shortExact

variable {U V} {Z : Set X} (hU : U ⊆ Z)

/-- The map of the sequences for an inclusion of the first subset. -/
def unionSequenceMap : unionSequence T U V ⟶ unionSequence T Z V where
  τ₁ := SSetPair.chainComplexMap (unionPairMap (subspaceInclusion hU) (mapsTo_empty _ _)
    fun _ h ↦ h) T
  τ₂ := SSetPair.chainComplexMap (unionPairMap (𝟙 X) (mapsTo_empty _ _) (mapsTo_id V)) T
  τ₃ := SSetPair.chainComplexMap (unionPairMap (𝟙 X) hU (mapsTo_id V)) T
  comm₁₂ := by
    dsimp only [unionSequence]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun φ ↦ SSetPair.chainComplexMap φ T) (unionPair_hom_ext rfl)
  comm₂₃ := by
    dsimp only [unionSequence]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun φ ↦ SSetPair.chainComplexMap φ T) (unionPair_hom_ext rfl)

/-- If `Hₙ(U, U ∩ V) → Hₙ(Z, V)` is an isomorphism for every `n`, then the chains of `X` modulo the
sum of the chains of `U` and `V` have the same homology as those modulo the sum for `Z` and `V`. -/
theorem quasiIso_unionSequenceMap_τ₃
    (h : ∀ n, IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (subspaceInclusion hU)
      (B := Subtype.val ⁻¹' V) (B' := Subtype.val ⁻¹' V) fun _ h ↦ h) T n)) :
    QuasiIso (unionSequenceMap T (V := V) hU).τ₃ := by
  have h₁ : QuasiIso (unionSequenceMap T (V := V) hU).τ₁ :=
    quasiIso_unionPairMap_of_empty T (subspaceInclusion hU) _ h
  have h₂ : QuasiIso (unionSequenceMap T (V := V) hU).τ₂ := by
    have : (unionSequenceMap T (V := V) hU).τ₂ = 𝟙 _ :=
      (congrArg (fun φ ↦ SSetPair.chainComplexMap φ T) unionPairMap_id).trans
        (CategoryTheory.Functor.map_id _ _)
    have h : IsIso (unionSequenceMap T (V := V) hU).τ₂ := this ▸ IsIso.id _
    exact quasiIso_of_isIso _
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ _ (unionSequence_shortExact T U V)
    (unionSequence_shortExact T Z V) h₁ h₂

/-- **A criterion for excisive pairs of subspaces.** If the inclusion induces isomorphisms
`Hₙ(U, U ∩ V) → Hₙ(Z, V)`, where `U`, `V ⊆ Z`, then the chains of `X` modulo the sum of the chains
of `U` and of `V` have the homology of `(X, Z)`. -/
theorem isExcisiveFamily_pair_of_isIso (hV : V ⊆ Z)
    (h : ∀ n, IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (subspaceInclusion hU)
      (B := Subtype.val ⁻¹' V) (B' := Subtype.val ⁻¹' V) fun _ h ↦ h) T n)) :
    IsExcisiveFamily T ![U, V] Z := by
  have hF : ∀ b : Bool, cond b U V ⊆ Z := Bool.forall_bool.2 ⟨hV, hU⟩
  have h₀ : IsExcisiveFamily T (fun b : Bool ↦ cond b U V) Z := by
    refine ⟨hF, fun n ↦ ?_⟩
    let c := ofSubsetToUnionPair (W := X) (Z := Z) (S := V) Z true subset_rfl
    have hc : IsIso (SSetPair.chainComplexMap c T) :=
      isIso_ofSubsetToUnionPair T Z true subset_rfl subset_rfl hV
    have h₁ : SSetPair.chainComplexMap (smallPairTo (fun b : Bool ↦ cond b U V) hF) T ≫
        SSetPair.chainComplexMap c T = (unionSequenceMap T (V := V) hU).τ₃ :=
      (Functor.map_comp _ _ _).symm.trans (congrArg (fun φ ↦ SSetPair.chainComplexMap φ T)
        (unionPair_hom_ext ((Category.comp_id (𝟙 (toSSet.obj X))).trans (toSSet.map_id X).symm)))
    have h₂ : QuasiIso (SSetPair.chainComplexMap (smallPairTo (fun b : Bool ↦ cond b U V) hF) T ≫
        SSetPair.chainComplexMap c T) := h₁ ▸ quasiIso_unionSequenceMap_τ₃ T hU h
    have h₃ : QuasiIso (SSetPair.chainComplexMap (smallPairTo (fun b : Bool ↦ cond b U V) hF) T) :=
      quasiIso_of_comp_right _ (SSetPair.chainComplexMap c T)
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 (h₃.quasiIsoAt n)
  exact h₀.reindex _ (fun b ↦ cond b 0 1) (Bool.forall_bool.2 ⟨subset_rfl, subset_rfl⟩)
    ![true, false] (Fin.forall_fin_two.2 ⟨subset_rfl, subset_rfl⟩)

/-- A homeomorphism that identifies two subsets gives an isomorphism of pairs. -/
theorem isIso_ofSubsetMap_of_homeomorph {Y Y' : TopCat.{w}} (e : Y ≃ₜ Y') {B : Set Y} {B' : Set Y'}
    (h : ∀ y, e y ∈ B' ↔ y ∈ B) :
    IsIso (TopPair.ofSubsetMap (TopCat.ofHom (e : C(Y, Y'))) (B := B) (B' := B')
      fun y hy ↦ (h y).2 hy) := by
  refine ⟨TopPair.ofSubsetMap (TopCat.ofHom (e.symm : C(Y', Y))) (B := B') (B' := B)
    (fun y hy ↦ (h _).1 (by simpa using hy)), ?_, ?_⟩
  · exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := 𝟙 Y) _ _ (mapsTo_id B)
      (TopCat.ext fun y ↦ e.symm_apply_apply y)).trans (TopPair.ofSubsetMap_id _)
  · exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := 𝟙 Y') _ _ (mapsTo_id B')
      (TopCat.ext fun y ↦ e.apply_symm_apply y)).trans (TopPair.ofSubsetMap_id _)

/-- **The criterion for embedded spaces.** Let `f : Y → Z` and `j : Z → X` be embeddings and
`B ⊆ Z`, such that `f` induces isomorphisms `Hₙ(Y, f⁻¹(B)) ≅ Hₙ(Z, B)`. Then the images of `Y` and
of `B` in `X` form an excisive pair for the image of `Z`. -/
theorem isExcisiveFamily_pair_of_embeddings (T : C) {Y Z : TopCat.{w}} (f : Y ⟶ Z) (j : Z ⟶ X)
    (hf : IsEmbedding f) (hj : IsEmbedding j) {B : Set Z} {U V S : Set X} (hU : U = range (f ≫ j))
    (hV : V = j '' B) (hS : S = range j)
    (h : ∀ n, IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap f (mapsTo_preimage f B))
      T n)) : IsExcisiveFamily T ![U, V] S := by
  subst hU hV hS
  have hUS : range (f ≫ j) ⊆ range j := by
    rintro _ ⟨y, rfl⟩
    exact ⟨f y, rfl⟩
  refine isExcisiveFamily_pair_of_isIso T hUS (image_subset_range _ _) fun n ↦ ?_
  let e₁ : Y ≃ₜ TopCat.of (range (f ≫ j)) := (hj.comp hf).toHomeomorph
  let e₂ : Z ≃ₜ TopCat.of (range j) := hj.toHomeomorph
  have m₂ (z : Z) : e₂ z ∈ (Subtype.val ⁻¹' (j '' B) : Set (TopCat.of (range j))) ↔ z ∈ B :=
    ⟨fun ⟨z', hz', h⟩ ↦ hj.injective h ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  have m₁ (y : Y) : e₁ y ∈ (Subtype.val ⁻¹' (j '' B) : Set (TopCat.of (range (f ≫ j)))) ↔
      y ∈ f ⁻¹' B := m₂ (f y)
  let W₁ : Set (TopCat.of (range (f ≫ j))) := Subtype.val ⁻¹' (j '' B)
  let W₂ : Set (TopCat.of (range j)) := Subtype.val ⁻¹' (j '' B)
  let E₁ := TopPair.ofSubsetMap (TopCat.ofHom (e₁ : C(Y, _))) (B := f ⁻¹' B) (B' := W₁)
    fun y hy ↦ (m₁ y).2 hy
  let E₂ := TopPair.ofSubsetMap (TopCat.ofHom (e₂ : C(Z, _))) (B := B) (B' := W₂)
    fun y hy ↦ (m₂ y).2 hy
  let F₁ := TopPair.ofSubsetMap (subspaceInclusion hUS) (B := W₁) (B' := W₂) fun _ h ↦ h
  let F₂ := TopPair.ofSubsetMap f (mapsTo_preimage f B)
  have i₁ : IsIso E₁ := isIso_ofSubsetMap_of_homeomorph e₁ m₁
  have i₂ : IsIso E₂ := isIso_ofSubsetMap_of_homeomorph e₂ m₂
  have hm : MapsTo (f ≫ TopCat.ofHom (e₂ : C(Z, _))) (f ⁻¹' B) W₂ := fun y hy ↦ (m₂ (f y)).2 hy
  have hs₁ : E₁ ≫ F₁ = TopPair.ofSubsetMap _ hm :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hm rfl
  have hs₂ : F₂ ≫ E₂ = TopPair.ofSubsetMap _ hm :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hm rfl
  have hsq : E₁ ≫ F₁ = F₂ ≫ E₂ := hs₁.trans hs₂.symm
  have h' : IsIso (TopPair.singularHomologyMap F₂ T n) := h n
  have hq := congrArg (TopPair.singularHomologyMap · T n) hsq
  simp only [TopPair.singularHomologyMap_comp] at hq
  have k₁ : IsIso (TopPair.singularHomologyMap E₁ T n) := by
    unfold TopPair.singularHomologyMap SSetPair.homologyMap
    infer_instance
  have k₂ : IsIso (TopPair.singularHomologyMap E₂ T n) := by
    unfold TopPair.singularHomologyMap SSetPair.homologyMap
    infer_instance
  have k₃ : IsIso (TopPair.singularHomologyMap E₁ T n ≫ TopPair.singularHomologyMap F₁ T n) := by
    rw [hq]
    infer_instance
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap E₁ T n) _

/-- **Homeomorphisms**: a family is excisive if its preimage under a homeomorphism is excisive. -/
theorem IsExcisiveFamily.of_homeomorph {T : C} {Y Y' : TopCat.{w}} (e : Y ≃ₜ Y') {ι : Type}
    {F : ι → Set Y'} {S : Set Y'} (h : IsExcisiveFamily T (fun i ↦ e ⁻¹' F i) (e ⁻¹' S)) :
    IsExcisiveFamily T F S := by
  have hS : ∀ i, F i ⊆ S := fun i y hy ↦ by
    have := h.1 i (show e.symm y ∈ e ⁻¹' F i by simpa using hy)
    simpa using this
  refine ⟨hS, fun n ↦ ?_⟩
  let f : Y ⟶ Y' := TopCat.ofHom (e : C(Y, Y'))
  let f' : Y' ⟶ Y := TopCat.ofHom (e.symm : C(Y', Y))
  have h₁ : f ≫ f' = 𝟙 Y := TopCat.ext e.symm_apply_apply
  have h₂ : f' ≫ f = 𝟙 Y' := TopCat.ext e.apply_symm_apply
  have hF' : ∀ i, MapsTo f' (F i) (e ⁻¹' F i) := fun i y hy ↦ by
    change e (e.symm y) ∈ F i
    rwa [e.apply_symm_apply]
  let a := smallPairMap (fun i ↦ e ⁻¹' F i) F f id fun _ _ h ↦ h
  let b := smallPairMap F (fun i ↦ e ⁻¹' F i) f' id hF'
  have i₁ : IsIso a := ⟨b, SSetPair.hom_ext_right ((toSSet.map_comp f f').symm.trans
      ((congrArg toSSet.map h₁).trans (toSSet.map_id Y))),
    SSetPair.hom_ext_right ((toSSet.map_comp f' f).symm.trans
      ((congrArg toSSet.map h₂).trans (toSSet.map_id Y')))⟩
  have i₂ : IsIso (TopPair.ofSubsetMap f (B := e ⁻¹' S) (B' := S) fun _ h ↦ h) :=
    isIso_ofSubsetMap_of_homeomorph e fun _ ↦ Iff.rfl
  have hq := smallPairMap_comp_smallPairTo _ F f id (fun _ _ h ↦ h) h.1 hS (fun _ h ↦ h)
  have hq' := congrArg (SSetPair.homologyMap · T n) hq
  simp only [SSetPair.homologyMap_comp] at hq'
  have h₃ := h.2 n
  have k₁ : IsIso (SSetPair.homologyMap a T n) := by
    unfold SSetPair.homologyMap
    infer_instance
  have k₂ : IsIso (SSetPair.homologyMap (TopPair.toSSetPair.map
      (TopPair.ofSubsetMap f (B := e ⁻¹' S) (B' := S) fun _ h ↦ h)) T n) := by
    unfold SSetPair.homologyMap
    infer_instance
  have k₃ : IsIso (SSetPair.homologyMap a T n ≫ SSetPair.homologyMap (smallPairTo F hS) T n) := by
    rw [hq']
    infer_instance
  exact IsIso.of_isIso_comp_left (SSetPair.homologyMap a T n) _

end UnionSequence

section Deformation

variable {Y Z : TopCat.{w}}

/-- **Excision by a deformation.** Let `f : Y → Z` be an embedding whose image together with the
closed set `B` covers `Z`. Assume that a homotopy from the identity of `Z` to a map `ρ` preserves
`B` and the image of `f`, and that `ρ` maps an open neighbourhood `N` of `B` into `B`. Then `f`
induces isomorphisms `Hₙ(Y, f⁻¹(B)) ≅ Hₙ(Z, B)`. -/
theorem isIso_singularHomologyMap_of_deformation (f : Y ⟶ Z) (hf : IsEmbedding f) {B N : Set Z}
    (hB : IsClosed B) (hN : IsOpen N) (hBN : B ⊆ N) (hfB : range f ∪ B = univ) {ρ : Z ⟶ Z}
    (H : (𝟙 Z : Z ⟶ Z).hom.Homotopy ρ.hom) (hHB : ∀ t, ∀ z ∈ B, H (t, z) ∈ B)
    (hHf : ∀ t y, H (t, f y) ∈ range f) (hρ : MapsTo ρ N B) (T : C) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap f (mapsTo_preimage f B)) T n) := by
  let e := hf.toHomeomorph
  let K : C(unitInterval × Y, Y) :=
    ⟨fun p ↦ e.symm ⟨H (p.1, f p.2), hHf p.1 p.2⟩, by fun_prop⟩
  have hK (t : unitInterval) (y : Y) : f (K (t, y)) = H (t, f y) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨H (t, f y), hHf t y⟩)
  let σ : Y ⟶ Y := TopCat.ofHom ⟨fun y ↦ K (1, y), by fun_prop⟩
  have hσ (y : Y) : f (σ y) = ρ (f y) := (hK 1 y).trans (H.apply_one _)
  let HY : (𝟙 Y : Y ⟶ Y).hom.Homotopy σ.hom :=
    { toContinuousMap := K
      map_zero_left := fun y ↦ hf.injective ((hK 0 y).trans (H.apply_zero _))
      map_one_left := fun y ↦ rfl }
  let i := TopPair.ofSubsetMap (𝟙 Y) (B := f ⁻¹' B) (B' := f ⁻¹' N) fun _ h ↦ hBN h
  let i' := TopPair.ofSubsetMap (𝟙 Z) (B := B) (B' := N) hBN
  let r := TopPair.ofSubsetMap σ (B := f ⁻¹' N) (B' := f ⁻¹' B) fun y hy ↦ by
    rw [mem_preimage, hσ]
    exact hρ hy
  let r' := TopPair.ofSubsetMap ρ (B := N) (B' := B) hρ
  let φ := TopPair.ofSubsetMap f (mapsTo_preimage f B)
  let ψ := TopPair.ofSubsetMap f (mapsTo_preimage f N)
  have h₁ : i ≫ ψ = φ ≫ i' :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := f) _ _ (fun _ h ↦ hBN h) rfl).trans
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := f) _ _ (fun _ h ↦ hBN h) rfl).symm
  have hρf : σ ≫ f = f ≫ ρ := TopCat.ext hσ
  have h₂ : r ≫ φ = ψ ≫ r' :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := f ≫ ρ) _ _ (fun _ h ↦ hρ h) hρf).trans
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := f ≫ ρ) _ _ (fun _ h ↦ hρ h)
        rfl).symm
  have h₃ : TopPair.singularHomologyMap i T n ≫ TopPair.singularHomologyMap r T n = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_id,
      ← TopPair.ofSubsetMap_id (B := f ⁻¹' B) fun _ h ↦ h,
      (TopPair.ofSubsetHomotopy HY (B := f ⁻¹' B) (B' := f ⁻¹' B) fun t y hy ↦ by
        change f (K (t, y)) ∈ B
        rw [hK]
        exact hHB t _ hy).congr_singularHomologyMap T n]
    exact congrArg (TopPair.singularHomologyMap · T n)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := σ) _ _ _ (Category.id_comp _))
  have h₄ : TopPair.singularHomologyMap i' T n ≫ TopPair.singularHomologyMap r' T n = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_id,
      ← TopPair.ofSubsetMap_id (B := B) fun _ h ↦ h,
      (TopPair.ofSubsetHomotopy H (B := B) (B' := B) hHB).congr_singularHomologyMap T n]
    exact congrArg (TopPair.singularHomologyMap · T n)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := ρ) _ _ _ (Category.id_comp _))
  have h₅ : IsIso (TopPair.singularHomologyMap ψ T n) := by
    have hψ : TopPair.Hom.fst ψ = f := TopPair.ofSubsetMap_fst _ _
    refine TopPair.isIso_singularHomologyMap_of_open_cover T ψ (by rwa [hψ]) (fun y hy ↦ ?_)
      (fun b : Bool ↦ cond b N Bᶜ) (Bool.forall_bool.2 ⟨hB.isOpen_compl, hN⟩) ?_
      (Bool.forall_bool.2 ⟨.inr ?_, .inl ?_⟩) n
    · rw [TopPair.range_ofSubset_map, hψ] at hy
      rw [TopPair.range_ofSubset_map]
      exact hy
    · refine Set.union_eq_iUnion.symm.trans (eq_univ_of_forall fun z ↦ ?_)
      exact (em (z ∈ B)).imp (hBN ·) id
    · rw [hψ]
      exact fun z hz ↦ (hfB.symm.subset (mem_univ z)).resolve_right hz
    · rw [TopPair.range_ofSubset_map]
      exact subset_rfl
  have h₁' := congrArg (TopPair.singularHomologyMap · T n) h₁
  have h₂' := congrArg (TopPair.singularHomologyMap · T n) h₂
  simp only [TopPair.singularHomologyMap_comp] at h₁' h₂'
  refine ⟨TopPair.singularHomologyMap i' T n ≫ inv (TopPair.singularHomologyMap ψ T n) ≫
    TopPair.singularHomologyMap r T n, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁'.symm).trans ?_)
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact h₃
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (fun x ↦ _ ≫ _ ≫ x) h₂').trans ?_
    rw [IsIso.inv_hom_id_assoc]
    exact h₄

/-- **Excisive pairs from deformations.** Let `U` and `V` be subsets of `X` such that `V` is closed
in `U ∪ V`. Assume that a homotopy from the identity of `U ∪ V` to a map `ρ` preserves `U` and `V`,
and that `ρ` maps an open neighbourhood of `V` in `U ∪ V` into `V`. Then `(X; U, V)` is an
excisive triad. -/
theorem isExcisiveFamily_pair_of_deformation (T : C) {U V : Set X}
    (hV : IsClosed ((↑) ⁻¹' V : Set ↥(U ∪ V))) {N : Set (TopCat.of ↥(U ∪ V))} (hN : IsOpen N)
    (hVN : (↑) ⁻¹' V ⊆ N) {ρ : TopCat.of ↥(U ∪ V) ⟶ TopCat.of ↥(U ∪ V)}
    (H : (𝟙 (TopCat.of ↥(U ∪ V)) : _ ⟶ _).hom.Homotopy ρ.hom)
    (hHV : ∀ t z, z.1 ∈ V → (H (t, z)).1 ∈ V) (hHU : ∀ t z, z.1 ∈ U → (H (t, z)).1 ∈ U)
    (hρ : ∀ z ∈ N, (ρ z).1 ∈ V) : IsExcisiveFamily T ![U, V] (U ∪ V) := by
  refine isExcisiveFamily_pair_of_isIso T subset_union_left subset_union_right fun n ↦ ?_
  let B : Set (TopCat.of ↥(U ∪ V)) := Subtype.val ⁻¹' V
  let f := subspaceInclusion (subset_union_left (s := U) (t := V))
  have hr (z : TopCat.of ↥(U ∪ V)) (hz : z.1 ∈ U) : z ∈ range f := ⟨⟨z.1, hz⟩, rfl⟩
  have hc : range f ∪ B = univ := eq_univ_of_forall fun z ↦ z.2.elim (fun h ↦ .inl (hr z h)) .inr
  have hHf : ∀ t y, H (t, f y) ∈ range f := fun t y ↦ hr _ (hHU t (f y) y.2)
  exact isIso_singularHomologyMap_of_deformation f
    (IsEmbedding.inclusion (subset_union_left (s := U) (t := V))) (B := B) hV hN hVN hc H hHV hHf hρ
    T n

end Deformation

section FamilySequence

variable {ι κ : Type} (T : C) (F : ι → Set X) (F' : κ → Set X) (r : ι → κ)
  (hr : ∀ i, MapsTo (𝟙 X) (F i) (F' (r i))) (W : Set X)

/-- The inclusion of a subspace. -/
abbrev subspaceVal (W : Set X) : TopCat.of W ⟶ X := TopCat.ofHom ⟨Subtype.val, by fun_prop⟩

/-- The traces of the members of a family on a subspace. -/
abbrev traceFamily : ι → Set (TopCat.of W) := fun i ↦ Subtype.val ⁻¹' F i

/-- A singular simplex belongs to the subobject of the pair of a family if and only if its image
lies in a member of the family. -/
theorem mem_range_smallPair_iff {n : ℕ} (x : (smallPair F).right _⦋n⦌) :
    x ∈ range ((smallPair F).hom.app (op ⦋n⦌)) ↔ ∃ i, range (X.toSSetObjEquiv _ x) ⊆ F i :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ (mem_smallSingularSubcomplex_iff X F _).1 y.2,
    fun hx ↦ ⟨⟨x, (mem_smallSingularSubcomplex_iff X F _).2 hx⟩, rfl⟩⟩

/-- A singular simplex of `W` belongs to the subobject of the pair of a family of subsets of `X` if
and only if its image lies in the trace of a member on `W`. -/
theorem map_mem_range_smallPair_iff {n : ℕ} (x : (toSSet.obj (TopCat.of W)) _⦋n⦌) :
    (toSSet.map (subspaceVal W)).app (op ⦋n⦌) x ∈ range ((smallPair F).hom.app (op ⦋n⦌)) ↔
      ∃ i, range ((TopCat.of W).toSSetObjEquiv _ x) ⊆ traceFamily F W i := by
  refine (mem_range_smallPair_iff F _).trans (exists_congr fun i ↦ ?_)
  rw [range_toSSet_map, image_subset_iff]
  rfl

/-- The map of pairs of a refinement of families is the identity on the simplices of `X`. -/
theorem smallPairMap_id_app {n : ℕ} (y : (smallPair F).right _⦋n⦌) :
    (smallPairMap F F' (𝟙 X) r hr).right.app (op ⦋n⦌) y = y := by
  change (toSSet.map (𝟙 X)).app (op ⦋n⦌) y = y
  rw [toSSet.map_id]
  rfl

/-- The chains of `W` vanish modulo a family with a member that contains `W`. -/
theorem smallPair_comp_eq_zero {j : κ} (hj : W ⊆ F' j) :
    SSetPair.chainComplexMap (smallPairMap (traceFamily F W) F (subspaceVal W) id
        fun _ _ h ↦ h) T ≫ SSetPair.chainComplexMap (smallPairMap F F' (𝟙 X) r hr) T = 0 := by
  refine chainComplexMap_comp_eq_zero _ _ fun n x ↦ ?_
  rw [smallPairMap_id_app]
  refine (map_mem_range_smallPair_iff F' W x).2 ⟨j, fun y _ ↦ hj y.2⟩

/-- The sequence of the chains of `W` modulo the traces of the sets `F i`, of `X` modulo the sets
`F i`, and of `X` modulo the sets `F i` and `W`. -/
def familySequence {j : κ} (hj : W ⊆ F' j) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk _ _ (smallPair_comp_eq_zero T F F' r hr W hj)

/-- The sequence `TopComb.familySequence` is short exact if each member of the larger family lies in
`W` or in a member of the smaller family. -/
theorem familySequence_shortExact {j : κ} (hj : W ⊆ F' j)
    (hF' : ∀ j, F' j ⊆ W ∨ ∃ i, F' j ⊆ F i) : (familySequence T F F' r hr W hj).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hid := smallPairMap_id_app F F' r hr (n := n)
  refine (chainComplexMapSplitting _ _ n _ ?_ ?_ (fun x hx ↦ ?_) (fun x ↦ ?_)
    fun y hy ↦ ?_).shortExact
  · intro σ τ hστ
    refine ((TopCat.of W).toSSetObjEquiv _).injective (ContinuousMap.ext fun t ↦
      Subtype.val_injective ?_)
    exact DFunLike.congr_fun (congrArg (X.toSSetObjEquiv _) hστ) t
  · exact ⟨fun x y hxy ↦ (hid x).symm.trans (hxy.trans (hid y)), fun y ↦ ⟨y, hid y⟩⟩
  · exact (mem_range_smallPair_iff _ _).2 ((map_mem_range_smallPair_iff F W x).1 hx)
  · rw [hid]
    exact (map_mem_range_smallPair_iff F' W x).2 ⟨j, fun y _ ↦ hj y.2⟩
  · rw [hid] at hy
    obtain ⟨j, hy⟩ := (mem_range_smallPair_iff _ _).1 hy
    rcases hF' j with h | ⟨i, h⟩
    · refine .inr ((IsEmbedding.subtypeVal.isInducing.mem_range_toSSet_map_app_iff
        (f := subspaceVal W) _ y).2 ?_)
      exact (hy.trans h).trans fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
    · exact .inl ((mem_range_smallPair_iff _ _).2 ⟨i, hy.trans h⟩)

end FamilySequence

section Triple

variable {ι κ : Type} {T : C}

/-- A single set is an excisive family for itself. -/
theorem isExcisiveFamily_single (T : C) (Z : Set X) : IsExcisiveFamily T ![Z] Z := by
  have hZ : ∀ i, ![Z] i ⊆ Z := Fin.forall_fin_one.2 Subset.rfl
  refine ⟨hZ, fun n ↦ ?_⟩
  have : IsIso (smallPairTo ![Z] hZ) :=
    ⟨pairToSmall ![Z] (i := 0) Subset.rfl,
      SSetPair.hom_ext_right (Category.comp_id (𝟙 (toSSet.obj X))),
      SSetPair.hom_ext_right (Category.comp_id (𝟙 (toSSet.obj X)))⟩
  unfold SSetPair.homologyMap
  infer_instance

/-- A refinement of families that are excisive for the same set induces a quasi-isomorphism of the
relative chains. -/
theorem quasiIso_smallPairMap {F : ι → Set X} {F' : κ → Set X} {Z : Set X}
    (h : IsExcisiveFamily T F Z) (h' : IsExcisiveFamily T F' Z) (r : ι → κ)
    (hf : ∀ i, MapsTo (𝟙 X) (F i) (F' (r i))) :
    QuasiIso (SSetPair.chainComplexMap (smallPairMap F F' (𝟙 X) r hf) T) := by
  have h₁ := quasiIso_of_isExcisiveFamily h
  have h₂ := quasiIso_of_isExcisiveFamily h'
  have h₃ : SSetPair.chainComplexMap (smallPairMap F F' (𝟙 X) r hf) T ≫
      SSetPair.chainComplexMap (smallPairTo F' h'.1) T =
        SSetPair.chainComplexMap (smallPairTo F h.1) T :=
    (Functor.map_comp _ _ _).symm.trans (congrArg (SSetPair.chainComplexMap · T)
      (smallPairMap_id_comp_smallPairTo F F' r hf h.1 h'.1))
  rw [← h₃] at h₁
  exact quasiIso_of_comp_right _ (SSetPair.chainComplexMap (smallPairTo F' h'.1) T)

/-- A family that has the same relative homology as an excisive family is excisive. -/
theorem IsExcisiveFamily.of_quasiIso {F : ι → Set X} {F' : κ → Set X} {Z : Set X}
    (h' : IsExcisiveFamily T F' Z) (r : ι → κ) (hf : ∀ i, MapsTo (𝟙 X) (F i) (F' (r i)))
    (h : QuasiIso (SSetPair.chainComplexMap (smallPairMap F F' (𝟙 X) r hf) T)) :
    IsExcisiveFamily T F Z := by
  have hF : ∀ i, F i ⊆ Z := fun i _ hx ↦ h'.1 _ (hf i hx)
  refine ⟨hF, fun n ↦ ?_⟩
  have h₂ := quasiIso_of_isExcisiveFamily h'
  have h₃ : SSetPair.chainComplexMap (smallPairMap F F' (𝟙 X) r hf) T ≫
      SSetPair.chainComplexMap (smallPairTo F' h'.1) T =
        SSetPair.chainComplexMap (smallPairTo F hF) T :=
    (Functor.map_comp _ _ _).symm.trans (congrArg (SSetPair.chainComplexMap · T)
      (smallPairMap_id_comp_smallPairTo F F' r hf hF h'.1))
  have h₄ : QuasiIso (SSetPair.chainComplexMap (smallPairTo F hF) T) := h₃ ▸ inferInstance
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 (h₄.quasiIsoAt n)

/-- **A criterion for three sets.** Let the chains of `U` and `V` compute the relative homology of
`(X, Z₁₂)`, those of `Z₁₂` and `W` the relative homology of `(X, Z)`, and the chains of the traces
of `U` and `V` on `W` the relative homology of `(W, W ∩ Z₁₂)`. Then the chains of the three sets
`U`, `V`, `W` compute the relative homology of `(X, Z)`. -/
theorem isExcisiveFamily_triple {U V W Z₁₂ Z : Set X} (h₁₂ : IsExcisiveFamily T ![U, V] Z₁₂)
    (h : IsExcisiveFamily T ![Z₁₂, W] Z)
    (hW : IsExcisiveFamily T (traceFamily ![U, V] W) (Subtype.val ⁻¹' Z₁₂)) :
    IsExcisiveFamily T ![U, V, W] Z := by
  have r₁ : ∀ i, MapsTo (𝟙 X) (![U, V] i) (![U, V, W] (![0, 1] i)) :=
    Fin.forall_fin_two.2 ⟨mapsTo_id U, mapsTo_id V⟩
  have r₂ : ∀ i, MapsTo (𝟙 X) (![Z₁₂] i) (![Z₁₂, W] (![0] i)) :=
    Fin.forall_fin_one.2 (mapsTo_id Z₁₂)
  have r₃ : ∀ i, MapsTo (𝟙 X) (![U, V] i) (![Z₁₂] (![0, 0] i)) := Fin.forall_fin_two.2
    ⟨h₁₂.1 0, h₁₂.1 1⟩
  have r₄ : ∀ i, MapsTo (𝟙 X) (![U, V, W] i) (![Z₁₂, W] (![0, 0, 1] i)) :=
    Fin.forall_fin_succ.2 ⟨h₁₂.1 0, Fin.forall_fin_two.2 ⟨h₁₂.1 1, mapsTo_id W⟩⟩
  have r₅ : ∀ i, MapsTo (𝟙 (TopCat.of W)) (traceFamily ![U, V] W i)
      (traceFamily ![Z₁₂] W (![0, 0] i)) := fun i _ hx ↦ r₃ i hx
  let S₁ := familySequence T ![U, V] ![U, V, W] ![0, 1] r₁ W (j := 2) Subset.rfl
  let S₂ := familySequence T ![Z₁₂] ![Z₁₂, W] ![0] r₂ W (j := 1) Subset.rfl
  have e₁ : S₁.ShortExact := familySequence_shortExact T _ _ _ r₁ W (j := 2) Subset.rfl
    (Fin.forall_fin_succ.2 ⟨.inr ⟨0, Subset.rfl⟩, Fin.forall_fin_two.2
      ⟨.inr ⟨1, Subset.rfl⟩, .inl Subset.rfl⟩⟩)
  have e₂ : S₂.ShortExact := familySequence_shortExact T _ _ _ r₂ W (j := 1) Subset.rfl
    (Fin.forall_fin_two.2 ⟨.inr ⟨0, Subset.rfl⟩, .inl Subset.rfl⟩)
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := SSetPair.chainComplexMap (smallPairMap (traceFamily ![U, V] W)
        (traceFamily ![Z₁₂] W) (𝟙 _) ![0, 0] r₅) T
      τ₂ := SSetPair.chainComplexMap (smallPairMap ![U, V] ![Z₁₂] (𝟙 X) ![0, 0] r₃) T
      τ₃ := SSetPair.chainComplexMap (smallPairMap ![U, V, W] ![Z₁₂, W] (𝟙 X) ![0, 0, 1] r₄) T
      comm₁₂ := by
        dsimp only [S₁, S₂, familySequence]
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (SSetPair.chainComplexMap · T) (SSetPair.hom_ext_right rfl)
      comm₂₃ := by
        dsimp only [S₁, S₂, familySequence]
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (SSetPair.chainComplexMap · T) (SSetPair.hom_ext_right rfl) }
  have q₁ : QuasiIso φ.τ₁ := quasiIso_smallPairMap hW
    ((isExcisiveFamily_single T (X := TopCat.of W) (Subtype.val ⁻¹' Z₁₂)).reindex
      (traceFamily ![Z₁₂] W) id
      (Fin.forall_fin_one.2 Subset.rfl) id (Fin.forall_fin_one.2 Subset.rfl)) _ r₅
  have q₂ : QuasiIso φ.τ₂ := quasiIso_smallPairMap h₁₂ (isExcisiveFamily_single T Z₁₂) _ r₃
  exact h.of_quasiIso ![0, 0, 1] r₄
    (HomologicalComplex.HomologySequence.quasiIso_τ₃ φ e₁ e₂ q₁ q₂)

end Triple

end TopComb
