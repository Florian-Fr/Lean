module

public import TopComb.Cech.MayerVietorisNerve
public import TopComb.Cech.SubspacePair
public import TopComb.Cech.FullRel
public import TopComb.Cech.SmithSequence

@[expose] public section

/-!
# The Mayer–Vietoris sequence of a closed triad in Čech cohomology

Let `X` be a paracompact Hausdorff space, `C₁`, `C₂` closed subsets with `C₁ ∪ C₂ = X` and `A`
a closed subset. With `C₁₂ = C₁ ∩ C₂` and the subspaces `Cᵢ`, `C₁₂` carrying the traces of `A`,
the sequence

`⋯ → Ȟⁿ(X, A) → Ȟⁿ(C₁, A ∩ C₁) × Ȟⁿ(C₂, A ∩ C₂) → Ȟⁿ(C₁₂, A ∩ C₁₂) → Ȟⁿ⁺¹(X, A) → ⋯`

is exact, for every coefficient module `M` (`Cech.exact_mvToProd_mvFromProd`,
`Cech.exact_mvFromProd_mvConnecting`, `Cech.exact_mvConnecting_mvToProd`). The first map is the
pair of restrictions `(i₁^*, i₂^*)` (`Cech.mvToProd`), the second is `(a, b) ↦ j₁^* a - j₂^* b`
for the inclusions `jᵢ : C₁₂ → Cᵢ` (`Cech.mvFromProd`), and the connecting map
`Cech.mvConnecting` is natural for maps of triads (`Cech.mvConnecting_naturality`).

The construction is on the nerves. A covering is *centered* for a family `𝒜` of sets
(`Cech.GCovering.IsCentered`) if every member `W` has a point `x` lying in every set of `𝒜` that
meets `W`. For a finite family of closed sets the centered coverings are cofinal
(`Cech.isCofinal_isCentered`). On the nerve of a covering centered for `{A, C₁, C₂}` the full
subcomplexes `K̄(𝒰|S)` of the sets `S = X, C₁, C₂, C₁₂` and of their traces on `A` form a
Mayer–Vietoris quadruple (`Cech.GCovering.mvQuad`), whose sequence (`Smith.MVQuad`) is natural in
refinement. The direct limit is exact, and the limit groups are identified with the Čech groups
of `X` and of the closed subspaces by `Cech.cohomologyInFullIsoRel` and
`Cech.cohomologyInIsoOfClosedPair`.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Cech

open GCovering

universe w u v

section ExactTransport

/-- **Exactness is invariant under isomorphisms of sequences**: for linear equivalences `eᵢ`
with `f' e₀ = e₁ f` and `g' e₁ = e₂ g`, exactness of `f, g` gives exactness of `f', g'`. -/
theorem exact_of_linearEquiv {R : Type*} [Ring R] {M₀ M₁ M₂ N₀ N₁ N₂ : Type*} [AddCommGroup M₀]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module R M₀] [Module R M₁] [Module R M₂] [Module R N₀] [Module R N₁] [Module R N₂]
    {f : M₀ →ₗ[R] M₁} {g : M₁ →ₗ[R] M₂} {f' : N₀ →ₗ[R] N₁} {g' : N₁ →ₗ[R] N₂}
    (e₀ : M₀ ≃ₗ[R] N₀) (e₁ : M₁ ≃ₗ[R] N₁) (e₂ : M₂ ≃ₗ[R] N₂) (h₁ : ∀ x, f' (e₀ x) = e₁ (f x))
    (h₂ : ∀ y, g' (e₁ y) = e₂ (g y)) (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y
  obtain ⟨y, rfl⟩ := e₁.surjective y
  rw [h₂, LinearEquiv.map_eq_zero_iff, h y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e₀ x, h₁ x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := e₀.surjective x
    exact ⟨x, e₁.injective ((h₁ x).symm.trans hx)⟩

end ExactTransport

section ColimitProd

variable {J : Type w} [SmallCategory J] {R : Type v} [Ring R] {F₀ F₁ F₂ F₃ : J ⥤ ModuleCat.{u} R}

/-- The pairing `(a₁, a₂) : F₀ → F₁ × F₂` of two natural transformations. -/
def prodDiagramLift (a₁ : F₀ ⟶ F₁) (a₂ : F₀ ⟶ F₂) : F₀ ⟶ prodDiagram F₁ F₂ where
  app j := ModuleCat.ofHom ((a₁.app j).hom.prod (a₂.app j).hom)
  naturality _ _ h := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (a₁.naturality h)) x
    · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (a₂.naturality h)) x

/-- The sum `b₁ + b₂ : F₁ × F₂ → F₃` of two natural transformations. -/
def prodDiagramDesc (b₁ : F₁ ⟶ F₃) (b₂ : F₂ ⟶ F₃) : prodDiagram F₁ F₂ ⟶ F₃ where
  app j := ModuleCat.ofHom ((b₁.app j).hom.coprod (b₂.app j).hom)
  naturality _ _ h := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change (b₁.app _).hom ((F₁.map h).hom x.1) + (b₂.app _).hom ((F₂.map h).hom x.2) =
      (F₃.map h).hom ((b₁.app _).hom x.1 + (b₂.app _).hom x.2)
    rw [map_add]
    exact congrArg₂ (· + ·)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (b₁.naturality h)) x.1)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (b₂.naturality h)) x.2)

variable [UnivLE.{w, u}]

/-- The map of colimits of a negated natural transformation is the negated map. -/
theorem colimMap_neg (α : F₁ ⟶ F₂) : colimMap (-α) = -colimMap α :=
  colimit.hom_ext fun j => by
    rw [ι_colimMap, NatTrans.app_neg, Preadditive.neg_comp, Preadditive.comp_neg, ι_colimMap]

theorem colimitProdIso_apply_colimMap_lift (a₁ : F₀ ⟶ F₁) (a₂ : F₀ ⟶ F₂)
    (x : (colimit F₀ : ModuleCat.{u} R)) :
    (colimitProdIso F₁ F₂).hom.hom ((colimMap (prodDiagramLift a₁ a₂)).hom x) =
      ((colimMap a₁).hom x, (colimMap a₂).hom x) := by
  have e₁ : prodDiagramLift a₁ a₂ ≫ prodDiagramFst F₁ F₂ = a₁ := by ext; rfl
  have e₂ : prodDiagramLift a₁ a₂ ≫ prodDiagramSnd F₁ F₂ = a₂ := by ext; rfl
  refine Prod.ext ?_ ?_
  · change (colimMap (prodDiagramLift a₁ a₂) ≫ colimMap (prodDiagramFst F₁ F₂)).hom x = _
    rw [colimMap_comp_colimMap, e₁]
  · change (colimMap (prodDiagramLift a₁ a₂) ≫ colimMap (prodDiagramSnd F₁ F₂)).hom x = _
    rw [colimMap_comp_colimMap, e₂]

theorem colimMap_desc_apply_colimitProdIso_symm (b₁ : F₁ ⟶ F₃) (b₂ : F₂ ⟶ F₃)
    (y : (colimit F₁).carrier × (colimit F₂).carrier) :
    (colimMap (prodDiagramDesc b₁ b₂)).hom ((colimitProdIso F₁ F₂).inv.hom y) =
      (colimMap b₁).hom y.1 + (colimMap b₂).hom y.2 := by
  have e₁ : prodDiagramInl F₁ F₂ ≫ prodDiagramDesc b₁ b₂ = b₁ := by
    ext j z
    change (b₁.app j).hom z + (b₂.app j).hom 0 = _
    rw [map_zero, add_zero]
  have e₂ : prodDiagramInr F₁ F₂ ≫ prodDiagramDesc b₁ b₂ = b₂ := by
    ext j z
    change (b₁.app j).hom 0 + (b₂.app j).hom z = _
    rw [map_zero, zero_add]
  change (colimMap (prodDiagramDesc b₁ b₂)).hom ((colimMap (prodDiagramInl F₁ F₂)).hom y.1 +
    (colimMap (prodDiagramInr F₁ F₂)).hom y.2) = _
  rw [map_add]
  change (colimMap (prodDiagramInl F₁ F₂) ≫ colimMap (prodDiagramDesc b₁ b₂)).hom y.1 +
    (colimMap (prodDiagramInr F₁ F₂) ≫ colimMap (prodDiagramDesc b₁ b₂)).hom y.2 = _
  rw [colimMap_comp_colimMap, colimMap_comp_colimMap, e₁, e₂]

variable [IsFiltered J]

/-- **Filtered colimits of exact sequences with a product in the middle**: if
`F₀ → F₁ × F₂ → F₃`, `x ↦ (a₁ x, a₂ x)`, `(y, z) ↦ b₁ y + b₂ z`, is exact at every object, so is
the sequence of the colimits. -/
theorem exact_colimMap_lift_desc (a₁ : F₀ ⟶ F₁) (a₂ : F₀ ⟶ F₂) (b₁ : F₁ ⟶ F₃) (b₂ : F₂ ⟶ F₃)
    (h : ∀ j, Function.Exact ((a₁.app j).hom.prod (a₂.app j).hom)
      ((b₁.app j).hom.coprod (b₂.app j).hom)) :
    Function.Exact ((colimMap a₁).hom.prod (colimMap a₂).hom)
      ((colimMap b₁).hom.coprod (colimMap b₂).hom) := by
  refine exact_of_linearEquiv (LinearEquiv.refl R _) (colimitProdIso F₁ F₂).toLinearEquiv
    (LinearEquiv.refl R _) (fun x => (colimitProdIso_apply_colimMap_lift a₁ a₂ x).symm)
    (fun y => ?_) (exact_colimMap (prodDiagramLift a₁ a₂) (prodDiagramDesc b₁ b₂) h)
  change (colimMap b₁).hom ((colimitProdIso F₁ F₂).hom.hom y).1 +
      (colimMap b₂).hom ((colimitProdIso F₁ F₂).hom.hom y).2 =
        (colimMap (prodDiagramDesc b₁ b₂)).hom y
  rw [← colimMap_desc_apply_colimitProdIso_symm b₁ b₂]
  change (colimMap (prodDiagramDesc b₁ b₂)).hom
    (((colimitProdIso F₁ F₂).hom ≫ (colimitProdIso F₁ F₂).inv).hom y) = _
  rw [Iso.hom_inv_id]
  rfl

/-- **Filtered colimits of exact sequences starting with a product.** -/
theorem exact_colimMap_desc (b₁ : F₁ ⟶ F₃) (b₂ : F₂ ⟶ F₃) (c : F₃ ⟶ F₀)
    (h : ∀ j, Function.Exact ((b₁.app j).hom.coprod (b₂.app j).hom) (c.app j).hom) :
    Function.Exact ((colimMap b₁).hom.coprod (colimMap b₂).hom) (colimMap c).hom := by
  refine exact_of_linearEquiv (colimitProdIso F₁ F₂).toLinearEquiv (LinearEquiv.refl R _)
    (LinearEquiv.refl R _) (fun x => ?_) (fun _ => rfl)
    (exact_colimMap (prodDiagramDesc b₁ b₂) c h)
  change (colimMap b₁).hom ((colimitProdIso F₁ F₂).hom.hom x).1 +
      (colimMap b₂).hom ((colimitProdIso F₁ F₂).hom.hom x).2 =
        (colimMap (prodDiagramDesc b₁ b₂)).hom x
  rw [← colimMap_desc_apply_colimitProdIso_symm b₁ b₂]
  change (colimMap (prodDiagramDesc b₁ b₂)).hom
    (((colimitProdIso F₁ F₂).hom ≫ (colimitProdIso F₁ F₂).inv).hom x) = _
  rw [Iso.hom_inv_id]
  rfl

/-- **Filtered colimits of exact sequences ending with a product.** -/
theorem exact_colimMap_lift (c : F₃ ⟶ F₀) (a₁ : F₀ ⟶ F₁) (a₂ : F₀ ⟶ F₂)
    (h : ∀ j, Function.Exact (c.app j).hom ((a₁.app j).hom.prod (a₂.app j).hom)) :
    Function.Exact (colimMap c).hom ((colimMap a₁).hom.prod (colimMap a₂).hom) :=
  exact_of_linearEquiv (LinearEquiv.refl R _) (LinearEquiv.refl R _)
    (colimitProdIso F₁ F₂).toLinearEquiv (fun _ => rfl)
    (fun y => (colimitProdIso_apply_colimMap_lift a₁ a₂ y).symm)
    (exact_colimMap c (prodDiagramLift a₁ a₂) h)

end ColimitProd

section Cofinal

variable {G : Type*} [Group G] {X : Type u} [MulAction G X] [TopologicalSpace X]
  {R : Type v} [CommRing R]

/-- **A cofinal set of `G`-coverings is filtered.** -/
theorem isFiltered_of_isCofinal {S : Set (GCovering G X)} (hS : IsCofinal S) : IsFiltered S := by
  have : IsDirectedOrder S := ⟨fun a b => by
    obtain ⟨c, hac, hbc⟩ := (GCovering.isDirectedOrder (G := G) (X := X)).directed a.1 b.1
    obtain ⟨d, hd, hcd⟩ := hS c
    exact ⟨⟨d, hd⟩, hac.trans hcd, hbc.trans hcd⟩⟩
  have : Nonempty S := by
    obtain ⟨𝒱, h𝒱, -⟩ := hS (Classical.arbitrary _)
    exact ⟨⟨𝒱, h𝒱⟩⟩
  exact isFiltered_of_directed_le_nonempty _

variable (k : NerveKind) {A B : Set X} (hBA : B ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Cofinal systems of coverings for pairs of subsets**: the colimit of
`Hⁿ(K(𝒰|A), K(𝒰|B); M)` over a cofinal set `S` of `G`-coverings is `Ȟⁿ_X(A, B; M)`. -/
def cohomologyInIsoOfIsCofinal {S : Set (GCovering G X)} (hS : IsCofinal S) :
    colimit ((Subtype.mono_coe (· ∈ S)).functor ⋙ cohomologyInDiagram G X k hBA M n) ≅
      cohomologyIn G X hBA M n k :=
  haveI := final_of_isCofinal hS
  Functor.Final.colimitIso _ _

/-- The isomorphism `Cech.cohomologyInIsoOfIsCofinal` is compatible with the maps from the
nerves. -/
@[reassoc (attr := simp)]
theorem ι_cohomologyInIsoOfIsCofinal_hom {S : Set (GCovering G X)} (hS : IsCofinal S) (𝒰 : S) :
    colimit.ι ((Subtype.mono_coe (· ∈ S)).functor ⋙ cohomologyInDiagram G X k hBA M n) 𝒰 ≫
      (cohomologyInIsoOfIsCofinal k hBA M n hS).hom = toCohomologyIn k hBA M n 𝒰.1 := by
  have := final_of_isCofinal hS
  exact colimit.ι_pre _ _ _

end Cofinal

section Restrict

variable (G : Type*) [Group G] {X : Type u} [MulAction G X] [TopologicalSpace X]
  (k : NerveKind) {A B A' B' : Set X} (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : A' ⊆ A)
  (hB : B' ⊆ B) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The maps `Hⁿ(K(𝒰|A), K(𝒰|B)) → Hⁿ(K(𝒰|A'), K(𝒰|B'))` of the inclusions, for `A' ⊆ A` and
`B' ⊆ B`, natural in `𝒰`. -/
def cohomologyInDiagramRestrict :
    cohomologyInDiagram G X k hBA M n ⟶ cohomologyInDiagram G X k hBA' M n where
  app 𝒰 := Smith.cohomologyMap (Smith.tripleChainMap R
    (f := SimplicialMap.id 𝒰.nerve.toPreAbstractSimplicialComplex)
    (Smith.image_id_mem (𝒰.subnerve_mono (k := k) hB))
    (Smith.image_id_mem (𝒰.subnerve_mono (k := k) hA))
    (𝒰.subnerve_mono hBA') (𝒰.subnerve_mono hBA)) M n
  naturality 𝒰 𝒱 h := by
    have hp : IsProjectionAlong id 𝒱 𝒰 _ := (leOfHom h).isProjection_projection
    exact Smith.cohomologyMap_comm ((Smith.tripleChainMap_comp_eq (h := hp.simplicialMap)
      (hh := fun _ hs => hp.image_mem_subnerve (k := k) hB hs)
      (hh' := fun _ hs => hp.image_mem_subnerve (k := k) hA hs)
        (hgf := fun v => congrArg hp.simplicialMap (SimplicialMap.id_apply v)) ..).trans
        (Smith.tripleChainMap_comp_eq (h := hp.simplicialMap)
          (hh := fun _ hs => hp.image_mem_subnerve (k := k) hB hs)
          (hh' := fun _ hs => hp.image_mem_subnerve (k := k) hA hs)
          (hgf := fun _ => SimplicialMap.id_apply _) ..).symm) M n

end Restrict

section FullRel

variable {G : Type*} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {A B : Set X} {A' B' : Set Y} (hBA : B ⊆ A) (hBA' : B' ⊆ A')
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

variable (G) in
/-- **The comparison map** `Ȟⁿ_X(A, B)` built on `K̄` `→` `Ȟⁿ_X(A, B)` built on `K`, the colimit
of the maps of the inclusions `(K(𝒰|A), K(𝒰|B)) → (K̄(𝒰|A), K̄(𝒰|B))`; an isomorphism for
paracompact Hausdorff spaces (`Cech.cohomologyInFullIsoRel`). -/
def cohomologyInFullToRel : cohomologyIn G X hBA M n .full ⟶ cohomologyIn G X hBA M n .rel :=
  colimMap (cohomologyInDiagramFullToRel G hBA M n)

/-- The comparison of `K̄` with `K` on the nerve of a covering. -/
@[reassoc]
theorem toCohomologyIn_cohomologyInFullToRel (𝒰 : GCovering G X) :
    toCohomologyIn .full hBA M n 𝒰 ≫ cohomologyInFullToRel G hBA M n =
      (cohomologyInDiagramFullToRel G hBA M n).app 𝒰 ≫ toCohomologyIn .rel hBA M n 𝒰 :=
  ι_colimMap _ _

/-- **Maps of triples commute with the comparison of `K̄` with `K`**, on the nerve of a
covering `𝒰`: for a projection `p` along `f` from `𝒱` to `𝒰`, `f^*` after the comparison is the
comparison after `p^*`. -/
@[reassoc]
theorem toCohomologyIn_fullToRel_cohomologyInMap {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    {𝒰 : GCovering G Y} {𝒱 : GCovering G X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsProjectionAlong f 𝒱 𝒰 p) :
    toCohomologyIn .full hBA' M n 𝒰 ≫ cohomologyInFullToRel G hBA' M n ≫
        cohomologyInMap .rel M n hf hfe hBA hBA' hA hB =
      hp.tripleCohomologyMap .full hBA hBA' hA hB M n ≫ toCohomologyIn .full hBA M n 𝒱 ≫
        cohomologyInFullToRel G hBA M n := by
  refine (toCohomologyIn_cohomologyInFullToRel_assoc hBA' M n 𝒰 _).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (toCohomologyIn_comp_cohomologyInMap hf hfe hp hA hB)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (toCohomologyIn_cohomologyInFullToRel hBA M n 𝒱).symm))
  have hB' : ∀ ⦃s⦄, s ∈ 𝒱.nerveRel B → s.image hp.simplicialMap ∈ 𝒰.nerveFull B' :=
    fun _ hs => hp.image_mem_subnerve (k := .full) hB (𝒱.nerveRel_le_nerveFull B hs)
  have hA' : ∀ ⦃s⦄, s ∈ 𝒱.nerveRel A → s.image hp.simplicialMap ∈ 𝒰.nerveFull A' :=
    fun _ hs => hp.image_mem_subnerve (k := .full) hA (𝒱.nerveRel_le_nerveFull A hs)
  have hsq : (cohomologyInDiagramFullToRel G hBA' M n).app 𝒰 ≫
      hp.tripleCohomologyMap .rel hBA hBA' hA hB M n =
      hp.tripleCohomologyMap .full hBA hBA' hA hB M n ≫
        (cohomologyInDiagramFullToRel G hBA M n).app 𝒱 :=
    Smith.cohomologyMap_comm ((Smith.tripleChainMap_comp_eq
    (h := hp.simplicialMap) (hh := hB') (hh' := hA')
    (hgf := fun _ => SimplicialMap.id_apply _) ..).trans
    (Smith.tripleChainMap_comp_eq (h := hp.simplicialMap) (hh := hB') (hh' := hA')
      (hgf := fun v => congrArg hp.simplicialMap (SimplicialMap.id_apply v)) ..).symm) M n
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsq).trans (Category.assoc _ _ _))

omit [MulAction G X] [MulAction G Y] in
/-- **Triple chain maps depend only on the simplicial map.** -/
theorem _root_.TopComb.Smith.tripleChainMap_congr {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {K₂ : AbstractSimplicialComplex κ}
    {L L' : PreAbstractSimplicialComplex ι} {L₂ L₂' : PreAbstractSimplicialComplex κ}
    (hLL' : L ≤ L') (hLL₂ : L₂ ≤ L₂')
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}
    (hfg : f = g) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
    (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂')
    (hg : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image g ∈ L₂)
    (hg' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image g ∈ L₂') :
    Smith.tripleChainMap R hf hf' hLL' hLL₂ = Smith.tripleChainMap R hg hg' hLL' hLL₂ := by
  subst hfg
  rfl

/-- **The comparison of `K̄` with `K` commutes with restrictions**, on the nerve of a covering:
for `S' ⊆ S` and `B' ⊆ B`, the map of the identity `Ȟⁿ_X(S, B) → Ȟⁿ_X(S', B')` after the
comparison is the comparison after the restriction of the nerve. -/
theorem toCohomologyIn_fullToRel_cohomologyInMap_id {S S' T T' : Set X} (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') (hS : S' ⊆ S) (hT : T' ⊆ T) (𝒰 : GCovering G X) :
    toCohomologyIn .full hTS M n 𝒰 ≫ cohomologyInFullToRel G hTS M n ≫
        cohomologyInMap .rel M n continuous_id (fun _ _ => rfl) hTS' hTS hS hT =
      (cohomologyInDiagramRestrict G .full hTS hTS' hS hT M n).app 𝒰 ≫
        toCohomologyIn .full hTS' M n 𝒰 ≫ cohomologyInFullToRel G hTS' M n := by
  refine (toCohomologyIn_fullToRel_cohomologyInMap hTS' hTS M n continuous_id (fun _ _ => rfl)
    hS hT (isProjection_id 𝒰)).trans (congrArg (· ≫ _) ?_)
  refine congrArg (Smith.cohomologyMap · M n) (Smith.tripleChainMap_congr _ _ ?_ _ _ _ _)
  exact DFunLike.ext _ _ fun v => (SimplicialMap.id_apply v).symm

theorem toCohomologyIn_fullToRel_cohomologyInMap_id_assoc {S S' T T' : Set X} (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') (hS : S' ⊆ S) (hT : T' ⊆ T) (𝒰 : GCovering G X) {W : ModuleCat.{max u v} R}
    (h : cohomologyIn G X hTS' M n .rel ⟶ W) :
    toCohomologyIn .full hTS M n 𝒰 ≫ cohomologyInFullToRel G hTS M n ≫
        cohomologyInMap .rel M n continuous_id (fun _ _ => rfl) hTS' hTS hS hT ≫ h =
      (cohomologyInDiagramRestrict G .full hTS hTS' hS hT M n).app 𝒰 ≫
        toCohomologyIn .full hTS' M n 𝒰 ≫ cohomologyInFullToRel G hTS' M n ≫ h := by
  have e := congrArg (· ≫ h) (toCohomologyIn_fullToRel_cohomologyInMap_id M n hTS hTS' hS hT 𝒰)
  simp only [Category.assoc] at e
  exact e

end FullRel

section Centered

variable {X : Type u} [TopologicalSpace X]

namespace GCovering

/-- **Coverings centered for a family of sets**: every vertex `W` of the nerve contains a point
`x` lying in every set of the family `𝒜` that meets `W`. -/
def IsCentered (𝒰 : Covering X) (𝒜 : Set (Set X)) : Prop :=
  ∀ W : 𝒰.Vertex, ∃ x ∈ W.val, ∀ S ∈ 𝒜, (W.val ∩ S).Nonempty → x ∈ S

end GCovering

/-- **Centered coverings are cofinal** for a finite family `𝒜` of closed sets: a covering `𝒰`
is refined by the sets `U_x \ ⋃ {S ∈ 𝒜 | x ∉ S}`, `x ∈ U_x ∈ 𝒰`, centered at `x`. -/
theorem isCofinal_isCentered {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) (hcl : ∀ S ∈ 𝒜, IsClosed S) :
    IsCofinal {𝒰 : Covering X | 𝒰.IsCentered 𝒜} := by
  intro 𝒰
  choose U hU hxU using 𝒰.exists_mem
  let W : X → Set X := fun x => U x \ ⋃ S ∈ {S ∈ 𝒜 | x ∉ S}, S
  have hW : ∀ x, x ∈ W x := fun x => ⟨hxU x, by
    simp only [mem_iUnion]
    rintro ⟨S, ⟨-, hxS⟩, hx⟩
    exact hxS hx⟩
  have hWo : ∀ x, IsOpen (W x) := fun x => (𝒰.isOpen _ (hU x)).sdiff
    ((h𝒜.subset (sep_subset _ _)).isClosed_biUnion fun S hS => hcl S hS.1)
  refine ⟨GCovering.ofSets (range W) (by rintro _ ⟨x, rfl⟩; exact hWo x)
    (sUnion_eq_univ_iff.2 fun x => ⟨W x, ⟨x, rfl⟩, hW x⟩), ?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, -⟩
    refine ⟨x, hW x, fun S hS ⟨y, hyW, hyS⟩ => ?_⟩
    by_contra hxS
    exact hyW.2 (mem_biUnion ⟨hS, hxS⟩ hyS)
  · rintro _ ⟨x, rfl⟩
    exact ⟨U x, hU x, sdiff_subset⟩

variable {A C₁ C₂ : Set X}

namespace GCovering

/-- **The Mayer–Vietoris quadruple of a centered covering**: for `C₁ ∪ C₂ = X` and a covering
`𝒰` centered for `{A, C₁, C₂}`, the full subcomplexes `K̄(𝒰|S)` of `S = X, C₁, C₂, C₁ ∩ C₂`
and of their traces on `A` form a Mayer–Vietoris quadruple on the nerve. -/
def mvQuad (𝒰 : Covering X) (hcov : C₁ ∪ C₂ = univ) (h : 𝒰.IsCentered {A, C₁, C₂}) :
    Smith.MVQuad 𝒰.nerve where
  L₀ := 𝒰.subnerve .full A
  L₀' := 𝒰.subnerve .full univ
  L₁ := 𝒰.subnerve .full (A ∩ C₁)
  L₁' := 𝒰.subnerve .full C₁
  L₂ := 𝒰.subnerve .full (A ∩ C₂)
  L₂' := 𝒰.subnerve .full C₂
  L₃ := 𝒰.subnerve .full (A ∩ (C₁ ∩ C₂))
  L₃' := 𝒰.subnerve .full (C₁ ∩ C₂)
  le₀ := 𝒰.subnerve_mono (subset_univ A)
  le₁ := 𝒰.subnerve_mono inter_subset_right
  le₂ := 𝒰.subnerve_mono inter_subset_right
  le₃ := 𝒰.subnerve_mono inter_subset_right
  le₃₁ := 𝒰.subnerve_mono (inter_subset_inter_right A inter_subset_left)
  le₃₁' := 𝒰.subnerve_mono inter_subset_left
  le₃₂ := 𝒰.subnerve_mono (inter_subset_inter_right A inter_subset_right)
  le₃₂' := 𝒰.subnerve_mono inter_subset_right
  le₁₀ := 𝒰.subnerve_mono inter_subset_left
  le₁₀' := 𝒰.subnerve_mono (subset_univ C₁)
  le₂₀ := 𝒰.subnerve_mono inter_subset_left
  le₂₀' := 𝒰.subnerve_mono (subset_univ C₂)
  cover s hs := by
    obtain ⟨x, hx⟩ := hs.1.2
    rcases (hcov ▸ mem_univ x : x ∈ C₁ ∪ C₂) with h₁ | h₂
    · exact Or.inl ⟨hs.1, fun V hV => ⟨x, mem_iInter₂.mp hx V hV, h₁⟩⟩
    · exact Or.inr ⟨hs.1, fun V hV => ⟨x, mem_iInter₂.mp hx V hV, h₂⟩⟩
  sep₁ s h₁ h₀ := ⟨h₁.1, fun V hV => by
    obtain ⟨x, hxV, hx⟩ := h V
    exact ⟨x, hxV, hx A (Or.inl rfl) (h₀.2 hV), hx C₁ (Or.inr (Or.inl rfl)) (h₁.2 hV)⟩⟩
  sep₂ s h₂ h₀ := ⟨h₂.1, fun V hV => by
    obtain ⟨x, hxV, hx⟩ := h V
    exact ⟨x, hxV, hx A (Or.inl rfl) (h₀.2 hV), hx C₂ (Or.inr (Or.inr rfl)) (h₂.2 hV)⟩⟩
  sep₃ s h₁ h₂ := ⟨h₁.1, fun V hV => by
    obtain ⟨x, hxV, hx⟩ := h V
    exact ⟨x, hxV, hx C₁ (Or.inr (Or.inl rfl)) (h₁.2 hV),
      hx C₂ (Or.inr (Or.inr rfl)) (h₂.2 hV)⟩⟩
  sep₄ s h₃ h₁ := ⟨h₃.1, fun V hV => by
    obtain ⟨x, hxV, hx⟩ := h V
    exact ⟨x, hxV, hx A (Or.inl rfl)
      ((h₁.2 hV).mono (inter_subset_inter_right _ inter_subset_left)),
      hx C₁ (Or.inr (Or.inl rfl))
        ((h₃.2 hV).mono (inter_subset_inter_right _ inter_subset_left)),
      hx C₂ (Or.inr (Or.inr rfl))
        ((h₃.2 hV).mono (inter_subset_inter_right _ inter_subset_right))⟩⟩

/-- **Projections along maps of triads are maps of Mayer–Vietoris quadruples**: for
`f(A') ⊆ A` and `f(C'ᵢ) ⊆ Cᵢ`, a projection along `f` maps each of the full subcomplexes for
`𝒱` into the corresponding one for `𝒰`. -/
theorem mapsTo_mvQuad {X' : Type u} [TopologicalSpace X'] {A' C₁' C₂' : Set X'} {f : X' → X}
    (hA : A' ⊆ f ⁻¹' A) (h₁ : C₁' ⊆ f ⁻¹' C₁) (h₂ : C₂' ⊆ f ⁻¹' C₂) {𝒱 : Covering X'}
    {𝒰 : Covering X} (hcov' : C₁' ∪ C₂' = univ) (hcov : C₁ ∪ C₂ = univ)
    (h𝒱 : 𝒱.IsCentered {A', C₁', C₂'}) (h𝒰 : 𝒰.IsCentered {A, C₁, C₂})
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong f 𝒱 𝒰 p) :
    Smith.MVQuad.MapsTo (𝒱.mvQuad hcov' h𝒱) (𝒰.mvQuad hcov h𝒰) hp.simplicialMap where
  h₀ _ hs := hp.image_mem_subnerve hA hs
  h₀' _ hs := hp.image_mem_subnerve (show (univ : Set X') ⊆ f ⁻¹' univ from fun _ _ => trivial) hs
  h₁ _ hs := hp.image_mem_subnerve (inter_subset_inter hA h₁) hs
  h₁' _ hs := hp.image_mem_subnerve h₁ hs
  h₂ _ hs := hp.image_mem_subnerve (inter_subset_inter hA h₂) hs
  h₂' _ hs := hp.image_mem_subnerve h₂ hs
  h₃ _ hs := hp.image_mem_subnerve (inter_subset_inter hA (inter_subset_inter h₁ h₂)) hs
  h₃' _ hs := hp.image_mem_subnerve (inter_subset_inter h₁ h₂) hs

end GCovering

end Centered

section Diagrams

variable {X : Type u} [TopologicalSpace X] (A C₁ C₂ : Set X)

/-- **The coverings centered for `{A, C₁, C₂}`**, the index set of the Mayer–Vietoris sequences
of the nerves. -/
abbrev mvIndex : Set (Covering X) :=
  {𝒰 : Covering X | 𝒰.IsCentered {A, C₁, C₂}}

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The diagram `𝒰 ↦ Hⁿ(K̄(𝒰|S), K̄(𝒰|B); M)` over the coverings centered for `{A, C₁, C₂}`. -/
abbrev mvDiagram {B S : Set X} (hBS : B ⊆ S) : mvIndex A C₁ C₂ ⥤ ModuleCat.{max u v} R :=
  (Subtype.mono_coe (· ∈ mvIndex A C₁ C₂)).functor ⋙
    cohomologyInDiagram PUnit.{1} X .full hBS M n

/-- The maps of the inclusions `(K̄(𝒰|S'), K̄(𝒰|B')) → (K̄(𝒰|S), K̄(𝒰|B))` over the centered
coverings. -/
abbrev mvRestrict {B S B' S' : Set X} (hBS : B ⊆ S) (hBS' : B' ⊆ S') (hS : S' ⊆ S)
    (hB : B' ⊆ B) : mvDiagram A C₁ C₂ M n hBS ⟶ mvDiagram A C₁ C₂ M n hBS' :=
  Functor.whiskerLeft _ (cohomologyInDiagramRestrict PUnit.{1} .full hBS hBS' hS hB M n)

/-- The restriction `Hⁿ(K̄(𝒰), K̄(𝒰|A)) → Hⁿ(K̄(𝒰|C₁), K̄(𝒰|A ∩ C₁))`. -/
abbrev mvI₁ :=
  mvRestrict A C₁ C₂ M n (subset_univ A) (inter_subset_right : A ∩ C₁ ⊆ C₁) (subset_univ C₁)
    inter_subset_left

/-- The restriction `Hⁿ(K̄(𝒰), K̄(𝒰|A)) → Hⁿ(K̄(𝒰|C₂), K̄(𝒰|A ∩ C₂))`. -/
abbrev mvI₂ :=
  mvRestrict A C₁ C₂ M n (subset_univ A) (inter_subset_right : A ∩ C₂ ⊆ C₂) (subset_univ C₂)
    inter_subset_left

/-- The restriction `Hⁿ(K̄(𝒰|C₁), K̄(𝒰|A ∩ C₁)) → Hⁿ(K̄(𝒰|C₁₂), K̄(𝒰|A ∩ C₁₂))`. -/
abbrev mvJ₁ :=
  mvRestrict A C₁ C₂ M n (inter_subset_right : A ∩ C₁ ⊆ C₁)
    (inter_subset_right : A ∩ (C₁ ∩ C₂) ⊆ C₁ ∩ C₂) inter_subset_left
    (inter_subset_inter_right A inter_subset_left)

/-- The restriction `Hⁿ(K̄(𝒰|C₂), K̄(𝒰|A ∩ C₂)) → Hⁿ(K̄(𝒰|C₁₂), K̄(𝒰|A ∩ C₁₂))`. -/
abbrev mvJ₂ :=
  mvRestrict A C₁ C₂ M n (inter_subset_right : A ∩ C₂ ⊆ C₂)
    (inter_subset_right : A ∩ (C₁ ∩ C₂) ⊆ C₁ ∩ C₂) inter_subset_right
    (inter_subset_inter_right A inter_subset_right)

variable {A C₁ C₂}

/-- **The Mayer–Vietoris connecting maps of the nerves**, natural in the centered coverings. -/
def mvConnectingNat (hcov : C₁ ∪ C₂ = univ) :
    mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ (C₁ ∩ C₂) ⊆ C₁ ∩ C₂) ⟶
      mvDiagram A C₁ C₂ M (n + 1) (subset_univ A) where
  app 𝒰 := (𝒰.1.mvQuad hcov 𝒰.2).connecting M n
  naturality 𝒰 𝒱 h := by
    have hp : IsProjectionAlong id 𝒱.1 𝒰.1 _ :=
      (show 𝒱.1.Refines 𝒰.1 from leOfHom h).isProjection_projection
    exact (Smith.MVQuad.connecting_naturality (mapsTo_mvQuad (f := id) (fun _ h => h)
      (fun _ h => h) (fun _ h => h) hcov hcov 𝒱.2 𝒰.2 hp) R M n).symm

/-- **The coverings centered for `{A, C₁, C₂}` are cofinal** for closed `A`, `C₁`, `C₂`. -/
theorem isCofinal_mvIndex (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) :
    IsCofinal (mvIndex A C₁ C₂) :=
  isCofinal_isCentered (((finite_singleton C₂).insert C₁).insert A)
    (by rintro S (rfl | rfl | rfl) <;> assumption)

variable (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ)

include hA hC₁ hC₂ hcov in
/-- **The Mayer–Vietoris sequence of the nerves in the limit, exactness at the product.** -/
theorem exact_colimMap_mvI_mvJ :
    Function.Exact ((colimMap (mvI₁ A C₁ C₂ M n)).hom.prod (colimMap (mvI₂ A C₁ C₂ M n)).hom)
      ((colimMap (mvJ₁ A C₁ C₂ M n)).hom.coprod (colimMap (-mvJ₂ A C₁ C₂ M n)).hom) := by
  have := isFiltered_of_isCofinal (isCofinal_mvIndex hA hC₁ hC₂)
  exact exact_colimMap_lift_desc (mvI₁ A C₁ C₂ M n) (mvI₂ A C₁ C₂ M n) (mvJ₁ A C₁ C₂ M n)
    (-mvJ₂ A C₁ C₂ M n) fun 𝒰 =>
    (𝒰.1.mvQuad hcov 𝒰.2).exact_toProd_fromProd M n

include hA hC₁ hC₂ in
/-- **The Mayer–Vietoris sequence of the nerves in the limit, exactness at the intersection.** -/
theorem exact_colimMap_mvJ_connecting :
    Function.Exact ((colimMap (mvJ₁ A C₁ C₂ M n)).hom.coprod (colimMap (-mvJ₂ A C₁ C₂ M n)).hom)
      (colimMap (mvConnectingNat M n hcov)).hom := by
  have := isFiltered_of_isCofinal (isCofinal_mvIndex hA hC₁ hC₂)
  exact exact_colimMap_desc (mvJ₁ A C₁ C₂ M n) (-mvJ₂ A C₁ C₂ M n) (mvConnectingNat M n hcov)
    fun 𝒰 => (𝒰.1.mvQuad hcov 𝒰.2).exact_fromProd_connecting M n

include hA hC₁ hC₂ in
/-- **The Mayer–Vietoris sequence of the nerves in the limit, exactness at the union.** -/
theorem exact_colimMap_connecting_mvI :
    Function.Exact (colimMap (mvConnectingNat M n hcov)).hom
      ((colimMap (mvI₁ A C₁ C₂ M (n + 1))).hom.prod (colimMap (mvI₂ A C₁ C₂ M (n + 1))).hom) := by
  have := isFiltered_of_isCofinal (isCofinal_mvIndex hA hC₁ hC₂)
  exact exact_colimMap_lift (mvConnectingNat M n hcov) (mvI₁ A C₁ C₂ M (n + 1))
    (mvI₂ A C₁ C₂ M (n + 1)) fun 𝒰 => (𝒰.1.mvQuad hcov 𝒰.2).exact_connecting_toProd M n

end Diagrams

section Isos

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {A C₁ C₂ : Set X}
  (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`Ȟⁿ(X, A)` from the centered coverings**: the limit of `Hⁿ(K̄(𝒰), K̄(𝒰|A))` over the
coverings centered for `{A, C₁, C₂}` is `Ȟⁿ(X, A)`. -/
def mvTotalIso :
    colimit (mvDiagram A C₁ C₂ M n (subset_univ A)) ≅ cohomology PUnit.{1} X A M n :=
  cohomologyInIsoOfIsCofinal .full (subset_univ A) M n (isCofinal_mvIndex hA hC₁ hC₂) ≪≫
    cohomologyInFullIsoRel PUnit.{1} (subset_univ A) M n ≪≫
    (@asIso _ _ _ _ (cohomologyToIn PUnit.{1} .rel (subset_univ A) M n)
      (isIso_cohomologyToIn_univ PUnit.{1} .rel M n A)).symm

/-- `Cech.mvTotalIso` on the nerve of a centered covering. -/
theorem ι_mvTotalIso_hom_cohomologyToIn (𝒰 : mvIndex A C₁ C₂) :
    colimit.ι (mvDiagram A C₁ C₂ M n (subset_univ A)) 𝒰 ≫ (mvTotalIso hA hC₁ hC₂ M n).hom ≫
        cohomologyToIn PUnit.{1} .rel (subset_univ A) M n =
      toCohomologyIn .full (subset_univ A) M n 𝒰.1 ≫
        cohomologyInFullToRel PUnit.{1} (subset_univ A) M n := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n A
  simp only [mvTotalIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, ι_cohomologyInIsoOfIsCofinal_hom_assoc]
  rfl

theorem ι_mvTotalIso_hom_cohomologyToIn_assoc (𝒰 : mvIndex A C₁ C₂) {W : ModuleCat.{max u v} R}
    (h : cohomologyIn PUnit.{1} X (subset_univ A) M n ⟶ W) :
    colimit.ι (mvDiagram A C₁ C₂ M n (subset_univ A)) 𝒰 ≫ (mvTotalIso hA hC₁ hC₂ M n).hom ≫
        cohomologyToIn PUnit.{1} .rel (subset_univ A) M n ≫ h =
      toCohomologyIn .full (subset_univ A) M n 𝒰.1 ≫
        cohomologyInFullToRel PUnit.{1} (subset_univ A) M n ≫ h := by
  have e := congrArg (· ≫ h) (ι_mvTotalIso_hom_cohomologyToIn hA hC₁ hC₂ M n 𝒰)
  simp only [Category.assoc] at e
  exact e

omit [ParacompactSpace X] in
variable {M n} in
/-- The inclusion of a closed subspace `S` induces `Ȟⁿ_X(S, A ∩ S) ≅ Ȟⁿ_S(S, A ∩ S)`. -/
theorem isIso_cohomologyInMap_val_inter {S : Set X} (hS : IsClosed S) :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (subset_univ (Subtype.val ⁻¹' A : Set S)) (inter_subset_right : A ∩ S ⊆ S)
      (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩)) := by
  have key : ∀ (B' : Set S) (h₁ : B' ⊆ Subtype.val ⁻¹' (A ∩ S))
      (_ : Subtype.val ⁻¹' (A ∩ S) ⊆ B'), IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n
        continuous_subtype_val (fun _ _ => rfl) (subset_univ B') (inter_subset_right : A ∩ S ⊆ S)
        (fun x _ => x.2) h₁) := by
    intro B' h₁ h₂
    obtain rfl := subset_antisymm h₁ h₂
    exact isIso_cohomologyInMap_subtypeVal_pair inter_subset_right M n hS
  exact key _ _ fun _ hx => hx.1

/-- **`Ȟⁿ(S, A ∩ S)` from the centered coverings**: for a closed set `S`, the limit of
`Hⁿ(K̄(𝒰|S), K̄(𝒰|A ∩ S))` over the coverings centered for `{A, C₁, C₂}` is the Čech cohomology
of the subspace `S` relative to the trace of `A`. -/
def mvPieceIso {S : Set X} (hS : IsClosed S) :
    colimit (mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ S ⊆ S)) ≅
      cohomology PUnit.{1} S (Subtype.val ⁻¹' A) M n :=
  cohomologyInIsoOfIsCofinal .full _ M n (isCofinal_mvIndex hA hC₁ hC₂) ≪≫
    cohomologyInFullIsoRel PUnit.{1} _ M n ≪≫
    @asIso _ _ _ _ _ (isIso_cohomologyInMap_val_inter hS) ≪≫
    (@asIso _ _ _ _ (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' A : Set S)) M n)
      (isIso_cohomologyToIn_univ PUnit.{1} .rel M n _)).symm

/-- `Cech.mvPieceIso` on the nerve of a centered covering. -/
theorem ι_mvPieceIso_hom_cohomologyToIn {S : Set X} (hS : IsClosed S) (𝒰 : mvIndex A C₁ C₂) :
    colimit.ι (mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ S ⊆ S)) 𝒰 ≫
        (mvPieceIso hA hC₁ hC₂ M n hS).hom ≫
        cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' A : Set S)) M n =
      toCohomologyIn .full _ M n 𝒰.1 ≫ cohomologyInFullToRel PUnit.{1} _ M n ≫
        cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
          (subset_univ (Subtype.val ⁻¹' A : Set S)) (inter_subset_right : A ∩ S ⊆ S)
          (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩) := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' A : Set S)
  simp only [mvPieceIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, ι_cohomologyInIsoOfIsCofinal_hom_assoc]
  rfl

theorem ι_mvPieceIso_hom_cohomologyToIn_assoc {S : Set X} (hS : IsClosed S)
    (𝒰 : mvIndex A C₁ C₂) {W : ModuleCat.{max u v} R}
    (h : cohomologyIn PUnit.{1} S (subset_univ (Subtype.val ⁻¹' A : Set S)) M n ⟶ W) :
    colimit.ι (mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ S ⊆ S)) 𝒰 ≫
        (mvPieceIso hA hC₁ hC₂ M n hS).hom ≫
        cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' A : Set S)) M n ≫ h =
      toCohomologyIn .full _ M n 𝒰.1 ≫ cohomologyInFullToRel PUnit.{1} _ M n ≫
        cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
          (subset_univ (Subtype.val ⁻¹' A : Set S)) (inter_subset_right : A ∩ S ⊆ S)
          (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩) ≫ h := by
  have e := congrArg (· ≫ h) (ι_mvPieceIso_hom_cohomologyToIn hA hC₁ hC₂ M n hS 𝒰)
  simp only [Category.assoc] at e
  exact e

end Isos

section Composite

variable {G : Type*} [Group G] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z] {k : NerveKind}
  {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z} {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **Functoriality for a map agreeing with a composite**: `h^* = f^* g^*` on the Čech groups
of pairs of subsets when `h = g ∘ f`. -/
theorem cohomologyInMap_comp_eq {f : X → Y} {g : Y → Z} {h : X → Z} (hf : Continuous f)
    (hfe : ∀ (c : G) x, f (c • x) = c • f x) (hg : Continuous g)
    (hge : ∀ (c : G) y, g (c • y) = c • g y) (hh : Continuous h)
    (hhe : ∀ (c : G) x, h (c • x) = c • h x) (hgf : ∀ x, g (f x) = h x) (hBA : B ⊆ A)
    (hBA' : B' ⊆ A') (hBA'' : B'' ⊆ A'') (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (hA' : A' ⊆ g ⁻¹' A'') (hB' : B' ⊆ g ⁻¹' B'') (hA'' : A ⊆ h ⁻¹' A'')
    (hB'' : B ⊆ h ⁻¹' B'') :
    cohomologyInMap k M n hh hhe hBA hBA'' hA'' hB'' =
      cohomologyInMap k M n hg hge hBA' hBA'' hA' hB' ≫
        cohomologyInMap k M n hf hfe hBA hBA' hA hB := by
  obtain rfl : h = g ∘ f := funext fun x => (hgf x).symm
  exact cohomologyInMap_comp hf hfe hg hge hh hhe hBA'' hA hB hA' hB' hA'' hB''

/-- **Functoriality for a map agreeing with a composite**: `h^* = f^* g^*` on the Čech groups
of pairs when `h = g ∘ f`. -/
theorem cohomologyMap_comp_eq {f : X → Y} {g : Y → Z} {h : X → Z} (hf : Continuous f)
    (hfe : ∀ (c : G) x, f (c • x) = c • f x) (hg : Continuous g)
    (hge : ∀ (c : G) y, g (c • y) = c • g y) (hh : Continuous h)
    (hhe : ∀ (c : G) x, h (c • x) = c • h x) (hgf : ∀ x, g (f x) = h x) (hAB : A ⊆ f ⁻¹' A')
    (hBC : A' ⊆ g ⁻¹' A'') (hAC : A ⊆ h ⁻¹' A'') :
    cohomologyMap k M n hh hhe hAC =
      cohomologyMap k M n hg hge hBC ≫ cohomologyMap k M n hf hfe hAB := by
  obtain rfl : h = g ∘ f := funext fun x => (hgf x).symm
  exact cohomologyMap_comp hf hfe hg hge hh hhe hAB hBC hAC

end Composite

section Squares

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {A C₁ C₂ : Set X}
  (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The restriction to a closed set in the limit**: under `Cech.mvTotalIso` and
`Cech.mvPieceIso`, the restriction of the nerves is the map `Ȟⁿ(X, A) → Ȟⁿ(S, A ∩ S)` of the
inclusion. -/
theorem mvRestrict_mvPieceIso_hom {S : Set X} (hS : IsClosed S) :
    colimMap (mvRestrict A C₁ C₂ M n (subset_univ A) (inter_subset_right : A ∩ S ⊆ S)
        (subset_univ S) inter_subset_left) ≫ (mvPieceIso hA hC₁ hC₂ M n hS).hom =
      (mvTotalIso hA hC₁ hC₂ M n).hom ≫ cohomologyMap .rel M n continuous_subtype_val
        (fun _ _ => rfl) (fun _ h => h : Subtype.val ⁻¹' A ⊆ (Subtype.val : S → X) ⁻¹' A) := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' A : Set S)
  refine colimit.hom_ext fun 𝒰 => ?_
  rw [← cancel_mono (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' A : Set S)) M n)]
  simp only [Category.assoc]
  refine (ι_colimMap_assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (ι_mvPieceIso_hom_cohomologyToIn hA hC₁ hC₂ M n hS 𝒰)).trans ?_
  refine (toCohomologyIn_fullToRel_cohomologyInMap_id_assoc (M := M) (n := n)
    (hTS := subset_univ A)
    (hTS' := (inter_subset_right : A ∩ S ⊆ S)) (hS := subset_univ S) (hT := inter_subset_left)
    (𝒰 := 𝒰.1) _).symm.trans ?_
  refine (congrArg (fun φ => _ ≫ _ ≫ φ) (cohomologyInMap_comp_eq (g := id)
    continuous_subtype_val (fun _ _ => rfl) continuous_id (fun _ _ => rfl) continuous_subtype_val
    (fun _ _ => rfl) (fun _ => rfl) (subset_univ _) (inter_subset_right : A ∩ S ⊆ S)
    (subset_univ A) (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩) (fun _ _ => trivial)
    inter_subset_left (fun _ _ => trivial) (fun _ h => h)).symm).trans ?_
  refine (ι_mvTotalIso_hom_cohomologyToIn_assoc hA hC₁ hC₂ M n 𝒰 _).symm.trans ?_
  exact congrArg (_ ≫ _ ≫ ·) (cohomologyMap_comp_cohomologyToIn continuous_subtype_val
    (fun _ _ => rfl) (hBA := subset_univ _) (hBA' := subset_univ A) (fun _ _ => trivial)
    (fun _ h => h)).symm

/-- **The restriction between closed sets in the limit**: for closed `T ⊆ S`, under
`Cech.mvPieceIso`, the restriction of the nerves is the map `Ȟⁿ(S, A ∩ S) → Ȟⁿ(T, A ∩ T)` of
the inclusion. -/
theorem mvRestrict_mvPieceIso_hom_piece {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (hTS : T ⊆ S) :
    colimMap (mvRestrict A C₁ C₂ M n (inter_subset_right : A ∩ S ⊆ S)
        (inter_subset_right : A ∩ T ⊆ T) hTS (inter_subset_inter_right A hTS)) ≫
        (mvPieceIso hA hC₁ hC₂ M n hT).hom =
      (mvPieceIso hA hC₁ hC₂ M n hS).hom ≫ cohomologyMap .rel M n (continuous_inclusion hTS)
        (fun _ _ => rfl)
        (fun _ h => h : Subtype.val ⁻¹' A ⊆ inclusion hTS ⁻¹' (Subtype.val ⁻¹' A)) := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' A : Set T)
  refine colimit.hom_ext fun 𝒰 => ?_
  rw [← cancel_mono (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' A : Set T)) M n)]
  simp only [Category.assoc]
  refine (ι_colimMap_assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (ι_mvPieceIso_hom_cohomologyToIn hA hC₁ hC₂ M n hT 𝒰)).trans ?_
  refine (toCohomologyIn_fullToRel_cohomologyInMap_id_assoc (M := M) (n := n)
    (hTS := (inter_subset_right : A ∩ S ⊆ S)) (hTS' := (inter_subset_right : A ∩ T ⊆ T))
    (hS := hTS) (hT := inter_subset_inter_right A hTS) (𝒰 := 𝒰.1) _).symm.trans ?_
  have h₁ : (univ : Set T) ⊆ Subtype.val ⁻¹' S := fun x _ => hTS x.2
  have h₂ : (Subtype.val ⁻¹' A : Set T) ⊆ Subtype.val ⁻¹' (A ∩ S) := fun x hx => ⟨hx, hTS x.2⟩
  have hc : cohomologyInMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl)
        (inter_subset_right : A ∩ T ⊆ T) (inter_subset_right : A ∩ S ⊆ S) hTS
        (inter_subset_inter_right A hTS) ≫
      cohomologyInMap .rel M n continuous_subtype_val (fun _ _ => rfl)
        (subset_univ (Subtype.val ⁻¹' A : Set T)) (inter_subset_right : A ∩ T ⊆ T)
        (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩) =
      cohomologyInMap .rel M n continuous_subtype_val (fun _ _ => rfl)
        (subset_univ (Subtype.val ⁻¹' A : Set S)) (inter_subset_right : A ∩ S ⊆ S)
        (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩) ≫
      cohomologyInMap .rel M n (continuous_inclusion hTS) (fun _ _ => rfl) (subset_univ _)
        (subset_univ _) (fun _ _ => trivial) (fun _ h => h) :=
    (cohomologyInMap_comp_eq (g := id) (h := Subtype.val) continuous_subtype_val
      (fun _ _ => rfl) continuous_id (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl)
      (fun _ => rfl) _ _ _ _ _ _ _ h₁ h₂).symm.trans
    (cohomologyInMap_comp_eq (f := inclusion hTS) (g := Subtype.val) (h := Subtype.val)
      (continuous_inclusion hTS) (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl)
      continuous_subtype_val (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _ _ _ h₁ h₂)
  refine (congrArg (fun φ => _ ≫ _ ≫ φ) hc).trans ?_
  refine (ι_mvPieceIso_hom_cohomologyToIn_assoc hA hC₁ hC₂ M n hS 𝒰 _).symm.trans ?_
  exact congrArg (_ ≫ _ ≫ ·) (cohomologyMap_comp_cohomologyToIn (continuous_inclusion hTS)
    (fun _ _ => rfl) (hBA := subset_univ _) (hBA' := subset_univ _) (fun _ _ => trivial)
    (fun _ h => h)).symm

end Squares

section Sequence

variable {X : Type u} [TopologicalSpace X] (A C₁ C₂ : Set X) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The first map of the Mayer–Vietoris sequence**: the pair of restrictions
`(i₁^*, i₂^*) : Ȟⁿ(X, A) → Ȟⁿ(C₁, A ∩ C₁) × Ȟⁿ(C₂, A ∩ C₂)` of the inclusions `iₖ : Cₖ → X`. -/
def mvToProd : cohomology PUnit.{1} X A M n →ₗ[R]
    cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' A) M n ×
      cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' A) M n :=
  (cohomologyMap .rel M n continuous_subtype_val (fun _ _ => rfl)
      (fun _ h => h : Subtype.val ⁻¹' A ⊆ (Subtype.val : C₁ → X) ⁻¹' A)).hom.prod
    (cohomologyMap .rel M n continuous_subtype_val (fun _ _ => rfl)
      (fun _ h => h : Subtype.val ⁻¹' A ⊆ (Subtype.val : C₂ → X) ⁻¹' A)).hom

/-- **The second map of the Mayer–Vietoris sequence**: `(a, b) ↦ j₁^* a - j₂^* b` for the
inclusions `jₖ : C₁ ∩ C₂ → Cₖ`. -/
def mvFromProd : cohomology PUnit.{1} C₁ (Subtype.val ⁻¹' A) M n ×
      cohomology PUnit.{1} C₂ (Subtype.val ⁻¹' A) M n →ₗ[R]
    cohomology PUnit.{1} ↥(C₁ ∩ C₂) (Subtype.val ⁻¹' A) M n :=
  (cohomologyMap .rel M n (continuous_inclusion inter_subset_left) (fun _ _ => rfl)
      (A := (Subtype.val ⁻¹' A : Set ↥(C₁ ∩ C₂))) (B := (Subtype.val ⁻¹' A : Set C₁))
      fun _ h => h).hom.coprod
    (-(cohomologyMap .rel M n (continuous_inclusion inter_subset_right) (fun _ _ => rfl)
      (A := (Subtype.val ⁻¹' A : Set ↥(C₁ ∩ C₂))) (B := (Subtype.val ⁻¹' A : Set C₂))
      fun _ h => h).hom)

end Sequence

section Exact

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X] {A C₁ C₂ : Set X}
  (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hcov : C₁ ∪ C₂ = univ)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The Mayer–Vietoris connecting map** `δ : Ȟⁿ(C₁ ∩ C₂, A ∩ C₁ ∩ C₂) → Ȟⁿ⁺¹(X, A)` of a closed
triad `(X; C₁, C₂)`, `C₁ ∪ C₂ = X`, relative to a closed set `A`: the limit of the connecting
maps of the Mayer–Vietoris sequences of the nerves of the coverings centered for `{A, C₁, C₂}`. -/
def mvConnecting :
    cohomology PUnit.{1} ↥(C₁ ∩ C₂) (Subtype.val ⁻¹' A) M n ⟶
      cohomology PUnit.{1} X A M (n + 1) :=
  (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).inv ≫ colimMap (mvConnectingNat M n hcov) ≫
    (mvTotalIso hA hC₁ hC₂ M (n + 1)).hom

theorem mvToProd_mvTotalIso
    (x : (colimit (mvDiagram A C₁ C₂ M n (subset_univ A)) : ModuleCat.{max u v} R)) :
    mvToProd A C₁ C₂ M n ((mvTotalIso hA hC₁ hC₂ M n).hom.hom x) =
      ((mvPieceIso hA hC₁ hC₂ M n hC₁).hom.hom ((colimMap (mvI₁ A C₁ C₂ M n)).hom x),
        (mvPieceIso hA hC₁ hC₂ M n hC₂).hom.hom ((colimMap (mvI₂ A C₁ C₂ M n)).hom x)) :=
  Prod.ext (congrArg (fun φ => φ.hom x) (mvRestrict_mvPieceIso_hom hA hC₁ hC₂ M n hC₁)).symm
    (congrArg (fun φ => φ.hom x) (mvRestrict_mvPieceIso_hom hA hC₁ hC₂ M n hC₂)).symm

theorem mvFromProd_mvPieceIso
    (y : (colimit (mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ C₁ ⊆ C₁))).carrier ×
      (colimit (mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ C₂ ⊆ C₂))).carrier) :
    mvFromProd A C₁ C₂ M n ((mvPieceIso hA hC₁ hC₂ M n hC₁).hom.hom y.1,
        (mvPieceIso hA hC₁ hC₂ M n hC₂).hom.hom y.2) =
      (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).hom.hom
        ((colimMap (mvJ₁ A C₁ C₂ M n)).hom y.1 + (colimMap (-mvJ₂ A C₁ C₂ M n)).hom y.2) := by
  have hneg : (colimMap (-mvJ₂ A C₁ C₂ M n)).hom y.2 = -(colimMap (mvJ₂ A C₁ C₂ M n)).hom y.2 :=
    congrArg (fun φ => ModuleCat.Hom.hom φ y.2) (colimMap_neg (mvJ₂ A C₁ C₂ M n))
  rw [hneg, map_add, map_neg]
  exact congrArg₂ (fun a b => a + -b)
    (congrArg (fun φ => φ.hom y.1) (mvRestrict_mvPieceIso_hom_piece hA hC₁ hC₂ M n hC₁
      (hC₁.inter hC₂) inter_subset_left)).symm
    (congrArg (fun φ => φ.hom y.2) (mvRestrict_mvPieceIso_hom_piece hA hC₁ hC₂ M n hC₂
      (hC₁.inter hC₂) inter_subset_right)).symm

theorem mvConnecting_mvPieceIso
    (z : (colimit (mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ (C₁ ∩ C₂) ⊆ C₁ ∩ C₂)) :
      ModuleCat.{max u v} R)) :
    (mvConnecting hA hC₁ hC₂ hcov M n).hom
        ((mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).hom.hom z) =
      (mvTotalIso hA hC₁ hC₂ M (n + 1)).hom.hom ((colimMap (mvConnectingNat M n hcov)).hom z) := by
  change (colimMap (mvConnectingNat M n hcov) ≫ (mvTotalIso hA hC₁ hC₂ M (n + 1)).hom).hom
    (((mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).hom ≫
      (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).inv).hom z) = _
  rw [Iso.hom_inv_id]
  rfl

include hA hC₁ hC₂ hcov in
/-- **The Mayer–Vietoris sequence, exactness at `Ȟⁿ(C₁, A ∩ C₁) × Ȟⁿ(C₂, A ∩ C₂)`**, for a
closed triad of a paracompact Hausdorff space and a closed set `A`. -/
theorem exact_mvToProd_mvFromProd :
    Function.Exact (mvToProd A C₁ C₂ M n) (mvFromProd A C₁ C₂ M n) := by
  refine exact_of_linearEquiv (mvTotalIso hA hC₁ hC₂ M n).toLinearEquiv
    ((mvPieceIso hA hC₁ hC₂ M n hC₁).toLinearEquiv.prodCongr
      (mvPieceIso hA hC₁ hC₂ M n hC₂).toLinearEquiv)
    (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).toLinearEquiv ?_ ?_
    (exact_colimMap_mvI_mvJ M n hA hC₁ hC₂ hcov)
  · exact fun x => mvToProd_mvTotalIso hA hC₁ hC₂ M n x
  · exact fun y => mvFromProd_mvPieceIso hA hC₁ hC₂ M n y

/-- **The Mayer–Vietoris sequence, exactness at `Ȟⁿ(C₁ ∩ C₂, A ∩ C₁ ∩ C₂)`.** -/
theorem exact_mvFromProd_mvConnecting :
    Function.Exact (mvFromProd A C₁ C₂ M n) (mvConnecting hA hC₁ hC₂ hcov M n).hom := by
  refine exact_of_linearEquiv
    ((mvPieceIso hA hC₁ hC₂ M n hC₁).toLinearEquiv.prodCongr
      (mvPieceIso hA hC₁ hC₂ M n hC₂).toLinearEquiv)
    (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).toLinearEquiv
    (mvTotalIso hA hC₁ hC₂ M (n + 1)).toLinearEquiv ?_ ?_
    (exact_colimMap_mvJ_connecting M n hA hC₁ hC₂ hcov)
  · exact fun y => mvFromProd_mvPieceIso hA hC₁ hC₂ M n y
  · exact fun z => mvConnecting_mvPieceIso hA hC₁ hC₂ hcov M n z

/-- **The Mayer–Vietoris sequence, exactness at `Ȟⁿ⁺¹(X, A)`.** -/
theorem exact_mvConnecting_mvToProd :
    Function.Exact (mvConnecting hA hC₁ hC₂ hcov M n).hom (mvToProd A C₁ C₂ M (n + 1)) := by
  refine exact_of_linearEquiv (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).toLinearEquiv
    (mvTotalIso hA hC₁ hC₂ M (n + 1)).toLinearEquiv
    ((mvPieceIso hA hC₁ hC₂ M (n + 1) hC₁).toLinearEquiv.prodCongr
      (mvPieceIso hA hC₁ hC₂ M (n + 1) hC₂).toLinearEquiv) ?_ ?_
    (exact_colimMap_connecting_mvI M n hA hC₁ hC₂ hcov)
  · exact fun z => mvConnecting_mvPieceIso hA hC₁ hC₂ hcov M n z
  · exact fun x => mvToProd_mvTotalIso hA hC₁ hC₂ M (n + 1) x

end Exact

section Naturality

variable {X X' : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
  [TopologicalSpace X'] [ParacompactSpace X'] [T2Space X'] {A C₁ C₂ : Set X}
  {A' C₁' C₂' : Set X'} (hA : IsClosed A) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
  (hA' : IsClosed A') (hC₁' : IsClosed C₁') (hC₂' : IsClosed C₂') {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ) {f : X' → X} (hf : Continuous f) (hfA : A' ⊆ f ⁻¹' A)

/-- The trace of `A'` on `S'` is mapped into the trace of `A` on `S` by the restriction of a map
`f` with `f(S') ⊆ S` and `f(A') ⊆ A`. -/
theorem preimage_val_subset_preimage_restrict {Y Z : Type*} {f : Y → Z} {S' : Set Y} {S : Set Z}
    {A' : Set Y} {A : Set Z} (hfS : MapsTo f S' S) (hfA : A' ⊆ f ⁻¹' A) :
    (Subtype.val ⁻¹' A' : Set S') ⊆ MapsTo.restrict f S' S hfS ⁻¹' (Subtype.val ⁻¹' A) :=
  fun _ hx => hfA hx

/-- **Maps in the limit on the total space**: for a map `f : X' → X` with `f(A') ⊆ A` and a
projection along `f` from a centered covering `𝒱` of `X'` to a centered covering `𝒰` of `X`,
`f^* : Ȟⁿ(X, A) → Ȟⁿ(X', A')` on the image of the nerve of `𝒰` is the map of the projection. -/
theorem ι_mvTotalIso_hom_cohomologyMap (𝒰 : mvIndex A C₁ C₂) (𝒱 : mvIndex A' C₁' C₂')
    {p : 𝒱.1.Vertex → 𝒰.1.Vertex} (hp : IsProjectionAlong f 𝒱.1 𝒰.1 p) :
    colimit.ι (mvDiagram A C₁ C₂ M n (subset_univ A)) 𝒰 ≫ (mvTotalIso hA hC₁ hC₂ M n).hom ≫
        cohomologyMap .rel M n hf (fun _ _ => rfl) hfA =
      hp.tripleCohomologyMap .full (subset_univ A') (subset_univ A) subset_preimage_univ hfA M n ≫
        colimit.ι (mvDiagram A' C₁' C₂' M n (subset_univ A')) 𝒱 ≫
        (mvTotalIso hA' hC₁' hC₂' M n).hom := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n A'
  refine (cancel_mono (cohomologyToIn PUnit.{1} .rel (subset_univ A') M n)).1 ?_
  simp only [Category.assoc]
  refine (congrArg (_ ≫ _ ≫ ·) (cohomologyMap_comp_cohomologyToIn hf (fun _ _ => rfl)
    (hBA := subset_univ A') (hBA' := subset_univ A) (fun _ _ => trivial) hfA)).trans ?_
  refine (ι_mvTotalIso_hom_cohomologyToIn_assoc hA hC₁ hC₂ M n 𝒰 _).trans ?_
  refine (toCohomologyIn_fullToRel_cohomologyInMap (subset_univ A') (subset_univ A) M n hf
    (fun _ _ => rfl) (fun _ _ => trivial) hfA hp).trans ?_
  exact congrArg (_ ≫ ·) (ι_mvTotalIso_hom_cohomologyToIn hA' hC₁' hC₂' M n 𝒱).symm

/-- **Maps in the limit on a closed set**: for closed `S ⊆ X`, `S' ⊆ X'` with `f(S') ⊆ S`,
the map `Ȟⁿ(S, A ∩ S) → Ȟⁿ(S', A' ∩ S')` of the restriction of `f` on the image of the nerve of
a centered covering `𝒰` is the map of a projection along `f`. -/
theorem ι_mvPieceIso_hom_cohomologyMap {S : Set X} {S' : Set X'} (hS : IsClosed S)
    (hS' : IsClosed S') (hfS : MapsTo f S' S) (𝒰 : mvIndex A C₁ C₂) (𝒱 : mvIndex A' C₁' C₂')
    {p : 𝒱.1.Vertex → 𝒰.1.Vertex} (hp : IsProjectionAlong f 𝒱.1 𝒰.1 p) :
    colimit.ι (mvDiagram A C₁ C₂ M n (inter_subset_right : A ∩ S ⊆ S)) 𝒰 ≫
        (mvPieceIso hA hC₁ hC₂ M n hS).hom ≫
        cohomologyMap .rel M n (hf.restrict hfS) (fun _ _ => rfl)
          (preimage_val_subset_preimage_restrict hfS hfA) =
      hp.tripleCohomologyMap .full (inter_subset_right : A' ∩ S' ⊆ S')
          (inter_subset_right : A ∩ S ⊆ S) hfS.subset_preimage
          (inter_subset_inter hfA hfS.subset_preimage) M n ≫
        colimit.ι (mvDiagram A' C₁' C₂' M n (inter_subset_right : A' ∩ S' ⊆ S')) 𝒱 ≫
        (mvPieceIso hA' hC₁' hC₂' M n hS').hom := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' A' : Set S')
  refine (cancel_mono (cohomologyToIn PUnit.{1} .rel
    (subset_univ (Subtype.val ⁻¹' A' : Set S')) M n)).1 ?_
  simp only [Category.assoc]
  refine (congrArg (_ ≫ _ ≫ ·) (cohomologyMap_comp_cohomologyToIn (hf.restrict hfS)
    (fun _ _ => rfl) (hBA := subset_univ _) (hBA' := subset_univ _) (fun _ _ => trivial)
    (fun _ hx => hfA hx))).trans ?_
  refine (ι_mvPieceIso_hom_cohomologyToIn_assoc hA hC₁ hC₂ M n hS 𝒰 _).trans ?_
  have h₁ : (univ : Set S') ⊆ (f ∘ Subtype.val) ⁻¹' S := fun x _ => hfS x.2
  have h₂ : (Subtype.val ⁻¹' A' : Set S') ⊆ (f ∘ Subtype.val) ⁻¹' (A ∩ S) :=
    fun x hx => ⟨hfA hx, hfS x.2⟩
  have hc : cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
        (subset_univ (Subtype.val ⁻¹' A : Set S)) (inter_subset_right : A ∩ S ⊆ S)
        (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩) ≫
      cohomologyInMap .rel M n (hf.restrict hfS) (fun _ _ => rfl) (subset_univ _)
        (subset_univ _) subset_preimage_univ (preimage_val_subset_preimage_restrict hfS hfA) =
      cohomologyInMap .rel M n hf (fun _ _ => rfl) (inter_subset_right : A' ∩ S' ⊆ S')
        (inter_subset_right : A ∩ S ⊆ S) hfS.subset_preimage
        (inter_subset_inter hfA hfS.subset_preimage) ≫
      cohomologyInMap .rel M n continuous_subtype_val (fun _ _ => rfl)
        (subset_univ (Subtype.val ⁻¹' A' : Set S')) (inter_subset_right : A' ∩ S' ⊆ S')
        (fun x _ => x.2) (fun x hx => ⟨hx, x.2⟩) :=
    (cohomologyInMap_comp_eq (f := MapsTo.restrict f S' S hfS) (g := Subtype.val)
      (h := f ∘ Subtype.val) (hf.restrict hfS) (fun _ _ => rfl) continuous_subtype_val
      (fun _ _ => rfl) (hf.comp continuous_subtype_val) (fun _ _ => rfl) (fun _ => rfl)
      _ _ _ _ _ _ _ h₁ h₂).symm.trans
    (cohomologyInMap_comp_eq (f := Subtype.val) (g := f) (h := f ∘ Subtype.val)
      continuous_subtype_val (fun _ _ => rfl) hf (fun _ _ => rfl)
      (hf.comp continuous_subtype_val) (fun _ _ => rfl) (fun _ => rfl) _ _ _ _ _ _ _ h₁ h₂)
  refine (congrArg (fun φ => _ ≫ _ ≫ φ) hc).trans ?_
  simp only [← Category.assoc]
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    (toCohomologyIn_fullToRel_cohomologyInMap (inter_subset_right : A' ∩ S' ⊆ S')
      (inter_subset_right : A ∩ S ⊆ S) M n hf (fun _ _ => rfl) hfS.subset_preimage
      (inter_subset_inter hfA hfS.subset_preimage) hp))).trans ?_
  simp only [Category.assoc]
  exact congrArg (_ ≫ ·) (ι_mvPieceIso_hom_cohomologyToIn hA' hC₁' hC₂' M n hS' 𝒱).symm

variable (hcov : C₁ ∪ C₂ = univ) (hcov' : C₁' ∪ C₂' = univ)

/-- **Naturality of the Mayer–Vietoris connecting map** for maps of triads: for a map
`f : X' → X` with `f(A') ⊆ A`, `f(C₁') ⊆ C₁` and `f(C₂') ⊆ C₂`, `f^* δ = δ' f₁₂^*`, where
`f₁₂ : C₁' ∩ C₂' → C₁ ∩ C₂` is the restriction of `f`. -/
theorem mvConnecting_naturality (hf₁ : MapsTo f C₁' C₁) (hf₂ : MapsTo f C₂' C₂) :
    mvConnecting hA hC₁ hC₂ hcov M n ≫ cohomologyMap .rel M (n + 1) hf (fun _ _ => rfl) hfA =
      cohomologyMap .rel M n (hf.restrict (hf₁.inter_inter hf₂)) (fun _ _ => rfl)
          (preimage_val_subset_preimage_restrict (hf₁.inter_inter hf₂) hfA) ≫
        mvConnecting hA' hC₁' hC₂' hcov' M n := by
  refine (cancel_epi (mvPieceIso hA hC₁ hC₂ M n (hC₁.inter hC₂)).hom).1 ?_
  refine colimit.hom_ext fun 𝒰 => ?_
  obtain ⟨𝒱, h𝒱, href⟩ := isCofinal_mvIndex hA' hC₁' hC₂' (𝒰.1.comap f hf (fun _ _ => rfl))
  have hp := (isProjectionAlong_comapProjection hf (fun _ _ => rfl) 𝒰.1).comp_isProjection
    (show 𝒱.Refines _ from href).isProjection_projection
  have key := Smith.MVQuad.connecting_naturality
    (mapsTo_mvQuad hfA hf₁ hf₂ hcov' hcov h𝒱 𝒰.2 hp) R M n
  have hL := ι_mvTotalIso_hom_cohomologyMap hA hC₁ hC₂ hA' hC₁' hC₂' M (n + 1) hf hfA 𝒰
    ⟨𝒱, h𝒱⟩ hp
  have hR := congrArg (· ≫ ((mvPieceIso hA' hC₁' hC₂' M n (hC₁'.inter hC₂')).inv ≫
      colimMap (mvConnectingNat M n hcov') ≫ (mvTotalIso hA' hC₁' hC₂' M (n + 1)).hom))
    (ι_mvPieceIso_hom_cohomologyMap hA hC₁ hC₂ hA' hC₁' hC₂' M n hf hfA (hC₁.inter hC₂)
      (hC₁'.inter hC₂') (hf₁.inter_inter hf₂) 𝒰 ⟨𝒱, h𝒱⟩ hp)
  simp only [mvConnecting, Category.assoc, Iso.hom_inv_id_assoc]
  refine (ι_colimMap_assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hL).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans ?_)
  refine Eq.trans ?_ hR.symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _).symm)
  exact (ι_colimMap_assoc (mvConnectingNat M n hcov') ⟨𝒱, h𝒱⟩ _).symm

end Naturality

end TopComb.Cech
