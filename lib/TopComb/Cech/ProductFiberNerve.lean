module

public import TopComb.Cech.ProductFiberCovering
public import TopComb.Cech.MayerVietoris
public import TopComb.Cech.ProVanishing

@[expose] public section

/-!
# The nerve of a product covering over a subcomplex

Let `𝒰` be an open covering of `X`, `𝒱` an open covering of `Y` and `B ⊆ Y`. For a pre-complex
`P` on the vertices of `K(𝒰)` and a pre-complex `T` on those of `K(𝒱)`, `P ⊠ T`
(`Cech.GCovering.prodPre`) is the pre-complex of the sets of vertices of `K(𝒰 × 𝒱)` whose
projections are faces of `P` and of `T`. The *fibre pair* over `P` is
`(P ⊠ K(𝒱), P ⊠ K(𝒱|B))` (`Cech.GCovering.fibreTop`, `Cech.GCovering.fibreRel`), with cohomology
`Cech.GCovering.fibreCohomology`; for `P = K(𝒰)` it is the pair `(K(𝒰 × 𝒱), K(𝒰 × 𝒱|X × B))`
(`Cech.GCovering.subnerve_univ_prodCovering`, `Cech.GCovering.subnerve_prod_prodCovering`).

* A refinement projection `λ : 𝒱' → 𝒱` gives the projection `U × V ↦ U × λ V`
  (`Cech.GCovering.prodRefine`) and the map `Cech.GCovering.fibreMap` of the fibre cohomology;
  it does not depend on `λ` (`Cech.GCovering.fibreMap_eq`) and is functorial
  (`Cech.GCovering.fibreMap_comp`).
* The maps of a simplicial map on `C(L', L)` depend only on its values on the vertices of the
  faces of `L'` (`TopComb.Smith.tripleChainMap_congr_of_eqOn`).
* Pieces `P₁, P₂` of `P` with `P₃ = P₁ ∩ P₂` give a Mayer–Vietoris quadruple of fibre pairs
  (`Cech.GCovering.fibreQuad`), natural in `λ` (`Cech.GCovering.mapsTo_fibreQuad`).
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Smith

universe u v

/-- **Triple chain maps depend only on the values on the faces of `L'`**: two simplicial maps
agreeing on the vertices of every face of `L'` induce the same map `C(L', L) → C(L₂', L₂)`. -/
theorem tripleChainMap_congr_of_eqOn {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {K₂ : AbstractSimplicialComplex κ}
    {L L' : PreAbstractSimplicialComplex ι} {L₂ L₂' : PreAbstractSimplicialComplex κ}
    (R : Type v) [Ring R] (hLL' : L ≤ L') (hLL₂ : L₂ ≤ L₂')
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}
    (hfg : ∀ s ∈ L', ∀ w ∈ s, f w = g w)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
    (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂')
    (hg : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image g ∈ L₂)
    (hg' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image g ∈ L₂') :
    tripleChainMap R hf hf' hLL' hLL₂ = tripleChainMap R hg hg' hLL' hLL₂ := by
  ext n x : 3
  refine Subtype.ext ?_
  rw [tripleChainMap_f, tripleChainMap_f]
  change RelChain.map R f hf n x.1 = RelChain.map R g hg n x.1
  have hx : (x.1.support : Set (RelCell K L n)) ⊆ {c | c.cell.1.1 ∈ L'} :=
    (Finsupp.mem_supported R x.1).1 x.2
  rw [← Finsupp.sum_single x.1, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun c hc => ?_
  simp only [RelChain.map, LinearMap.comp_apply, RelChain.incl_single,
    TauCeti.OrderedSimplicialChain.map_single]
  congr 3
  funext i
  exact hfg _ (hx hc) _ (c.cell.vertexEmbedding_mem i)

end TopComb.Smith

namespace TopComb.Cech

universe u v

namespace GCovering

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {𝒰 : Covering X}

section Pre

/-- **The pre-complex `P ⊠ T`** of `K(𝒰 × 𝒱)`: the nonempty sets of vertices whose projections
are faces of `P` and of `T`. -/
def prodPre (𝒱 : Covering Y) (P : PreAbstractSimplicialComplex 𝒰.Vertex)
    (T : PreAbstractSimplicialComplex 𝒱.Vertex) :
    PreAbstractSimplicialComplex (prodCovering 𝒰 𝒱).Vertex where
  faces := {s | s.Nonempty ∧ s.image prodFst ∈ P ∧ s.image prodSnd ∈ T}
  isRelLowerSet_faces := fun {_} ⟨hs, hP, hT⟩ => ⟨hs, fun _ hts ht =>
    ⟨ht, (P.isRelLowerSet_faces hP).2 (Finset.image_subset_image hts) (ht.image _),
      (T.isRelLowerSet_faces hT).2 (Finset.image_subset_image hts) (ht.image _)⟩⟩

variable {𝒱 : Covering Y}

theorem mem_prodPre {P : PreAbstractSimplicialComplex 𝒰.Vertex}
    {T : PreAbstractSimplicialComplex 𝒱.Vertex} {s : Finset (prodCovering 𝒰 𝒱).Vertex} :
    s ∈ prodPre 𝒱 P T ↔ s.Nonempty ∧ s.image prodFst ∈ P ∧ s.image prodSnd ∈ T :=
  Iff.rfl

theorem prodPre_mono {P P' : PreAbstractSimplicialComplex 𝒰.Vertex}
    {T T' : PreAbstractSimplicialComplex 𝒱.Vertex} (hP : P ≤ P') (hT : T ≤ T') :
    prodPre 𝒱 P T ≤ prodPre 𝒱 P' T' :=
  fun _ ⟨hs, h₁, h₂⟩ => ⟨hs, hP h₁, hT h₂⟩

theorem nerveRel_univ_eq (𝒰 : Covering X) :
    𝒰.subnerve .rel univ = 𝒰.nerve.toPreAbstractSimplicialComplex :=
  SetLike.ext fun s => by
    change s.Nonempty ∧ ((⋂ V ∈ s, V.val) ∩ univ).Nonempty ↔ s ∈ 𝒰.nerve
    rw [inter_univ]
    rfl

/-- **`K(𝒰 × 𝒱|X × B)` is `K(𝒰) ⊠ K(𝒱|B)`.** -/
theorem subnerve_prod_prodCovering (B : Set Y) :
    (prodCovering 𝒰 𝒱).subnerve .rel (univ ×ˢ B) =
      prodPre 𝒱 𝒰.nerve.toPreAbstractSimplicialComplex (𝒱.subnerve .rel B) :=
  SetLike.ext fun s => by
    change s ∈ (prodCovering 𝒰 𝒱).nerveRel (univ ×ˢ B) ↔ _
    rw [mem_nerveRel_prodCovering_iff, mem_prodPre, ← nerveRel_univ_eq]
    rfl

/-- **`K(𝒰 × 𝒱)` is `K(𝒰) ⊠ K(𝒱)`.** -/
theorem subnerve_univ_prodCovering :
    (prodCovering 𝒰 𝒱).subnerve .rel univ =
      prodPre 𝒱 𝒰.nerve.toPreAbstractSimplicialComplex (𝒱.subnerve .rel univ) := by
  rw [← subnerve_prod_prodCovering, univ_prod_univ]

end Pre

section Maps

variable {𝒱 𝒱' 𝒱'' : Covering Y}

/-- **The product of the identity and a vertex map** `λ`: `U × V ↦ U × λ V`. -/
def prodRefine (l : 𝒱'.Vertex → 𝒱.Vertex) (W : (prodCovering 𝒰 𝒱').Vertex) :
    (prodCovering 𝒰 𝒱).Vertex :=
  prodPair (prodFst W) (l (prodSnd W))

@[simp]
theorem prodFst_prodRefine (l : 𝒱'.Vertex → 𝒱.Vertex) (W : (prodCovering 𝒰 𝒱').Vertex) :
    prodFst (prodRefine l W) = prodFst W :=
  prodFst_prodPair _ _

@[simp]
theorem prodSnd_prodRefine (l : 𝒱'.Vertex → 𝒱.Vertex) (W : (prodCovering 𝒰 𝒱').Vertex) :
    prodSnd (prodRefine l W) = l (prodSnd W) :=
  prodSnd_prodPair _ _

/-- `U × V ↦ U × λ V` is a refinement projection when `λ` is. -/
theorem isProjection_prodRefine {l : 𝒱'.Vertex → 𝒱.Vertex} (hl : IsProjection 𝒱' 𝒱 l) :
    IsProjection (prodCovering 𝒰 𝒱') (prodCovering 𝒰 𝒱) (prodRefine l) := fun W => by
  rw [← prodFst_prod_prodSnd W]
  exact prod_mono subset_rfl (hl _)

theorem image_prodFst_image {Z : Covering Y} {φ : (prodCovering 𝒰 𝒱').Vertex →
    (prodCovering 𝒰 Z).Vertex} (hφ : ∀ W, prodFst (φ W) = prodFst W)
    (s : Finset (prodCovering 𝒰 𝒱').Vertex) :
    (s.image φ).image prodFst = s.image prodFst := by
  rw [Finset.image_image]
  exact Finset.image_congr fun W _ => hφ W

theorem image_prodSnd_image {Z : Covering Y} {φ : (prodCovering 𝒰 𝒱').Vertex →
    (prodCovering 𝒰 Z).Vertex} {l : 𝒱'.Vertex → Z.Vertex} (hφ : ∀ W, prodSnd (φ W) = l (prodSnd W))
    (s : Finset (prodCovering 𝒰 𝒱').Vertex) :
    (s.image φ).image prodSnd = (s.image prodSnd).image l := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun W _ => hφ W

/-- `U × V ↦ U × λ V` sends `P ⊠ T'` into `P ⊠ T` when `λ` sends `T'` into `T`. -/
theorem prodRefine_mem_prodPre {l : 𝒱'.Vertex → 𝒱.Vertex}
    {P : PreAbstractSimplicialComplex 𝒰.Vertex} {T : PreAbstractSimplicialComplex 𝒱.Vertex}
    {T' : PreAbstractSimplicialComplex 𝒱'.Vertex}
    (hT : ∀ ⦃t : Finset 𝒱'.Vertex⦄, t ∈ T' → t.image l ∈ T)
    {s : Finset (prodCovering 𝒰 𝒱').Vertex} (hs : s ∈ prodPre 𝒱' P T') :
    s.image (prodRefine l) ∈ prodPre 𝒱 P T := by
  refine ⟨hs.1.image _, ?_, ?_⟩
  · rw [image_prodFst_image (prodFst_prodRefine l)]
    exact hs.2.1
  · rw [image_prodSnd_image (prodSnd_prodRefine l)]
    exact hT hs.2.2

variable (B : Set Y)

/-- **The fibre pair, top**: `P ⊠ K(𝒱)`. -/
abbrev fibreTop (𝒱 : Covering Y) (P : PreAbstractSimplicialComplex 𝒰.Vertex) :
    PreAbstractSimplicialComplex (prodCovering 𝒰 𝒱).Vertex :=
  prodPre 𝒱 P (𝒱.subnerve .rel univ)

/-- **The fibre pair, bottom**: `P ⊠ K(𝒱|B)`. -/
abbrev fibreRel (𝒱 : Covering Y) (P : PreAbstractSimplicialComplex 𝒰.Vertex) :
    PreAbstractSimplicialComplex (prodCovering 𝒰 𝒱).Vertex :=
  prodPre 𝒱 P (𝒱.subnerve .rel B)

theorem fibreRel_le (𝒱 : Covering Y) (P : PreAbstractSimplicialComplex 𝒰.Vertex) :
    fibreRel B 𝒱 P ≤ fibreTop 𝒱 P :=
  prodPre_mono le_rfl (𝒱.subnerve_mono (subset_univ B))

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **The cohomology of the fibre pair** `Hⁱ(P ⊠ K(𝒱), P ⊠ K(𝒱|B); M)`. -/
abbrev fibreCohomology (𝒱 : Covering Y) (P : PreAbstractSimplicialComplex 𝒰.Vertex) (i : ℕ) :
    ModuleCat.{max u v} R :=
  ((Smith.tripleChainComplex (prodCovering 𝒰 𝒱).nerve R (fibreRel_le B 𝒱 P)).linearYonedaObj R
    M).homology i

variable {B}

/-- The projection `U × V ↦ U × λ V` sends `P ⊠ K(𝒱'|S)` into `P ⊠ K(𝒱|S)`. -/
theorem prodRefine_mem_fibre {l : 𝒱'.Vertex → 𝒱.Vertex} (hl : IsProjection 𝒱' 𝒱 l)
    {P : PreAbstractSimplicialComplex 𝒰.Vertex} {S : Set Y}
    {s : Finset (prodCovering 𝒰 𝒱').Vertex} (hs : s ∈ prodPre 𝒱' P (𝒱'.subnerve .rel S)) :
    s.image (isProjection_prodRefine (𝒰 := 𝒰) hl).simplicialMap ∈
      prodPre 𝒱 P (𝒱.subnerve .rel S) :=
  prodRefine_mem_prodPre (fun _ ht => IsProjectionAlong.image_mem_subnerve (f := id) hl
    subset_rfl ht) hs

variable (B) in
/-- **The map of a refinement projection** `λ : 𝒱' → 𝒱` on the fibre cohomology over `P`. -/
def fibreMap {l : 𝒱'.Vertex → 𝒱.Vertex} (hl : IsProjection 𝒱' 𝒱 l)
    (P : PreAbstractSimplicialComplex 𝒰.Vertex) (i : ℕ) :
    fibreCohomology B M 𝒱 P i ⟶ fibreCohomology B M 𝒱' P i :=
  Smith.cohomologyMap (Smith.tripleChainMap R (f := (isProjection_prodRefine hl).simplicialMap)
    (fun _ hs => prodRefine_mem_fibre hl hs) (fun _ hs => prodRefine_mem_fibre hl hs)
    (fibreRel_le B 𝒱' P) (fibreRel_le B 𝒱 P)) M i

/-- **The map on the fibre cohomology does not depend on the projection**: two projections are
contiguous on the fibre pairs. -/
theorem fibreMap_eq {l l' : 𝒱'.Vertex → 𝒱.Vertex} (hl : IsProjection 𝒱' 𝒱 l)
    (hl' : IsProjection 𝒱' 𝒱 l') (P : PreAbstractSimplicialComplex 𝒰.Vertex) (i : ℕ) :
    fibreMap B M hl P i = fibreMap B M hl' P i := by
  have hu : ∀ {S : Set Y} ⦃s : Finset (prodCovering 𝒰 𝒱').Vertex⦄,
      s ∈ prodPre 𝒱' P (𝒱'.subnerve .rel S) →
      s.image (isProjection_prodRefine (𝒰 := 𝒰) hl').simplicialMap ∪
        s.image (isProjection_prodRefine (𝒰 := 𝒰) hl).simplicialMap ∈
          prodPre 𝒱 P (𝒱.subnerve .rel S) := fun {S} s hs => by
    classical
    rw [IsProjection.coe_simplicialMap, IsProjection.coe_simplicialMap]
    refine ⟨(hs.1.image _).mono subset_union_left, ?_, ?_⟩
    · rw [Finset.image_union, image_prodFst_image (prodFst_prodRefine l'),
        image_prodFst_image (prodFst_prodRefine l), Finset.union_self]
      exact hs.2.1
    · rw [Finset.image_union, image_prodSnd_image (prodSnd_prodRefine l'),
        image_prodSnd_image (prodSnd_prodRefine l)]
      exact IsProjectionAlong.union_image_mem_subnerve (f := id) hl' hl subset_rfl hs.2.2
  exact Smith.tripleCohomologyMap_eq_of_areContiguous (fibreRel_le B 𝒱' P) (fibreRel_le B 𝒱 P)
    (fun _ hs => hu hs) (fun _ hs => hu hs)
    ((isProjection_prodRefine hl').areContiguous (isProjection_prodRefine hl)) M i

/-- **Functoriality of the maps on the fibre cohomology.** -/
theorem fibreMap_comp {l : 𝒱'.Vertex → 𝒱.Vertex} {m : 𝒱''.Vertex → 𝒱'.Vertex}
    (hl : IsProjection 𝒱' 𝒱 l) (hm : IsProjection 𝒱'' 𝒱' m)
    (P : PreAbstractSimplicialComplex 𝒰.Vertex) (i : ℕ) :
    fibreMap B M (hl.comp hm) P i = fibreMap B M hl P i ≫ fibreMap B M hm P i := by
  rw [fibreMap, fibreMap, fibreMap, ← Smith.cohomologyMap_comp, Smith.tripleChainMap_comp_eq]
  intro W
  change prodRefine l (prodRefine m W) = prodRefine (l ∘ m) W
  rw [prodRefine, prodFst_prodRefine, prodSnd_prodRefine]
  rfl

theorem fibreMap_comp_apply {l : 𝒱'.Vertex → 𝒱.Vertex} {m : 𝒱''.Vertex → 𝒱'.Vertex}
    (hl : IsProjection 𝒱' 𝒱 l) (hm : IsProjection 𝒱'' 𝒱' m)
    (P : PreAbstractSimplicialComplex 𝒰.Vertex) (i : ℕ) (c : fibreCohomology B M 𝒱 P i) :
    (fibreMap B M (hl.comp hm) P i).hom c =
      (fibreMap B M hm P i).hom ((fibreMap B M hl P i).hom c) := by
  rw [fibreMap_comp]
  rfl

end Maps

section Quad

variable {𝒱 𝒱' : Covering Y} (B : Set Y) {P P₁ P₂ P₃ : PreAbstractSimplicialComplex 𝒰.Vertex}

/-- **The Mayer–Vietoris quadruple of fibre pairs** over `P = P₁ ∪ P₂` with `P₃ = P₁ ∩ P₂`. -/
def fibreQuad (𝒱 : Covering Y) (h₁ : P₁ ≤ P) (h₂ : P₂ ≤ P) (h₃₁ : P₃ ≤ P₁) (h₃₂ : P₃ ≤ P₂)
    (hcov : ∀ t ∈ P, t ∈ P₁ ∨ t ∈ P₂) (hsep : ∀ t ∈ P₁, t ∈ P₂ → t ∈ P₃) :
    Smith.MVQuad (prodCovering 𝒰 𝒱).nerve where
  L₀ := fibreRel B 𝒱 P
  L₀' := fibreTop 𝒱 P
  L₁ := fibreRel B 𝒱 P₁
  L₁' := fibreTop 𝒱 P₁
  L₂ := fibreRel B 𝒱 P₂
  L₂' := fibreTop 𝒱 P₂
  L₃ := fibreRel B 𝒱 P₃
  L₃' := fibreTop 𝒱 P₃
  le₀ := fibreRel_le B 𝒱 P
  le₁ := fibreRel_le B 𝒱 P₁
  le₂ := fibreRel_le B 𝒱 P₂
  le₃ := fibreRel_le B 𝒱 P₃
  le₃₁ := prodPre_mono h₃₁ le_rfl
  le₃₁' := prodPre_mono h₃₁ le_rfl
  le₃₂ := prodPre_mono h₃₂ le_rfl
  le₃₂' := prodPre_mono h₃₂ le_rfl
  le₁₀ := prodPre_mono h₁ le_rfl
  le₁₀' := prodPre_mono h₁ le_rfl
  le₂₀ := prodPre_mono h₂ le_rfl
  le₂₀' := prodPre_mono h₂ le_rfl
  cover _ hs := (hcov _ hs.2.1).imp (fun h => ⟨hs.1, h, hs.2.2⟩) fun h => ⟨hs.1, h, hs.2.2⟩
  sep₁ _ hs hs₀ := ⟨hs.1, hs.2.1, hs₀.2.2⟩
  sep₂ _ hs hs₀ := ⟨hs.1, hs.2.1, hs₀.2.2⟩
  sep₃ _ hs₁ hs₂ := ⟨hs₁.1, hsep _ hs₁.2.1 hs₂.2.1, hs₁.2.2⟩
  sep₄ _ hs hs₁ := ⟨hs.1, hs.2.1, hs₁.2.2⟩

/-- **Naturality of the Mayer–Vietoris quadruples of fibre pairs** in the refinement
projections. -/
theorem mapsTo_fibreQuad {l : 𝒱'.Vertex → 𝒱.Vertex} (hl : IsProjection 𝒱' 𝒱 l)
    (h₁ : P₁ ≤ P) (h₂ : P₂ ≤ P) (h₃₁ : P₃ ≤ P₁) (h₃₂ : P₃ ≤ P₂)
    (hcov : ∀ t ∈ P, t ∈ P₁ ∨ t ∈ P₂) (hsep : ∀ t ∈ P₁, t ∈ P₂ → t ∈ P₃) :
    Smith.MVQuad.MapsTo (fibreQuad B 𝒱' h₁ h₂ h₃₁ h₃₂ hcov hsep)
      (fibreQuad B 𝒱 h₁ h₂ h₃₁ h₃₂ hcov hsep) (isProjection_prodRefine hl).simplicialMap where
  h₀ _ hs := prodRefine_mem_fibre hl hs
  h₀' _ hs := prodRefine_mem_fibre hl hs
  h₁ _ hs := prodRefine_mem_fibre hl hs
  h₁' _ hs := prodRefine_mem_fibre hl hs
  h₂ _ hs := prodRefine_mem_fibre hl hs
  h₂' _ hs := prodRefine_mem_fibre hl hs
  h₃ _ hs := prodRefine_mem_fibre hl hs
  h₃' _ hs := prodRefine_mem_fibre hl hs

end Quad

end GCovering

end TopComb.Cech
