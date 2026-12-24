module

public import TopComb.Cech.CupProduct
public import TopComb.CechBorel.Cup
public import TopComb.CechBorel.OrderedComparison

@[expose] public section

/-!
# Čech–Borel cohomology of the trivial group

For the trivial group the Čech–Borel cohomology of a pair is its Čech cohomology,
`Ȟⁿ_1(X, A; M) ≅ Ȟⁿ(X, A; M)`: on the nerve of every covering this is the comparison of tuple
cochains and ordered cochains (`CechBorel.orderedTupleIso`).

* `CechBorel.subsingletonIso`, `CechBorel.trivialGroupIso`: the isomorphism, natural
  (`CechBorel.trivialGroupIso_naturality`) and multiplicative (`CechBorel.trivialGroupIso_cup`).
* `CechBorel.toCech`: the restriction to the fibre `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)`.
-/

noncomputable section

open CategoryTheory Limits Finset AbstractSimplicialComplex TopComb.Smith TopComb.Cech
  TopComb.Cech.GCovering

namespace TopComb.CechBorel

universe u v

section Subsingleton

variable {G : Type} [Group G] [Subsingleton G] {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  [MulAction G Y] {R : Type v} [CommRing R]
  {M M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- The vertices of the Borel nerve for a trivial group are the vertices of the nerve. -/
abbrev trivialVertexEquiv (𝒰 : GCovering G X) : 𝒰.Vertex × G ≃ 𝒰.Vertex :=
  @Equiv.prodUnique 𝒰.Vertex G (uniqueOfSubsingleton 1)

/-- For a trivial group the Borel nerve over `X` and its part over `A` are the nerve and its part
over `A`. -/
theorem vertexEquiv_borelNerve (𝒰 : GCovering G X) (A : Set X) :
    VertexEquiv 𝒰.nerve (𝒰.subnerve .rel A) (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 A)
      (trivialVertexEquiv 𝒰) where
  spans_iff {n w} := by
    rw [spans_borelNerve, spans_iff_image_mem]
    refine Iff.trans ?_ mem_nerve.symm
    refine ⟨fun ⟨x, _, hx⟩ => ⟨univ_nonempty.image _, x, Set.mem_iInter₂.2 fun V hV => ?_⟩,
      fun ⟨_, x, hx⟩ => ⟨x, trivial, fun i => Set.mem_iInter₂.1 hx _
        (mem_image_of_mem _ (mem_univ i))⟩⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hV
    exact hx i
  spans_iff_rel {n w} := by
    rw [spans_borelNerve, spans_iff_image_mem]
    refine Iff.trans ?_ mem_nerveRel.symm
    refine ⟨fun ⟨x, hA, hx⟩ => ⟨univ_nonempty.image _, x, Set.mem_iInter₂.2 fun V hV => ?_, hA⟩,
      fun ⟨_, x, hx, hA⟩ => ⟨x, hA, fun i => Set.mem_iInter₂.1 hx _
        (mem_image_of_mem _ (mem_univ i))⟩⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hV
    exact hx i

/-- The comparison on the nerve of a covering. -/
def trivialNerveIso (𝒰 : GCovering G X) (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    nerveCohomology 𝒰 Set.univ A (trivialCoeff G M) n ≅
      relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M n :=
  orderedTupleIso (vertexEquiv_borelNerve 𝒰 A) M n

/-- The comparison on nerves commutes with the maps of projections along `f`. -/
theorem trivialNerveIso_naturality {𝒱 : GCovering G X} {𝒰 : GCovering G Y}
    {f : X → Y} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id G) f 𝒱 𝒰 p) {A : Set X} {B : Set Y}
    (hX : Set.univ ⊆ f ⁻¹' Set.univ) (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    nerveMap hp hX hAB (CoeffHom.id (trivialCoeff G M)) n ≫
        (trivialNerveIso 𝒱 A M n).hom =
      (trivialNerveIso 𝒰 B M n).hom ≫ hp.isProjectionAlong.cohomologyMap .rel hAB M n :=
  orderedTupleIso_naturality (vertexEquiv_borelNerve 𝒱 A) (vertexEquiv_borelNerve 𝒰 B)
    hp.isProjectionAlong.simplicialMap
    (fun _ hs => hp.isProjectionAlong.image_mem_subnerve hAB hs) (MonoidHom.id G)
    (Prod.map p (MonoidHom.id G)) hp.map_borelVertex_smul
    (hp.carries hX) (hp.carries hAB) (fun _ => rfl) n

/-- **The Čech–Borel cohomology of a trivial group `G` is Čech cohomology**:
`Ȟⁿ_G(X, A; M) ≅ Ȟⁿ(X, A; M)`. -/
def subsingletonIso (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology (G := G) A (trivialCoeff G M) n ≅
      Cech.cohomology G X A M n :=
  HasColimit.isoOfNatIso (F := cohomologyInDiagram Set.univ A (trivialCoeff G M) n)
    (G := cohomologyDiagram G X .rel A M n)
    (NatIso.ofComponents (fun 𝒰 => trivialNerveIso 𝒰 A M n) fun h =>
      trivialNerveIso_naturality (isBorelProjection_projection (leOfHom h)) subset_rfl subset_rfl n)

/-- **The comparison on the image of the cohomology of a nerve.** -/
@[reassoc]
theorem toCohomologyIn_subsingletonIso (𝒰 : GCovering G X) (A : Set X)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    toCohomologyIn Set.univ A (trivialCoeff G M) n 𝒰 ≫ (subsingletonIso A M n).hom =
      (trivialNerveIso 𝒰 A M n).hom ≫ toCohomology .rel A M n 𝒰 :=
  HasColimit.ι_isoOfNatIso_hom _ _

/-- **Naturality of the comparison** for maps of pairs. -/
theorem subsingletonIso_naturality {A : Set X} {B : Set Y} {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) (hX : Set.univ ⊆ f ⁻¹' Set.univ) (hAB : A ⊆ f ⁻¹' B)
    (n : ℕ) :
    cohomologyInMap (MonoidHom.id G) hf hfe hX hAB
        (CoeffHom.id (trivialCoeff G M)) n ≫ (subsingletonIso A M n).hom =
      (subsingletonIso B M n).hom ≫ Cech.cohomologyMap .rel M n hf hfe hAB := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := MonoidHom.id G) hf hfe 𝒰
  rw [toCohomologyIn_cohomologyInMap_assoc hf hfe hp, toCohomologyIn_subsingletonIso,
    toCohomologyIn_subsingletonIso_assoc,
    toCohomology_comp_cohomologyMap hf hfe hp.isProjectionAlong hAB,
    ← Category.assoc, ← Category.assoc, trivialNerveIso_naturality hp hX]

/-- **The comparison is multiplicative.** -/
theorem subsingletonIso_cup {A B C : Set X} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B)
    {p q n : ℕ} (h : p + q = n)
    (x : cohomology (G := G) A (trivialCoeff G M₁) p)
    (y : cohomology (G := G) B (trivialCoeff G M₂) q) :
    (subsingletonIso C M₃ n).hom.hom (cup ⟨μ, fun _ _ _ => rfl⟩ Set.univ hC h x y) =
      Cech.cup μ hC h ((subsingletonIso A M₁ p).hom.hom x)
        ((subsingletonIso B M₂ q).hom.hom y) := by
  obtain ⟨𝒰, x, y, rfl, rfl⟩ := exists_toCohomologyIn_eq₂ x y
  have key : ∀ {M : ModuleCat.{max u v} R} {A : Set X} {n : ℕ} (z : nerveCohomology 𝒰 Set.univ A
      (trivialCoeff G M) n), (subsingletonIso A M n).hom.hom
        ((toCohomologyIn Set.univ A (trivialCoeff G M) n 𝒰).hom z) =
      (toCohomology .rel A M n 𝒰).hom ((trivialNerveIso 𝒰 A M n).hom.hom z) := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_subsingletonIso 𝒰 _ _ _)) z
  rw [cup_toCohomologyIn, key, key, key]
  refine Eq.trans (congrArg _ ?_) (cup_toCohomology_self μ hC h 𝒰 _ _).symm
  exact orderedTupleIso_cup (vertexEquiv_borelNerve 𝒰 A) (vertexEquiv_borelNerve 𝒰 B)
    (vertexEquiv_borelNerve 𝒰 C) ⟨μ, fun _ _ _ => rfl⟩ (cupSpans_borelNerve 𝒰 hC)
    (𝒰.cupCompatible hC) h x y

end Subsingleton

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  {M M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- **The Čech–Borel cohomology of the trivial group is Čech cohomology**:
`Ȟⁿ_1(X, A; M) ≅ Ȟⁿ(X, A; M)`. -/
def trivialGroupIso (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology (G := PUnit.{1}) A (trivialCoeff PUnit.{1} M) n ≅
      Cech.cohomology PUnit.{1} X A M n :=
  subsingletonIso A M n

/-- **Naturality of the comparison** for maps of pairs. -/
theorem trivialGroupIso_naturality {A : Set X} {B : Set Y} {f : X → Y} (hf : Continuous f)
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    cohomologyInMap (MonoidHom.id PUnit.{1}) hf (fun _ _ => rfl) (Set.subset_univ _) hAB
        (CoeffHom.id (trivialCoeff PUnit.{1} M)) n ≫ (trivialGroupIso A M n).hom =
      (trivialGroupIso B M n).hom ≫ Cech.cohomologyMap .rel M n hf (fun _ _ => rfl) hAB :=
  subsingletonIso_naturality hf _ _ hAB n

/-- **The comparison is multiplicative.** -/
theorem trivialGroupIso_cup {A B C : Set X} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B)
    {p q n : ℕ} (h : p + q = n)
    (x : cohomology (G := PUnit.{1}) A (trivialCoeff PUnit.{1} M₁) p)
    (y : cohomology (G := PUnit.{1}) B (trivialCoeff PUnit.{1} M₂) q) :
    (trivialGroupIso C M₃ n).hom.hom (cup ⟨μ, fun _ _ _ => rfl⟩ Set.univ hC h x y) =
      Cech.cup μ hC h ((trivialGroupIso A M₁ p).hom.hom x)
        ((trivialGroupIso B M₂ q).hom.hom y) :=
  subsingletonIso_cup μ hC h x y

section Fibre

variable {G : Type} [Group G] [MulAction G X]

/-- **The restriction to the fibre** `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)`, with values in Čech cohomology:
the map along the inclusion of the trivial group in `G`. -/
def toCech (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology (G := G) A (trivialCoeff G M) n ⟶ Cech.cohomology PUnit.{1} X A M n :=
  cohomologyInMap (1 : PUnit.{1} →* G) (f := id) continuous_id
    (fun _ x => (one_smul G x).symm :
      ∀ (g : PUnit.{1}) (x : X), id (g • x) = (1 : PUnit.{1} →* G) g • id x)
    subset_rfl subset_rfl (CoeffHom.ofTrivial _ LinearMap.id) n ≫ (trivialGroupIso A M n).hom

end Fibre

end TopComb.CechBorel
