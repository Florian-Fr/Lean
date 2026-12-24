module

public import TopComb.Cech.CupProduct
public import TopComb.Cech.ProVanishing
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

/-!
# Čech cohomology and the universe of the space

The Čech cohomology `Ȟⁿ(X, A; M)` of a space `X : Type u` lies in the universe of `X` and `R`. For
homeomorphic spaces in different universes the groups are isomorphic, but not equal to each other
under the functor of the library, which stays in one universe. This file gives the comparison:

* `ModuleCat.homologyEquivOfUniv`: cochain complexes of `R`-modules in two universes which are
  termwise isomorphic have isomorphic homology, naturally
  (`ModuleCat.homologyEquivOfUniv_naturality`);
* `Smith.RelChain.mapUniv`: the chain map of a simplicial map of pairs whose vertex types lie in
  different universes;
* `Cech.cohomologyEquivOfUniv`: `Ȟⁿ(X', A'; M') ≃ Ȟⁿ(X, A; M)` for a homeomorphism `X' ≃ₜ X`,
  `X : Type u`, `X' : Type (max u w)`, and an isomorphism `M ≃ M'` of the coefficients.
-/

noncomputable section

open Set CategoryTheory Limits TauCeti AbstractSimplicialComplex

universe u v w a b

namespace ModuleCat

variable {R : Type v} [CommRing R]

section Homology

variable {C C' : CochainComplex (ModuleCat.{a} R) ℕ} {D D' : CochainComplex (ModuleCat.{b} R) ℕ}

/-- The homology of a complex lifted to a larger universe is the lift of the homology. -/
def homologyUliftIso (C : CochainComplex (ModuleCat.{a} R) ℕ) (n : ℕ) :
    (((uliftFunctor.{b, a} R).mapHomologicalComplex _).obj C).homology n ≅
      (uliftFunctor.{b, a} R).obj (C.homology n) :=
  (C.sc n).mapHomologyIso (uliftFunctor.{b, a} R)

/-- The identification of homology in two universes is natural. -/
theorem homologyUliftIso_naturality (φ : C ⟶ C') (n : ℕ) :
    HomologicalComplex.homologyMap (((uliftFunctor.{b, a} R).mapHomologicalComplex _).map φ) n ≫
        (homologyUliftIso.{v, a, b} C' n).hom =
      (homologyUliftIso.{v, a, b} C n).hom ≫
        (uliftFunctor.{b, a} R).map (HomologicalComplex.homologyMap φ n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) (uliftFunctor.{b, a} R)

/-- A termwise isomorphism of complexes in two universes, as an isomorphism of the lifts. -/
def uliftIsoOfUniv (e : ∀ i, C.X i ≃ₗ[R] D.X i)
    (he : ∀ i j x, e j ((C.d i j).hom x) = (D.d i j).hom (e i x)) :
    ((uliftFunctor.{b, a} R).mapHomologicalComplex _).obj C ≅
      ((uliftFunctor.{a, b} R).mapHomologicalComplex _).obj D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => LinearEquiv.toModuleIso
      ((ULift.moduleEquiv.trans (e i)).trans ULift.moduleEquiv.symm))
    fun i j _ => ModuleCat.hom_ext <| LinearMap.ext fun x =>
      congrArg ULift.up (he i j x.down).symm

/-- **Homology of termwise isomorphic complexes in two universes.** -/
def homologyEquivOfUniv (e : ∀ i, C.X i ≃ₗ[R] D.X i)
    (he : ∀ i j x, e j ((C.d i j).hom x) = (D.d i j).hom (e i x)) (n : ℕ) :
    C.homology n ≃ₗ[R] D.homology n :=
  (ULift.moduleEquiv.symm.trans
    (((homologyUliftIso.{v, a, b} C n).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso (uliftIsoOfUniv e he) ≪≫
        homologyUliftIso.{v, b, a} D n).toLinearEquiv)).trans ULift.moduleEquiv

/-- The isomorphism `ModuleCat.homologyEquivOfUniv` is natural for chain maps. -/
theorem homologyEquivOfUniv_naturality (e : ∀ i, C.X i ≃ₗ[R] D.X i)
    (he : ∀ i j x, e j ((C.d i j).hom x) = (D.d i j).hom (e i x))
    (e' : ∀ i, C'.X i ≃ₗ[R] D'.X i)
    (he' : ∀ i j x, e' j ((C'.d i j).hom x) = (D'.d i j).hom (e' i x))
    (φ : C ⟶ C') (ψ : D ⟶ D') (h : ∀ i x, e' i ((φ.f i).hom x) = (ψ.f i).hom (e i x)) (n : ℕ)
    (x : C.homology n) :
    homologyEquivOfUniv e' he' n ((HomologicalComplex.homologyMap φ n).hom x) =
      (HomologicalComplex.homologyMap ψ n).hom (homologyEquivOfUniv e he n x) := by
  have h₁ := homologyUliftIso_naturality.{v, a, b} φ n
  have h₂ := homologyUliftIso_naturality.{v, b, a} ψ n
  have h₃ : ((uliftFunctor.{b, a} R).mapHomologicalComplex _).map φ ≫ (uliftIsoOfUniv e' he').hom =
      (uliftIsoOfUniv e he).hom ≫ ((uliftFunctor.{a, b} R).mapHomologicalComplex _).map ψ := by
    ext i x
    exact congrArg ULift.up (h i x.down)
  have key : (uliftFunctor.{b, a} R).map (HomologicalComplex.homologyMap φ n) ≫
      ((homologyUliftIso.{v, a, b} C' n).inv ≫
        HomologicalComplex.homologyMap (uliftIsoOfUniv e' he').hom n ≫
          (homologyUliftIso.{v, b, a} D' n).hom) =
      ((homologyUliftIso.{v, a, b} C n).inv ≫
        HomologicalComplex.homologyMap (uliftIsoOfUniv e he).hom n ≫
          (homologyUliftIso.{v, b, a} D n).hom) ≫
        (uliftFunctor.{a, b} R).map (HomologicalComplex.homologyMap ψ n) := by
    rw [← cancel_epi (homologyUliftIso.{v, a, b} C n).hom, ← reassoc_of% h₁,
      Iso.hom_inv_id_assoc, ← HomologicalComplex.homologyMap_comp_assoc, h₃,
      HomologicalComplex.homologyMap_comp_assoc, h₂]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg ULift.down (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) (ULift.up x))

end Homology

end ModuleCat

namespace TopComb

namespace Smith

namespace RelChain

/-! ### Chain maps between vertex types in different universes -/

variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {R : Type v} [Ring R] {n : ℕ}

/-- A simplicial map sending the faces of `L` into `L'` sends every cell of `L` to chains on cells
of `L'`. -/
theorem proj_mapUniv_single_of_mem
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    {c : RealizationCell K n} (hc : c.1.1 ∈ L) (r : R) :
    proj R L' n (OrderedSimplicialChain.map R f n (Finsupp.single c r)) = 0 := by
  rw [OrderedSimplicialChain.map_single, map_smul]
  by_cases hinj : Function.Injective (f ∘ c.vertexEmbedding)
  · have hcK : Finset.univ.image c.vertexEmbedding ∈ K := c.image_vertexEmbedding ▸ c.1.2
    obtain ⟨d, σ, hd⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj (f.image_comp_mem hcK)
    have hdL : d.1.1 ∈ L' := by
      have himage : d.1.1 = c.1.1.image f := by
        rw [← d.image_vertexEmbedding, ← c.image_vertexEmbedding, Finset.image_image, hd]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨σ a, ha⟩⟩
      rw [himage]; exact hf hc
    rw [hd, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
      proj_single_of_mem hdL, smul_zero, smul_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero, smul_zero]

variable (R) in
/-- The map `C(K, L) → C(K', L')` induced by a simplicial map of pairs, for vertex types in any two
universes (compare `Smith.RelChain.map`). -/
def mapUniv (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (n : ℕ) : RelChain K L R n →ₗ[R] RelChain K' L' R n :=
  proj R L' n ∘ₗ OrderedSimplicialChain.map R f n ∘ₗ incl R n

variable (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')

include hf in
/-- The map of simplices between nerves of coverings respects the projections. -/
theorem mapUniv_comp_proj :
    mapUniv R f n ∘ₗ proj R L n = proj R L' n ∘ₗ OrderedSimplicialChain.map R f n := by
  have h := comp_incl_proj (K := K) (L := L) (proj R L' n ∘ₗ OrderedSimplicialChain.map R f n)
    fun c hc r => proj_mapUniv_single_of_mem f hf hc r
  simpa only [mapUniv, LinearMap.comp_assoc] using h

include hf in
/-- The map of simplices between nerves of coverings commutes with the boundary maps. -/
theorem boundary_comp_mapUniv (n : ℕ) :
    boundary (K := K') (L := L') R n ∘ₗ mapUniv (K := K) (L := L) R f (n + 1) =
      mapUniv R f n ∘ₗ boundary R n := by
  calc boundary R n ∘ₗ mapUniv R f (n + 1)
      = (boundary R n ∘ₗ proj R L' (n + 1)) ∘ₗ OrderedSimplicialChain.map R f (n + 1) ∘ₗ
          incl R (n + 1) := by simp only [mapUniv, LinearMap.comp_assoc]
    _ = proj R L' n ∘ₗ (OrderedSimplicialChain.boundary R n ∘ₗ
          OrderedSimplicialChain.map R f (n + 1)) ∘ₗ incl R (n + 1) := by
      rw [boundary_comp_proj]; simp only [LinearMap.comp_assoc]
    _ = (mapUniv R f n ∘ₗ proj R L n) ∘ₗ OrderedSimplicialChain.boundary R n ∘ₗ
          incl R (n + 1) := by
      rw [OrderedSimplicialChain.boundary_comp_map, mapUniv_comp_proj f hf]
      simp only [LinearMap.comp_assoc]
    _ = mapUniv R f n ∘ₗ boundary R n := by simp only [boundary, LinearMap.comp_assoc]

/-- Functoriality of the induced maps, for three universes. -/
theorem mapUniv_comp {τ : Type a} [LinearOrder τ] {K'' : AbstractSimplicialComplex τ}
    {L'' : PreAbstractSimplicialComplex τ}
    (g : PreAbstractSimplicialComplex.SimplicialMap K'.toPreAbstractSimplicialComplex
      K''.toPreAbstractSimplicialComplex) (hg : ∀ ⦃s : Finset κ⦄, s ∈ L' → s.image g ∈ L'') :
    mapUniv (K := K) (L := L) (L' := L'') R (g.comp f) n =
      mapUniv (K := K') (L := L') R g n ∘ₗ mapUniv R f n := by
  calc mapUniv R (g.comp f) n
      = proj R L'' n ∘ₗ (OrderedSimplicialChain.map R g n ∘ₗ OrderedSimplicialChain.map R f n) ∘ₗ
          incl R n := by rw [mapUniv, OrderedSimplicialChain.map_comp]
    _ = (mapUniv R g n ∘ₗ proj R L' n) ∘ₗ OrderedSimplicialChain.map R f n ∘ₗ incl R n := by
      rw [mapUniv_comp_proj g hg]; simp only [LinearMap.comp_assoc]
    _ = mapUniv R g n ∘ₗ mapUniv R f n := by simp only [mapUniv, LinearMap.comp_assoc]

omit [LinearOrder κ] in
/-- The map of simplices defined by the identity is the identity. -/
theorem mapUniv_eq_id
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) (h : ∀ v, f v = v) :
    mapUniv (K := K) (L := L) (L' := L) R f n = LinearMap.id := by
  obtain rfl : f = PreAbstractSimplicialComplex.SimplicialMap.id _ := DFunLike.ext _ _ fun v =>
    (h v).trans (PreAbstractSimplicialComplex.SimplicialMap.id_apply v).symm
  refine Finsupp.lhom_ext fun c r => ?_
  simp [mapUniv, proj_single_of_notMem c.notMem]

/-- The chain isomorphism of two mutually inverse simplicial maps of pairs. -/
def equivUniv
    (g : PreAbstractSimplicialComplex.SimplicialMap K'.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) (hg : ∀ ⦃s : Finset κ⦄, s ∈ L' → s.image g ∈ L)
    (hgf : ∀ v, g (f v) = v) (hfg : ∀ v, f (g v) = v) (n : ℕ) :
    RelChain K L R n ≃ₗ[R] RelChain K' L' R n :=
  LinearEquiv.ofLinearMap (mapUniv R f n) (mapUniv R g n)
    (by rw [← mapUniv_comp g f hf]; exact mapUniv_eq_id _ fun v =>
        (PreAbstractSimplicialComplex.SimplicialMap.comp_apply f g v).trans (hfg v))
    (by rw [← mapUniv_comp f g hg]; exact mapUniv_eq_id _ fun v =>
        (PreAbstractSimplicialComplex.SimplicialMap.comp_apply g f v).trans (hgf v))

end RelChain

section Cochains

variable {ι : Type u} {κ : Type w} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {R : Type v} [CommRing R]

/-- The maps of a simplicial map of pairs commute with all differentials. -/
theorem relChainComplex_d_mapUniv
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (i j : ℕ) (x : RelChain K L R i) :
    ((relChainComplex K' L' R).d i j).hom (RelChain.mapUniv R f i x) =
      RelChain.mapUniv (L' := L') R f j (((relChainComplex K L R).d i j).hom x) := by
  by_cases h : j + 1 = i
  · subst h
    simp only [relChainComplex_d]
    exact LinearMap.congr_fun (RelChain.boundary_comp_mapUniv f hf j) x
  · rw [(relChainComplex K' L' R).shape i j h, (relChainComplex K L R).shape i j h]
    exact (map_zero (RelChain.mapUniv (L' := L') R f j)).symm

variable (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
  (g : PreAbstractSimplicialComplex.SimplicialMap K'.toPreAbstractSimplicialComplex
    K.toPreAbstractSimplicialComplex) (hg : ∀ ⦃s : Finset κ⦄, s ∈ L' → s.image g ∈ L)
  (hgf : ∀ v, g (f v) = v) (hfg : ∀ v, f (g v) = v)
  {M : ModuleCat.{max u v} R} {M' : ModuleCat.{max w v} R} (τ : M ≃ₗ[R] M')

/-- **Cochains of isomorphic pairs in two universes**, with isomorphic coefficients. -/
def cochainEquivUniv (n : ℕ) :
    (relCochainComplex K' L' R M').X n ≃ₗ[R] (relCochainComplex K L R M).X n :=
  (ModuleCat.homLinearEquiv (S := R)
      (M := (relChainComplex K' L' R).X n) (N := M')).trans
    ((LinearEquiv.arrowCongr (RelChain.equivUniv f hf g hg hgf hfg n).symm τ.symm).trans
      (ModuleCat.homLinearEquiv (S := R) (M := (relChainComplex K L R).X n) (N := M)).symm)

/-- The identification of cochains in two universes, on a cochain. -/
theorem cochainEquivUniv_apply (n : ℕ) (φ : (relChainComplex K' L' R).X n ⟶ M')
    (x : RelChain K L R n) :
    (show (relChainComplex K L R).X n ⟶ M from
      cochainEquivUniv f hf g hg hgf hfg τ n φ).hom x =
        τ.symm (φ.hom (RelChain.mapUniv R f n x)) :=
  rfl

/-- The identification of cochains in two universes commutes with the coboundary. -/
theorem cochainEquivUniv_d (i j : ℕ) (φ : (relCochainComplex K' L' R M').X i) :
    cochainEquivUniv f hf g hg hgf hfg τ j (((relCochainComplex K' L' R M').d i j).hom φ) =
      ((relCochainComplex K L R M).d i j).hom (cochainEquivUniv f hf g hg hgf hfg τ i φ) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact congrArg (fun y => τ.symm ((show (relChainComplex K' L' R).X i ⟶ M' from φ).hom y))
    (relChainComplex_d_mapUniv f hf j i x)

/-- **Cohomology of isomorphic pairs of simplicial complexes in two universes.** -/
def relCohomologyEquivUniv (n : ℕ) : relCohomology K' L' R M' n ≃ₗ[R] relCohomology K L R M n :=
  ModuleCat.homologyEquivOfUniv (cochainEquivUniv f hf g hg hgf hfg τ)
    (cochainEquivUniv_d f hf g hg hgf hfg τ) n

end Cochains

end Smith

namespace Cech

open GCovering

section Transport

variable {X : Type u} {X' : Type w} [TopologicalSpace X] [TopologicalSpace X'] (e : X' ≃ₜ X)

/-- The covering of `X` corresponding to a covering of `X'` under a homeomorphism `X' ≃ₜ X`. -/
def transportCovering (𝒱 : Covering X') : Covering X :=
  ofSets {U | e ⁻¹' U ∈ 𝒱.sets} (fun U hU => e.isOpen_preimage.1 (𝒱.isOpen _ hU)) <|
    eq_univ_of_forall fun x => by
      obtain ⟨V, hV, hx⟩ := 𝒱.exists_mem (e.symm x)
      refine mem_sUnion.2 ⟨e.symm ⁻¹' V, ?_, hx⟩
      change e ⁻¹' (e.symm ⁻¹' V) ∈ 𝒱.sets
      rwa [← preimage_comp, e.symm_comp_self, preimage_id]

variable {e} in
/-- The vertex of the transported covering given by a member of a covering. -/
def toTransport {𝒱 : Covering X'} (V : 𝒱.Vertex) : (transportCovering e 𝒱).Vertex :=
  ⟨e.symm ⁻¹' V.val, by
    change e ⁻¹' (e.symm ⁻¹' V.val) ∈ 𝒱.sets
    rw [← preimage_comp, e.symm_comp_self, preimage_id]; exact V.mem,
    V.nonempty.preimage e.symm.surjective⟩

variable {e} in
/-- The member of a covering given by a vertex of the transported covering. -/
def ofTransport {𝒱 : Covering X'} (U : (transportCovering e 𝒱).Vertex) : 𝒱.Vertex :=
  ⟨e ⁻¹' U.val, U.mem, U.nonempty.preimage e.surjective⟩

/-- Transport of a member of a covering along a homeomorphism and back. -/
theorem ofTransport_toTransport {𝒱 : Covering X'} (V : 𝒱.Vertex) :
    ofTransport (toTransport (e := e) V) = V :=
  Vertex.ext (by
    change e ⁻¹' (e.symm ⁻¹' V.val) = V.val
    rw [← preimage_comp, e.symm_comp_self, preimage_id])

/-- Transport of a member of the transported covering back and forth. -/
theorem toTransport_ofTransport {𝒱 : Covering X'} (U : (transportCovering e 𝒱).Vertex) :
    toTransport (e := e) (ofTransport U) = U :=
  Vertex.ext (by
    change e.symm ⁻¹' (e ⁻¹' U.val) = U.val
    rw [← preimage_comp, e.self_comp_symm, preimage_id])

/-- Transport of members of a covering respects the subspaces. -/
theorem image_toTransport_mem {𝒱 : Covering X'} {B : Set X'} {A : Set X} (h : e ⁻¹' A = B)
    {s : Finset 𝒱.Vertex} (hs : s ∈ 𝒱.nerveRel B) :
    s.image (toTransport (e := e)) ∈ (transportCovering e 𝒱).nerveRel A := by
  obtain ⟨hs, x, hx, hxB⟩ := hs
  refine ⟨hs.image _, e x, mem_iInter₂.2 fun W hW => ?_, by rwa [← mem_preimage, h]⟩
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
  change e.symm (e x) ∈ V.val
  rw [e.symm_apply_apply]
  exact mem_iInter₂.1 hx V hV

/-- The inverse transport of members of a covering respects the subspaces. -/
theorem image_ofTransport_mem {𝒱 : Covering X'} {B : Set X'} {A : Set X} (h : e ⁻¹' A = B)
    {s : Finset (transportCovering e 𝒱).Vertex} (hs : s ∈ (transportCovering e 𝒱).nerveRel A) :
    s.image ofTransport ∈ 𝒱.nerveRel B := by
  obtain ⟨hs, x, hx, hxA⟩ := hs
  refine ⟨hs.image _, e.symm x, mem_iInter₂.2 fun W hW => ?_, by
    rw [← h, mem_preimage, e.apply_symm_apply]; exact hxA⟩
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hW
  change e (e.symm x) ∈ U.val
  rw [e.apply_symm_apply]
  exact mem_iInter₂.1 hx U hU

/-- A finite set of members of a covering of `X` is a simplex of the nerve if and only if it is one
of the nerve relative to `X`. -/
theorem mem_nerve_iff_nerveRel_univ {𝒱 : Covering X} {s : Finset 𝒱.Vertex} :
    s ∈ 𝒱.nerve ↔ s ∈ 𝒱.nerveRel univ := by
  rw [mem_nerve, mem_nerveRel, inter_univ]

/-- The simplicial map from the nerve of a covering to the nerve of its transport. -/
def toTransportMap (𝒱 : Covering X') :
    PreAbstractSimplicialComplex.SimplicialMap 𝒱.nerve.toPreAbstractSimplicialComplex
      (transportCovering e 𝒱).nerve.toPreAbstractSimplicialComplex :=
  ⟨toTransport, fun _ hs => mem_nerve_iff_nerveRel_univ.2
    (image_toTransport_mem e preimage_univ (mem_nerve_iff_nerveRel_univ.1 hs))⟩

/-- The simplicial map to the nerve of a covering from the nerve of its transport. -/
def ofTransportMap (𝒱 : Covering X') :
    PreAbstractSimplicialComplex.SimplicialMap
      (transportCovering e 𝒱).nerve.toPreAbstractSimplicialComplex
      𝒱.nerve.toPreAbstractSimplicialComplex :=
  ⟨ofTransport, fun _ hs => mem_nerve_iff_nerveRel_univ.2
    (image_ofTransport_mem e preimage_univ (mem_nerve_iff_nerveRel_univ.1 hs))⟩

/-- Transport of coverings along a homeomorphism respects refinement. -/
theorem transportCovering_mono {𝒱 𝒲 : Covering X'} (h : 𝒲.Refines 𝒱) :
    (transportCovering e 𝒲).Refines (transportCovering e 𝒱) := fun U hU => by
  obtain ⟨V, hV, hUV⟩ := h _ hU
  refine ⟨e.symm ⁻¹' V, ?_, fun x hx => hUV ?_⟩
  · change e ⁻¹' (e.symm ⁻¹' V) ∈ 𝒱.sets
    rwa [← preimage_comp, e.symm_comp_self, preimage_id]
  · rwa [mem_preimage, e.apply_symm_apply]

/-- The transport of the transport is the original covering. -/
theorem transportCovering_symm (𝒰 : Covering X) :
    (transportCovering e (transportCovering e.symm 𝒰)).Refines 𝒰 := fun U hU => by
  refine ⟨U, ?_, subset_rfl⟩
  have hU' : e.symm ⁻¹' (e ⁻¹' U) ∈ 𝒰.sets := hU
  rwa [← preimage_comp, e.self_comp_symm, preimage_id] at hU'

/-- If `𝒰` refines the transport of `𝒱`, then the transport of `𝒰` back refines `𝒱`. -/
theorem transportCovering_refines_of (𝒰 : Covering X) {𝒱 : Covering X'}
    (h : 𝒰.Refines (transportCovering e 𝒱)) : (transportCovering e.symm 𝒰).Refines 𝒱 :=
  fun V hV => by
    obtain ⟨U, hU, hVU⟩ := h _ hV
    refine ⟨e ⁻¹' U, hU, fun x hx => hVU ?_⟩
    rwa [mem_preimage, e.symm_apply_apply]

variable {R : Type v} [CommRing R] {A : Set X} {B : Set X'} (h : e ⁻¹' A = B)
  {M : ModuleCat.{max u v} R} {M' : ModuleCat.{max w v} R} (τ : M ≃ₗ[R] M')

/-- The cohomology of the nerve of a covering and of its transport. -/
def nerveCohomologyEquiv (n : ℕ) (𝒱 : Covering X') :
    Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M' n ≃ₗ[R]
      Smith.relCohomology (transportCovering e 𝒱).nerve
        ((transportCovering e 𝒱).subnerve .rel A) R M n :=
  Smith.relCohomologyEquivUniv (ofTransportMap e 𝒱) (fun _ hs => image_ofTransport_mem e h hs)
    (toTransportMap e 𝒱) (fun _ hs => image_toTransport_mem e h hs)
    (toTransport_ofTransport e) (ofTransport_toTransport e) τ n

/-- The projection of transported coverings induced by a projection. -/
def transportProjection {𝒱 𝒲 : Covering X'} (p : 𝒲.Vertex → 𝒱.Vertex) :
    (transportCovering e 𝒲).Vertex → (transportCovering e 𝒱).Vertex :=
  fun U => toTransport (p (ofTransport U))

/-- The transport of a projection of coverings is a projection. -/
theorem isProjection_transportProjection {𝒱 𝒲 : Covering X'} {p : 𝒲.Vertex → 𝒱.Vertex}
    (hp : IsProjection 𝒲 𝒱 p) :
    IsProjection (transportCovering e 𝒲) (transportCovering e 𝒱) (transportProjection e p) :=
  fun U x hx => hp (ofTransport U) (by
    change e (e.symm x) ∈ U.val
    rwa [e.apply_symm_apply])

/-- The comparison of the nerves is compatible with refinement projections. -/
theorem nerveCohomologyEquiv_cohomologyMap (n : ℕ) {𝒱 𝒲 : Covering X'}
    {p : 𝒲.Vertex → 𝒱.Vertex} (hp : IsProjection 𝒲 𝒱 p)
    (x : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M' n) :
    nerveCohomologyEquiv e h τ n 𝒲 ((hp.cohomologyMap .rel B M' n).hom x) =
      ((isProjection_transportProjection e hp).cohomologyMap .rel A M n).hom
        (nerveCohomologyEquiv e h τ n 𝒱 x) := by
  refine ModuleCat.homologyEquivOfUniv_naturality _ _ _ _ _ _ (fun i φ => ?_) n x
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  let p₁ := (show IsProjectionAlong id 𝒲 𝒱 p from hp).simplicialMap
  let p₂ := (show IsProjectionAlong id (transportCovering e 𝒲) (transportCovering e 𝒱)
    (transportProjection e p) from isProjection_transportProjection e hp).simplicialMap
  have h₁ : p₁.comp (ofTransportMap e 𝒲) = (ofTransportMap e 𝒱).comp p₂ :=
    DFunLike.ext _ _ fun U => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
      exact (ofTransport_toTransport e (p (ofTransport U))).symm
  have h₂ := Smith.RelChain.mapUniv_comp (R := R) (n := i)
    (L := (transportCovering e 𝒲).subnerve .rel A) (L' := 𝒲.subnerve .rel B)
    (L'' := 𝒱.subnerve .rel B) (ofTransportMap e 𝒲) p₁
    (fun _ hs => IsProjection.image_mem_nerveRel hp hs)
  have h₃ := Smith.RelChain.mapUniv_comp (R := R) (n := i)
    (L := (transportCovering e 𝒲).subnerve .rel A)
    (L' := (transportCovering e 𝒱).subnerve .rel A)
    (L'' := 𝒱.subnerve .rel B) p₂ (ofTransportMap e 𝒱)
    (fun _ hs => image_ofTransport_mem e h hs)
  have h₄ := h₂.symm.trans ((congrArg (fun q => Smith.RelChain.mapUniv R q i) h₁).trans h₃)
  exact congrArg (fun y => τ.symm ((show (Smith.relChainComplex 𝒱.nerve
    (𝒱.subnerve .rel B) R).X i ⟶ M' from φ).hom y)) (LinearMap.congr_fun h₄ c)

end Transport

section Comparison

variable {X : Type u} {X' : Type (max u w)} [TopologicalSpace X] [TopologicalSpace X']
  (e : X' ≃ₜ X) {R : Type v} [CommRing R] {A : Set X} {B : Set X'} (h : e ⁻¹' A = B)
  {M : ModuleCat.{max u v} R} {M' : ModuleCat.{max (max u w) v} R} (τ : M ≃ₗ[R] M') (n : ℕ)

/-- The comparison map from the cohomology of `X'` to the lift of the cohomology of `X`. -/
def cohomologyToLift : cohomology PUnit.{1} X' B M' n ⟶
    ModuleCat.of R (ULift.{max u w v} (cohomology PUnit.{1} X A M n)) :=
  colimit.desc (cohomologyDiagram PUnit.{1} X' .rel B M' n)
    { pt := ModuleCat.of R (ULift.{max u w v} (cohomology PUnit.{1} X A M n))
      ι :=
        { app 𝒱 := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
            (toCohomology .rel A M n (transportCovering e 𝒱)).hom ∘ₗ
              (nerveCohomologyEquiv e h τ n 𝒱).toLinearMap)
          naturality 𝒱 𝒲 f := ModuleCat.hom_ext <| LinearMap.ext fun x => by
            have hp := (leOfHom f).isProjection_projection
            have h₁ := nerveCohomologyEquiv_cohomologyMap e h τ n hp x
            have h₂ := IsProjection.cohomologyMap_comp_toCohomology (k := .rel) (A := A) (M := M)
              (n := n) (transportCovering_mono e (leOfHom f))
              (isProjection_transportProjection e hp)
            exact congrArg ULift.up ((congrArg _ h₁).trans
              (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₂)
                (nerveCohomologyEquiv e h τ n 𝒱 x))) } }

/-- The comparison map on the classes of cocycles of one covering. -/
theorem cohomologyToLift_toCohomology (𝒱 : Covering X')
    (x : Smith.relCohomology 𝒱.nerve (𝒱.subnerve .rel B) R M' n) :
    ((cohomologyToLift e h τ n).hom ((toCohomology .rel B M' n 𝒱).hom x)).down =
      (toCohomology .rel A M n (transportCovering e 𝒱)).hom (nerveCohomologyEquiv e h τ n 𝒱 x) :=
  congrArg ULift.down (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (colimit.ι_desc (F := cohomologyDiagram PUnit.{1} X' .rel B M' n) _ 𝒱)) x)

/-- The value of an induced map on the class of a cocycle of one covering. -/
theorem cohomologyMap_toCohomology_apply {𝒱 𝒰 : Covering X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (h : 𝒱.Refines 𝒰) (hp : IsProjection 𝒱 𝒰 p)
    (x : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M n) :
    (toCohomology .rel A M n 𝒱).hom ((hp.cohomologyMap .rel A M n).hom x) =
      (toCohomology .rel A M n 𝒰).hom x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (IsProjection.cohomologyMap_comp_toCohomology h hp)) x

/-- The comparison map of the cohomology groups in two universes is bijective. -/
theorem bijective_cohomologyToLift : Function.Bijective (cohomologyToLift e h τ n).hom := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨𝒱, x, rfl⟩ := exists_rep_toCohomology z
    have h₀ := (cohomologyToLift_toCohomology e h τ n 𝒱 x).symm.trans (congrArg ULift.down hz)
    obtain ⟨𝒰, f, hf⟩ := exists_map_eq_zero_of_ι_eq_zero
      (cohomologyDiagram PUnit.{1} X .rel A M n) h₀
    -- the covering of `X'` corresponding to `𝒰`
    have hr : (transportCovering e.symm 𝒰).Refines 𝒱 :=
      transportCovering_refines_of e 𝒰 (leOfHom f)
    have hp := hr.isProjection_projection
    have hs := transportCovering_symm e 𝒰
    have hq := hs.isProjection_projection
    have h₁ : (hp.cohomologyMap .rel B M' n).hom x = 0 := by
      refine (nerveCohomologyEquiv e h τ n _).injective ?_
      rw [nerveCohomologyEquiv_cohomologyMap e h τ n hp x, map_zero]
      have hf' : (((leOfHom f).isProjection_projection).cohomologyMap .rel A M n).hom
        (nerveCohomologyEquiv e h τ n 𝒱 x) = 0 := hf
      have h₂ := (IsProjection.cohomologyMap_eq .rel A M n
        (isProjection_transportProjection e hp) ((leOfHom f).isProjection_projection.comp hq)).trans
          (IsProjection.cohomologyMap_comp .rel A M n (leOfHom f).isProjection_projection hq)
      rw [h₂, ModuleCat.hom_comp, LinearMap.comp_apply, hf', map_zero]
    rw [← cohomologyMap_toCohomology_apply n hr hp x, h₁, map_zero]
  · rintro ⟨z⟩
    obtain ⟨𝒰, y, rfl⟩ := exists_rep_toCohomology z
    have hs := transportCovering_symm e 𝒰
    have hq := hs.isProjection_projection
    refine ⟨(toCohomology .rel B M' n (transportCovering e.symm 𝒰)).hom
      ((nerveCohomologyEquiv e h τ n _).symm ((hq.cohomologyMap .rel A M n).hom y)), ?_⟩
    refine ULift.down_injective ?_
    rw [cohomologyToLift_toCohomology, LinearEquiv.apply_symm_apply]
    exact cohomologyMap_toCohomology_apply n hs hq y

/-- **Čech cohomology of homeomorphic pairs in two universes**: `Ȟⁿ(X', B; M') ≃ Ȟⁿ(X, A; M)` for a
homeomorphism `X' ≃ₜ X` taking `B` to `A`, and isomorphic coefficients. -/
def cohomologyEquivOfUniv :
    cohomology PUnit.{1} X' B M' n ≃ₗ[R] cohomology PUnit.{1} X A M n :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyToLift e h τ n)).trans ULift.moduleEquiv

end Comparison

end Cech

end TopComb
