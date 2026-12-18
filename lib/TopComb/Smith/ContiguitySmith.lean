module

public import TopComb.Smith.Contiguity

@[expose] public section

/-!
# Contiguity in Smith theory

Bredon, *Introduction to Compact Transformation Groups*, the remark at the end of Section III.3
(p. 126): contiguous equivariant simplicial maps induce chain-homotopic maps also on the chains
used in Smith theory. Let `G`, `G'` act on pairs `(K, L)`, `(K', L')`, let `φ : G →* G'`, and let
`f, g : K → K'` be contiguous simplicial maps with `f(hv) = φ(h) f(v)`, `g(hv) = φ(h) g(v)` and
`f(s) ∪ g(s)` spanning a face of `L'` for every face `s` of `L`.

* If every element of `G` is increasing on every face of `K` (`Smith.SmulStrictMonoOnFaces`,
  true for an orbit-compatible order under (A′)), the prism operator commutes with the action:
  `D h = φ(h) D` (`Smith.RelChain.prism_comp_chainRep`). The domain condition is needed: the
  prism operator is defined on increasing enumerations of cells.
* Hence `D` commutes with `τ = 1 − g` and maps `ρ`-chains to `ρ`-chains, and gives a chain
  homotopy between the Smith chain maps `ρ C(K, L) → ρ C(K', L')`
  (`Smith.smithChainHomotopy`); `f` and `g` induce the same maps on the Smith special homology
  and cohomology groups (`Smith.smithHomologyMap_eq_of_areContiguous`,
  `Smith.smithCohomologyMap_eq_of_areContiguous`).
* If `f` and `g` send fixed vertices to fixed vertices, the induced maps of the fixed complexes
  are contiguous (`Smith.areContiguous_fixedSimplicialMap`) and chain homotopic
  (`Smith.fixedChainHomotopy`).
* For `G = G'` the induced maps of the orbit complexes `K/G → K'/G` are contiguous
  (`Smith.areContiguous_quotientSimplicialMap`) and chain homotopic, for any vertex orders
  (`Smith.quotientChainHomotopy`).
-/

noncomputable section

open Finset Finsupp CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u v

section TupleMap

variable {ι ι' κ κ' : Type*}

/-- **Prism tuples are natural**: if `a : ι → ι'`, `b : κ → κ'` intertwine `f, g` with
`f', g'`, the prism tuple of `a ∘ v` is the image under `b` of the prism tuple of `v`. -/
theorem prismTuple_comp (f g : ι → κ) (f' g' : ι' → κ') (a : ι → ι') (b : κ → κ')
    (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ x, g' (a x) = b (g x)) {n : ℕ}
    (v : Fin (n + 1) → ι) (i : Fin (n + 1)) :
    prismTuple f' g' (a ∘ v) i = b ∘ prismTuple f g v i := by
  funext k
  unfold prismTuple
  simp only [Function.comp_apply]
  split_ifs
  · exact hf _
  · exact hg _

end TupleMap

section Equivariant

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {G G' : Type*} [Group G] [Group G'] [MulAction G ι] [MulAction G' κ]
  [K.IsSimplicialAction G] [IsInvariant L G] [K'.IsSimplicialAction G'] [IsInvariant L' G']
  {φ : G →* G'}
  {f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}
  (hmono : SmulStrictMonoOnFaces K G)
  (hfe : ∀ (h : G) (v : ι), f (h • v) = φ h • f v)
  (hge : ∀ (h : G) (v : ι), g (h • v) = φ h • g v)
  (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
  (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L')

omit [IsInvariant L' G'] in
include hmono hfe hge hfg in
/-- **The prism operator is equivariant** on absolute chains, for a vertex order on which every
element of `G` is increasing on every face of `K`. -/
theorem prism_comp_map_smul (R : Type v) [Ring R] (h : G) (n : ℕ) :
    prism R f g n ∘ₗ OrderedSimplicialChain.map R (K.smulSimplicialMap h) n =
      OrderedSimplicialChain.map R (K'.smulSimplicialMap (φ h)) (n + 1) ∘ₗ prism R f g n := by
  refine lhom_ext' fun c => LinearMap.ext_ring ?_
  have hc : StrictMonoOn (K.smulSimplicialMap h) (↑c.1.1 : Set ι) := hmono h c.1.2
  simp only [LinearMap.comp_apply, lsingle_apply,
    OrderedSimplicialChain.map_single_of_strictMonoOn _ c hc, prism_single, one_smul, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrderedSimplicialChain.map_tupleChain _ (image_prismTuple_mem hfg c i),
    RealizationCell.vertexEmbedding_map c _ hc,
    prismTuple_comp f g f g (K.smulSimplicialMap h) (K'.smulSimplicialMap (φ h))
      (fun x => by simp [hfe]) (fun x => by simp [hge])]

include hmono hfe hge hfg in
/-- **The relative prism operator commutes with the action** (Bredon, p. 126): `D h = φ(h) D` on
`C(K, L)`, for a vertex order on which every element of `G` is increasing on every face of
`K`. -/
theorem RelChain.prism_comp_chainRep (R : Type v) [CommRing R] (h : G) (n : ℕ) :
    RelChain.prism R f g hfgL n ∘ₗ chainRep (K := K) (L := L) R n h =
      chainRep (K := K') (L := L') R (n + 1) (φ h) ∘ₗ RelChain.prism R f g hfgL n := by
  rw [chainRep_apply, chainRep_apply]
  calc RelChain.prism R f g hfgL n ∘ₗ RelChain.map R (K.smulSimplicialMap h)
        (smulSimplicialMap_mapsTo h) n
      = (RelChain.prism R f g hfgL n ∘ₗ RelChain.proj R L n) ∘ₗ
          OrderedSimplicialChain.map R (K.smulSimplicialMap h) n ∘ₗ RelChain.incl R n := by
        simp only [RelChain.map, LinearMap.comp_assoc]
    _ = RelChain.proj R L' (n + 1) ∘ₗ (Smith.prism R f g n ∘ₗ
          OrderedSimplicialChain.map R (K.smulSimplicialMap h) n) ∘ₗ RelChain.incl R n := by
        rw [RelChain.prism_comp_proj]; simp only [LinearMap.comp_assoc]
    _ = (RelChain.proj R L' (n + 1) ∘ₗ
          OrderedSimplicialChain.map R (K'.smulSimplicialMap (φ h)) (n + 1)) ∘ₗ
          Smith.prism R f g n ∘ₗ RelChain.incl R n := by
        rw [prism_comp_map_smul hmono hfe hge hfg]; simp only [LinearMap.comp_assoc]
    _ = RelChain.map R (K'.smulSimplicialMap (φ h)) (smulSimplicialMap_mapsTo (φ h)) (n + 1) ∘ₗ
          RelChain.prism R f g hfgL n := by
        rw [← RelChain.map_comp_proj (L := L') (L' := L') (K'.smulSimplicialMap (φ h))
          (smulSimplicialMap_mapsTo (φ h))]
        simp only [RelChain.prism, LinearMap.comp_assoc]

variable {p : ℕ}

include hmono hfe hge hfg in
/-- The prism operator commutes with `τ = 1 − g`. -/
theorem RelChain.prism_comp_tauChain (h : G) (n : ℕ) :
    RelChain.prism (ZMod p) f g hfgL n ∘ₗ tauChain (K := K) (L := L) p h n =
      tauChain (K := K') (L := L') p (φ h) (n + 1) ∘ₗ RelChain.prism (ZMod p) f g hfgL n := by
  rw [tauChain, tauChain, LinearMap.comp_sub, LinearMap.sub_comp,
    RelChain.prism_comp_chainRep hmono hfe hge hfg]
  rfl

include hmono hfe hge hfg in
/-- The prism operator commutes with the powers of `τ`. -/
theorem RelChain.prism_comp_tauChain_pow (h : G) (n i : ℕ) :
    RelChain.prism (ZMod p) f g hfgL n ∘ₗ (tauChain (K := K) (L := L) p h n ^ i) =
      (tauChain (K := K') (L := L') p (φ h) (n + 1) ^ i) ∘ₗ
        RelChain.prism (ZMod p) f g hfgL n := by
  induction i with
  | zero => simp [Module.End.one_eq_id]
  | succ i ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc,
      RelChain.prism_comp_tauChain hmono hfe hge hfg, LinearMap.comp_assoc]

include hmono hfe hge hfg in
/-- The prism operator sends `ρ`-chains to `ρ`-chains. -/
theorem RelChain.prism_mem_smithChains {h : G} {i n : ℕ} {x : RelChain K L (ZMod p) n}
    (hx : x ∈ smithChains (K := K) (L := L) p h i n) :
    RelChain.prism (ZMod p) f g hfgL n x ∈
      smithChains (K := K') (L := L') p (φ h) i (n + 1) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨RelChain.prism (ZMod p) f g hfgL n y,
    (LinearMap.congr_fun (RelChain.prism_comp_tauChain_pow hmono hfe hge hfg hfgL h n i) y).symm⟩

include hmono hfe hge hfg in
/-- **The prism operator on `ρ`-chains**, `D : ρ C_n(K, L) → ρ C_{n+1}(K', L')` for `ρ = τ^i`. -/
def smithPrism (h : G) (i n : ℕ) :
    smithChains (K := K) (L := L) p h i n →ₗ[ZMod p]
      smithChains (K := K') (L := L') p (φ h) i (n + 1) :=
  (RelChain.prism (ZMod p) f g hfgL n).restrict fun _ hx =>
    RelChain.prism_mem_smithChains hmono hfe hge hfg hfgL hx

include hmono hfg in
/-- **Contiguous equivariant maps induce chain-homotopic maps of `ρ`-chains** (Bredon, p. 126):
the prism operator is a chain homotopy between the chain maps `ρ C(K, L) → ρ C(K', L')` of `g`
and `f`, for `ρ = τ^i`. -/
def smithChainHomotopy (h : G) (i : ℕ) :
    Homotopy (smithChainMap (RelChain.mapsTo_right hfgL) hge h i)
      (smithChainMap (p := p) (RelChain.mapsTo_left hfgL) hfe h i) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _
    (fun n => ModuleCat.ofHom (smithPrism hmono hfe hge hfg hfgL h i n))
    (by
      rw [HomologicalComplex.sub_f_apply, smithChainComplex_d]
      ext x
      exact Subtype.ext
        (LinearMap.congr_fun (RelChain.boundary_comp_prism_zero (ZMod p) hfgL hfg) x.1).symm)
    (fun n => by
      rw [HomologicalComplex.sub_f_apply, smithChainComplex_d, smithChainComplex_d]
      ext x
      exact Subtype.ext ((LinearMap.congr_fun
        (RelChain.boundary_comp_prism_add_prism_comp_boundary (ZMod p) hfgL hfg n) x.1).symm.trans
          (add_comm _ _)))

include hmono hfg in
/-- **Contiguous equivariant maps induce equal maps of Smith special homology** (Bredon,
p. 126): `g_* = f_* : H^ρ_n(K, L; 𝔽_p) → H^ρ_n(K', L'; 𝔽_p)`. -/
theorem smithHomologyMap_eq_of_areContiguous (h : G) (i n : ℕ) :
    homologyMap (smithChainMap (RelChain.mapsTo_right hfgL) hge h i) n =
      homologyMap (smithChainMap (p := p) (RelChain.mapsTo_left hfgL) hfe h i) n :=
  (smithChainHomotopy hmono hfe hge hfg hfgL h i).homologyMap_eq n

include hmono hfg in
/-- **Contiguous equivariant maps induce equal maps of Smith special cohomology** (Bredon,
p. 126): `g^* = f^* : H^n_ρ(K', L'; A) → H^n_ρ(K, L; A)`. -/
theorem smithCohomologyMap_eq_of_areContiguous (h : G) (i : ℕ) (A : ModuleCat.{u} (ZMod p))
    (n : ℕ) :
    cohomologyMap (smithChainMap (RelChain.mapsTo_right hfgL) hge h i) A n =
      cohomologyMap (smithChainMap (p := p) (RelChain.mapsTo_left hfgL) hfe h i) A n :=
  ((smithChainHomotopy hmono hfe hge hfg hfgL h i).linearYonedaFunctorMap (ZMod p) A).homologyMap_eq
    n

end Equivariant

section Fixed

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {G G' : Type*} [Group G] [Group G'] [MulAction G ι] [MulAction G' κ]
  {f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}
  (hfixf : ∀ v : ι, v ∈ MulAction.fixedPoints G ι → f v ∈ MulAction.fixedPoints G' κ)
  (hfixg : ∀ v : ι, v ∈ MulAction.fixedPoints G ι → g v ∈ MulAction.fixedPoints G' κ)

/-- The vertices of `f^G(s) ∪ g^G(s)` are those of `f(s) ∪ g(s)`. -/
theorem map_image_fixedSimplicialMap_union [hdec : DecidableEq (MulAction.fixedPoints G' κ)]
    (s : Finset (MulAction.fixedPoints G ι)) :
    (s.image (fixedSimplicialMap (K := K) (K' := K') hfixf) ∪
        s.image (fixedSimplicialMap (K := K) (K' := K') hfixg)).map
        (Function.Embedding.subtype _) =
      (s.map (Function.Embedding.subtype _)).image f ∪
        (s.map (Function.Embedding.subtype _)).image g := by
  rw [Finset.map_union]
  congr 1 <;>
  · rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    rfl

/-- **The maps of the fixed complexes induced by contiguous maps are contiguous.** -/
theorem areContiguous_fixedSimplicialMap (hfg : PreAbstractSimplicialComplex.AreContiguous f g) :
    letI : DecidableEq (MulAction.fixedPoints G' κ) := LinearOrder.toDecidableEq
    PreAbstractSimplicialComplex.AreContiguous (fixedSimplicialMap (K := K) (K' := K') hfixf)
      (fixedSimplicialMap hfixg) := by
  intro s hs
  have hs' := (mem_fixedComplex_iff K s).mp hs
  refine (mem_fixedComplex_iff K' _).mpr ?_
  rw [map_image_fixedSimplicialMap_union (hdec := LinearOrder.toDecidableEq)]
  exact hfg hs'

/-- The relative contiguity condition passes to the fixed complexes. -/
theorem fixedSimplicialMap_union_mem
    (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') :
    letI : DecidableEq (MulAction.fixedPoints G' κ) := LinearOrder.toDecidableEq
    ∀ ⦃s : Finset (MulAction.fixedPoints G ι)⦄, s ∈ preFixedComplex G L →
      s.image (fixedSimplicialMap (K := K) (K' := K') hfixf) ∪
        s.image (fixedSimplicialMap hfixg) ∈ preFixedComplex G' L' := by
  intro s hs
  have hs' := (PreAbstractSimplicialComplex.mem_restrict_iff_map L _ s).mp hs
  refine (PreAbstractSimplicialComplex.mem_restrict_iff_map L' _ _).mpr ?_
  rw [map_image_fixedSimplicialMap_union (hdec := LinearOrder.toDecidableEq)]
  exact hfgL hs'

variable (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
  (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') (R : Type v) [Ring R]

include hfg in
/-- **Contiguous maps induce chain-homotopic maps of the fixed complexes**:
`C(K^G, L^G) → C(K'^{G'}, L'^{G'})` for maps sending fixed vertices to fixed vertices. -/
def fixedChainHomotopy :
    Homotopy (fixedRelChainComplexMap (RelChain.mapsTo_right hfgL) hfixg R)
      (fixedRelChainComplexMap (RelChain.mapsTo_left hfgL) hfixf R) :=
  relChainHomotopy R (fixedSimplicialMap_union_mem hfixf hfixg hfgL)
    (areContiguous_fixedSimplicialMap hfixf hfixg hfg)

include hfg in
/-- Contiguous maps induce equal maps `H_n(K^G, L^G) → H_n(K'^{G'}, L'^{G'})`. -/
theorem fixedHomologyMap_eq_of_areContiguous (n : ℕ) :
    homologyMap (fixedRelChainComplexMap (RelChain.mapsTo_right hfgL) hfixg R) n =
      homologyMap (fixedRelChainComplexMap (RelChain.mapsTo_left hfgL) hfixf R) n :=
  (fixedChainHomotopy hfixf hfixg hfg hfgL R).homologyMap_eq n

include hfg in
/-- Contiguous maps induce equal maps `H^n(K'^{G'}, L'^{G'}; A) → H^n(K^G, L^G; A)`. -/
theorem fixedCohomologyMap_eq_of_areContiguous {R : Type v} [CommRing R]
    (A : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyMap (fixedRelChainComplexMap (RelChain.mapsTo_right hfgL) hfixg R) A n =
      cohomologyMap (fixedRelChainComplexMap (RelChain.mapsTo_left hfgL) hfixf R) A n :=
  ((fixedChainHomotopy hfixf hfixg hfg hfgL R).linearYonedaFunctorMap R A).homologyMap_eq n

end Fixed

section Quotient

variable {ι κ : Type u} [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
  {G : Type*} [Group G] [MulAction G ι] [MulAction G κ]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [LinearOrder (MulAction.orbitRel.Quotient G κ)]
  {f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex}
  (hfG : ∀ (h : G) (v : ι), f (h • v) = h • f v) (hgG : ∀ (h : G) (v : ι), g (h • v) = h • g v)

/-- The orbits of the vertices of `f(s) ∪ g(s)`. -/
theorem image_quotientSimplicialMap_union (σ : Finset ι) :
    (σ.image (orbitQuotMk G)).image (quotientSimplicialMap (K := K) (K' := K') f hfG) ∪
        (σ.image (orbitQuotMk G)).image (quotientSimplicialMap (K := K) (K' := K') g hgG) =
      (σ.image f ∪ σ.image g).image (orbitQuotMk G) := by
  rw [Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image,
    Finset.image_image]
  rfl

/-- **The maps of the orbit complexes induced by contiguous equivariant maps are contiguous.** -/
theorem areContiguous_quotientSimplicialMap
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) :
    PreAbstractSimplicialComplex.AreContiguous
      (quotientSimplicialMap (K := K) (K' := K') f hfG) (quotientSimplicialMap g hgG) := by
  intro s hs
  obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs
  rw [image_quotientSimplicialMap_union]
  exact mem_quotient_iff_image.mpr ⟨_, hfg hσ, rfl⟩

/-- The relative contiguity condition passes to the orbit complexes. -/
theorem quotientSimplicialMap_union_mem
    (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') :
    ∀ ⦃s : Finset (MulAction.orbitRel.Quotient G ι)⦄, s ∈ preQuotient G L →
      s.image (quotientSimplicialMap (K := K) (K' := K') f hfG) ∪
        s.image (quotientSimplicialMap g hgG) ∈ preQuotient G L' := by
  rintro s ⟨σ, hσ, hσs⟩
  have hs : s = σ.image (orbitQuotMk G) := by
    apply Finset.coe_injective
    rw [← hσs, Finset.coe_image]
  subst hs
  refine ⟨σ.image f ∪ σ.image g, hfgL hσ, ?_⟩
  rw [image_quotientSimplicialMap_union, Finset.coe_image]

variable (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
  (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L') (R : Type v) [Ring R]

include hfg in
/-- **Contiguous equivariant maps induce chain-homotopic maps of the orbit complexes**:
`C(K/G, L/G) → C(K'/G, L'/G)`, for any linear orders of the orbits. -/
def quotientChainHomotopy :
    Homotopy (relChainComplexMap R (quotientSimplicialMap g hgG)
        (quotientSimplicialMap_mapsTo g hgG (RelChain.mapsTo_right hfgL)))
      (relChainComplexMap R (quotientSimplicialMap f hfG)
        (quotientSimplicialMap_mapsTo f hfG (RelChain.mapsTo_left hfgL))) :=
  relChainHomotopy R (quotientSimplicialMap_union_mem hfG hgG hfgL)
    (areContiguous_quotientSimplicialMap hfG hgG hfg)

include hfg in
/-- Contiguous equivariant maps induce equal maps `H_n(K/G, L/G) → H_n(K'/G, L'/G)`. -/
theorem quotientHomologyMap_eq_of_areContiguous (n : ℕ) :
    homologyMap (relChainComplexMap R (quotientSimplicialMap g hgG)
        (quotientSimplicialMap_mapsTo g hgG (RelChain.mapsTo_right hfgL))) n =
      homologyMap (relChainComplexMap R (quotientSimplicialMap f hfG)
        (quotientSimplicialMap_mapsTo f hfG (RelChain.mapsTo_left hfgL))) n :=
  (quotientChainHomotopy hfG hgG hfg hfgL R).homologyMap_eq n

include hfg in
/-- Contiguous equivariant maps induce equal maps `H^n(K'/G, L'/G; A) → H^n(K/G, L/G; A)`. -/
theorem quotientCohomologyMap_eq_of_areContiguous {R : Type v} [CommRing R]
    (A : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyMap (relChainComplexMap R (quotientSimplicialMap g hgG)
        (quotientSimplicialMap_mapsTo g hgG (RelChain.mapsTo_right hfgL))) A n =
      cohomologyMap (relChainComplexMap R (quotientSimplicialMap f hfG)
        (quotientSimplicialMap_mapsTo f hfG (RelChain.mapsTo_left hfgL))) A n :=
  ((quotientChainHomotopy hfG hgG hfg hfgL R).linearYonedaFunctorMap R A).homologyMap_eq n

end Quotient

end TopComb.Smith
