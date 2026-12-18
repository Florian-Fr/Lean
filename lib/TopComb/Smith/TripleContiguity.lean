module

public import TopComb.Smith.TripleSequence
public import TopComb.Smith.Contiguity

@[expose] public section

/-!
# Contiguity and functoriality for triples of pre-complexes

For a simplicial complex `K` and pre-complexes `L ≤ L'`, `C(L', L)` is the chain complex of the
chains of `(K, L)` on the cells of `L'` (`Smith.tripleChainComplex`). This file adds:

* `Smith.tripleChainMap_comp`, `Smith.tripleChainMap_id`, `Smith.tripleChainMap_comp_eq`: the
  chain maps `C(L', L) → C(L₂', L₂)` of simplicial maps are functorial
  (`Smith.relChainComplexMap_comp_eq` for `C(K, L)`).
* `Smith.tripleChainHomotopy`: contiguous maps `f, g : K → K₂` with `f(s) ∪ g(s)` spanning a face
  of `L₂` for every face `s` of `L` and a face of `L₂'` for every face `s` of `L'` induce chain
  homotopic maps `C(L', L) → C(L₂', L₂)`: the prism operator (Bredon, *Introduction to Compact
  Transformation Groups*, p. 126) restricted to `C(L', L)`.
* `Smith.tripleCohomologyMap_eq_of_areContiguous`: such maps induce equal maps in cohomology.
* `Smith.tripleTopIso`: if every face of `K` lies in `L'`, the inclusion `C(L', L) → C(K, L)`
  is an isomorphism.
-/

noncomputable section

open Finsupp CategoryTheory AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u v

section Square

variable {R : Type v} [CommRing R] {W X Y Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- A commutative square of chain maps gives a commutative square in cohomology. -/
theorem cohomologyMap_comm {f : W ⟶ X} {g : X ⟶ Z} {h : W ⟶ Y} {k : Y ⟶ Z}
    (H : f ≫ g = h ≫ k) (A : ModuleCat.{u} R) (n : ℕ) :
    cohomologyMap g A n ≫ cohomologyMap f A n = cohomologyMap k A n ≫ cohomologyMap h A n := by
  rw [← cohomologyMap_comp, ← cohomologyMap_comp, H]

end Square

section Functoriality

variable {ι κ τ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
  {K : AbstractSimplicialComplex ι} {L L' : PreAbstractSimplicialComplex ι}
  {K₂ : AbstractSimplicialComplex κ} {L₂ L₂' : PreAbstractSimplicialComplex κ}
  {K₃ : AbstractSimplicialComplex τ} {L₃ L₃' : PreAbstractSimplicialComplex τ}
  (R : Type v) [Ring R] (hLL' : L ≤ L') (hLL₂ : L₂ ≤ L₂') (hLL₃ : L₃ ≤ L₃')

/-- The components of the chain map `C(L', L) → C(L₂', L₂)` of a simplicial map. -/
theorem tripleChainMap_f
    {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K₂.toPreAbstractSimplicialComplex}
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
    (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂') (n : ℕ) :
    (tripleChainMap R hf hf' hLL' hLL₂).f n = ModuleCat.ofHom ((RelChain.map R f hf n).restrict
      fun _ hx => map_mem_tripleChains R hf hf' hLL₂ hx) :=
  rfl

/-- **Functoriality of the triple chain maps**: `(g f)_* = g_* f_*` on `C(L', L)`. -/
theorem tripleChainMap_comp
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K₂.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
    (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂')
    (g : PreAbstractSimplicialComplex.SimplicialMap K₂.toPreAbstractSimplicialComplex
      K₃.toPreAbstractSimplicialComplex)
    (hg : ∀ ⦃s : Finset κ⦄, s ∈ L₂ → s.image g ∈ L₃)
    (hg' : ∀ ⦃s : Finset κ⦄, s ∈ L₂' → s.image g ∈ L₃')
    (hgf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image (g.comp f) ∈ L₃)
    (hgf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image (g.comp f) ∈ L₃') :
    tripleChainMap R hgf hgf' hLL' hLL₃ =
      tripleChainMap R hf hf' hLL' hLL₂ ≫ tripleChainMap R hg hg' hLL₂ hLL₃ := by
  ext n x : 3
  refine Subtype.ext ?_
  rw [HomologicalComplex.comp_f, tripleChainMap_f, tripleChainMap_f, tripleChainMap_f]
  exact LinearMap.congr_fun (RelChain.map_comp f hf g hg hgf) x.1

/-- **The identity induces the identity** on `C(L', L)`. -/
theorem tripleChainMap_id
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex) (hfid : ∀ v, f v = v)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L)
    (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L') :
    tripleChainMap R hf hf' hLL' hLL' = 𝟙 _ := by
  obtain rfl : f = PreAbstractSimplicialComplex.SimplicialMap.id _ := DFunLike.ext _ _ fun v =>
    (hfid v).trans (PreAbstractSimplicialComplex.SimplicialMap.id_apply v).symm
  ext n x : 3
  refine Subtype.ext ?_
  rw [tripleChainMap_f]
  exact LinearMap.congr_fun (RelChain.map_id hf) x.1

/-- **Composites of triple chain maps**: `g_* f_* = h_*` on `C(L', L)` when `g ∘ f = h` on the
vertices. -/
theorem tripleChainMap_comp_eq
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K₂.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
    (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂')
    (g : PreAbstractSimplicialComplex.SimplicialMap K₂.toPreAbstractSimplicialComplex
      K₃.toPreAbstractSimplicialComplex)
    (hg : ∀ ⦃s : Finset κ⦄, s ∈ L₂ → s.image g ∈ L₃)
    (hg' : ∀ ⦃s : Finset κ⦄, s ∈ L₂' → s.image g ∈ L₃')
    (h : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K₃.toPreAbstractSimplicialComplex)
    (hh : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image h ∈ L₃)
    (hh' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image h ∈ L₃') (hgf : ∀ v, g (f v) = h v) :
    tripleChainMap R hf hf' hLL' hLL₂ ≫ tripleChainMap R hg hg' hLL₂ hLL₃ =
      tripleChainMap R hh hh' hLL' hLL₃ := by
  obtain rfl : h = g.comp f := DFunLike.ext _ _ fun v =>
    (hgf v).symm.trans (PreAbstractSimplicialComplex.SimplicialMap.comp_apply g f v).symm
  exact (tripleChainMap_comp R hLL' hLL₂ hLL₃ f hf hf' g hg hg' hh hh').symm

/-- **Composites of relative chain maps**: `g_* f_* = h_*` on `C(K, L)` when `g ∘ f = h` on the
vertices. -/
theorem relChainComplexMap_comp_eq
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K₂.toPreAbstractSimplicialComplex)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
    (g : PreAbstractSimplicialComplex.SimplicialMap K₂.toPreAbstractSimplicialComplex
      K₃.toPreAbstractSimplicialComplex)
    (hg : ∀ ⦃s : Finset κ⦄, s ∈ L₂ → s.image g ∈ L₃)
    (h : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K₃.toPreAbstractSimplicialComplex)
    (hh : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image h ∈ L₃) (hgf : ∀ v, g (f v) = h v) :
    relChainComplexMap R f hf ≫ relChainComplexMap R g hg = relChainComplexMap R h hh := by
  obtain rfl : h = g.comp f := DFunLike.ext _ _ fun v =>
    (hgf v).symm.trans (PreAbstractSimplicialComplex.SimplicialMap.comp_apply g f v).symm
  exact (relChainComplexMap_comp R f hf g hg hh).symm

end Functoriality

section Contiguity

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L L' : PreAbstractSimplicialComplex ι}
  {K₂ : AbstractSimplicialComplex κ} {L₂ L₂' : PreAbstractSimplicialComplex κ}
  (R : Type v) [Ring R] (hLL' : L ≤ L') (hLL₂ : L₂ ≤ L₂')
  {f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K₂.toPreAbstractSimplicialComplex}
  (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L₂)
  (hfgL' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∪ s.image g ∈ L₂')

include hLL₂ in
/-- The relative prism operators commute with the projections to the larger pre-complexes. -/
theorem RelChain.prism_comp_proj_incl (n : ℕ) :
    (RelChain.proj R L₂' (n + 1) ∘ₗ RelChain.incl R (n + 1)) ∘ₗ
        RelChain.prism R f g hfgL n =
      RelChain.prism R f g hfgL' n ∘ₗ (RelChain.proj R L' n ∘ₗ RelChain.incl R n) := by
  have h := RelChain.comp_incl_proj (K := K₂) (L := L₂) (n := n + 1) (RelChain.proj R L₂' (n + 1))
    fun c hc r => RelChain.proj_single_of_mem (hLL₂ hc) r
  calc (RelChain.proj R L₂' (n + 1) ∘ₗ RelChain.incl R (n + 1)) ∘ₗ RelChain.prism R f g hfgL n
      = (RelChain.proj R L₂' (n + 1) ∘ₗ RelChain.incl R (n + 1) ∘ₗ
          RelChain.proj R L₂ (n + 1)) ∘ₗ Smith.prism R f g n ∘ₗ RelChain.incl R n := by
        simp only [RelChain.prism, LinearMap.comp_assoc]
    _ = (RelChain.prism R f g hfgL' n ∘ₗ RelChain.proj R L' n) ∘ₗ RelChain.incl R n := by
        rw [h, RelChain.prism_comp_proj, LinearMap.comp_assoc]
    _ = _ := LinearMap.comp_assoc _ _ _

include hLL₂ hfgL' in
/-- The prism operator sends chains on the cells of `L'` to chains on the cells of `L₂'`. -/
theorem prism_mem_tripleChains {n : ℕ} {x : RelChain K L R n} (hx : x ∈ tripleChains R L' n) :
    RelChain.prism R f g hfgL n x ∈ tripleChains R L₂' (n + 1) := by
  rw [mem_tripleChains_iff] at hx ⊢
  have h := LinearMap.congr_fun (RelChain.prism_comp_proj_incl R hLL₂ hfgL hfgL' n) x
  simp only [LinearMap.comp_apply] at h
  rw [h, hx, map_zero]

/-- **Contiguous maps are chain homotopic on triples**: the prism operator restricted to
`C(L', L)` is a chain homotopy between the maps `C(L', L) → C(L₂', L₂)` of `g` and `f`. -/
def tripleChainHomotopy (hfg : PreAbstractSimplicialComplex.AreContiguous f g) :
    Homotopy
      (tripleChainMap R (RelChain.mapsTo_right hfgL) (RelChain.mapsTo_right hfgL') hLL' hLL₂)
      (tripleChainMap R (RelChain.mapsTo_left hfgL) (RelChain.mapsTo_left hfgL') hLL' hLL₂) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _
    (fun n => ModuleCat.ofHom ((RelChain.prism R f g hfgL n).restrict
      fun _ hx => prism_mem_tripleChains R hLL₂ hfgL hfgL' hx))
    (by
      rw [HomologicalComplex.sub_f_apply, tripleChainComplex_d]
      ext x
      refine Subtype.ext ?_
      change RelChain.map R g (RelChain.mapsTo_right hfgL) 0 x.1 -
          RelChain.map R f (RelChain.mapsTo_left hfgL) 0 x.1 =
        RelChain.boundary R 0 (RelChain.prism R f g hfgL 0 x.1)
      exact (LinearMap.congr_fun (RelChain.boundary_comp_prism_zero R hfgL hfg) x.1).symm)
    (fun n => by
      rw [HomologicalComplex.sub_f_apply, tripleChainComplex_d, tripleChainComplex_d]
      ext x
      refine Subtype.ext ?_
      change RelChain.map R g (RelChain.mapsTo_right hfgL) (n + 1) x.1 -
          RelChain.map R f (RelChain.mapsTo_left hfgL) (n + 1) x.1 =
        RelChain.prism R f g hfgL n (RelChain.boundary R n x.1) +
          RelChain.boundary R (n + 1) (RelChain.prism R f g hfgL (n + 1) x.1)
      exact (LinearMap.congr_fun
        (RelChain.boundary_comp_prism_add_prism_comp_boundary R hfgL hfg n) x.1).symm.trans
          (add_comm _ _))

/-- **Contiguous maps induce equal maps on the cohomology of triples** (Bredon, p. 126):
`g^* = f^* : Hⁿ(C(L₂', L₂); A) → Hⁿ(C(L', L); A)`. -/
theorem tripleCohomologyMap_eq_of_areContiguous {R : Type v} [CommRing R]
    (hfgL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∪ s.image g ∈ L₂)
    (hfgL' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∪ s.image g ∈ L₂')
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) (A : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyMap
        (tripleChainMap R (RelChain.mapsTo_right hfgL) (RelChain.mapsTo_right hfgL') hLL' hLL₂)
        A n =
      cohomologyMap
        (tripleChainMap R (RelChain.mapsTo_left hfgL) (RelChain.mapsTo_left hfgL') hLL' hLL₂)
        A n :=
  ((tripleChainHomotopy R hLL' hLL₂ hfgL hfgL' hfg).linearYonedaFunctorMap R A).homologyMap_eq n

end Contiguity

section Top

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L L' : PreAbstractSimplicialComplex ι} (R : Type v) [Ring R] (hLL' : L ≤ L')

omit [LinearOrder ι] in
/-- If every face of `K` lies in `L'`, every chain of `(K, L)` lies on the cells of `L'`. -/
theorem mem_tripleChains_of_forall_mem (hK : ∀ s ∈ K, s ∈ L') {n : ℕ} (x : RelChain K L R n) :
    x ∈ tripleChains R L' n :=
  (Finsupp.mem_supported R x).mpr fun c _ => hK _ c.cell.1.2

/-- If every face of `K` lies in `L'`, the inclusion `C_n(L', L) → C_n(K, L)` is bijective. -/
theorem isIso_tripleInclusion_f (hK : ∀ s ∈ K, s ∈ L') (n : ℕ) :
    IsIso ((tripleInclusion (K := K) R hLL').f n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨Subtype.val_injective, fun x => ⟨⟨x, mem_tripleChains_of_forall_mem R hK x⟩, rfl⟩⟩

/-- **`C(K, L) = C(L', L)` when `L'` has all the faces of `K`**: the inclusion is an
isomorphism of chain complexes. -/
def tripleTopIso (hK : ∀ s ∈ K, s ∈ L') : tripleChainComplex K R hLL' ≅ relChainComplex K L R :=
  haveI := isIso_tripleInclusion_f R hLL' hK
  haveI := HomologicalComplex.Hom.isIso_of_components (tripleInclusion (K := K) R hLL')
  asIso (tripleInclusion (K := K) R hLL')

@[simp]
theorem tripleTopIso_hom (hK : ∀ s ∈ K, s ∈ L') :
    (tripleTopIso R hLL' hK).hom = tripleInclusion R hLL' :=
  rfl

end Top

end TopComb.Smith
