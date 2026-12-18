module

public import TopComb.Cech.Cohomology
public import TopComb.Cech.SmithTau
public import TopComb.Smith.QuotientVanishing
public import TopComb.Smith.TripleContiguity

@[expose] public section

/-!
# Restrictions of simplicial pairs and eventual vanishing over coverings

Tools for the inductive step of Theorem III.7.13 (Bredon, *Introduction to Compact
Transformation Groups*, p. 146): the proof of Theorem III.5.5 (p. 132) for `p`-groups uses
unions of fixed point sets whose pairwise intersections are a single fixed point set.

Simplicial part, for a complex `K`, a pre-complex `L` and a set `S` of vertices:

* `Smith.restrictMap`: the simplicial map `K|S → K'|S'` of a simplicial map with `f(S) ⊆ S'`.
* `Smith.restrictTripleMap`: the chains of `(K|S, L|S)` are the chains of `(K, L)` on the cells
  of `L ∪ K|S` (an isomorphism of chain complexes, `Smith.isIso_restrictTripleMap`); this is the
  excision isomorphism `H(L ∪ K|S, L) ≅ H(K|S, L|S)`.
* `Smith.restrictProjChainMap`, `Smith.sum_restrictProjChainMap_comp`: if every cell of `K` not
  in `L` lies in one of finitely many full subcomplexes `K|W j`, and two of them meet only in
  faces of `L`, then `C(K, L)` is the direct sum of the `C(K|W j, L|W j)`; so a class of
  `H(K, L)` vanishing on every `K|W j` vanishes (`Smith.eq_zero_of_forall_restrict`).

Eventual vanishing: `Cech.NerveSystem Q Y` is a family of simplicial pairs over the `Q`-coverings
of `Y`, with simplicial maps along the equivariant refinement projections, functorial on the
vertices; `Cech.NerveSystem.ProZero S M n` says that every class of `Hⁿ` of a member is killed by
some equivariant refinement projection. It passes through the sequence of the triple
`(K, L ∪ K|W, L)` with the excision isomorphism (`Cech.NerveSystem.ProZero.of_sup`,
`Cech.NerveSystem.ProZero.sup_zero`, `Cech.NerveSystem.ProZero.sup_succ`), through the direct sum
decomposition (`Cech.NerveSystem.ProZero.of_restrict`), and along restrictions of restrictions
(`Cech.NerveSystem.ProZero.restrict_restrict`, `Cech.NerveSystem.ProZero.sup_restrict`). Together:
if every face lies in one of finitely many stable vertex sets `W j`, all containing a stable set
`W₀` that contains the intersection of any two, eventual vanishing of the pieces `(K|W j, L|W j)`
and `(K|W₀, L|W₀)` in degrees `≤ N` gives that of `(K, L)`
(`Cech.NerveSystem.proZero_of_iUnion`).
-/

noncomputable section

open Finset Finsupp CategoryTheory AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

attribute [local instance 1100] LinearOrder.toDecidableEq

section RestrictMap

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex)
  {S : Set ι} {S' : Set κ} (hS : ∀ v ∈ S, f v ∈ S')

/-- **The restriction of a simplicial map** `K|S → K'|S'`, for a simplicial map `f` with
`f(S) ⊆ S'`. -/
def restrictMap :
    PreAbstractSimplicialComplex.SimplicialMap (K.restrict S).toPreAbstractSimplicialComplex
      (K'.restrict S').toPreAbstractSimplicialComplex where
  toFun v := ⟨f v.1, hS v.1 v.2⟩
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff_image] at hs ⊢
    have he : (s.image fun v : S => (⟨f v.1, hS v.1 v.2⟩ : S')).image Subtype.val =
        (s.image Subtype.val).image f := by
      rw [Finset.image_image, Finset.image_image]
      rfl
    rw [he]
    exact f.map_face hs

@[simp]
theorem restrictMap_apply_coe (v : S) : (restrictMap f hS v : κ) = f v :=
  rfl

/-- The restriction sends `L|S` into `L'|S'` when `f` sends `L` into `L'`. -/
theorem restrictMap_mapsTo {L : PreAbstractSimplicialComplex ι}
    {L' : PreAbstractSimplicialComplex κ} (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L') :
    ∀ ⦃s : Finset S⦄, s ∈ L.restrict S → s.image (restrictMap f hS) ∈ L'.restrict S' := by
  intro s hs
  rw [PreAbstractSimplicialComplex.mem_restrict_iff] at hs ⊢
  have he : (s.image (restrictMap f hS)).image Subtype.val = (s.image Subtype.val).image f := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  rw [he]
  exact hf hs

end RestrictMap

section MapCongr

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
  {L' : PreAbstractSimplicialComplex κ} {R : Type v} [Ring R] {n : ℕ}

/-- Simplicial maps that agree on the vertices induce the same chain maps. -/
theorem RelChain.map_eq_of_forall_eq
    (f g : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hfg : ∀ v, f v = g v)
    (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (hg : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image g ∈ L') :
    RelChain.map R f hf n = RelChain.map R g hg n := by
  obtain rfl : f = g := DFunLike.ext _ _ hfg
  rfl

end MapCongr

section Excision

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι) (S : Set ι) (R : Type v) [Ring R] {n : ℕ}

omit [LinearOrder ι] in
/-- `L ≤ L ∪ K|S`. -/
theorem le_sup_restrictSubcomplex : L ≤ L ⊔ restrictSubcomplex K S :=
  le_sup_left

variable {K L S R}

/-- The chains of `(K|S, L|S)` lie on the cells of `L ∪ K|S`. -/
theorem restrictChainMap_mem_tripleChains (x : RelChain (K.restrict S) (L.restrict S) R n) :
    restrictChainMap S R n x ∈ tripleChains (K := K) (L := L) R (L ⊔ restrictSubcomplex K S) n := by
  rw [tripleChains, Finsupp.mem_supported]
  intro c hc
  exact Or.inr ⟨c.cell.1.2, suppIn_restrictChainMap S x c hc⟩

omit [LinearOrder ι] in
/-- The chains of `(K, L)` on the cells of `L ∪ K|S` are supported in `S`. -/
theorem suppIn_of_mem_tripleChains {y : RelChain K L R n}
    (hy : y ∈ tripleChains (K := K) (L := L) R (L ⊔ restrictSubcomplex K S) n) : SuppIn S y := by
  intro c hc
  rcases (Finsupp.mem_supported _ _).mp hy hc with h | h
  · exact absurd h c.notMem
  · exact h.2

variable (K L S R)

/-- **Excision for full subcomplexes**: the chain map `C(K|S, L|S) → C(L ∪ K|S, L)`. -/
def restrictTripleMap :
    relChainComplex (K.restrict S) (L.restrict S) R ⟶
      tripleChainComplex K R (le_sup_restrictSubcomplex K L S) :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom ((restrictChainMap S R n).codRestrict _
      restrictChainMap_mem_tripleChains))
    fun n => by
      rw [tripleChainComplex_d, relChainComplex_d]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => Subtype.ext ?_
      exact boundary_restrictChainMap S x

/-- The excision map followed by the inclusion into `C(K, L)` is the map of the inclusion
`K|S → K`. -/
theorem restrictTripleMap_comp_tripleInclusion :
    restrictTripleMap K L S R ≫ tripleInclusion R (le_sup_restrictSubcomplex K L S) =
      relChainComplexMap R (restrictIncl K S) (restrictIncl_mapsTo S) := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change restrictChainMap S R n x = RelChain.map R (restrictIncl K S) (restrictIncl_mapsTo S) n x
  rfl

/-- **The excision map is an isomorphism**: the cells of `(K, L)` in `K|S` are the cells of
`(K|S, L|S)`. -/
instance isIso_restrictTripleMap : IsIso (restrictTripleMap K L S R) := by
  have : ∀ n, IsIso ((restrictTripleMap K L S R).f n) := fun n => by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y h => ?_, fun y => ?_⟩
    · exact restrictChainMap_injective S (congrArg Subtype.val h)
    · obtain ⟨x, hx⟩ := exists_restrictChainMap_eq S (suppIn_of_mem_tripleChains y.2)
      exact ⟨x, Subtype.ext hx⟩
  exact HomologicalComplex.Hom.isIso_of_components _


variable {K L S R}

variable {κ : Type u} [LinearOrder κ] {K₂ : AbstractSimplicialComplex κ}
  {L₂ : PreAbstractSimplicialComplex κ} {S₂ : Set κ}
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K₂.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
  (hS : ∀ v ∈ S, f v ∈ S₂)

omit [LinearOrder ι] in
include hf hS in
/-- `f` sends `L ∪ K|S` into `L₂ ∪ K₂|S₂`. -/
theorem sup_restrictSubcomplex_mapsTo :
    ∀ ⦃s : Finset ι⦄, s ∈ L ⊔ restrictSubcomplex K S →
      s.image f ∈ L₂ ⊔ restrictSubcomplex K₂ S₂ := by
  rintro s (hs | ⟨hsK, hsS⟩)
  · exact Or.inl (hf hs)
  · refine Or.inr ⟨f.map_face hsK, ?_⟩
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hS v (hsS hv)

/-- **Naturality of the excision map.** -/
theorem restrictTripleMap_naturality :
    restrictTripleMap K L S R ≫ tripleChainMap R hf (sup_restrictSubcomplex_mapsTo f hf hS)
        (le_sup_restrictSubcomplex K L S) (le_sup_restrictSubcomplex K₂ L₂ S₂) =
      relChainComplexMap R (restrictMap f hS) (restrictMap_mapsTo f hS hf) ≫
        restrictTripleMap K₂ L₂ S₂ R := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (x : RelChain (K.restrict S) (L.restrict S) R n) => Subtype.ext ?_
  change RelChain.map R f hf n (RelChain.map R (restrictIncl K S) (restrictIncl_mapsTo S) n x) =
    RelChain.map R (restrictIncl K₂ S₂) (restrictIncl_mapsTo S₂) n
      (RelChain.map R (restrictMap f hS) (restrictMap_mapsTo f hS hf) n x)
  exact LinearMap.congr_fun ((RelChain.map_comp (R := R) (n := n) (restrictIncl K S)
    (restrictIncl_mapsTo S) f hf fun s hs => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
      exact hf ((restrictIncl_mapsTo S) hs)).symm.trans
      ((RelChain.map_eq_of_forall_eq (f.comp (restrictIncl K S))
        ((restrictIncl K₂ S₂).comp (restrictMap f hS)) (fun v => by
          rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
            PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
          rfl) _ _).trans
        (RelChain.map_comp (R := R) (n := n) (restrictMap f hS) (restrictMap_mapsTo f hS hf)
          (restrictIncl K₂ S₂) (restrictIncl_mapsTo S₂) fun s hs => by
            rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
            exact restrictIncl_mapsTo S₂ (restrictMap_mapsTo f hS hf hs)))) x

end Excision

section Decomposition

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {R : Type v} [Ring R] {n : ℕ}

variable (R) in
/-- **The restriction of chains** `C_n(K, L) → C_n(K|S, L|S)`: the part on the cells with
vertices in `S`. -/
def restrictProj (S : Set ι) (n : ℕ) :
    RelChain K L R n →ₗ[R] RelChain (K.restrict S) (L.restrict S) R n :=
  Finsupp.lcomapDomain (restrictRelCell S) (restrictRelCell_injective S)

theorem restrictProj_restrictChainMap (S : Set ι)
    (x : RelChain (K.restrict S) (L.restrict S) R n) :
    restrictProj R S n (restrictChainMap S R n x) = x := by
  ext c
  change (restrictChainMap S R n x) (restrictRelCell S c) = x c
  rw [restrictChainMap_apply]
  exact Finsupp.mapDomain_apply_of_injective (restrictRelCell_injective S) x c

theorem restrictChainMap_restrictProj {S : Set ι} {y : RelChain K L R n} (hy : SuppIn S y) :
    restrictChainMap S R n (restrictProj R S n y) = y := by
  rw [restrictChainMap_apply]
  exact Finsupp.mapDomain_comapDomain _ (restrictRelCell_injective S) y
    fun d hd => mem_range_restrictRelCell S (hy d hd)

/-- The restriction to `S` of a chain with no cell inside `S` vanishes. -/
theorem restrictProj_eq_zero {S : Set ι} {y : RelChain K L R n}
    (hy : ∀ c ∈ y.support, ¬ (↑c.cell.1.1 : Set ι) ⊆ S) : restrictProj R S n y = 0 := by
  ext c
  change y (restrictRelCell S c) = 0
  by_contra hne
  refine hy _ (Finsupp.mem_support_iff.mpr hne) ?_
  rw [restrictRelCell_val, Finset.coe_image]
  rintro _ ⟨w, -, rfl⟩
  exact w.2

variable {J : Type*} {W : J → Set ι}
  (hW : ∀ s ∈ K, s ∉ L → ∃ j, (↑s : Set ι) ⊆ W j)
  (hWW : ∀ j j', j ≠ j' → ∀ s ∈ K, (↑s : Set ι) ⊆ W j → (↑s : Set ι) ⊆ W j' → s ∈ L)

include hW hWW in
/-- The restriction to `W j` commutes with the boundary. -/
theorem boundary_restrictProj (j : J) (x : RelChain K L R (n + 1)) :
    RelChain.boundary R n (restrictProj R (W j) (n + 1) x) =
      restrictProj R (W j) n (RelChain.boundary R n x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single c r =>
    by_cases hc : (↑c.cell.1.1 : Set ι) ⊆ W j
    · obtain ⟨c', rfl⟩ := mem_range_restrictRelCell (W j) hc
      have he : single (restrictRelCell (W j) c') r = restrictChainMap (W j) R (n + 1)
          (single c' r) := by
        rw [restrictChainMap_apply, Finsupp.mapDomain_single]
      rw [he, restrictProj_restrictChainMap, boundary_restrictChainMap,
        restrictProj_restrictChainMap]
    · obtain ⟨j', hj'⟩ := hW _ c.cell.1.2 c.notMem
      have hjj : j ≠ j' := fun h => hc (h ▸ hj')
      have h1 : restrictProj R (W j) (n + 1) (single c r) = 0 :=
        restrictProj_eq_zero fun d hd => by
          rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hd
          split_ifs at hd with hcd
          · exact hcd ▸ hc
          · exact absurd rfl hd
      have hsupp : SuppIn (W j') (single c r : RelChain K L R (n + 1)) := fun d hd => by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hd)]
        exact hj'
      rw [h1, map_zero]
      refine (restrictProj_eq_zero fun d hd hdj => d.notMem ?_).symm
      exact hWW j j' hjj _ d.cell.1.2 hdj (hsupp.boundary d hd)

include hW hWW in
/-- Every chain of `(K, L)` is the sum of its parts on the `K|W j`. -/
theorem sum_restrictChainMap_restrictProj [Fintype J] (x : RelChain K L R n) :
    ∑ j, restrictChainMap (W j) R n (restrictProj R (W j) n x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | single c r =>
    obtain ⟨j₀, hj₀⟩ := hW _ c.cell.1.2 c.notMem
    have hS : SuppIn (W j₀) (single c r : RelChain K L R n) := fun d hd => by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hd)]
      exact hj₀
    rw [Finset.sum_eq_single j₀]
    · exact restrictChainMap_restrictProj hS
    · intro j _ hj
      rw [restrictProj_eq_zero, map_zero]
      intro d hd hdj
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hd)] at hdj
      exact c.notMem (hWW j j₀ hj _ c.cell.1.2 hdj hj₀)
    · intro h
      exact absurd (Finset.mem_univ j₀) h

variable (W) in
/-- **The restriction to `W j` as a chain map** `C(K, L) → C(K|W j, L|W j)`. -/
def restrictProjChainMap (j : J) :
    relChainComplex K L R ⟶ relChainComplex (K.restrict (W j)) (L.restrict (W j)) R :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (restrictProj R (W j) n)) fun n => by
    rw [relChainComplex_d, relChainComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => boundary_restrictProj hW hWW j x

include hW hWW in
/-- **`C(K, L)` is the direct sum of the `C(K|W j, L|W j)`**: the sum over `j` of the restriction
to `W j` followed by the inclusion is the identity. -/
theorem sum_restrictProjChainMap_comp [Fintype J] :
    ∑ j, restrictProjChainMap W hW hWW j ≫
        relChainComplexMap R (restrictIncl K (W j)) (restrictIncl_mapsTo (W j)) = 𝟙 _ := by
  classical
  ext n : 1
  rw [show (∑ j, restrictProjChainMap W hW hWW j ≫ relChainComplexMap R (restrictIncl K (W j))
      (restrictIncl_mapsTo (W j))).f n = ∑ j, (restrictProjChainMap W hW hWW j ≫
        relChainComplexMap R (restrictIncl K (W j)) (restrictIncl_mapsTo (W j))).f n from
    Functor.map_sum (HomologicalComplex.eval _ _ n) _ _]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  exact sum_restrictChainMap_restrictProj hW hWW x

include hW hWW in
/-- **A class of `H(K, L)` vanishing on every `K|W j` vanishes.** -/
theorem eq_zero_of_forall_restrict {R : Type v} [CommRing R] [Fintype J]
    (M : ModuleCat.{max u v} R) (x : relCohomology K L R M n)
    (h : ∀ j, (cohomologyMap (relChainComplexMap R (restrictIncl K (W j))
      (restrictIncl_mapsTo (W j))) M n).hom x = 0) : x = 0 := by
  have h1 : cohomologyMap (∑ j, restrictProjChainMap W hW hWW j ≫ relChainComplexMap R
      (restrictIncl K (W j)) (restrictIncl_mapsTo (W j))) M n = 𝟙 _ := by
    rw [sum_restrictProjChainMap_comp hW hWW, cohomologyMap_id]
  rw [cohomologyMap_sum] at h1
  have h2 := congrArg (fun φ => φ.hom x) h1
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, cohomologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply, h, map_zero,
    Finset.sum_const_zero] at h2
  exact h2.symm

end Decomposition

section Square

variable {ι₁ ι₂ ι₃ ι₄ : Type u} [LinearOrder ι₁] [LinearOrder ι₂] [LinearOrder ι₃]
  [LinearOrder ι₄] {K₁ : AbstractSimplicialComplex ι₁} {L₁ : PreAbstractSimplicialComplex ι₁}
  {K₂ : AbstractSimplicialComplex ι₂} {L₂ : PreAbstractSimplicialComplex ι₂}
  {K₃ : AbstractSimplicialComplex ι₃} {L₃ : PreAbstractSimplicialComplex ι₃}
  {K₄ : AbstractSimplicialComplex ι₄} {L₄ : PreAbstractSimplicialComplex ι₄}
  (f₁ : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
    K₂.toPreAbstractSimplicialComplex) (hf₁ : ∀ ⦃s : Finset ι₁⦄, s ∈ L₁ → s.image f₁ ∈ L₂)
  (g₁ : PreAbstractSimplicialComplex.SimplicialMap K₂.toPreAbstractSimplicialComplex
    K₄.toPreAbstractSimplicialComplex) (hg₁ : ∀ ⦃s : Finset ι₂⦄, s ∈ L₂ → s.image g₁ ∈ L₄)
  (f₂ : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
    K₃.toPreAbstractSimplicialComplex) (hf₂ : ∀ ⦃s : Finset ι₁⦄, s ∈ L₁ → s.image f₂ ∈ L₃)
  (g₂ : PreAbstractSimplicialComplex.SimplicialMap K₃.toPreAbstractSimplicialComplex
    K₄.toPreAbstractSimplicialComplex) (hg₂ : ∀ ⦃s : Finset ι₃⦄, s ∈ L₃ → s.image g₂ ∈ L₄)
  (h : ∀ v, g₁ (f₁ v) = g₂ (f₂ v))

include h in
/-- **Commuting squares of simplicial maps of pairs** give commuting squares of chain maps. -/
theorem relChainComplexMap_comm (R : Type v) [Ring R] :
    relChainComplexMap R f₁ hf₁ ≫ relChainComplexMap R g₁ hg₁ =
      relChainComplexMap R f₂ hf₂ ≫ relChainComplexMap R g₂ hg₂ := by
  have hh : ∀ ⦃s : Finset ι₁⦄, s ∈ L₁ → s.image (g₁.comp f₁) ∈ L₄ := fun s hs => by
    rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
    exact hg₁ (hf₁ hs)
  rw [relChainComplexMap_comp_eq R f₁ hf₁ g₁ hg₁ (g₁.comp f₁) hh fun v => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply],
    relChainComplexMap_comp_eq R f₂ hf₂ g₂ hg₂ (g₁.comp f₁) hh fun v => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, h]]

include h in
/-- **Commuting squares of simplicial maps of pairs** give commuting squares in cohomology,
elementwise: `f₁^* g₁^* = f₂^* g₂^*`. -/
theorem cohomologyMap_relChainComplexMap_comm_apply {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) (n : ℕ) (x : relCohomology K₄ L₄ R M n) :
    (cohomologyMap (relChainComplexMap R f₁ hf₁) M n).hom
        ((cohomologyMap (relChainComplexMap R g₁ hg₁) M n).hom x) =
      (cohomologyMap (relChainComplexMap R f₂ hf₂) M n).hom
        ((cohomologyMap (relChainComplexMap R g₂ hg₂) M n).hom x) := by
  rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply,
    relChainComplexMap_comm f₁ hf₁ g₁ hg₁ f₂ hf₂ g₂ hg₂ h]

end Square

section Iso

variable {R : Type v} [CommRing R] {X X' : ChainComplex (ModuleCat.{max u v} R) ℕ}

/-- An isomorphism of chain complexes is injective in cohomology. -/
theorem injective_cohomologyMap_of_isIso (φ : X ⟶ X') [IsIso φ] (M : ModuleCat.{max u v} R)
    (n : ℕ) : Function.Injective (cohomologyMap φ M n).hom := fun x y hxy => by
  have h := congrArg (cohomologyMap (inv φ) M n).hom hxy
  rwa [cohomologyMap_comp_apply, cohomologyMap_comp_apply, IsIso.inv_hom_id, cohomologyMap_id]
    at h

end Iso

section RestrictPreimage

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) {S S' : Set ι}
  (hS : S' ⊆ S)

/-- **The full subcomplex of a full subcomplex**: `(K|S)|S' → K|S'` for `S' ⊆ S`. -/
def restrictPreimageMap :
    PreAbstractSimplicialComplex.SimplicialMap
      ((K.restrict S).restrict (Subtype.val ⁻¹' S')).toPreAbstractSimplicialComplex
      (K.restrict S').toPreAbstractSimplicialComplex where
  toFun v := ⟨v.1.1, v.2⟩
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff_image, mem_restrict_iff_image]
      at hs
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff_image, Finset.image_image]
    rwa [Finset.image_image] at hs

include hS in
/-- `K|S' → (K|S)|S'` for `S' ⊆ S`. -/
def restrictPreimageInv :
    PreAbstractSimplicialComplex.SimplicialMap (K.restrict S').toPreAbstractSimplicialComplex
      ((K.restrict S).restrict (Subtype.val ⁻¹' S')).toPreAbstractSimplicialComplex where
  toFun v := ⟨⟨v.1, hS v.2⟩, v.2⟩
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff_image] at hs
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff_image, mem_restrict_iff_image,
      Finset.image_image, Finset.image_image]
    exact hs

variable {K} {L : PreAbstractSimplicialComplex ι}

/-- `(L|S)|S'` goes to `L|S'`. -/
theorem restrictPreimageMap_mapsTo :
    ∀ ⦃s⦄, s ∈ (L.restrict S).restrict (Subtype.val ⁻¹' S') →
      s.image (restrictPreimageMap K) ∈ L.restrict S' := by
  intro s hs
  rw [PreAbstractSimplicialComplex.mem_restrict_iff,
    PreAbstractSimplicialComplex.mem_restrict_iff, Finset.image_image] at hs
  rw [PreAbstractSimplicialComplex.mem_restrict_iff, Finset.image_image]
  exact hs

/-- `L|S'` goes to `(L|S)|S'`. -/
theorem restrictPreimageInv_mapsTo :
    ∀ ⦃s⦄, s ∈ L.restrict S' →
      s.image (restrictPreimageInv K hS) ∈ (L.restrict S).restrict (Subtype.val ⁻¹' S') := by
  intro s hs
  rw [PreAbstractSimplicialComplex.mem_restrict_iff] at hs
  rw [PreAbstractSimplicialComplex.mem_restrict_iff,
    PreAbstractSimplicialComplex.mem_restrict_iff, Finset.image_image, Finset.image_image]
  exact hs

include hS in
/-- **`(K|S)|S'` and `K|S'` have the same cohomology**: the map `(K|S)|S' → K|S'` is onto in
cohomology. -/
theorem surjective_cohomologyMap_restrictPreimageMap {R : Type v} [CommRing R]
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Function.Surjective (cohomologyMap (relChainComplexMap R (restrictPreimageMap K (S := S)
      (S' := S')) (restrictPreimageMap_mapsTo (L := L))) M n).hom := fun x => by
  refine ⟨(cohomologyMap (relChainComplexMap R (restrictPreimageInv K hS)
    (restrictPreimageInv_mapsTo hS)) M n).hom x, ?_⟩
  rw [cohomologyMap_comp_apply, relChainComplexMap_comp_eq R _ _ _ _
    (PreAbstractSimplicialComplex.SimplicialMap.id _) (image_id_mem le_rfl) fun _ => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.id_apply]; rfl,
    relChainComplexMap_id R _ (fun _ => PreAbstractSimplicialComplex.SimplicialMap.id_apply _),
    cohomologyMap_id]
  rfl

/-- `(L ∪ K|S)|S' = L|S' ∪ (K|S')|S`. -/
theorem restrict_sup_restrictSubcomplex (K : AbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex ι) (S S' : Set ι) :
    (L ⊔ restrictSubcomplex K S).restrict S' =
      L.restrict S' ⊔ restrictSubcomplex (K.restrict S') (Subtype.val ⁻¹' S) := by
  refine le_antisymm (fun s hs => ?_) fun s hs => ?_
  · change s ∈ (L ⊔ restrictSubcomplex K S).restrict S' at hs
    change s ∈ L.restrict S' ⊔ restrictSubcomplex (K.restrict S') (Subtype.val ⁻¹' S)
    rw [PreAbstractSimplicialComplex.mem_restrict_iff] at hs
    rcases hs with hs | ⟨hsK, hsS⟩
    · exact Or.inl ((PreAbstractSimplicialComplex.mem_restrict_iff _ _ _).mpr hs)
    · refine Or.inr ⟨(mem_restrict_iff_image s).mpr hsK, fun v hv => ?_⟩
      · exact hsS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
  · change s ∈ L.restrict S' ⊔ restrictSubcomplex (K.restrict S') (Subtype.val ⁻¹' S) at hs
    change s ∈ (L ⊔ restrictSubcomplex K S).restrict S'
    rw [PreAbstractSimplicialComplex.mem_restrict_iff]
    rcases hs with hs | ⟨hsK, hsS⟩
    · exact Or.inl ((PreAbstractSimplicialComplex.mem_restrict_iff _ _ _).mp hs)
    · refine Or.inr ⟨(mem_restrict_iff_image s).mp hsK, ?_⟩
      · rw [Finset.coe_image]
        rintro _ ⟨v, hv, rfl⟩
        exact hsS hv

end RestrictPreimage

end TopComb.Smith

namespace TopComb.Cech

open Smith PreAbstractSimplicialComplex Limits

universe u v

section Filtered

/-- **A class vanishing in a filtered colimit of modules vanishes at some stage.** -/
theorem exists_map_eq_zero_of_ι_eq_zero {J : Type u} [SmallCategory J] [IsFiltered J]
    {R : Type v} [CommRing R] (F : J ⥤ ModuleCat.{max u v} R) {j : J} {x : F.obj j}
    (h : (colimit.ι F j).hom x = 0) : ∃ k, ∃ f : j ⟶ k, (F.map f).hom x = 0 := by
  have : PreservesColimit F (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v}) :=
    preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.FilteredColimits.colimitCoconeIsColimit.{u, v} F)
      (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, max u v}
        (F ⋙ forget₂ (ModuleCat R) AddCommGrpCat.{max u v}))
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u v}) :=
    preservesFilteredColimitsOfSize_shrink.{u, max u v, u, max u v} _
  have : PreservesColimit F (forget (ModuleCat.{max u v} R)) :=
    preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
      (C := ModuleCat.{max u v} R) (D := AddCommGrpCat.{max u v})))
  obtain ⟨k, f, g, hfg⟩ := (Concrete.colimit_rep_eq_iff_exists F (i := j) (j := j) x 0).mp (by
    change (colimit.ι F j).hom x = (colimit.ι F j).hom 0
    rw [h, map_zero])
  rw [map_zero] at hfg
  exact ⟨k, f, hfg⟩

end Filtered

namespace GCovering

variable {Q : Type*} [Group Q] {Y : Type u} [TopologicalSpace Y] [MulAction Q Y]

/-- **Equivariant refinement projections** `p : K(𝒱) → K(𝒰)` of `Q`-coverings. -/
def IsEquivProjection (𝒱 𝒰 : GCovering Q Y) (p : 𝒱.Vertex → 𝒰.Vertex) : Prop :=
  IsProjection 𝒱 𝒰 p ∧ ∀ (g : Q) V, p (g • V) = g • p V

/-- The identity is an equivariant refinement projection. -/
theorem isEquivProjection_id (𝒰 : GCovering Q Y) : IsEquivProjection 𝒰 𝒰 id :=
  ⟨isProjection_id 𝒰, fun _ _ => rfl⟩

/-- Equivariant refinement projections compose. -/
theorem IsEquivProjection.comp {𝒲 𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex}
    {q : 𝒲.Vertex → 𝒱.Vertex} (hp : IsEquivProjection 𝒱 𝒰 p) (hq : IsEquivProjection 𝒲 𝒱 q) :
    IsEquivProjection 𝒲 𝒰 (p ∘ q) :=
  ⟨hp.1.comp hq.1, comp_equivariant hp.2 hq.2⟩

/-- The chosen refinement projection is an equivariant refinement projection. -/
theorem Refines.isEquivProjection {𝒱 𝒰 : GCovering Q Y} (h : 𝒱.Refines 𝒰) :
    IsEquivProjection 𝒱 𝒰 h.projection :=
  ⟨h.isProjection_projection, h.projection_smul⟩

end GCovering

open GCovering

/-- **Systems of simplicial pairs over the `Q`-coverings of `Y`**: a simplicial pair
`(K 𝒰, L 𝒰)` on an ordered vertex type for every `Q`-covering `𝒰`, and a simplicial map of pairs
`(K 𝒱, L 𝒱) → (K 𝒰, L 𝒰)` for every equivariant refinement projection `K(𝒱) → K(𝒰)`,
functorial on the vertices. -/
structure NerveSystem (Q : Type*) [Group Q] (Y : Type u) [TopologicalSpace Y]
    [MulAction Q Y] where
  /-- The vertices. -/
  V : GCovering Q Y → Type u
  /-- The order of the vertices. -/
  [ord : ∀ 𝒰, LinearOrder (V 𝒰)]
  /-- The complexes. -/
  K : ∀ 𝒰, AbstractSimplicialComplex (V 𝒰)
  /-- The subcomplexes. -/
  L : ∀ 𝒰, PreAbstractSimplicialComplex (V 𝒰)
  /-- The simplicial maps of the equivariant refinement projections. -/
  map {𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex} : IsEquivProjection 𝒱 𝒰 p →
    SimplicialMap (K 𝒱).toPreAbstractSimplicialComplex (K 𝒰).toPreAbstractSimplicialComplex
  /-- They are maps of pairs. -/
  map_L {𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsEquivProjection 𝒱 𝒰 p) :
    ∀ ⦃s : Finset (V 𝒱)⦄, s ∈ L 𝒱 → s.image (map hp) ∈ L 𝒰
  /-- They are functorial on the vertices. -/
  map_comp {𝒲 𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex} {q : 𝒲.Vertex → 𝒱.Vertex}
    (hp : IsEquivProjection 𝒱 𝒰 p) (hq : IsEquivProjection 𝒲 𝒱 q) (v : V 𝒲) :
    map (hp.comp hq) v = map hp (map hq v)

namespace NerveSystem

attribute [instance] NerveSystem.ord

variable {Q : Type*} [Group Q] {Y : Type u} [TopologicalSpace Y] [MulAction Q Y]
  (S : NerveSystem Q Y) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The cohomology map of an equivariant refinement projection**
`Hⁿ(K 𝒰, L 𝒰; M) → Hⁿ(K 𝒱, L 𝒱; M)`. -/
abbrev cohMap {𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsEquivProjection 𝒱 𝒰 p) :
    relCohomology (S.K 𝒰) (S.L 𝒰) R M n ⟶ relCohomology (S.K 𝒱) (S.L 𝒱) R M n :=
  Smith.cohomologyMap (relChainComplexMap R (S.map hp) (S.map_L hp)) M n

/-- Functoriality of the cohomology maps. -/
theorem cohMap_comp_apply {𝒲 𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex}
    {q : 𝒲.Vertex → 𝒱.Vertex} (hp : IsEquivProjection 𝒱 𝒰 p) (hq : IsEquivProjection 𝒲 𝒱 q)
    (x : relCohomology (S.K 𝒰) (S.L 𝒰) R M n) :
    (S.cohMap M n (hp.comp hq)).hom x = (S.cohMap M n hq).hom ((S.cohMap M n hp).hom x) := by
  rw [cohMap, ← cohomologyMap_relChainComplexMap_comp (S.map hq) (S.map_L hq) (S.map hp)
    (S.map_L hp) (S.map (hp.comp hq)) (S.map_L _) (S.map_comp hp hq) M n]
  rfl

/-- **Eventual vanishing in degree `n`**: every class of `Hⁿ(K 𝒰, L 𝒰; M)` is killed by some
equivariant refinement projection. -/
def ProZero : Prop :=
  ∀ (𝒰 : GCovering Q Y) (x : relCohomology (S.K 𝒰) (S.L 𝒰) R M n),
    ∃ (𝒱 : GCovering Q Y) (p : 𝒱.Vertex → 𝒰.Vertex) (hp : IsEquivProjection 𝒱 𝒰 p),
      (S.cohMap M n hp).hom x = 0

variable {S M n}

/-- **Eventual vanishing passes along natural maps surjective in cohomology.** -/
theorem ProZero.of_natural {S' : NerveSystem Q Y}
    (φ : ∀ 𝒰, SimplicialMap (S'.K 𝒰).toPreAbstractSimplicialComplex
      (S.K 𝒰).toPreAbstractSimplicialComplex)
    (hφ : ∀ 𝒰 ⦃s : Finset (S'.V 𝒰)⦄, s ∈ S'.L 𝒰 → s.image (φ 𝒰) ∈ S.L 𝒰)
    (hnat : ∀ {𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsEquivProjection 𝒱 𝒰 p)
      (v : S'.V 𝒱), S.map hp (φ 𝒱 v) = φ 𝒰 (S'.map hp v))
    (hsurj : ∀ 𝒰, Function.Surjective
      (Smith.cohomologyMap (relChainComplexMap R (φ 𝒰) (hφ 𝒰)) M n).hom)
    (h : S.ProZero M n) : S'.ProZero M n := by
  intro 𝒰 x
  obtain ⟨y, rfl⟩ := hsurj 𝒰 x
  obtain ⟨𝒱, p, hp, hy⟩ := h 𝒰 y
  refine ⟨𝒱, p, hp, ?_⟩
  rw [cohMap, ← cohomologyMap_relChainComplexMap_comm_apply (φ 𝒱) (hφ 𝒱) (S.map hp)
    (S.map_L hp) (S'.map hp) (S'.map_L hp) (φ 𝒰) (hφ 𝒰) (hnat hp) M n y]
  rw [show (Smith.cohomologyMap (relChainComplexMap R (S.map hp) (S.map_L hp)) M n).hom y = 0
    from hy, map_zero]

/-- **The same system with an equal family of subcomplexes.** -/
def withL (S : NerveSystem Q Y) (L' : ∀ 𝒰, PreAbstractSimplicialComplex (S.V 𝒰))
    (hL : ∀ 𝒰, S.L 𝒰 = L' 𝒰) : NerveSystem Q Y where
  V := S.V
  K := S.K
  L := L'
  map := S.map
  map_L hp _ hs := hL _ ▸ S.map_L hp ((hL _).symm ▸ hs)
  map_comp := S.map_comp

theorem proZero_withL_iff {L' : ∀ 𝒰, PreAbstractSimplicialComplex (S.V 𝒰)}
    (hL : ∀ 𝒰, S.L 𝒰 = L' 𝒰) : (S.withL L' hL).ProZero M n ↔ S.ProZero M n := by
  obtain rfl : S.L = L' := funext hL
  exact Iff.rfl

variable (S) in
/-- **Families of vertex sets preserved by the maps.** -/
def IsStable (W : ∀ 𝒰, Set (S.V 𝒰)) : Prop :=
  ∀ ⦃𝒱 𝒰 : GCovering Q Y⦄ ⦃p : 𝒱.Vertex → 𝒰.Vertex⦄ (hp : IsEquivProjection 𝒱 𝒰 p),
    ∀ v ∈ W 𝒱, S.map hp v ∈ W 𝒰

/-- **The restriction to stable vertex sets**: the pairs `(K 𝒰|W 𝒰, L 𝒰|W 𝒰)`. -/
def restrict (S : NerveSystem Q Y) (W : ∀ 𝒰, Set (S.V 𝒰)) (hW : S.IsStable W) :
    NerveSystem Q Y where
  V 𝒰 := W 𝒰
  K 𝒰 := (S.K 𝒰).restrict (W 𝒰)
  L 𝒰 := (S.L 𝒰).restrict (W 𝒰)
  map hp := restrictMap (S.map hp) (hW hp)
  map_L hp := restrictMap_mapsTo (S.map hp) (hW hp) (S.map_L hp)
  map_comp hp hq v := Subtype.ext (S.map_comp hp hq v)

/-- **The pairs `(K 𝒰, L 𝒰 ∪ K 𝒰|W 𝒰)`** for stable vertex sets `W`. -/
def sup (S : NerveSystem Q Y) (W : ∀ 𝒰, Set (S.V 𝒰)) (hW : S.IsStable W) :
    NerveSystem Q Y where
  V := S.V
  K := S.K
  L 𝒰 := S.L 𝒰 ⊔ restrictSubcomplex (S.K 𝒰) (W 𝒰)
  map := S.map
  map_L hp := sup_restrictSubcomplex_mapsTo (S.map hp) (S.map_L hp) (hW hp)
  map_comp := S.map_comp

variable (S) in
/-- The preimage of a stable family is stable in a restriction. -/
theorem IsStable.preimage {W W' : ∀ 𝒰, Set (S.V 𝒰)} (hW : S.IsStable W) (hW' : S.IsStable W') :
    (S.restrict W hW).IsStable fun 𝒰 => Subtype.val ⁻¹' W' 𝒰 :=
  fun _ _ _ hp v hv => hW' hp v.1 hv

variable (S M n) in
/-- **Naturality of the projection** `Hⁿ(K, L ∪ K|W) → Hⁿ(K, L)`. -/
theorem cohMap_tripleProjection_apply {W : ∀ 𝒰, Set (S.V 𝒰)} (hW : S.IsStable W)
    {𝒱 𝒰 : GCovering Q Y} {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsEquivProjection 𝒱 𝒰 p)
    (a : relCohomology ((S.sup W hW).K 𝒰) ((S.sup W hW).L 𝒰) R M n) :
    (Smith.cohomologyMap (tripleProjection (K := S.K 𝒱) R
        (le_sup_restrictSubcomplex (S.K 𝒱) (S.L 𝒱) (W 𝒱))) M n).hom
        (((S.sup W hW).cohMap M n hp).hom a) =
      (S.cohMap M n hp).hom ((Smith.cohomologyMap (tripleProjection (K := S.K 𝒰) R
        (le_sup_restrictSubcomplex (S.K 𝒰) (S.L 𝒰) (W 𝒰))) M n).hom a) := by
  rw [tripleProjection, tripleProjection]
  exact (cohomologyMap_relChainComplexMap_comm_apply (S.map hp) (S.map_L hp)
    (SimplicialMap.id _) (image_id_mem (le_sup_restrictSubcomplex (S.K 𝒰) (S.L 𝒰) (W 𝒰)))
    (SimplicialMap.id _) (image_id_mem (le_sup_restrictSubcomplex (S.K 𝒱) (S.L 𝒱) (W 𝒱)))
    ((S.sup W hW).map hp) ((S.sup W hW).map_L hp)
    (fun v => by rw [SimplicialMap.id_apply, SimplicialMap.id_apply]; rfl) M n a).symm

/-- **Eventual vanishing from the triple `(K, L ∪ K|W, L)`**: if `(K, L ∪ K|W)` and `(K|W, L|W)`
vanish eventually in degree `n`, so does `(K, L)`. -/
theorem ProZero.of_sup {W : ∀ 𝒰, Set (S.V 𝒰)} {hW : S.IsStable W}
    (h₁ : (S.sup W hW).ProZero M n) (h₂ : (S.restrict W hW).ProZero M n) : S.ProZero M n := by
  intro 𝒰 b
  obtain ⟨𝒱₁, p₁, hp₁, hc⟩ := h₂ 𝒰 ((Smith.cohomologyMap (relChainComplexMap R
    (restrictIncl (S.K 𝒰) (W 𝒰)) (restrictIncl_mapsTo (W 𝒰))) M n).hom b)
  have h1 : (Smith.cohomologyMap (relChainComplexMap R (restrictIncl (S.K 𝒱₁) (W 𝒱₁))
      (restrictIncl_mapsTo (W 𝒱₁))) M n).hom ((S.cohMap M n hp₁).hom b) = 0 := by
    rw [cohMap, cohomologyMap_relChainComplexMap_comm_apply (restrictIncl (S.K 𝒱₁) (W 𝒱₁))
      (restrictIncl_mapsTo (W 𝒱₁)) (S.map hp₁) (S.map_L hp₁) ((S.restrict W hW).map hp₁)
      ((S.restrict W hW).map_L hp₁) (restrictIncl (S.K 𝒰) (W 𝒰)) (restrictIncl_mapsTo (W 𝒰))
      (fun _ => rfl) M n b]
    exact hc
  have hLL := le_sup_restrictSubcomplex (S.K 𝒱₁) (S.L 𝒱₁) (W 𝒱₁)
  have h2 : (Smith.cohomologyMap (tripleInclusion (K := S.K 𝒱₁) R hLL) M n).hom
      ((S.cohMap M n hp₁).hom b) = 0 := by
    apply injective_cohomologyMap_of_isIso (restrictTripleMap (S.K 𝒱₁) (S.L 𝒱₁) (W 𝒱₁) R) M n
    rw [map_zero, cohomologyMap_comp_apply, restrictTripleMap_comp_tripleInclusion]
    exact h1
  obtain ⟨a, ha⟩ := (exact_tripleCohomology₂ M hLL n ((S.cohMap M n hp₁).hom b)).mp h2
  obtain ⟨𝒱₂, p₂, hp₂, ha₂⟩ := h₁ 𝒱₁ a
  refine ⟨𝒱₂, p₁ ∘ p₂, hp₁.comp hp₂, ?_⟩
  rw [S.cohMap_comp_apply M n hp₁ hp₂, ← ha, ← cohMap_tripleProjection_apply S M n hW hp₂ a, ha₂]
  exact map_zero _

/-- **Eventual vanishing of `(K, L ∪ K|W)` in degree `0`** from that of `(K, L)`. -/
theorem ProZero.sup_zero {W : ∀ 𝒰, Set (S.V 𝒰)} (hW : S.IsStable W) (h : S.ProZero M 0) :
    (S.sup W hW).ProZero M 0 := by
  intro 𝒰 a
  obtain ⟨𝒱, p, hp, h0⟩ := h 𝒰 ((Smith.cohomologyMap (tripleProjection (K := S.K 𝒰) R
    (le_sup_restrictSubcomplex (S.K 𝒰) (S.L 𝒰) (W 𝒰))) M 0).hom a)
  refine ⟨𝒱, p, hp, injective_homologyMap_f_zero (tripleCochainShortExact M
    (le_sup_restrictSubcomplex (S.K 𝒱) (S.L 𝒱) (W 𝒱))) ?_⟩
  exact ((cohMap_tripleProjection_apply S M 0 hW hp a).trans h0).trans (map_zero _).symm

/-- **Eventual vanishing of `(K, L ∪ K|W)` in degree `n + 1`** from that of `(K, L)` in degree
`n + 1` and that of `(K|W, L|W)` in degree `n`. -/
theorem ProZero.sup_succ {W : ∀ 𝒰, Set (S.V 𝒰)} (hW : S.IsStable W)
    (h : S.ProZero M (n + 1)) (h' : (S.restrict W hW).ProZero M n) :
    (S.sup W hW).ProZero M (n + 1) := by
  intro 𝒰 a
  obtain ⟨𝒱₁, p₁, hp₁, h1⟩ := h 𝒰 ((Smith.cohomologyMap (tripleProjection (K := S.K 𝒰) R
    (le_sup_restrictSubcomplex (S.K 𝒰) (S.L 𝒰) (W 𝒰))) M (n + 1)).hom a)
  have hLL₁ := le_sup_restrictSubcomplex (S.K 𝒱₁) (S.L 𝒱₁) (W 𝒱₁)
  obtain ⟨c, hc⟩ := (exact_tripleCohomology₁ M hLL₁ n (((S.sup W hW).cohMap M (n + 1) hp₁).hom
    a)).mp ((cohMap_tripleProjection_apply S M (n + 1) hW hp₁ a).trans h1)
  obtain ⟨𝒱₂, p₂, hp₂, h2⟩ := h' 𝒱₁ ((Smith.cohomologyMap
    (restrictTripleMap (S.K 𝒱₁) (S.L 𝒱₁) (W 𝒱₁) R) M n).hom c)
  have hLL₂ := le_sup_restrictSubcomplex (S.K 𝒱₂) (S.L 𝒱₂) (W 𝒱₂)
  have h3 : (Smith.cohomologyMap (tripleChainMap R (S.map_L hp₂) ((S.sup W hW).map_L hp₂)
      hLL₂ hLL₁) M n).hom c = 0 := by
    apply injective_cohomologyMap_of_isIso (restrictTripleMap (S.K 𝒱₂) (S.L 𝒱₂) (W 𝒱₂) R) M n
    refine Eq.trans ?_ (map_zero _).symm
    erw [cohomologyMap_comp_apply, restrictTripleMap_naturality (S.map hp₂)
      (S.map_L hp₂) (hW hp₂), ← cohomologyMap_comp_apply]
    exact h2
  refine ⟨𝒱₂, p₁ ∘ p₂, hp₁.comp hp₂, ?_⟩
  rw [(S.sup W hW).cohMap_comp_apply M (n + 1) hp₁ hp₂, ← hc]
  have key := congrArg (fun φ => φ.hom c) (tripleCohomologyConnecting_naturality M
    (S.map_L hp₂) ((S.sup W hW).map_L hp₂) hLL₂ hLL₁ n)
  refine key.trans ?_
  show (tripleCohomologyConnecting M hLL₂ n).hom ((Smith.cohomologyMap (tripleChainMap R
    (S.map_L hp₂) ((S.sup W hW).map_L hp₂) hLL₂ hLL₁) M n).hom c) = 0
  rw [h3]
  exact map_zero _

/-- **Eventual vanishing from a decomposition**: if every face of `K 𝒰` not in `L 𝒰` lies in
one of finitely many stable vertex sets `W j 𝒰`, and faces in two of them lie in `L 𝒰`, then
`(K, L)` vanishes eventually in degree `n` when every `(K|W j, L|W j)` does. -/
theorem ProZero.of_restrict {J : Type*} [Fintype J] {W : J → ∀ 𝒰, Set (S.V 𝒰)}
    {hW : ∀ j, S.IsStable (W j)}
    (hcov : ∀ 𝒰, ∀ s ∈ S.K 𝒰, s ∉ S.L 𝒰 → ∃ j, (↑s : Set (S.V 𝒰)) ⊆ W j 𝒰)
    (hint : ∀ 𝒰 j j', j ≠ j' → ∀ s ∈ S.K 𝒰, (↑s : Set (S.V 𝒰)) ⊆ W j 𝒰 →
      (↑s : Set (S.V 𝒰)) ⊆ W j' 𝒰 → s ∈ S.L 𝒰)
    (h : ∀ j, (S.restrict (W j) (hW j)).ProZero M n) : S.ProZero M n := by
  classical
  intro 𝒰 x
  have key : ∀ t : Finset J, ∃ (𝒱 : GCovering Q Y) (p : 𝒱.Vertex → 𝒰.Vertex)
      (hp : IsEquivProjection 𝒱 𝒰 p), ∀ j ∈ t, (Smith.cohomologyMap (relChainComplexMap R
        (restrictIncl (S.K 𝒱) (W j 𝒱)) (restrictIncl_mapsTo (W j 𝒱))) M n).hom
          ((S.cohMap M n hp).hom x) = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨𝒰, id, isEquivProjection_id 𝒰, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j t _ ih =>
      obtain ⟨𝒱₁, p₁, hp₁, h₁⟩ := ih
      obtain ⟨𝒱₂, p₂, hp₂, h₂⟩ := h j 𝒱₁ ((Smith.cohomologyMap (relChainComplexMap R
        (restrictIncl (S.K 𝒱₁) (W j 𝒱₁)) (restrictIncl_mapsTo (W j 𝒱₁))) M n).hom
          ((S.cohMap M n hp₁).hom x))
      refine ⟨𝒱₂, p₁ ∘ p₂, hp₁.comp hp₂, fun j' hj' => ?_⟩
      rw [S.cohMap_comp_apply M n hp₁ hp₂, cohMap, cohomologyMap_relChainComplexMap_comm_apply
        (restrictIncl (S.K 𝒱₂) (W j' 𝒱₂)) (restrictIncl_mapsTo (W j' 𝒱₂)) (S.map hp₂)
        (S.map_L hp₂) ((S.restrict (W j') (hW j')).map hp₂)
        ((S.restrict (W j') (hW j')).map_L hp₂) (restrictIncl (S.K 𝒱₁) (W j' 𝒱₁))
        (restrictIncl_mapsTo (W j' 𝒱₁)) (fun _ => rfl) M n]
      rcases Finset.mem_insert.mp hj' with rfl | hj'
      · exact h₂
      · erw [h₁ j' hj']
        exact map_zero _
  obtain ⟨𝒱, p, hp, h0⟩ := key Finset.univ
  exact ⟨𝒱, p, hp, eq_zero_of_forall_restrict (W := fun j => W j 𝒱) (hcov 𝒱) (hint 𝒱) M _
    fun j => h0 j (Finset.mem_univ j)⟩

/-- **Restriction in two steps**: if `W' ⊆ W`, eventual vanishing of `(K|W', L|W')` gives that of
`((K|W)|W', (L|W)|W')`. -/
theorem ProZero.restrict_restrict {W W' : ∀ 𝒰, Set (S.V 𝒰)} {hW : S.IsStable W}
    {hW' : S.IsStable W'} (hWW' : ∀ 𝒰, W' 𝒰 ⊆ W 𝒰) (h : (S.restrict W' hW').ProZero M n) :
    ((S.restrict W hW).restrict _ (IsStable.preimage S hW hW')).ProZero M n := by
  refine ProZero.of_natural (S := S.restrict W' hW')
    (S' := (S.restrict W hW).restrict _ (IsStable.preimage S hW hW'))
    (fun 𝒰 => restrictPreimageMap (S.K 𝒰)) (fun 𝒰 _ hs => restrictPreimageMap_mapsTo hs)
    (fun _ _ => rfl) (fun 𝒰 x => ?_) h
  exact surjective_cohomologyMap_restrictPreimageMap (K := S.K 𝒰) (hWW' 𝒰) M n x

/-- **Restriction commutes with the enlargement of the subcomplexes**: eventual vanishing of
`(K|W', L|W' ∪ (K|W')|W)` gives that of `(K|W', (L ∪ K|W)|W')`. -/
theorem ProZero.sup_restrict {W W' : ∀ 𝒰, Set (S.V 𝒰)} {hW : S.IsStable W}
    {hW' : S.IsStable W'}
    (h : ((S.restrict W' hW').sup _ (IsStable.preimage S hW' hW)).ProZero M n) :
    ((S.sup W hW).restrict W' hW').ProZero M n := by
  have hL : ∀ 𝒰, ((S.restrict W' hW').sup _ (IsStable.preimage S hW' hW)).L 𝒰 =
      ((S.sup W hW).restrict W' hW').L 𝒰 := fun 𝒰 =>
    (restrict_sup_restrictSubcomplex (S.K 𝒰) (S.L 𝒰) (W 𝒰) (W' 𝒰)).symm
  exact (proZero_withL_iff hL).mpr h

/-- **Eventual vanishing for unions of stable vertex sets meeting in a common one** (the
simplicial form of the Mayer–Vietoris argument in the proof of Theorem III.5.5, Bredon,
*Introduction to Compact Transformation Groups*, p. 132): let every face of `K 𝒰` lie in one of
finitely many stable vertex sets `W j 𝒰`, all containing a stable vertex set `W₀ 𝒰` that contains
the intersection of any two of them. If `(K|W j, L|W j)` and `(K|W₀, L|W₀)` vanish eventually in
the degrees `≤ N`, so does `(K, L)`. -/
theorem proZero_of_iUnion {J : Type*} [Fintype J] {W₀ : ∀ 𝒰, Set (S.V 𝒰)}
    (hW₀ : S.IsStable W₀) {W : J → ∀ 𝒰, Set (S.V 𝒰)} (hW : ∀ j, S.IsStable (W j))
    (h₀W : ∀ j 𝒰, W₀ 𝒰 ⊆ W j 𝒰)
    (hcov : ∀ 𝒰, ∀ s ∈ S.K 𝒰, ∃ j, (↑s : Set (S.V 𝒰)) ⊆ W j 𝒰)
    (hint : ∀ 𝒰 j j', j ≠ j' → W j 𝒰 ∩ W j' 𝒰 ⊆ W₀ 𝒰) {N : ℕ}
    (h₀ : ∀ k ≤ N, (S.restrict W₀ hW₀).ProZero M k)
    (h : ∀ j, ∀ k ≤ N, (S.restrict (W j) (hW j)).ProZero M k) :
    ∀ k ≤ N, S.ProZero M k := by
  have hpiece : ∀ j, ∀ k ≤ N,
      ((S.restrict (W j) (hW j)).sup _ (IsStable.preimage S (hW j) hW₀)).ProZero M k := by
    intro j k
    induction k with
    | zero => exact fun _ => ProZero.sup_zero _ (h j 0 (Nat.zero_le N))
    | succ k _ =>
      exact fun hk => ProZero.sup_succ _ (h j (k + 1) hk)
        (ProZero.restrict_restrict (h₀W j) (h₀ k (Nat.le_of_succ_le hk)))
  intro k hk
  refine ProZero.of_sup (hW := hW₀) ?_ (h₀ k hk)
  refine ProZero.of_restrict (W := W) (hW := hW) (fun 𝒰 s hs _ => hcov 𝒰 s hs)
    (fun 𝒰 j j' hjj' s hs hsj hsj' => Or.inr ⟨hs, fun v hv =>
      hint 𝒰 j j' hjj' ⟨hsj hv, hsj' hv⟩⟩) fun j => ?_
  exact ProZero.sup_restrict (hpiece j k hk)

end NerveSystem

end TopComb.Cech
