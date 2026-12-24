module

public import Mathlib.Algebra.CharP.Two
public import TopComb.Cohomology.Singular
public import TopComb.Hom.Action
public import TopComb.Hom.CellNaturality

/-!
# Cellular cochains of Hom complexes

Let `r` and `s` be relations on finite linearly ordered sets `V` and `W`. The cells of `Hom(r, s)`
are products of simplices, and they carry the orientations given by the orders of `V` and `W`. The
oriented cellular chain and cochain complexes compute the homology and the cohomology of the space
`HomSp r s`, over every commutative ring.

* `HomSp.cellChains`, `HomSp.cochains`: the complexes. The coboundary is given by the incidence
  numbers (`HomSp.cochains_d_apply`), without signs if `2 = 0`
  (`HomSp.cochains_d_apply_of_charTwo`).
* `HomSp.homologyIso`, `HomSp.cohomologyIso`: the comparison with singular homology and cohomology.
* `HomSp.mapChains`, `HomSp.mapCochains`: the maps given by a homomorphism of the second relations;
  `HomSp.comapChains`, `HomSp.comapCochains`: the maps given by an injective homomorphism of the
  first relations; `HomSp.mapCochains_f_apply`, `HomSp.comapCochains_f_apply`: the values, with
  signs; `HomSp.pull_map`, `HomSp.pull_comap`: compatibility with the maps of singular cohomology.
* `HomSp.flipCochains γ s M`: the involution of the cochain complex given by an involution `γ` of
  the first relation (`HomSp.flipCochains_comp_self`, `HomSp.flipCochains_f_apply`), which
  corresponds to the action of `ℤ/2` on the space `HomInv γ s` (`HomSp.pull_flip`).
* `HomSp.isZero_H`: the cohomology vanishes in degrees without cells.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.1, p. 369.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory Limits TauCeti

namespace TopComb

/-! ### Signs over rings of characteristic two -/

namespace ProductComplex

/-- Signs do not matter in modules over a ring with `2 = 0`. -/
theorem neg_one_pow_smul_of_charTwo (R : Type*) [Ring R] [CharP R 2] {M : Type*} [AddCommGroup M]
    [Module R M] (k : ℕ) (m : M) : ((-1 : ℤ) ^ k) • m = m := by
  have h : -m = m := by
    rw [← neg_one_smul R m, CharTwo.neg_eq, one_smul]
  rcases neg_one_pow_eq_or ℤ k with h' | h'
  · rw [h', one_smul]
  · rw [h', neg_smul, one_smul, h]

end ProductComplex

namespace HomComplex.HomSp

open ProductComplex

variable {V V' V'' W W' W'' : Type} [Fintype V] [Fintype V'] [Fintype V''] [Fintype W] [Fintype W']
  [Fintype W''] [LinearOrder V] [LinearOrder V'] [LinearOrder V''] [LinearOrder W]
  [LinearOrder W'] [LinearOrder W''] {r : V → V → Prop} {r' : V' → V' → Prop}
  {r'' : V'' → V'' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop} {s'' : W'' → W'' → Prop}
  {R : Type} [CommRing R] {M : ModuleCat.{0} R} {n : ℕ}

/-! ### The complexes -/

variable (r s R) in
/-- The oriented cellular chain complex of `Hom(r, s)`. -/
abbrev cellChains : ChainComplex (ModuleCat.{0} R) ℕ := cellChainComplex R (homCells r s)

variable (r s M) in
/-- The cellular cochain complex of `Hom(r, s)` with coefficients in `M`. -/
abbrev cochains : CochainComplex (ModuleCat.{0} R) ℕ := cellCochainComplex R (homCells r s) M

omit [Fintype W] in
/-- **The coboundary**: the value of `δ x` on a cell `θ` is the sum of the values of `x` on the
facets of `θ`, with the signs of the facets. -/
theorem cochains_d_apply (x : (homCells r s).Cell n → M) (θ : (homCells r s).Cell (n + 1)) :
    ((cochains r s M).d n (n + 1) x : (homCells r s).Cell (n + 1) → M) θ =
      ∑ p ∈ facetIndex θ.1, facetSign θ.1 p.1 p.2 • cochainValue x (del θ.1 p.1 p.2) :=
  (congrFun (cellCochainComplex_d_apply x) θ).trans (cellCoboundary_apply x θ)

omit [Fintype W] in
/-- The coboundary over a ring with `2 = 0`: the sum over the facets, without signs. -/
theorem cochains_d_apply_of_charTwo [CharP R 2] (x : (homCells r s).Cell n → M)
    (θ : (homCells r s).Cell (n + 1)) :
    ((cochains r s M).d n (n + 1) x : (homCells r s).Cell (n + 1) → M) θ =
      ∑ p ∈ facetIndex θ.1, cochainValue x (del θ.1 p.1 p.2) :=
  (cochains_d_apply x θ).trans <| sum_congr rfl fun _ _ => neg_one_pow_smul_of_charTwo R _ _

/-! ### Comparison with singular homology and cohomology -/

variable (r s) in
omit [Fintype V] [LinearOrder V] [LinearOrder W] in
/-- The space `HomSp r s` as the space of the complex of the cells of `Hom(r, s)`. -/
def pointSetHomeomorph : HomSp r s ≃ₜ (homCells r s).pointSet :=
  Homeomorph.setCongr (homRelSet_eq_pointSet r s)

omit [Fintype V] [LinearOrder V] [LinearOrder W] in
@[simp] theorem coe_pointSetHomeomorph (x : HomSp r s) : (pointSetHomeomorph r s x).1 = x.pt := rfl

variable (r s R n) in
/-- **The homology of the cellular chain complex is the singular homology** of `HomSp r s`. -/
def homologyIso : (cellChains r s R).homology n ≅
    ((singularChains R).obj (TopCat.of (HomSp r s))).homology n :=
  cellHomologyIso R (homCells r s) n ≪≫ (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((singularChains R).mapIso (TopCat.isoOfHomeo (pointSetHomeomorph r s)).symm)

variable (r s M n) in
/-- **The cohomology of the cellular cochain complex is the singular cohomology** of `HomSp r s`. -/
def cohomologyIso : Postnikov.H (HomSp r s) M n ≅ (cochains r s M).homology n :=
  (singularCohomologyFunctor (ModuleCat.of R R) R M n).mapIso
    (TopCat.isoOfHomeo (pointSetHomeomorph r s)).symm.op ≪≫
      cellCohomologyIso R (homCells r s) M n

theorem cohomologyIso_hom : (cohomologyIso r s M n).hom =
    TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (TopCat.isoOfHomeo (pointSetHomeomorph r s)).inv n ≫
        (cellCohomologyIso R (homCells r s) M n).hom := rfl

variable (r s M n) in
/-- The singular cohomology vanishes in the degrees without cells. -/
theorem isZero_H [IsEmpty ((homCells r s).Cell n)] : IsZero (Postnikov.H (HomSp r s) M n) := by
  refine IsZero.of_iso ?_ (cohomologyIso r s M n)
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  have : Subsingleton (ModuleCat.of R ((homCells r s).Cell n → M)) :=
    inferInstanceAs (Subsingleton ((homCells r s).Cell n → M))
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R ((homCells r s).Cell n → M))

/-- **Naturality of the comparison**, general form: a chain map that corresponds to a continuous map
of the spaces of cells up to homotopy induces the map of singular cohomology. -/
theorem pull_comp_cohomologyIso {F : C(HomSp r s, HomSp r' s')}
    {q : C((homCells r s).pointSet, (homCells r' s').pointSet)}
    (hq : ∀ x, q (pointSetHomeomorph r s x) = pointSetHomeomorph r' s' (F x))
    {φ : cellChains r s R ⟶ cellChains r' s' R}
    (h : Homotopy (φ ≫ cellToSingular R _)
      (cellToSingular R _ ≫ (singularChains R).map (TopCat.ofHom q))) :
    Postnikov.pull F M n ≫ (cohomologyIso r s M n).hom =
      (cohomologyIso r' s' M n).hom ≫ HomologicalComplex.homologyMap (cochainMap M φ) n := by
  have h₁ := cellCohomologyIso_naturality (M := M) h n
  have h₂ : (TopCat.isoOfHomeo (pointSetHomeomorph r s)).inv ≫ TopCat.ofHom F =
      TopCat.ofHom q ≫ (TopCat.isoOfHomeo (pointSetHomeomorph r' s')).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact TopCat.hom_ext (ContinuousMap.ext fun x => (hq x).symm)
  rw [cohomologyIso_hom, cohomologyIso_hom, Category.assoc, ← h₁, ← Category.assoc,
    ← Category.assoc, Postnikov.pull, ← TopCat.singularCohomologyMap_comp,
    ← TopCat.singularCohomologyMap_comp, h₂]

/-- Naturality of the comparison in homology, general form. -/
theorem homologyIso_comp_map {F : C(HomSp r s, HomSp r' s')}
    {q : C((homCells r s).pointSet, (homCells r' s').pointSet)}
    (hq : ∀ x, q (pointSetHomeomorph r s x) = pointSetHomeomorph r' s' (F x))
    {φ : cellChains r s R ⟶ cellChains r' s' R}
    (h : Homotopy (φ ≫ cellToSingular R _)
      (cellToSingular R _ ≫ (singularChains R).map (TopCat.ofHom q))) :
    (homologyIso r s R n).hom ≫
        HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom F)) n =
      HomologicalComplex.homologyMap φ n ≫ (homologyIso r' s' R n).hom := by
  have h₁ := cellHomologyIso_naturality h n
  have h₂ : (TopCat.isoOfHomeo (pointSetHomeomorph r s)).inv ≫ TopCat.ofHom F =
      TopCat.ofHom q ≫ (TopCat.isoOfHomeo (pointSetHomeomorph r' s')).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact TopCat.hom_ext (ContinuousMap.ext fun x => (hq x).symm)
  have h₃ : ∀ (r : V → V → Prop) (s : W → W → Prop), (homologyIso r s R n).hom =
      (cellHomologyIso R (homCells r s) n).hom ≫ HomologicalComplex.homologyMap
        ((singularChains R).map (TopCat.isoOfHomeo (pointSetHomeomorph r s)).inv) n :=
    fun _ _ => rfl
  have h₄ : (homologyIso r' s' R n).hom =
      (cellHomologyIso R (homCells r' s') n).hom ≫ HomologicalComplex.homologyMap
        ((singularChains R).map (TopCat.isoOfHomeo (pointSetHomeomorph r' s')).inv) n := rfl
  rw [h₃, h₄, Category.assoc, ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, h₂,
    Functor.map_comp, HomologicalComplex.homologyMap_comp, ← Category.assoc, ← h₁, Category.assoc]

/-! ### Homomorphisms of the second relations -/

section Map

omit [Fintype V] [Fintype W] [Fintype W'] [LinearOrder V] [LinearOrder W] in
theorem mapCell_mem_homCells (f : s →r s') :
    ∀ η ∈ homCells r s, mapCell V f η ∈ homCells r s' :=
  fun η hη => (HomCell.map f ⟨η, hη⟩).2

variable (r R) in
/-- The map of cellular chains given by a homomorphism `f : s → s'`. -/
def mapChains (f : s →r s') : cellChains r s R ⟶ cellChains r s' R :=
  mapChain R f (mapCell_mem_homCells f)

variable (r M) in
/-- The map of cellular cochains given by a homomorphism `f : s → s'`. -/
def mapCochains (f : s →r s') : cochains r s' M ⟶ cochains r s M :=
  mapCochain M f (mapCell_mem_homCells f)

omit [Fintype W] [Fintype W'] in
/-- The value on a cell `θ` is the value on the cell of the images of the factors, with the sign
`mapSign f θ`, or `0` if the dimension drops. -/
theorem mapCochains_f_apply (f : s →r s') (x : (homCells r s').Cell n → M)
    (θ : (homCells r s).Cell n) :
    ((mapCochains r M f).f n x : (homCells r s).Cell n → M) θ =
      mapSign f θ.1 • cochainValue x (mapCell V f θ.1) := mapCochain_f_apply _ x θ

omit [Fintype W] [Fintype W'] in
theorem mapCochains_f_apply_of_charTwo [CharP R 2] (f : s →r s') (x : (homCells r s').Cell n → M)
    (θ : (homCells r s).Cell n) :
    ((mapCochains r M f).f n x : (homCells r s).Cell n → M) θ =
      cochainValue x (mapCell V f θ.1) :=
  (mapCochains_f_apply f x θ).trans (neg_one_pow_smul_of_charTwo R _ _)

omit [Fintype W] in
theorem mapCochains_id : mapCochains r M (RelHom.id s) = 𝟙 (cochains r s M) :=
  (congrArg (cochainMap M) mapChain_id).trans cochainMap_id

omit [Fintype W] [Fintype W'] [Fintype W''] in
theorem mapCochains_comp (f : s →r s') (g : s' →r s'') :
    mapCochains r M (g.comp f) = mapCochains r M g ≫ mapCochains r M f :=
  (congrArg (cochainMap M) (mapChain_comp (mapCell_mem_homCells f) (mapCell_mem_homCells g)
    (mapCell_mem_homCells (g.comp f)))).trans (cochainMap_comp _ _)

/-- **Naturality in the second relation**: the map of singular cohomology given by `HomSp.map f` is
induced by the map `mapCochains f` of cellular cochains. -/
theorem pull_map (f : s →r s') :
    Postnikov.pull (map (r := r) f) M n ≫ (cohomologyIso r s M n).hom =
      (cohomologyIso r s' M n).hom ≫ HomologicalComplex.homologyMap (mapCochains r M f) n :=
  pull_comp_cohomologyIso (fun _ => rfl) (mapChainHomotopy R (mapCell_mem_homCells f))

theorem homologyIso_map (f : s →r s') :
    (homologyIso r s R n).hom ≫ HomologicalComplex.homologyMap
        ((singularChains R).map (TopCat.ofHom (map (r := r) f))) n =
      HomologicalComplex.homologyMap (mapChains r R f) n ≫ (homologyIso r s' R n).hom :=
  homologyIso_comp_map (fun _ => rfl) (mapChainHomotopy R (mapCell_mem_homCells f))

end Map

/-! ### Injective homomorphisms of the first relations -/

section Comap

omit [Fintype V] [Fintype V'] [Fintype W] [LinearOrder V] [LinearOrder V'] [LinearOrder W] in
theorem comapCell_mem_homCells (g : r →r r') :
    ∀ η ∈ homCells r' s, comapCell g W η ∈ homCells r s :=
  fun η hη => (HomCell.comap g ⟨η, hη⟩).2

variable (s R) in
/-- The map of cellular chains given by an injective homomorphism `g : r → r'`. -/
def comapChains (g : r →r r') (hg : Function.Injective g) :
    cellChains r' s R ⟶ cellChains r s R :=
  comapChain R g hg (comapCell_mem_homCells g)

variable (s M) in
/-- The map of cellular cochains given by an injective homomorphism `g : r → r'`. -/
def comapCochains (g : r →r r') (hg : Function.Injective g) :
    cochains r s M ⟶ cochains r' s M :=
  comapCochain M g hg (comapCell_mem_homCells g)

omit [Fintype W] in
/-- The value on a cell `θ` is the value on the cell with the factors `θ (g v)`, with the sign
`comapSign g θ` of the permutation of the factors, or `0` if the dimension drops. -/
theorem comapCochains_f_apply (g : r →r r') (hg : Function.Injective g)
    (x : (homCells r s).Cell n → M) (θ : (homCells r' s).Cell n) :
    ((comapCochains s M g hg).f n x : (homCells r' s).Cell n → M) θ =
      comapSign g θ.1 • cochainValue x (comapCell g W θ.1) := comapCochain_f_apply hg _ x θ

omit [Fintype W] in
theorem comapCochains_f_apply_of_charTwo [CharP R 2] (g : r →r r') (hg : Function.Injective g)
    (x : (homCells r s).Cell n → M) (θ : (homCells r' s).Cell n) :
    ((comapCochains s M g hg).f n x : (homCells r' s).Cell n → M) θ =
      cochainValue x (comapCell g W θ.1) :=
  (comapCochains_f_apply g hg x θ).trans (neg_one_pow_smul_of_charTwo R _ _)

omit [Fintype W] in
theorem comapCochains_id :
    comapCochains s M (RelHom.id r) Function.injective_id = 𝟙 (cochains r s M) :=
  (congrArg (cochainMap M) comapChain_id).trans cochainMap_id

omit [Fintype W] in
theorem comapCochains_comp (g : r →r r') (hg : Function.Injective g) (g' : r' →r r'')
    (hg' : Function.Injective g') :
    comapCochains s M (g'.comp g) (hg'.comp hg) =
      comapCochains s M g hg ≫ comapCochains s M g' hg' :=
  (congrArg (cochainMap M) (comapChain_comp hg' hg (comapCell_mem_homCells g')
    (comapCell_mem_homCells g))).trans (cochainMap_comp _ _)

/-- **Naturality in the first relation**: the map of singular cohomology given by `HomSp.comap g`
for an injective homomorphism `g` is induced by the map `comapCochains g` of cellular cochains. -/
theorem pull_comap (g : r →r r') (hg : Function.Injective g) :
    Postnikov.pull (comap (s := s) g) M n ≫ (cohomologyIso r' s M n).hom =
      (cohomologyIso r s M n).hom ≫ HomologicalComplex.homologyMap (comapCochains s M g hg) n :=
  pull_comp_cohomologyIso (fun _ => rfl) (comapChainHomotopy R hg (comapCell_mem_homCells g))

theorem homologyIso_comap (g : r →r r') (hg : Function.Injective g) :
    (homologyIso r' s R n).hom ≫ HomologicalComplex.homologyMap
        ((singularChains R).map (TopCat.ofHom (comap (s := s) g))) n =
      HomologicalComplex.homologyMap (comapChains s R g hg) n ≫ (homologyIso r s R n).hom :=
  homologyIso_comp_map (fun _ => rfl) (comapChainHomotopy R hg (comapCell_mem_homCells g))

end Comap

/-! ### Involutions of the first relation -/

section Involution

variable (γ : RelInvolution r)

variable (s R) in
/-- The involution of the cellular chains given by an involution `γ` of the first relation. -/
def flipChains : cellChains r s R ⟶ cellChains r s R :=
  comapChains s R γ.toRelHom γ.involutive.injective

variable (s M) in
/-- The involution of the cellular cochains given by an involution `γ` of the first relation. -/
def flipCochains : cochains r s M ⟶ cochains r s M :=
  comapCochains s M γ.toRelHom γ.involutive.injective

omit [Fintype W] in
@[simp] theorem flipChains_comp_self : flipChains s R γ ≫ flipChains s R γ = 𝟙 _ := by
  have h : (γ.toRelHom : V → V) ∘ γ.toRelHom = id := funext γ.apply_apply
  have h₁ := comapChain_comp (R := R) γ.involutive.injective γ.involutive.injective
    (comapCell_mem_homCells (s := s) γ.toRelHom) (comapCell_mem_homCells (s := s) γ.toRelHom)
  refine h₁.symm.trans (Eq.trans ?_ comapChain_id)
  congr 1

omit [Fintype W] in
/-- The square of the involution is the identity. -/
@[simp] theorem flipCochains_comp_self : flipCochains s M γ ≫ flipCochains s M γ = 𝟙 _ :=
  (cochainMap_comp _ _).symm.trans
    ((congrArg (cochainMap M) (flipChains_comp_self γ)).trans cochainMap_id)

omit [Fintype W] in
/-- The value on a cell `θ` is the value on the cell `θ ∘ γ` with the sign `comapSign γ θ` of the
permutation of the factors. -/
theorem flipCochains_f_apply (x : (homCells r s).Cell n → M) (θ : (homCells r s).Cell n) :
    ((flipCochains s M γ).f n x : (homCells r s).Cell n → M) θ =
      comapSign γ θ.1 • cochainValue x (comapCell γ W θ.1) :=
  comapCochains_f_apply γ.toRelHom _ x θ

/-- **The action of `ℤ/2`**: the map of singular cohomology given by the action of `-1` on the space
`Hom(r, s)`, the map `x ↦ x ∘ γ`, is induced by the involution of the cellular cochains. -/
theorem pull_flip :
    Postnikov.pull (comap (s := s) γ.toRelHom) M n ≫ (cohomologyIso r s M n).hom =
      (cohomologyIso r s M n).hom ≫ HomologicalComplex.homologyMap (flipCochains s M γ) n :=
  pull_comap γ.toRelHom γ.involutive.injective

omit [Fintype W] [Fintype W'] in
/-- The involution commutes with the maps given by homomorphisms of the second relations. -/
theorem flipCochains_comp_mapCochains (f : s →r s') :
    flipCochains s' M γ ≫ mapCochains r M f = mapCochains r M f ≫ flipCochains s M γ := by
  refine (cochainMap_comp _ _).symm.trans (Eq.trans ?_ (cochainMap_comp _ _))
  exact congrArg (cochainMap M) (mapChain_comp_comapChain _ _ _ _ _)

end Involution

end HomComplex.HomSp

end TopComb
