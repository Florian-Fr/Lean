module

public import TopComb.HomPlus.Cohomology
public import TopComb.HomPlus.FirstDifferential

/-!
# The spectral sequence from the complexes `Hom(T[S], G)` to `Hom₊(T, G)`

This file states the results on the filtration of the cochains of `Hom₊(r, s)` by the support
(`JoinComplex.suppSS`) for two relations `r` and `s` on finite linearly ordered sets `V` and `W`, in
terms of the complexes `Hom(r|_S, s)` of the restrictions of `r` to the subsets `S` of `V`.

* `homPlusSS r s M`: the filtration of the cochain complex of `Hom₊(r, s)` with coefficients in `M`.
* `homPlusGrEquiv`: the graded pieces of the filtration, as cochain complexes.
* `homPlusZerothPageEquiv`: `E₀^{p,q} ≅ ∏_S C^q(Hom(r|_S, s); M)`, the product over the sets `S`
  with `p + 1` elements.
* `homPlusFirstPageEquiv`: `E₁^{p,q} ≅ ∏_S H^q(Hom(r|_S, s); M)`, with the singular cohomology of
  the spaces `HomSp`.
* `homPlusFirstPageEquiv_d`: the first differential
  `d₁(ξ)_S = ∑_{v ∈ S} (-1)^{|{u ∈ S | u < v}| + p + q + 1} i_v^*(ξ_{S ∖ v})`, where `i_v^*` is
  induced by the restriction of maps `Hom(r|_S, s) → Hom(r|_{S ∖ v}, s)`;
  `homPlusFirstPageEquiv_d_of_charTwo`: the formula without signs in characteristic `2`.
* `homPlusConvergence`: for `k ≥ |V|`, `p < k` the entries `E_k^{p,q}` are the graded pieces of the
  filtration of `H^{p+q}(Hom₊(r, s); M)`; `homPlusAbutmentEquiv`: this is the singular cohomology of
  the realization, if `r` has no loops.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.2.1,
  pp. 354–356.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory TopComb.JoinComplex

namespace TopComb

universe u

/-! ### Equal complexes -/

section Congr

variable {V V' W : Type u} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V']
  [LinearOrder W] {R : Type u} [CommRing R]

variable (R) in
/-- The cochain complexes of two equal complexes of products of simplices. -/
def cellCochainCongr {K K' : ProductComplex V W} (h : K = K') (M : ModuleCat.{u} R) :
    ProductComplex.cellCochainComplex R K M ≅ ProductComplex.cellCochainComplex R K' M :=
  eqToIso (congrArg (ProductComplex.cellCochainComplex R · M) h)

theorem cellCochainCongr_hom_f_apply {K K' : ProductComplex V W} (h : K = K')
    {M : ModuleCat.{u} R} {n : ℕ} (x : K.Cell n → M) (η : K'.Cell n) :
    (((cellCochainCongr R h M).hom.f n x : K'.Cell n → M)) η = x ⟨η.1, h ▸ η.2.1, η.2.2⟩ := by
  subst h
  rfl

theorem comapCochain_comp_cellCochainCongr {K K' : ProductComplex V' W} {L L' : ProductComplex V W}
    (hK : K = K') (hL : L = L') (M : ModuleCat.{u} R) {g : V → V'} (hg : Function.Injective g)
    (h : ∀ η ∈ K, ProductComplex.comapCell g W η ∈ L)
    (h' : ∀ η ∈ K', ProductComplex.comapCell g W η ∈ L') :
    ProductComplex.comapCochain M g hg h ≫ (cellCochainCongr R hK M).hom =
      (cellCochainCongr R hL M).hom ≫ ProductComplex.comapCochain M g hg h' := by
  subst hK hL
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Congr

/-! ### The spectral sequence -/

variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W] {r : V → V → Prop}
  {s : W → W → Prop} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {p q : ℕ}

variable (r) in
/-- The restriction of a relation to a finite set. -/
abbrev relOn (S : Finset V) : S → S → Prop := fun a b => r a b

variable (r) in
/-- The inclusion of `S` into `S'` as a homomorphism of the restrictions of `r`. -/
def relOnIncl {S S' : Finset V} (h : S ⊆ S') : relOn r S →r relOn r S' := ⟨suppIncl h, id⟩

omit [Fintype V] in
theorem relOnIncl_injective {S S' : Finset V} (h : S ⊆ S') :
    Function.Injective (relOnIncl r h) := (strictMono_suppIncl h).injective

variable (r s M) in
/-- The filtration by the support of the cochain complex of `Hom₊(r, s)` with coefficients in `M`,
extended by zero to the degrees in `ℤ`. -/
abbrev homPlusSS : CochainFiltration ((cochainComplex R (homPlusCells r s) M).extend
    ComplexShape.embeddingUpNat) := suppSS R (homPlusCells r s) M

variable (r s M) in
/-- The cochain complexes of `Hom(r|_S, s)` as they occur in the filtration. -/
def suppHomIso (S : Finset V) :
    suppCochains R (homPlusCells r s) M S ≅ HomComplex.HomSp.cochains (relOn r S) s M :=
  cellCochainCongr R (fullCells_onSupport_homPlusCells r s S) M

omit [Fintype V] in
theorem suppComap_comp_suppHomIso {S S' : Finset V} (h : S ⊆ S') :
    suppComap R (homPlusCells r s) M h ≫ (suppHomIso r s M S').hom = (suppHomIso r s M S).hom ≫
      HomComplex.HomSp.comapCochains s M (relOnIncl r h) (relOnIncl_injective h) :=
  comapCochain_comp_cellCochainCongr (fullCells_onSupport_homPlusCells r s S')
    (fullCells_onSupport_homPlusCells r s S) M _ _ _

variable (r s M p q) in
/-- **The graded pieces**: `F^p C^{q+p} / F^{p+1} C^{q+p}` is isomorphic to the product of the
modules `C^q(Hom(r|_S, s); M)` over the sets `S` with `p + 1` elements. -/
def homPlusGrEquiv : (suppFiltration R (homPlusCells r s) M p (q + p) ⧸
      (suppFiltration R (homPlusCells r s) M (p + 1) (q + p)).submoduleOf
        (suppFiltration R (homPlusCells r s) M p (q + p))) ≃ₗ[R]
    ∀ S : SuppSets V p, (homCells (relOn r S.1) s).Cell q → M :=
  grEquiv R (homPlusCells r s) M p q ≪≫ₗ LinearEquiv.piCongrRight fun S =>
    ((HomologicalComplex.eval _ _ q).mapIso (suppHomIso r s M S.1)).toLinearEquiv

/-- The component for the set `S` of the class of a cochain `f ∈ F^p` maps a cell `η` of
`Hom(r|_S, s)` to `(-1)^{c(η)} f(η)`. -/
theorem homPlusGrEquiv_mk (f : suppFiltration R (homPlusCells r s) M p (q + p))
    (S : SuppSets V p) (η : (homCells (relOn r S.1) s).Cell q)
    (η' : (homPlusCells r s).Cell (q + p)) (h : η'.1 = zeroExt S.1 fun v => (η.1 v).1) :
    homPlusGrEquiv r s M p q (Submodule.Quotient.mk f) S η =
      (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) •
        (f.1 : (homPlusCells r s).Cell (q + p) → M) η' := by
  refine (cellCochainCongr_hom_f_apply (fullCells_onSupport_homPlusCells r s S.1) _ η).trans ?_
  obtain ⟨η', h₁⟩ := η'
  obtain rfl : η' = _ := h
  rfl

/-- The isomorphisms of the graded pieces commute with the coboundaries. -/
theorem homPlusGrEquiv_coboundary (f : suppFiltration R (homPlusCells r s) M p (q + p))
    (f' : suppFiltration R (homPlusCells r s) M p (q + 1 + p))
    (h : (cochainComplex R (homPlusCells r s) M).d (q + p) (q + 1 + p) f.1 = f'.1)
    (S : SuppSets V p) :
    homPlusGrEquiv r s M p (q + 1) (Submodule.Quotient.mk f') S =
      ProductComplex.cellCoboundary R (homCells (relOn r S.1) s) M q
        (homPlusGrEquiv r s M p q (Submodule.Quotient.mk f) S) := by
  have h₁ := cellCoboundary_entryMap f.2 S
  rw [h] at h₁
  refine (congrArg ((suppHomIso r s M S.1).hom.f (q + 1)).hom h₁).symm.trans ?_
  refine (congrArg ((suppHomIso r s M S.1).hom.f (q + 1)).hom
    (ProductComplex.cellCochainComplex_d_apply _)).symm.trans ?_
  exact (ConcreteCategory.congr_hom ((suppHomIso r s M S.1).hom.comm q (q + 1)) _).symm.trans
    (ProductComplex.cellCochainComplex_d_apply _)

variable (r s M p q) in
/-- **The page `E₀`**: `E₀^{p,q} ≅ ∏_S C^q(Hom(r|_S, s); M)`, the product over the sets `S` with
`p + 1` elements. -/
def homPlusZerothPageEquiv :
    ((homPlusSS r s M).spectralSequence.page 0).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ∀ S : SuppSets V p, (homCells (relOn r S.1) s).Cell q → M :=
  zerothPageEquiv R (homPlusCells r s) M p q ≪≫ₗ LinearEquiv.piCongrRight fun S =>
    ((HomologicalComplex.eval _ _ q).mapIso (suppHomIso r s M S.1)).toLinearEquiv

/-- The component for the set `S` of the element of `E₀^{p,q}` represented by a cochain `x ∈ F^p`
maps a cell `η` of `Hom(r|_S, s)` to `(-1)^{c(η)} x(η)`. -/
theorem homPlusZerothPageEquiv_natClass (hn : (p : ℤ) + q = (q + p : ℕ))
    (x : CochainFiltration.natZ (suppFiltration R (homPlusCells r s) M) 0 p (q + p))
    (S : SuppSets V p) (η : (homCells (relOn r S.1) s).Cell q)
    (η' : (homPlusCells r s).Cell (q + p)) (h : η'.1 = zeroExt S.1 fun v => (η.1 v).1) :
    homPlusZerothPageEquiv r s M p q
        (CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration le_rfl hn x) S η =
      (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) •
        (x.1 : (homPlusCells r s).Cell (q + p) → M) η' := by
  refine (cellCochainCongr_hom_f_apply (fullCells_onSupport_homPlusCells r s S.1) _ η).trans ?_
  refine (congrFun (congrFun (zerothPageEquiv_natClass hn x) S) _).trans ?_
  obtain ⟨η', h₁⟩ := η'
  obtain rfl : η' = _ := h
  rfl

variable [Fintype W]

variable (r s M q) in
/-- The cohomology of the complexes that occur in the filtration is the singular cohomology of the
spaces `HomSp`. -/
def suppHomologyIso (S : Finset V) :
    (suppCochains R (homPlusCells r s) M S).homology q ≅
      Postnikov.H (HomComplex.HomSp (relOn r S) s) M q :=
  (HomologicalComplex.homologyFunctor _ _ q).mapIso (suppHomIso r s M S) ≪≫
    (HomComplex.HomSp.cohomologyIso (relOn r S) s M q).symm

omit [Fintype V] in
theorem homologyMap_suppComap_comp_suppHomologyIso {S S' : Finset V} (h : S ⊆ S') :
    HomologicalComplex.homologyMap (suppComap R (homPlusCells r s) M h) q ≫
        (suppHomologyIso r s M q S').hom =
      (suppHomologyIso r s M q S).hom ≫
        Postnikov.pull (HomComplex.HomSp.comap (s := s) (relOnIncl r h)) M q := by
  have h₁ := HomComplex.HomSp.pull_comap (s := s) (M := M) (n := q) (relOnIncl r h)
    (relOnIncl_injective h)
  have h₂ := congrArg (fun φ => HomologicalComplex.homologyMap φ q)
    (suppComap_comp_suppHomIso (r := r) (s := s) (M := M) h)
  simp only [HomologicalComplex.homologyMap_comp] at h₂
  simp only [suppHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc]
  rw [← Category.assoc, h₂, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]

variable (r s M p q) in
/-- **The page `E₁`**: `E₁^{p,q} ≅ ∏_S H^q(Hom(r|_S, s); M)`, the product over the sets `S` with
`p + 1` elements, with singular cohomology. -/
def homPlusFirstPageEquiv :
    ((homPlusSS r s M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ∀ S : SuppSets V p, Postnikov.H (HomComplex.HomSp (relOn r S.1) s) M q :=
  firstPageEquiv R (homPlusCells r s) M p q ≪≫ₗ LinearEquiv.piCongrRight fun S =>
    (suppHomologyIso r s M q S.1).toLinearEquiv

/-- **The first differential.** On the entries `E₁^{p,q} ≅ ∏_S H^q(Hom(r|_S, s); M)` the
differential `d₁` maps a family `ξ` to the family with the components
`∑_{v ∈ S} (-1)^{|{u ∈ S | u < v}| + p + q + 1} i_v^*(ξ_{S ∖ v})`, where `i_v^*` is induced by the
restriction of maps from `S` to `S ∖ v`. -/
theorem homPlusFirstPageEquiv_d
    (ξ : ((homPlusSS r s M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
    (S : SuppSets V (p + 1)) :
    homPlusFirstPageEquiv r s M (p + 1) q (((homPlusSS r s M).spectralSequence.page 1).d
        ((p : ℤ), (q : ℤ)) (((p + 1 : ℕ) : ℤ), (q : ℤ)) ξ) S =
      ∑ v : S.1, firstSign p q S v •
        Postnikov.pull (HomComplex.HomSp.comap (s := s) (relOnIncl r (S.erase_subset v))) M q
          (homPlusFirstPageEquiv r s M p q ξ (S.erase v)) := by
  refine (congrArg (suppHomologyIso r s M q S.1).toLinearEquiv (firstPageEquiv_d ξ S)).trans ?_
  rw [map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_zsmul]
  exact congrArg _ (ConcreteCategory.congr_hom
    (homologyMap_suppComap_comp_suppHomologyIso (r := r) (s := s) (M := M) (q := q)
      (S.erase_subset v)) _)

/-- The first differential for a ring of characteristic `2`: the sum of the restriction maps. -/
theorem homPlusFirstPageEquiv_d_of_charTwo [CharP R 2]
    (ξ : ((homPlusSS r s M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)))
    (S : SuppSets V (p + 1)) :
    homPlusFirstPageEquiv r s M (p + 1) q (((homPlusSS r s M).spectralSequence.page 1).d
        ((p : ℤ), (q : ℤ)) (((p + 1 : ℕ) : ℤ), (q : ℤ)) ξ) S =
      ∑ v : S.1, Postnikov.pull
        (HomComplex.HomSp.comap (s := s) (relOnIncl r (S.erase_subset v))) M q
          (homPlusFirstPageEquiv r s M p q ξ (S.erase v)) :=
  (homPlusFirstPageEquiv_d ξ S).trans
    (sum_congr rfl fun _ _ => ProductComplex.neg_one_pow_smul_of_charTwo R _ _)

omit [Fintype W] in
/-- The filtration is finite: `F^0 = C` and `F^{|V|} = 0`. -/
theorem isFiniteBetween_homPlusSS :
    (homPlusSS r s M).IsFiniteBetween 0 (Fintype.card V - 1) := isFiniteBetween_suppSS

variable (r s M p q) in
/-- **Convergence**: for `k ≥ |V|` and `p < k` the entry `E_k^{p,q}` is isomorphic to the graded
piece `F^p H^{p+q} / F^{p+1} H^{p+q}` of the cohomology of `Hom₊(r, s)`. For `p ≥ |V|` all entries
are zero (`JoinComplex.subsingleton_page_suppSS`). -/
def homPlusConvergence (k : ℤ) (hk₀ : 0 ≤ k) (hk : (Fintype.card V : ℤ) ≤ k) (hp : (p : ℤ) < k) :
    ((homPlusSS r s M).spectralSequence.page k hk₀).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ((homPlusSS r s M).homologySub p (p + q) ⧸
        ((homPlusSS r s M).homologySub (p + 1) (p + q)).submoduleOf
          ((homPlusSS r s M).homologySub p (p + q))) :=
  isFiniteBetween_homPlusSS.gradedEquiv k hk₀ p q (p + q) rfl (by omega) (by omega)

variable (r s M) in
/-- The cohomology to which the spectral sequence converges is the singular cohomology of the
realization of `Hom₊(r, s)`. -/
def homPlusAbutmentEquiv [Std.Irrefl r] (n : ℕ) :
    ((cochainComplex R (homPlusCells r s) M).extend ComplexShape.embeddingUpNat).homology (n : ℤ)
      ≃ₗ[R] Postnikov.H (homPlusComplex r s).Realization M n :=
  homologyExtendEquiv ComplexShape.embeddingUpNat _ rfl ≪≫ₗ
    (homPlusCohomologyIso r s M n).symm.toLinearEquiv

end TopComb
