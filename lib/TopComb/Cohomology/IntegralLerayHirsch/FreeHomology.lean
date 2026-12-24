module

public import Mathlib.Algebra.Module.PID
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TopComb.LocalizationFamilies.GeneratorModules
public import TopComb.RelativeLerayHirsch.ConePair

/-!
# Finitely generated homology and free cohomology over a principal ideal domain

Let `k` be a principal ideal domain.

* `TopComb.isTorsionFree_singularHomology`: if `Hₙ(X; k)` is finitely generated and `Hⁿ⁺¹(X; k)` is
  torsion free, then `Hₙ(X; k)` is torsion free.
* `TopComb.finite_singularHomology_cone`: if the relative homology of `(F, A)` is finitely
  generated, so is the homology of the space `F ∪ CA`.

They verify the hypotheses of the Künneth theorem in the proof of the Leray–Hirsch theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set AlgebraicTopology

namespace TopComb

/-- A nonzero torsion element of a finitely generated module over a principal ideal domain has a
nonzero image under some map to `k/(b)`, `b ≠ 0`. -/
theorem exists_quotient_hom_ne_zero {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
    {H : Type} [AddCommGroup H] [Module k H] [Module.Finite k H] {x : H} (hx : x ≠ 0) {a : k}
    (ha : a ≠ 0) (hax : a • x = 0) :
    ∃ b : k, b ≠ 0 ∧ ∃ g : H →ₗ[k] k ⧸ Ideal.span {b}, g x ≠ 0 := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨φ⟩⟩ := Module.equiv_free_prod_directSum (R := k) (M := H)
  have h0 : φ x ≠ 0 := (LinearEquiv.map_ne_zero_iff φ).2 hx
  have h1 : a • φ x = 0 := by rw [← map_smul, hax, map_zero]
  have h2 : (φ x).1 = 0 := (smul_eq_zero.1 (congrArg Prod.fst h1)).resolve_left ha
  have h3 : (φ x).2 ≠ 0 := fun h ↦ h0 (Prod.ext h2 h)
  obtain ⟨i, hi⟩ : ∃ i, (φ x).2 i ≠ 0 := by
    by_contra! h
    exact h3 (DFinsupp.ext h)
  exact ⟨p i ^ e i, pow_ne_zero _ (hp i).ne_zero,
    (DirectSum.component k ι _ i).comp ((LinearMap.snd k _ _).comp φ.toLinearMap), hi⟩

variable {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]

/-- The coefficient sequence `0 → k → k → k/(b) → 0`. -/
def divisionSequence (b : k) : ShortComplex (ModuleCat.{0} k) :=
  ShortComplex.mk (b • 𝟙 (ModuleCat.of k k))
    (ModuleCat.ofHom (Submodule.mkQ (Ideal.span {b})) : _ ⟶ ModuleCat.of k (k ⧸ Ideal.span {b}))
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2
      (Ideal.mem_span_singleton'.2 ⟨x, mul_comm _ _⟩)))

omit [IsPrincipalIdealRing k] in
theorem shortExact_divisionSequence {b : k} (hb : b ≠ 0) : (divisionSequence b).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    exact ⟨y, (mul_comm _ _).trans hy⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 fun x y h ↦
    mul_left_cancel₀ (M₀ := k) (a := b) (b := x) (c := y) hb h
  epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-- If `Hₙ(X; k)` is finitely generated and `Hⁿ⁺¹(X; k)` is torsion free, then `Hₙ(X; k)` is torsion
free. -/
theorem isTorsionFree_singularHomology (X : TopCat.{0}) (n : ℕ)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj X)]
    (h : ∀ (b : k) (y : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (n + 1)),
      b ≠ 0 → b • y = 0 → y = 0) :
    Module.IsTorsionFree k
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj X) := by
  refine Module.isTorsionFree_iff_smul_eq_zero.2 fun a x hax ↦ ?_
  by_contra! hc
  obtain ⟨b, hb, g, hg⟩ := exists_quotient_hom_ne_zero hc.2 hc.1 hax
  have hS := shortExact_divisionSequence hb
  obtain ⟨y, hy⟩ := X.singularKronecker_surjective (R := ModuleCat.of k k)
    (M := ModuleCat.of k (k ⧸ Ideal.span {b})) n (ModuleCat.ofHom g)
  have h1 : X.singularCohomologyBockstein (ModuleCat.of k k) k hS n (n + 1) rfl y = 0 :=
    h b _ hb ((coefficientMap_smul_id X b (n + 1) _).symm.trans (ConcreteCategory.congr_hom
      (X.singularCohomologyBockstein_comp (ModuleCat.of k k) k hS n (n + 1) rfl) y))
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (X.singularCohomology_exact_coefficient₃ (ModuleCat.of k k) k hS n (n + 1) rfl) y h1
  have h2 := X.singularKronecker_coefficient_naturality k (divisionSequence b).g n z
  let c : (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj X) →ₗ[k] k :=
    (X.singularKronecker k n z).hom
  have h3 : g x = Submodule.mkQ (Ideal.span {b}) (c x) :=
    (ConcreteCategory.congr_hom (hy.symm.trans
      ((congrArg (X.singularKronecker k n) hz.symm).trans h2)) x)
  have h4 : a * c x = 0 := by rw [← smul_eq_mul, ← map_smul, hax, map_zero]
  exact hg (by rw [h3, (mul_eq_zero.1 h4).resolve_left hc.1, map_zero])

section Cone

open ConePair

omit [IsDomain k] [IsPrincipalIdealRing k] in
/-- A map of pairs that consists of homotopy equivalences induces isomorphisms in homology. -/
theorem isIso_singularHomologyMap_of_homotopyEquivs {P P' : TopPair.{0}} (f : P ⟶ P')
    (e : ContinuousMap.HomotopyEquiv P.fst P'.fst) (he : TopPair.Hom.fst f = TopCat.ofHom e.toFun)
    (e' : ContinuousMap.HomotopyEquiv P.snd P'.snd)
    (he' : TopPair.Hom.snd f = TopCat.ofHom e'.toFun) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap f (ModuleCat.of k k) n) := by
  have h {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) (m : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) (ModuleCat.of k k) m) :=
    (e.singularHomologyIso_hom (ModuleCat.of k k) m).subst (motive := fun f ↦ IsIso f)
      (e.singularHomologyIso (ModuleCat.of k k) m).isIso_hom
  exact TopPair.isIso_singularHomologyMap_of_isIso _ f n (he ▸ h e n) (he' ▸ h e' n)
    (fun m _ ↦ he ▸ h e m) fun m _ ↦ he' ▸ h e' m

variable {F : TopCat.{0}} (A : Set F) (n : ℕ)

omit [IsDomain k] [IsPrincipalIdealRing k] in
theorem isIso_singularHomologyMap_awayProj : IsIso (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (awayProj A) mapsTo_awayProj) (ModuleCat.of k k) n) :=
  isIso_singularHomologyMap_of_homotopyEquivs _ (awayEquiv A) (TopPair.ofSubsetMap_fst _ _)
    (awayTipEquiv A) (TopCat.ext fun p ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ p)) n

omit [IsDomain k] [IsPrincipalIdealRing k] in
theorem isIso_singularHomologyMap_awayIncl : IsIso (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (awayIncl A) (mapsTo_awayIncl A)) (ModuleCat.of k k) n) := by
  have hfst := TopPair.ofSubsetMap_fst (awayIncl A) (mapsTo_awayIncl A)
  refine TopPair.isIso_singularHomologyMap_of_open_cover _ _ (by
      rw [hfst]
      exact Topology.IsEmbedding.subtypeVal) (fun x hx ↦ ?_)
    (fun b : Bool ↦ bif b then tip A else away A) (fun b ↦ ?_) ?_ (fun b ↦ ?_) n
  · rw [TopPair.range_ofSubset_map] at hx ⊢
    rw [hfst] at hx
    exact hx
  · cases b
    exacts [isOpen_away A, isOpen_tip A]
  · refine eq_univ_of_forall fun p ↦ mem_iUnion.2 ?_
    by_cases h : ConePair.Cone.height p < 1
    · exact ⟨true, h⟩
    · exact ⟨false, one_pos.trans_le (not_lt.1 h)⟩
  · cases b
    · rw [hfst]
      exact Or.inr fun p hp ↦ ⟨⟨p, hp⟩, rfl⟩
    · exact Or.inl TopPair.range_ofSubset_map.ge

omit [IsDomain k] in
/-- If `Hₙ(F, A; k)` is finitely generated, so is the `n`-th homology of `F ∪ CA`. -/
theorem finite_singularHomology_cone
    [Module.Finite k ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} k)
      (ModuleCat.of k k) n)] :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj (ConePair.Cone A)) := by
  have h1 := isIso_singularHomologyMap_awayProj (k := k) A n
  have h2 := isIso_singularHomologyMap_awayIncl (k := k) A n
  have h3 : Module.Finite k ((TopPair.ofSubset (tip A)).singularHomology (C := ModuleCat.{0} k)
      (ModuleCat.of k k) n) :=
    Module.Finite.equiv ((asIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (awayProj A)
      mapsTo_awayProj) (ModuleCat.of k k) n)).symm ≪≫ asIso (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (awayIncl A) (mapsTo_awayIncl A)) (ModuleCat.of k k) n)).toLinearEquiv
  let P := TopPair.ofSubset (tip A)
  have : ContractibleSpace P.snd := contractibleSpace_tip A
  have h4 : Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj P.snd) := inferInstance
  have hex := (P.singularHomology_exact_space (ModuleCat.of k k) n).moduleCat_range_eq_ker
  have h5 := isNoetherian_of_isNoetherianRing_of_finite k (((singularHomologyFunctor
    (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj P.snd)
  have h6 := isNoetherian_of_isNoetherianRing_of_finite k (P.singularHomology
    (C := ModuleCat.{0} k) (ModuleCat.of k k) n)
  have h7 : IsNoetherian k (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj (ConePair.Cone A)) :=
    @isNoetherian_of_range_eq_ker k _ _ _ _ _ _ _ _ _ _ h5 h6 _ _ hex
  exact Module.IsNoetherian.finite k _

end Cone

end TopComb
