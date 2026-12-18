module

public import TopComb.Cohomology.CapCoverComparison
public import TopComb.Cohomology.DualitySmallOverlap
public import TopComb.Cohomology.SingularComplementRepresentative
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris

@[expose] public section

/-! # Mayer–Vietoris compatibility for compact-support cap duality -/

noncomputable section

open AlgebraicTopology CategoryTheory Limits HomologicalComplex Module MonoidalCategory
  TauCeti TopCat Topology TopologicalSpace
open scoped TopologicalSpace

namespace TopComb

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

private theorem linearInt_eq (C : Type*) [Category C] [Preadditive C] (l l' : Linear ℤ C) : l = l' := by
  cases l with
  | mk m hc hd =>
    cases l' with
    | mk m' hc' hd' =>
      have he : m = m' := funext fun X => funext fun Y => Subsingleton.elim _ _
      subst m'
      rfl

private theorem moduleCat_linearInt_eq :
    (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ)) = Linear.preadditiveIntLinear :=
  linearInt_eq _ _ _

set_option maxHeartbeats 1000000 in
/-- On a class supported in a union of two compact sets in the two members
of an open cover, the homological boundary of its cap class is the signed
cap class of the relative cohomological boundary restricted to the overlap. -/
theorem dualityMap_mayerVietorisδ_of_compact_union
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {U V : Set (TopCat.of M)} [ChartedSpace E ↥(U ∩ V)]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {K L : Set (TopCat.of M)} (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (F : ModuleCat.{0} ℤ) (p q : ℕ)
    (o : HomologicalOrientation M E (p + q + 1)) (hn : finrank ℝ E = p + q + 1)
    (a : (TopPair.ofSubset (K ∪ L)ᶜ).singularCohomology ℤ₀ ℤ F p) :
    let W := U ∩ V
    let hW := hU.inter hV
    let D : Set W := Subtype.val ⁻¹' (K ∩ L)
    let hD : IsCompact D := isCompact_preimage_subtypeVal_of_subset (hK.inter hL)
      (fun _ hx => ⟨hKU hx.1, hLV hx.2⟩)
    TopCat.mayerVietorisδ F hU hV hUV (q + 1) q rfl
        (o.dualityMap hn F p (q + 1) (by omega)
          (compactSupportCohomologyι p ⟨K ∪ L, hK.union hL⟩ a)) =
      -((-1 : ℤ) ^ p) •
        ((o.comap (j := ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal).dualityMap hn F (p + 1) q
          (by omega)
          (compactSupportCohomologyι (p + 1) ⟨D, hD⟩
            (TopPair.singularCohomologyMap (TopPair.excisionMap W (K ∩ L)ᶜ) (p + 1)
              (singularCohomologyComplMayerVietorisδ ℤ₀ ℤ F hK.isClosed hL.isClosed p (p + 1) rfl a)))) := by
  intro W hW D hD
  let X := TopCat.of M
  let P := TopPair.ofSubset (K ∪ L)ᶜ
  let C : Compacts X := ⟨K ∪ L, hK.union hL⟩
  let CW : Compacts (TopCat.of W) := ⟨D, hD⟩
  let n := p + q
  let A : Set W := Subtype.val ⁻¹' Kᶜ
  let B : Set W := Subtype.val ⁻¹' Lᶜ
  let Q := ((TopCat.of W).smallSingularSubcomplex ![A, B]).pair
  have hAB : A ∪ B ⊆ Dᶜ := fun _ hx => hx.elim (fun h hz => h hz.1) (fun h hz => h hz.2)
  let δa := TopPair.singularCohomologyMap (R := ℤ₀) (k := ℤ) (M := F)
    (TopPair.excisionMap W (K ∩ L)ᶜ) (p + 1)
      (singularCohomologyComplMayerVietorisδ ℤ₀ ℤ F hK.isClosed hL.isClosed p (p + 1) rfl a)
  let oW := o.comap (j := ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal
  have hcochain := @exists_singularCohomologyComplMayerVietorisδ_small_representative
    X ℤ _ ℤ₀ F K L hK.isClosed hL.isClosed W p
  rw [moduleCat_linearInt_eq] at hcochain
  obtain ⟨φ, α, β, ha, hφ, hα, hβ, hdα, _, ψ, hψ, hδa⟩ := hcochain a
  obtain ⟨x, y, w, z, hz, hμ⟩ := exists_relativeHomology_split_of_two_open_members
    ℤ₀ hU hV hUV hK.isClosed hL.isClosed hKU hLV (n + 1) (o.fundamentalClassOn hn C.isCompact)
  let bL := toSSet.map (ofHom (ContinuousMap.inclusion (Set.sdiff_subset_compl U L)))
  let dK := toSSet.map (ofHom (ContinuousMap.inclusion (Set.sdiff_subset_compl V K)))
  have hbL : bL ≫ singularSubtype Lᶜ = singularSubtype (U \ L) := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  have hdK : dK ≫ singularSubtype Kᶜ = singularSubtype (V \ K) := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  let xL := (SSet.chainComplexMap bL ℤ₀).f (n + 1) x
  let yK := (SSet.chainComplexMap dK ℤ₀).f (n + 1) y
  have hxL : (SSet.chainComplexMap (singularSubtype Lᶜ) ℤ₀).f (n + 1) xL =
      (SSet.chainComplexMap (singularSubtype (U \ L)) ℤ₀).f (n + 1) x :=
    (ConcreteCategory.congr_hom (SSet.chainComplexMap_f_comp bL (singularSubtype Lᶜ) ℤ₀ (n + 1)) x).trans
      (congrArg (fun f => (SSet.chainComplexMap f ℤ₀).f (n + 1) x) hbL)
  have hyK : (SSet.chainComplexMap (singularSubtype Kᶜ) ℤ₀).f (n + 1) yK =
      (SSet.chainComplexMap (singularSubtype (V \ K)) ℤ₀).f (n + 1) y :=
    (ConcreteCategory.congr_hom (SSet.chainComplexMap_f_comp dK (singularSubtype Kᶜ) ℤ₀ (n + 1)) y).trans
      (congrArg (fun f => (SSet.chainComplexMap f ℤ₀).f (n + 1) y) hdK)
  have hcoh : (P.singularChainComplexπ ℤ₀).f (n + 1)
      ((SSet.chainComplexMap (singularSubtype Kᶜ) ℤ₀).f (n + 1) yK +
        (SSet.chainComplexMap (singularSubtype Lᶜ) ℤ₀).f (n + 1) xL +
        (SSet.chainComplexMap (singularSubtype W) ℤ₀).f (n + 1) w) =
      (P.singularChainComplex ℤ₀).iCycles (n + 1) z := by
    have hsum := (congrArg₂ (fun a b : ((toSSet.obj X).chainComplex ℤ₀).X (n + 1) => a + b)
      hyK hxL).trans (add_comm _ _)
    exact (congrArg (fun e : ((toSSet.obj X).chainComplex ℤ₀).X (n + 1) =>
      (P.singularChainComplexπ ℤ₀).f (n + 1)
        (e + (SSet.chainComplexMap (singularSubtype W) ℤ₀).f (n + 1) w)) hsum).trans hz
  obtain ⟨s, hs⟩ := exists_overlap_small_relative_cycle_of_split (X := X) ℤ₀ K L W (n + 1) yK xL w z hcoh
  obtain ⟨s', hs', hμ'⟩ := exists_overlap_fundamental_cycle_of_split o hn K L W hW hK hL
    (fun _ hx => ⟨hKU hx.1, hLV hx.2⟩) yK xL w z hcoh hμ
  have hsFull : SSetPair.homologyMap
      (smallSingularPairToComplement (X := TopCat.of W) (A := A) (B := B) (K := D) hAB) ℤ₀ (n + 1)
        ((Q.chainComplex ℤ₀).homologyπ (n + 1) s) = oW.fundamentalClassOn hn hD :=
    (homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift
      (X := TopCat.of W) (A := A) (B := B) (K := D) hAB ℤ₀ (n + 1) w
      s s' hs hs').trans hμ'
  have hβUL : (SSet.chainComplexMap (singularSubtype (U \ L)) ℤ₀).f p ≫ β = 0 := by
    rw [← hbL, ← SSet.chainComplexMap_f_comp, Category.assoc, hβ, comp_zero]
  have hdαUL : (SSet.chainComplexMap (singularSubtype (U \ L)) ℤ₀).f (p + 1) ≫
      ((toSSet.obj X).chainComplex ℤ₀).d (p + 1) p ≫ α = 0 := by
    have hsub : U \ L ⊆ ![Kᶜ, Lᶜ] (1 : Fin 2) :=
      (Set.sdiff_subset_compl U L).trans
        ((Matrix.cons_val_one Kᶜ ![Lᶜ]).trans (Matrix.cons_val_zero Lᶜ ![])).superset
    have hf := toSmallSingularSubcomplex_ι ![Kᶜ, Lᶜ] (i := 1) hsub
    rw [show singularSubtype (U \ L) = _ from hf.symm, ← SSet.chainComplexMap_f_comp,
      Category.assoc, hdα, comp_zero]
  have hcmp := singular_mayerVietorisδ_relativeCap_of_split_with_linear moduleCat_linearInt_eq.symm
    hU hV hUV Kᶜ (U \ L) (V \ K) (K ∪ L)ᶜ Set.sdiff_subset Set.sdiff_subset
    (Set.sdiff_subset_compl V K) (Set.compl_subset_compl.2 Set.subset_union_left)
    ((TopCat.of W).smallSingularSubcomplex ![A, B])
    (ρ_ ℤ₀).inv (ρ_ F).hom p q n rfl α β hα hβUL hdαUL x y w z φ s ψ hz hφ hs.symm hψ
  have hM := o.dualityMap_compactSupportCohomologyι_apply hn F p (q + 1)
    (by omega) C a
  have hP := simplicialRelativeCap_toSSetPair P ℤ (ρ_ ℤ₀).inv (ρ_ F).hom p (q + 1) (n + 1) (by omega)
  have hM' : o.dualityMap hn F p (q + 1) (by omega) (compactSupportCohomologyι p C a) =
      simplicialRelativeCap (TopPair.toSSetPair.obj P) ℤ (ρ_ ℤ₀).inv (ρ_ F).hom
        p (q + 1) (n + 1) (by omega)
        ((P.singularCochainComplex ℤ₀ ℤ F).homologyπ p φ) ((P.singularChainComplex ℤ₀).homologyπ (n + 1) z) := by
    rw [ha, hμ]
    exact hM.trans (congrArg (fun f => f a (o.fundamentalClassOn hn C.isCompact)) hP.symm)
  have hW' := dualityMap_eq_simplicialRelativeCap_of_fundamental_representative
    oW hn F CW (A := A) (B := B) hAB (p + 1) q (by omega)
    ((Q.chainComplex ℤ₀).homologyπ (n + 1) s) hsFull δa
  have hW'' : oW.dualityMap hn F (p + 1) q (by omega) (compactSupportCohomologyι (p + 1) CW δa) =
      simplicialRelativeCap Q ℤ (ρ_ ℤ₀).inv (ρ_ F).hom (p + 1) q (n + 1) (by omega)
        (((Q.chainComplex ℤ₀).linearYonedaObj ℤ F).homologyπ (p + 1) ψ)
        ((Q.chainComplex ℤ₀).homologyπ (n + 1) s) :=
    hW'.trans (congrArg (fun γ => simplicialRelativeCap Q ℤ (ρ_ ℤ₀).inv (ρ_ F).hom
      (p + 1) q (n + 1) (by omega) γ ((Q.chainComplex ℤ₀).homologyπ (n + 1) s)) hδa)
  exact (congrArg (TopCat.mayerVietorisδ F hU hV hUV (q + 1) q rfl ·) hM').trans
    (hcmp.trans (congrArg (-((-1 : ℤ) ^ p) • ·) hW''.symm))

end TopComb
