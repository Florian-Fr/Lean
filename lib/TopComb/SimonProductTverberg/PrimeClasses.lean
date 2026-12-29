module

public import TopComb.SimonProductTverberg.PrimeBlocks
public import TopComb.ChernClasses.EvenCohomology
public import TopComb.Cohomology.CyclicCohomologyRing
public import TopComb.Index.FadellHusseini.VolovikovIndex
public import TopComb.Smith.Singular
public import TopComb.Index.FadellHusseini.Covering

@[expose] public section

/-! # Character classes on finite cyclic joins and their product quotients -/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti TopologicalSpace AlgebraicTopology Topology
open Finset Set MulAction AbstractSimplicialComplex

namespace TopComb.SimonProductTverberg

variable (p : ℕ) [Fact p.Prime]

local notation "Fp" => ZMod p
local notation "Cₚ" => PrimeCyclic p

/-- The orbit space of a finite cyclic join of dimension 2m. -/
abbrev PrimeBase (m : ℕ) := orbitRel.Quotient Cₚ (PrimeDomain p m)

/-- The cyclic covering of the finite join quotient. -/
def primeProjection (m : ℕ) : C(PrimeDomain p m, PrimeBase p m) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem primeProjection_cover (m : ℕ) :
    IsQuotientCoveringMap (primeProjection p m) Cₚ := by
  classical
  let h := GIndex.isFreeAction_E Cₚ (2*m)
  refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun x => ?_
  have h₁ : ∀ g : {g : Cₚ // g ≠ 1}, ∃ U ∈ 𝓝 x, Disjoint ((g.1 • ·) '' U) U := by
    intro g
    have hne : g.1 • x ≠ x := fun hx => g.2 (h.eq_one_of_smul_eq hx)
    obtain ⟨V, W, hV, hW, hxV, hxW, hd⟩ := t2_separation hne
    refine ⟨(g.1 • ·) ⁻¹' V ∩ W, Filter.inter_mem
      ((continuous_const_smul g.1).continuousAt.preimage_mem_nhds (hV.mem_nhds hxV))
      (hW.mem_nhds hxW), hd.mono ?_ inter_subset_right⟩
    exact (image_mono inter_subset_left).trans (image_preimage_subset _ _)
  choose U hU hUd using h₁
  refine ⟨⋂ g, U g, Filter.iInter_mem.2 hU, fun g hg => ?_⟩
  by_contra hne
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hg
  exact disjoint_left.1 (hUd ⟨g, hne⟩) ⟨y, mem_iInter.1 hy _, rfl⟩ (mem_iInter.1 hy' _)

/-- The quotient of the finite cyclic join has no singular homology above its dimension. -/
theorem primeBase_homology_vanish (m q : ℕ) (hq : 2*m < q) :
    Subsingleton (Smith.singularHomologyModule Fp (PrimeBase p m) q) := by
  classical
  let L := GIndex.E Cₚ (2*m)
  let _ := faceMulAction L Cₚ
  have : L.barycentricSubdivision.IsSimplicialAction Cₚ :=
    IsSimplicialAction.barycentricSubdivision
  let _ := faceMulAction L.barycentricSubdivision Cₚ
  let M := L.barycentricSubdivision.barycentricSubdivision
  have : Smith.IsRegularAction M Cₚ := Smith.isRegularAction_sd_sd (K := L) (G := Cₚ)
  let _ := realizationMulAction M Cₚ
  let e : M.Realization ≃ₜ PrimeDomain p m :=
    L.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph.trans
      L.barycentricSubdivisionRealizationHomeomorph
  have he (g : Cₚ) (x : M.Realization) : e (g • x) = g • e x := by
    change L.barycentricSubdivisionRealizationHomeomorph
      (L.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph (g • x)) = _
    rw [L.barycentricSubdivision.barycentricSubdivisionRealizationHomeomorph_smul,
      L.barycentricSubdivisionRealizationHomeomorph_smul]
    rfl
  have hL (S) (hS : S ∈ L) : S.card ≤ 2*m+1 := by
    have hcard := TauCeti.card_image_fst_eq_of_mem_indexedJoin hS
    rw [← hcard]
    exact (Finset.card_le_univ _).trans (by simp)
  have hM (S) (hS : S ∈ M) : S.card ≤ 2*m+1 :=
    TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (fun T hT => TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
        hL hT) hS
  let _ : Fintype (orbitRel.Quotient Cₚ (SetLike.Face L.barycentricSubdivision)) := Fintype.ofFinite _
  let _ : LinearOrder (orbitRel.Quotient Cₚ (SetLike.Face L.barycentricSubdivision)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hs := Smith.subsingleton_relHomology (K := M.quotient Cₚ) (L := ⊥)
    Fp (Smith.card_le_of_mem_quotient hM) (show 2*m+1 ≤ q by omega)
  exact (Smith.quotientHomologyEquivOfModel Fp e he q).symm.toEquiv.subsingleton

theorem primeBase_cohomology_vanish (m q : ℕ) (hq : 2*m < q) :
    Subsingleton (CohomologyGroup Fp (TopCat.of (PrimeBase p m)) q) := by
  let _ := primeBase_homology_vanish p m q hq
  exact ((TopCat.of (PrimeBase p m)).singularCohomologyDualEquiv (k := Fp) q).toEquiv.subsingleton

/-- The degree-two characteristic class of the cyclic covering, using the Cartan–Borel
isomorphism. -/
def primeClass (m : ℕ) (t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2) :
    CohomologyGroup Fp (TopCat.of (PrimeBase p m)) 2 :=
  (borelCohomologyFieldEquivOfQuotientCovering (primeProjection_cover p m) Fp 2).symm
    (cohomologyMap (TopCat.ofHom (borelBaseProj Cₚ (PrimeDomain p m))) 2 t)

theorem primeClass_pull (m : ℕ) (t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2) :
    cohomologyMap (TopCat.ofHom (borelQuotientProj (primeProjection_cover p m))) 2
      (primeClass p m t) =
    cohomologyMap (TopCat.ofHom (borelBaseProj Cₚ (PrimeDomain p m))) 2 t := by
  rw [← borelCohomologyFieldEquivOfQuotientCovering_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- Powers of even degree-two classes have the expected homogeneous degree. -/
theorem evenClass_pow_two {F : Type} [CommRing F] {X : TopCat.{0}}
    (v : CohomologyGroup F X 2) (n : ℕ) :
    (evenClass even_two v)^n = evenClass (even_two_mul n)
      (Volovikov.cupProd X 2 n fun _ => v) := by
  induction n with
  | zero => rw [pow_zero]; exact evenClass_one.symm
  | succ n ih =>
    rw [pow_succ', ih]
    exact evenClass_mul _ _ _ (by ring) _ _

/-- The generator's m-th power remains nonzero on the finite join quotient. -/
theorem primeClass_top_nonzero (m : ℕ)
    {t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2} (ht : t ≠ 0) :
    (evenClass even_two (primeClass p m t)) ^ m ≠ 0 := by
  intro h
  have h' := congrArg (evenMap (TopCat.ofHom (borelQuotientProj (primeProjection_cover p m)))) h
  rw [map_pow, map_zero, evenMap_evenClass, primeClass_pull,
    ← evenMap_evenClass, ← map_pow] at h'
  have hpow (j : ℕ) : (evenClass even_two t)^j =
      evenClass (even_two_mul j) (CyclicCohomologyRing.tPow p t j) := by
    induction j with
    | zero =>
      rw [pow_zero]
      have h1 : CyclicCohomologyRing.one p =
          (cohomologyOne : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 0) :=
        (cohomologyCup_one_right (add_zero 0) (CyclicCohomologyRing.one p)).symm.trans
          (CyclicCohomologyRing.one_cup p (add_zero 0) cohomologyOne)
      change 1 = evenClass _ (CyclicCohomologyRing.one p)
      rw [h1]
      exact evenClass_one.symm
    | succ j ih =>
      rw [pow_succ', ih]
      exact evenClass_mul _ _ _ (by ring) _ _
  rw [hpow m, evenMap_evenClass] at h'
  have hz := (evenClass_injective (even_two_mul m))
    (h'.trans (map_zero (evenClass (even_two_mul m))).symm)
  have hinj := Volovikov.injective_borelBaseProj_of_isConnBelow (G := Cₚ) (X := PrimeDomain p m)
    (n := 2*m) (m := 2*m) (primeDomain_conn (p := p) m) le_rfl Fp
  exact CyclicCohomologyRing.tPow_ne_zero p ht m (hinj (hz.trans (map_zero _).symm))

theorem primeClass_higher_zero (m : ℕ)
    (t : CohomologyGroup Fp (TopCat.of (classifyingSpace Cₚ)) 2) :
    (evenClass even_two (primeClass p m t)) ^ (m+1) = 0 := by
  rw [evenClass_pow_two]
  let _ := primeBase_cohomology_vanish p m (2*(m+1)) (by omega)
  rw [Subsingleton.elim (Volovikov.cupProd _ 2 (m+1) fun _ => primeClass p m t) 0, map_zero]

end TopComb.SimonProductTverberg
