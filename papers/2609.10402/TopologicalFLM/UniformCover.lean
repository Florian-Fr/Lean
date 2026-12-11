module

public import TopologicalFLM.SphericalQuotient
public import TopologicalFLM.Detection
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TopComb.Covering.Dold
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.ConnectedCover
open TopComb TopComb.ConnectedCover

open TauCeti Sampling Postnikov ContinuousMap Topology Examples
variable {G E B Y W V : Type} [Group G] [TopologicalSpace B] [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace Y] [TopologicalSpace W] [MulAction G W]

variable [Fintype V] (K : AbstractSimplicialComplex V)
theorem few (hn : Fintype.card V ≤ 1) : ∃ (Z : FiniteModel.{0} 0) (j : C(K.Realization,Z.set)),
    Universal.{0} 1 j := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  have := K.finite_realizationCWComplex
  have hd (m) (hm : 0 < m) : IsEmpty (RelCWComplex.cell (Set.univ : Set K.Realization) m) := by
    refine ⟨fun i => ?_⟩
    let j := K.realizationCellEquiv m i
    have e := j.property
    have := Finset.card_le_univ j.val.val
    omega
  let Z : FiniteModel 0 := { space := K.Realization,set := Set.univ,dim := hd }
  refine ⟨Z,⟨fun x => ⟨x,Set.mem_univ _⟩,continuous_id.subtype_mk _⟩,fun _ _ _ f => ?_⟩
  exact ⟨⟨fun x => f x.val,f.continuous.comp continuous_subtype_val⟩,Homotopic.refl _⟩

variable [Fintype G] [Nontrivial G]
/-- Corollary 25, allowing domination of the base by the realization. -/
theorem uniform_dominated_of_inputs (cl : ClassificationInput) (dold : DoldInput) {p : C(E,B)}
    (hp : IsQuotientCoveringMap p G) {d : ℕ} (hd : ConnectedBelow E d) (hd' : 0 < d)
    (a : C(B,K.Realization)) (b : C(K.Realization,B)) (hab : (ContinuousMap.id B).Homotopic (b.comp a)) :
    Estimates 1 d (Fintype.card V) := by
  let P := Pull.quotient hp b
  obtain ⟨f,u,he,hu⟩ := cl G V K _ _ P
  let q : C(universalGSpace G,classifyingSpace G) := ⟨_,continuous_classifyingSpaceProj G⟩
  have hq : IsQuotientCoveringMap q G := isQuotientCoveringMap_classifyingSpaceProj G
  obtain ⟨s,hs,hs'⟩ := move hp hp hab (ContinuousMap.id E) (fun _ _ => rfl) (fun _ => rfl)
  obtain ⟨v,hv⟩ := into_pull hp hp b a s hs hs'
  have ht : Truncated.IsType (classifyingSpace G) 1 := by
    intro n hn x
    obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
    exact subsingleton_homotopyGroup_classifyingSpace G m x
  have hdim (m) (Z : FiniteModel.{0} m) (j : C(K.Realization,Z.set)) (hj : Universal.{0} 1 j) : d ≤ m := by
    obtain ⟨g,hg⟩ := hj _ _ ht f
    obtain ⟨w,hw,hw'⟩ := move P hq hg.symm u he hu
    obtain ⟨z,hz⟩ := into_pull P hq g j w hw hw'
    exact dold G E B p hp d hd m Z _ _ (Pull.quotient hq g) (z.comp v) (fun t x =>
      (congrArg z (hv t x)).trans (hz t _))
  have hn : 2 ≤ Fintype.card V := by
    by_contra! h
    obtain ⟨Z,j,hj⟩ := few K (by omega)
    have := hdim 0 Z j hj
    omega
  obtain ⟨Z,j,_,hj⟩ := universal_factor K 1 hn
  exact estimates hn (hdim _ Z j hj)

theorem principal_uniform_of_inputs (cl : ClassificationInput) (dold : DoldInput) {p : C(E,K.Realization)}
    (hp : IsQuotientCoveringMap p G) {d : ℕ} (hd : ConnectedBelow E d) (hd' : 0 < d) :
    Estimates 1 d (Fintype.card V) :=
  uniform_dominated_of_inputs K cl dold hp hd hd' (ContinuousMap.id _) (ContinuousMap.id _) (Homotopic.refl _)

theorem spherical_uniform_of_inputs (cl : ClassificationInput) (dold : DoldInput) (d : ℕ)
    [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (t : G) (x : Sphere d), t • x = x → t = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Estimates 1 d (Fintype.card V) := by
  have : IsCancelSMul G (Sphere d) := isCancelSMul_iff_eq_one_of_smul_eq.mpr free
  let p : C(Sphere d,Quotient (MulAction.orbitRel G (Sphere d))) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  cases d with
  | zero =>
    obtain ⟨x⟩ := sphere_nonempty 0
    obtain ⟨i,_⟩ := Stars.covered K (e.invFun (p x))
    have : Nonempty V := ⟨i⟩
    have := constant_pos 1
    simp only [Estimates,Nat.cast_zero,zero_div,Real.sqrt_zero,Real.exp_zero]
    exact ⟨by positivity,by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)⟩
  | succ m => exact uniform_dominated_of_inputs K cl dold hp (sphere_connectivity m) (by omega)
                e.invFun e.toFun e.right_inv.symm
end TopologicalFLM.ConnectedCover
