module

public import TopologicalFLM.PrincipalClassification
public import TopologicalFLM.FreeCells
public import TopologicalFLM.EquivariantLift
public import TopologicalFLM.GeometricPowers
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TauCeti.Topology.Covering.Equivariant

@[expose] public section
noncomputable section

namespace TopologicalFLM.ConnectedCover

open TauCeti Topology CategoryTheory ContinuousMap Postnikov Sampling EquivariantMorse
open scoped Topology.Homotopy

@[instance_reducible] private def shiftAction (G T : Type) [Group G] : MulAction G (G → T) where
  smul g a t := a (g⁻¹*t)
  one_smul a := funext fun t => congrArg a (show (1 : G)⁻¹ * t = t by simp)
  mul_smul g h a := funext fun t => congrArg a (show (g*h)⁻¹*t = h⁻¹*(g⁻¹*t) by simp [mul_assoc])

/-- An ordinary map from a finite cover into an `r`-type can be recovered upstairs
from a map of the base into an `r`-type. The target records its values on all sheets. -/
private theorem classify_map {G E B T : Type} [Group G] [Fintype G] [TopologicalSpace E]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [TopologicalSpace T] [MulAction G E]
    {p : C(E,B)} (hp : IsQuotientCoveringMap p G) {r : ℕ} (hr : 1 ≤ r)
    (ht : Truncated.IsType T r) (a : C(E,T)) :
    ∃ (Y W : Type) (_ : TopologicalSpace Y) (_ : TopologicalSpace W) (_ : MulAction G W)
      (q : C(W,Y)), IsQuotientCoveringMap q G ∧ Truncated.IsType Y r ∧
      ∃ (b : C(B,Y)) (w : C(E,W)) (v : C(W,T)), (∀ x, q (w x) = b (p x)) ∧ v.comp w = a := by
  obtain ⟨_,u,hu,_⟩ := classifying_compact hp
  let _ := shiftAction G T
  let _ : ContinuousConstSMul G (G → T) := ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩
  let W := universalGSpace G × (G → T)
  let Y := MulAction.orbitRel.Quotient G W
  let q : C(W,Y) := ⟨Quotient.mk _,continuous_quot_mk⟩
  let pr : W →[G] universalGSpace G := ⟨Prod.fst,fun _ _ => rfl⟩
  have hq : IsQuotientCoveringMap q G := pr.isQuotientCoveringMap_orbitRelQuotientMk
    (classifyingSpaceProj G) continuous_fst (isQuotientCoveringMap_classifyingSpaceProj G)
  have tr : Truncated.IsType Y r := by
    intro k hk y
    obtain ⟨z,rfl⟩ := hq.surjective y
    obtain ⟨l,rfl⟩ : ∃ l,k = l+2 := ⟨k-2,by omega⟩
    have (t : G) : Subsingleton (π_ (l+2) T (z.2 t)) := ht _ hk _
    have := subsingleton_homotopyGroup_universalGSpace G (l+1) z.1
    have hW : Subsingleton (π_ (l+2) W z) :=
      (HomotopyGroup.prodEquiv z.1 z.2).subsingleton_congr.2 inferInstance
    exact (hq.isCoveringMap.homotopyGroupPiMulEquiv z l).toEquiv.subsingleton_congr.1 hW
  let w : C(E,W) := ⟨fun x => (u x,fun t => a (t⁻¹ • x)),u.continuous.prodMk
    (continuous_pi fun t => a.continuous.comp (action hp t⁻¹).continuous)⟩
  have hw (t : G) (x : E) : w (t • x) = t • w x := by
    apply Prod.ext (hu t x)
    funext s
    change a (s⁻¹ • t • x) = a ((t⁻¹*s)⁻¹ • x)
    simp [mul_smul]
  have hf : Function.FactorsThrough (q.comp w) p := by
    intro x y h
    obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp h
    rw [← hg]
    change q (w (g • y)) = q (w y)
    rw [hw,hq.map_smul]
  let b := hp.toIsQuotientMap.lift (q.comp w) hf
  let v : C(W,T) := ⟨fun z => z.2 1,(continuous_apply _).comp continuous_snd⟩
  refine ⟨Y,W,_,_,_,q,hq,tr,b,w,v,fun x => ?_,ContinuousMap.ext fun x => ?_⟩
  · exact (DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp (q.comp w) hf) x).symm
  change a ((1 : G)⁻¹ • x) = a x
  simp

private theorem lift_factor {G E B Y W Z : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z] [MulAction G W]
    (p : C(E,B)) {q : C(W,Y)} (hq : IsQuotientCoveringMap q G) (b : C(B,Y)) (w : C(E,W))
    (hw : ∀ x, q (w x) = b (p x)) (j : C(B,Z)) (g : C(Z,Y)) (h : b.Homotopic (g.comp j)) :
    ∃ i : C(E,Pull hq g), w.Homotopic ((Pull.snd hq g).comp i) := by
  obtain ⟨H⟩ := h
  let F : C(unitInterval × E,Y) := ⟨fun z => H (z.1,p z.2),by fun_prop⟩
  have h0 : ∀ x, F (0,x) = q (w x) := fun x => (H.map_zero_left _).trans (hw x).symm
  let L := hq.isCoveringMap.liftHomotopy F w h0
  have h1 (x : E) : q (L (1,x)) = g (j (p x)) :=
    (congrFun (hq.isCoveringMap.liftHomotopy_lifts F w h0) (1,x)).trans (H.map_one_left _)
  let i : C(E,Pull hq g) := ⟨fun x => ⟨(j (p x),L (1,x)),(h1 x).symm⟩,
    ((j.continuous.comp p.continuous).prodMk (by fun_prop)).subtype_mk _⟩
  exact ⟨i,⟨L,hq.isCoveringMap.liftHomotopy_zero F w h0,fun _ => rfl⟩⟩

private theorem few_universal {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) (r : ℕ)
    (hn : Fintype.card V ≤ 1) : ∃ (Z : FiniteModel.{0} 0) (j : C(K.Realization,Z.set)),
    Universal.{0} r j := by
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

/-- If cohomology of a finite principal cover detects a map to an `r`-type, the
vertex count of the base satisfies the same bound, independently of the covering degree. -/
theorem cover_detection {G E V T : Type} [Group G] [Fintype G] [TopologicalSpace E]
    [MulAction G E] [Fintype V] [TopologicalSpace T] (K : AbstractSimplicialComplex V)
    {p : C(E,K.Realization)} (hp : IsQuotientCoveringMap p G) {r d : ℕ}
    (hr : 1 ≤ r) (hd : 0 < d) (ht : Truncated.IsType T r) (a : C(E,T))
    {M : ModuleCat.{0} ℤ} {x : H T M d} (hx : pull a M d x ≠ 0) : Estimates r d (Fintype.card V) := by
  obtain ⟨Y,W,_,_,_,q,hq,tr,b,w,v,hw,ha⟩ := classify_map hp hr ht a
  have bound {m} (Z : FiniteModel.{0} m) (j : C(K.Realization,Z.set)) (hj : Universal.{0} r j) : d ≤ m := by
    by_contra! hm
    obtain ⟨g,hg⟩ := hj Y _ tr b
    obtain ⟨i,hi⟩ := lift_factor p hq b w hw j g hg.symm
    let P : FreeModel G m := ⟨Z,Pull hq g,Pull.fst hq g,Pull.quotient hq g⟩
    obtain ⟨_,_,_,_,_,dim,_⟩ := P.cells
    have hz : Subsingleton (H P.total M d) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_univ_of_isEmpty_cell_gt P.total _ M dim hm)
    apply hx
    rw [← ha,pull_comp,← pull_homotopic hi.symm,pull_comp]
    rw [hz.elim (pull (Pull.snd hq g) M d (pull v M d x)) 0,map_zero]
  have hn : 2 ≤ Fintype.card V := by
    by_contra! h
    obtain ⟨Z,j,hj⟩ := few_universal K r (by omega)
    have := bound Z j hj
    omega
  obtain ⟨Z,j,_,hj⟩ := universal_factor K r hn
  exact estimates hn (bound Z j hj)

end TopologicalFLM.ConnectedCover
