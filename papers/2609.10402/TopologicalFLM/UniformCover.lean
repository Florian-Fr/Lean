module

public import TopologicalFLM.SphericalQuotient
public import TopologicalFLM.Detection
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane

@[expose] public section
noncomputable section
namespace TopologicalFLM.ConnectedCover

open TauCeti Sampling Postnikov ContinuousMap Topology Examples
variable {G E B Y W V : Type} [Group G] [TopologicalSpace B] [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace Y] [TopologicalSpace W] [MulAction G W]

def Equivariant (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) :=
  ∀ (t : G) x, f (t • x) = t • f x

theorem move {p : C(E,B)} (hp : IsQuotientCoveringMap p G)
    {q : C(W,Y)} (hq : IsQuotientCoveringMap q G) {a b : C(B,Y)} (h : a.Homotopic b)
    (u : C(E,W)) (he : Equivariant G u) (hu : ∀ x,q (u x) = a (p x)) :
    ∃ v : C(E,W), Equivariant G v ∧ ∀ x,q (v x) = b (p x) := by
  obtain ⟨H⟩ := h
  let F : C(unitInterval × E,Y) := ⟨fun z => H (z.1,p z.2),by fun_prop⟩
  have h0 : ∀ x,F (0,x) = q (u x) := fun x => (H.map_zero_left _).trans (hu x).symm
  let L := hq.isCoveringMap.liftHomotopy F u h0
  have hL (s : unitInterval) (x : E) : q (L (s,x)) = H (s,p x) :=
    congrFun (hq.isCoveringMap.liftHomotopy_lifts F u h0) (s,x)
  have hL0 x : L (0,x) = u x := hq.isCoveringMap.liftHomotopy_zero F u h0 x
  refine ⟨⟨fun x => L (1,x),by fun_prop⟩,fun t x => ?_,fun x => (hL _ _).trans (H.map_one_left _)⟩
  have eq : (fun s : unitInterval => L (s,t • x)) = (fun s => t • L (s,x)) :=
    hq.isCoveringMap.eq_of_comp_eq (by fun_prop) ((action hq t).continuous.comp (by fun_prop))
      (funext fun s => by change q (L (s,t • x)) = q (t • L (s,x));rw [hq.map_smul,hL,hL,hp.map_smul]) 0
      (by rw [hL0,hL0,he])
  exact congrFun eq 1

theorem into_pull {p : C(E,B)} (hp : IsQuotientCoveringMap p G) {q : C(W,Y)} (hq : IsQuotientCoveringMap q G)
    {X : Type} [TopologicalSpace X] (g : C(X,Y)) (j : C(B,X))
    (u : C(E,W)) (he : Equivariant G u) (hu : ∀ x,q (u x) = g (j (p x))) :
    ∃ v : C(E,Pull hq g), Equivariant G v := by
  let v : C(E,Pull hq g) := ⟨fun x => ⟨(j (p x),u x),(hu x).symm⟩,
    ((j.continuous.comp p.continuous).prodMk u.continuous).subtype_mk _⟩
  exact ⟨v,fun t x => Subtype.ext (Prod.ext (congrArg j (hp.map_smul t)) (he t x))⟩

/-- Dold [25], restricted to principal covering spaces. The target is a
finite free G-CW space by lifting the cells of the base. -/
def Dold (G : Type) [Group G] := ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] [MulAction G E]
    (p : C(E,B)), IsQuotientCoveringMap p G → ∀ d, ConnectedBelow E d →
    ∀ m (Z : FiniteModel.{0} m) (W : Type) [TopologicalSpace W] [MulAction G W]
      (q : C(W,Z.set)), IsQuotientCoveringMap q G → ∀ u : C(E,W), Equivariant G u → d ≤ m

/-- Existence part of principal bundle classification over finite simplicial bases
(tom Dieck, Algebraic Topology, 14.4.1). -/
def Classifies (G : Type) [Group G] := ∀ (V : Type) [Fintype V] (K : AbstractSimplicialComplex V)
    (E : Type) [TopologicalSpace E] [MulAction G E] (p : C(E,K.Realization)), IsQuotientCoveringMap p G →
    ∃ (f : C(K.Realization,classifyingSpace G)) (u : C(E,universalGSpace G)),
      Equivariant G u ∧ ∀ x,classifyingSpaceProj G (u x) = f (p x)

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

def DoldInput := ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], Dold G
def ClassificationInput := ∀ (G : Type) [Group G] [Fintype G], Classifies G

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
