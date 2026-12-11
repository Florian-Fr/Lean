module

public import TopComb.Covering.SphericalQuotient
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TopComb.CW.FiniteModel
public import TopComb.Covering.Principal
public import TopComb.Covering.Pullback
public import TopComb.Index.Connectivity

@[expose] public section

/-!
# Uniform covers and Dold-type obstructions

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/UniformCover.lean`
(general part).
-/

noncomputable section
namespace TopComb.ConnectedCover

open TauCeti Sampling ContinuousMap Topology Examples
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

/-- Dold (reference [25] of [2609.10402]), restricted to principal covering spaces. The target is a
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

def DoldInput := ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], Dold G
def ClassificationInput := ∀ (G : Type) [Group G] [Fintype G], Classifies G

variable [Fintype G] [Nontrivial G]

end TopComb.ConnectedCover
