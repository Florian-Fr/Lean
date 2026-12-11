module

public import TopComb.Covering.Classification
public import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
public import TopComb.Covering.Dold
public import TopComb.Index.Connectivity

@[expose] public section

/-!
# Connectivity of classifying maps

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ClassifyingConnectivity.lean`.
-/

noncomputable section

namespace TopComb.ConnectedCover
open TauCeti Topology ContinuousMap
open scoped Topology.Homotopy

variable {G E B T Y : Type} [Group G] [TopologicalSpace E] [MulAction G E] [TopologicalSpace B]
    [TopologicalSpace T] [MulAction G T] [TopologicalSpace Y]
    {p : C(E,B)} {q : C(T,Y)}

/-- Monodromy commutes with an equivariant map of principal covers, using matching
basepoints in the two fibres. -/
theorem cover_monodromy_natural (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q G)
    (f : C(B,Y)) (u : C(E,T)) (he : Equivariant G u)
    (hs : ∀ x, q (u x) = f (p x)) (e : E) (γ : FundamentalGroup B (p e)) :
    hq.fundamentalGroupToMulOpposite ⟨u e,hs e⟩ (FundamentalGroup.mapOfEq f rfl γ) =
      hp.fundamentalGroupToMulOpposite ⟨e,rfl⟩ γ := by
  obtain ⟨c,hc⟩ := Quotient.exists_rep γ.asHom
  have hγ : γ = FundamentalGroup.fromPath (.mk c) := congrArg FundamentalGroup.fromPath hc.symm
  subst γ
  let P := hp.isCoveringMap.liftPath c e c.source
  let g := hp.fundamentalGroupToMulOpposite ⟨e,rfl⟩ (FundamentalGroup.fromPath (.mk c))
  have hend : g.unop • e = P 1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := ⟨e,rfl⟩) (γ := FundamentalGroup.fromPath (.mk c))
  rw [FundamentalGroup.mapOfEq_apply]
  change hq.fundamentalGroupToMulOpposite ⟨u e,hs e⟩ (.of (.mk (c.map f.continuous))) = g
  apply hq.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := u.comp P)
  · funext z
    exact (hs (P z)).trans (congrArg f (congrFun (hp.isCoveringMap.liftPath_lifts c e c.source) z))
  · exact congrArg u (hp.isCoveringMap.liftPath_zero c e c.source)
  · exact (congrArg u hend.symm).trans (he _ _)

/-- The classifying map of a principal cover with a `(d-1)`-connected total space
is `d`-connected. In degree one its induced homomorphism is the monodromy map. -/
theorem classifying_connected (hp : IsQuotientCoveringMap p G)
    (f : C(B,classifyingSpace G)) (u : C(E,universalGSpace G)) (he : Equivariant G u)
    (hs : ∀ x, classifyingSpaceProj G (u x) = f (p x)) {d : ℕ} (hd : ConnectedBelow E d) :
    f.IsNConnected d := by
  let _ := hd.1
  let _ : PathConnectedSpace B := hp.surjective.pathConnectedSpace p.continuous
  let q : C(universalGSpace G,classifyingSpace G) := ⟨_,continuous_classifyingSpaceProj G⟩
  have hq : IsQuotientCoveringMap q G := isQuotientCoveringMap_classifyingSpaceProj G
  have mono₁ (e : E) (h : 1 < d) : Function.Injective (FundamentalGroup.mapOfEq f (rfl : f (p e) = _)) := by
    have : Subsingleton (FundamentalGroup E e) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 (hd.2 1 (by decide) h e)
    have := simplyConnectedSpace_of_subsingleton_fundamentalGroup e
    intro a b eq
    apply hp.fundamentalGroupToMulOpposite_injective ⟨e,rfl⟩
    exact (cover_monodromy_natural hp hq f u he hs e a).symm.trans
      ((congrArg (hq.fundamentalGroupToMulOpposite ⟨u e,hs e⟩) eq).trans
      (cover_monodromy_natural hp hq f u he hs e b))
  have epi₁ (e : E) : Function.Surjective (FundamentalGroup.mapOfEq f (rfl : f (p e) = _)) := by
    intro γ
    obtain ⟨a,ha⟩ := hp.fundamentalGroupToMulOpposite_surjective ⟨e,rfl⟩
      (hq.fundamentalGroupToMulOpposite ⟨u e,hs e⟩ γ)
    exact ⟨a,hq.fundamentalGroupToMulOpposite_injective ⟨u e,hs e⟩
      ((cover_monodromy_natural hp hq f u he hs e a).trans ha)⟩
  refine ⟨fun y => ⟨Classical.arbitrary B,PathConnectedSpace.joined _ _⟩,?_,?_⟩
  · intro k hk x
    obtain ⟨e,rfl⟩ := hp.surjective x
    cases k with
    | zero =>
      let _ := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (p e)).1 inferInstance
      exact Function.injective_of_subsingleton _
    | succ k =>
      cases k with
      | zero => exact ((HomotopyGroup.bijective_map_iff_bijective_mapOfEq f rfl).2 ⟨mono₁ e hk,epi₁ e⟩).1
      | succ k =>
        let _ := (hp.isCoveringMap.homotopyGroupPiMulEquiv e k).toEquiv.subsingleton_congr.1
          (hd.2 (k+2) (by omega) hk e)
        exact Function.injective_of_subsingleton _
  · intro k _ x
    cases k with
    | zero =>
      let _ := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (f x)).1 inferInstance
      exact Function.surjective_to_subsingleton _
    | succ k =>
      cases k with
      | zero =>
        obtain ⟨e,rfl⟩ := hp.surjective x
        intro a
        obtain ⟨γ,hγ⟩ := epi₁ e (HomotopyGroup.pi1EquivFundamentalGroup a)
        refine ⟨HomotopyGroup.pi1EquivFundamentalGroup.symm γ,HomotopyGroup.pi1EquivFundamentalGroup.injective ?_⟩
        exact (HomotopyGroup.pi1EquivFundamentalGroup_map f rfl _).trans (by simpa using hγ)
      | succ k =>
        let _ := subsingleton_homotopyGroup_classifyingSpace G k (f x)
        exact Function.surjective_to_subsingleton _

end TopComb.ConnectedCover
