import RandomThresholds.TopologySeamSphere
import RandomThresholds.PruningHangingForest

/-! An actual nearest-root spanning forest extended to a tree and
disjoint actual dual cotree, with exact remaining Euler-genus labels. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (R : Finset V) (L : ℕ) (H : X.RootDistanceHyp R L)
variable (hd : ∀ e : E, X.degree e=2)

include H hd in
theorem rooted_tree_cotree_finsets (hc : X.GraphConnected) (hf : X.DualConnected) :
    ∃ T U S : Finset E,
      X.rootForestEdges R L H ⊆ T ∧
      (X.graphSelect (fun e : {e : E // e∈T} => e.1)).GraphConnected ∧
      T.card+1=Nat.card V ∧
      (T \ X.rootForestEdges R L H).card+1=R.card ∧
      Disjoint T U ∧ Disjoint T S ∧ Disjoint U S ∧
      (∀ a b : F, ((X.dualGraph hd).graphSelect (fun e : {e : E // e∈U} => e.1)).graphSetoid.r a b) ∧
      U.card+1=Nat.card F ∧
      (S.card : ℤ)=2-X.chi := by
  classical
  let : Nonempty V := ⟨X.corner (Classical.choice hf.1) 0⟩
  let : Nonempty F := hf.1
  obtain ⟨T,hT,hTc,hTk,hTr⟩ := X.rootForest_extend R L H hc
  let κ := {e : E // e∈T}
  let : Fintype κ := Fintype.ofFinite _
  let a : κ → E := Subtype.val
  have ha : Function.Injective a := Subtype.val_injective
  have hind : LinearIndependent (ZMod 2) (X.edgeBoundary (K:=ZMod 2) ∘ a) := by
    apply Fintype.linearIndependent_iffₛ.mpr
    intro x y h
    have hker : ((X.graphSelect a).boundary1 (K:=ZMod 2)).ker=⊥ := hTk
    have hxy := LinearMap.ker_eq_bot.mp hker h
    exact congrFun hxy
  have hTcard : T.card+1=Nat.card V := by
    have hS := X.rootForestEdges_card R L H
    have hdiff := Finset.card_sdiff_add_card_eq_card hT
    simp only [← Nat.card_eq_fintype_card] at hS
    omega
  let : Fintype (DualComplement a) := Fintype.ofFinite _
  let Y := (X.dualGraph hd).graphSelect (fun e : DualComplement a => e.1)
  have hY := X.dual_complement_connected hd a ha hind hf
  obtain ⟨τ,b,hb,hconn,hcard,hbind⟩ := Y.exists_connected_independent_tree hY
  let : Fintype τ := Fintype.ofInjective b hb
  let p (t : τ) : E := (b t).1
  have hp : Function.Injective p := fun t u h => hb (Subtype.ext h)
  let U : Finset E := Finset.univ.image p
  have hUc : U.card=Nat.card τ := by
    rw [Finset.card_image_of_injective _ hp,Finset.card_univ,← Nat.card_eq_fintype_card]
  have hTU : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro e heT heU
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp heU
    exact (b t).2 ⟨⟨p t,heT⟩,rfl⟩
  have hUconn : ∀ a b : F, ((X.dualGraph hd).graphSelect (fun e : {e : E // e∈U} => e.1)).graphSetoid.r a b := by
    intro f g
    have H := hconn f g
    induction H with
    | rel f g h =>
      obtain ⟨t,hf,hg⟩ := h
      exact .rel _ _ ⟨⟨p t,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩,hf,hg⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  let S : Finset E := Finset.univ \ (T∪U)
  have hTS : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    exact (Finset.mem_sdiff.mp h₂).2 (Finset.mem_union_left _ h₁)
  have hUS : Disjoint U S := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    exact (Finset.mem_sdiff.mp h₂).2 (Finset.mem_union_right _ h₁)
  have hS := Finset.card_sdiff_add_card_eq_card (s:=T∪U) (t:=Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hTU,Finset.card_univ] at hS
  change S.card+(T.card+U.card)=Fintype.card E at hS
  have hScard : (S.card : ℤ)=2-X.chi := by
    unfold chi
    simp only [← Nat.card_eq_fintype_card] at hS ⊢
    omega
  exact ⟨T,U,S,hT,hTc,hTcard,hTr,hTU,hTS,hUS,hUconn,by omega,hScard⟩

/-- Actual rooted short cut role set built from the connectors and
the leftover Euler-genus edge labels. It avoids the entire dual tree. -/
theorem rooted_cut_roles_subset
    (P : RootForestPaths X R L H) (T U S : Finset E)
    (hT : X.rootForestEdges R L H ⊆ T) (hTU : Disjoint T U)
    (hUS : Disjoint U S) :
    P.roleEdges ((T \ X.rootForestEdges R L H) ∪ S) ⊆ T ∪ S ∧
    Disjoint U (P.roleEdges ((T \ X.rootForestEdges R L H) ∪ S)) := by
  classical
  let A := (T \ X.rootForestEdges R L H) ∪ S
  have hA : A⊆T∪S := by
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
    · exact Finset.mem_union_right _ h
  have hQ : P.roleEdges A ⊆ T∪S := by
    intro d hd
    obtain ⟨e,he,hde⟩ := Finset.mem_biUnion.mp hd
    rcases Finset.mem_insert.mp hde with rfl|hr
    · exact hA he
    · rcases Finset.mem_union.mp hr with h|h
      · exact Finset.mem_union_left _ (hT (P.pathEdges_subset _ h))
      · exact Finset.mem_union_left _ (hT (P.pathEdges_subset _ h))
  exact ⟨hQ,Finset.disjoint_of_subset_right hQ (Finset.disjoint_union_right.mpr ⟨hTU.symm,hUS⟩)⟩

end TriComplex
end RandomThresholds
