module

public import TopComb.Evasive.FourFifths.GraphBridge
public import TopComb.Evasive.FourFifths.ThreeGroup

@[expose] public section

noncomputable section
open Set TopComb
namespace TopComb.Evasive.FourFifths

theorem peEquiv_comp {V W X : Type} (e : V≃W) (h : W≃X) (x:PotentialEdge V) :
    potentialEdgeEquiv (e.trans h) x=potentialEdgeEquiv h (potentialEdgeEquiv e x) := by
  apply Subtype.ext
  simp [coe_potentialEdgeEquiv,Sym2.map_map]
  
theorem peEquiv_trans_image {V W X : Type} (e : V≃W) (h : W≃X)
    (S : Set (PotentialEdge V)) :
    (potentialEdgeEquiv (e.trans h)) '' S =
      (potentialEdgeEquiv h) '' ((potentialEdgeEquiv e) '' S) := by
  rw [Set.image_image]
  exact congrArg (fun g => g '' S) (funext (peEquiv_comp e h))

def GraphProperty.transfer {V W : Type} (f : GraphProperty W) (e : V≃W) :
    GraphProperty V where
  value S := f.value ((potentialEdgeEquiv e) '' S)
  mono := fun _ _ h => f.mono (Set.image_mono h)
  invariant σ S := by
    let τ : Equiv.Perm W := (e.symm.trans σ).trans e
    have he : σ.trans e = e.trans τ := by ext x; simp [τ]
    change f.value ((potentialEdgeEquiv e) '' ((potentialEdgeEquiv σ) '' S)) = _
    rw [← peEquiv_trans_image,he,peEquiv_trans_image,f.invariant]
  empty := by rw [Set.image_empty,f.empty]
  full := by rw [Set.image_univ,Equiv.range_eq_univ,f.full]

theorem mapQuestions_depth {ι κ α : Type} (f:ι→κ) (T:DecisionTree ι α) :
    (T.mapQuestions f).depth=T.depth := by
  induction T with
  | answer x=>rfl
  | query x n y hn hy=>simp [DecisionTree.mapQuestions,DecisionTree.depth,hn,hy]

theorem potentialEdgeEquiv_symm {V W : Type} (e:V≃W) :
    potentialEdgeEquiv e.symm = (potentialEdgeEquiv e).symm := rfl

theorem DecidesWithin.transfer {V W : Type} {f : GraphProperty W} {k:ℕ}
    (hf : DecidesWithin f k) (e:V≃W) : DecidesWithin (f.transfer e) k := by
  obtain ⟨T,hk,hT⟩:=hf
  refine ⟨T.mapQuestions (potentialEdgeEquiv e.symm),by rwa [mapQuestions_depth],?_⟩
  intro S
  rw [DecisionTree.run_mapQuestions,hT]
  change f.value _=f.value _
  congr 1
  rw [potentialEdgeEquiv_symm]
  ext x
  obtain ⟨y,rfl⟩ := (potentialEdgeEquiv e).surjective x
  simp

namespace Three

theorem clique_image {V W : Type} (S : Set V) (e : V≃W) :
    potentialEdgeEquiv e '' clique S = clique (e '' S) := by
  ext z
  obtain ⟨x,y,hxy,rfl⟩:=edge_cases z
  obtain ⟨x',rfl⟩:= e.surjective x
  obtain ⟨y',rfl⟩:= e.surjective y
  have h' : x'≠y' := fun h => hxy (congrArg e h)
  rw [← show potentialEdgeEquiv e (potentialEdge h') = potentialEdge hxy from rfl]
  rw [Set.mem_image]
  have he : (∃ y∈clique S, (potentialEdgeEquiv e) y = (potentialEdgeEquiv e) (potentialEdge h')) ↔ potentialEdge h' ∈ clique S := by simp
  rw [he]
  rw [potentialEdgeEquiv_potentialEdge,clique_pair,clique_pair]
  simp

theorem cross_image {V W : Type} (S T : Set V) (e : V≃W) :
    potentialEdgeEquiv e '' cross S T = cross (e '' S) (e '' T) := by
  ext z
  obtain ⟨x,y,hxy,rfl⟩:=edge_cases z
  obtain ⟨x',rfl⟩:=e.surjective x
  obtain ⟨y',rfl⟩:=e.surjective y
  have h' : x'≠y' := fun h => hxy (congrArg e h)
  rw [← show potentialEdgeEquiv e (potentialEdge h') = potentialEdge hxy from rfl]
  rw [Set.mem_image]
  have he : (∃ y∈cross S T, (potentialEdgeEquiv e) y = (potentialEdgeEquiv e) (potentialEdge h')) ↔ potentialEdge h' ∈ cross S T := by simp
  rw [he]
  rw [potentialEdgeEquiv_potentialEdge,cross_pair,cross_pair]
  simp

end Three
end TopComb.Evasive.FourFifths
/-- info: 'TopComb.Evasive.FourFifths.GraphProperty.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.GraphProperty.transfer
/-- info: 'TopComb.Evasive.FourFifths.DecidesWithin.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.DecidesWithin.transfer
/-- info: 'TopComb.Evasive.FourFifths.Three.clique_image' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.clique_image
/-- info: 'TopComb.Evasive.FourFifths.Three.cross_image' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.cross_image
