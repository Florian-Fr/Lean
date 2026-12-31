import RandomThresholds.PruningTreeContraction

/-! Expanding any number of tree vertices to disjoint trees, including
infinite trees for free cyclic factors, preserves tree structure when
there is one connector per quotient-tree edge. -/
namespace RandomThresholds.Pruning

open SimpleGraph

variable {V T : Type*} {G : SimpleGraph V} {A : SimpleGraph T} (φ : V → T)

/-- If all actual fibers are trees and all crossing edges lie uniquely
over edges of an incidence tree, the actual graph itself is a tree.
No finite vertex or finite block-cardinality hypothesis is used. -/
theorem tree_of_tree_fibers (hA : A.IsTree) (hG : G.Connected)
    (hfiber : ∀ t, (G.induce {v : V | φ v = t}).IsTree)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v → A.Adj (φ u) (φ v))
    (hunique : ∀ ⦃u v a b : V⦄, G.Adj u v → G.Adj a b →
      φ u ≠ φ v → φ u = φ a → φ v = φ b → u = a ∧ v = b) :
    G.IsTree := by
  let B (t : T) := G.induce {v : V | φ v = t}
  let H := fiberUnion φ B
  have hH : H.IsAcyclic := fiberUnion_acyclic φ B fun t => (hfiber t).isAcyclic
  have hHG : H ≤ G := fiberUnion_le φ B fun _ => le_rfl
  obtain ⟨S,hHS,hSG,hS⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hHG hH
  have hGS : G ≤ S := by
    intro u v huv
    by_cases h : φ u = φ v
    · exact hHS ⟨φ v,h,rfl,huv⟩
    · exact bridge_mem_spanning hSG hS.connected
        (crossing_isBridge φ hA hcross hunique huv h)
  rwa [le_antisymm hSG hGS] at hS

section Expansion

universe u v
variable {I : Type u} (A : SimpleGraph I) (W : I → Type v)
variable (B : ∀ i, SimpleGraph (W i))
variable (port : ∀ i j, A.Adj i j → W i)

/-- A vertex expansion graph on the dependent disjoint union. Internal
edges are fiber edges; a crossing edge joins the specified pair of ports. -/
def treeExpansion : SimpleGraph (Σ i, W i) where
  Adj x y :=
    (∃ h : x.1 = y.1, (B y.1).Adj (h ▸ x.2) y.2) ∨
    (∃ h : A.Adj x.1 y.1, x.2 = port x.1 y.1 h ∧ y.2 = port y.1 x.1 h.symm)
  symm := ⟨fun {x y} h => by
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    rcases h with ⟨he,h⟩|⟨h,hx,hy⟩
    · change i = j at he
      subst j
      exact Or.inl ⟨rfl,h.symm⟩
    · exact Or.inr ⟨h.symm,hy,hx⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨he,h⟩|⟨h,_,_⟩
    · simp at h
    · exact A.irrefl h⟩

theorem treeExpansion_cross {x y : Σ i, W i}
    (h : (treeExpansion A W B port).Adj x y) (hne : x.1 ≠ y.1) :
    A.Adj x.1 y.1 := by
  rcases h with ⟨h,_⟩|⟨h,_,_⟩
  · exact False.elim (hne h)
  · exact h

theorem treeExpansion_cross_unique {x y a b : Σ i, W i}
    (hxy : (treeExpansion A W B port).Adj x y)
    (hab : (treeExpansion A W B port).Adj a b)
    (hne : x.1 ≠ y.1) (hxa : x.1 = a.1) (hyb : y.1 = b.1) :
    x = a ∧ y = b := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  rcases a with ⟨i',a⟩
  rcases b with ⟨j',b⟩
  change i = i' at hxa
  change j = j' at hyb
  subst i'
  subst j'
  rcases hxy with ⟨h,_⟩|⟨h,hx,hy⟩
  · exact False.elim (hne h)
  rcases hab with ⟨h',_⟩|⟨h',ha,hb⟩
  · exact False.elim (hne h')
  exact ⟨congrArg (Sigma.mk i) (hx.trans ha.symm),congrArg (Sigma.mk j) (hy.trans hb.symm)⟩

/-- The actual internal fiber of an expansion is graph-isomorphic to
the original chosen vertex tree. -/
def treeExpansion_fiberEquiv (i : I) :
    W i ≃ {x : Σ j, W j // x.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun x := x.2 ▸ x.1.2
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,rfl⟩
    rfl

def treeExpansion_fiberIso (i : I) :
    B i ≃g (treeExpansion A W B port).induce {x : Σ j, W j | x.1 = i} where
  toEquiv := treeExpansion_fiberEquiv W i
  map_rel_iff' := by
    intro x y
    change (treeExpansion A W B port).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (B i).Adj x y
    constructor
    · rintro (⟨h,hxy⟩|⟨h,_,_⟩)
      · exact hxy
      · exact False.elim (A.irrefl h)
    · exact fun h => Or.inl ⟨rfl,h⟩

theorem treeExpansion_fiber_tree (hB : ∀ i, (B i).IsTree) (i : I) :
    ((treeExpansion A W B port).induce {x : Σ j, W j | x.1 = i}).IsTree :=
  (treeExpansion_fiberIso A W B port i).isTree_iff.mp (hB i)

/-- An expansion with connected fibers and connected incidence graph is
connected, via lifting quotient walks along existing connector edges. -/
theorem treeExpansion_connected (hA : A.Connected) (hB : ∀ i, (B i).Connected) :
    (treeExpansion A W B port).Connected := by
  let _ : Nonempty (Σ i, W i) := by
    obtain ⟨i⟩ := hA.nonempty
    obtain ⟨w⟩ := (hB i).nonempty
    exact ⟨⟨i,w⟩⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨p⟩ := hA x.1 y.1
  apply lift_reachable (G := treeExpansion A W B port)
    (H := A) Sigma.fst _ _ p x y rfl rfl
  · rintro ⟨i,x⟩ ⟨j,y⟩ hij
    change i = j at hij
    subst j
    let f : B i →g treeExpansion A W B port := {
      toFun := Sigma.mk i
      map_rel' := fun h => Or.inl ⟨rfl,h⟩ }
    exact ((hB i) x y).map f
  · intro i j hij
    exact ⟨⟨i,port i j hij⟩,⟨j,port j i hij.symm⟩,rfl,rfl,Or.inr ⟨hij,rfl,rfl⟩⟩

/-- Arbitrary tree expansion preserves tree structure, with actual
vertices, fiber edges, and specified connector edges. -/
theorem treeExpansion_isTree (hA : A.IsTree) (hB : ∀ i, (B i).IsTree) :
    (treeExpansion A W B port).IsTree :=
  tree_of_tree_fibers Sigma.fst hA
    (treeExpansion_connected A W B port hA.connected (fun i => (hB i).connected))
    (treeExpansion_fiber_tree A W B port hB)
    (fun {_ _} h hn => treeExpansion_cross A W B port h hn)
    (fun {_ _ _ _} h₁ h₂ hn he₁ he₂ => treeExpansion_cross_unique A W B port h₁ h₂ hn he₁ he₂)

end Expansion

#print axioms tree_of_tree_fibers
#print axioms treeExpansion_isTree

end RandomThresholds.Pruning
