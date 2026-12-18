module

public import TopComb.Simplicial.EdgePathCocycle
import Mathlib.Tactic.Group

/-!
# Path systems along a tree, cocycles from potentials, propagation of loop identities

Tools for computing the edge-path group `K.EdgePathGroup v₀` of an abstract simplicial complex
from an explicit spanning tree and explicit cocycles. The declarations are in the namespace
`TopComb`.

* `parentPathSystem`: the path system of a tree given by a parent function `par` that decreases a
  depth function `d` along edges; its paths end with the edge `par a → a`
  (`parentPathSystem_path`), so the loops of tree edges are trivial
  (`parentPathSystem_elem_par`), and so is the product of a cocycle along a tree path if the
  cocycle is trivial on tree edges (`edgeCocycleProd_parentPath`).
* `isEdgeCocycle_of_potential`: a function `w` is a cocycle if on each face from a generating
  family it is a coboundary, `w x y = (p x)⁻¹ * p y`.
* `EdgePathSystem.elem_eq_of_elem_eq`: if two cocycles `w` and `φ ∘ elem` agree on two edges of a
  triangle, they agree on the third (the step of an argument that computes all loops `elem`).
-/

@[expose] public section

universe u

namespace TopComb

open AbstractSimplicialComplex

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

/-! ### Path systems from a parent function -/

section Parent

variable (K) in
/-- A tree on the vertices given by a parent function `par` and a depth `d`: the parent of
`a ≠ v₀` is a neighbour one level closer to `v₀`, and `v₀` is the only vertex of depth `0`. -/
structure IsParentTree (v₀ : ι) (par : ι → ι) (d : ι → ℕ) : Prop where
  /-- The parent of `a ≠ v₀` is a neighbour of `a`. -/
  isEdge : ∀ a, a ≠ v₀ → K.IsEdge (par a) a
  /-- The parent of `a ≠ v₀` is one level closer to `v₀`. -/
  depth : ∀ a, a ≠ v₀ → d (par a) + 1 = d a
  /-- `v₀` has depth `0`. -/
  depth_base : d v₀ = 0

variable {v₀ : ι} {par : ι → ι} {d : ι → ℕ}

/-- The tree path from `v₀` to `a`, by recursion on the depth `n = d a`. -/
noncomputable def parentPathAux (hT : IsParentTree K v₀ par d) :
    ∀ (n : ℕ) (a : ι), d a = n → K.EdgePath v₀ a
  | 0, a, hn => by
    classical
    exact if h : a = v₀ then h ▸ .nil else absurd (hT.depth a h) (by omega)
  | n + 1, a, hn =>
    have hne : a ≠ v₀ := fun e => by rw [e, hT.depth_base] at hn; omega
    (parentPathAux hT n (par a) (by have := hT.depth a hne; omega)).append
      (.cons (hT.isEdge a hne) .nil)

theorem parentPathAux_base (hT : IsParentTree K v₀ par d) (n : ℕ) (hn : d v₀ = n) :
    parentPathAux hT n v₀ hn = .nil := by
  cases n with
  | zero => simp only [parentPathAux, ↓reduceDIte]
  | succ n => rw [hT.depth_base] at hn; omega

theorem parentPathAux_eq (hT : IsParentTree K v₀ par d) {a : ι} (hne : a ≠ v₀) (n : ℕ)
    (hn : d a = n) :
    parentPathAux hT n a hn = (parentPathAux hT (d (par a)) (par a) rfl).append
      (.cons (hT.isEdge a hne) .nil) := by
  have h := hT.depth a hne
  cases n with
  | zero => omega
  | succ n =>
    obtain rfl : n = d (par a) := by omega
    rw [parentPathAux]

/-- Every vertex is reachable from `v₀` along the tree. -/
theorem IsParentTree.reachable (hT : IsParentTree K v₀ par d) (a : ι) : EdgeReachable K v₀ a :=
  ⟨parentPathAux hT _ a rfl⟩

/-- The path system of a tree given by a parent function. -/
noncomputable def parentPathSystem (hT : IsParentTree K v₀ par d) : EdgePathSystem K v₀ where
  path a _ := parentPathAux hT _ a rfl
  path_base := parentPathAux_base hT _ _

theorem parentPathSystem_path (hT : IsParentTree K v₀ par d) {a : ι} (hne : a ≠ v₀)
    (ha : EdgeReachable K v₀ a) :
    (parentPathSystem hT).path a ha =
      ((parentPathSystem hT).path (par a) (hT.reachable _)).append
        (.cons (hT.isEdge a hne) .nil) :=
  parentPathAux_eq hT hne _ rfl

/-- The loop of a tree edge `par a → a` is trivial. -/
theorem parentPathSystem_elem_par (hT : IsParentTree K v₀ par d) {a : ι} (hne : a ≠ v₀)
    (ha : EdgeReachable K v₀ (par a)) (h : K.IsEdge (par a) a) :
    (parentPathSystem hT).elem ha h = 1 :=
  (parentPathSystem hT).elem_eq_one _ _ (parentPathSystem_path hT hne _)

/-- The product of a cocycle along a tree path is trivial if the cocycle is trivial on tree
edges. -/
theorem edgeCocycleProd_parentPath {G : Type*} [Group G] (w : ι → ι → G)
    (hT : IsParentTree K v₀ par d) (hw : ∀ b, b ≠ v₀ → w (par b) b = 1) (a : ι)
    (ha : EdgeReachable K v₀ a) :
    edgeCocycleProd w ((parentPathSystem hT).path a ha) = 1 := by
  suffices ∀ n a (ha : EdgeReachable K v₀ a), d a = n →
      edgeCocycleProd w ((parentPathSystem hT).path a ha) = 1 from this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    by_cases hne : a = v₀
    · subst hne
      rw [(parentPathSystem hT).path_base]
      rfl
    · rw [parentPathSystem_path hT hne, edgeCocycleProd_append, edgeCocycleProd_cons,
        edgeCocycleProd_nil, hw a hne,
        ih _ (by have := hT.depth a hne; omega) _ _ rfl]
      group

end Parent

/-! ### Cocycles from potentials -/

/-- A function `w` is a cocycle if every face lies in a face `σ` of a family `M` on which `w` is
a coboundary: `w x y = (p x)⁻¹ * p y` for `x, y ∈ σ`. -/
theorem isEdgeCocycle_of_potential {G : Type*} [Group G] {w : ι → ι → G} (M : Set (Finset ι))
    (hM : ∀ τ ∈ K, ∃ σ ∈ M, τ ⊆ σ)
    (hpot : ∀ σ ∈ M, ∃ p : ι → G, ∀ x ∈ σ, ∀ y ∈ σ, w x y = (p x)⁻¹ * p y) :
    IsEdgeCocycle K w := by
  intro a b c habc
  obtain ⟨τ, hτ, ha, hb, hc⟩ := (K.isTriangle_iff).1 habc
  obtain ⟨σ, hσ, hτσ⟩ := hM τ hτ
  obtain ⟨p, hp⟩ := hpot σ hσ
  rw [hp a (hτσ ha) b (hτσ hb), hp b (hτσ hb) c (hτσ hc), hp a (hτσ ha) c (hτσ hc)]
  group

/-! ### Propagation of loop identities -/

namespace EdgePathSystem

variable {v₀ : ι} (P : EdgePathSystem K v₀)

/-- If `elem` agrees with `φ ∘ w` on the edges `ab` and `bc` of a triangle on which `w` is a
cocycle, then it agrees on `ac`. -/
theorem elem_eq_of_elem_eq {G : Type*} [Group G] (φ : G →* K.EdgePathGroup v₀) (w : ι → ι → G)
    {a b c : ι} (ht : K.IsTriangle a b c) (hw : w a b * w b c = w a c)
    (ha : EdgeReachable K v₀ a) (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c)
    (h₁ : P.elem ha hab = φ (w a b)) (h₂ : P.elem (ha.of_isEdge hab) hbc = φ (w b c)) :
    P.elem ha hac = φ (w a c) := by
  rw [← P.elem_mul_elem ha hab hbc hac ht, h₁, h₂, ← map_mul, hw]

/-- The reverse edge: if `elem` agrees with `φ ∘ w` on `ab` and `w b a = (w a b)⁻¹`, it agrees on
`ba`. -/
theorem elem_eq_symm {G : Type*} [Group G] (φ : G →* K.EdgePathGroup v₀) (w : ι → ι → G)
    {a b : ι} (ha : EdgeReachable K v₀ a) (hab : K.IsEdge a b) (hw : w b a = (w a b)⁻¹)
    (h : P.elem ha hab = φ (w a b)) : P.elem (ha.of_isEdge hab) hab.symm = φ (w b a) := by
  rw [P.elem_symm ha hab, h, hw, map_inv]

/-- `elem` does not depend on the proofs of reachability and of the edge. -/
theorem elem_congr {a b : ι} (ha ha' : EdgeReachable K v₀ a) (h h' : K.IsEdge a b) :
    P.elem ha h = P.elem ha' h' := rfl

end EdgePathSystem

/-- Products of a cocycle commute with homomorphisms. -/
theorem map_edgeCocycleProd {G H : Type*} [Group G] [Group H] (φ : G →* H) (w : ι → ι → G)
    {a b : ι} (p : K.EdgePath a b) :
    φ (edgeCocycleProd w p) = edgeCocycleProd (fun x y => φ (w x y)) p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

end TopComb
