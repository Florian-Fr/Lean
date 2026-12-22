module

public import NeuralCodes.Network
public import NeuralCodes.Switch
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import Mathlib.Tactic.FinCases

/-!
# Variable complexes in the graph of a formula

Each copy of the join of two intervals uses both poles, two feet and two tips. Distinct copies
intersect only along the axis. The edges they share with the public graph are the sides of the
square and the two signals.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

open Vertex

variable {m n : ℕ}

/-- Embed the six vertices of a variable complex using the labels of variable `i`. -/
def emb (n : ℕ) (i : Fin m) : Fin 6 ↪ Vertex m n where
  toFun := fun k => match k with
    | 0 => pole true
    | 1 => pole false
    | 2 => foot i false
    | 3 => foot i true
    | 4 => tip i true
    | 5 => tip i false
  inj' := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp

/-- The variable complex on the vertices of the formula. -/
def bBall (n : ℕ) (i : Fin m) := ball.map (emb n i)

/-- One of the two fillings of the square. -/
def bSide (n : ℕ) (i : Fin m) (b : Bool) := (side b).map (emb n i)

/-- The axis and the legs of variable `i`. -/
def bTree (n : ℕ) (i : Fin m) := tree.map (emb n i)

private theorem map_join {ι κ : Type*} [DecidableEq κ]
    (K L : PreAbstractSimplicialComplex ι) (f : ι → κ) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun τ => ?_
  change τ ∈ (K ⊔ L).map f ↔ τ ∈ K.map f ∨ τ ∈ L.map f
  rw [mem_map_iff, mem_map_iff, mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, hτ⟩
    exact Or.imp (fun h => ⟨σ, h, hτ⟩) (fun h => ⟨σ, h, hτ⟩) hσ
  · rintro (⟨σ, h, rfl⟩ | ⟨σ, h, rfl⟩)
    · exact ⟨σ, Or.inl h, rfl⟩
    · exact ⟨σ, Or.inr h, rfl⟩

private theorem map_mono {ι κ : Type*} [DecidableEq κ]
    {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) (f : ι → κ) : K.map f ≤ L.map f := by
  intro σ hσ
  obtain ⟨τ, ht, rfl⟩ := mem_map_iff.mp hσ
  exact mem_map_iff.mpr ⟨τ, h ht, rfl⟩

/-- The two variable signals have the prescribed labels. -/
@[simp]
theorem signal_eq (n : ℕ) (i : Fin m) (b : Bool) :
    (signal b).image (emb n i) = edge (.sig i b) := by
  cases b <;> simp [signal, edge, emb]

/-- The path through the endpoints consists of the axis and the two legs. -/
theorem bTree_eq (n : ℕ) (i : Fin m) :
    bTree n i = simplex (edge .axis) ⊔ simplex (edge (.leg i true)) ⊔
      simplex (edge (.leg i false)) := by
  simp only [bTree, tree, map_join, map_simplex, image_insert, image_singleton, edge]
  rw [pair_comm (emb n i 2)]
  rfl

/-- The square consists of the path through the endpoints and the base. -/
theorem bEquator_eq (n : ℕ) (i : Fin m) :
    equator.map (emb n i) = bTree n i ⊔ simplex (edge (.base i)) := by
  simp only [equator, map_join, map_simplex, image_insert, image_singleton, edge]
  rw [pair_comm (emb n i 2)]
  rfl

/-- Choosing the value `b` for variable `i` exposes the corresponding signal edge. -/
theorem bBall_collapse (n : ℕ) (i : Fin m) (b : Bool) :
    CollapsesTo (bBall n i) (bSide n i b ⊔ simplex (edge (.sig i b))) := by
  simpa only [bBall, bSide, map_join, map_simplex, signal_eq] using
    (ball_collapses b).map (emb n i) (emb n i).injective

/-- The collapse after release of the base leaves the path and the opposite signal. -/
theorem bSide_collapse (n : ℕ) (i : Fin m) (b : Bool) :
    CollapsesTo (bSide n i b) (bTree n i ⊔ simplex (edge (.sig i (!b)))) := by
  simpa only [bSide, bTree, map_join, map_simplex, signal_eq] using
    (side_collapses b).map (emb n i) (emb n i).injective

/-- The filling of the square is a subcomplex of the variable complex. -/
theorem bSide_le_ball (n : ℕ) (i : Fin m) (b : Bool) : bSide n i b ≤ bBall n i :=
  le_sup_left.trans (bBall_collapse n i b).le

/-- Each filling contains the entire square. -/
theorem bEquator_le_side (n : ℕ) (i : Fin m) (b : Bool) :
    equator.map (emb n i) ≤ bSide n i b :=
  map_mono (equator_le_side b) _

variable {i j : Fin m} {σ : Finset (Vertex m n)}

private theorem bBall_vertex (h : σ ∈ bBall n i) {x : Vertex m n} (hx : x ∈ σ) :
    x ∈ ({pole true, pole false, foot i true, foot i false, tip i true, tip i false} :
      Finset (Vertex m n)) := by
  obtain ⟨τ, -, rfl⟩ := mem_map_iff.mp h
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  fin_cases k <;> simp [emb]

/-- Variable complexes contain no interior vertices of the disks. -/
theorem bBall_public {g : Gate m n} {k : ℕ} (hx : inside g k ∈ σ)
    (h : σ ∈ bBall n i) : False := by
  simpa using bBall_vertex h hx

/-- Different variable complexes meet only along the axis. -/
theorem bBall_inter (n : ℕ) {i j : Fin m} (h : i ≠ j) :
    bBall n i ⊓ bBall n j ≤ simplex (edge .axis) := by
  intro σ hσ
  obtain ⟨hi, hj⟩ := mem_inf.mp hσ
  refine mem_simplex.mpr ⟨((bBall n i).isRelLowerSet_faces hi).1, ?_⟩
  intro x hx
  have h₁ := bBall_vertex hi hx
  have h₂ := bBall_vertex hj hx
  cases x <;> simp [edge] at h₁ h₂ ⊢ <;> grind

private theorem bBall_pair {u v : Vertex m n} (h : {u, v} ∈ bBall n i) :
    u ∈ ({pole true, pole false, foot i true, foot i false, tip i true, tip i false} :
      Finset (Vertex m n)) ∧
    v ∈ ({pole true, pole false, foot i true, foot i false, tip i true, tip i false} :
      Finset (Vertex m n)) :=
  ⟨bBall_vertex h (mem_insert_self _ _), bBall_vertex h (by simp)⟩

private theorem bEquator_edges (i : Fin m) (w : Wire m n)
    (h : w = .axis ∨ (∃ b, w = .leg i b) ∨ w = .base i) :
    edge w ∈ equator.map (emb n i) := by
  rw [bEquator_eq, bTree_eq]
  have he : edge w ∈ simplex (edge w) := by
    apply mem_simplex.mpr
    exact ⟨by cases w <;> simp [edge], Subset.rfl⟩
  rcases h with rfl | ⟨b, rfl⟩ | rfl
  · exact Or.inl (Or.inl (Or.inl he))
  · cases b
    · exact Or.inl (Or.inr he)
    · exact Or.inl (Or.inl (Or.inr he))
  · exact Or.inr he

/-- The variable complex contains just the four wires of the square and the two signals. -/
theorem bBall_edges (i : Fin m) (w : Wire m n) :
    edge w ∈ bBall n i ↔
      w = .axis ∨ (∃ b, w = .leg i b) ∨ w = .base i ∨ ∃ b, w = .sig i b := by
  constructor
  · intro h
    cases w <;> simp only [edge] at h <;> have hp := bBall_pair h <;>
      simp at hp ⊢ <;> grind
  · intro h
    rcases or_assoc.symm.mp (or_assoc.symm.mp h) with h | ⟨b, rfl⟩
    · exact bSide_le_ball n i true <| bEquator_le_side n i true <|
        bEquator_edges i w (or_assoc.mp h)
    · rw [← signal_eq, bBall, image_mem_map_iff (emb n i).injective]
      exact (ball_collapses b).le (signal_mem_target b b)

/-- Each filling contains the same four sides of the square and just the opposite signal. -/
theorem bSide_edges (i : Fin m) (b : Bool) (w : Wire m n) :
    edge w ∈ bSide n i b ↔
      w = .axis ∨ (∃ c, w = .leg i c) ∨ w = .base i ∨ w = .sig i (!b) := by
  constructor
  · intro h
    rcases (bBall_edges i w).mp (bSide_le_ball n i b h) with h' | h' | h' | ⟨c, rfl⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · rw [← signal_eq, bSide, image_mem_map_iff (emb n i).injective] at h
      have hne : c ≠ b := fun hcb => signal_notMem_side b (hcb ▸ h)
      have heq : c = !b := by cases c <;> cases b <;> simp_all
      exact Or.inr (Or.inr (Or.inr (by rw [heq])))
  · intro h
    rcases or_assoc.symm.mp (or_assoc.symm.mp h) with h | rfl
    · exact bEquator_le_side n i b (bEquator_edges i w (or_assoc.mp h))
    · rw [← signal_eq, bSide, image_mem_map_iff (emb n i).injective]
      exact other_signal_mem_side b

private theorem join_mem {K L : PreAbstractSimplicialComplex (Fin 6)} {τ : Finset (Fin 6)} :
    τ ∈ K ⊔ L ↔ τ ∈ K ∨ τ ∈ L := Iff.rfl

/-- The first collapse preserves every vertex of the variable complex. -/
theorem bBall_singletons (i : Fin m) (b : Bool) (hc : σ.card = 1)
    (hσ : σ ∈ bBall n i) : σ ∈ bSide n i b ⊔ simplex (edge (.sig i b)) := by
  obtain ⟨τ, -, rfl⟩ := mem_map_iff.mp hσ
  rw [card_image_of_injective _ (emb n i).injective] at hc
  obtain ⟨x, rfl⟩ := card_eq_one.mp hc
  rw [← signal_eq, bSide, ← map_simplex, ← map_join, image_mem_map_iff (emb n i).injective]
  suffices ∀ j : Fin 6, {j} ∈ side b ⊔ simplex (signal b) from this x
  cases b <;> simp only [side, Bool.false_eq_true, ↓reduceIte, join_mem,
    singleton_mem_simplex] <;> decide

/-- The second collapse preserves every vertex of the filling. -/
theorem bSide_singletons (i : Fin m) (b : Bool) (hc : σ.card = 1)
    (hσ : σ ∈ bSide n i b) : σ ∈ bTree n i ⊔ simplex (edge (.sig i (!b))) := by
  obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
  rw [card_image_of_injective _ (emb n i).injective] at hc
  obtain ⟨x, rfl⟩ := card_eq_one.mp hc
  rw [← signal_eq, bTree, ← map_simplex, ← map_join, image_mem_map_iff (emb n i).injective]
  suffices ∀ j : Fin 6, {j} ∈ side b → {j} ∈ tree ⊔ simplex (signal (!b)) from this x hτ
  cases b <;> simp only [side, tree, Bool.false_eq_true, ↓reduceIte, join_mem,
    singleton_mem_simplex] <;> decide

end NeuralCodes.SAT
