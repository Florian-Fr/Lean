module

public import TopComb.BigradedReduction.Presentation
public import Mathlib.Data.Matrix.Block

/-!
# Graded cancellation of an identity block

For a boundary with blocks `[1, D; E, F]`, restricting the quotient map to the second
summand of the target gives a presentation by `F - E * D`. This works in each grade
and is compatible with the structure maps. It applies to the cancellation in Figure 6
of arXiv:2612.05934.
-/

@[expose] public section

noncomputable section

open Matrix Sum

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K] {I J L : Type} {a : I → Grade} {b : J → Grade}
  {c : L → Grade} {g : Grade}

theorem elim_mem {x : I → K} {y : J → K} (hx : x ∈ piece K a g) (hy : y ∈ piece K b g) :
    Sum.elim x y ∈ piece K (Sum.elim a b) g := by
  rintro (i | j)
  · exact hx i
  · exact hy j

theorem inl_mem {x : I ⊕ J → K} (hx : x ∈ piece K (Sum.elim a b) g) :
    x ∘ inl ∈ piece K a g :=
  fun i ↦ hx (inl i)

theorem inr_mem {x : I ⊕ J → K} (hx : x ∈ piece K (Sum.elim a b) g) :
    x ∘ inr ∈ piece K b g :=
  fun j ↦ hx (inr j)

/-- Homogeneous coefficient blocks with the indicated source and target grades. -/
structure Blocks (K : Type u) [Field K] (a : I → Grade) (b : J → Grade) (c : L → Grade) where
  /-- Lower left block, mapping the first summand to the second. -/
  E : Matrix J I K
  /-- Upper right block, mapping the second summand to the first. -/
  D : Matrix I L K
  /-- Lower right block, between the second summands. -/
  F : Matrix J L K
  gradedE : Graded b a E
  gradedD : Graded a c D
  gradedF : Graded b c F

namespace Blocks

variable [DecidableEq I] (B : Blocks K a b c)

/-- The block boundary with the first summands paired by the identity. -/
def boundary : Boundary K (I ⊕ J) (I ⊕ L) where
  row := Sum.elim a b
  rel := Sum.elim a c
  mat := fromBlocks 1 B.D B.E B.F
  graded := by
    rintro (i | l)
    · have h : (1 : Matrix I I K).col i ∈ piece K a (a i) := by
        intro j hj
        exact ite_eq_right (show j ≠ i by rintro rfl; exact hj le_rfl)
      rintro (u | j)
      · exact h u
      · exact B.gradedE i j
    · rintro (i | j)
      · exact B.gradedD l i
      · exact B.gradedF l j

variable [Fintype I]

/-- The graded Schur complement of the identity block. -/
def schur : Boundary K J L where
  row := b
  rel := c
  mat := B.F - B.E * B.D
  graded l := (piece K b (c l)).sub_mem (B.gradedF l) ((B.gradedE.mul B.gradedD) l)

/-- Inclusion of the second summand in the target. -/
def includeRight : (J → K) →ₗ[K] (I ⊕ J → K) where
  toFun x := Sum.elim 0 x
  map_add' x y := by ext (i | j) <;> simp
  map_smul' r x := by ext (i | j) <;> simp

omit [DecidableEq I] [Fintype I] in
theorem includeRight_mem {x : J → K} (hx : x ∈ piece K b g) :
    includeRight x ∈ piece K (Sum.elim a b) g := elim_mem (Submodule.zero_mem _) hx

variable [Fintype L]

theorem boundary_apply (x : I ⊕ L → K) :
    B.boundary.mat *ᵥ x =
      Sum.elim (x ∘ inl + B.D *ᵥ (x ∘ inr)) (B.E *ᵥ (x ∘ inl) + B.F *ᵥ (x ∘ inr)) := by
  rw [boundary, fromBlocks_mulVec, one_mulVec]

theorem boundary_apply_elim (u : I → K) (y : L → K) :
    B.boundary.mat *ᵥ Sum.elim u y =
      Sum.elim (u + B.D *ᵥ y) (B.E *ᵥ u + B.F *ᵥ y) :=
  B.boundary_apply _

/-- Killing the first component of a boundary vector gives exactly the Schur complement. -/
theorem image_iff (x : J → K) (g : Grade) :
    (∃ z ∈ piece K B.boundary.rel g, B.boundary.mat *ᵥ z = includeRight x) ↔
      ∃ y ∈ piece K B.schur.rel g, B.schur.mat *ᵥ y = x := by
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z ∘ inr, inr_mem hz, ?_⟩
    rw [B.boundary_apply] at he
    have h₁ : z ∘ inl + B.D *ᵥ (z ∘ inr) = 0 := funext fun i ↦ congrFun he (inl i)
    have h₂ : B.E *ᵥ (z ∘ inl) + B.F *ᵥ (z ∘ inr) = x :=
      funext fun j ↦ congrFun he (inr j)
    rw [eq_neg_of_add_eq_zero_left h₁, mulVec_neg, mulVec_mulVec, add_comm] at h₂
    change (B.F - B.E * B.D) *ᵥ (z ∘ inr) = x
    rw [sub_mulVec, sub_eq_add_neg, h₂]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sum.elim (-(B.D *ᵥ y)) y,
      elim_mem ((piece K a g).neg_mem (B.gradedD.mulVec hy)) hy, ?_⟩
    rw [B.boundary_apply_elim, neg_add_cancel, mulVec_neg, mulVec_mulVec, add_comm]
    change Sum.elim (0 : I → K) _ = Sum.elim (0 : I → K) ((B.F - B.E * B.D) *ᵥ y)
    rw [sub_mulVec, sub_eq_add_neg]

variable {V : Persistence K} (p : B.boundary.Presentation V)

/-- The second summand surjects onto the cokernel after eliminating the first one. -/
theorem onto_right (g : Grade) (v : V.obj g) :
    ∃ x ∈ piece K b g, p.proj g (includeRight x) = v := by
  obtain ⟨z, hz, rfl⟩ := p.onto g v
  let u := z ∘ inl
  let y := Sum.elim u (0 : L → K)
  have hy : y ∈ piece K B.boundary.rel g := elim_mem (inl_mem hz) (Submodule.zero_mem _)
  have h := B.boundary.graded.mulVec hy
  have hzero := (p.exact_at g _ h).mpr ⟨y, hy, rfl⟩
  have he : includeRight (z ∘ inr - B.E *ᵥ u) = z - B.boundary.mat *ᵥ y := by
    unfold y
    rw [B.boundary_apply_elim, mulVec_zero, mulVec_zero, add_zero, add_zero]
    ext (i | j)
    · exact (sub_self (z (inl i))).symm
    · rfl
  refine ⟨z ∘ inr - B.E *ᵥ u, (piece K b g).sub_mem (inr_mem hz)
    (B.gradedE.mulVec (inl_mem hz)), ?_⟩
  rw [he, map_sub, hzero, sub_zero]

/-- Graded identity cancellation, as used in Theorem 17 of arXiv:2612.05934. -/
def cancel : B.schur.Presentation V where
  proj g := (p.proj g).comp includeRight
  natural h x hx := p.natural h (includeRight x) (includeRight_mem hx)
  onto := B.onto_right p
  exact_at g x hx :=
    (p.exact_at g _ (includeRight_mem hx)).trans (B.image_iff x g)

end Blocks

end TopComb.BigradedReduction
