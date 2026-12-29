module

public import TopComb.BigradedReduction.Presentation

/-!
# Comparing free presentations

Given two presentations of the same persistence module, lift the identity first on
generators and then on relations. For a minimal presentation a round trip fixes the
equal-grade blocks of the generator matrix. If it fixes the entire generator matrix,
it fixes the equal-grade blocks of the relation matrix as well.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Classical

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K] {I J I' J' : Type}

/-- Identity on each block of generators of the same grade. -/
def BlockId (a : I → Grade) (A : Matrix I I K) : Prop :=
  ∀ i j, a i = a j → A i j = if i = j then 1 else 0

private theorem basis_sum [Fintype I] (x : I → K) :
    ∑ i, x i • Pi.single i (1 : K) = x := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

namespace Boundary

variable [Fintype I] [Fintype J] [Fintype J']
  {P : Boundary K I J} {Q : Boundary K I' J'} {V : Persistence K}
  (p : P.Presentation V) (q : Q.Presentation V)

/-- A pair of homogeneous lifts of the identity on the common cokernel. -/
structure Comparison where
  /-- Lift on the free modules of generators. -/
  gen : Matrix I' I K
  /-- Lift on the free modules of relations. -/
  syz : Matrix J' J K
  gen_graded : Graded Q.row P.row gen
  syz_graded : Graded Q.rel P.rel syz
  compatible (g : Grade) (x : I → K) :
    x ∈ piece K P.row g → q.proj g (gen *ᵥ x) = p.proj g x
  square : gen * P.mat = Q.mat * syz

theorem Presentation.lift_generators :
    ∃ X : Matrix I' I K, Graded Q.row P.row X ∧
      ∀ g x, x ∈ piece K P.row g → q.proj g (X *ᵥ x) = p.proj g x := by
  choose f hf he using fun i ↦ q.onto (P.row i) (p.proj _ (Pi.single i 1))
  let X : Matrix I' I K := Matrix.of fun i' i ↦ f i i'
  refine ⟨X, hf, ?_⟩
  intro g x hx
  conv_lhs => rw [← basis_sum x, mulVec_sum, map_sum]
  conv_rhs => rw [← basis_sum x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_smul, map_smul, map_smul, mulVec_single_one]
  by_cases hi : P.row i ≤ g
  · change x i • q.proj g (f i) = _
    rw [← q.natural hi _ (hf i), he i, p.natural hi _ (single_mem i)]
  · rw [hx i hi, zero_smul, zero_smul]

/-- The identity lifts to both stages of any two presentations, without minimality. -/
theorem Presentation.exists_comparison : Nonempty (Comparison p q) := by
  obtain ⟨X, hX, hx⟩ := p.lift_generators q
  have hcol (j : J) : p.proj (P.rel j) (P.mat.col j) = 0 := by
    apply (p.exact_at _ _ (P.graded j)).mpr
    exact ⟨Pi.single j 1, single_mem j, mulVec_single_one _ _⟩
  have h (j : J) := (q.exact_at _ _ (hX.mulVec (P.graded j))).mp
    ((hx _ _ (P.graded j)).trans (hcol j))
  choose f hf he using h
  refine ⟨⟨X, Matrix.of fun j' j ↦ f j j', hX, hf, hx, ?_⟩⟩
  exact Matrix.ext fun i' j ↦ congrFun (he j).symm i'

variable {p q}

omit [Fintype I] in
theorem Minimal.proj_eq_at_birth (hP : P.Minimal) (p : P.Presentation V)
    (i : I) (x : I → K) (hx : x ∈ piece K P.row (P.row i))
    (he : p.proj (P.row i) x = 0) : x i = 0 := by
  obtain ⟨y, hy, rfl⟩ := (p.exact_at _ _ hx).mp he
  apply Finset.sum_eq_zero
  intro j _
  by_cases hyj : P.rel j ≤ P.row i
  · by_cases h : P.mat i j = 0
    · exact mul_eq_zero_of_left h _
    · exact mul_eq_zero_of_left (hP.strict i j (le_antisymm (P.graded.le h) hyj)) _
  · exact mul_eq_zero_of_right _ (hy j hyj)

variable [Fintype I'] (X : Comparison p q) (Y : Comparison q p)

theorem Comparison.gen_blockId (hP : P.Minimal) : BlockId P.row (Y.gen * X.gen) := by
  intro i j hij
  let e : I → K := Pi.single j 1
  have he : e ∈ piece K P.row (P.row i) := hij.symm ▸ single_mem j
  have hx := X.gen_graded.mulVec he
  have hy := Y.gen_graded.mulVec hx
  have h := hP.proj_eq_at_birth p i _ ((piece K P.row _).sub_mem hy he) (by
    rw [map_sub, Y.compatible _ _ hx, X.compatible _ _ he, sub_self])
  rw [Pi.sub_apply, sub_eq_zero, mulVec_mulVec] at h
  simpa only [e, mulVec_single_one, col_apply, Pi.single_apply] using h

theorem Comparison.syz_blockId (hP : P.Minimal) (hgen : Y.gen * X.gen = 1) :
    BlockId P.rel (Y.syz * X.syz) := by
  have hc : P.mat * (Y.syz * X.syz) = P.mat := by
    rw [← Matrix.mul_assoc, ← Y.square, Matrix.mul_assoc, ← X.square, ← Matrix.mul_assoc,
      hgen, Matrix.one_mul]
  intro i j hij
  let e : J → K := Pi.single j 1
  have he : e ∈ piece K P.rel (P.rel i) := hij.symm ▸ single_mem j
  have hy := (Y.syz_graded.mul X.syz_graded).mulVec he
  have h := hP.irredundant i _ ((piece K P.rel _).sub_mem hy he) (by
    rw [mulVec_sub, mulVec_mulVec, hc, sub_self])
  rw [Pi.sub_apply, sub_eq_zero] at h
  simpa only [e, mulVec_single_one, col_apply, Pi.single_apply] using h

end Boundary

end TopComb.BigradedReduction
