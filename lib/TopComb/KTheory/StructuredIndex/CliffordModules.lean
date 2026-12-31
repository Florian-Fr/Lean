module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Clifford modules with a symmetry and an involution

A Clifford module of rank `2k` and type `ε = ± 1` is a complex vector space with operators
`C(t, x)`, for `t` real and complex coordinates `x₀, …, x_{2k-1}`, such that
`C(t, x)² = t² + ∑ |xᵢ|²`, and with a conjugate-linear map `J` with `J² = ε` that commutes with all
operators. For each choice of signs for the pairs of coordinates there is an involution `γ` with
`C(t, s x) γ = γ C(t, x)`.

`TopComb.CliffordModule.ofRank` is such a module of rank `2k` and type `(-1)ᵏ`. The
operators for the next pair `(a, b)` of coordinates act on the sum of four copies of the module, by
the matrix with the blocks `C`, `Y*`, `Y`, `-C` for the quaternion `Y` with the coordinates `a` and
`b`.
-/

@[expose] public section

noncomputable section

open Module
open scoped ComplexConjugate

namespace TopComb

/-- **A Clifford module** of rank `2k` and type `ε`. -/
structure CliffordModule (k : ℕ) (ε : ℂ) where
  /-- The vector space. -/
  space : Type
  [normedAddCommGroup : NormedAddCommGroup space]
  [normedSpace : NormedSpace ℂ space]
  [finiteDimensional : FiniteDimensional ℂ space]
  /-- The operators. -/
  op : ℝ → (ℕ → ℂ) → space →ₗ[ℂ] space
  /-- The conjugate-linear map. -/
  struct : space →ₗ⋆[ℂ] space
  /-- The involutions. -/
  invol : (ℕ → ℤˣ) → space →ₗ[ℂ] space
  op_op : ∀ t x v, op t x (op t x v) =
    ((t ^ 2 + ∑ i ∈ Finset.range (2 * k), Complex.normSq (x i) : ℝ) : ℂ) • v
  struct_struct : ∀ v, struct (struct v) = ε • v
  struct_op : ∀ t x v, struct (op t x v) = op t x (struct v)
  invol_invol : ∀ s v, invol s (invol s v) = v
  struct_invol : ∀ s v, struct (invol s v) = invol s (struct v)
  op_invol : ∀ s : ℕ → ℤˣ, (∀ j, s (2 * j + 1) = s (2 * j)) → ∀ t x v,
    op t (fun i ↦ ((s i : ℤ) : ℂ) * x i) (invol s v) = invol s (op t x v)
  continuous_op : ∀ v, Continuous fun p : ℝ × (ℕ → ℂ) ↦ op p.1 p.2 v
  op_zero : ∀ t : ℝ, op t 0 = (t : ℂ) • invol fun _ ↦ -1
  finrank_space : finrank ℂ space = 4 ^ k

namespace CliffordModule

attribute [instance] normedAddCommGroup normedSpace finiteDimensional

/-- The Clifford module `ℂ` of rank zero. -/
def base : CliffordModule 0 1 where
  space := ℂ
  op t _ := (t : ℂ) • LinearMap.id
  struct := (starRingEnd ℂ).toSemilinearMap
  invol _ := LinearMap.id
  op_op t x v := by
    simp [pow_two, mul_assoc]
  struct_struct v := by simp
  struct_op t x v := by simp
  invol_invol _ _ := rfl
  struct_invol _ _ := rfl
  op_invol _ _ _ _ _ := rfl
  continuous_op v := (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
  op_zero _ := rfl
  finrank_space := finrank_self ℂ

section Step

variable {k : ℕ} {ε : ℂ} (M : CliffordModule k ε)

/-- The operator with the blocks `C(t, x)`, `Y*`, `Y`, `-C(t, x)`. -/
def stepOp (t : ℝ) (x : ℕ → ℂ) : (Fin 4 → M.space) →ₗ[ℂ] (Fin 4 → M.space) where
  toFun v := ![M.op t x (v 0) + x (2 * k) • v 2 - conj (x (2 * k + 1)) • v 3,
    M.op t x (v 1) + x (2 * k + 1) • v 2 + conj (x (2 * k)) • v 3,
    conj (x (2 * k)) • v 0 + conj (x (2 * k + 1)) • v 1 - M.op t x (v 2),
    x (2 * k) • v 1 - x (2 * k + 1) • v 0 - M.op t x (v 3)]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> module
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> module

/-- The conjugate-linear map `(v₀, v₁, v₂, v₃) ↦ (-J v₁, J v₀, -J v₃, J v₂)`. -/
def stepStruct : (Fin 4 → M.space) →ₗ⋆[ℂ] (Fin 4 → M.space) where
  toFun v := ![-M.struct (v 1), M.struct (v 0), -M.struct (v 3), M.struct (v 2)]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> module
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- The sign of the involution on the summand with the number `i`. -/
def blockSign (σ : ℤˣ) (i : Fin 4) : ℂ := if (i : ℕ) < 2 then 1 else ((σ : ℤ) : ℂ)

/-- The involution on the sum of four copies. -/
def stepInvol (s : ℕ → ℤˣ) : (Fin 4 → M.space) →ₗ[ℂ] (Fin 4 → M.space) :=
  LinearMap.pi fun i ↦ blockSign (s (2 * k)) i • M.invol s ∘ₗ LinearMap.proj i

theorem stepInvol_apply (s : ℕ → ℤˣ) (v : Fin 4 → M.space) (i : Fin 4) :
    M.stepInvol s v i = blockSign (s (2 * k)) i • M.invol s (v i) := rfl

/-- **The Clifford module of the next rank.** -/
def step : CliffordModule (k + 1) (-ε) where
  space := Fin 4 → M.space
  op := M.stepOp
  struct := M.stepStruct
  invol := M.stepInvol
  op_op t x v := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have h := M.op_op t x
    push_cast at h ⊢
    simp only [Complex.normSq_eq_conj_mul_self] at h ⊢
    ext i
    fin_cases i <;> simp [stepOp, h] <;> module
  struct_struct v := by
    ext i
    fin_cases i <;> simp [stepStruct, M.struct_struct]
  struct_op t x v := by
    ext i
    fin_cases i <;> simp [stepStruct, stepOp, M.struct_op] <;> module
  invol_invol s v := by
    ext i
    rw [stepInvol_apply, stepInvol_apply, map_smul, M.invol_invol, smul_smul]
    have h : blockSign (s (2 * k)) i * blockSign (s (2 * k)) i = 1 := by
      unfold blockSign
      rcases Int.units_eq_one_or (s (2 * k)) with h | h <;> split_ifs <;> simp [h]
    rw [h, one_smul]
  struct_invol s v := by
    ext i
    fin_cases i <;> simp [stepStruct, stepInvol_apply, blockSign, M.struct_invol]
  op_invol s hs t x v := by
    have h := M.op_invol s hs t x
    have h1 := hs k
    ext i
    rcases Int.units_eq_one_or (s (2 * k)) with h2 | h2 <;> fin_cases i <;>
      simp [stepOp, stepInvol_apply, blockSign, h, h1, h2] <;> module
  continuous_op v := by
    have h (i) : Continuous fun p : ℝ × (ℕ → ℂ) ↦ M.op p.1 p.2 (v i) := M.continuous_op (v i)
    have h1 (j : ℕ) : Continuous fun p : ℝ × (ℕ → ℂ) ↦ p.2 j :=
      (continuous_apply j).comp continuous_snd
    have h2 (j : ℕ) := Complex.continuous_conj.comp (h1 j)
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((h 0).add ((h1 _).smul continuous_const)).sub ((h2 _).smul continuous_const)
    · exact ((h 1).add ((h1 _).smul continuous_const)).add ((h2 _).smul continuous_const)
    · exact (((h2 _).smul continuous_const).add ((h2 _).smul continuous_const)).sub (h 2)
    · exact (((h1 _).smul continuous_const).sub ((h1 _).smul continuous_const)).sub (h 3)
  op_zero t := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [stepOp, stepInvol_apply, blockSign, M.op_zero]
  finrank_space := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, M.finrank_space,
      pow_succ', smul_eq_mul]

end Step

/-- **Clifford modules** of all ranks: there is a module of rank `2k` and type `(-1)ᵏ`. -/
def ofRank : (k : ℕ) → CliffordModule k ((-1) ^ k)
  | 0 => base
  | k + 1 => by
    have h : (-1 : ℂ) ^ (k + 1) = -(-1) ^ k := by ring
    exact h ▸ (ofRank k).step

end CliffordModule

end TopComb
