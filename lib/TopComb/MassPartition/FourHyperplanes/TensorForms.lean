module

public import TopComb.MassPartition.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# A symmetric cubic form and a symmetric quartic form on `ℝ⁴`

For the symmetric matrix `M` with rows `(0,1,1,1)`, `(1,1,0,0)`, `(1,0,2,0)`, `(1,0,0,4)` and for
`N = M + e₀e₀ᵀ`, this file contains the symmetric trilinear form of the cubic polynomial
`x₀ xᵀMx + 6τ x₁x₂x₃` and the symmetric four-linear form of `(xᵀNx)²`. Both are written out
explicitly. The predicate `IsCommonZero τ q` collects the five equations for a frame
`q₀, q₁, q₂, q₃`; it is invariant under permutations of the frame and under scaling of its vectors.

## Main definitions

* `cubicForm`, `quarticForm`: the explicit real-valued forms.
* `cubicTensor`, `quarticTensor`: the same forms as continuous multilinear maps.
* `IsCommonZero`: the five equations.

From the formalization of arXiv:2608.23312.
-/

@[expose] public section

noncomputable section

namespace TopComb.MassPartition.FourHyperplanes

open Function

/-! ### The bilinear forms of `M` and `N` -/

/-- The symmetric bilinear form `xᵀMy` of the matrix `M` with rows
`(0,1,1,1)`, `(1,1,0,0)`, `(1,0,2,0)`, `(1,0,0,4)`. -/
def mForm (x y : E 4) : ℝ :=
  x 0 * (y 1 + y 2 + y 3) + y 0 * (x 1 + x 2 + x 3) + x 1 * y 1 + 2 * (x 2 * y 2) + 4 * (x 3 * y 3)

/-- The symmetric bilinear form `xᵀNy` of the matrix `N = M + e₀e₀ᵀ`. -/
def nForm (x y : E 4) : ℝ := mForm x y + x 0 * y 0

/-- The permanent of the last three coordinates of three vectors, that is the
symmetric trilinear form of the polynomial `6 x₁x₂x₃`. -/
def permForm (x y z : E 4) : ℝ :=
  x 1 * y 2 * z 3 + x 1 * y 3 * z 2 + x 2 * y 1 * z 3 + x 2 * y 3 * z 1 + x 3 * y 1 * z 2 +
    x 3 * y 2 * z 1

/-- The symmetric trilinear form of the cubic polynomial `x₀ xᵀMx + 6τ x₁x₂x₃`. -/
def cubicForm (τ : ℝ) (x y z : E 4) : ℝ :=
  (x 0 * mForm y z + y 0 * mForm x z + z 0 * mForm x y) / 3 + τ * permForm x y z

/-- The symmetric four-linear form of the quartic polynomial `(xᵀNx)²`. -/
def quarticForm (x y z w : E 4) : ℝ :=
  (nForm x y * nForm z w + nForm x z * nForm y w + nForm x w * nForm y z) / 3

theorem mForm_comm (x y : E 4) : mForm x y = mForm y x := by
  unfold mForm; ring

theorem nForm_comm (x y : E 4) : nForm x y = nForm y x := by
  unfold nForm; rw [mForm_comm]; ring

theorem mForm_add_right (x y y' : E 4) : mForm x (y + y') = mForm x y + mForm x y' := by
  simp only [mForm, PiLp.add_apply]; ring

theorem mForm_smul_right (r : ℝ) (x y : E 4) : mForm x (r • y) = r * mForm x y := by
  simp only [mForm, PiLp.smul_apply, smul_eq_mul]; ring

theorem mForm_add_left (x x' y : E 4) : mForm (x + x') y = mForm x y + mForm x' y := by
  simp only [mForm, PiLp.add_apply]; ring

theorem mForm_smul_left (r : ℝ) (x y : E 4) : mForm (r • x) y = r * mForm x y := by
  simp only [mForm, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### The cubic form -/

/-- Symmetry of the cubic form in the first two arguments. -/
theorem cubicForm_swap_left (τ : ℝ) (x y z : E 4) : cubicForm τ x y z = cubicForm τ y x z := by
  simp only [cubicForm, mForm, permForm]; ring

/-- Symmetry of the cubic form in the last two arguments. -/
theorem cubicForm_swap_right (τ : ℝ) (x y z : E 4) : cubicForm τ x y z = cubicForm τ x z y := by
  simp only [cubicForm, mForm, permForm]; ring

/-- On the diagonal the cubic form is the polynomial `x₀ xᵀMx + 6τ x₁x₂x₃`. -/
theorem cubicForm_self (τ : ℝ) (x : E 4) :
    cubicForm τ x x x = x 0 * mForm x x + 6 * τ * (x 1 * x 2 * x 3) := by
  simp only [cubicForm, permForm]; ring

/-- The cubic polynomial, written out in the coordinates. -/
theorem cubicForm_self_eq (τ : ℝ) (x : E 4) :
    cubicForm τ x x x = 2 * x 0 ^ 2 * x 1 + 2 * x 0 ^ 2 * x 2 + 2 * x 0 ^ 2 * x 3 +
      x 0 * x 1 ^ 2 + 2 * x 0 * x 2 ^ 2 + 4 * x 0 * x 3 ^ 2 + 6 * τ * x 1 * x 2 * x 3 := by
  simp only [cubicForm, mForm, permForm]; ring

theorem cubicForm_add_left (τ : ℝ) (x x' y z : E 4) :
    cubicForm τ (x + x') y z = cubicForm τ x y z + cubicForm τ x' y z := by
  simp only [cubicForm, mForm, permForm, PiLp.add_apply]; ring

theorem cubicForm_add_mid (τ : ℝ) (x y y' z : E 4) :
    cubicForm τ x (y + y') z = cubicForm τ x y z + cubicForm τ x y' z := by
  simp only [cubicForm, mForm, permForm, PiLp.add_apply]; ring

theorem cubicForm_add_right (τ : ℝ) (x y z z' : E 4) :
    cubicForm τ x y (z + z') = cubicForm τ x y z + cubicForm τ x y z' := by
  simp only [cubicForm, mForm, permForm, PiLp.add_apply]; ring

theorem cubicForm_smul_left (τ r : ℝ) (x y z : E 4) :
    cubicForm τ (r • x) y z = r * cubicForm τ x y z := by
  simp only [cubicForm, mForm, permForm, PiLp.smul_apply, smul_eq_mul]; ring

theorem cubicForm_smul_mid (τ r : ℝ) (x y z : E 4) :
    cubicForm τ x (r • y) z = r * cubicForm τ x y z := by
  simp only [cubicForm, mForm, permForm, PiLp.smul_apply, smul_eq_mul]; ring

theorem cubicForm_smul_right (τ r : ℝ) (x y z : E 4) :
    cubicForm τ x y (r • z) = r * cubicForm τ x y z := by
  simp only [cubicForm, mForm, permForm, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### The quartic form -/

/-- Symmetry of the quartic form in the first two arguments. -/
theorem quarticForm_swap_left (x y z w : E 4) : quarticForm x y z w = quarticForm y x z w := by
  simp only [quarticForm, nForm, mForm]; ring

/-- Symmetry of the quartic form in the two middle arguments. -/
theorem quarticForm_swap_mid (x y z w : E 4) : quarticForm x y z w = quarticForm x z y w := by
  simp only [quarticForm, nForm, mForm]; ring

/-- Symmetry of the quartic form in the last two arguments. -/
theorem quarticForm_swap_right (x y z w : E 4) : quarticForm x y z w = quarticForm x y w z := by
  simp only [quarticForm, nForm, mForm]; ring

/-- On the diagonal the quartic form is the polynomial `(xᵀNx)²`. -/
theorem quarticForm_self (x : E 4) : quarticForm x x x x = nForm x x ^ 2 := by
  simp only [quarticForm]; ring

/-- The quartic polynomial, written out in the coordinates. -/
theorem quarticForm_self_eq (x : E 4) :
    quarticForm x x x x = (x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 +
      x 1 ^ 2 + 2 * x 2 ^ 2 + 4 * x 3 ^ 2) ^ 2 := by
  simp only [quarticForm, nForm, mForm]; ring

theorem quarticForm_add_first (x x' y z w : E 4) :
    quarticForm (x + x') y z w = quarticForm x y z w + quarticForm x' y z w := by
  simp only [quarticForm, nForm, mForm, PiLp.add_apply]; ring

theorem quarticForm_add_second (x y y' z w : E 4) :
    quarticForm x (y + y') z w = quarticForm x y z w + quarticForm x y' z w := by
  simp only [quarticForm, nForm, mForm, PiLp.add_apply]; ring

theorem quarticForm_add_third (x y z z' w : E 4) :
    quarticForm x y (z + z') w = quarticForm x y z w + quarticForm x y z' w := by
  simp only [quarticForm, nForm, mForm, PiLp.add_apply]; ring

theorem quarticForm_add_fourth (x y z w w' : E 4) :
    quarticForm x y z (w + w') = quarticForm x y z w + quarticForm x y z w' := by
  simp only [quarticForm, nForm, mForm, PiLp.add_apply]; ring

theorem quarticForm_smul_first (r : ℝ) (x y z w : E 4) :
    quarticForm (r • x) y z w = r * quarticForm x y z w := by
  simp only [quarticForm, nForm, mForm, PiLp.smul_apply, smul_eq_mul]; ring

theorem quarticForm_smul_second (r : ℝ) (x y z w : E 4) :
    quarticForm x (r • y) z w = r * quarticForm x y z w := by
  simp only [quarticForm, nForm, mForm, PiLp.smul_apply, smul_eq_mul]; ring

theorem quarticForm_smul_third (r : ℝ) (x y z w : E 4) :
    quarticForm x y (r • z) w = r * quarticForm x y z w := by
  simp only [quarticForm, nForm, mForm, PiLp.smul_apply, smul_eq_mul]; ring

theorem quarticForm_smul_fourth (r : ℝ) (x y z w : E 4) :
    quarticForm x y z (r • w) = r * quarticForm x y z w := by
  simp only [quarticForm, nForm, mForm, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### Continuity -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {f g h k : X → E 4} {t : X → ℝ}

@[fun_prop]
theorem continuous_mForm (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => mForm (f p) (g p) := by
  unfold mForm; fun_prop

@[fun_prop]
theorem continuous_nForm (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => nForm (f p) (g p) := by
  unfold nForm; fun_prop

@[fun_prop]
theorem continuous_permForm (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun p => permForm (f p) (g p) (h p) := by
  unfold permForm; fun_prop

/-- The cubic form is jointly continuous in the parameter and in its three arguments. -/
@[fun_prop]
theorem continuous_cubicForm (ht : Continuous t) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun p => cubicForm (t p) (f p) (g p) (h p) := by
  unfold cubicForm; fun_prop

/-- The quartic form is jointly continuous in its four arguments. -/
@[fun_prop]
theorem continuous_quarticForm (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hk : Continuous k) : Continuous fun p => quarticForm (f p) (g p) (h p) (k p) := by
  unfold quarticForm; fun_prop

end Continuity

/-! ### The forms as multilinear maps -/

/-- The cubic form as a continuous multilinear map. -/
def cubicTensor (τ : ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E 4) ℝ where
  toFun v := cubicForm τ (v 0) (v 1) (v 2)
  map_update_add' {inst} v i x y := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [cubicForm_add_left, cubicForm_add_mid, cubicForm_add_right]
  map_update_smul' {inst} v i r x := by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [cubicForm_smul_left, cubicForm_smul_mid, cubicForm_smul_right]
  cont := by fun_prop

/-- The quartic form as a continuous multilinear map. -/
def quarticTensor : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E 4) ℝ where
  toFun v := quarticForm (v 0) (v 1) (v 2) (v 3)
  map_update_add' {inst} v i x y := by
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [quarticForm_add_first, quarticForm_add_second, quarticForm_add_third,
        quarticForm_add_fourth]
  map_update_smul' {inst} v i r x := by
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [quarticForm_smul_first, quarticForm_smul_second, quarticForm_smul_third,
        quarticForm_smul_fourth]
  cont := by fun_prop

@[simp]
theorem cubicTensor_apply (τ : ℝ) (v : Fin 3 → E 4) :
    cubicTensor τ v = cubicForm τ (v 0) (v 1) (v 2) := rfl

@[simp]
theorem quarticTensor_apply (v : Fin 4 → E 4) :
    quarticTensor v = quarticForm (v 0) (v 1) (v 2) (v 3) := rfl

/-- The cubic tensor is symmetric. -/
theorem cubicTensor_comp_perm (τ : ℝ) (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → E 4) :
    cubicTensor τ (fun i => v (σ i)) = cubicTensor τ v := by
  have h : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      cubicForm τ (v i) (v j) (v k) = cubicForm τ (v 0) (v 1) (v 2) := by
    intro i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik ⊢ <;>
      (simp only [cubicForm, mForm, permForm]; ring)
  exact h _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))

/-- The quartic form of the vectors of a tuple at four distinct places does not depend on the
order of the places. -/
theorem quarticForm_eq_of_distinct (v : Fin 4 → E 4) {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    quarticForm (v i) (v j) (v k) (v l) = quarticForm (v 0) (v 1) (v 2) (v 3) := by
  have hs : ∀ a b : Fin 4, nForm (v a) (v b) = nForm (v b) (v a) := fun _ _ => nForm_comm _ _
  unfold quarticForm
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> simp at hik hjk <;>
    fin_cases l <;> simp at hil hjl hkl ⊢ <;>
    first
    | ring1
    | (simp only [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]; done)
    | (simp only [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]; ring)

/-- The quartic tensor is symmetric. -/
theorem quarticTensor_comp_perm (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → E 4) :
    quarticTensor (fun i => v (σ i)) = quarticTensor v :=
  quarticForm_eq_of_distinct v (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide))

/-! ### The five equations -/

/-- The five equations for a frame `q₀, q₁, q₂, q₃`: the cubic form vanishes on each three of the
vectors, and the quartic form vanishes on all four. -/
def IsCommonZero (τ : ℝ) (q : Fin 4 → E 4) : Prop :=
  cubicForm τ (q 1) (q 2) (q 3) = 0 ∧ cubicForm τ (q 0) (q 2) (q 3) = 0 ∧
    cubicForm τ (q 0) (q 1) (q 3) = 0 ∧ cubicForm τ (q 0) (q 1) (q 2) = 0 ∧
    quarticForm (q 0) (q 1) (q 2) (q 3) = 0

variable {τ : ℝ} {q : Fin 4 → E 4}

/-- For a common zero, the cubic form vanishes on any three distinct vectors of the frame. -/
theorem IsCommonZero.cubicForm_eq_zero (h : IsCommonZero τ q) {i j k : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : cubicForm τ (q i) (q j) (q k) = 0 := by
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  have hl := cubicForm_swap_left τ
  have hr := cubicForm_swap_right τ
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> simp at hik hjk ⊢ <;>
    first
    | assumption
    | rwa [hl]
    | rwa [hr]
    | rwa [hl, hr]
    | rwa [hr, hl]
    | rwa [hl, hr, hl]

/-- The common zeros are invariant under permutations and scalings of the frame. -/
theorem IsCommonZero.smul_perm (h : IsCommonZero τ q) (s : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    IsCommonZero τ fun i => s i • q (σ i) := by
  have hc : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      cubicForm τ (s i • q (σ i)) (s j • q (σ j)) (s k • q (σ k)) = 0 := by
    intro i j k hij hik hjk
    rw [cubicForm_smul_left, cubicForm_smul_mid, cubicForm_smul_right,
      h.cubicForm_eq_zero (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)]
    simp
  refine ⟨hc _ _ _ (by decide) (by decide) (by decide), hc _ _ _ (by decide) (by decide)
    (by decide), hc _ _ _ (by decide) (by decide) (by decide), hc _ _ _ (by decide) (by decide)
    (by decide), ?_⟩
  have hq := quarticTensor_comp_perm σ q
  simp only [quarticTensor_apply] at hq
  rw [quarticForm_smul_first, quarticForm_smul_second, quarticForm_smul_third,
    quarticForm_smul_fourth, hq, h.2.2.2.2]
  simp

end TopComb.MassPartition.FourHyperplanes
