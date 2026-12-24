module

public import TopComb.Cohomology.SteenrodSquares.NormalizedDiagonals
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Systems in the fourth tensor power of the chains of a simplex

The module `PC4 n = PC n ⊗ PC n` is the fourth tensor power of the chains of `Δ[n]`. It has the
boundary `D4`, the swap `T4 = T ⊗ T`, the sum `fs4` of the faces, and a contraction `H4` onto the
fourth power of the first vertex (`Steenrod.D4_H4`). A *system* is a family `z i n ∈ PC4 n` with
`D4 (z i n) = (1 + T4) (z (i-1) n) + ∑ⱼ (δ j) (z i (n-1))` (`Steenrod.IsSystem4`). Two systems with
the same augmentation are joined by the homotopy `Steenrod.htpy4` (`Steenrod.D4_htpy4`).

The Cartan formula for Steenrod squares compares two such systems, see
`Cohomology/SteenrodSquares/Cartan.lean`.
-/

noncomputable section

namespace TopComb.Steenrod

open CategoryTheory Simplicial SimplexCategory TensorProduct Opposite

local notation "𝔽" => ZMod 2

/-- Closes an equation in a module over `ZMod 2` that holds after cancelling
equal pairs. -/
local macro "char_two" : tactic =>
  `(tactic| ((rw [← sub_eq_zero]; abel_nf) <;>
    (simp only [zsmul_mod_two, nsmul_mod_two, smul_smul]; push_cast;
      simp [ofNat_mod_two, neg_mod_two])))

/-- The fourth tensor power of the chains of `Δ[n]`. -/
abbrev PC4 (n : ℕ) := PC n ⊗[𝔽] PC n

instance PC4.instAddCommGroup (n : ℕ) : AddCommGroup (PC4 n) :=
  Module.addCommMonoidToAddCommGroup 𝔽

theorem PC4.hom_ext {n : ℕ} {M : Type*} [AddCommMonoid M] [Module 𝔽 M] {φ ψ : PC4 n →ₗ[𝔽] M}
    (h : ∀ x y, φ (x ⊗ₜ y) = ψ (x ⊗ₜ y)) (z : PC4 n) : φ z = ψ z :=
  LinearMap.congr_fun (TensorProduct.ext' h) z

/-- The boundary. -/
def D4 (n : ℕ) : PC4 n →ₗ[𝔽] PC4 n := (D n).rTensor (PC n) + (D n).lTensor (PC n)

theorem D4_tmul {n : ℕ} (x y : PC n) : D4 n (x ⊗ₜ y) = D n x ⊗ₜ y + x ⊗ₜ D n y := rfl

/-- The swap in both pairs. -/
def T4 (n : ℕ) : PC4 n →ₗ[𝔽] PC4 n := TensorProduct.map (T n) (T n)

theorem T4_tmul {n : ℕ} (x y : PC n) : T4 n (x ⊗ₜ y) = T n x ⊗ₜ T n y := rfl

/-- A map of simplices acting on all factors. -/
def P4 {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) : PC4 m →ₗ[𝔽] PC4 n := TensorProduct.map (P h) (P h)

theorem P4_tmul {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (x y : PC m) :
    P4 h (x ⊗ₜ y) = P h x ⊗ₜ P h y := rfl

/-- The sum of all faces. -/
def fs4 (n : ℕ) : PC4 n →ₗ[𝔽] PC4 (n + 1) := ∑ j : Fin (n + 2), P4 (δ j)

theorem fs4_apply {n : ℕ} (z : PC4 n) : fs4 n z = ∑ j : Fin (n + 2), P4 (δ j) z := by
  rw [fs4, LinearMap.sum_apply]

/-- The augmentation. -/
def aug4 (n : ℕ) : PC4 n →ₗ[𝔽] 𝔽 :=
  TensorProduct.lift ((LinearMap.mul 𝔽 𝔽).compl₁₂ (aug2 n) (aug2 n))

theorem aug4_tmul {n : ℕ} (x y : PC n) : aug4 n (x ⊗ₜ y) = aug2 n x * aug2 n y := rfl

/-- The square of the first vertex. -/
def v2 (n : ℕ) : PC n := v0 n ⊗ₜ v0 n

/-- The projection of pairs onto the square of the first vertex. -/
def eps2 (n : ℕ) : PC n →ₗ[𝔽] PC n := (aug2 n).smulRight (v2 n)

theorem eps2_apply {n : ℕ} (x : PC n) : eps2 n x = aug2 n x • v2 n := rfl

/-- The contraction of the fourth power. -/
def H4 (n : ℕ) : PC4 n →ₗ[𝔽] PC4 n :=
  (Hc n).rTensor (PC n) + TensorProduct.map (eps2 n) (Hc n)

theorem H4_tmul {n : ℕ} (x y : PC n) :
    H4 n (x ⊗ₜ y) = Hc n x ⊗ₜ y + eps2 n x ⊗ₜ Hc n y := rfl

theorem aug2_D {n : ℕ} (z : PC n) : aug2 n (D n z) = 0 := by
  suffices e : aug2 n ∘ₗ D n = 0 from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by
    rw [LinearMap.comp_apply, D_tmul, map_add, aug2_tmul, aug2_tmul, aug_bd, aug_bd, zero_mul,
      mul_zero, add_zero, LinearMap.zero_apply]

theorem D_v2 (n : ℕ) : D n (v2 n) = 0 := by
  rw [v2, D_tmul, bd_v0, zero_tmul, tmul_zero, add_zero]

/-- **The contraction**: `D4 H4 + H4 D4` is the identity up to the vertex. -/
theorem D4_H4 {n : ℕ} (z : PC4 n) :
    D4 n (H4 n z) = z + aug4 n z • (v2 n ⊗ₜ v2 n) + H4 n (D4 n z) := by
  refine PC4.hom_ext (φ := D4 n ∘ₗ H4 n)
    (ψ := LinearMap.id + (aug4 n).smulRight (v2 n ⊗ₜ v2 n) + H4 n ∘ₗ D4 n) (fun x y => ?_) z
  have e : (aug2 n x * aug2 n y) • (v2 n ⊗ₜ[𝔽] v2 n) = eps2 n x ⊗ₜ eps2 n y := by
    rw [eps2_apply, eps2_apply, smul_tmul_smul]
  have hx : D n (Hc n x) = x + eps2 n x + Hc n (D n x) := D_Hc x
  have hy : D n (Hc n y) = y + eps2 n y + Hc n (D n y) := D_Hc y
  have h1 : D n (eps2 n x) = 0 := by rw [eps2_apply, map_smul, D_v2, smul_zero]
  have h2 : eps2 n (D n x) = 0 := by rw [eps2_apply, aug2_D, zero_smul]
  simp only [LinearMap.comp_apply, H4_tmul, map_add, D4_tmul, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, aug4_tmul, hx, hy, h1, h2,
    zero_tmul, add_tmul, tmul_add]
  rw [e]
  char_two

theorem P4_comp {l m n : ℕ} (h : ⦋l⦌ ⟶ ⦋m⦌) (h' : ⦋m⦌ ⟶ ⦋n⦌) (z : PC4 l) :
    P4 (h ≫ h') z = P4 h' (P4 h z) :=
  PC4.hom_ext (φ := P4 (h ≫ h')) (ψ := P4 h' ∘ₗ P4 h) (fun x y => by
    rw [LinearMap.comp_apply, P4_tmul, P4_tmul, P4_tmul, P_comp, P_comp]) z

theorem D4_P4 {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC4 m) : D4 n (P4 h z) = P4 h (D4 m z) :=
  PC4.hom_ext (φ := D4 n ∘ₗ P4 h) (ψ := P4 h ∘ₗ D4 m) (fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, P4_tmul, D4_tmul, D4_tmul, map_add, P4_tmul,
      P4_tmul, D_P, D_P]) z

theorem D4_T4 {n : ℕ} (z : PC4 n) : D4 n (T4 n z) = T4 n (D4 n z) :=
  PC4.hom_ext (φ := D4 n ∘ₗ T4 n) (ψ := T4 n ∘ₗ D4 n) (fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, T4_tmul, D4_tmul, D4_tmul, map_add, T4_tmul,
      T4_tmul, D_T, D_T]) z

theorem T4_P4 {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC4 m) : T4 n (P4 h z) = P4 h (T4 m z) :=
  PC4.hom_ext (φ := T4 n ∘ₗ P4 h) (ψ := P4 h ∘ₗ T4 m) (fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, P4_tmul, T4_tmul, T4_tmul, P4_tmul,
      T_P, T_P]) z

theorem T4_T4 {n : ℕ} (z : PC4 n) : T4 n (T4 n z) = z :=
  PC4.hom_ext (φ := T4 n ∘ₗ T4 n) (ψ := LinearMap.id) (fun x y => by
    rw [LinearMap.comp_apply, T4_tmul, T4_tmul, T_T, T_T, LinearMap.id_apply]) z

theorem aug4_T4 {n : ℕ} (z : PC4 n) : aug4 n (T4 n z) = aug4 n z :=
  PC4.hom_ext (φ := aug4 n ∘ₗ T4 n) (ψ := aug4 n) (fun x y => by
    rw [LinearMap.comp_apply, T4_tmul, aug4_tmul, aug4_tmul, aug2_T, aug2_T]) z

theorem aug4_P4 {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC4 m) : aug4 n (P4 h z) = aug4 m z :=
  PC4.hom_ext (φ := aug4 n ∘ₗ P4 h) (ψ := aug4 m) (fun x y => by
    rw [LinearMap.comp_apply, P4_tmul, aug4_tmul, aug4_tmul, aug2_P, aug2_P]) z

theorem aug4_H4 {n : ℕ} (z : PC4 n) : aug4 n (H4 n z) = 0 :=
  PC4.hom_ext (φ := aug4 n ∘ₗ H4 n) (ψ := 0) (fun x y => by
    rw [LinearMap.comp_apply, H4_tmul, map_add, aug4_tmul, aug4_tmul, aug2_Hc, aug2_Hc, zero_mul,
      mul_zero, add_zero, LinearMap.zero_apply]) z

theorem aug4_fs4 {n : ℕ} {z : PC4 n} (hz : aug4 n z = 0) : aug4 (n + 1) (fs4 n z) = 0 := by
  rw [fs4_apply, map_sum]
  exact Finset.sum_eq_zero fun j _ => (aug4_P4 _ _).trans hz

theorem D4_fs4 {n : ℕ} (z : PC4 n) : D4 (n + 1) (fs4 n z) = fs4 n (D4 n z) := by
  rw [fs4_apply, fs4_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => D4_P4 _ _

theorem T4_fs4 {n : ℕ} (z : PC4 n) : T4 (n + 1) (fs4 n z) = fs4 n (T4 n z) := by
  rw [fs4_apply, fs4_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => T4_P4 _ _

theorem fs4_fs4 {n : ℕ} (z : PC4 n) : fs4 (n + 1) (fs4 n z) = 0 := by
  simp only [fs4_apply, map_sum, ← P4_comp]
  rw [Finset.sum_comm]
  exact sum_faces_faces fun h => P4 h z

/-! ### Systems -/

/-- Symmetrization. -/
def sym4 (n : ℕ) : PC4 n →ₗ[𝔽] PC4 n := LinearMap.id + T4 n

theorem sym4_apply {n : ℕ} (z : PC4 n) : sym4 n z = z + T4 n z := rfl

theorem sym4_sym4 {n : ℕ} (z : PC4 n) : sym4 n (sym4 n z) = 0 := by
  simp only [sym4_apply, map_add, T4_T4]
  char_two

theorem D4_sym4 {n : ℕ} (z : PC4 n) : D4 n (sym4 n z) = sym4 n (D4 n z) := by
  rw [sym4_apply, sym4_apply, map_add, D4_T4]

theorem sym4_fs4 {n : ℕ} (z : PC4 n) : sym4 (n + 1) (fs4 n z) = fs4 n (sym4 n z) := by
  rw [sym4_apply, sym4_apply, map_add, T4_fs4]

theorem aug4_sym4 {n : ℕ} (z : PC4 n) : aug4 n (sym4 n z) = 0 := by
  rw [sym4_apply, map_add, aug4_T4]
  exact add_self_mod_two _

/-- The symmetrized previous term `(1 + T4) (z (i-1) n)`, `0` for `i = 0`. -/
def prevSym4 (z : ℕ → (n : ℕ) → PC4 n) : ℕ → (n : ℕ) → PC4 n
  | 0, _ => 0
  | i + 1, n => sym4 n (z i n)

/-- The faces of `z i (n-1)`, `0` for `n = 0`. -/
def prevFace4 (z : ℕ → (n : ℕ) → PC4 n) (i : ℕ) : (n : ℕ) → PC4 n
  | 0 => 0
  | m + 1 => fs4 m (z i m)

theorem prevSym4_zero (z : ℕ → (n : ℕ) → PC4 n) (n : ℕ) : prevSym4 z 0 n = 0 := rfl

theorem prevSym4_succ (z : ℕ → (n : ℕ) → PC4 n) (i n : ℕ) :
    prevSym4 z (i + 1) n = sym4 n (z i n) := rfl

theorem prevFace4_zero (z : ℕ → (n : ℕ) → PC4 n) (i : ℕ) : prevFace4 z i 0 = 0 := rfl

theorem prevFace4_succ (z : ℕ → (n : ℕ) → PC4 n) (i n : ℕ) :
    prevFace4 z i (n + 1) = fs4 n (z i n) := rfl

/-- **Systems** in the fourth tensor power:
`D4 (z i n) = (1 + T4) (z (i-1) n) + ∑ⱼ (δ j) (z i (n-1))`. -/
def IsSystem4 (z : ℕ → (n : ℕ) → PC4 n) : Prop :=
  ∀ i n, D4 n (z i n) = prevSym4 z i n + prevFace4 z i n

/-- **The homotopy between two systems.** -/
def htpy4 (z z' : ℕ → (n : ℕ) → PC4 n) : ℕ → (n : ℕ) → PC4 n
  | 0, 0 => H4 0 (z 0 0 + z' 0 0)
  | 0, n + 1 => H4 (n + 1) (z 0 (n + 1) + z' 0 (n + 1) + fs4 n (htpy4 z z' 0 n))
  | i + 1, 0 => H4 0 (z (i + 1) 0 + z' (i + 1) 0 + sym4 0 (htpy4 z z' i 0))
  | i + 1, n + 1 => H4 (n + 1) (z (i + 1) (n + 1) + z' (i + 1) (n + 1) +
      sym4 (n + 1) (htpy4 z z' i (n + 1)) + fs4 n (htpy4 z z' (i + 1) n))

variable {z z' : ℕ → (n : ℕ) → PC4 n}

theorem htpy4_eq (i n : ℕ) : htpy4 z z' i n =
    H4 n (z i n + z' i n + prevSym4 (htpy4 z z') i n + prevFace4 (htpy4 z z') i n) := by
  cases i <;> cases n <;> simp only [htpy4, prevSym4, prevFace4, add_zero]

theorem aug4_htpy4 (i n : ℕ) : aug4 n (htpy4 z z' i n) = 0 := by
  rw [htpy4_eq, aug4_H4]

theorem aug4_prevSym4 (z : ℕ → (n : ℕ) → PC4 n) (i n : ℕ) : aug4 n (prevSym4 z i n) = 0 := by
  cases i with
  | zero => exact map_zero _
  | succ i => exact aug4_sym4 _

theorem aug4_prevFace4 (h : ∀ i n, aug4 n (z i n) = 0) (i n : ℕ) :
    aug4 n (prevFace4 z i n) = 0 := by
  cases n with
  | zero => exact map_zero _
  | succ n => exact aug4_fs4 (h i n)

theorem fs4_prevFace4 (z : ℕ → (n : ℕ) → PC4 n) (i n : ℕ) : fs4 n (prevFace4 z i n) = 0 := by
  cases n with
  | zero => exact map_zero _
  | succ n => exact fs4_fs4 _

theorem sym4_prevSym4 (z : ℕ → (n : ℕ) → PC4 n) (i n : ℕ) : sym4 n (prevSym4 z i n) = 0 := by
  cases i with
  | zero => exact map_zero _
  | succ i => exact sym4_sym4 _

/-- **Two systems with the same augmentation are homotopic**:
`D4 (e i n) = z i n + z' i n + (1 + T4) (e (i-1) n) + ∑ⱼ (δ j) (e i (n-1))` for
`e = htpy4 z z'`. -/
theorem D4_htpy4 (hz : IsSystem4 z) (hz' : IsSystem4 z')
    (ha : ∀ i n, aug4 n (z i n) = aug4 n (z' i n)) (i n : ℕ) :
    D4 n (htpy4 z z' i n) =
      z i n + z' i n + prevSym4 (htpy4 z z') i n + prevFace4 (htpy4 z z') i n := by
  have haug : ∀ i n, aug4 n (z i n + z' i n + prevSym4 (htpy4 z z') i n +
      prevFace4 (htpy4 z z') i n) = 0 := fun i n => by
    rw [map_add, map_add, map_add, ha, aug4_prevSym4, aug4_prevFace4 aug4_htpy4, add_zero,
      add_zero]
    exact add_self_mod_two _
  have step : ∀ i n, D4 n (z i n + z' i n + prevSym4 (htpy4 z z') i n +
      prevFace4 (htpy4 z z') i n) = 0 → D4 n (htpy4 z z' i n) =
        z i n + z' i n + prevSym4 (htpy4 z z') i n + prevFace4 (htpy4 z z') i n := fun i n h => by
    rw [htpy4_eq, D4_H4, h, haug, zero_smul, map_zero, add_zero, add_zero]
  induction i generalizing n with
  | zero =>
    induction n with
    | zero =>
      refine step 0 0 ?_
      rw [map_add, map_add, map_add, hz, hz']
      simp only [prevSym4_zero, prevFace4_zero, map_zero, add_zero]
    | succ n ihn =>
      refine step 0 (n + 1) ?_
      rw [map_add, map_add, map_add, hz, hz']
      simp only [prevFace4_succ]
      rw [D4_fs4, ihn]
      simp only [prevSym4_zero, map_add, map_zero, fs4_prevFace4]
      char_two
  | succ i ihi =>
    induction n with
    | zero =>
      refine step (i + 1) 0 ?_
      rw [map_add, map_add, map_add, hz, hz']
      simp only [prevSym4_succ]
      rw [D4_sym4, ihi]
      simp only [prevFace4_zero, map_add, map_zero, sym4_prevSym4]
      char_two
    | succ n ihn =>
      refine step (i + 1) (n + 1) ?_
      rw [map_add, map_add, map_add, hz, hz']
      simp only [prevSym4_succ, prevFace4_succ]
      rw [D4_sym4, ihi, D4_fs4, ihn]
      simp only [prevSym4_succ, prevFace4_succ, map_add, fs4_prevFace4, sym4_prevSym4, sym4_fs4]
      char_two

end TopComb.Steenrod
