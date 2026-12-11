module

public import TopComb.Cohomology.Steenrod.Diagonals
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Cup-`i` products on a simplicial set

A mod-two cochain on a simplicial set `K` is a family of functions on its simplices of
every degree (`Cochains K`). Evaluating a pair of cochains on the higher diagonal
`diag i n` of `Cohomology/Steenrod/Diagonals.lean`, pushed into `K` along an `n`-simplex, gives the
cup-`i` product `cup i a b`. It satisfies Steenrod's coboundary formula
(`cobd_cup`):

`δ (a ∪ᵢ b) = δa ∪ᵢ b + a ∪ᵢ δb + a ∪ᵢ₋₁ b + b ∪ᵢ₋₁ a`,

the last two terms absent for `i = 0`, and it is natural in `K` (`cup_pull`).
Another system of higher diagonals changes the cup-`j` square of a cocycle by a
coboundary (`cupWith_add_cupWith`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SteenrodCochains.lean`.
-/

noncomputable section

namespace TopComb.Steenrod

open CategoryTheory Simplicial SimplexCategory TensorProduct Opposite

local notation "𝔽" => ZMod 2

universe u

variable (K : SSet.{u})

/-- Mod-two cochains on `K` in every degree. -/
abbrev Cochains := ∀ p : ℕ, K _⦋p⦌ → 𝔽

variable {K}

/-- The coboundary of a function on `n`-simplices: the sum of its values on the faces. -/
def cobd1 {n : ℕ} (v : K _⦋n⦌ → 𝔽) : K _⦋n + 1⦌ → 𝔽 := fun τ => ∑ j : Fin (n + 2), v (K.δ j τ)

/-- The coboundary of cochains. -/
def cobdFun (a : Cochains K) : Cochains K
  | 0 => 0
  | n + 1 => cobd1 (a n)

/-- The coboundary of cochains. -/
def cobd : Cochains K →ₗ[𝔽] Cochains K where
  toFun := cobdFun
  map_add' a b := by
    funext n
    cases n with
    | zero => rfl
    | succ n => funext τ; simp [cobdFun, cobd1, Finset.sum_add_distrib]
  map_smul' c a := by
    funext n
    cases n with
    | zero => simp [cobdFun]
    | succ n => funext τ; simp [cobdFun, cobd1, Finset.mul_sum]

@[simp] theorem cobd_zero_apply (a : Cochains K) : cobd a 0 = 0 := rfl

@[simp] theorem cobd_succ_apply (a : Cochains K) (n : ℕ) : cobd a (n + 1) = cobd1 (a n) := rfl

/-- Evaluation of a cochain on chains of `Δ[n]`, pushed into `K` along `σ`. -/
def ev {n : ℕ} (σ : K _⦋n⦌) (a : Cochains K) : Ch n →ₗ[𝔽] 𝔽 :=
  onSimplices fun s => a s.1 (K.map s.2.op σ)

@[simp] theorem ev_ch {n p : ℕ} (σ : K _⦋n⦌) (a : Cochains K) (f : ⦋p⦌ ⟶ ⦋n⦌) :
    ev σ a (ch f) = a p (K.map f.op σ) := by
  simp [ev]

theorem ev_add {n : ℕ} (σ : K _⦋n⦌) (a b : Cochains K) : ev σ (a + b) = ev σ a + ev σ b :=
  Ch.hom_ext fun p f => by simp

theorem ev_zero {n : ℕ} (σ : K _⦋n⦌) : ev σ (0 : Cochains K) = 0 :=
  Ch.hom_ext fun p f => by simp

theorem ev_bd {n : ℕ} (σ : K _⦋n⦌) (a : Cochains K) (x : Ch n) :
    ev σ a (bd n x) = ev σ (cobd a) x := by
  suffices e : ev σ a ∘ₗ bd n = ev σ (cobd a) from LinearMap.congr_fun e x
  refine Ch.hom_ext fun p f => ?_
  cases p with
  | zero => simp
  | succ p =>
    simp [cobd1, SimplicialObject.δ, op_comp]

theorem ev_push {m n : ℕ} (σ : K _⦋n⦌) (a : Cochains K) (h : ⦋m⦌ ⟶ ⦋n⦌) (x : Ch m) :
    ev σ a (push h x) = ev (K.map h.op σ) a x := by
  suffices e : ev σ a ∘ₗ push h = ev (K.map h.op σ) a from LinearMap.congr_fun e x
  exact Ch.hom_ext fun p f => by simp [op_comp]

/-- Evaluation of a pair of cochains on `PC n`, through `σ`, multiplying the values. -/
def pr {n : ℕ} (σ : K _⦋n⦌) (a b : Cochains K) : PC n →ₗ[𝔽] 𝔽 :=
  TensorProduct.lift ((LinearMap.mul 𝔽 𝔽).compl₁₂ (ev σ a) (ev σ b))

@[simp] theorem pr_tmul {n : ℕ} (σ : K _⦋n⦌) (a b : Cochains K) (x y : Ch n) :
    pr σ a b (x ⊗ₜ y) = ev σ a x * ev σ b y := rfl

theorem pr_D {n : ℕ} (σ : K _⦋n⦌) (a b : Cochains K) (z : PC n) :
    pr σ a b (D n z) = pr σ (cobd a) b z + pr σ a (cobd b) z := by
  suffices e : pr σ a b ∘ₗ D n = pr σ (cobd a) b + pr σ a (cobd b) from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [ev_bd]

theorem pr_P {m n : ℕ} (σ : K _⦋n⦌) (a b : Cochains K) (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC m) :
    pr σ a b (P h z) = pr (K.map h.op σ) a b z := by
  suffices e : pr σ a b ∘ₗ P h = pr (K.map h.op σ) a b from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [ev_push]

theorem pr_T {n : ℕ} (σ : K _⦋n⦌) (a b : Cochains K) (z : PC n) :
    pr σ a b (T n z) = pr σ b a z := by
  suffices e : pr σ a b ∘ₗ T n = pr σ b a from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [mul_comm]

theorem pr_fs {n : ℕ} (τ : K _⦋n + 1⦌) (a b : Cochains K) (z : PC n) :
    pr τ a b (fs n z) = ∑ j : Fin (n + 2), pr (K.δ j τ) a b z := by
  simp [fs_apply, pr_P, SimplicialObject.δ]

theorem pr_add_left {n : ℕ} (σ : K _⦋n⦌) (a a' b : Cochains K) :
    pr σ (a + a') b = pr σ a b + pr σ a' b :=
  TensorProduct.ext' fun x y => by simp [ev_add, add_mul]

theorem pr_add_right {n : ℕ} (σ : K _⦋n⦌) (a b b' : Cochains K) :
    pr σ a (b + b') = pr σ a b + pr σ a b' :=
  TensorProduct.ext' fun x y => by simp [ev_add, mul_add]

theorem pr_zero_left {n : ℕ} (σ : K _⦋n⦌) (b : Cochains K) : pr σ 0 b = 0 :=
  TensorProduct.ext' fun x y => by simp [ev_zero]

theorem pr_zero_right {n : ℕ} (σ : K _⦋n⦌) (a : Cochains K) : pr σ a 0 = 0 :=
  TensorProduct.ext' fun x y => by simp [ev_zero]

/-! ### Cup-`i` products -/

/-- The cup-`i` products defined by a family `x` of elements `x i n ∈ PC n`, evaluated in
every degree. -/
def cupWith (x : ℕ → (n : ℕ) → PC n) (i : ℕ) (a b : Cochains K) : Cochains K :=
  fun n σ => pr σ a b (x i n)

/-- The correction term `a ∪ᵢ₋₁ b + b ∪ᵢ₋₁ a` for the products of `x`, zero for `i = 0`. -/
def symCupWith (x : ℕ → (n : ℕ) → PC n) : ℕ → Cochains K → Cochains K → Cochains K
  | 0, _, _ => 0
  | i + 1, a, b => cupWith x i a b + cupWith x i b a

/-- The cup-`i` product of cochains, from Steenrod's higher diagonals `diag`. -/
abbrev cup (i : ℕ) (a b : Cochains K) : Cochains K := cupWith diag i a b

/-- The correction term `a ∪ᵢ₋₁ b + b ∪ᵢ₋₁ a`, zero for `i = 0`. -/
abbrev symCup (i : ℕ) (a b : Cochains K) : Cochains K := symCupWith diag i a b

/-- The cup-zero product is the Alexander–Whitney product: front face times back face. -/
theorem cup_zero_apply (a b : Cochains K) (n : ℕ) (σ : K _⦋n⦌) :
    cup 0 a b n σ = ∑ x ∈ Finset.antidiagonal n,
      a x.1 (K.map (front n x.1).op σ) * b x.2 (K.map (back n x.2).op σ) := by
  simp [cupWith, diag_zero, AW_eq_sum]

section
variable (x : ℕ → (n : ℕ) → PC n)

theorem cupWith_add_left (i : ℕ) (a a' b : Cochains K) :
    cupWith x i (a + a') b = cupWith x i a b + cupWith x i a' b := by
  funext n σ; simp [cupWith, pr_add_left]

theorem cupWith_add_right (i : ℕ) (a b b' : Cochains K) :
    cupWith x i a (b + b') = cupWith x i a b + cupWith x i a b' := by
  funext n σ; simp [cupWith, pr_add_right]

theorem cupWith_zero_left (i : ℕ) (b : Cochains K) : cupWith x i 0 b = 0 := by
  funext n σ; simp [cupWith, pr_zero_left]

theorem cupWith_zero_right (i : ℕ) (a : Cochains K) : cupWith x i a 0 = 0 := by
  funext n σ; simp [cupWith, pr_zero_right]

theorem pr_prevSym (i n : ℕ) (σ : K _⦋n⦌) (a b : Cochains K) :
    pr σ a b (prevSym x i n) = symCupWith x i a b n σ := by
  cases i with
  | zero => simp [prevSym, symCupWith]
  | succ i => simp [prevSym, symCupWith, sym, pr_T, cupWith]

theorem cobd_cupWith_apply (i n : ℕ) (σ : K _⦋n⦌) (a b : Cochains K) :
    cobd (cupWith x i a b) n σ = pr σ a b (prevFace x i n) := by
  cases n with
  | zero => simp [prevFace]
  | succ n => simp [prevFace, pr_fs, cobd1, cupWith]

/-- **Steenrod's coboundary formula** for the cup-`i` products of any family satisfying
the defining relation of higher diagonals. -/
theorem cobd_cupWith (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n)
    (i : ℕ) (a b : Cochains K) :
    cobd (cupWith x i a b) = cupWith x i (cobd a) b + cupWith x i a (cobd b) + symCupWith x i a b := by
  funext n σ
  have e := congrArg (pr σ a b) (hx i n)
  rw [pr_D, map_add, pr_prevSym] at e
  simp only [Pi.add_apply, cobd_cupWith_apply, cupWith]
  rw [e]
  generalize pr σ a b (prevFace x i n) = u
  generalize symCupWith x i a b n σ = w
  rw [add_comm w u, add_assoc, add_self_mod_two, add_zero]

theorem symCupWith_self (i : ℕ) (a : Cochains K) : symCupWith x i a a = 0 := by
  cases i with
  | zero => rfl
  | succ i => exact add_self_mod_two _

end

theorem cup_add_left (i : ℕ) (a a' b : Cochains K) : cup i (a + a') b = cup i a b + cup i a' b :=
  cupWith_add_left _ _ _ _ _

theorem cup_add_right (i : ℕ) (a b b' : Cochains K) :
    cup i a (b + b') = cup i a b + cup i a b' :=
  cupWith_add_right _ _ _ _ _

theorem cup_zero_left (i : ℕ) (b : Cochains K) : cup i 0 b = 0 := cupWith_zero_left _ _ _

theorem cup_zero_right (i : ℕ) (a : Cochains K) : cup i a 0 = 0 := cupWith_zero_right _ _ _

/-- **Steenrod's coboundary formula** for cup-`i` products. -/
theorem cobd_cup (i : ℕ) (a b : Cochains K) :
    cobd (cup i a b) = cup i (cobd a) b + cup i a (cobd b) + symCup i a b :=
  cobd_cupWith diag D_diag i a b

theorem cobd_cobd (a : Cochains K) : cobd (cobd a) = 0 := by
  funext n τ
  rcases n with _ | _ | n
  · rfl
  · simp [cobd1]
  · simp only [cobd_succ_apply, cobd1, Pi.zero_apply, SimplicialObject.δ]
    simp only [← Functor.map_comp_apply, ← op_comp]
    exact sum_faces_faces fun h => a n (K.map h.op τ)

/-! ### Squares of cocycles -/

theorem symCup_self (i : ℕ) (a : Cochains K) : symCup i a a = 0 := symCupWith_self _ _ _

theorem cobd_cup_self (j : ℕ) (a : Cochains K) (ha : cobd a = 0) : cobd (cup j a a) = 0 := by
  rw [cobd_cup, ha, cup_zero_left, cup_zero_right, symCup_self]
  simp

theorem cobd_cupWith_self (x : ℕ → (n : ℕ) → PC n)
    (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) (j : ℕ) (a : Cochains K)
    (ha : cobd a = 0) : cobd (cupWith x j a a) = 0 := by
  rw [cobd_cupWith x hx, ha, cupWith_zero_left, cupWith_zero_right, symCupWith_self]
  simp

/-- **Independence of the higher diagonals**: two systems of higher diagonals give
cup-`j` squares of a cocycle that differ by a coboundary. -/
theorem cupWith_add_cupWith {x x' : ℕ → (n : ℕ) → PC n} (hx : IsHigherDiagonals x)
    (hx' : IsHigherDiagonals x') (j : ℕ) (a : Cochains K) (ha : cobd a = 0) :
    cupWith x j a a + cupWith x' j a a = cobd (cupWith (diff x x') j a a) := by
  funext n σ
  have e := congrArg (pr σ a a) (D_diff hx hx' j n)
  rw [pr_D, ha, pr_zero_left, pr_zero_right, map_add, map_add, map_add, pr_prevSym,
    symCupWith_self, ← cobd_cupWith_apply] at e
  simp only [LinearMap.zero_apply, add_zero, Pi.zero_apply] at e
  have e' := e.symm
  rw [add_eq_zero_iff_eq_neg, neg_mod_two] at e'
  exact e'

/-- The correction `v ∪ⱼ₋₁ v`, zero for `j = 0`. -/
def prevCup : ℕ → Cochains K → Cochains K
  | 0, _ => 0
  | j + 1, v => cup j v v

/-- Changing a cocycle by a coboundary changes its cup-`j` square by a coboundary. -/
theorem cup_change (j : ℕ) (a v : Cochains K) (ha : cobd a = 0) :
    cup j (a + cobd v) (a + cobd v) =
      cup j a a + cobd (cup (j + 1) a (cobd v) + cup j v (cobd v) + prevCup j v) := by
  have h1 : cobd (cup (j + 1) a (cobd v)) = cup j a (cobd v) + cup j (cobd v) a := by
    rw [cobd_cup, ha, cobd_cobd, cup_zero_left, cup_zero_right, symCup, symCupWith]
    simp
  have h2 : cobd (cup j v (cobd v)) + cobd (prevCup j v) = cup j (cobd v) (cobd v) := by
    rw [cobd_cup, cobd_cobd, cup_zero_right]
    cases j with
    | zero => simp [symCupWith, prevCup]
    | succ k =>
      rw [prevCup, cobd_cup, symCup_self, symCup, symCupWith]
      simp only [cup]
      generalize cupWith diag k v (cobd v) = s
      generalize cupWith diag k (cobd v) v = t
      generalize cupWith diag (k + 1) (cobd v) (cobd v) = w
      rw [← sub_eq_zero]
      abel_nf
      simp only [zsmul_mod_two]
      simp [ofNat_mod_two]
  rw [map_add, map_add, h1, add_assoc (cup j a (cobd v) + _), h2]
  simp only [cup_add_left, cup_add_right]
  abel

/-! ### Naturality -/

/-- Pulling cochains back along a map of simplicial sets. -/
def pullC {L : SSet.{u}} (g : K ⟶ L) (a : Cochains L) : Cochains K :=
  fun p σ => a p (g.app (op ⦋p⦌) σ)

theorem ev_pullC {L : SSet.{u}} (g : K ⟶ L) {n : ℕ} (σ : K _⦋n⦌) (a : Cochains L) :
    ev σ (pullC g a) = ev (g.app _ σ) a :=
  Ch.hom_ext fun p f => by simp [pullC, NatTrans.naturality_apply]

/-- Cup-`i` products are natural. -/
theorem cup_pull {L : SSet.{u}} (g : K ⟶ L) (i : ℕ) (a b : Cochains L) :
    cup i (pullC g a) (pullC g b) = pullC g (cup i a b) := by
  funext n σ
  simp [cupWith, pullC, pr, ev_pullC]

end TopComb.Steenrod
