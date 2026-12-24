module

public import TopComb.Cohomology.SteenrodSquares.Quadruples
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The Cartan formula for cochains

Let `a`, `c` be mod-two cocycles on a simplicial set and let `∪ᵢ` be the products of any system `x`
of higher diagonals. Then

`(a ∪ c) ∪ᵢ (a ∪ c) + ∑_{s + t = i} (a ∪ₛ a) ∪ (c ∪ₜ c)`

is the coboundary of an explicit natural cochain `Steenrod.cartanHtpy x i a c`
(`Steenrod.cobd_cartanHtpy`).

**Proof.** Both sides are values, on `a ⊗ a ⊗ c ⊗ c`, of families of elements of the fourth tensor
power of the chains of `Δ[n]`: `Steenrod.prodSystem` for `(a ∪ c) ∪ᵢ (b ∪ d)` and
`Steenrod.sumSystem` for `∑_{s + t = i} (a ∪ₛ b) ∪ τˢ(c ∪ₜ d)`, `τ` the exchange of `c` and `d`.
The coboundary formula for `∪ᵢ` shows that both are systems in the sense of
`Steenrod.IsSystem4`, because an element of the tensor power is determined by its values on the
cochains of `Δ[n]` (`Steenrod.eq_of_pr4`). So they are homotopic by `Steenrod.D4_htpy4`.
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

universe u

variable {K : SSet.{u}}

/-! ### Evaluation of four cochains -/

/-- Evaluation of four cochains through a simplex `σ`. -/
def pr4 {n : ℕ} (σ : K _⦋n⦌) (a b c d : Cochains K) : PC4 n →ₗ[𝔽] 𝔽 :=
  TensorProduct.lift ((LinearMap.mul 𝔽 𝔽).compl₁₂ (pr σ a b) (pr σ c d))

theorem pr4_tmul {n : ℕ} (σ : K _⦋n⦌) (a b c d : Cochains K) (x y : PC n) :
    pr4 σ a b c d (x ⊗ₜ y) = pr σ a b x * pr σ c d y := rfl

theorem pr4_eq_zero_left {n : ℕ} {σ : K _⦋n⦌} {a b : Cochains K} (h : pr σ a b = 0)
    (c d : Cochains K) (z : PC4 n) : pr4 σ a b c d z = 0 :=
  PC4.hom_ext (φ := pr4 σ a b c d) (ψ := 0) (fun x y => by
    rw [pr4_tmul, h, LinearMap.zero_apply, zero_mul, LinearMap.zero_apply]) z

theorem pr4_eq_zero_right {n : ℕ} {σ : K _⦋n⦌} (a b : Cochains K) {c d : Cochains K}
    (h : pr σ c d = 0) (z : PC4 n) : pr4 σ a b c d z = 0 :=
  PC4.hom_ext (φ := pr4 σ a b c d) (ψ := 0) (fun x y => by
    rw [pr4_tmul, h, LinearMap.zero_apply, mul_zero, LinearMap.zero_apply]) z

theorem pr4_D4 {n : ℕ} (σ : K _⦋n⦌) (a b c d : Cochains K) (z : PC4 n) :
    pr4 σ a b c d (D4 n z) = pr4 σ (cobd a) b c d z + pr4 σ a (cobd b) c d z +
      pr4 σ a b (cobd c) d z + pr4 σ a b c (cobd d) z :=
  PC4.hom_ext (φ := pr4 σ a b c d ∘ₗ D4 n) (ψ := pr4 σ (cobd a) b c d + pr4 σ a (cobd b) c d +
      pr4 σ a b (cobd c) d + pr4 σ a b c (cobd d)) (fun x y => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, D4_tmul, map_add, pr4_tmul, pr_D]
    ring) z

theorem pr4_T4 {n : ℕ} (σ : K _⦋n⦌) (a b c d : Cochains K) (z : PC4 n) :
    pr4 σ a b c d (T4 n z) = pr4 σ b a d c z :=
  PC4.hom_ext (φ := pr4 σ a b c d ∘ₗ T4 n) (ψ := pr4 σ b a d c) (fun x y => by
    rw [LinearMap.comp_apply, T4_tmul, pr4_tmul, pr4_tmul, pr_T, pr_T]) z

theorem pr4_P4 {m n : ℕ} (σ : K _⦋n⦌) (a b c d : Cochains K) (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC4 m) :
    pr4 σ a b c d (P4 h z) = pr4 (K.map h.op σ) a b c d z :=
  PC4.hom_ext (φ := pr4 σ a b c d ∘ₗ P4 h) (ψ := pr4 (K.map h.op σ) a b c d) (fun x y => by
    rw [LinearMap.comp_apply, P4_tmul, pr4_tmul, pr4_tmul, pr_P, pr_P]) z

theorem pr4_fs4 {n : ℕ} (τ : K _⦋n + 1⦌) (a b c d : Cochains K) (z : PC4 n) :
    pr4 τ a b c d (fs4 n z) = ∑ j : Fin (n + 2), pr4 (K.δ j τ) a b c d z := by
  rw [fs4_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => pr4_P4 τ a b c d (δ j) z

/-- **The operation of a family** `z`, on four cochains. -/
def op4 (z : ℕ → (n : ℕ) → PC4 n) (i : ℕ) (a b c d : Cochains K) : Cochains K :=
  fun n σ => pr4 σ a b c d (z i n)

/-- The correction term of an operation, `0` for `i = 0`. -/
def symOp4 (F : ℕ → Cochains K → Cochains K → Cochains K → Cochains K → Cochains K) :
    ℕ → Cochains K → Cochains K → Cochains K → Cochains K → Cochains K
  | 0, _, _, _, _ => 0
  | i + 1, a, b, c, d => F i a b c d + F i b a d c

theorem pr4_prevSym4 (z : ℕ → (n : ℕ) → PC4 n) (i n : ℕ) (σ : K _⦋n⦌) (a b c d : Cochains K) :
    pr4 σ a b c d (prevSym4 z i n) = symOp4 (op4 z) i a b c d n σ := by
  cases i with
  | zero => exact map_zero _
  | succ i =>
    rw [prevSym4_succ, sym4_apply, map_add, pr4_T4]
    rfl

theorem pr4_prevFace4 (z : ℕ → (n : ℕ) → PC4 n) (i n : ℕ) (σ : K _⦋n⦌) (a b c d : Cochains K) :
    pr4 σ a b c d (prevFace4 z i n) = cobd (op4 z i a b c d) n σ := by
  cases n with
  | zero => exact map_zero _
  | succ n =>
    rw [prevFace4_succ, pr4_fs4]
    rfl

/-! ### Separation by evaluations -/

/-- The simplicial set `Δ[n]`. -/
def std (n : ℕ) : SSet.{0} := yoneda.obj ⦋n⦌

/-- Its top simplex. -/
def top (n : ℕ) : std n _⦋n⦌ := 𝟙 ⦋n⦌

theorem std_map_top {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : (std n).map f.op (top n) = f :=
  Category.comp_id f

open Classical in
/-- The cochain that is one on a simplex `s` of `Δ[n]` and zero on the others. -/
def ind {n : ℕ} (s : Smp n) : Cochains (std n) := fun p (f : ⦋p⦌ ⟶ ⦋n⦌) =>
  if (⟨p, f⟩ : Smp n) = s then 1 else 0

theorem ev_ind {n : ℕ} (s : Smp n) (x : Ch n) :
    ev (top n) (ind s) x = (Finsupp.basisSingleOne (R := 𝔽)).repr x s := by
  suffices e : ev (top n) (ind s) = Finsupp.lapply s from LinearMap.congr_fun e x
  refine Ch.hom_ext fun p f => ?_
  rw [ev_ch, std_map_top]
  exact (Finsupp.single_apply (M := 𝔽)).symm

/-- The basis of the pairs of simplices. -/
def pairBasis (n : ℕ) : Module.Basis (Smp n × Smp n) 𝔽 (PC n) :=
  Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne

theorem pr_ind {n : ℕ} (s t : Smp n) (x : PC n) :
    pr (top n) (ind s) (ind t) x = (pairBasis n).repr x (s, t) := by
  suffices e : pr (top n) (ind s) (ind t) = (pairBasis n).coord (s, t) from
    LinearMap.congr_fun e x
  refine TensorProduct.ext' fun x y => ?_
  rw [pr_tmul, ev_ind, ev_ind, Module.Basis.coord_apply, pairBasis,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- **Elements of the fourth tensor power are determined by their values on cochains** of
`Δ[n]`. -/
theorem eq_of_pr4 {n : ℕ} {z z' : PC4 n}
    (h : ∀ a b c d : Cochains (std n), pr4 (top n) a b c d z = pr4 (top n) a b c d z') :
    z = z' := by
  have key : ∀ (s t u v : Smp n) (z : PC4 n), pr4 (top n) (ind s) (ind t) (ind u) (ind v) z =
      ((pairBasis n).tensorProduct (pairBasis n)).repr z ((s, t), (u, v)) := by
    intro s t u v z
    refine PC4.hom_ext (φ := pr4 (top n) (ind s) (ind t) (ind u) (ind v))
      (ψ := ((pairBasis n).tensorProduct (pairBasis n)).coord ((s, t), (u, v)))
      (fun x y => ?_) z
    rw [pr4_tmul, pr_ind, pr_ind, Module.Basis.coord_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  refine ((pairBasis n).tensorProduct (pairBasis n)).ext_elem fun i => ?_
  rw [← key, ← key]
  exact h _ _ _ _

/-- **A family is a system if its operation satisfies the coboundary formula.** -/
theorem isSystem4_of_cobd {z : ℕ → (n : ℕ) → PC4 n}
    (h : ∀ (K : SSet.{0}) (i : ℕ) (a b c d : Cochains K), cobd (op4 z i a b c d) =
      op4 z i (cobd a) b c d + op4 z i a (cobd b) c d + op4 z i a b (cobd c) d +
        op4 z i a b c (cobd d) + symOp4 (op4 z) i a b c d) : IsSystem4 z := by
  intro i n
  refine eq_of_pr4 fun a b c d => ?_
  rw [pr4_D4, map_add, pr4_prevSym4, pr4_prevFace4, h]
  simp only [Pi.add_apply]
  change _ = _ + (pr4 _ _ _ _ _ _ + pr4 _ _ _ _ _ _ + pr4 _ _ _ _ _ _ + pr4 _ _ _ _ _ _ + _)
  char_two

/-! ### The product system -/

/-- The Alexander–Whitney diagonal of chains. -/
def dl (n : ℕ) : Ch n →ₗ[𝔽] PC n := onSimplices fun s => P s.2 (AW s.1)

theorem ev_cup_zero {n : ℕ} (σ : K _⦋n⦌) (a c : Cochains K) (x : Ch n) :
    ev σ (cup 0 a c) x = pr σ a c (dl n x) := by
  suffices e : ev σ (cup 0 a c) = pr σ a c ∘ₗ dl n from LinearMap.congr_fun e x
  refine Ch.hom_ext fun p f => ?_
  rw [LinearMap.comp_apply, dl, onSimplices_ch, pr_P, ev_ch, cup, cupWith, diag_zero]

variable (x : ℕ → (n : ℕ) → PC n)

/-- The family of the operation `(a ∪ c) ∪ᵢ (b ∪ d)`. -/
def prodSystem (i n : ℕ) : PC4 n :=
  TensorProduct.tensorTensorTensorComm 𝔽 (Ch n) (Ch n) (Ch n) (Ch n)
    (TensorProduct.map (dl n) (dl n) (x i n))

theorem pr4_tttComm {n : ℕ} (σ : K _⦋n⦌) (a b c d : Cochains K) (w : PC4 n) :
    pr4 σ a b c d (TensorProduct.tensorTensorTensorComm 𝔽 (Ch n) (Ch n) (Ch n) (Ch n) w) =
      pr4 σ a c b d w := by
  refine PC4.hom_ext (φ := pr4 σ a b c d ∘ₗ
    (TensorProduct.tensorTensorTensorComm 𝔽 (Ch n) (Ch n) (Ch n) (Ch n)).toLinearMap)
    (ψ := pr4 σ a c b d) (fun x y => ?_) w
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [add_tmul, map_add, map_add, hx, hx']
  | tmul x x' =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [tmul_add, map_add, map_add, hy, hy']
    | tmul y y' =>
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.tensorTensorTensorComm_tmul, pr4_tmul, pr4_tmul, pr_tmul, pr_tmul, pr_tmul,
        pr_tmul]
      ring

theorem op4_prodSystem (i : ℕ) (a b c d : Cochains K) :
    op4 (prodSystem x) i a b c d = cupWith x i (cup 0 a c) (cup 0 b d) := by
  funext n σ
  rw [op4, prodSystem, pr4_tttComm, cupWith]
  suffices e : pr4 σ a c b d ∘ₗ TensorProduct.map (dl n) (dl n) = pr σ (cup 0 a c) (cup 0 b d) from
    LinearMap.congr_fun e _
  refine TensorProduct.ext' fun u v => ?_
  rw [LinearMap.comp_apply, map_tmul, pr4_tmul, pr_tmul, ev_cup_zero, ev_cup_zero]

theorem cobd_cup_zero (a b : Cochains K) :
    cobd (cup 0 a b) = cup 0 (cobd a) b + cup 0 a (cobd b) := by
  rw [cobd_cup]
  exact add_zero _

variable {x}

theorem isSystem4_prodSystem (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) :
    IsSystem4 (prodSystem x) := by
  refine isSystem4_of_cobd fun K i a b c d => ?_
  have hs : symOp4 (op4 (prodSystem x)) i a b c d =
      symCupWith x i (cup 0 a c) (cup 0 b d) := by
    cases i with
    | zero => rfl
    | succ i => rw [symOp4, op4_prodSystem, op4_prodSystem, symCupWith]
  rw [hs]
  simp only [op4_prodSystem]
  rw [cobd_cupWith x hx, cobd_cup_zero, cobd_cup_zero, cupWith_add_left, cupWith_add_right]
  abel

/-! ### The sum system -/

variable (x)

/-- `T` for odd `s`, the identity for even `s`. -/
def twist (s : ℕ) {n : ℕ} (z : PC n) : PC n := if Even s then z else T n z

/-- The product `∪ₜ` with the arguments exchanged for odd `s`. -/
def cupTwist (s t : ℕ) (c d : Cochains K) : Cochains K :=
  if Even s then cupWith x t c d else cupWith x t d c

theorem pr_twist (s : ℕ) {n : ℕ} (σ : K _⦋n⦌) (t : ℕ) (c d : Cochains K) :
    pr σ c d (twist s (x t n)) = cupTwist x s t c d n σ := by
  rw [twist, cupTwist]
  split_ifs
  · rfl
  · exact pr_T σ c d _

theorem cupTwist_succ (s t : ℕ) (c d : Cochains K) :
    cupTwist x (s + 1) t c d = cupTwist x s t d c := by
  rw [cupTwist, cupTwist]
  by_cases h : Even s
  · rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.2 h.add_one)]
  · rw [ite_eq_right h, ite_eq_left (Nat.not_even_iff_odd.1 h).add_one]

theorem cupTwist_self (s t : ℕ) (c : Cochains K) : cupTwist x s t c c = cupWith x t c c :=
  ite_self _

/-- The family of the operation `∑_{s + t = i} (a ∪ₛ b) ∪ τˢ(c ∪ₜ d)`. -/
def sumSystem (i n : ℕ) : PC4 n :=
  ∑ s ∈ Finset.antidiagonal i, ∑ u ∈ Finset.antidiagonal n,
    TensorProduct.map (P (front n u.1)) (P (back n u.2))
      (x s.1 u.1 ⊗ₜ twist s.1 (x s.2 u.2))

theorem op4_sumSystem (i : ℕ) (a b c d : Cochains K) : op4 (sumSystem x) i a b c d =
    ∑ s ∈ Finset.antidiagonal i, cup 0 (cupWith x s.1 a b) (cupTwist x s.1 s.2 c d) := by
  funext n σ
  rw [op4, sumSystem, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum, cup_zero_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_tmul, pr4_tmul, pr_P, pr_P, pr_twist]
  rfl

theorem cupTwist_add_left (s t : ℕ) (c c' d : Cochains K) :
    cupTwist x s t (c + c') d = cupTwist x s t c d + cupTwist x s t c' d := by
  rw [cupTwist, cupTwist, cupTwist]
  split_ifs
  · exact cupWith_add_left _ _ _ _ _
  · exact cupWith_add_right _ _ _ _ _

variable {x}

theorem cobd_cupTwist (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) (s t : ℕ)
    (c d : Cochains K) : cobd (cupTwist x s t c d) =
      cupTwist x s t (cobd c) d + cupTwist x s t c (cobd d) + symCupWith x t c d := by
  have hs : symCupWith x t d c = symCupWith x t c d := by
    cases t with
    | zero => rfl
    | succ t => exact add_comm _ _
  rw [cupTwist, cupTwist, cupTwist]
  split_ifs
  · exact cobd_cupWith x hx t c d
  · rw [cobd_cupWith x hx, hs, add_comm (cupWith x t (cobd d) c)]

theorem symCupWith_succ_eq (s t : ℕ) (c d : Cochains K) :
    symCupWith x (t + 1) c d = cupTwist x s t c d + cupTwist x (s + 1) t c d := by
  rw [cupTwist_succ, symCupWith, cupTwist, cupTwist]
  split_ifs
  · rfl
  · exact add_comm _ _

theorem symSum (i : ℕ) (a b c d : Cochains K) :
    ∑ s ∈ Finset.antidiagonal i, cup 0 (symCupWith x s.1 a b) (cupTwist x s.1 s.2 c d) +
      ∑ s ∈ Finset.antidiagonal i, cup 0 (cupWith x s.1 a b) (symCupWith x s.2 c d) =
        symOp4 (op4 (sumSystem x)) i a b c d := by
  cases i with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton, symCupWith,
      symCupWith, cup_zero_left, cup_zero_right, add_zero]
    rfl
  | succ i =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', symCupWith,
      symCupWith, cup_zero_left, cup_zero_right, zero_add, zero_add, symOp4, op4_sumSystem,
      op4_sumSystem, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    have e₁ : symCupWith x (s.1 + 1) a b = cupWith x s.1 a b + cupWith x s.1 b a := rfl
    rw [e₁, symCupWith_succ_eq s.1 s.2, cup_add_left, cup_add_right, cupTwist_succ]
    generalize cup 0 (cupWith x s.1 a b) (cupTwist x s.1 s.2 d c) = e
    char_two

theorem isSystem4_sumSystem (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n) :
    IsSystem4 (sumSystem x) := by
  refine isSystem4_of_cobd fun K i a b c d => ?_
  rw [← symSum]
  simp only [op4_sumSystem, map_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cobd_cup_zero, cobd_cupWith x hx, cobd_cupTwist hx]
  simp only [cup_add_left, cup_add_right]
  abel

/-! ### Augmentations -/

/-- The cochain of degree zero with value one. -/
def oneC (K : SSet.{u}) : Cochains K := Pi.single 0 1

theorem ev_oneC {n : ℕ} (σ : K _⦋n⦌) : ev σ (oneC K) = aug n := by
  refine Ch.hom_ext fun p f => ?_
  rw [ev_ch, aug_ch, oneC]
  cases p with
  | zero => rw [Pi.single_eq_same]; rfl
  | succ p => rw [Pi.single_eq_of_ne (Nat.succ_ne_zero p)]; rfl

theorem pr_oneC {n : ℕ} (σ : K _⦋n⦌) : pr σ (oneC K) (oneC K) = aug2 n := by
  rw [pr, ev_oneC]
  rfl

theorem pr4_oneC {n : ℕ} (σ : K _⦋n⦌) :
    pr4 σ (oneC K) (oneC K) (oneC K) (oneC K) = aug4 n := by
  rw [pr4, pr_oneC]
  rfl

theorem cup_oneC_oneC : cup 0 (oneC K) (oneC K) = oneC K := by
  funext n σ
  rw [cup_zero_apply]
  cases n with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, oneC, Pi.single_eq_same]
    rfl
  | succ n =>
    rw [oneC, Pi.single_eq_of_ne (Nat.succ_ne_zero n), Pi.zero_apply]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_antidiagonal] at hu
    by_cases h : u.1 = 0
    · rw [Pi.single_eq_of_ne (i' := u.2) (by omega), Pi.zero_apply, mul_zero]
    · rw [Pi.single_eq_of_ne (i' := u.1) h, Pi.zero_apply, zero_mul]

theorem cupWith_oneC (hx : IsHigherDiagonals x) (i : ℕ) :
    cupWith x i (oneC K) (oneC K) = if i = 0 then oneC K else 0 := by
  cases i with
  | zero =>
    rw [ite_eq_left rfl]
    refine Eq.trans ?_ cup_oneC_oneC
    funext n σ
    rw [cup, cupWith, cupWith, hx.zero, diag_zero]
  | succ i =>
    funext n σ
    rw [cupWith, pr_oneC, hx.aug, ite_eq_right (Nat.succ_ne_zero i)]
    rfl

theorem aug4_prodSystem (hx : IsHigherDiagonals x) (i n : ℕ) :
    aug4 n (prodSystem x i n) = aug4 n (sumSystem x i n) := by
  have e : op4 (prodSystem x) i (oneC (std n)) (oneC _) (oneC _) (oneC _) =
      op4 (sumSystem x) i (oneC _) (oneC _) (oneC _) (oneC _) := by
    rw [op4_prodSystem, op4_sumSystem, cup_oneC_oneC, cupWith_oneC hx]
    simp only [cupTwist_self, cupWith_oneC hx]
    cases i with
    | zero =>
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [ite_true]
      exact cup_oneC_oneC.symm
    | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero i)]
      refine (Finset.sum_eq_zero fun s hs => ?_).symm
      rw [Finset.mem_antidiagonal] at hs
      by_cases h : s.1 = 0
      · rw [ite_eq_right (c := s.2 = 0) (by omega), cup_zero_right]
      · rw [ite_eq_right h, cup_zero_left]
  have := congrFun (congrFun e n) (top n)
  rwa [op4, op4, pr4_oneC] at this

/-! ### The Cartan formula -/

variable (x)

/-- **The cochain of the Cartan formula**, natural in `K`. -/
def cartanHtpy (i : ℕ) (a c : Cochains K) : Cochains K :=
  op4 (htpy4 (prodSystem x) (sumSystem x)) i a a c c

variable {x}

/-- **The Cartan formula for cochains**: for cocycles `a`, `c` the cochain
`(a ∪ c) ∪ᵢ (a ∪ c) + ∑_{s + t = i} (a ∪ₛ a) ∪ (c ∪ₜ c)` is the coboundary of
`cartanHtpy x i a c`. -/
theorem cobd_cartanHtpy (hx : IsHigherDiagonals x) (i : ℕ) (a c : Cochains K) (ha : cobd a = 0)
    (hc : cobd c = 0) : cobd (cartanHtpy x i a c) =
      cupWith x i (cup 0 a c) (cup 0 a c) + ∑ s ∈ Finset.antidiagonal i,
        cup 0 (cupWith x s.1 a a) (cupWith x s.2 c c) := by
  have h0 : ∀ {n : ℕ} (σ : K _⦋n⦌) (z : PC4 n), pr4 σ a a c c (D4 n z) = 0 := fun σ z => by
    rw [pr4_D4, ha, hc, pr4_eq_zero_left (pr_zero_left σ a), pr4_eq_zero_left (pr_zero_right σ a),
      pr4_eq_zero_right _ _ (pr_zero_left σ c), pr4_eq_zero_right _ _ (pr_zero_right σ c),
      add_zero, add_zero, add_zero]
  have hs : symOp4 (op4 (htpy4 (prodSystem x) (sumSystem x))) i a a c c = 0 := by
    cases i with
    | zero => rfl
    | succ i => exact add_self_mod_two _
  have e : cupWith x i (cup 0 a c) (cup 0 a c) + ∑ s ∈ Finset.antidiagonal i,
      cup 0 (cupWith x s.1 a a) (cupWith x s.2 c c) = op4 (prodSystem x) i a a c c +
        op4 (sumSystem x) i a a c c := by
    rw [op4_prodSystem, op4_sumSystem]
    simp only [cupTwist_self]
  rw [e]
  funext n σ
  have key := congrArg (pr4 σ a a c c) (D4_htpy4 (isSystem4_prodSystem hx.rel)
    (isSystem4_sumSystem hx.rel) (aug4_prodSystem hx) i n)
  rw [h0, map_add, map_add, map_add, pr4_prevSym4, pr4_prevFace4, hs, Pi.zero_apply, Pi.zero_apply,
    add_zero, eq_comm, add_eq_zero_iff_eq_neg, neg_mod_two] at key
  exact key.symm

end TopComb.Steenrod
