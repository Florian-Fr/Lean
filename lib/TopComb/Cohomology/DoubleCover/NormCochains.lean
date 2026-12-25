module

public import TopComb.Cohomology.Steenrod.Cochains
public import TopComb.Cohomology.SteenrodSquares.CochainSquares
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The norm of a cochain on a simplicial set with a free involution

Let `K` be a simplicial set with an involution `τ` and mod-two labels `ℓ` of its vertices such that
`ℓ(τ v) = ℓ(v) + 1` (`Steenrod.LabelledInvolution`). The cochains of `K` with values in `𝔽₂` carry
the operators

* `swap`: `a ↦ τ^* a`, and `sym`: `a ↦ a + τ^* a`;
* `mulLabel`: multiplication by the label of the first vertex;
* `edge`: the product with the cocycle `δℓ` of the edges, `(δℓ ∪ a)(x) = (ℓ(x₀) + ℓ(x₁)) a(d₀x)`.

A sequence `a₀, a₁, …` of cochains stands for the element `∑ aᵢ tⁱ` of the complex `C^*(K)[t]` with
the differential `D (∑ aᵢ tⁱ) = ∑ δaᵢ tⁱ + (aᵢ + τ^* aᵢ) tⁱ⁺¹` (`total`), which computes the
equivariant cohomology of `K`. The map `descent` sends such a sequence to an invariant cochain; it
commutes with the differentials (`descent_total`), and on the cocycles it is inverse, up to
homotopy, to the inclusion of the invariant cochains (`descent_const`, `eq_const_descent_add`).

For the products `∪ᵢ` of a system of higher diagonals, `normSeq a b` is the sequence `a ∪ᵢ τ^* b`,
and `norm a = descent (normSeq a a)` is the **norm** of a cocycle `a`:

* `cobd_norm`, `swap_norm`: it is an invariant cocycle;
* `exists_norm_add_cobd`: it changes by the coboundary of an invariant cochain if `a` changes by a
  coboundary;
* `exists_norm_label`: the same holds for a change of the labels;
* `exists_cup_swap_eq`: it is cohomologous to `a ∪ τ^* a`;
* `exists_norm_add`: `norm (a + b) = norm a + norm b + sym (a ∪ τ^* b)` up to the coboundary of an
  invariant cochain;
* `descent_eq_of_invariant`: a recursion for the norm of an invariant cochain;
* `pullC_norm`: naturality.

This is the cochain form of the norm of L. Evens, *A generalization of the transfer map in the
cohomology of groups* (1963), for a double cover.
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

/-- An involution of a simplicial set with mod-two labels of the vertices that change under the
involution. -/
structure LabelledInvolution (K : SSet.{u}) where
  /-- The involution. -/
  map : K ⟶ K
  map_map : map ≫ map = 𝟙 K
  /-- The labels. -/
  label : K _⦋0⦌ → 𝔽
  label_map : ∀ v, label (map.app _ v) = label v + 1

variable {K : SSet.{u}}

/-- The first vertex of a simplex. -/
def firstVertex {n : ℕ} (x : K _⦋n⦌) : K _⦋0⦌ := K.map (vtx n).op x

theorem firstVertex_zero (x : K _⦋0⦌) : firstVertex x = x := by
  rw [firstVertex, vtx_zero, op_id, K.map_id]
  rfl

theorem firstVertex_δ_succ {n : ℕ} (x : K _⦋n + 1⦌) (j : Fin (n + 1)) :
    firstVertex (K.δ j.succ x) = firstVertex x := by
  rw [firstVertex, firstVertex, SimplicialObject.δ, ← ConcreteCategory.comp_apply, ← K.map_comp,
    ← op_comp, vtx_comp _ (by
      cases n with
      | zero => fin_cases j; rfl
      | succ n => exact δ_succ_zero j)]

theorem firstVertex_app {L : SSet.{u}} (g : K ⟶ L) {n : ℕ} (x : K _⦋n⦌) :
    firstVertex (g.app _ x) = g.app _ (firstVertex x) :=
  (NatTrans.naturality_apply g (vtx n).op x).symm

theorem δ_app {L : SSet.{u}} (g : K ⟶ L) {n : ℕ} (x : K _⦋n + 1⦌) (j : Fin (n + 2)) :
    L.δ j (g.app _ x) = g.app _ (K.δ j x) :=
  (NatTrans.naturality_apply g (δ j).op x).symm

theorem cobd_pullC {L : SSet.{u}} (g : K ⟶ L) (a : Cochains L) :
    cobd (pullC g a) = pullC g (cobd a) := by
  funext n x
  cases n with
  | zero => rfl
  | succ n =>
    change ∑ j, a n (g.app _ (K.δ j x)) = ∑ j, a n (L.δ j (g.app _ x))
    exact Finset.sum_congr rfl fun j _ => congrArg (a n) (δ_app g x j).symm

theorem pullC_add {L : SSet.{u}} (g : K ⟶ L) (a b : Cochains L) :
    pullC g (a + b) = pullC g a + pullC g b := rfl

namespace LabelledInvolution

variable (I : LabelledInvolution K)

/-! ### The operators -/

/-- The operator `a ↦ τ^* a`. -/
def swap : Cochains K →ₗ[𝔽] Cochains K where
  toFun := pullC I.map
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator `a ↦ a + τ^* a`. -/
def sym : Cochains K →ₗ[𝔽] Cochains K := LinearMap.id + I.swap

/-- Multiplication by the label of the first vertex. -/
def mulLabel : Cochains K →ₗ[𝔽] Cochains K where
  toFun a n x := I.label (firstVertex x) * a n x
  map_add' _ _ := funext fun _ => funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => mul_left_comm _ _ _

/-- The sum of the labels of the first two vertices. -/
def step {n : ℕ} (x : K _⦋n + 1⦌) : 𝔽 :=
  I.label (firstVertex x) + I.label (firstVertex (K.δ 0 x))

/-- The values of the product of `δℓ` with a cochain. -/
def edgeFun (a : Cochains K) : Cochains K
  | 0 => 0
  | n + 1 => fun x => I.step x * a n (K.δ 0 x)

/-- The product with the cocycle `δℓ`. -/
def edge : Cochains K →ₗ[𝔽] Cochains K where
  toFun := I.edgeFun
  map_add' a b := by
    funext n
    cases n with
    | zero => exact (add_zero _).symm
    | succ n => exact funext fun x => mul_add _ _ _
  map_smul' c a := by
    funext n
    cases n with
    | zero => exact funext fun _ => (mul_zero c).symm
    | succ n => exact funext fun x => mul_left_comm _ _ _

theorem swap_apply (a : Cochains K) (n : ℕ) (x : K _⦋n⦌) : I.swap a n x = a n (I.map.app _ x) := rfl

theorem sym_apply (a : Cochains K) : I.sym a = a + I.swap a := rfl

theorem mulLabel_apply (a : Cochains K) (n : ℕ) (x : K _⦋n⦌) :
    I.mulLabel a n x = I.label (firstVertex x) * a n x := rfl

@[simp] theorem edge_zero (a : Cochains K) : I.edge a 0 = 0 := rfl

theorem edge_succ (a : Cochains K) (n : ℕ) (x : K _⦋n + 1⦌) :
    I.edge a (n + 1) x = I.step x * a n (K.δ 0 x) := rfl

@[simp] theorem map_map_app {n : ℕ} (x : K _⦋n⦌) : I.map.app _ (I.map.app _ x) = x := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app I.map_map (op ⦋n⦌)) x
  exact h

@[simp] theorem swap_swap (a : Cochains K) : I.swap (I.swap a) = a := by
  funext n x
  rw [swap_apply, swap_apply, map_map_app]

theorem step_map {n : ℕ} (x : K _⦋n + 1⦌) : I.step (I.map.app _ x) = I.step x := by
  rw [step, step, δ_app, firstVertex_app, firstVertex_app, I.label_map, I.label_map]
  generalize I.label _ = a
  generalize I.label _ = b
  revert a b
  decide

theorem swap_edge (a : Cochains K) : I.swap (I.edge a) = I.edge (I.swap a) := by
  funext n x
  cases n with
  | zero => rfl
  | succ n => rw [swap_apply, edge_succ, edge_succ, step_map, δ_app, swap_apply]

theorem swap_mulLabel (a : Cochains K) :
    I.swap (I.mulLabel a) = I.swap a + I.mulLabel (I.swap a) := by
  funext n x
  rw [swap_apply, mulLabel_apply, firstVertex_app, I.label_map, add_mul, one_mul, add_comm]
  rfl

theorem mulLabel_mulLabel (a : Cochains K) : I.mulLabel (I.mulLabel a) = I.mulLabel a := by
  funext n x
  rw [mulLabel_apply, mulLabel_apply, ← mul_assoc]
  congr 1
  exact (by decide : ∀ t : 𝔽, t * t = t) _

theorem cobd_swap (a : Cochains K) : cobd (I.swap a) = I.swap (cobd a) := cobd_pullC I.map a

theorem cobd_sym (a : Cochains K) : cobd (I.sym a) = I.sym (cobd a) := by
  rw [sym_apply, sym_apply, map_add, cobd_swap]

/-- **The Leibniz rule for the label.** -/
theorem cobd_mulLabel (a : Cochains K) :
    cobd (I.mulLabel a) = I.mulLabel (cobd a) + I.edge a := by
  funext n x
  cases n with
  | zero =>
    change (0 : 𝔽) = I.label _ * 0 + 0
    rw [mul_zero, add_zero]
  | succ n =>
    change ∑ j : Fin (n + 2), I.label (firstVertex (K.δ j x)) * a n (K.δ j x) =
      I.label (firstVertex x) * ∑ j : Fin (n + 2), a n (K.δ j x) + I.step x * a n (K.δ 0 x)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun j => a n (K.δ j x)), step]
    simp only [firstVertex_δ_succ, ← Finset.mul_sum]
    generalize I.label (firstVertex x) = s
    generalize I.label (firstVertex (K.δ 0 x)) = t
    generalize a n (K.δ 0 x) = v
    generalize (∑ j : Fin (n + 1), a n (K.δ j.succ x)) = w
    revert s t v w
    decide

theorem eq_of_add_eq_zero_mod_two {M : Type*} [AddCommGroup M] [Module 𝔽 M] {a b : M}
    (h : a + b = 0) : a = b := by
  rw [add_eq_zero_iff_eq_neg] at h
  rw [h, ← neg_one_smul 𝔽 b]
  exact one_smul 𝔽 b

theorem cobd_edge (a : Cochains K) : cobd (I.edge a) = I.edge (cobd a) := by
  have h := congrArg cobd (I.cobd_mulLabel a)
  rw [cobd_cobd, map_add, cobd_mulLabel, cobd_cobd, map_zero, zero_add] at h
  exact (eq_of_add_eq_zero_mod_two h.symm).symm

theorem edge_mulLabel (a : Cochains K) :
    I.edge (I.mulLabel a) = I.edge a + I.mulLabel (I.edge a) := by
  have h := I.cobd_mulLabel (I.mulLabel a)
  rw [mulLabel_mulLabel, cobd_mulLabel, map_add, mulLabel_mulLabel, add_assoc] at h
  have h' := add_left_cancel h
  calc I.edge (I.mulLabel a) = I.mulLabel (I.edge a) + I.edge (I.mulLabel a) +
        I.mulLabel (I.edge a) := by char_two
    _ = _ := by rw [← h']

theorem swap_sym (a : Cochains K) : I.swap (I.sym a) = I.sym a := by
  rw [sym_apply, map_add, swap_swap, add_comm]

theorem sym_swap (a : Cochains K) : I.sym (I.swap a) = I.sym a := by
  rw [sym_apply, swap_swap, add_comm, sym_apply]

theorem sym_eq_zero {a : Cochains K} (h : I.swap a = a) : I.sym a = 0 := by
  rw [sym_apply, h, add_self_mod_two]

theorem sym_edge (a : Cochains K) : I.sym (I.edge a) = I.edge (I.sym a) := by
  rw [sym_apply, sym_apply, map_add, swap_edge]

/-- `T M = M T + τ`. -/
theorem sym_mulLabel (a : Cochains K) :
    I.sym (I.mulLabel a) = I.mulLabel (I.sym a) + I.swap a := by
  rw [sym_apply, swap_mulLabel, sym_apply, map_add]
  abel

/-- `T M x = x` for an invariant cochain `x`. -/
theorem sym_mulLabel_of_invariant {a : Cochains K} (h : I.swap a = a) :
    I.sym (I.mulLabel a) = a := by
  rw [sym_mulLabel, sym_eq_zero I h, map_zero, zero_add, h]

/-! ### Sequences of cochains -/

/-- The differential of `C^*(K)[t]`. -/
def total (a : ℕ → Cochains K) : ℕ → Cochains K
  | 0 => cobd (a 0)
  | i + 1 => cobd (a (i + 1)) + I.sym (a i)

/-- The sequence with one term, in degree zero. -/
def const (a : Cochains K) : ℕ → Cochains K
  | 0 => a
  | _ + 1 => 0

/-- The product of a sequence with `t`. -/
def shift (a : ℕ → Cochains K) : ℕ → Cochains K
  | 0 => 0
  | i + 1 => a i

/-- The value in degree `n` of `∑ₘ (δℓ)ᵐ ∪ τᵐ⁺¹ aₘ`. -/
def sumFun : (n : ℕ) → (ℕ → Cochains K) → K _⦋n⦌ → 𝔽
  | 0, a => I.swap (a 0) 0
  | n + 1, a => fun x => I.swap (a 0) (n + 1) x +
      I.step x * sumFun n (fun i => a (i + 1)) (I.map.app _ (K.δ 0 x))

/-- The cochain `∑ₘ (δℓ)ᵐ ∪ τᵐ⁺¹ aₘ` of a sequence `a`. -/
def sumSeq (a : ℕ → Cochains K) : Cochains K := fun n => I.sumFun n a

theorem sumSeq_eq (a : ℕ → Cochains K) :
    I.sumSeq a = I.swap (a 0) + I.edge (I.swap (I.sumSeq fun i => a (i + 1))) := by
  funext n
  cases n with
  | zero => exact (add_zero _).symm
  | succ n => rfl

/-- A family of sequences that satisfies the recursion of `sumSeq` is `sumSeq`. -/
theorem eq_sumSeq (F : (ℕ → Cochains K) → Cochains K) (f : (ℕ → Cochains K) → ℕ → Cochains K)
    (hf : ∀ a i, f (fun i => a (i + 1)) i = f a (i + 1))
    (hF : ∀ a, F a = I.swap (f a 0) + I.edge (I.swap (F fun i => a (i + 1))))
    (a : ℕ → Cochains K) : F a = I.sumSeq (f a) := by
  funext n
  induction n generalizing a with
  | zero => rw [hF]; exact add_zero _
  | succ n ih =>
    rw [hF, sumSeq_eq, ← funext (hf a)]
    funext x
    change _ + I.step x * F (fun i => a (i + 1)) n _ = _ + I.step x * I.sumSeq _ n _
    rw [ih]

theorem sumSeq_add (a b : ℕ → Cochains K) : I.sumSeq (a + b) = I.sumSeq a + I.sumSeq b := by
  funext n
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [sumSeq_eq, Pi.add_apply, sumSeq_eq I a, sumSeq_eq I b, Pi.add_apply, Pi.add_apply,
      Pi.add_apply]
    funext x
    have h := congrFun (ih (fun i => a (i + 1)) fun i => b (i + 1)) (I.map.app _ (K.δ 0 x))
    simp only [Pi.add_apply, edge_succ, map_add, swap_apply] at h ⊢
    have h' : I.sumSeq (fun i => a (i + 1) + b (i + 1)) n (I.map.app _ (K.δ 0 x)) = _ := h
    rw [h', mul_add]
    abel

theorem cobd_sumSeq (a : ℕ → Cochains K) :
    cobd (I.sumSeq a) = I.sumSeq fun i => cobd (a i) :=
  I.eq_sumSeq (fun a => cobd (I.sumSeq a)) (fun a i => cobd (a i)) (fun _ _ => rfl) (fun a => by
    rw [sumSeq_eq, map_add, cobd_swap, cobd_edge, cobd_swap]) a

theorem sym_sumSeq (a : ℕ → Cochains K) :
    I.sym (I.sumSeq a) = I.sumSeq fun i => I.sym (a i) :=
  I.eq_sumSeq (fun a => I.sym (I.sumSeq a)) (fun a i => I.sym (a i)) (fun _ _ => rfl) (fun a => by
    rw [sumSeq_eq, map_add, sym_edge, sym_swap, sym_swap, swap_sym, swap_sym]) a

theorem sumSeq_zero : I.sumSeq (0 : ℕ → Cochains K) = 0 := by
  have h := I.sumSeq_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem sumSeq_const (a : Cochains K) : I.sumSeq (const a) = I.swap a := by
  rw [sumSeq_eq]
  change I.swap a + I.edge (I.swap (I.sumSeq 0)) = _
  rw [sumSeq_zero, map_zero, map_zero, add_zero]

/-! ### The descent to invariant cochains -/

/-- The map from the sequences of cochains to the invariant cochains. -/
def descent (a : ℕ → Cochains K) : Cochains K := I.sym (I.mulLabel (I.sumSeq a))

theorem descent_add (a b : ℕ → Cochains K) : I.descent (a + b) = I.descent a + I.descent b := by
  rw [descent, sumSeq_add, map_add, map_add]
  rfl

theorem swap_descent (a : ℕ → Cochains K) : I.swap (I.descent a) = I.descent a := swap_sym _ _

/-- `T M L T = L T`. -/
theorem sym_mulLabel_edge_sym (a : Cochains K) :
    I.sym (I.mulLabel (I.edge (I.sym a))) = I.edge (I.sym a) :=
  I.sym_mulLabel_of_invariant (by rw [swap_edge, swap_sym])

theorem total_eq (a : ℕ → Cochains K) : I.total a =
    (fun i => cobd (a i)) + shift fun i => I.sym (a i) := by
  funext i
  cases i with
  | zero => exact (add_zero _).symm
  | succ i => rfl

theorem sumSeq_total (a : ℕ → Cochains K) :
    I.sumSeq (I.total a) = cobd (I.sumSeq a) + I.edge (I.sym (I.sumSeq a)) := by
  rw [total_eq, sumSeq_add, ← cobd_sumSeq, sumSeq_eq I (shift _)]
  change _ + (I.swap 0 + I.edge (I.swap (I.sumSeq fun i => I.sym (a i)))) = _
  rw [← sym_sumSeq, swap_sym, map_zero, zero_add]

/-- **The descent commutes with the differentials.** -/
theorem descent_total (a : ℕ → Cochains K) : I.descent (I.total a) = cobd (I.descent a) := by
  rw [descent, sumSeq_total, descent, cobd_sym, cobd_mulLabel, map_add, map_add, map_add,
    sym_mulLabel_edge_sym, sym_edge]

/-- The descent is the identity on the invariant cochains. -/
theorem descent_const {a : Cochains K} (h : I.swap a = a) : I.descent (const a) = a := by
  rw [descent, sumSeq_const, h, sym_mulLabel_of_invariant I h]

theorem descent_const_sym (a : Cochains K) : I.descent (const (I.sym a)) = I.sym a :=
  I.descent_const (I.swap_sym a)

/-- **The recursion for the descent.** -/
theorem descent_eq (a : ℕ → Cochains K) : I.descent a =
    I.sym (I.mulLabel (I.swap (a 0))) + I.edge (I.descent fun i => a (i + 1)) := by
  have h (b : Cochains K) :
      I.sym (I.mulLabel (I.edge (I.swap b))) = I.edge (I.sym (I.mulLabel b)) := by
    rw [sym_mulLabel, sym_edge, sym_swap, swap_edge, swap_swap, sym_mulLabel, map_add]
    have h1 := I.edge_mulLabel (I.sym b)
    rw [h1, ← swap_edge, sym_edge I b |>.symm, sym_apply]
    char_two
  rw [descent, sumSeq_eq, map_add, map_add, h]
  rfl

/-- The descent of a sequence of invariant cochains is `∑ᵢ (δℓ)ⁱ ∪ aᵢ`. -/
theorem descent_eq_of_invariant (a : ℕ → Cochains K) (h : I.swap (a 0) = a 0) :
    I.descent a = a 0 + I.edge (I.descent fun i => a (i + 1)) := by
  rw [descent_eq, h, sym_mulLabel_of_invariant I h]

/-- The homotopy between a cocycle and its descent. -/
def htpy (a : ℕ → Cochains K) (i : ℕ) : Cochains K :=
  I.mulLabel (I.sumSeq fun m => a (m + (i + 1)))

theorem cobd_sumSeq_succ {a : ℕ → Cochains K} (h : ∀ i, cobd (a (i + 1)) = I.sym (a i)) :
    cobd (I.sumSeq fun i => a (i + 1)) = I.sym (I.sumSeq a) := by
  rw [cobd_sumSeq, sym_sumSeq]
  exact congrArg _ (funext h)

theorem descent_eq_add_htpy {a : ℕ → Cochains K} (h : ∀ i, cobd (a (i + 1)) = I.sym (a i)) :
    I.descent a = a 0 + cobd (I.htpy a 0) := by
  have e : I.swap (I.sumSeq a) = a 0 + I.edge (I.sumSeq fun i => a (i + 1)) := by
    rw [sumSeq_eq, map_add, swap_swap, swap_edge, swap_swap]
  have e' : cobd (I.htpy a 0) = I.mulLabel (I.sym (I.sumSeq a)) +
      I.edge (I.sumSeq fun i => a (i + 1)) := by
    rw [htpy, cobd_mulLabel, ← cobd_sumSeq_succ I h]
  rw [descent, sym_mulLabel, e, e']
  abel

/-- The relations that say that a sequence is a cocycle. -/
theorem of_total_eq_zero {a : ℕ → Cochains K} (h : I.total a = 0) (i : ℕ) :
    cobd (a (i + 1)) = I.sym (a i) := eq_of_add_eq_zero_mod_two (congrFun h (i + 1))

/-- **A cocycle is cohomologous to its descent.** -/
theorem eq_const_descent_add {a : ℕ → Cochains K} (h : I.total a = 0) :
    a = const (I.descent a) + I.total (I.htpy a) := by
  have h' := I.of_total_eq_zero h
  funext i
  cases i with
  | zero =>
    change a 0 = I.descent a + cobd (I.htpy a 0)
    rw [descent_eq_add_htpy I h', add_assoc, add_self_mod_two, add_zero]
  | succ i =>
    change a (i + 1) = 0 + (cobd (I.htpy a (i + 1)) + I.sym (I.htpy a i))
    have e := I.descent_eq_add_htpy (a := fun m => a (m + (i + 1)))
      (fun m => (congrArg (fun k => cobd (a k)) (by omega)).trans (h' (m + (i + 1))))
    have e1 : I.htpy (fun m => a (m + (i + 1))) 0 = I.htpy a (i + 1) := by
      unfold htpy
      congr 2
      funext m
      exact congrArg a (by omega)
    rw [e1, zero_add (i + 1)] at e
    change I.sym (I.htpy a i) = _ at e
    rw [e, zero_add]
    char_two

/-- **Independence of the labels.** Two labelled involutions with the same involution give descents
of a cocycle that differ by the coboundary of an invariant cochain. -/
theorem exists_descent_label (J : LabelledInvolution K) (hIJ : J.map = I.map)
    {a : ℕ → Cochains K} (h : I.total a = 0) :
    ∃ v, I.swap v = v ∧ J.descent a = I.descent a + cobd v := by
  have hs : J.swap = I.swap := by
    apply LinearMap.ext
    intro b
    change pullC J.map b = pullC I.map b
    rw [hIJ]
  have ht (b : ℕ → Cochains K) : I.total b = J.total b := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change cobd _ + (_ + I.swap _) = cobd _ + (_ + J.swap _)
      rw [hs]
  refine ⟨J.descent (I.htpy a), by rw [← hs, swap_descent], ?_⟩
  conv_lhs => rw [I.eq_const_descent_add h]
  rw [descent_add, ht, descent_total, descent_const]
  rw [hs, swap_descent]

/-! ### The norm -/

variable (x : ℕ → (n : ℕ) → PC n)

/-- The sequence `a ∪ᵢ τ^* b`. -/
def normSeq (a b : Cochains K) (i : ℕ) : Cochains K := cupWith x i a (I.swap b)

/-- **The norm of a cochain** `a`: the descent of the sequence `a ∪ᵢ τ^* a`. -/
def norm (a : Cochains K) : Cochains K := I.descent (I.normSeq x a a)

variable {x}

theorem swap_cupWith (i : ℕ) (a b : Cochains K) :
    I.swap (cupWith x i a b) = cupWith x i (I.swap a) (I.swap b) := (cupWith_pull I.map i a b).symm

theorem normSeq_add_left (a a' b : Cochains K) :
    I.normSeq x (a + a') b = I.normSeq x a b + I.normSeq x a' b :=
  funext fun _ => cupWith_add_left _ _ _ _ _

theorem normSeq_add_right (a b b' : Cochains K) :
    I.normSeq x a (b + b') = I.normSeq x a b + I.normSeq x a b' := funext fun _ => by
  rw [normSeq, map_add, cupWith_add_right]
  rfl

variable (hx : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n)

include hx in
/-- **The differential of `a ∪ᵢ τ^* b`.** -/
theorem total_normSeq (a b : Cochains K) : I.total (I.normSeq x a b) =
    I.normSeq x (cobd a) b + I.normSeq x a (cobd b) +
      shift fun i => I.swap (I.normSeq x a b i + I.normSeq x b a i) := by
  funext i
  cases i with
  | zero =>
    change cobd (cupWith x 0 a (I.swap b)) = cupWith x 0 (cobd a) (I.swap b) +
      cupWith x 0 a (I.swap (cobd b)) + 0
    rw [cobd_cupWith x hx, cobd_swap]
    rfl
  | succ i =>
    change cobd (cupWith x (i + 1) a (I.swap b)) + I.sym (cupWith x i a (I.swap b)) =
      cupWith x (i + 1) (cobd a) (I.swap b) + cupWith x (i + 1) a (I.swap (cobd b)) +
        I.swap (cupWith x i a (I.swap b) + cupWith x i b (I.swap a))
    rw [cobd_cupWith x hx, cobd_swap, symCupWith, sym_apply, map_add, swap_cupWith, swap_cupWith,
      swap_swap, swap_swap]
    char_two

include hx in
theorem total_normSeq_self {a : Cochains K} (ha : cobd a = 0) :
    I.total (I.normSeq x a a) = 0 := by
  rw [total_normSeq I hx, ha]
  funext i
  cases i with
  | zero =>
    change cupWith x 0 0 _ + cupWith x 0 a (I.swap 0) + 0 = 0
    rw [map_zero, cupWith_zero_left, cupWith_zero_right, add_zero, add_zero]
  | succ i =>
    change cupWith x (i + 1) 0 _ + cupWith x (i + 1) a (I.swap 0) + I.swap (_ + _) = 0
    rw [map_zero, cupWith_zero_left, cupWith_zero_right, add_zero, zero_add, add_self_mod_two,
      map_zero]

theorem swap_norm (a : Cochains K) : I.swap (I.norm x a) = I.norm x a := swap_descent _ _

include hx in
/-- **The norm of a cocycle is a cocycle.** -/
theorem cobd_norm {a : Cochains K} (ha : cobd a = 0) : cobd (I.norm x a) = 0 := by
  rw [norm, ← descent_total, total_normSeq_self I hx ha, descent, sumSeq_zero, map_zero, map_zero]

include hx in
/-- **The norm of a cocycle is cohomologous to `a ∪ τ^* a`.** -/
theorem exists_cup_swap_eq {a : Cochains K} (ha : cobd a = 0) :
    ∃ v, I.norm x a = cupWith x 0 a (I.swap a) + cobd v :=
  ⟨_, I.descent_eq_add_htpy (I.of_total_eq_zero (total_normSeq_self I hx ha))⟩

theorem total_shift (a : ℕ → Cochains K) : I.total (shift a) = shift (I.total a) := by
  funext i
  match i with
  | 0 => exact map_zero _
  | 1 =>
    change cobd (a 0) + I.sym 0 = cobd (a 0)
    rw [map_zero, add_zero]
  | i + 2 => rfl

theorem total_swap (a : ℕ → Cochains K) :
    I.total (fun i => I.swap (a i)) = fun i => I.swap (I.total a i) := by
  funext i
  cases i with
  | zero => exact I.cobd_swap _
  | succ i =>
    change cobd (I.swap _) + I.sym (I.swap _) = I.swap (cobd _ + I.sym _)
    rw [map_add, cobd_swap, sym_swap, swap_sym]

theorem total_add (a b : ℕ → Cochains K) : I.total (a + b) = I.total a + I.total b := by
  funext i
  cases i with
  | zero => exact map_add _ _ _
  | succ i =>
    change cobd (_ + _) + I.sym (_ + _) = cobd _ + I.sym _ + (cobd _ + I.sym _)
    rw [map_add, map_add]
    abel

include hx in
/-- `∑ δv ∪ᵢ τ^*δv tⁱ` is a coboundary. -/
theorem normSeq_cobd (v : Cochains K) : I.normSeq x (cobd v) (cobd v) =
    I.total (I.normSeq x v (cobd v) + shift fun i => I.swap (I.normSeq x v v i)) := by
  have h0 : I.normSeq x v (0 : Cochains K) = 0 := funext fun i => by
    change cupWith x i v (I.swap 0) = 0
    rw [map_zero, cupWith_zero_right]
  rw [total_add, total_shift, total_swap,
    total_normSeq I hx v v, total_normSeq I hx v (cobd v), cobd_cobd, h0, add_zero]
  funext i
  cases i with
  | zero =>
    change I.normSeq x (cobd v) (cobd v) 0 = I.normSeq x (cobd v) (cobd v) 0 + 0 + I.swap 0
    rw [map_zero, add_zero, add_zero]
  | succ i =>
    change _ = I.normSeq x (cobd v) (cobd v) (i + 1) +
      I.swap (I.normSeq x v (cobd v) i + I.normSeq x (cobd v) v i) +
      I.swap (I.normSeq x (cobd v) v i + I.normSeq x v (cobd v) i + _)
    have h1 (j : ℕ) : I.swap (I.normSeq x (cobd v) v i + I.normSeq x v (cobd v) i +
        shift (fun j => I.swap (I.normSeq x v v j + I.normSeq x v v j)) j) =
        I.swap (I.normSeq x (cobd v) v i + I.normSeq x v (cobd v) i) := by
      cases j with
      | zero =>
        change I.swap (_ + 0) = _
        rw [add_zero]
      | succ j =>
        change I.swap (_ + I.swap (_ + _)) = _
        rw [add_self_mod_two, map_zero, add_zero]
    refine Eq.trans ?_ (congrArg (_ + ·) (h1 i)).symm
    rw [add_comm (I.normSeq x (cobd v) v i), add_assoc, add_self_mod_two, add_zero]

include hx in
/-- **The mixed terms.** For cocycles `a` and `b` the sequence `a ∪ᵢ τ^* b + b ∪ᵢ τ^* a` is
cohomologous to `a ∪ τ^* b + τ^* (a ∪ τ^* b)`. -/
theorem normSeq_add_normSeq {a b : Cochains K} (ha : cobd a = 0) (hb : cobd b = 0) :
    I.normSeq x a b + I.normSeq x b a = const (I.sym (cupWith x 0 a (I.swap b))) +
      I.total fun i => I.swap (cupWith x (i + 1) a (I.swap b)) := by
  have h (i : ℕ) : cobd (cupWith x (i + 1) a (I.swap b)) =
      cupWith x i a (I.swap b) + cupWith x i (I.swap b) a :=
    cobd_cupWith_cocycle hx i ha (by rw [cobd_swap, hb, map_zero])
  rw [total_swap]
  funext i
  cases i with
  | zero =>
    change cupWith x 0 a (I.swap b) + cupWith x 0 b (I.swap a) =
      I.sym _ + I.swap (cobd (cupWith x 1 a (I.swap b)))
    rw [h, sym_apply, map_add, swap_cupWith, swap_cupWith, swap_swap]
    char_two
  | succ i =>
    change cupWith x (i + 1) a (I.swap b) + cupWith x (i + 1) b (I.swap a) =
      0 + I.swap (cobd (cupWith x (i + 2) a (I.swap b)) +
        I.sym (cupWith x (i + 1) a (I.swap b)))
    rw [h, sym_apply, map_add, map_add, map_add, swap_swap, swap_cupWith, swap_cupWith, swap_swap]
    char_two

include hx in
/-- **The norm of a sum of cocycles**, up to the coboundary of an invariant cochain. -/
theorem exists_norm_add {a b : Cochains K} (ha : cobd a = 0) (hb : cobd b = 0) :
    ∃ v, I.swap v = v ∧ I.norm x (a + b) =
      I.norm x a + I.norm x b + I.sym (cupWith x 0 a (I.swap b)) + cobd v := by
  refine ⟨_, I.swap_descent fun i => I.swap (cupWith x (i + 1) a (I.swap b)), ?_⟩
  have h : I.normSeq x (a + b) (a + b) =
      I.normSeq x a a + I.normSeq x b b + (I.normSeq x a b + I.normSeq x b a) := by
    rw [normSeq_add_left, normSeq_add_right, normSeq_add_right]
    abel
  rw [norm, h, normSeq_add_normSeq I hx ha hb, descent_add, descent_add, descent_add,
    descent_const_sym, descent_total, ← add_assoc]
  rfl

include hx in
/-- **The norm of a coboundary** is the coboundary of an invariant cochain. -/
theorem exists_norm_cobd (v : Cochains K) :
    ∃ u, I.swap u = u ∧ I.norm x (cobd v) = cobd u :=
  ⟨I.descent (I.normSeq x v (cobd v) + shift fun i => I.swap (I.normSeq x v v i)),
    I.swap_descent _, by rw [norm, normSeq_cobd I hx, descent_total]⟩

include hx in
/-- **The norm of a cocycle that is changed by a coboundary** changes by the coboundary of an
invariant cochain. -/
theorem exists_norm_add_cobd {a : Cochains K} (ha : cobd a = 0) (v : Cochains K) :
    ∃ u, I.swap u = u ∧ I.norm x (a + cobd v) = I.norm x a + cobd u := by
  obtain ⟨u₁, h₁, e₁⟩ := I.exists_norm_add hx ha (cobd_cobd v)
  obtain ⟨u₂, h₂, e₂⟩ := I.exists_norm_cobd hx v
  refine ⟨u₂ + I.sym (cupWith x 0 a (I.swap v)) + u₁, ?_, ?_⟩
  · rw [map_add, map_add, h₁, h₂, swap_sym]
  · have e : cobd (I.sym (cupWith x 0 a (I.swap v))) = I.sym (cupWith x 0 a (I.swap (cobd v))) := by
      rw [cobd_sym, cobd_cupWith x hx, ha, cupWith_zero_left, cobd_swap, zero_add]
      exact congrArg _ (add_zero _)
    rw [e₁, e₂, map_add, map_add, e]
    abel

include hx in
/-- **Independence of the labels.** -/
theorem exists_norm_label (J : LabelledInvolution K) (hIJ : J.map = I.map) {a : Cochains K}
    (ha : cobd a = 0) : ∃ v, I.swap v = v ∧ J.norm x a = I.norm x a + cobd v := by
  have e : J.normSeq x a a = I.normSeq x a a := by
    funext i
    change cupWith x i a (pullC J.map a) = cupWith x i a (pullC I.map a)
    rw [hIJ]
  rw [norm, e]
  exact I.exists_descent_label J hIJ (total_normSeq_self I hx ha)

/-! ### Naturality -/

section Naturality

variable {L : SSet.{u}} (J : LabelledInvolution L) (g : K ⟶ L) (hg : I.map ≫ g = g ≫ J.map)
  (hl : ∀ v, I.label v = J.label (g.app _ v))

include hg in
theorem pullC_swap (a : Cochains L) : pullC g (J.swap a) = I.swap (pullC g a) := by
  funext n x
  exact (congrArg (a n) (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋n⦌)) x)).symm

include hl in
theorem pullC_mulLabel (a : Cochains L) : pullC g (J.mulLabel a) = I.mulLabel (pullC g a) := by
  funext n x
  rw [mulLabel_apply, hl, ← firstVertex_app]
  rfl

include hl in
theorem step_app {n : ℕ} (x : K _⦋n + 1⦌) : J.step (g.app _ x) = I.step x := by
  rw [step, step, hl, hl, δ_app, firstVertex_app, firstVertex_app]

include hg hl in
theorem pullC_sumSeq (a : ℕ → Cochains L) :
    pullC g (J.sumSeq a) = I.sumSeq fun i => pullC g (a i) := by
  funext n
  induction n generalizing a with
  | zero =>
    exact congrFun (I.pullC_swap J g hg (a 0)) 0
  | succ n ih =>
    funext x
    change J.swap (a 0) (n + 1) (g.app _ x) + J.step (g.app _ x) *
        J.sumSeq (fun i => a (i + 1)) n (J.map.app _ (L.δ 0 (g.app _ x))) =
      I.swap (pullC g (a 0)) (n + 1) x +
        I.step x * I.sumSeq (fun i => pullC g (a (i + 1))) n (I.map.app _ (K.δ 0 x))
    rw [step_app I J g hl, ← ih, ← I.pullC_swap J g hg, δ_app]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋n⦌)) (K.δ 0 x)
    exact congrArg (fun y => _ + I.step x * J.sumSeq (fun i => a (i + 1)) n y) h.symm

include hg hl in
/-- **Naturality of the norm** for maps that commute with the involutions and the labels. -/
theorem pullC_norm (a : Cochains L) : pullC g (J.norm x a) = I.norm x (pullC g a) := by
  have h (b : Cochains L) : pullC g (J.sym b) = I.sym (pullC g b) := by
    rw [sym_apply, sym_apply, pullC_add, I.pullC_swap J g hg]
  rw [norm, descent, h, I.pullC_mulLabel J g hl, pullC_sumSeq I J g hg hl]
  have e : (fun i => pullC g (J.normSeq x a a i)) = I.normSeq x (pullC g a) (pullC g a) := by
    funext i
    rw [normSeq, ← cupWith_pull, I.pullC_swap J g hg]
    rfl
  rw [e]
  rfl

end Naturality

end LabelledInvolution

end TopComb.Steenrod
