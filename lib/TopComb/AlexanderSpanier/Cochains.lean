module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Abel

/-!
# Functions of several variables: coboundary and prism operators

For a set `X` and an abelian group `M` the functions `(Fin n → X) → M` of `n` variables form the
augmented cochain complex of the full simplex on `X`. These are the cochains of the
Alexander–Spanier cohomology of a topological space `X`.

* `AlexanderSpanier.coboundary`: `(δφ)(x₀, …, xₙ) = ∑ᵢ (-1)ⁱ φ(x₀, …, x̂ᵢ, …, xₙ)`, with
  `coboundary_coboundary`: `δδ = 0`;
* `AlexanderSpanier.prism f g`: the operator
  `(Pφ)(x₀, …, xₙ) = ∑ᵢ (-1)ⁱ φ(f x₀, …, f xᵢ, g xᵢ, …, g xₙ)` of two maps `f, g : X → Y`, with
  `coboundary_prism`: `δP + Pδ = g^* - f^*`;
* `AlexanderSpanier.triangle f g h`: the operator with
  `(Qφ)(x₀, …, xₙ) = ∑_{i ≤ j} (-1)^{i+j} φ(f x₀, …, f xᵢ, g xᵢ, …, g xⱼ, h xⱼ, …, h xₙ)`, with
  `triangle_coboundary`: `Qδ - δQ = P(f, g) + P(g, h) - P(f, h)`.

The operators are defined by recursion on the number of variables; all identities are proved by
induction, splitting off the first variable.
-/

@[expose] public section

namespace TopComb.AlexanderSpanier

variable {X Y Z M : Type*}

/-- The function `φ(a, ·)` of the remaining variables. -/
def fixFirst {n : ℕ} (a : X) (φ : (Fin (n + 1) → X) → M) : (Fin n → X) → M :=
  fun v => φ (Fin.cons a v)

@[simp] theorem fixFirst_apply {n : ℕ} (a : X) (φ : (Fin (n + 1) → X) → M) (v : Fin n → X) :
    fixFirst a φ v = φ (Fin.cons a v) := rfl

/-- The pullback `f^*φ (x₁, …, xₙ) = φ(f x₁, …, f xₙ)`. -/
def pull {n : ℕ} (f : X → Y) (φ : (Fin n → Y) → M) : (Fin n → X) → M := fun v => φ (f ∘ v)

@[simp] theorem pull_apply {n : ℕ} (f : X → Y) (φ : (Fin n → Y) → M) (v : Fin n → X) :
    pull f φ v = φ (f ∘ v) := rfl

theorem pull_pull {n : ℕ} (f : X → Y) (g : Y → Z) (φ : (Fin n → Z) → M) :
    pull f (pull g φ) = pull (g ∘ f) φ := rfl

theorem pull_id {n : ℕ} (φ : (Fin n → X) → M) : pull id φ = φ := rfl

variable [AddCommGroup M]

/-- **The coboundary** `(δφ)(x₀, …, xₙ) = ∑ᵢ (-1)ⁱ φ(x₀, …, x̂ᵢ, …, xₙ)`. -/
def coboundary {n : ℕ} (φ : (Fin n → X) → M) : (Fin (n + 1) → X) → M :=
  fun v => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • φ (v ∘ i.succAbove)

theorem coboundary_zero_apply (φ : (Fin 0 → X) → M) (v : Fin 1 → X) :
    coboundary φ v = φ Fin.elim0 := by
  simp [coboundary, Subsingleton.elim (v ∘ _) Fin.elim0]

/-- `(δφ)(a, v) = φ(v) - (δ φ(a, ·))(v)`. -/
theorem coboundary_cons {n : ℕ} (φ : (Fin (n + 1) → X) → M) (a : X) (v : Fin (n + 1) → X) :
    coboundary φ (Fin.cons a v) = φ v - coboundary (fixFirst a φ) v := by
  rw [coboundary, Fin.sum_univ_succ, coboundary, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg φ (funext fun i => by simp)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (Fin.cons a v : Fin (n + 2) → X) ∘ i.succ.succAbove =
        Fin.cons a (v ∘ i.succAbove) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [h, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rfl

theorem fixFirst_coboundary {n : ℕ} (φ : (Fin (n + 1) → X) → M) (a : X) :
    fixFirst a (coboundary φ) = φ - coboundary (fixFirst a φ) :=
  funext fun v => coboundary_cons φ a v

@[simp] theorem coboundary_zero {n : ℕ} : coboundary (0 : (Fin n → X) → M) = 0 := by
  funext v
  simp [coboundary]

theorem coboundary_add {n : ℕ} (φ ψ : (Fin n → X) → M) :
    coboundary (φ + ψ) = coboundary φ + coboundary ψ := by
  funext v
  simp only [coboundary, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem coboundary_neg {n : ℕ} (φ : (Fin n → X) → M) : coboundary (-φ) = -coboundary φ := by
  funext v
  simp [coboundary]

theorem coboundary_sub {n : ℕ} (φ ψ : (Fin n → X) → M) :
    coboundary (φ - ψ) = coboundary φ - coboundary ψ := by
  rw [sub_eq_add_neg, coboundary_add, coboundary_neg, sub_eq_add_neg]

theorem coboundary_smul {R : Type*} [Ring R] [Module R M] {n : ℕ} (r : R)
    (φ : (Fin n → X) → M) : coboundary (r • φ) = r • coboundary φ := by
  funext v
  simp only [coboundary, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem coboundary_sum {ι : Type*} (s : Finset ι) {n : ℕ} (φ : ι → (Fin n → X) → M) :
    coboundary (∑ i ∈ s, φ i) = ∑ i ∈ s, coboundary (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coboundary_add, ih]

/-- **`δδ = 0`**. -/
@[simp] theorem coboundary_coboundary {n : ℕ} (φ : (Fin n → X) → M) :
    coboundary (coboundary φ) = 0 := by
  induction n with
  | zero =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    rw [coboundary_cons, coboundary_zero_apply, coboundary_zero_apply, fixFirst_apply,
      coboundary_zero_apply]
    exact sub_self _
  | succ n ih =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    rw [coboundary_cons, fixFirst_coboundary, coboundary_sub, ih]
    simp

/-- The value of `δφ` depends only on the values of `φ` on the tuples of points of the given
tuple. -/
theorem coboundary_congr {n : ℕ} {φ ψ : (Fin n → X) → M} {v : Fin (n + 1) → X}
    (h : ∀ i, φ (v ∘ Fin.succAbove i) = ψ (v ∘ Fin.succAbove i)) :
    coboundary φ v = coboundary ψ v :=
  Finset.sum_congr rfl fun i _ => by rw [h i]

theorem pull_sub {n : ℕ} (f : X → Y) (φ ψ : (Fin n → Y) → M) :
    pull f (φ - ψ) = pull f φ - pull f ψ := rfl

theorem pull_add {n : ℕ} (f : X → Y) (φ ψ : (Fin n → Y) → M) :
    pull f (φ + ψ) = pull f φ + pull f ψ := rfl

/-- Pullbacks commute with the coboundary. -/
theorem coboundary_pull {n : ℕ} (f : X → Y) (φ : (Fin n → Y) → M) :
    coboundary (pull f φ) = pull f (coboundary φ) := rfl

/-! ### The prism operator -/

/-- **The prism operator** of two maps `f, g : X → Y`:
`(Pφ)(x₀, …, xₙ) = ∑ᵢ (-1)ⁱ φ(f x₀, …, f xᵢ, g xᵢ, …, g xₙ)`. -/
def prism (f g : X → Y) : {n : ℕ} → ((Fin (n + 1) → Y) → M) → (Fin n → X) → M
  | 0, _ => 0
  | _ + 1, φ => fun v =>
      φ (Fin.cons (f (v 0)) (g ∘ v)) - prism f g (fixFirst (f (v 0)) φ) (Fin.tail v)

@[simp] theorem prism_arity_zero (f g : X → Y) (φ : (Fin 1 → Y) → M) : prism f g φ = 0 := rfl

theorem prism_cons (f g : X → Y) {n : ℕ} (φ : (Fin (n + 2) → Y) → M) (a : X) (v : Fin n → X) :
    prism f g φ (Fin.cons a v) = φ (Fin.cons (f a) (g ∘ Fin.cons a v)) -
      prism f g (fixFirst (f a) φ) v := by
  simp [prism]

theorem comp_cons (f : X → Y) {n : ℕ} (a : X) (v : Fin n → X) :
    f ∘ (Fin.cons a v : Fin (n + 1) → X) = Fin.cons (f a) (f ∘ v) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem prism_sub (f g : X → Y) {n : ℕ} (φ ψ : (Fin (n + 1) → Y) → M) :
    prism f g (φ - ψ) = prism f g φ - prism f g ψ := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have h : fixFirst (f a) (φ - ψ) = fixFirst (f a) φ - fixFirst (f a) ψ := rfl
    simp only [Pi.sub_apply, prism_cons, h, ih]
    abel

/-- **The prism formula** `δP + Pδ = g^* - f^*`. -/
theorem coboundary_prism (f g : X → Y) {n : ℕ} (φ : (Fin (n + 1) → Y) → M) :
    coboundary (prism f g φ) + prism f g (coboundary φ) = pull g φ - pull f φ := by
  induction n with
  | zero =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have hw : f ∘ w = g ∘ w := Subsingleton.elim _ _
    simp only [prism_arity_zero, coboundary_zero, zero_add, prism_cons, Pi.zero_apply, sub_zero,
      Pi.sub_apply, pull_apply, coboundary_cons, coboundary_zero_apply, fixFirst_apply,
      comp_cons, hw]
    rw [Subsingleton.elim (g ∘ w) Fin.elim0]
  | succ n ih =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have h₁ : fixFirst a (prism f g φ) = (fun w => φ (Fin.cons (f a) (g ∘ Fin.cons a w))) -
        prism f g (fixFirst (f a) φ) := funext fun w => prism_cons f g φ a w
    have h₂ : (fun w : Fin n → X => φ (Fin.cons (f a) (g ∘ Fin.cons a w))) =
        fixFirst a (pull g (fixFirst (f a) φ)) := rfl
    have h₃ := congrFun (ih (fixFirst (f a) φ)) w
    simp only [Pi.add_apply, Pi.sub_apply, pull_apply] at h₃ ⊢
    rw [coboundary_cons, h₁, coboundary_sub, prism_cons, coboundary_cons, h₂,
      fixFirst_coboundary, prism_sub, Pi.sub_apply, Pi.sub_apply]
    have h₄ : coboundary (fixFirst (f a) φ) (g ∘ Fin.cons a w) =
        (fixFirst (f a) φ) (g ∘ w) - coboundary (fixFirst a (pull g (fixFirst (f a) φ))) w := by
      rw [← pull_apply g (coboundary _), ← coboundary_pull, coboundary_cons, pull_apply]
    have h₅ : fixFirst (f a) φ (f ∘ w) = φ (f ∘ Fin.cons a w) := by
      rw [fixFirst_apply, comp_cons]
    rw [h₄, ← h₅]
    have h₆ := eq_sub_of_add_eq h₃
    rw [h₆]
    abel

/-- If `φ` vanishes on all tuples of points of `T`, and `f` and `g` map the points of `v` to `T`,
then `(Pφ)(v) = 0`. -/
theorem prism_eq_zero (f g : X → Y) {n : ℕ} {φ : (Fin (n + 1) → Y) → M} {T : Set Y}
    (hφ : ∀ w, (∀ i, w i ∈ T) → φ w = 0) {v : Fin n → X} (hf : ∀ i, f (v i) ∈ T)
    (hg : ∀ i, g (v i) ∈ T) : prism f g φ v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : φ (Fin.cons (f (v 0)) (g ∘ v)) = 0 := hφ _ (Fin.cases (hf 0) fun i => hg i)
    change φ (Fin.cons (f (v 0)) (g ∘ v)) - prism f g (fixFirst (f (v 0)) φ) (Fin.tail v) = 0
    rw [h, zero_sub, neg_eq_zero]
    exact ih (fun w hw => hφ _ (Fin.cases (hf 0) hw)) (fun i => hf i.succ) fun i => hg i.succ

/-! ### Three maps -/

/-- The operator of three maps `f, g, h : X → Y`:
`(Qφ)(x₀, …, xₙ) = ∑_{i ≤ j} (-1)^{i+j} φ(f x₀, …, f xᵢ, g xᵢ, …, g xⱼ, h xⱼ, …, h xₙ)`. -/
def triangle (f g h : X → Y) : {n : ℕ} → ((Fin (n + 2) → Y) → M) → (Fin n → X) → M
  | 0, _ => 0
  | _ + 1, φ => fun v => prism g h (fixFirst (f (v 0)) φ) v +
      triangle f g h (fixFirst (f (v 0)) φ) (Fin.tail v)

theorem triangle_cons (f g h : X → Y) {n : ℕ} (φ : (Fin (n + 3) → Y) → M) (a : X)
    (v : Fin n → X) : triangle f g h φ (Fin.cons a v) =
      prism g h (fixFirst (f a) φ) (Fin.cons a v) + triangle f g h (fixFirst (f a) φ) v := by
  simp [triangle]

theorem triangle_sub (f g h : X → Y) {n : ℕ} (φ ψ : (Fin (n + 2) → Y) → M) :
    triangle f g h (φ - ψ) = triangle f g h φ - triangle f g h ψ := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have h : fixFirst (f a) (φ - ψ) = fixFirst (f a) φ - fixFirst (f a) ψ := rfl
    simp only [Pi.sub_apply, triangle_cons, h, ih, prism_sub]
    abel

/-- **The formula for three maps**: `Qδ - δQ = P(f, g) + P(g, h) - P(f, h)`. -/
theorem triangle_coboundary (f g h : X → Y) {n : ℕ} (φ : (Fin (n + 2) → Y) → M) :
    triangle f g h (coboundary φ) - coboundary (triangle f g h φ) =
      prism f g φ + prism g h φ - prism f h φ := by
  induction n with
  | zero =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    obtain rfl : w = Fin.elim0 := Subsingleton.elim _ _
    have e (k : X → Y) : k ∘ (Fin.cons a Fin.elim0 : Fin 1 → X) = Fin.cons (k a) Fin.elim0 := by
      rw [comp_cons, Subsingleton.elim (k ∘ Fin.elim0) Fin.elim0]
    simp only [Pi.sub_apply, Pi.add_apply, prism_cons, e, triangle, Pi.zero_apply,
      coboundary_zero, prism_arity_zero, sub_zero, add_zero, fixFirst_apply, coboundary_cons,
      coboundary_zero_apply, Fin.cons_zero]
    abel
  | succ n ih =>
    funext v
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    set χ := fixFirst (f a) φ with hχ
    have h₁ : fixFirst a (triangle f g h φ) = fixFirst a (prism g h χ) + triangle f g h χ :=
      funext fun w => triangle_cons f g h φ a w
    have h₂ := congrFun (ih χ) w
    have h₃ := congrFun (coboundary_prism g h χ) (Fin.cons a w)
    have h₄ (k : X → Y) : φ (Fin.cons (f a) (k ∘ Fin.cons a w)) = χ (k ∘ Fin.cons a w) := rfl
    simp only [Pi.add_apply, Pi.sub_apply, pull_apply] at h₂ h₃ ⊢
    rw [coboundary_cons, h₁, coboundary_add, triangle_cons, fixFirst_coboundary, ← hχ,
      prism_sub, triangle_sub, prism_cons f g, prism_cons f h, ← hχ, h₄, h₄]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [coboundary_cons] at h₃
    have h₅ := eq_sub_of_add_eq h₃
    have h₆ := sub_eq_iff_eq_add.1 h₂
    have h₇ : coboundary (fixFirst a (prism g h χ)) w = prism g h χ w -
        (χ (h ∘ Fin.cons a w) - χ (g ∘ Fin.cons a w) -
          prism g h (coboundary χ) (Fin.cons a w)) := by
      rw [← h₅]
      abel
    rw [h₇, h₆]
    abel

/-- If `φ` vanishes on all tuples of points of `T`, and `f`, `g` and `h` map the points of `v` to
`T`, then `(Qφ)(v) = 0`. -/
theorem triangle_eq_zero (f g h : X → Y) {n : ℕ} {φ : (Fin (n + 2) → Y) → M} {T : Set Y}
    (hφ : ∀ w, (∀ i, w i ∈ T) → φ w = 0) {v : Fin n → X} (hf : ∀ i, f (v i) ∈ T)
    (hg : ∀ i, g (v i) ∈ T) (hh : ∀ i, h (v i) ∈ T) : triangle f g h φ v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change prism g h (fixFirst (f (v 0)) φ) v +
      triangle f g h (fixFirst (f (v 0)) φ) (Fin.tail v) = 0
    have e : prism g h (fixFirst (f (v 0)) φ) v = 0 :=
      prism_eq_zero g h (T := T) (fun w hw => hφ (Fin.cons (f (v 0)) w) (Fin.cases (hf 0) hw))
        hg hh
    rw [e, zero_add]
    exact ih (fun w hw => hφ _ (Fin.cases (hf 0) hw)) (fun i => hf i.succ) (fun i => hg i.succ)
      fun i => hh i.succ

end TopComb.AlexanderSpanier
