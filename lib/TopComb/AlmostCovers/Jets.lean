module

public import TopComb.AlmostCovers.Certificates
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite differences and Taylor coefficients

The tail coordinates range over a binary cube. Three distinguished coordinates
carry Taylor coefficients as well as values. Multiplication by a linear form raises
the total degree bound by one. Alternating over the tail eliminates every term
missing a tail coordinate.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset

variable {α : Type*} [DecidableEq α]

/-- Coefficients at a tail subset and a probe in the three distinguished variables. -/
abbrev Jet (α : Type*) := Finset α → Probe → ℝ

/-- Multilinear monomial in the tail variables times `x^a y^b z^c`. -/
def mono (T : Finset α) (a b c : ℕ) : Jet α := fun S p =>
  if T ⊆ S then (bin p.x a p.i : ℝ) * bin p.y b p.j * bin p.z c p.k else 0

/-- Linear combinations of monomials of total degree at most `d`. -/
inductive Low (d : ℕ) : Jet α → Prop
  | mon (T : Finset α) (a b c) (h : T.card + a + b + c ≤ d) : Low d (mono T a b c)
  | add {f g} (hf : Low d f) (hg : Low d g) : Low d (fun S p => f S p + g S p)
  | scale (t : ℝ) {f} (hf : Low d f) : Low d (fun S p => t * f S p)

variable {d : ℕ} {f : Jet α}

lemma Low.sum {ι : Type*} (s : Finset ι) (v : ι → Jet α) (h : ∀ i, Low d (v i)) :
    Low d (fun S p => ∑ i ∈ s, v i S p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Low.scale 0 (Low.mon (∅ : Finset α) 0 0 0 (by simp : _ ≤ d))
  | @insert i s ni ih => simpa only [sum_insert ni] using (h i).add ih

/-- Multiplication by `1 - ∑ wᵢ tᵢ - u x - v y - w' z` in Taylor coefficients. -/
def step (w : α → ℝ) (u v w' : ℝ) (f : Jet α) : Jet α := fun S p =>
  f S p - (∑ i ∈ S, w i) * f S p -
    u * (p.x * f S p + if p.i = 0 then 0 else f S {p with i := p.i - 1}) -
    v * (p.y * f S p + if p.j = 0 then 0 else f S {p with j := p.j - 1}) -
    w' * (p.z * f S p + if p.k = 0 then 0 else f S {p with k := p.k - 1})

lemma gate_sum [Fintype α] (w : α → ℝ) (T : Finset α) (a b c : ℕ) (S : Finset α) (p : Probe) :
    ∑ i, w i * mono (insert i T) a b c S p = (∑ i ∈ S, w i) * mono T a b c S p := by
  rw [sum_mul, ← show univ.filter (· ∈ S) = S by simp, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [mono, insert_subset_iff, hi]

lemma step_mono [Fintype α] (w : α → ℝ) (u v w' : ℝ) (T : Finset α) (a b c : ℕ) :
    step w u v w' (mono T a b c) = fun S p => mono T a b c S p +
      (-1) * (∑ i, w i * mono (insert i T) a b c S p) +
      (-u) * mono T (a + 1) b c S p + (-v) * mono T a (b + 1) c S p +
      (-w') * mono T a b (c + 1) S p := by
  funext S p
  rw [gate_sum]
  by_cases ht : T ⊆ S
  · simp only [step, mono, ht, bin, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ite, Int.cast_zero]
    split_ifs <;> ring
  · simp [step, mono, ht]

lemma Low.step [Fintype α] (h : Low d f) (w : α → ℝ) (u v w' : ℝ) :
    Low (d + 1) (step w u v w' f) := by
  induction h with
  | mon T a b c h =>
    rw [step_mono]
    have ht (i : α) : (insert i T).card + a + b + c ≤ d + 1 := by
      have := card_insert_le i T
      omega
    exact .add (.add (.add (.add (.mon T a b c (by omega))
      (.scale _ (.sum univ _ fun i => .scale _ (.mon _ a b c (ht i)))))
      (.scale _ (.mon T (a + 1) b c (by omega))))
      (.scale _ (.mon T a (b + 1) c (by omega))))
      (.scale _ (.mon T a b (c + 1) (by omega)))
  | @add f g _ _ ih jh =>
    convert ih.add jh using 1
    funext S p
    unfold AlmostCovers.step
    split_ifs <;> ring
  | @scale t f _ ih =>
    convert Low.scale t ih using 1
    funext S p
    unfold AlmostCovers.step
    split_ifs <;> ring

/-- Weighted sum of Taylor coefficients at a fixed tail. -/
def dot (L : List Probe) (g : Probe → ℝ) := (L.map fun p => p.w * g p).sum

lemma dot_add (L : List Probe) (f g : Probe → ℝ) :
    dot L (fun p => f p + g p) = dot L f + dot L g := by
  induction L with
  | nil => simp [dot]
  | cons p L h =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    rw [h]
    ring

lemma dot_mul (L : List Probe) (r : ℝ) (f : Probe → ℝ) :
    dot L (fun p => r * f p) = r * dot L f := by
  induction L with
  | nil => simp [dot]
  | cons p L h =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    rw [h]
    ring

lemma dot_mono (L : List Probe) (T : Finset α) (a b c : ℕ) (S : Finset α) :
    dot L (mono T a b c S) = if T ⊆ S then (moment L a b c : ℝ) else 0 := by
  induction L with
  | nil => simp [dot, moment]
  | cons p L h =>
    simp only [dot, moment, List.map_cons, List.sum_cons] at *
    rw [h]
    by_cases ht : T ⊆ S <;> simp [mono, ht]

lemma Low.cancel {K D z : ℕ} (h : Low d f) (C : Formula K D z) (R : Finset α)
    (hd : d ≤ R.card + D) :
    ∑ S ∈ R.powerset, (-1 : ℝ) ^ S.card * dot (origin C.w :: C.tail) (f S) = 0 := by
  induction h with
  | mon T a b c h =>
    simp only [dot_mono]
    by_cases le : R.card ≤ T.card
    · simp [C.zero a b c (by omega)]
    obtain ⟨i, hi, ni⟩ := exists_mem_notMem_of_card_lt_card (lt_of_not_ge le)
    rw [← insert_erase hi, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
    apply sum_eq_zero
    intro S hs
    have ne : i ∉ S := fun e => notMem_erase i R (mem_powerset.mp hs e)
    have eq : T ⊆ insert i S ↔ T ⊆ S := by
      refine ⟨fun sub j hj => (mem_insert.mp (sub hj)).resolve_left ?_, fun q =>
        q.trans (subset_insert _ _)⟩
      exact fun he => ni (he ▸ hj)
    simp only [eq, card_insert_of_notMem ne, pow_succ]
    ring
  | add _ _ ih jh =>
    simp only [dot_add, mul_add, sum_add_distrib, ih, jh, add_zero]
  | scale t _ ih =>
    simp only [dot_mul, mul_left_comm _ t, ← mul_sum, ih, mul_zero]

end TopComb.AlmostCovers
