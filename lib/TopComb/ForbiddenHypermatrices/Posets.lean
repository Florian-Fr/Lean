module

public import TopComb.ForbiddenHypermatrices.Transfer
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Induced forbidden subposets

For each linear order of a realizer, numbering the elements in that
order gives an axis of the permutation pattern. Every finite poset
admits a realizer by separating each principal upper set and breaking
ties with a fixed linear extension.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

/-- Rank an element in a specified linear order. -/
def rank (L : LinearOrder P) : P ≃ Fin (Fintype.card P) :=
  letI := L
  (Fintype.orderIsoFinOfCardEq P rfl).symm.toEquiv

lemma rank_le (L : LinearOrder P) (p q : P) :
    rank L p ≤ rank L q ↔ @LE.le P L.toLE p q := by
  let _ := L
  exact (Fintype.orderIsoFinOfCardEq P rfl).symm.le_iff_le

variable [PartialOrder P]

/-- The intersection of these linear orders is the poset order. -/
def Realizer (L : ι → LinearOrder P) : Prop :=
  ∀ p q, p ≤ q ↔ ∀ i, @LE.le P (L i).toLE p q

omit [Fintype ι] in
/-- Observation 1.15, converting linear orders to a permutation hypermatrix. -/
theorem realization {L : ι → LinearOrder P} (h : Realizer L) :
    Realizes (fun i => rank (L i)) := by
  intro p q
  rw [h p q]
  exact forall_congr' fun _ => (rank_le _ _ _).symm

/-- Lemma 2. The same pattern works for all cubical constants, ground
set sizes and families. The number of orders need not be minimal. -/
theorem lemma_two [Nonempty ι] (L : ι → LinearOrder P) (h : Realizer L) :
    ∃ R : Pattern ι P, Realizes R ∧ ∀ K, CubeBound R K →
      ∀ (n) (F : Finset (Finset (Fin n))), Free P F →
        (#F : ℝ) ≤ 2 ^ Fintype.card ι * K * n.choose (n / 2) :=
  ⟨_, realization h, fun _ bound _ _ free => transfer (realization h) bound free⟩

/-- Place the principal upper set last within a linear extension. -/
def key (a p : P) : ℕ ×ₗ LinearExtension P :=
  toLex (if a ≤ p then 1 else 0, toLinearExtension p)

omit [Fintype P] in
lemma injective_key (a : P) : Function.Injective (key a) := by
  intro p q h
  exact congrArg (fun z : ℕ ×ₗ LinearExtension P => (ofLex z).2) h

/-- One order for each element. -/
@[instance_reducible]
def orders (a : P) : LinearOrder P := LinearOrder.lift' (key a) (injective_key a)

omit [Fintype P] in
lemma orders_realize (P : Type) [PartialOrder P] : Realizer (@orders P _) := by
  intro p q
  change p ≤ q ↔ ∀ a, key a p ≤ key a q
  simp only [key, Prod.Lex.le_iff', ofLex_toLex]
  constructor
  · intro h a
    refine ⟨?_, fun _ => toLinearExtension.monotone h⟩
    by_cases u : a ≤ p
    · simp [u, u.trans h]
    · simp [u]
  · intro h
    by_contra ne
    simpa [ne] using (h p).1

/-- Theorem 1 of Methuku and Pálvölgyi. One constant works for every
ground set size and every family avoiding the given induced poset. -/
theorem induced_bound (P : Type) [Fintype P] [PartialOrder P] :
    ∃ C : ℕ, ∀ (n) (F : Finset (Finset (Fin n))), Free P F →
      #F ≤ C * n.choose (n / 2) := by
  cases isEmpty_or_nonempty P with
  | inl => exact ⟨0, fun _ _ free => (not_nonempty_iff.mpr inferInstance free.nonempty).elim⟩
  | inr =>
    obtain ⟨R, _, h⟩ := lemma_two orders (orders_realize P)
    obtain ⟨C, c⟩ := klazar_marcus R
    have cap : CubeBound R C := by
      intro n M sub avoid
      exact_mod_cast c n M sub avoid
    exact ⟨2 ^ Fintype.card P * C, fun n F free => by exact_mod_cast h _ cap n F free⟩

end TopComb.ForbiddenHypermatrices
