module

public import TopComb.PresentationReduction.Cut

/-!
# Costed matrix products for ordered column reduction

A product with at most `2^d` columns in each factor can use one square
product of that side length per chunk of `2^d` rows of the first factor.
The operation lists also record the linear passes over matrix entries.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Classical

namespace TopComb.PresentationReduction

/-- Product and entry costs recorded by the algorithm. -/
inductive Operation
  /-- A matrix product with m rows and column capacities 2^d. -/
  | product (m d : ℕ)
  /-- A constant amount of work on each of n entries. -/
  | entries (n : ℕ)

/-- The value is paired with the list of operations used to obtain it. -/
structure Run (X : Type*) where
  /-- The computed output. -/
  value : X
  /-- The sequence of charged operations. -/
  ops : List Operation

variable {ι κ α K : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Field K]

/-- Reserve space for at most one extra partial chunk. -/
def chunks (m d : ℕ) := m / (2^d) + 1

/-- A consecutive block number and position within it. -/
def position (d : ℕ) (i : ι) : Fin (chunks (Fintype.card ι) d) × Fin (2^d) :=
  let j := (Fintype.equivFin ι i).val
  have hp : 0 < (2:ℕ)^d := by positivity
  (⟨j / (2^d),Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.isLt _).le)⟩,
    ⟨j % (2^d),Nat.mod_lt _ hp⟩)

theorem position_injective (d : ℕ) : Function.Injective (position (ι := ι) d) := by
  intro i j h
  have hd := congrArg (fun p => p.1.val) h
  have hm := congrArg (fun p => p.2.val) h
  simp only [position] at hd hm
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  rw [← Nat.mod_add_div (Fintype.equivFin ι i).val (2^d),
    ← Nat.mod_add_div (Fintype.equivFin ι j).val (2^d),hm,hd]

/-- Include a finite index set in a possibly larger array. -/
def slot {n : ℕ} (h : Fintype.card κ ≤ n) (j : κ) : Fin n :=
  (Fintype.equivFin κ j).castLE h

theorem slot_injective {n : ℕ} (h : Fintype.card κ ≤ n) :
    Function.Injective (slot h) := by
  intro i j he
  have hval := congrArg Fin.val he
  exact (Fintype.equivFin κ).injective (Fin.ext hval)

/-- Zero padding at unoccupied positions. -/
def padded {I J : Type*} (f : I → J) (g : I → K) (j : J) :=
  if h : ∃ i, f i = j then g h.choose else 0

theorem padded_apply {I J : Type*} {f : I → J} (h : Function.Injective f)
    (g : I → K) (i : I) : padded f g (f i) = g i := by
  unfold padded
  split
  · rename_i hp
    congr 1
    exact h hp.choose_spec
  · rename_i hn
    exact (hn ⟨i,rfl⟩).elim

variable (d : ℕ) (A : Matrix ι κ K) (B : Matrix κ α K)
  (hk : Fintype.card κ ≤ 2^d) (ha : Fintype.card α ≤ 2^d)

/-- The left factor in one square product. -/
def leftBlock (q : Fin (chunks (Fintype.card ι) d)) : Matrix (Fin (2^d)) (Fin (2^d)) K :=
  of fun i j => padded (position d) (fun r => padded (slot hk) (A r) j) (q,i)

/-- The right factor, shared between the row blocks. -/
def rightBlock : Matrix (Fin (2^d)) (Fin (2^d)) K :=
  of fun i j => padded (slot hk) (fun k => padded (slot ha) (B k) j) i

/-- The square products suffice for every entry. -/
theorem blocked_product (i : ι) (j : α) :
    (leftBlock d A hk (position d i).1 * rightBlock d B hk ha)
        (position d i).2 (slot ha j) = (A * B) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let s := Finset.univ.image (slot hk)
  rw [← Finset.sum_subset (Finset.subset_univ s) (by
    intro k _ hn
    have h : ¬∃ r, slot hk r = k := by simpa [s] using hn
    simp [rightBlock,padded,h])]
  unfold s
  rw [Finset.sum_image (slot_injective hk).injOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [leftBlock,rightBlock,padded_apply (position_injective d),
    padded_apply (slot_injective hk),padded_apply (slot_injective ha)]

/-- A product instruction includes proofs of both dimension bounds.
`blocked_product` gives its implementation using `chunks` square products. -/
def times (_hk : Fintype.card κ ≤ 2^d) (_ha : Fintype.card α ≤ 2^d) :
    Run (Matrix ι α K) :=
  ⟨A * B,[.product (Fintype.card ι) d]⟩

end TopComb.PresentationReduction
