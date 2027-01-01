module

public import TopComb.PresentationReduction.Merge
public import Mathlib.Data.Nat.Log

/-!
# Fast ordered column reduction for Algorithm 1 of arXiv:2612.05934

Reduce the first half, clear its pivot rows in the second half, and
reduce the resulting second half. The rectangular form works directly
with the given row order. It also computes the change of basis.
-/

@[expose] public section

noncomputable section

namespace TopComb.PresentationReduction

variable {ι K : Type*} [LinearOrder ι] [Fintype ι] [Field K]

/-- The column capacity is `2^d`. Both recursive calls have half capacity. -/
def reduceAux (d : ℕ) {κ : Type*} [LinearOrder κ] [Fintype κ]
    (A : Matrix ι κ K) (hc : Fintype.card κ ≤ 2^d) : Run (Reduction A) :=
  match d with
  | 0 => ⟨small A (by simpa using hc),[.entries 1]⟩
  | d+1 =>
    let l := left_le κ (2^d)
    let r := right_le κ (2^d) (half_le hc)
    let u := reduceAux d (left A (2^d)) l
    let z := times d (left A (2^d)) u.value.V l l
    let c := clear z.value (right A (2^d)) d l r
    let v := reduceAux d c.value.S r
    let w := merge A u.value c.value v.value d l r
    ⟨w.value,u.ops ++ z.ops ++ c.ops ++ v.ops ++ w.ops⟩

variable {κ : Type*} [LinearOrder κ] [Fintype κ] (A : Matrix ι κ K)

/-- The least depth accommodating the columns. -/
def depth (n : ℕ) := Nat.clog 2 n

theorem capacity (n : ℕ) : n ≤ 2^(depth n) := Nat.le_pow_clog (by decide) n

/-- The unit upper triangular reduction for any finite ordered matrix. -/
def reduce : Reduction A :=
  (reduceAux (depth (Fintype.card κ)) A (capacity _)).value

/-- Algorithm 1, including the output multiplication. Discarding the change
of basis in the second pass corresponds to the flag being false. -/
def oneParam (track : Bool) : Run (Matrix ι κ K × Option (Matrix κ κ K)) :=
  let d := depth (Fintype.card κ)
  let h := capacity (Fintype.card κ)
  let r := reduceAux d A h
  let z := times d A r.value.V h h
  ⟨(z.value,if track then some r.value.V else none),r.ops ++ z.ops⟩

theorem oneParam_spec (track : Bool) :
    (oneParam A track).value.1 = A * (reduce A).V ∧
    (oneParam A track).value.2 = (if track then some (reduce A).V else none) ∧
    Reduced (oneParam A track).value.1 ∧
    (∀ i, (reduce A).V i i = 1) ∧ (∀ i j, j < i → (reduce A).V i j = 0) :=
  ⟨rfl,rfl,(reduce A).reduced,(reduce A).diag,(reduce A).upper⟩

end TopComb.PresentationReduction
