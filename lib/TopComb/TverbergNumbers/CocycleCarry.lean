module

public import TopComb.TverbergNumbers.CarryCocycle
public import TopComb.TverbergNumbers.CocycleSequences
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The carry cocycle for integral lifts of label differences

Let `ℓ : E → ZMod p` be a labeling of a set. An *integral lift* of the differences `ℓ u - ℓ x` is a
function `F : E → E → ℤ` with these residues. Its coboundary divided by `p` is a cocycle of degree
two with values in `ZMod p`, which represents the Bockstein class of the cocycle `ℓ u - ℓ x`.

* `carryOf F u x y`: the value `(F u x + F x y - F u y) / p` in `ZMod p`;
* `carryCup F M`: the cup product of the cocycles of the lifts `F 0, …, F (M - 1)`;
* `alternatingSum_carryCup`: this is a cocycle;
* `exists_carryCup_sub_eq`: for two families of lifts of the differences of the same labeling, the
  cup products differ by a coboundary, of a cochain that has all symmetries of the two families;
* `carryCup_eq_carryProduct`: for the lifts by the representatives in `{0, …, p - 1}` the value is
  the product of carries of `TverbergNumbers.carryProduct`.
-/

@[expose] public section

namespace TopComb.TverbergNumbers

open Finset

variable {E : Type*} {p : ℕ}

/-- The function `F` lifts the differences `ℓ u - ℓ x` to the integers. -/
def IsLift (ℓ : E → ZMod p) (F : E → E → ℤ) : Prop := ∀ u x, (F u x : ZMod p) = ℓ u - ℓ x

/-- The value `(F u x + F x y - F u y) / p` in `ZMod p`. -/
def carryOf (p : ℕ) (F : E → E → ℤ) (u x y : E) : ZMod p :=
  ((F u x + F x y - F u y) / (p : ℤ) : ℤ)

/-- The cup product of the cocycles `carryOf p (F j)` for `j < M`. -/
def carryCup (p : ℕ) (F : ℕ → E → E → ℤ) (M : ℕ) (x : ℕ → E) : ZMod p :=
  ∏ j ∈ range M, carryOf p (F j) (x (2 * j)) (x (2 * j + 1)) (x (2 * j + 2))

theorem carryOf_eq_zero {F : E → E → ℤ} {u x y : E} (h : F u x + F x y = F u y) :
    carryOf p F u x y = 0 := by
  simp [carryOf, h]

theorem carryCup_succ (F : ℕ → E → E → ℤ) (M : ℕ) : carryCup p F (M + 1) =
    cup 2 (fun x => carryOf p (F 0) (x 0) (x 1) (x 2)) (carryCup p (fun j => F (j + 1)) M) := by
  funext x
  rw [carryCup, prod_range_succ', mul_comm]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  congr 2 <;> ring

theorem carryCup_zero (F : ℕ → E → E → ℤ) : carryCup p F 0 = fun _ => 1 := by
  funext x
  simp [carryCup]

variable [NeZero p] {ℓ : E → ZMod p}

omit [NeZero p] in
theorem IsLift.mul_ediv {F : E → E → ℤ} (h : IsLift ℓ F) (u x y : E) :
    (p : ℤ) * ((F u x + F x y - F u y) / (p : ℤ)) = F u x + F x y - F u y := by
  refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_)
  push_cast
  rw [h, h, h]
  ring

/-- The carry cocycle of an integral lift is a cocycle. -/
theorem alternatingSum_carryOf {F : E → E → ℤ} (h : IsLift ℓ F) :
    alternatingSum 4 (fun x : ℕ → E => carryOf p F (x 0) (x 1) (x 2)) = fun _ => 0 := by
  funext x
  simp only [alternatingSum, sum_range_succ, range_zero, sum_empty, skip, carryOf]
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne p)
  have key : (F (x 1) (x 2) + F (x 2) (x 3) - F (x 1) (x 3)) / (p : ℤ) -
      (F (x 0) (x 2) + F (x 2) (x 3) - F (x 0) (x 3)) / (p : ℤ) +
      (F (x 0) (x 1) + F (x 1) (x 3) - F (x 0) (x 3)) / (p : ℤ) -
      (F (x 0) (x 1) + F (x 1) (x 2) - F (x 0) (x 2)) / (p : ℤ) = 0 := by
    refine mul_left_cancel₀ hp ?_
    linear_combination h.mul_ediv (x 1) (x 2) (x 3) - h.mul_ediv (x 0) (x 2) (x 3) +
      h.mul_ediv (x 0) (x 1) (x 3) - h.mul_ediv (x 0) (x 1) (x 2)
  have := congrArg (Int.cast : ℤ → ZMod p) key
  push_cast at this
  norm_num
  linear_combination this

omit [NeZero p] in
theorem carryOf_congr (F : E → E → ℤ) (x y : ℕ → E) (h : ∀ i ≤ 2, x i = y i) :
    carryOf p F (x 0) (x 1) (x 2) = carryOf p F (y 0) (y 1) (y 2) := by
  rw [h 0 (by omega), h 1 (by omega), h 2 le_rfl]

/-- The cup product of the carry cocycles is a cocycle. -/
theorem alternatingSum_carryCup {F : ℕ → E → E → ℤ} (h : ∀ j, IsLift ℓ (F j)) (M : ℕ) :
    alternatingSum (2 * M + 2) (carryCup p F M) = fun _ => 0 := by
  induction M generalizing F with
  | zero =>
    funext x
    simp [carryCup_zero, alternatingSum, sum_range_succ]
  | succ M ih =>
    funext x
    rw [carryCup_succ, show 2 * (M + 1) + 2 = 2 + 1 + (2 * M + 1) by ring,
      alternatingSum_cup _ _ _ _ (carryOf_congr (F 0)), alternatingSum_carryOf (h 0),
      ih fun j => h (j + 1)]
    ring

/-- Two families of lifts of the differences of the same labeling have cohomologous cup products.
The cochain of degree `2 M - 1` is unchanged by all changes of the points that preserve the lifts.
-/
theorem exists_carryCup_sub_eq {M : ℕ} (hM : 1 ≤ M) {F F' : ℕ → E → E → ℤ}
    (h : ∀ j, IsLift ℓ (F j)) (h' : ∀ j, IsLift ℓ (F' j)) :
    ∃ κ : (ℕ → E) → ZMod p,
      (∀ x, carryCup p F M x - carryCup p F' M x = alternatingSum (2 * M + 1) κ x) ∧
      ∀ P : E → E → Prop, (∀ j u u' x x', P u u' → P x x' → F j u' x' = F j u x) →
        (∀ j u u' x x', P u u' → P x x' → F' j u' x' = F' j u x) →
        ∀ y y' : ℕ → E, (∀ i < 2 * M, P (y i) (y' i)) → κ y' = κ y := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne p)
  -- the cochain for the change of the first factor
  let e (F F' : ℕ → E → E → ℤ) (x : ℕ → E) : ZMod p :=
    (((F 0 (x 0) (x 1) - F' 0 (x 0) (x 1)) / (p : ℤ) : ℤ) : ZMod p)
  have he {F F' : ℕ → E → E → ℤ} (h : ∀ j, IsLift ℓ (F j)) (h' : ∀ j, IsLift ℓ (F' j)) (u x : E) :
      (p : ℤ) * ((F 0 u x - F' 0 u x) / (p : ℤ)) = F 0 u x - F' 0 u x := by
    refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_)
    push_cast
    rw [h 0, h' 0, sub_self]
  have hde {F F' : ℕ → E → E → ℤ} (h : ∀ j, IsLift ℓ (F j)) (h' : ∀ j, IsLift ℓ (F' j))
      (x : ℕ → E) : alternatingSum 3 (e F F') x =
        carryOf p (F 0) (x 0) (x 1) (x 2) - carryOf p (F' 0) (x 0) (x 1) (x 2) := by
    simp only [alternatingSum, sum_range_succ, range_zero, sum_empty, skip, carryOf, e]
    have key : (F 0 (x 1) (x 2) - F' 0 (x 1) (x 2)) / (p : ℤ) -
        (F 0 (x 0) (x 2) - F' 0 (x 0) (x 2)) / (p : ℤ) +
        (F 0 (x 0) (x 1) - F' 0 (x 0) (x 1)) / (p : ℤ) =
        (F 0 (x 0) (x 1) + F 0 (x 1) (x 2) - F 0 (x 0) (x 2)) / (p : ℤ) -
        (F' 0 (x 0) (x 1) + F' 0 (x 1) (x 2) - F' 0 (x 0) (x 2)) / (p : ℤ) := by
      refine mul_left_cancel₀ hp ?_
      linear_combination he h h' (x 1) (x 2) - he h h' (x 0) (x 2) + he h h' (x 0) (x 1) -
        (h 0).mul_ediv (x 0) (x 1) (x 2) + (h' 0).mul_ediv (x 0) (x 1) (x 2)
    have := congrArg (Int.cast : ℤ → ZMod p) key
    push_cast at this
    norm_num
    linear_combination this
  have hecongr (F F' : ℕ → E → E → ℤ) (x y : ℕ → E) (hxy : ∀ i ≤ 1, x i = y i) :
      e F F' x = e F F' y := by
    simp only [e]
    rw [hxy 0 (by omega), hxy 1 le_rfl]
  -- the first factor
  have hfirst {F F' : ℕ → E → E → ℤ} (h : ∀ j, IsLift ℓ (F j)) (h' : ∀ j, IsLift ℓ (F' j))
      (M : ℕ) (x : ℕ → E) :
      alternatingSum (2 * (M + 1) + 1) (cup 1 (e F F') (carryCup p (fun j => F (j + 1)) M)) x =
        (carryOf p (F 0) (x 0) (x 1) (x 2) - carryOf p (F' 0) (x 0) (x 1) (x 2)) *
          carryCup p (fun j => F (j + 1)) M fun m => x (2 + m) := by
    rw [show 2 * (M + 1) + 1 = 1 + 1 + (2 * M + 1) by ring,
      alternatingSum_cup _ _ _ _ (hecongr F F'), hde h h',
      alternatingSum_carryCup (fun j => h (j + 1))]
    ring
  have hcupInv {F F' : ℕ → E → E → ℤ} {M : ℕ} {P : E → E → Prop}
      (hP : ∀ j u u' x x', P u u' → P x x' → F j u' x' = F j u x)
      (hP' : ∀ j u u' x x', P u u' → P x x' → F' j u' x' = F' j u x)
      {y y' : ℕ → E} (hy : ∀ i < 2 * (M + 1), P (y i) (y' i)) :
      cup 1 (e F F') (carryCup p (fun j => F (j + 1)) M) y' =
        cup 1 (e F F') (carryCup p (fun j => F (j + 1)) M) y := by
    simp only [cup, e, carryCup, carryOf]
    rw [hP 0 _ _ _ _ (hy 0 (by omega)) (hy 1 (by omega)),
      hP' 0 _ _ _ _ (hy 0 (by omega)) (hy 1 (by omega))]
    refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
    have hj' := mem_range.mp hj
    rw [hP _ _ _ _ _ (hy (1 + 2 * j) (by omega)) (hy (1 + (2 * j + 1)) (by omega)),
      hP _ _ _ _ _ (hy (1 + (2 * j + 1)) (by omega)) (hy (1 + (2 * j + 2)) (by omega)),
      hP _ _ _ _ _ (hy (1 + 2 * j) (by omega)) (hy (1 + (2 * j + 2)) (by omega))]
  induction M, hM using Nat.le_induction generalizing F F' with
  | base =>
    refine ⟨cup 1 (e F F') (carryCup p (fun j => F (j + 1)) 0), fun x => ?_,
      fun P hP hP' y y' hy => hcupInv hP hP' hy⟩
    have := hfirst h h' 0 x
    simp only [carryCup_zero, mul_one] at this
    simp only [carryCup, prod_range_one, carryCup_zero]
    exact this.symm
  | succ M hM ih =>
    obtain ⟨κ, hκ, hκP⟩ := ih (F := fun j => F (j + 1)) (F' := fun j => F' (j + 1))
      (fun j => h (j + 1)) fun j => h' (j + 1)
    refine ⟨fun x => cup 1 (e F F') (carryCup p (fun j => F (j + 1)) M) x +
      cup 2 (fun x : ℕ → E => carryOf p (F' 0) (x 0) (x 1) (x 2)) κ x, fun x => ?_,
      fun P hP hP' y y' hy => ?_⟩
    · rw [alternatingSum_add]
      simp only
      rw [hfirst h h', show 2 * (M + 1) + 1 = 2 + 1 + 2 * M by ring,
        alternatingSum_cup _ _ _ _ (carryOf_congr (F' 0)), alternatingSum_carryOf (h' 0), ← hκ,
        carryCup_succ, carryCup_succ]
      simp only [cup]
      ring
    · simp only
      rw [hcupInv hP hP' hy]
      congr 1
      simp only [cup, carryOf]
      rw [hP' _ _ _ _ _ (hy 0 (by omega)) (hy 1 (by omega)),
        hP' _ _ _ _ _ (hy 1 (by omega)) (hy 2 (by omega)),
        hP' _ _ _ _ _ (hy 0 (by omega)) (hy 2 (by omega)),
        hκP P (fun j => hP (j + 1)) (fun j => hP' (j + 1)) (fun m => y (2 + m))
          (fun m => y' (2 + m)) fun i hi => hy (2 + i) (by omega)]

/-- The lift of the label differences by the representatives in `{0, …, p - 1}`. -/
def valLift (ℓ : E → ZMod p) (u x : E) : ℤ := ((ℓ u - ℓ x).val : ℤ)

theorem isLift_valLift (ℓ : E → ZMod p) : IsLift ℓ (valLift ℓ) := fun u x => by
  simp [valLift]

theorem carryOf_valLift (ℓ : E → ZMod p) (u x y : E) :
    carryOf p (valLift ℓ) u x y = carry (ℓ u) (ℓ x) (ℓ y) := by
  have hle : (ℓ u - ℓ y).val ≤ (ℓ u - ℓ x).val + (ℓ x - ℓ y).val := by
    have := ZMod.val_add_le (ℓ u - ℓ x) (ℓ x - ℓ y)
    rwa [sub_add_sub_cancel] at this
  rw [carryOf, carry, ← Int.cast_natCast (R := ZMod p)]
  congr 1
  rw [Int.natCast_div, Nat.cast_sub hle]
  simp [valLift]

/-- The cup product for the lifts by representatives is the product of carries of the labels. -/
theorem carryCup_eq_carryProduct {n : ℕ} (ℓ : E → ZMod p) (c : Fin n → ZMod p) (x : ℕ → E)
    (hx : ∀ i ≤ n, ℓ (x i) = rootedLabel c i) :
    carryCup p (fun _ => valLift ℓ) (n / 2) x = carryProduct c := by
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [carryOf_valLift, hx _ (by omega), hx _ (by omega), hx _ (by omega)]

end TopComb.TverbergNumbers
