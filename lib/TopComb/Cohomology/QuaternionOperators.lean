module

public import TopComb.Cohomology.BorelEulerFree
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Restricting the four-periodic quaternion complex to its central involution

For the quaternion group of order eight, write I and J for its two generators
and Z for their common square. Only the successive zero composites of the
periodic differentials and an explicit comparison with the cyclic resolution
are needed. Columns zero and three have one coordinate, stored as the first
of a pair. The comparison in every column except zero has augmentation zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler

abbrev Q := QuaternionGroup 2

def qi : Q := .a 1
def qj : Q := .xa 0
def qz : Q := .a 2

/-- Columns modulo four, starting with the augmentation column. -/
inductive Column
  | a | b | c | d

def Column.next : Column → Column
  | .a => .b
  | .b => .c
  | .c => .d
  | .d => .a

def Column.index : Column → ℕ
  | .a => 0
  | .b => 1
  | .c => 2
  | .d => 3

theorem Column.index_next (s : Column) : s.next.index ≡ s.index + 1 [MOD 4] := by
  cases s <;> decide

variable {X : Type} [TopologicalSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
  {n : ℕ}

abbrev Co (X : Type) [TopologicalSpace X] := Cc 2 (TopCat.of X)

/-- Left action on cochains by pullback under inverse translation. -/
def actQ (g : Q) (v : Co X n) : Co X n :=
  pbC (TopCat.ofHom ⟨(g⁻¹ • ·), continuous_const_smul g⁻¹⟩) v

theorem act_add (g : Q) (v w : Co X n) : actQ g (v + w) = actQ g v + actQ g w :=
  pbC_add _ _ _

theorem act_zero (g : Q) : actQ g (0 : Co X n) = 0 := pbC_zero _

theorem act_d (g : Q) (v : Co X n) : actQ g (dC v) = dC (actQ g v) := pbC_dC _ _

theorem act_one (v : Co X n) : actQ 1 v = v := by
  unfold actQ
  rw [show TopCat.ofHom (⟨((1 : Q)⁻¹ • ·), continuous_const_smul _⟩ : C(X,X)) = 𝟙 _ from
      TopCat.ext fun x => by simp]
  exact cochain_ext fun σ => by rw [val_pbC,CategoryTheory.Functor.map_id]; rfl

theorem act_mul (g h : Q) (v : Co X n) : actQ g (actQ h v) = actQ (g*h) v := by
  unfold actQ
  rw [pbC_comp]
  congr 1
  exact TopCat.ext fun x => by
    change h⁻¹ • (g⁻¹ • x) = (g * h)⁻¹ • x
    rw [mul_inv_rev, mul_smul]

omit [MulAction Q X] [ContinuousConstSMul Q X] in
theorem twice (x : Co X n) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

omit [MulAction Q X] [ContinuousConstSMul Q X] in
theorem twice_add (x y : Co X n) : x + (x + y) = y := by rw [← add_assoc,twice,zero_add]

def step (g : Q) (x : Co X n) := x + actQ g x

/-- Comparison with the one-periodic complex of the central involution. -/
def restrictQ (s : Column) (v : Co X n × Co X n) : Co X n :=
  match s with
  | .a => v.1
  | .b => step qi v.1
  | .c => step qj v.1 + actQ qz (step qi v.2)
  | .d => step qi v.1 + step qi (actQ (qi*qj) v.1)

/-- The four differentials over the quaternion group ring. -/
def horizontal (s : Column) (v : Co X n × Co X n) : Co X n × Co X n :=
  match s with
  | .a => (step qi v.1, step qj v.1)
  | .b => (step qi v.1 + step qj v.2, step (qi*qj) v.1 + step qi v.2)
  | .c => (step qi v.1 + step (qi*qj) v.2, 0)
  | .d => (step qz (restrictQ .d v), 0)

/-- The vertical singular coboundary, applied in both coordinates. -/
def vertical (v : Co X n × Co X n) : Co X (n+1) × Co X (n+1) := (dC v.1,dC v.2)

theorem vertical_horizontal (s : Column) (v : Co X n × Co X n) :
    vertical (horizontal s v) = horizontal s (vertical v) := by
  cases s <;> simp only [vertical,horizontal,restrictQ,step,dC_add,← act_d,dC_zero]

theorem vertical_restrict (s : Column) (v : Co X n × Co X n) :
    dC (restrictQ s v) = restrictQ s (vertical v) := by
  cases s <;> simp only [vertical,restrictQ,step,dC_add,← act_d]

theorem horizontal_zero (s : Column) : horizontal s (0 : Co X n × Co X n) = 0 := by
  cases s <;> simp [horizontal,restrictQ,step,act_zero]

set_option maxHeartbeats 1600000 in
theorem operator_identities (s : Column) (v : Co X n × Co X n) :
    horizontal s.next (horizontal s v) = 0 ∧
      restrictQ s.next (horizontal s v) = step qz (restrictQ s v) := by
  cases s <;> simp only [Column.next,horizontal,restrictQ,step,act_add,act_mul,act_one,
    show qi * qi = qz by decide,
    show qi * qz = (qz*qi) by decide,
    show qi * (qz*qi) = 1 by decide,
    show qi * (qi*qj) = (qz*qj) by decide,
    show qi * (qz*qj) = (qz*(qi*qj)) by decide,
    show qi * (qz*(qi*qj)) = qj by decide,
    show qz * qz = 1 by decide,
    show qz * (qz*qi) = qi by decide,
    show qz * (qz*qj) = qj by decide,
    show qj * qi = (qz*(qi*qj)) by decide,
    show qj * qz = (qz*qj) by decide,
    show qj * (qz*qi) = (qi*qj) by decide,
    show qj * qj = qz by decide,
    show qj * (qi*qj) = qi by decide,
    show qj * (qz*qj) = 1 by decide,
    show qj * (qz*(qi*qj)) = (qz*qi) by decide,
    show (qi*qj) * qi = qj by decide,
    show (qi*qj) * (qi*qj) = qz by decide,
    Prod.mk_eq_zero]
  all_goals simp only [add_comm, add_left_comm, twice, twice_add, add_zero,
    and_self]

end TopComb.QuaternionAction
