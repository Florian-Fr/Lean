module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-!
# Cochain complexes with an action of a cyclic group, and their equivariant cohomology

Let `C` be a cyclic group of order `p` that acts on a cochain complex `M⁰ → M¹ → …` of modules, `T`
the action of a generator and `N = ∑ Tⁱ`. The equivariant cohomology `H*(C; M)` is the cohomology of
the total complex over the periodic resolution of `C`: a cochain of degree `n` is a family of
elements `A m` of `Mᵐ`, `m ≤ n`, and the differential is made of `d` and of the maps `T − 1` and `N`
in turn. This file treats this total complex in an elementary way.

* `WreathPower.CyclicComplex`: the complexes with an action.
* `WreathPower.CyclicComplex.IsCocycle`, `WreathPower.CyclicComplex.IsCob`: the cocycles and the
  coboundaries of the total complex. The periodicity `H^n(C; M) → H^{n+2}(C; M)` is the identity on
  families (`IsCocycle.add_two`).
* `WreathPower.CyclicComplex.isCob_of_exactAt`: if `M` is exact, so is the total complex, and
  `WreathPower.CyclicComplex.Hom.IsQuasiIso.isCob_of_family`,
  `WreathPower.CyclicComplex.Hom.IsQuasiIso.exists_isCocycle`: an equivariant map that induces
  isomorphisms in cohomology induces isomorphisms in equivariant cohomology.
* `WreathPower.CyclicComplex.exists_isCob_sub_single`: if the columns are exact, then every class is
  the class of an invariant cocycle of `Mⁿ`.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

/-- **A cochain complex with an action of the cyclic group of order `p`**; `rot` is the action of a
generator. -/
structure CyclicComplex (F : Type) [CommRing F] (p : ℕ) where
  /-- The module in degree `m`. -/
  obj : ℕ → Type
  [addCommGroup : ∀ m, AddCommGroup (obj m)]
  [module : ∀ m, Module F (obj m)]
  /-- The differential. -/
  d : ∀ m, obj m →ₗ[F] obj (m + 1)
  d_d : ∀ {m : ℕ} (x : obj m), d (m + 1) (d m x) = 0
  /-- The action of a generator. -/
  rot : ∀ m, Module.End F (obj m)
  rot_pow : ∀ m, rot m ^ p = 1
  rot_d : ∀ {m : ℕ} (x : obj m), rot (m + 1) (d m x) = d m (rot m x)

attribute [instance] CyclicComplex.addCommGroup CyclicComplex.module

namespace CyclicComplex

variable {F : Type} [CommRing F] {p : ℕ} (M : CyclicComplex F p)

/-- **The norm** `N = ∑ Tⁱ`. -/
def norm (m : ℕ) : Module.End F (M.obj m) := ∑ i ∈ range p, M.rot m ^ i

/-- **The maps of the periodic resolution**: `N` for even and `T − 1` for odd indices. -/
def op (j m : ℕ) : Module.End F (M.obj m) := if Even j then M.norm m else M.rot m - 1

variable {M}

theorem op_of_even {j : ℕ} (h : Even j) (m : ℕ) : M.op j m = M.norm m := ite_eq_left h

theorem op_of_not_even {j : ℕ} (h : ¬ Even j) (m : ℕ) : M.op j m = M.rot m - 1 := ite_eq_right h

theorem op_congr {i j : ℕ} (h : Even i ↔ Even j) (m : ℕ) : M.op i m = M.op j m := if_congr h rfl rfl

theorem op_add_two (j m : ℕ) : M.op (j + 2) m = M.op j m :=
  op_congr (by simp [Nat.even_add]) m

theorem op_one (m : ℕ) : M.op 1 m = M.rot m - 1 := op_of_not_even (by simp) m

theorem rot_sub_one_mul_norm (m : ℕ) : (M.rot m - 1) * M.norm m = 0 := by
  rw [norm, mul_geom_sum, M.rot_pow, sub_self]

theorem norm_mul_rot_sub_one (m : ℕ) : M.norm m * (M.rot m - 1) = 0 := by
  rw [norm, geom_sum_mul, M.rot_pow, sub_self]

theorem op_mul_op {i j : ℕ} (h : Even i ↔ ¬ Even j) (m : ℕ) : M.op i m * M.op j m = 0 := by
  by_cases hi : Even i
  · rw [op_of_even hi, op_of_not_even (h.1 hi), norm_mul_rot_sub_one]
  · rw [op_of_not_even hi, op_of_even (not_not.1 fun hj => hi (h.2 hj)), rot_sub_one_mul_norm]

theorem op_op {i j : ℕ} (h : Even i ↔ ¬ Even j) {m : ℕ} (x : M.obj m) :
    M.op i m (M.op j m x) = 0 :=
  LinearMap.congr_fun (op_mul_op h m) x

/-- A linear map that commutes with the actions commutes with the maps of the resolution. -/
theorem map_op {N : CyclicComplex F p} {m n : ℕ} (f : M.obj m →ₗ[F] N.obj n)
    (hf : ∀ x, f (M.rot m x) = N.rot n (f x)) (j : ℕ) (x : M.obj m) :
    f (M.op j m x) = N.op j n (f x) := by
  have h : ∀ i, f ((M.rot m ^ i) x) = (N.rot n ^ i) (f x) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, hf, ih]; rfl
  by_cases hj : Even j
  · rw [op_of_even hj, op_of_even hj, norm, norm, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact sum_congr rfl fun i _ => h i
  · rw [op_of_not_even hj, op_of_not_even hj, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, hf]
    rfl

theorem op_d (j : ℕ) {m : ℕ} (x : M.obj m) : M.op j (m + 1) (M.d m x) = M.d m (M.op j m x) :=
  (map_op (M.d m) (fun x => (M.rot_d x).symm) j x).symm

variable (M)

/-! ### The total complex -/

/-- **The coboundaries** of degree `m`; in degree `0` only `0`. -/
def cob : ∀ m, Submodule F (M.obj m)
  | 0 => ⊥
  | m + 1 => LinearMap.range (M.d m)

/-- **The cocycles of the total complex** of degree `n`. -/
structure IsCocycle (n : ℕ) (A : ∀ m, M.obj m) : Prop where
  eq_zero : ∀ m, n < m → A m = 0
  op_zero : M.op (n + 1) 0 (A 0) = 0
  d_eq : ∀ m ≤ n, M.d m (A m) = M.op (n - m) (m + 1) (A (m + 1))

/-- **The differential of the total complex**, from the families of degree `n - 1` to those of
degree `n`. -/
def total (n : ℕ) (B : ∀ m, M.obj m) : ∀ m, M.obj m
  | 0 => M.op n 0 (B 0)
  | m + 1 => M.d m (B m) + M.op (n - (m + 1)) (m + 1) (B (m + 1))

/-- **The coboundaries of the total complex** of degree `n`. -/
def IsCob (n : ℕ) (A : ∀ m, M.obj m) : Prop :=
  ∃ B : ∀ m, M.obj m, (∀ m, n ≤ m → B m = 0) ∧ A = M.total n B

variable {M}

theorem mem_cob_zero {x : M.obj 0} : x ∈ M.cob 0 ↔ x = 0 := Submodule.mem_bot F

theorem mem_cob_succ {m : ℕ} {x : M.obj (m + 1)} : x ∈ M.cob (m + 1) ↔ ∃ y, M.d m y = x :=
  LinearMap.mem_range

theorem d_eq_zero_of_mem_cob {m : ℕ} {x : M.obj m} (h : x ∈ M.cob m) : M.d m x = 0 := by
  cases m with
  | zero => rw [mem_cob_zero.1 h, map_zero]
  | succ m =>
    obtain ⟨y, rfl⟩ := mem_cob_succ.1 h
    exact M.d_d y

theorem op_mem_cob (j : ℕ) {m : ℕ} {x : M.obj m} (h : x ∈ M.cob m) : M.op j m x ∈ M.cob m := by
  cases m with
  | zero => rw [mem_cob_zero.1 h, map_zero]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨y, rfl⟩ := mem_cob_succ.1 h
    exact ⟨M.op j m y, (op_d j y).symm⟩

theorem total_add (n : ℕ) (B B' : ∀ m, M.obj m) :
    M.total n (B + B') = M.total n B + M.total n B' := by
  funext m
  cases m with
  | zero => exact map_add _ _ _
  | succ m =>
    change M.d m (B m + B' m) + M.op _ _ (B (m + 1) + B' (m + 1)) =
      M.d m (B m) + M.op _ _ (B (m + 1)) + (M.d m (B' m) + M.op _ _ (B' (m + 1)))
    rw [map_add, map_add]
    abel

theorem total_smul (n : ℕ) (r : F) (B : ∀ m, M.obj m) : M.total n (r • B) = r • M.total n B := by
  funext m
  cases m with
  | zero => exact map_smul _ _ _
  | succ m =>
    change M.d m (r • B m) + M.op _ _ (r • B (m + 1)) = r • (M.d m (B m) + M.op _ _ (B (m + 1)))
    rw [map_smul, map_smul, smul_add]

theorem isCob_total {n : ℕ} {B : ∀ m, M.obj m} (h : ∀ m, n ≤ m → B m = 0) :
    M.IsCob n (M.total n B) :=
  ⟨B, h, rfl⟩

theorem isCob_zero (n : ℕ) : M.IsCob n 0 := by
  refine ⟨0, fun _ _ => rfl, funext fun m => ?_⟩
  cases m with
  | zero => exact (map_zero _).symm
  | succ m =>
    change 0 = M.d m 0 + M.op _ _ 0
    rw [map_zero, map_zero, add_zero]

theorem IsCob.add {n : ℕ} {A A' : ∀ m, M.obj m} (h : M.IsCob n A) (h' : M.IsCob n A') :
    M.IsCob n (A + A') := by
  obtain ⟨B, hB, rfl⟩ := h
  obtain ⟨B', hB', rfl⟩ := h'
  refine ⟨B + B', fun m hm => ?_, (total_add n B B').symm⟩
  rw [Pi.add_apply, hB m hm, hB' m hm, add_zero]

theorem IsCob.smul {n : ℕ} {A : ∀ m, M.obj m} (r : F) (h : M.IsCob n A) : M.IsCob n (r • A) := by
  obtain ⟨B, hB, rfl⟩ := h
  refine ⟨r • B, fun m hm => ?_, (total_smul n r B).symm⟩
  rw [Pi.smul_apply, hB m hm, smul_zero]

theorem IsCob.neg {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCob n A) : M.IsCob n (-A) := by
  rw [← neg_one_smul F A]
  exact h.smul _

theorem IsCob.sub {n : ℕ} {A A' : ∀ m, M.obj m} (h : M.IsCob n A) (h' : M.IsCob n A') :
    M.IsCob n (A - A') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

/-- A family that differs from a coboundary by a coboundary is a coboundary. -/
theorem IsCob.of_sub {n : ℕ} {A A' : ∀ m, M.obj m} (h : M.IsCob n (A - A')) (h' : M.IsCob n A') :
    M.IsCob n A := by
  rw [← sub_add_cancel A A']
  exact h.add h'

theorem IsCob.sum {n : ℕ} {ι : Type*} {s : Finset ι} {A : ι → ∀ m, M.obj m}
    (h : ∀ i ∈ s, M.IsCob n (A i)) : M.IsCob n (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact isCob_zero n
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem IsCob.apply_eq_zero {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCob n A) {m : ℕ} (hm : n < m) :
    A m = 0 := by
  obtain ⟨B, hB, rfl⟩ := h
  cases m with
  | zero => omega
  | succ m =>
    change M.d m (B m) + M.op _ _ (B (m + 1)) = 0
    rw [hB m (by omega), hB (m + 1) (by omega), map_zero, map_zero, add_zero]

/-- The top component of a coboundary is a coboundary. -/
theorem IsCob.apply_top {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCob n A) : A n ∈ M.cob n := by
  obtain ⟨B, hB, rfl⟩ := h
  cases n with
  | zero =>
    change M.op _ _ (B 0) ∈ _
    rw [hB 0 le_rfl, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    change M.d n (B n) + M.op _ _ (B (n + 1)) ∈ _
    rw [hB (n + 1) le_rfl, map_zero, add_zero]
    exact ⟨_, rfl⟩

theorem IsCocycle.sub {n : ℕ} {A A' : ∀ m, M.obj m} (h : M.IsCocycle n A) (h' : M.IsCocycle n A') :
    M.IsCocycle n (A - A') where
  eq_zero m hm := by rw [Pi.sub_apply, h.eq_zero m hm, h'.eq_zero m hm, sub_zero]
  op_zero := by rw [Pi.sub_apply, map_sub, h.op_zero, h'.op_zero, sub_zero]
  d_eq m hm := by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, map_sub, h.d_eq m hm, h'.d_eq m hm]

theorem isCocycle_total {n : ℕ} {B : ∀ m, M.obj m} (h : ∀ m, n ≤ m → B m = 0) :
    M.IsCocycle n (M.total n B) where
  eq_zero m hm := (isCob_total h).apply_eq_zero hm
  op_zero := op_op (by rw [Nat.even_add_one]) _
  d_eq m hm := by
    have key : M.d m (M.total n B m) = M.d m (M.op (n - m) m (B m)) := by
      cases m with
      | zero => rfl
      | succ m =>
        change M.d (m + 1) (M.d m (B m) + _) = _
        rw [map_add, M.d_d, zero_add]
    rw [key, ← op_d]
    change _ = M.op (n - m) (m + 1) (M.d m (B m) + M.op (n - (m + 1)) (m + 1) (B (m + 1)))
    rw [map_add]
    rcases Nat.lt_or_ge m n with h1 | h1
    · rw [op_op (i := n - m) (j := n - (m + 1)), add_zero]
      rw [show n - m = n - (m + 1) + 1 by omega, Nat.even_add_one]
    · rw [h (m + 1) (by omega), map_zero, map_zero, add_zero]

theorem IsCob.isCocycle {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCob n A) : M.IsCocycle n A := by
  obtain ⟨B, hB, rfl⟩ := h
  exact isCocycle_total hB

/-- The top component of a cocycle is a cocycle. -/
theorem IsCocycle.d_top {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCocycle n A) : M.d n (A n) = 0 := by
  rw [h.d_eq n le_rfl, h.eq_zero (n + 1) (by omega), map_zero]

/-- **The periodicity**: a cocycle of degree `n` is a cocycle of degree `n + 2`. -/
theorem IsCocycle.add_two {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCocycle n A) :
    M.IsCocycle (n + 2) A where
  eq_zero m hm := h.eq_zero m (by omega)
  op_zero := by
    rw [show n + 2 + 1 = n + 1 + 2 by omega, op_add_two]
    exact h.op_zero
  d_eq m hm := by
    rcases Nat.lt_or_ge n m with h1 | h1
    · rw [h.eq_zero m h1, h.eq_zero (m + 1) (by omega), map_zero, map_zero]
    · rw [show n + 2 - m = n - m + 2 by omega, op_add_two]
      exact h.d_eq m h1

theorem IsCob.add_two {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCob n A) : M.IsCob (n + 2) A := by
  obtain ⟨B, hB, rfl⟩ := h
  refine ⟨B, fun m hm => hB m (by omega), funext fun m => ?_⟩
  cases m with
  | zero => change M.op n 0 _ = M.op (n + 2) 0 _; rw [op_add_two]
  | succ m =>
    change _ + M.op _ _ (B (m + 1)) = _ + M.op _ _ (B (m + 1))
    refine congrArg _ ?_
    rcases Nat.lt_or_ge m n with h1 | h1
    · rw [show n + 2 - (m + 1) = n - (m + 1) + 2 by omega, op_add_two]
    · rw [hB (m + 1) (by omega), map_zero, map_zero]

/-! ### Families with one component -/

theorem total_single (n k : ℕ) (b : M.obj k) (m : ℕ) : M.total n (Pi.single k b) m =
    if h : m = k then h ▸ M.op (n - k) k b
      else if h : m = k + 1 then h ▸ M.d k b else 0 := by
  cases m with
  | zero =>
    change M.op n 0 (Pi.single k b 0) = _
    by_cases h : 0 = k
    · subst h
      rw [dite_eq_left rfl, Pi.single_eq_same]
      rfl
    · rw [dite_eq_right h, dite_eq_right (by omega), Pi.single_eq_of_ne h, map_zero]
  | succ m =>
    change M.d m (Pi.single k b m) + M.op _ _ (Pi.single k b (m + 1)) = _
    by_cases h : m + 1 = k
    · subst h
      rw [dite_eq_left rfl, Pi.single_eq_same, Pi.single_eq_of_ne (by omega), map_zero, zero_add]
    · rw [dite_eq_right h, Pi.single_eq_of_ne h, map_zero, add_zero]
      by_cases h' : m = k
      · subst h'
        rw [dite_eq_left rfl, Pi.single_eq_same]
      · rw [dite_eq_right (by omega), Pi.single_eq_of_ne h', map_zero]

theorem total_single_self (n k : ℕ) (b : M.obj k) :
    M.total n (Pi.single k b) k = M.op (n - k) k b := by
  rw [total_single, dite_eq_left rfl]

theorem total_single_succ (n k : ℕ) (b : M.obj k) :
    M.total n (Pi.single k b) (k + 1) = M.d k b := by
  rw [total_single, dite_eq_right (by omega), dite_eq_left rfl]

theorem total_single_of_ne (n k : ℕ) (b : M.obj k) {m : ℕ} (h : m ≠ k) (h' : m ≠ k + 1) :
    M.total n (Pi.single k b) m = 0 := by
  rw [total_single, dite_eq_right h, dite_eq_right h']

theorem isCob_total_single {n k : ℕ} (h : k < n) (b : M.obj k) :
    M.IsCob n (M.total n (Pi.single k b)) :=
  isCob_total fun _ hm => Pi.single_eq_of_ne (by omega) _

/-- An invariant cocycle of `Mⁿ` as a cocycle of the total complex. -/
theorem isCocycle_single {n : ℕ} {a : M.obj n} (hd : M.d n a = 0) (hT : M.op 1 n a = 0) :
    M.IsCocycle n (Pi.single n a) where
  eq_zero m hm := Pi.single_eq_of_ne (by omega) _
  op_zero := by
    cases n with
    | zero => rw [Pi.single_eq_same]; exact hT
    | succ n => rw [Pi.single_eq_of_ne (by omega), map_zero]
  d_eq m hm := by
    rcases Nat.lt_or_ge m n with h | h
    · rw [Pi.single_eq_of_ne (by omega), map_zero]
      rcases Nat.lt_or_ge (m + 1) n with h' | h'
      · rw [Pi.single_eq_of_ne (by omega), map_zero]
      · obtain rfl : n = m + 1 := by omega
        rw [Pi.single_eq_same, show m + 1 - m = 1 by omega, hT]
    · obtain rfl : m = n := by omega
      rw [Pi.single_eq_same, hd, Pi.single_eq_of_ne (by omega), map_zero]

/-- The coboundary of an invariant element of `Mⁿ` as a coboundary of the total complex. -/
theorem isCob_single_d {n : ℕ} {a : M.obj n} (hT : M.op 1 n a = 0) :
    M.IsCob (n + 1) (Pi.single (n + 1) (M.d n a)) := by
  refine ⟨Pi.single n a, fun m hm => Pi.single_eq_of_ne (by omega) _, funext fun m => ?_⟩
  rcases eq_or_ne m n with rfl | h
  · rw [total_single_self, Nat.add_sub_cancel_left, hT, Pi.single_eq_of_ne (by omega)]
  · rcases eq_or_ne m (n + 1) with rfl | h'
    · rw [total_single_succ, Pi.single_eq_same]
    · rw [total_single_of_ne _ _ _ h h', Pi.single_eq_of_ne h']

/-! ### Clearing components from the top -/

/-- **The complex is exact in degree `m`.** -/
def ExactAt (M : CyclicComplex F p) (m : ℕ) : Prop := ∀ x : M.obj m, M.d m x = 0 → x ∈ M.cob m

/-- **Clearing the top component**: if the components of a cocycle beyond `k` vanish and the
component `k` is a coboundary, then the cocycle can be changed by a coboundary such that the
components from `k` on vanish. -/
theorem IsCocycle.exists_clear {n k : ℕ} {A : ∀ m, M.obj m} (hA : M.IsCocycle n A)
    (h : ∀ m, k < m → A m = 0) (hk : A k ∈ M.cob k) :
    ∃ A', M.IsCocycle n A' ∧ M.IsCob n (A - A') ∧ (∀ m, k ≤ m → A' m = 0) ∧
      ∀ m, m + 1 < k → A' m = A m := by
  rcases Nat.lt_or_ge n k with hn | hn
  · refine ⟨A, hA, by rw [sub_self]; exact isCob_zero n, fun m hm => hA.eq_zero m (by omega),
      fun _ _ => rfl⟩
  cases k with
  | zero =>
    refine ⟨A, hA, by rw [sub_self]; exact isCob_zero n, fun m hm => ?_, fun _ _ => rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · exact mem_cob_zero.1 hk
    · exact h m hm'
  | succ k =>
    obtain ⟨b, hb⟩ := mem_cob_succ.1 hk
    have hc := isCob_total_single (n := n) (by omega : k < n) b
    refine ⟨A - M.total n (Pi.single k b), hA.sub hc.isCocycle, by rwa [sub_sub_cancel],
      fun m hm => ?_, fun m hm => ?_⟩
    · rcases hm.eq_or_lt with rfl | hm'
      · rw [Pi.sub_apply, total_single_succ, hb, sub_self]
      · rw [Pi.sub_apply, total_single_of_ne _ _ _ (by omega) (by omega), sub_zero, h m hm']
    · rw [Pi.sub_apply, total_single_of_ne _ _ _ (by omega) (by omega), sub_zero]

/-- The component of the largest degree is a cocycle. -/
theorem IsCocycle.d_eq_zero_of_top {n k : ℕ} {A : ∀ m, M.obj m} (hA : M.IsCocycle n A)
    (h : ∀ m, k < m → A m = 0) : M.d k (A k) = 0 := by
  rcases Nat.lt_or_ge n k with hn | hn
  · rw [hA.eq_zero k hn, map_zero]
  · rw [hA.d_eq k hn, h (k + 1) (by omega), map_zero]

/-- If `M` is exact in the degrees beyond `q`, the components of a cocycle beyond `q` can be
cleared. -/
theorem IsCocycle.exists_clear_above {n q : ℕ} (hM : ∀ m, q < m → M.ExactAt m)
    {A : ∀ m, M.obj m} (hA : M.IsCocycle n A) :
    ∃ A', M.IsCocycle n A' ∧ M.IsCob n (A - A') ∧ ∀ m, q < m → A' m = 0 := by
  have key : ∀ k A, M.IsCocycle n A → (∀ m, q + k < m → A m = 0) →
      ∃ A', M.IsCocycle n A' ∧ M.IsCob n (A - A') ∧ ∀ m, q < m → A' m = 0 := by
    intro k
    induction k with
    | zero => exact fun A hA h => ⟨A, hA, by rw [sub_self]; exact isCob_zero n, h⟩
    | succ k ih =>
      intro A hA h
      obtain ⟨A₁, h₁, h₂, h₃, -⟩ := hA.exists_clear h (hM _ (by omega) _ (hA.d_eq_zero_of_top h))
      obtain ⟨A₂, h₄, h₅, h₆⟩ := ih A₁ h₁ fun m hm => h₃ m (by omega)
      refine ⟨A₂, h₄, ?_, h₆⟩
      rw [← sub_add_sub_cancel A A₁ A₂]
      exact h₂.add h₅
  exact key n A hA fun m hm => hA.eq_zero m (by omega)

/-- If `M` is exact in the degrees below `q`, then a cocycle without components from `q` on is a
coboundary. -/
theorem IsCocycle.isCob_of_below {n q : ℕ} (hM : ∀ m, m < q → M.ExactAt m)
    {A : ∀ m, M.obj m} (hA : M.IsCocycle n A) (h : ∀ m, q ≤ m → A m = 0) : M.IsCob n A := by
  induction q generalizing A with
  | zero =>
    rw [show A = 0 from funext fun m => h m (Nat.zero_le m)]
    exact isCob_zero n
  | succ q ih =>
    obtain ⟨A₁, h₁, h₂, h₃, -⟩ := hA.exists_clear (k := q) (fun m hm => h m (by omega))
      (hM q (by omega) _ (hA.d_eq_zero_of_top fun m hm => h m (by omega)))
    exact h₂.of_sub (ih (fun m hm => hM m (by omega)) h₁ h₃)

/-- **If `M` is exact, so is the total complex.** -/
theorem isCob_of_exactAt (hM : ∀ m, M.ExactAt m) {n : ℕ} {A : ∀ m, M.obj m}
    (hA : M.IsCocycle n A) : M.IsCob n A :=
  hA.isCob_of_below (q := n + 1) (fun m _ => hM m) fun m hm => hA.eq_zero m (by omega)

/-! ### Clearing components from the bottom -/

/-- **Exact columns.** Let `K` be a family of submodules that is preserved by the differential and
the action such that the periodic resolution of `K` is exact. Then every cocycle with values in `K`
differs from an invariant cocycle in `Kⁿ` by a coboundary. -/
theorem exists_isCob_sub_single (K : ∀ m, Submodule F (M.obj m))
    (hd : ∀ m, ∀ x ∈ K m, M.d m x ∈ K (m + 1))
    (hK : ∀ j m, ∀ x ∈ K m, M.op (j + 1) m x = 0 → ∃ y ∈ K m, x = M.op j m y)
    {n : ℕ} {A : ∀ m, M.obj m} (hA : M.IsCocycle n A) (hAK : ∀ m, A m ∈ K m) :
    ∃ a ∈ K n, M.d n a = 0 ∧ M.op 1 n a = 0 ∧ M.IsCob n (A - Pi.single n a) := by
  have key : ∀ k, ∀ A, M.IsCocycle n A → (∀ m, A m ∈ K m) → (∀ m, m + k < n → A m = 0) →
      ∃ a ∈ K n, M.d n a = 0 ∧ M.op 1 n a = 0 ∧ M.IsCob n (A - Pi.single n a) := by
    intro k
    induction k with
    | zero =>
      intro A hA hAK h
      refine ⟨A n, hAK n, hA.d_top, ?_, ?_⟩
      · cases n with
        | zero => exact hA.op_zero
        | succ n =>
          have h1 := hA.d_eq n (by omega)
          rw [h n (by omega), map_zero, show n + 1 - n = 1 by omega] at h1
          exact h1.symm
      · rw [show A = Pi.single n (A n) from funext fun m => ?_]
        · rw [Pi.single_eq_same, sub_self]
          exact isCob_zero n
        · rcases lt_trichotomy m n with hm | rfl | hm
          · rw [h m (by omega), Pi.single_eq_of_ne (by omega)]
          · rw [Pi.single_eq_same]
          · rw [hA.eq_zero m hm, Pi.single_eq_of_ne (by omega)]
    | succ k ih =>
      intro A hA hAK h
      rcases Nat.lt_or_ge k n with hk | hk
      swap
      · exact ih A hA hAK fun m hm => absurd hm (by omega)
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hk
      have h1 : M.op (k + 1 + 1) l (A l) = 0 := by
        cases l with
        | zero =>
          have := hA.op_zero
          rwa [show k + 0 + 1 = k + 1 by omega] at this
        | succ l =>
          have h2 := hA.d_eq l (by omega)
          rw [h l (by omega), map_zero, show k + (l + 1) + 1 - l = k + 1 + 1 by omega] at h2
          exact h2.symm
      obtain ⟨y, hy, hy'⟩ := hK (k + 1) l (A l) (hAK l) h1
      have hc := isCob_total_single (n := k + l + 1) (by omega : l < k + l + 1) y
      have hs : ∀ m, M.total (k + l + 1) (Pi.single l y) m ∈ K m := by
        intro m
        rcases eq_or_ne m l with rfl | hm
        · rw [total_single_self, show k + m + 1 - m = k + 1 by omega, ← hy']
          exact hAK m
        · rcases eq_or_ne m (l + 1) with rfl | hm'
          · rw [total_single_succ]
            exact hd _ _ hy
          · rw [total_single_of_ne _ _ _ hm hm']
            exact Submodule.zero_mem _
      obtain ⟨a, h₁, h₂, h₃, h₄⟩ := ih (A - M.total (k + l + 1) (Pi.single l y))
        (hA.sub hc.isCocycle) (fun m => Submodule.sub_mem _ (hAK m) (hs m)) fun m hm => by
          rcases eq_or_ne m l with rfl | hm'
          · rw [Pi.sub_apply, total_single_self, show k + m + 1 - m = k + 1 by omega, ← hy',
              sub_self]
          · rw [Pi.sub_apply, total_single_of_ne _ _ _ hm' (by omega), h m (by omega), sub_zero]
      refine ⟨a, h₁, h₂, h₃, ?_⟩
      rw [show A - Pi.single (k + l + 1) a = (A - M.total (k + l + 1) (Pi.single l y) -
        Pi.single (k + l + 1) a) + M.total (k + l + 1) (Pi.single l y) by abel]
      exact h₄.add hc
  exact key n A hA hAK fun m hm => absurd hm (by omega)

/-- **Exact columns and coboundaries.** If the periodic resolution of `M` is exact and an element
`a` of `Mⁿ` is a coboundary of the total complex, then `a` is the coboundary of an invariant
element. -/
theorem exists_invariant_of_isCob_single
    (hM : ∀ j m, ∀ x : M.obj m, M.op (j + 1) m x = 0 → ∃ y, x = M.op j m y)
    {n : ℕ} {a : M.obj (n + 1)} (ha : M.IsCob (n + 1) (Pi.single (n + 1) a)) :
    ∃ b, M.op 1 n b = 0 ∧ M.d n b = a := by
  have key : ∀ k, ∀ B : ∀ m, M.obj m, (∀ m, n + 1 ≤ m → B m = 0) →
      Pi.single (n + 1) a = M.total (n + 1) B → (∀ m, m + k < n → B m = 0) →
      ∃ b, M.op 1 n b = 0 ∧ M.d n b = a := by
    intro k
    induction k with
    | zero =>
      intro B hB h h0
      refine ⟨B n, ?_, ?_⟩
      · have h1 := congrFun h n
        rw [Pi.single_eq_of_ne (by omega)] at h1
        cases n with
        | zero => exact h1.symm
        | succ n =>
          change 0 = M.d n (B n) + M.op (n + 1 + 1 - (n + 1)) (n + 1) (B (n + 1)) at h1
          rw [h0 n (by omega), map_zero, zero_add, Nat.add_sub_cancel_left] at h1
          exact h1.symm
      · have h1 := congrFun h (n + 1)
        rw [Pi.single_eq_same] at h1
        change a = M.d n (B n) + M.op _ (n + 1) (B (n + 1)) at h1
        rw [hB (n + 1) le_rfl, map_zero, add_zero] at h1
        exact h1.symm
    | succ k ih =>
      intro B hB h h0
      rcases Nat.lt_or_ge k n with hk | hk
      swap
      · exact ih B hB h fun m hm => absurd hm (by omega)
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hk
      have h1 : M.op (k + 1 + 1) l (B l) = 0 := by
        have h1 := congrFun h l
        rw [Pi.single_eq_of_ne (by omega)] at h1
        cases l with
        | zero =>
          change 0 = M.op (k + 0 + 1 + 1) 0 (B 0) at h1
          rw [show k + 0 + 1 + 1 = k + 1 + 1 by omega] at h1
          exact h1.symm
        | succ l =>
          change 0 = M.d l (B l) + M.op (k + (l + 1) + 1 + 1 - (l + 1)) (l + 1) (B (l + 1)) at h1
          rw [h0 l (by omega), map_zero, zero_add,
            show k + (l + 1) + 1 + 1 - (l + 1) = k + 1 + 1 by omega] at h1
          exact h1.symm
      obtain ⟨y, hy⟩ := hM (k + 1) l (B l) h1
      -- a family of total differential zero
      let E : ∀ m, M.obj m := M.total (k + l + 1) (Pi.single l y)
      have hE : M.IsCob (k + l + 1) E := isCob_total_single (by omega) y
      let E' : ∀ m, M.obj m := fun m => (-1 : F) ^ (m + l) • E m
      have hE' : M.total (k + l + 1 + 1) E' = 0 := by
        have hc := hE.isCocycle
        funext m
        cases m with
        | zero =>
          change M.op (k + l + 1 + 1) 0 ((-1 : F) ^ (0 + l) • E 0) = 0
          rw [map_smul, hc.op_zero, smul_zero]
        | succ m =>
          change M.d m ((-1 : F) ^ (m + l) • E m) + M.op (k + l + 1 + 1 - (m + 1)) (m + 1)
            ((-1 : F) ^ (m + 1 + l) • E (m + 1)) = 0
          rcases Nat.lt_or_ge (k + l + 1) m with hm | hm
          · rw [hc.eq_zero m hm, hc.eq_zero (m + 1) (by omega), smul_zero, smul_zero, map_zero,
              map_zero, add_zero]
          · rw [map_smul, map_smul, hc.d_eq m hm,
              show k + l + 1 + 1 - (m + 1) = k + l + 1 - m by omega, ← add_smul,
              show m + 1 + l = m + l + 1 by omega, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
      have hEl : E' l = B l := by
        change (-1 : F) ^ (l + l) • M.total (k + l + 1) (Pi.single l y) l = B l
        rw [Even.neg_one_pow ⟨l, rfl⟩, one_smul, total_single_self,
          show k + l + 1 - l = k + 1 by omega, hy]
      refine ih (B - E') (fun m hm => ?_) ?_ fun m hm => ?_
      · change B m - (-1 : F) ^ (m + l) • E m = 0
        rw [hB m hm, hE.apply_eq_zero (by omega), smul_zero, sub_zero]
      · have h2 := total_add (k + l + 1 + 1) (B - E') E'
        rw [sub_add_cancel, hE', add_zero] at h2
        rw [h, h2]
      · rcases eq_or_ne m l with rfl | hm'
        · rw [Pi.sub_apply, hEl, sub_self]
        · change B m - (-1 : F) ^ (m + l) • M.total (k + l + 1) (Pi.single l y) m = 0
          rw [h0 m (by omega), total_single_of_ne _ _ _ hm' (by omega), smul_zero, sub_zero]
  obtain ⟨B, hB, h⟩ := ha
  exact key n B hB h fun m hm => absurd hm (by omega)

/-! ### Equivariant maps -/

/-- **Equivariant cochain maps.** -/
structure Hom (M N : CyclicComplex F p) where
  /-- The map in degree `m`. -/
  app : ∀ m, M.obj m →ₗ[F] N.obj m
  app_d : ∀ {m : ℕ} (x : M.obj m), app (m + 1) (M.d m x) = N.d m (app m x)
  app_rot : ∀ {m : ℕ} (x : M.obj m), app m (M.rot m x) = N.rot m (app m x)

section Hom

variable {N : CyclicComplex F p} (φ : Hom M N)

theorem Hom.app_op (j : ℕ) {m : ℕ} (x : M.obj m) : φ.app m (M.op j m x) = N.op j m (φ.app m x) :=
  map_op (φ.app m) φ.app_rot j x

/-- The image of a family. -/
def Hom.family (A : ∀ m, M.obj m) : ∀ m, N.obj m := fun m => φ.app m (A m)

theorem Hom.family_sub (A A' : ∀ m, M.obj m) :
    φ.family (A - A') = φ.family A - φ.family A' :=
  funext fun _ => map_sub _ _ _

theorem Hom.family_single (n : ℕ) (a : M.obj n) :
    φ.family (Pi.single n a) = Pi.single n (φ.app n a) := by
  funext m
  rcases eq_or_ne m n with rfl | h
  · rw [Hom.family, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Hom.family, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

theorem Hom.family_total (n : ℕ) (B : ∀ m, M.obj m) :
    φ.family (M.total n B) = N.total n (φ.family B) := by
  funext m
  cases m with
  | zero => exact φ.app_op n (B 0)
  | succ m =>
    change φ.app (m + 1) (M.d m (B m) + M.op _ _ (B (m + 1))) = _
    rw [map_add, φ.app_d, φ.app_op]
    rfl

theorem Hom.isCocycle {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCocycle n A) :
    N.IsCocycle n (φ.family A) where
  eq_zero m hm := by rw [Hom.family, h.eq_zero m hm, map_zero]
  op_zero := by rw [Hom.family, ← φ.app_op, h.op_zero, map_zero]
  d_eq m hm := by rw [Hom.family, Hom.family, ← φ.app_d, h.d_eq m hm, φ.app_op]

theorem Hom.isCob {n : ℕ} {A : ∀ m, M.obj m} (h : M.IsCob n A) : N.IsCob n (φ.family A) := by
  obtain ⟨B, hB, rfl⟩ := h
  exact ⟨φ.family B, fun m hm => by rw [Hom.family, hB m hm, map_zero], φ.family_total n B⟩

theorem Hom.app_mem_cob {m : ℕ} {x : M.obj m} (h : x ∈ M.cob m) : φ.app m x ∈ N.cob m := by
  cases m with
  | zero => rw [mem_cob_zero.1 h, map_zero]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨y, rfl⟩ := mem_cob_succ.1 h
    exact ⟨φ.app m y, (φ.app_d y).symm⟩

end Hom

/-! ### Quasi-isomorphisms -/

/-- **Maps that induce isomorphisms in cohomology.** -/
structure Hom.IsQuasiIso {N : CyclicComplex F p} (φ : Hom M N) : Prop where
  injective : ∀ {m : ℕ} (x : M.obj m), M.d m x = 0 → φ.app m x ∈ N.cob m → x ∈ M.cob m
  surjective : ∀ {m : ℕ} (y : N.obj m), N.d m y = 0 →
    ∃ x, M.d m x = 0 ∧ y - φ.app m x ∈ N.cob m

section QuasiIso

variable {N : CyclicComplex F p} (φ : Hom M N)

/-- The module `Nᵐ⁻¹`, zero for `m = 0`. -/
def Previous (N : CyclicComplex F p) : ℕ → Type
  | 0 => PUnit
  | m + 1 => N.obj m

instance (N : CyclicComplex F p) : ∀ m, AddCommGroup (Previous N m)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | m + 1 => inferInstanceAs (AddCommGroup (N.obj m))

instance (N : CyclicComplex F p) : ∀ m, Module F (Previous N m)
  | 0 => inferInstanceAs (Module F PUnit)
  | m + 1 => inferInstanceAs (Module F (N.obj m))

/-- The differential `Nᵐ⁻¹ → Nᵐ`. -/
def previousD (N : CyclicComplex F p) : ∀ m, Previous N m →ₗ[F] N.obj m
  | 0 => 0
  | m + 1 => N.d m

/-- The action on `Nᵐ⁻¹`. -/
def previousRot (N : CyclicComplex F p) : ∀ m, Module.End F (Previous N m)
  | 0 => 1
  | m + 1 => N.rot m

theorem d_previousD (N : CyclicComplex F p) :
    ∀ m (x : Previous N m), N.d m (previousD N m x) = 0
  | 0, _ => map_zero _
  | _ + 1, x => N.d_d x

theorem rot_previousD (N : CyclicComplex F p) :
    ∀ m (x : Previous N m), N.rot m (previousD N m x) = previousD N m (previousRot N m x)
  | 0, _ => map_zero _
  | _ + 1, x => N.rot_d x

theorem previousRot_pow (N : CyclicComplex F p) : ∀ m, previousRot N m ^ p = 1
  | 0 => one_pow _
  | m + 1 => N.rot_pow m

theorem range_previousD (N : CyclicComplex F p) :
    ∀ m (x : N.obj m), x ∈ N.cob m ↔ ∃ y, previousD N m y = x
  | 0, _ => ⟨fun h => ⟨0, (mem_cob_zero.1 h).symm⟩, fun ⟨_, h⟩ => mem_cob_zero.2 h.symm⟩
  | _ + 1, _ => mem_cob_succ

/-- **The mapping cone** of an equivariant map. -/
def cone : CyclicComplex F p where
  obj m := Previous N m × M.obj m
  d m := LinearMap.prod (φ.app m ∘ₗ LinearMap.snd F _ _ - previousD N m ∘ₗ LinearMap.fst F _ _)
    (M.d m ∘ₗ LinearMap.snd F _ _)
  d_d {m} x := by
    refine Prod.ext ?_ (M.d_d x.2)
    change φ.app (m + 1) (M.d m x.2) - N.d m (φ.app m x.2 - previousD N m x.1) = 0
    rw [map_sub, d_previousD, sub_zero, φ.app_d, sub_self]
  rot m := (previousRot N m).prodMap (M.rot m)
  rot_pow m := by
    have h : ∀ i, (previousRot N m).prodMap (M.rot m) ^ i =
        (previousRot N m ^ i).prodMap (M.rot m ^ i) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl
    rw [h, previousRot_pow, M.rot_pow]
    rfl
  rot_d {m} x := by
    refine Prod.ext ?_ (M.rot_d x.2)
    change N.rot m (φ.app m x.2 - previousD N m x.1) =
      φ.app m (M.rot m x.2) - previousD N m (previousRot N m x.1)
    rw [map_sub, rot_previousD, φ.app_rot]

theorem exactAt_cone (h : φ.IsQuasiIso) (m : ℕ) : (cone φ).ExactAt m := by
  intro x hx
  have h₁ : φ.app m x.2 = previousD N m x.1 := sub_eq_zero.1 (congrArg Prod.fst hx)
  have h₂ : x.2 ∈ M.cob m :=
    h.injective _ (congrArg Prod.snd hx) ((range_previousD N m _).2 ⟨_, h₁.symm⟩)
  cases m with
  | zero => exact mem_cob_zero.2 (Prod.ext rfl (mem_cob_zero.1 h₂))
  | succ m =>
    obtain ⟨y, hy⟩ := mem_cob_succ.1 h₂
    have h₃ : N.d m (φ.app m y - (show N.obj m from x.1)) = 0 := by
      rw [map_sub, ← φ.app_d, hy, h₁]
      exact sub_self _
    obtain ⟨z, hz, hz'⟩ := h.surjective _ h₃
    obtain ⟨w, hw⟩ := (range_previousD N m _).1 hz'
    refine mem_cob_succ.2 ⟨(w, y - z), Prod.ext ?_ ?_⟩
    · change φ.app m (y - z) - previousD N m w = x.1
      rw [hw, map_sub]
      abel
    · change M.d m (y - z) = x.2
      rw [map_sub, hz, sub_zero, hy]

theorem cone_op (j : ℕ) {m : ℕ} (x : (cone φ).obj (m + 1)) :
    (cone φ).op j (m + 1) x = ((N.op j m x.1, M.op j (m + 1) x.2) : N.obj m × M.obj (m + 1)) :=
  Prod.ext
    (map_op (M := cone φ) (N := N) (m := m + 1) (LinearMap.fst F (N.obj m) (M.obj (m + 1)))
      (fun _ => rfl) j x)
    (map_op (M := cone φ) (N := M) (m := m + 1) (LinearMap.snd F (N.obj m) (M.obj (m + 1)))
      (fun _ => rfl) j x)

theorem cone_op_zero (j : ℕ) (x : (cone φ).obj 0) : ((cone φ).op j 0 x).2 = M.op j 0 x.2 :=
  map_op (M := cone φ) (N := M) (m := 0) (LinearMap.snd F (Previous N 0) (M.obj 0))
    (fun _ => rfl) j x

/-- The family in the mapping cone with the components `B (m - 1)` and `A m`. -/
def coneFamily (B : ∀ m, N.obj m) (A : ∀ m, M.obj m) : ∀ m, (cone φ).obj m
  | 0 => ((0 : Previous N 0), A 0)
  | m + 1 => ((B m, A (m + 1)) : N.obj m × M.obj (m + 1))

variable {φ}

/-- **Quasi-isomorphisms are injective in equivariant cohomology.** -/
theorem Hom.IsQuasiIso.isCob_of_family (h : φ.IsQuasiIso) {n : ℕ} {A : ∀ m, M.obj m}
    (hA : M.IsCocycle n A) (hφ : N.IsCob n (φ.family A)) : M.IsCob n A := by
  obtain ⟨B, hB, hAB⟩ := hφ
  have h₁ : (cone φ).IsCocycle n (coneFamily φ B A) := by
    refine ⟨fun m hm => ?_, ?_, fun m hm => ?_⟩
    · cases m with
      | zero => omega
      | succ m => exact Prod.ext (hB m (by omega)) (hA.eq_zero (m + 1) hm)
    · refine Prod.ext rfl ((cone_op_zero φ (n + 1) _).trans hA.op_zero)
    · refine Eq.trans ?_ (cone_op φ (n - m) (coneFamily φ B A (m + 1))).symm
      cases m with
      | zero =>
        refine Prod.ext ?_ (hA.d_eq 0 hm)
        exact (sub_zero _).trans (congrFun hAB 0)
      | succ m =>
        refine Prod.ext ?_ (hA.d_eq (m + 1) hm)
        exact sub_eq_of_eq_add' (congrFun hAB (m + 1))
  obtain ⟨E, hE, hE'⟩ := isCob_of_exactAt (exactAt_cone φ h) h₁
  refine ⟨fun m => (E m).2, fun m hm => congrArg Prod.snd (hE m hm), funext fun m => ?_⟩
  cases m with
  | zero => exact (congrArg Prod.snd (congrFun hE' 0)).trans (cone_op_zero φ n _)
  | succ m =>
    refine (congrArg Prod.snd (congrFun hE' (m + 1))).trans ?_
    exact congrArg (M.d m (E m).2 + ·)
      (congrArg Prod.snd (cone_op φ (n - (m + 1)) (E (m + 1))))

/-- **Quasi-isomorphisms are surjective in equivariant cohomology.** -/
theorem Hom.IsQuasiIso.exists_isCocycle (h : φ.IsQuasiIso) {n : ℕ} {A : ∀ m, N.obj m}
    (hA : N.IsCocycle n A) : ∃ A', M.IsCocycle n A' ∧ N.IsCob n (A - φ.family A') := by
  have e : ∀ (m : ℕ) {E : Type} [AddCommGroup E] [Module F E] (x : E),
      (-1 : F) ^ m • (-1 : F) ^ m • x = x := fun m E _ _ x => by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h₁ : (cone φ).IsCocycle (n + 1) (coneFamily φ (fun m => (-1 : F) ^ m • A m) 0) := by
    refine ⟨fun m hm => ?_, ?_, fun m hm => ?_⟩
    · cases m with
      | zero => omega
      | succ m =>
        refine Prod.ext ?_ rfl
        change (-1 : F) ^ m • A m = 0
        rw [hA.eq_zero m (by omega), smul_zero]
    · exact Prod.ext rfl ((cone_op_zero φ _ _).trans (map_zero _))
    · refine Eq.trans ?_ (cone_op φ (n + 1 - m)
        (coneFamily φ (fun m => (-1 : F) ^ m • A m) 0 (m + 1))).symm
      cases m with
      | zero =>
        refine Prod.ext ?_ ((map_zero (M.d 0)).trans (map_zero _).symm)
        change φ.app 0 0 - 0 = N.op (n + 1) 0 ((-1 : F) ^ 0 • A 0)
        rw [map_smul, hA.op_zero, smul_zero, map_zero, sub_zero]
      | succ m =>
        refine Prod.ext ?_ ((map_zero (M.d (m + 1))).trans (map_zero _).symm)
        change φ.app (m + 1) 0 - N.d m ((-1 : F) ^ m • A m) = N.op (n + 1 - (m + 1)) (m + 1)
          ((-1 : F) ^ (m + 1) • A (m + 1))
        rw [map_zero, zero_sub, map_smul, map_smul, hA.d_eq m (by omega), pow_succ, mul_neg_one,
          neg_smul, show n + 1 - (m + 1) = n - m by omega]
  obtain ⟨E, hE, hE'⟩ := isCob_of_exactAt (exactAt_cone φ h) h₁
  let y : ∀ m, M.obj m := fun m => (E m).2
  let z : ∀ m, N.obj m := fun m => (E (m + 1)).1
  have hy : ∀ m, n < m → y m = 0 := fun m hm => congrArg Prod.snd (hE m hm)
  have hz : ∀ m, n ≤ m → z m = 0 := fun m hm => congrArg Prod.fst (hE (m + 1) (by omega))
  have h₂ : M.op (n + 1) 0 (y 0) = 0 :=
    ((congrArg Prod.snd (congrFun hE' 0)).trans (cone_op_zero φ (n + 1) _)).symm
  have h₃ : ∀ m, M.d m (y m) + M.op (n - m) (m + 1) (y (m + 1)) = 0 := fun m => by
    have := (congrArg Prod.snd (congrFun hE' (m + 1))).trans (congrArg (M.d m (E m).2 + ·)
      (congrArg Prod.snd (cone_op φ (n + 1 - (m + 1)) (E (m + 1)))))
    rw [Nat.add_sub_add_right] at this
    exact this.symm
  have h₄ : ∀ m, (-1 : F) ^ m • A m =
      φ.app m (y m) - previousD N m (E m).1 + N.op (n - m) m (z m) := fun m => by
    have := (congrArg Prod.fst (congrFun hE' (m + 1))).trans
      (congrArg (φ.app m (E m).2 - previousD N m (E m).1 + ·)
        (congrArg Prod.fst (cone_op φ (n + 1 - (m + 1)) (E (m + 1)))))
    rw [Nat.add_sub_add_right] at this
    exact this
  refine ⟨fun m => (-1 : F) ^ m • y m, ⟨fun m hm => ?_, ?_, fun m hm => ?_⟩,
    fun m => (-1 : F) ^ m • z m, fun m hm => ?_, funext fun m => ?_⟩
  · rw [hy m hm, smul_zero]
  · rw [map_smul, h₂, smul_zero]
  · rw [map_smul, map_smul, eq_neg_of_add_eq_zero_left (h₃ m), smul_neg, pow_succ, mul_neg_one,
      neg_smul]
  · change (-1 : F) ^ m • z m = 0
    rw [hz m hm, smul_zero]
  · have h₅ : A m = (-1 : F) ^ m • (φ.app m (y m) - previousD N m (E m).1 +
        N.op (n - m) m (z m)) := by rw [← h₄, e]
    rw [Pi.sub_apply, h₅]
    change _ - φ.app m ((-1 : F) ^ m • y m) = _
    cases m with
    | zero =>
      change (-1 : F) ^ 0 • (φ.app 0 (y 0) - 0 + N.op n 0 (z 0)) - φ.app 0 ((-1 : F) ^ 0 • y 0) =
        N.op n 0 ((-1 : F) ^ 0 • z 0)
      simp only [pow_zero, one_smul]
      abel
    | succ m =>
      change (-1 : F) ^ (m + 1) • (φ.app (m + 1) (y (m + 1)) - N.d m (z m) + _) -
        φ.app (m + 1) ((-1 : F) ^ (m + 1) • y (m + 1)) = N.d m ((-1 : F) ^ m • z m) +
          N.op _ (m + 1) ((-1 : F) ^ (m + 1) • z (m + 1))
      rw [map_smul, map_smul, map_smul, smul_add, smul_sub, pow_succ, mul_neg_one]
      simp only [neg_smul]
      abel

end QuasiIso

end CyclicComplex

end TopComb.WreathPower
