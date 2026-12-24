module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cosimplicial and simplicial modules over a field, and their cocycles

Natural operations on cochains form cosimplicial modules. This file fixes the elementary language in
which they are treated: a *cell* `Cell m n` is a monotone map `{0, …, m} → {0, …, n}`, a
`CosimplicialModule` is covariant and a `SimplicialModule` contravariant in the cells.

* `ReducedPower.face`, `ReducedPower.degen`: the cofaces and codegeneracies, indexed by natural
  numbers, with their identities.
* `ReducedPower.CosimplicialModule.d`: the coboundary `∑ⱼ (−1)ʲ (face j)_*`, with `d ∘ d = 0`.
* `ReducedPower.CosimplicialModule.cob`: the coboundaries (zero in degree `0`).
* `ReducedPower.CosimplicialModule.ExactAt`, `ReducedPower.CosimplicialModule.Concentrated`: the
  cohomology vanishes in a degree; it is concentrated in one degree and at most one-dimensional.
* `ReducedPower.CosimplicialModule.Hom`: natural maps.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

/-! ### Cells -/

/-- **Cells**: monotone maps `{0, …, m} → {0, …, n}`. -/
abbrev Cell (m n : ℕ) : Type := Fin (m + 1) →o Fin (n + 1)

/-- **The coface** that omits the vertex `j`; for `j > m` the last vertex is omitted. -/
def face (m j : ℕ) : Cell m (m + 1) where
  toFun x := ⟨if x.1 < j then x.1 else x.1 + 1, by split_ifs <;> omega⟩
  monotone' x y h := by
    have h' : x.1 ≤ y.1 := h
    refine Fin.mk_le_mk.2 ?_
    split_ifs <;> omega

/-- **The codegeneracy** that takes the values at `i` and `i + 1` to `i`, for `i ≤ m`. -/
def degen (m i : ℕ) : Cell (m + 1) m where
  toFun x := ⟨if x.1 ≤ i then min x.1 m else x.1 - 1, by split_ifs <;> omega⟩
  monotone' x y h := by
    have h' : x.1 ≤ y.1 := h
    refine Fin.mk_le_mk.2 ?_
    split_ifs <;> omega

theorem face_val (m j : ℕ) (x : Fin (m + 1)) :
    (face m j x).1 = if x.1 < j then x.1 else x.1 + 1 :=
  rfl

theorem degen_val (m i : ℕ) (x : Fin (m + 2)) :
    (degen m i x).1 = if x.1 ≤ i then min x.1 m else x.1 - 1 :=
  rfl

theorem cell_ext {m n : ℕ} {f g : Cell m n} (h : ∀ x, (f x).1 = (g x).1) : f = g :=
  OrderHom.ext _ _ (funext fun x => Fin.ext (h x))

theorem cell_comp_val {l m n : ℕ} (f : Cell m n) (g : Cell l m) (x : Fin (l + 1)) :
    ((f.comp g) x).1 = (f (g x)).1 :=
  rfl

/-- The identity of the cofaces. -/
theorem face_comp_face (m : ℕ) {i j : ℕ} (h : i < j) :
    (face (m + 1) j).comp (face m i) = (face (m + 1) i).comp (face m (j - 1)) := by
  refine cell_ext fun x => ?_
  simp only [cell_comp_val, face_val]
  split_ifs <;> omega

theorem degen_comp_face_self (m : ℕ) {i : ℕ} (_h : i ≤ m) :
    (degen m i).comp (face m i) = OrderHom.id := by
  refine cell_ext fun x => ?_
  simp only [cell_comp_val, face_val, degen_val, OrderHom.id_coe, id_eq]
  split_ifs <;> omega

theorem degen_comp_face_succ (m : ℕ) {i : ℕ} (_h : i ≤ m) :
    (degen m i).comp (face m (i + 1)) = OrderHom.id := by
  refine cell_ext fun x => ?_
  simp only [cell_comp_val, face_val, degen_val, OrderHom.id_coe, id_eq]
  split_ifs <;> omega

theorem degen_comp_face_of_lt (m : ℕ) {i j : ℕ} (h : j ≤ i) (hi : i ≤ m) :
    (degen (m + 1) (i + 1)).comp (face (m + 1) j) = (face m j).comp (degen m i) := by
  refine cell_ext fun x => ?_
  simp only [cell_comp_val, face_val, degen_val]
  split_ifs <;> omega

theorem degen_comp_face_of_gt (m : ℕ) {i j : ℕ} (h : i < j) (hj : j ≤ m + 1) :
    (degen (m + 1) i).comp (face (m + 1) (j + 1)) = (face m j).comp (degen m i) := by
  refine cell_ext fun x => ?_
  simp only [cell_comp_val, face_val, degen_val]
  split_ifs <;> omega

/-! ### Alternating double sums -/

section Sums

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An alternating double sum over faces of faces vanishes. -/
theorem sum_sum_eq_zero (n : ℕ) (g : ℕ → ℕ → A) (hg : ∀ i j, i < j → g j i = g i (j - 1)) :
    ∑ j ∈ range (n + 1), ∑ i ∈ range n, (-1 : R) ^ j • (-1 : R) ^ i • g j i = 0 := by
  rw [← sum_product', ← sum_filter_add_sum_filter_not _ fun x : ℕ × ℕ => x.2 < x.1,
    ← eq_neg_iff_add_eq_zero, ← sum_neg_distrib]
  refine sum_nbij' (fun x => (x.2, x.1 - 1)) (fun x => (x.2 + 1, x.1)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product, mem_range] at hx ⊢
    omega
  · intro x hx
    simp only [mem_filter, mem_product, mem_range] at hx ⊢
    omega
  · intro x hx
    simp only [mem_filter, mem_product, mem_range] at hx
    exact Prod.ext (by dsimp only; omega) rfl
  · intro x hx
    exact Prod.ext rfl (by dsimp only; omega)
  · intro x hx
    simp only [mem_filter, mem_product, mem_range] at hx
    obtain ⟨j, hj⟩ : ∃ j, x.1 = j + 1 := ⟨x.1 - 1, by omega⟩
    rw [hg _ _ hx.2, hj, Nat.add_sub_cancel, smul_smul, smul_smul, ← neg_smul, pow_succ]
    congr 1
    ring

/-- The sum over the prism: `a i j` are the terms on the prisms over the faces, `s i` the
walls. -/
theorem prism_sum (n : ℕ) (a b : ℕ → ℕ → A) (s : ℕ → A)
    (h₁ : ∀ i j, j ≤ i → i ≤ n → b (i + 1) j = a i j) (h₂ : ∀ i, i ≤ n + 1 → b i i = s i)
    (h₃ : ∀ i, i ≤ n + 1 → b i (i + 1) = s (i + 1))
    (h₄ : ∀ i j, i < j → j ≤ n + 1 → b i (j + 1) = a i j) :
    ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 3), (-1 : R) ^ i • (-1 : R) ^ j • b i j +
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 2), (-1 : R) ^ i • (-1 : R) ^ j • a i j =
        s 0 - s (n + 2) := by
  have row : ∀ i ∈ range (n + 2), ∑ j ∈ range (n + 3), (-1 : R) ^ i • (-1 : R) ^ j • b i j =
      ∑ j ∈ range i, (-1 : R) ^ i • (-1 : R) ^ j • b i j + (s i - s (i + 1)) -
        ∑ j ∈ Ico (i + 1) (n + 2), (-1 : R) ^ i • (-1 : R) ^ j • a i j := by
    intro i hi
    rw [mem_range] at hi
    rw [← sum_range_add_sum_Ico _ (show i + 2 ≤ n + 3 by omega), sum_range_succ, sum_range_succ,
      h₂ i (by omega), h₃ i (by omega), ← sum_Ico_add' _ (i + 1) (n + 2) 1]
    have e : ∑ j ∈ Ico (i + 1) (n + 2), (-1 : R) ^ i • (-1 : R) ^ (j + 1) • b i (j + 1) =
        - ∑ j ∈ Ico (i + 1) (n + 2), (-1 : R) ^ i • (-1 : R) ^ j • a i j := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Ico] at hj
      rw [h₄ i j (by omega) (by omega), pow_succ, mul_neg_one, neg_smul, smul_neg]
    rw [e, smul_smul, smul_smul, ← pow_add, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩,
      show i + (i + 1) = 2 * i + 1 by ring, Odd.neg_one_pow ⟨i, rfl⟩, one_smul, neg_one_smul]
    abel
  rw [sum_congr rfl row, sum_sub_distrib, sum_add_distrib, sum_range_sub' s (n + 2),
    sum_range_succ' _ (n + 1), sum_range_succ _ (n + 1)]
  have e₁ : ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1),
      (-1 : R) ^ (i + 1) • (-1 : R) ^ j • b (i + 1) j =
        - ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), (-1 : R) ^ i • (-1 : R) ^ j • a i j := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    rw [h₁ i j (by omega) (by omega), pow_succ, mul_neg_one, neg_smul]
  have e₂ : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 2), (-1 : R) ^ i • (-1 : R) ^ j • a i j =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), (-1 : R) ^ i • (-1 : R) ^ j • a i j +
        ∑ i ∈ range (n + 1), ∑ j ∈ Ico (i + 1) (n + 2), (-1 : R) ^ i • (-1 : R) ^ j • a i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    exact (sum_range_add_sum_Ico _ (by omega)).symm
  rw [e₁, e₂, sum_range_zero, Ico_self, sum_empty]
  abel

end Sums

/-! ### Cosimplicial modules -/

variable (F : Type) [CommRing F]

/-- **Cosimplicial modules**, covariant in the cells. -/
structure CosimplicialModule where
  /-- The module in degree `m`. -/
  obj : ℕ → Type
  [addCommGroup : ∀ m, AddCommGroup (obj m)]
  [module : ∀ m, Module F (obj m)]
  /-- The map of a cell. -/
  map : ∀ {m n : ℕ}, Cell m n → obj m →ₗ[F] obj n
  map_id : ∀ {m : ℕ} (x : obj m), map OrderHom.id x = x
  map_comp : ∀ {l m n : ℕ} (f : Cell m n) (g : Cell l m) (x : obj l),
    map (f.comp g) x = map f (map g x)

/-- **Simplicial modules**, contravariant in the cells. -/
structure SimplicialModule where
  /-- The module in degree `m`. -/
  obj : ℕ → Type
  [addCommGroup : ∀ m, AddCommGroup (obj m)]
  [module : ∀ m, Module F (obj m)]
  /-- The map of a cell. -/
  map : ∀ {m n : ℕ}, Cell m n → obj n →ₗ[F] obj m
  map_id : ∀ {m : ℕ} (x : obj m), map OrderHom.id x = x
  map_comp : ∀ {l m n : ℕ} (f : Cell m n) (g : Cell l m) (x : obj n),
    map (f.comp g) x = map g (map f x)

attribute [instance] CosimplicialModule.addCommGroup CosimplicialModule.module
  SimplicialModule.addCommGroup SimplicialModule.module

namespace CosimplicialModule

variable {F} (M : CosimplicialModule F)

/-- **The coboundary** `∑ⱼ (−1)ʲ (face j)_*`. -/
def d (m : ℕ) : M.obj m →ₗ[F] M.obj (m + 1) :=
  ∑ j ∈ range (m + 2), (-1 : F) ^ j • M.map (face m j)

theorem d_apply {m : ℕ} (x : M.obj m) :
    M.d m x = ∑ j ∈ range (m + 2), (-1 : F) ^ j • M.map (face m j) x := by
  rw [d, LinearMap.sum_apply]
  rfl

theorem d_d {m : ℕ} (x : M.obj m) : M.d (m + 1) (M.d m x) = 0 := by
  rw [d_apply]
  simp only [d_apply, map_sum, map_smul, smul_sum]
  refine sum_sum_eq_zero (m + 2) (fun j i => M.map (face (m + 1) j) (M.map (face m i) x)) ?_
  intro i j h
  rw [← M.map_comp, face_comp_face m h, M.map_comp]

/-- **The coboundaries** of degree `m`; in degree `0` only `0`. -/
def cob : ∀ m, Submodule F (M.obj m)
  | 0 => ⊥
  | m + 1 => LinearMap.range (M.d m)

theorem mem_cob_zero {x : M.obj 0} : x ∈ M.cob 0 ↔ x = 0 :=
  Submodule.mem_bot F

theorem mem_cob_succ {m : ℕ} {x : M.obj (m + 1)} : x ∈ M.cob (m + 1) ↔ ∃ y, M.d m y = x :=
  LinearMap.mem_range

theorem d_mem_cob {m : ℕ} (x : M.obj m) : M.d m x ∈ M.cob (m + 1) :=
  ⟨x, rfl⟩

theorem d_eq_zero_of_mem_cob {m : ℕ} {x : M.obj m} (h : x ∈ M.cob m) : M.d m x = 0 := by
  cases m with
  | zero => rw [M.mem_cob_zero.1 h, map_zero]
  | succ m =>
    obtain ⟨y, rfl⟩ := M.mem_cob_succ.1 h
    exact M.d_d y

/-- **The cohomology vanishes in degree `m`**: every cocycle is a coboundary. -/
def ExactAt (m : ℕ) : Prop :=
  ∀ x : M.obj m, M.d m x = 0 → x ∈ M.cob m

/-- **The cohomology is concentrated in degree `n`** and at most one-dimensional there. -/
structure Concentrated (n : ℕ) : Prop where
  exactAt : ∀ m, m ≠ n → M.ExactAt m
  dependent : ∀ x y : M.obj n, M.d n x = 0 → M.d n y = 0 →
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ M.cob n

/-- **Natural maps** of cosimplicial modules. -/
structure Hom (M N : CosimplicialModule F) where
  /-- The map in degree `m`. -/
  app : ∀ m, M.obj m →ₗ[F] N.obj m
  naturality : ∀ {m n : ℕ} (f : Cell m n) (x : M.obj m), app n (M.map f x) = N.map f (app m x)

variable {M} {N P : CosimplicialModule F}

theorem Hom.app_d (φ : Hom M N) {m : ℕ} (x : M.obj m) :
    φ.app (m + 1) (M.d m x) = N.d m (φ.app m x) := by
  simp only [d_apply, map_sum, map_smul, φ.naturality]

theorem Hom.app_mem_cob (φ : Hom M N) {m : ℕ} {x : M.obj m} (h : x ∈ M.cob m) :
    φ.app m x ∈ N.cob m := by
  cases m with
  | zero => rw [M.mem_cob_zero.1 h, map_zero]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨y, rfl⟩ := M.mem_cob_succ.1 h
    exact ⟨φ.app m y, (φ.app_d y).symm⟩

/-- The composite of natural maps. -/
def Hom.comp (ψ : Hom N P) (φ : Hom M N) : Hom M P where
  app m := ψ.app m ∘ₗ φ.app m
  naturality f x := by
    rw [LinearMap.comp_apply, φ.naturality, ψ.naturality]
    rfl

/-- **Vanishing is invariant under isomorphisms.** -/
theorem ExactAt.of_iso (φ : Hom M N) (ψ : Hom N M) (h : ∀ m x, φ.app m (ψ.app m x) = x) {m : ℕ}
    (hM : M.ExactAt m) : N.ExactAt m := fun x hx => by
  rw [← h m x]
  exact φ.app_mem_cob (hM _ (by rw [← ψ.app_d, hx, map_zero]))

/-- Concentration is invariant under isomorphisms. -/
theorem Concentrated.of_iso (φ : Hom M N) (ψ : Hom N M) (h : ∀ m x, φ.app m (ψ.app m x) = x)
    {n : ℕ} (hM : M.Concentrated n) : N.Concentrated n where
  exactAt m hm := (hM.exactAt m hm).of_iso φ ψ h
  dependent x y hx hy := by
    obtain ⟨a, b, hab, hc⟩ := hM.dependent (ψ.app n x) (ψ.app n y)
      (by rw [← ψ.app_d, hx, map_zero]) (by rw [← ψ.app_d, hy, map_zero])
    refine ⟨a, b, hab, ?_⟩
    have := φ.app_mem_cob hc
    rwa [map_add, map_smul, map_smul, h, h] at this

/-- **The constant cosimplicial module** `F`: the cochains of a point. -/
abbrev unit (F : Type) [CommRing F] : CosimplicialModule F where
  obj _ := F
  map _ := LinearMap.id
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem unit_d (m : ℕ) (x : F) :
    (unit F).d m x = if Even m then (0 : F) else x := by
  have h := d_apply (M := unit F) (m := m) x
  refine h.trans ?_
  have e : ∑ j ∈ range (m + 2), (-1 : F) ^ j • x = (∑ j ∈ range (m + 2), (-1 : F) ^ j) * x := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => rfl
  refine e.trans ?_
  rw [neg_one_geom_sum]
  by_cases hm : Even m
  · rw [ite_eq_left hm, ite_eq_left (by simpa [Nat.even_add] using hm), zero_mul]
  · rw [ite_eq_right hm, ite_eq_right (by simpa [Nat.even_add] using hm), one_mul]

/-- The cohomology of a point. -/
theorem concentrated_unit [Nontrivial F] : (unit F).Concentrated 0 where
  exactAt m hm x hx := by
    cases m with
    | zero => exact absurd rfl hm
    | succ m =>
      have hx' := (unit_d (F := F) (m + 1) x).symm.trans hx
      by_cases h : Even (m + 1)
      · refine ⟨x, (unit_d (F := F) m x).trans (ite_eq_right ?_)⟩
        rw [Nat.even_add_one] at h
        exact h
      · have e : x = 0 := (ite_eq_right h).symm.trans hx'
        rw [e]
        exact Submodule.zero_mem _
  dependent := by
    intro (x : F) (y : F) _ _
    have hy : ∀ a b : F, a * x + b * y = 0 →
        a • (show (unit F).obj 0 from x) + b • (show (unit F).obj 0 from y) ∈ (unit F).cob 0 :=
      fun a b h => (mem_cob_zero _).2 h
    by_cases h : y = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, hy _ _ (by rw [h, zero_mul, mul_zero, add_zero])⟩
    · exact ⟨y, -x, Or.inl h, hy _ _ (by ring)⟩

end CosimplicialModule

end TopComb.ReducedPower
