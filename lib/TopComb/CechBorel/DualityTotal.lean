module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.FiveLemma

/-!
# Total modules of graded modules

For families `A`, `B`, `C` of modules over a commutative ring indexed by the natural numbers and
their direct sums `⨁ i, A i`, the total modules:

* `TopComb.totalShiftMap`: the map of total modules of a family of maps `C i → A (i + 1)` of degree
  one;
* `TopComb.exact_lmap`, `TopComb.exact_lmap_totalShiftMap`, `TopComb.exact_totalShiftMap_lmap`: a
  long exact sequence `⋯ → A i → B i → C i → A (i + 1) → ⋯` gives an exact triangle of total
  modules;
* `TopComb.totalPairing`: the map `(⨁ i, A i) ⊗ (⨁ j, H j) → ⨁ n, C n` of a family of bilinear maps
  `A i × H j → C (i + j)`;
* `TopComb.bijective_of_triangle`: the five lemma for exact triangles with one of the maps tensored
  with a flat module.
-/

@[expose] public section

noncomputable section

open DirectSum TensorProduct

namespace TopComb

variable {R : Type*} [CommRing R] {A B C H : ℕ → Type*} [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]

/-- **The map of total modules of a family of maps of degree one.** -/
def totalShiftMap (δ : ∀ i, C i →ₗ[R] A (i + 1)) : (⨁ i, C i) →ₗ[R] ⨁ i, A i :=
  DirectSum.toModule R ℕ _ fun i => DirectSum.lof R ℕ A (i + 1) ∘ₗ δ i

theorem totalShiftMap_lof (δ : ∀ i, C i →ₗ[R] A (i + 1)) (i : ℕ) (x : C i) :
    totalShiftMap δ (DirectSum.lof R ℕ C i x) = DirectSum.lof R ℕ A (i + 1) (δ i x) :=
  DirectSum.toModule_lof R i x

theorem totalShiftMap_apply_succ (δ : ∀ i, C i →ₗ[R] A (i + 1)) (x : ⨁ i, C i) (i : ℕ) :
    totalShiftMap δ x (i + 1) = δ i (x i) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]
  | of j x =>
    refine (congrArg (fun z : ⨁ i, A i => z (i + 1)) (totalShiftMap_lof δ j x)).trans ?_
    by_cases h : j = i
    · subst h
      rw [DirectSum.lof_apply, DirectSum.of_eq_same]
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]

theorem totalShiftMap_apply_zero (δ : ∀ i, C i →ₗ[R] A (i + 1)) (x : ⨁ i, C i) :
    totalShiftMap δ x 0 = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]
  | of j x =>
    refine (congrArg (fun z : ⨁ i, A i => z 0) (totalShiftMap_lof δ j x)).trans ?_
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]

/-- A family of elements with finite support, `f i` chosen over `x i`. -/
theorem exists_directSum_apply {P : ∀ i, A i → Prop} (h : ∀ i, ∃ a, P i a) (s : Finset ℕ)
    (h0 : ∀ i ∉ s, P i 0) : ∃ a : ⨁ i, A i, ∀ i, P i (a i) := by
  choose f hf using h
  refine ⟨DFinsupp.mk s fun i => f i, fun i => ?_⟩
  by_cases hi : i ∈ s
  · have e : (DFinsupp.mk s fun i => f i) i = f i := DFinsupp.mk_of_mem hi
    exact (congrArg (P i) e).mpr (hf i)
  · have e : (DFinsupp.mk s fun i => f i) i = 0 := DFinsupp.mk_of_notMem hi
    exact (congrArg (P i) e).mpr (h0 i hi)

theorem exists_support (x : ⨁ i, A i) : ∃ s : Finset ℕ, ∀ i ∉ s, x i = 0 := by
  classical
  exact ⟨DFinsupp.support x, fun i hi => DFinsupp.notMem_support_iff.1 hi⟩

/-- **Exactness of total modules** at the middle of `A i → B i → C i`. -/
theorem exact_lmap {f : ∀ i, A i →ₗ[R] B i} {g : ∀ i, B i →ₗ[R] C i}
    (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  intro x
  constructor
  · intro hx
    have hx' : ∀ i, g i (x i) = 0 := fun i => congrArg (fun z : ⨁ i, C i => z i) hx
    obtain ⟨s, hs⟩ := exists_support x
    obtain ⟨a, ha⟩ := exists_directSum_apply (P := fun i a => f i a = x i)
      (fun i => (h i (x i)).1 (hx' i)) s fun i hi => by rw [map_zero, hs i hi]
    exact ⟨a, DFinsupp.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact DFinsupp.ext fun i => (h i _).2 ⟨a i, rfl⟩

/-- **Exactness of total modules** at the middle of `B i → C i → A (i + 1)`. -/
theorem exact_lmap_totalShiftMap {g : ∀ i, B i →ₗ[R] C i} {δ : ∀ i, C i →ₗ[R] A (i + 1)}
    (h : ∀ i, Function.Exact (g i) (δ i)) :
    Function.Exact (DirectSum.lmap g) (totalShiftMap δ) := by
  intro x
  constructor
  · intro hx
    have hx' : ∀ i, δ i (x i) = 0 := fun i => by
      rw [← totalShiftMap_apply_succ, hx, DirectSum.zero_apply]
    obtain ⟨s, hs⟩ := exists_support x
    obtain ⟨a, ha⟩ := exists_directSum_apply (P := fun i a => g i a = x i)
      (fun i => (h i (x i)).1 (hx' i)) s fun i hi => by rw [map_zero, hs i hi]
    exact ⟨a, DFinsupp.ext ha⟩
  · rintro ⟨a, rfl⟩
    refine DFinsupp.ext fun i => ?_
    cases i with
    | zero => exact totalShiftMap_apply_zero _ _
    | succ i => exact (totalShiftMap_apply_succ _ _ _).trans ((h i _).2 ⟨a i, rfl⟩)

/-- **Exactness of total modules** at the middle of `C i → A (i + 1) → B (i + 1)`, when
`A 0 → B 0` is injective. -/
theorem exact_totalShiftMap_lmap {δ : ∀ i, C i →ₗ[R] A (i + 1)} {f : ∀ i, A i →ₗ[R] B i}
    (h : ∀ i, Function.Exact (δ i) (f (i + 1))) (h0 : Function.Injective (f 0)) :
    Function.Exact (totalShiftMap δ) (DirectSum.lmap f) := by
  intro x
  constructor
  · intro hx
    have hx' : ∀ i, f i (x i) = 0 := fun i => congrArg (fun z : ⨁ i, B i => z i) hx
    obtain ⟨s, hs⟩ := exists_support x
    obtain ⟨a, ha⟩ := exists_directSum_apply (P := fun i a => δ i a = x (i + 1))
      (fun i => (h i (x (i + 1))).1 (hx' (i + 1))) (s.image Nat.pred) fun i hi => by
        rw [map_zero, hs (i + 1) fun hi' => hi (Finset.mem_image.2 ⟨i + 1, hi', rfl⟩)]
    refine ⟨a, DFinsupp.ext fun i => ?_⟩
    cases i with
    | zero => exact (totalShiftMap_apply_zero _ _).trans (h0 ((hx' 0).trans (map_zero _).symm)).symm
    | succ i => exact (totalShiftMap_apply_succ _ _ _).trans (ha i)
  · rintro ⟨a, rfl⟩
    refine DFinsupp.ext fun i => ?_
    refine (DirectSum.lmap_apply _ _ _).trans ?_
    cases i with
    | zero => rw [totalShiftMap_apply_zero, map_zero, DirectSum.zero_apply]
    | succ i => rw [totalShiftMap_apply_succ]; exact (h i _).2 ⟨a i, rfl⟩

/-- **The total map of a family of products** `A i × H j → C (i + j)`. -/
def totalPairing (μ : ∀ i j, A i →ₗ[R] H j →ₗ[R] C (i + j)) :
    (⨁ i, A i) ⊗[R] (⨁ j, H j) →ₗ[R] ⨁ n, C n :=
  TensorProduct.lift (DirectSum.toModule R ℕ _ fun i => LinearMap.flip
    (DirectSum.toModule R ℕ _ fun j => LinearMap.flip
      ((μ i j).compr₂ (DirectSum.lof R ℕ C (i + j)))))

theorem totalPairing_lof (μ : ∀ i j, A i →ₗ[R] H j →ₗ[R] C (i + j)) (i j : ℕ) (a : A i) (h : H j) :
    totalPairing μ (DirectSum.lof R ℕ A i a ⊗ₜ DirectSum.lof R ℕ H j h) =
      DirectSum.lof R ℕ C (i + j) (μ i j a h) := by
  rw [totalPairing, TensorProduct.lift.tmul, DirectSum.toModule_lof, LinearMap.flip_apply,
    DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.compr₂_apply]

/-- Two maps out of `(⨁ i, A i) ⊗ (⨁ j, H j)` that agree on products of homogeneous elements are
equal. -/
theorem tensor_total_ext {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (⨁ i, A i) ⊗[R] (⨁ j, H j) →ₗ[R] N}
    (h : ∀ i j a b, f (DirectSum.lof R ℕ A i a ⊗ₜ DirectSum.lof R ℕ H j b) =
      g (DirectSum.lof R ℕ A i a ⊗ₜ DirectSum.lof R ℕ H j b)) : f = g := by
  refine TensorProduct.ext (DirectSum.linearMap_ext R fun i => LinearMap.ext fun a =>
    DirectSum.linearMap_ext R fun j => LinearMap.ext fun b => ?_)
  exact h i j a b

section Triangle

variable {P₁ P₂ P₃ Q₁ Q₂ Q₃ N : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂]
  [Module R P₂] [AddCommGroup P₃] [Module R P₃] [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂]
  [Module R Q₂] [AddCommGroup Q₃] [Module R Q₃] [AddCommGroup N] [Module R N] [Module.Flat R N]
  {f : P₁ →ₗ[R] P₂} {g : P₂ →ₗ[R] P₃} {d : P₃ →ₗ[R] P₁} {f' : Q₁ →ₗ[R] Q₂} {g' : Q₂ →ₗ[R] Q₃}
  {d' : Q₃ →ₗ[R] Q₁} {φ₁ : P₁ ⊗[R] N →ₗ[R] Q₁} {φ₂ : P₂ ⊗[R] N →ₗ[R] Q₂}
  {φ₃ : P₃ ⊗[R] N →ₗ[R] Q₃}

/-- **The five lemma for exact triangles**: for exact triangles `P₁ → P₂ → P₃ → P₁` and
`Q₁ → Q₂ → Q₃ → Q₁`, a flat module `N` and maps `φᵢ : Pᵢ ⊗ N → Qᵢ` commuting with the maps of the
triangles, `φ₂` is bijective if `φ₁` and `φ₃` are. -/
theorem bijective_of_triangle (hfg : Function.Exact f g) (hgd : Function.Exact g d)
    (hdf : Function.Exact d f) (hfg' : Function.Exact f' g') (hdf' : Function.Exact d' f')
    (c₁ : f' ∘ₗ φ₁ = φ₂ ∘ₗ f.rTensor N) (c₂ : g' ∘ₗ φ₂ = φ₃ ∘ₗ g.rTensor N)
    (c₃ : d' ∘ₗ φ₃ = φ₁ ∘ₗ d.rTensor N) (hgd' : Function.Exact g' d')
    (h₁ : Function.Bijective φ₁) (h₃ : Function.Bijective φ₃) : Function.Bijective φ₂ :=
  LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (d.rTensor N) (f.rTensor N) (g.rTensor N) (d.rTensor N) d' f' g' d' φ₃ φ₁ φ₂ φ₃ φ₁
    c₃ c₁ c₂ c₃ (Module.Flat.rTensor_exact N hdf) (Module.Flat.rTensor_exact N hfg)
    (Module.Flat.rTensor_exact N hgd) hdf' hfg' hgd' h₃.2 h₁ h₃ h₁.1

end Triangle

end TopComb
