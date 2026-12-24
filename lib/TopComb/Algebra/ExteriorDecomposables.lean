module

public import TopComb.Algebra.ExteriorGenerators
public import TopComb.Algebra.BorelProjectiveGenerator
public import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Decomposable elements of graded algebras

Let `A = ⨁ᵢ Vᵢ`, `i ∈ ℕ`, be a graded algebra over a commutative ring `R`. The decomposable elements
are the sums of products of two homogeneous elements of positive degree (`TopComb.decomposables`).

Suppose that homogeneous elements `f₁, …, f_k` of positive degrees `r₁, …, r_k` define an
isomorphism `Λ(Rᵏ) ≅ A` (`TopComb.exteriorMap`).

* `TopComb.exists_sub_mem_decomposables`: an element of degree `n > 0` is a linear combination of
  the `fᵢ` with `rᵢ = n` modulo decomposable elements;
* `TopComb.exists_indecomposable_coordinates`: over a field the generators of degree `n` are a
  basis of `Vₙ` modulo decomposable elements;
* `TopComb.surjective_exteriorMap_of_decomposables`: elements that generate modulo decomposable
  elements in every positive degree generate the algebra.
-/

@[expose] public section

noncomputable section

open DirectSum Finset Module

namespace TopComb

section Decomposables

variable (R : Type*) [CommRing R] (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [GRing V] [GAlgebra R V]

/-- **The decomposable elements** of a graded algebra: the sums of products of two homogeneous
elements of positive degree. -/
def decomposables : Submodule R (⨁ i, V i) :=
  Submodule.span R {z | ∃ (p q : ℕ) (a : V p) (b : V q), 0 < p ∧ 0 < q ∧
    z = DirectSum.of V p a * DirectSum.of V q b}

variable {R V}

omit [GAlgebra R V] in
theorem mul_mem_decomposables {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a : V p) (b : V q) :
    DirectSum.of V p a * DirectSum.of V q b ∈ decomposables R V :=
  Submodule.subset_span ⟨p, q, a, b, hp, hq, rfl⟩

omit [GAlgebra R V] in
/-- The component of degree `n` of a decomposable element is a sum of products of elements of
positive degrees with sum `n`. -/
theorem degreePart_mem_span (n : ℕ) {z : ⨁ i, V i} (hz : z ∈ decomposables R V) :
    degreePart R V n z ∈ Submodule.span R {z | ∃ (p q : ℕ) (a : V p) (b : V q), 0 < p ∧ 0 < q ∧
      p + q = n ∧ z = DirectSum.of V p a * DirectSum.of V q b} := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem z h =>
    obtain ⟨p, q, a, b, hp, hq, rfl⟩ := h
    rw [DirectSum.of_mul_of]
    by_cases h : p + q = n
    · subst h
      rw [degreePart_of_same]
      exact Submodule.subset_span ⟨p, q, a, b, hp, hq, rfl, (DirectSum.of_mul_of a b).symm⟩
    · rw [degreePart_of_ne (Ne.symm h)]
      exact Submodule.zero_mem _

omit [GAlgebra R V] in
/-- The components of decomposable elements are decomposable. -/
theorem degreePart_mem_decomposables (n : ℕ) {z : ⨁ i, V i} (hz : z ∈ decomposables R V) :
    degreePart R V n z ∈ decomposables R V := by
  refine Submodule.span_mono ?_ (degreePart_mem_span n hz)
  rintro _ ⟨p, q, a, b, hp, hq, -, h⟩
  exact ⟨p, q, a, b, hp, hq, h⟩

omit [GAlgebra R V] in
/-- A decomposable element has no component of degree `0`. -/
theorem degreePart_zero_of_mem_decomposables {z : ⨁ i, V i} (hz : z ∈ decomposables R V) :
    degreePart R V 0 z = 0 := by
  refine (Submodule.mem_bot R).1 (Submodule.span_le.2 ?_ (degreePart_mem_span 0 hz))
  rintro _ ⟨p, q, a, b, hp, hq, h, -⟩
  omega

variable {k : ℕ} {r : Fin k → ℕ} {a : ∀ i, V (r i)}
  (hf : IsAnticommuting fun i => DirectSum.of V (r i) (a i))

/-- The product of an element of positive degree and a decomposable element is decomposable. -/
theorem of_mul_mem_decomposables {p : ℕ} (hp : 0 < p) (a : V p) {z : ⨁ i, V i}
    (hz : z ∈ decomposables R V) : DirectSum.of V p a * z ∈ decomposables R V := by
  induction hz using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | mem z h =>
    obtain ⟨q, q', b, b', hq, -, rfl⟩ := h
    rw [DirectSum.of_mul_of]
    exact mul_mem_decomposables hp (by omega) _ _

/-- The values of `Λ(Rᵏ) → A` are linear combinations of `1` and the generators modulo decomposable
elements. -/
theorem exists_exteriorMap_sub_mem (hr : ∀ i, 0 < r i) (x : ExteriorAlgebra R (Fin k → R)) :
    ∃ (c₀ : R) (c : Fin k → R), exteriorMap R hf x - (algebraMap R _ c₀ +
      ∑ i, c i • DirectSum.of V (r i) (a i)) ∈ decomposables R V := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap s => exact ⟨s, 0, by
      rw [show exteriorMap R hf (algebraMap R _ s) = algebraMap R _ s from AlgHom.commutes _ _]
      simp⟩
  | add x y hx hy =>
    obtain ⟨c₀, c, hx⟩ := hx
    obtain ⟨d₀, d, hy⟩ := hy
    refine ⟨c₀ + d₀, c + d, ?_⟩
    convert Submodule.add_mem _ hx hy using 1
    rw [map_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
    abel
  | ι_mul x c hx =>
    obtain ⟨c₀, d, hx⟩ := hx
    refine ⟨0, c₀ • c, ?_⟩
    have hl : exteriorMap R hf (CliffordAlgebra.ι _ c * x) =
        (∑ i, c i • DirectSum.of V (r i) (a i)) * exteriorMap R hf x := by
      refine (map_mul (exteriorMap R hf) _ _).trans (congrArg (· * _) ?_)
      exact (exteriorMap_ι hf c).trans (Fintype.linearCombination_apply _ _ _)
    rw [hl, map_zero, zero_add, ← sub_add_cancel (exteriorMap R hf x)
      (algebraMap R _ c₀ + ∑ i, d i • DirectSum.of V (r i) (a i)), mul_add, mul_add,
      ← Algebra.commutes, ← Algebra.smul_def, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [add_comm (∑ i, c₀ • c i • DirectSum.of V (r i) (a i)), ← add_assoc, add_sub_cancel_right,
      Finset.sum_mul, Finset.sum_mul]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      (Submodule.sum_mem _ fun i _ => ?_)
    · rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (of_mul_mem_decomposables (hr i) _ hx)
    · rw [smul_mul_assoc, Finset.mul_sum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ (mul_mem_decomposables (hr i) (hr j) _ _)

omit [GRing V] [GAlgebra R V] in
/-- The component of degree `n` of a linear combination of homogeneous elements. -/
theorem degreePart_sum_smul_of (n : ℕ) (c : Fin k → R) :
    degreePart R V n (∑ i, c i • DirectSum.of V (r i) (a i)) =
      ∑ i with r i = n, c i • DirectSum.of V (r i) (a i) := by
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  split_ifs with h
  · subst h
    rw [degreePart_of_same]
  · rw [degreePart_of_ne (Ne.symm h), smul_zero]

/-- **Generators span modulo decomposable elements**: if `Λ(Rᵏ) → A` is onto and the generators
have positive degree, an element of degree `n > 0` is a linear combination of the generators of
degree `n` modulo decomposable elements. -/
theorem exists_sub_mem_decomposables (hr : ∀ i, 0 < r i)
    (hs : Function.Surjective (exteriorMap R hf)) {n : ℕ} (hn : 0 < n) (w : V n) :
    ∃ c : Fin k → R, DirectSum.of V n w - ∑ i with r i = n, c i • DirectSum.of V (r i) (a i) ∈
      decomposables R V := by
  obtain ⟨x, hx⟩ := hs (DirectSum.of V n w)
  obtain ⟨c₀, c, hc⟩ := exists_exteriorMap_sub_mem hf hr x
  refine ⟨c, ?_⟩
  have h := degreePart_mem_decomposables n hc
  rwa [hx, map_sub, map_add, degreePart_of_same, degreePart_algebraMap hn.ne', zero_add,
    degreePart_sum_smul_of] at h

/-- If `Λ(Rᵏ) → A` is onto and the generators have positive degree, then `V₀ = R · 1`. -/
theorem exists_algebraMap_eq_of_surjective (hr : ∀ i, 0 < r i)
    (hs : Function.Surjective (exteriorMap R hf)) (w : V 0) :
    ∃ c : R, algebraMap R _ c = DirectSum.of V 0 w := by
  obtain ⟨x, hx⟩ := hs (DirectSum.of V 0 w)
  obtain ⟨c₀, c, hc⟩ := exists_exteriorMap_sub_mem hf hr x
  refine ⟨c₀, ?_⟩
  have h := degreePart_zero_of_mem_decomposables hc
  rw [hx, map_sub, map_add, degreePart_of_same, degreePart_zero_algebraMap,
    degreePart_sum_smul_of, Finset.sum_eq_zero fun i hi =>
      absurd (Finset.mem_filter.1 hi).2 (hr i).ne', add_zero, sub_eq_zero] at h
  exact h.symm

/-- **Generation modulo decomposable elements**: suppose that `V₀ = R · 1` and that every element
of positive degree is a linear combination of the `fᵢ` modulo decomposable elements. Then the
`fᵢ` generate the algebra. -/
theorem surjective_exteriorMap_of_decomposables
    (h₀ : ∀ w : V 0, ∃ c : R, algebraMap R _ c = DirectSum.of V 0 w)
    (h : ∀ n > 0, ∀ w : V n, ∃ c : Fin k → R, DirectSum.of V n w -
      ∑ i, c i • DirectSum.of V (r i) (a i) ∈ decomposables R V) :
    Function.Surjective (exteriorMap R hf) := by
  have hgen : ∀ i, DirectSum.of V (r i) (a i) ∈ (exteriorMap R hf).range := fun i =>
    ⟨_, exteriorMap_single hf i⟩
  have key : ∀ (n : ℕ) (w : V n), DirectSum.of V n w ∈ (exteriorMap R hf).range := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨c, hc⟩ := h₀ w
        rw [← hc]
        exact Subalgebra.algebraMap_mem _ _
      · obtain ⟨c, hc⟩ := h n hn w
        have h1 := degreePart_mem_span n hc
        rw [map_sub, degreePart_of_same, degreePart_sum_smul_of] at h1
        have h2 : Submodule.span R {z | ∃ (p q : ℕ) (a : V p) (b : V q), 0 < p ∧ 0 < q ∧
            p + q = n ∧ z = DirectSum.of V p a * DirectSum.of V q b} ≤
              Subalgebra.toSubmodule (exteriorMap R hf).range := by
          rw [Submodule.span_le]
          rintro _ ⟨p, q, a, b, hp, hq, hpq, rfl⟩
          exact Subalgebra.mul_mem _ (ih p (by omega) a) (ih q (by omega) b)
        have h3 := Subalgebra.add_mem _ (h2 h1) (Subalgebra.sum_mem _ (t := Finset.univ.filter
          fun i => r i = n) fun i _ => Subalgebra.smul_mem _ (hgen i) (c i))
        rwa [sub_add_cancel] at h3
  intro x
  change x ∈ (exteriorMap R hf).range
  induction x using DirectSum.induction_on with
  | zero => exact Subalgebra.zero_mem _
  | of n w => exact key n w
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy

end Decomposables

section Independence

variable {K : Type*} [Field K] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [GRing V] [GAlgebra K V] {k : ℕ} {r : Fin k → ℕ} {a : ∀ i, V (r i)}
  (hf : IsAnticommuting fun i => DirectSum.of V (r i) (a i))

/-- **Coordinates modulo decomposable elements**: let `Λ(Kᵏ) → A` be bijective, let `Vₙ = 0` for
large `n`. There is a linear map `A → Kᵏ` that is zero on the decomposable elements and maps
`∑ cᵢ fᵢ` to `c`. -/
theorem exists_linearMap_of_bijective (hb : Function.Bijective (exteriorMap K hf)) {N : ℕ}
    (hN : ∀ n ≥ N, Subsingleton (V n)) : ∃ τ : (⨁ i, V i) →ₗ[K] Fin k → K,
      (∀ z ∈ decomposables K V, τ z = 0) ∧
        ∀ c : Fin k → K, τ (∑ i, c i • DirectSum.of V (r i) (a i)) = c := by
  let E := AlgEquiv.ofBijective _ hb
  let τ : (⨁ i, V i) →ₐ[K] TrivSqZeroExt K (Fin k → K) :=
    ExteriorAlgebra.toTrivSqZeroExt.comp E.symm.toAlgHom
  have hfst : ∀ {p : ℕ}, 0 < p → ∀ x : V p, (τ (DirectSum.of V p x)).fst = 0 := by
    intro p hp x
    refine pow_eq_zero_iff (n := N + 1) (by omega) |>.1 ?_
    have : Subsingleton (V ((N + 1) • p)) := hN _ (by rw [smul_eq_mul]; nlinarith)
    rw [← TrivSqZeroExt.fst_pow, ← map_pow, DirectSum.ofPow,
      Subsingleton.elim (GradedMonoid.GMonoid.gnpow _ _) 0, map_zero, map_zero,
      TrivSqZeroExt.fst_zero]
  refine ⟨TrivSqZeroExt.sndHom K (Fin k → K) ∘ₗ τ.toLinearMap, fun z hz => ?_, fun c => ?_⟩
  · change (τ z).snd = 0
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero, TrivSqZeroExt.snd_zero]
    | add x y _ _ hx hy => rw [map_add, TrivSqZeroExt.snd_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, TrivSqZeroExt.snd_smul, hx, smul_zero]
    | mem z h =>
      obtain ⟨p, q, x, y, hp, hq, rfl⟩ := h
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst hp, hfst hq, zero_smul, MulOpposite.op_zero,
        zero_smul, add_zero]
  · have h' : E (ExteriorAlgebra.ι K c) = ∑ i, c i • DirectSum.of V (r i) (a i) :=
      (exteriorMap_ι hf c).trans (Fintype.linearCombination_apply _ _ _)
    have h'' : τ (∑ i, c i • DirectSum.of V (r i) (a i)) = TrivSqZeroExt.inr c := by
      rw [← h']
      refine (congrArg ExteriorAlgebra.toTrivSqZeroExt (E.symm_apply_apply _)).trans ?_
      exact ExteriorAlgebra.toTrivSqZeroExt_ι c
    change (τ _).snd = c
    rw [h'', TrivSqZeroExt.snd_inr]

/-- **The indecomposable quotient of degree `n`**: let `Λ(Kᵏ) → A` be bijective with generators of
positive degree, and let `Vₙ = 0` for large `n`. For `n > 0` the quotient of `Vₙ` by the
decomposable elements is a vector space with a basis indexed by the generators of degree `n`. -/
theorem exists_indecomposable_coordinates (hb : Function.Bijective (exteriorMap K hf)) {N : ℕ}
    (hN : ∀ n ≥ N, Subsingleton (V n)) (hr : ∀ i, 0 < r i) {n : ℕ} (hn : 0 < n) :
    ∃ l : V n →ₗ[K] {i // r i = n} → K, Function.Surjective l ∧
      ∀ w, l w = 0 ↔ DirectSum.of V n w ∈ decomposables K V := by
  obtain ⟨τ, hτ, hc⟩ := exists_linearMap_of_bijective hf hb hN
  let l : V n →ₗ[K] {i // r i = n} → K :=
    LinearMap.funLeft K K Subtype.val ∘ₗ τ ∘ₗ DirectSum.lof K ℕ V n
  have hl : ∀ w (i : {i // r i = n}), l w i = τ (DirectSum.of V n w) i := fun _ _ => rfl
  have hsum : ∀ c : Fin k → K, ∑ i with r i = n, c i • DirectSum.of V (r i) (a i) =
      ∑ i, (if r i = n then c i else 0) • DirectSum.of V (r i) (a i) := fun c => by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  refine ⟨l, fun c => ?_, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · let c' : Fin k → K := fun i => if h : r i = n then c ⟨i, h⟩ else 0
    refine ⟨(∑ i, c' i • DirectSum.of V (r i) (a i)) n, funext fun i => ?_⟩
    rw [hl, ← degreePart_apply (R := K), degreePart_sum_smul_of, hsum, hc, ite_eq_left i.2]
    exact dite_eq_left i.2
  · obtain ⟨c, h1⟩ := exists_sub_mem_decomposables hf hr hb.2 hn w
    have h2 := hτ _ h1
    rw [hsum, map_sub, hc, sub_eq_zero] at h2
    have h3 : ∀ i, (if r i = n then c i else 0) = 0 := by
      intro i
      by_cases hi : r i = n
      · refine (congrFun h2 i).symm.trans ((hl w ⟨i, hi⟩).symm.trans ?_)
        rw [h]
        rfl
      · exact ite_eq_right hi
    rwa [hsum, Finset.sum_eq_zero fun i _ => by rw [h3 i, zero_smul], sub_zero] at h1
  · exact funext fun i => (hl w i).trans (congrFun (hτ _ h) _)

end Independence

end TopComb
