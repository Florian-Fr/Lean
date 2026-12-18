module

public import TopComb.Cech.Sequence
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated graded Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.10.13 (p. 165): `Ȟ*(X, A)` is
*finitely generated* when every `Ȟⁱ(X, A)` is a finitely generated module and `Ȟⁱ(X, A) = 0` for
all large `i`.

* `TopComb.Cech.GradedFG R V`: a family `V i` (`i : ℕ`) of `R`-modules is finitely generated in
  this sense; `TopComb.Cech.CohomologyFG X A M`: `Ȟ*(X, A; M)` is finitely generated.
* `TopComb.Cech.GradedFG.of_linearEquiv`: finite generation passes along isomorphisms.
* `TopComb.Cech.module_finite_of_exact`, `TopComb.Cech.subsingleton_of_exact`: the middle term of
  an exact sequence `A → B → C` is finitely generated over a Noetherian ring, or zero, when the
  outer terms are.
* `TopComb.Cech.GradedFG.of_longExact_middle`, `TopComb.Cech.GradedFG.of_longExact_right`,
  `TopComb.Cech.GradedFG.of_longExact_left`: in a long exact sequence
  `⋯ → Aⁱ → Bⁱ → Cⁱ → Aⁱ⁺¹ → ⋯` over a Noetherian ring, finite generation of two of the three
  graded modules implies that of the third (for the first one, if `A⁰ → B⁰` is injective).
* `TopComb.Cech.CohomologyFG.of_triple_middle`, `TopComb.Cech.CohomologyFG.of_triple_right`: the
  case of the exact sequence of a triple `(X, A, B)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory

universe u v w

namespace TopComb.Cech

section Algebra

variable {R : Type v} [CommRing R]

/-- **Middle terms of exact sequences are finitely generated**: if `A → B → C` is exact over a
Noetherian ring and `A`, `C` are finitely generated, so is `B`. -/
theorem module_finite_of_exact [IsNoetherianRing R] {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) [Module.Finite R A]
    [Module.Finite R C] : Module.Finite R B := by
  have h' : Function.Exact f g.rangeRestrict := fun b => by
    rw [← h b]
    exact ⟨fun hb => congrArg Subtype.val hb, fun hb => Subtype.ext hb⟩
  exact Module.Finite.of_exact h' g.surjective_rangeRestrict

/-- **Middle terms of exact sequences vanish** when the outer terms vanish. -/
theorem subsingleton_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (h : Function.Exact f g) [Subsingleton A]
    [Subsingleton C] : Subsingleton B := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := (h x).1 (Subsingleton.elim _ _)
  obtain ⟨b, hb⟩ := (h y).1 (Subsingleton.elim _ _)
  rw [← ha, ← hb, Subsingleton.elim a b]

/-- **Finitely generated graded modules** (Bredon, p. 165): a family `V i`, `i : ℕ`, of
`R`-modules is finitely generated when every `V i` is a finitely generated `R`-module and
`V i = 0` for all large `i`. -/
def GradedFG (R : Type v) [CommRing R] (V : ℕ → Type w) [∀ i, AddCommGroup (V i)]
    [∀ i, Module R (V i)] : Prop :=
  (∀ i, Module.Finite R (V i)) ∧ ∃ n, ∀ i, n < i → Subsingleton (V i)

variable {V W : ℕ → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

/-- **Finite generation passes along isomorphisms.** -/
theorem GradedFG.of_linearEquiv (h : GradedFG R V) (e : ∀ i, V i ≃ₗ[R] W i) : GradedFG R W := by
  obtain ⟨hf, n, hn⟩ := h
  refine ⟨fun i => ?_, n, fun i hi => ?_⟩
  · have := hf i
    exact Module.Finite.equiv (e i)
  · have := hn i hi
    exact (e i).symm.injective.subsingleton

/-- A graded module vanishing above `n` with finitely generated terms is finitely generated. -/
theorem GradedFG.mk (hf : ∀ i, Module.Finite R (V i)) {n : ℕ}
    (hn : ∀ i, n < i → Subsingleton (V i)) : GradedFG R V :=
  ⟨hf, n, hn⟩

variable {U : ℕ → Type w} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
  (f : ∀ i, U i →ₗ[R] V i) (g : ∀ i, V i →ₗ[R] W i) (d : ∀ i, W i →ₗ[R] U (i + 1))

/-- **Long exact sequences: the middle graded module.** In a long exact sequence
`⋯ → Uⁱ → Vⁱ → Wⁱ → Uⁱ⁺¹ → ⋯` over a Noetherian ring, `V` is finitely generated when `U` and `W`
are. -/
theorem GradedFG.of_longExact_middle [IsNoetherianRing R]
    (hfg : ∀ i, Function.Exact (f i) (g i)) (hU : GradedFG R U) (hW : GradedFG R W) :
    GradedFG R V := by
  obtain ⟨hUf, m, hm⟩ := hU
  obtain ⟨hWf, n, hn⟩ := hW
  refine ⟨fun i => ?_, max m n, fun i hi => ?_⟩
  · have := hUf i
    have := hWf i
    exact module_finite_of_exact (hfg i)
  · have := hm i (lt_of_le_of_lt (le_max_left _ _) hi)
    have := hn i (lt_of_le_of_lt (le_max_right _ _) hi)
    exact subsingleton_of_exact (f := (f i).toAddMonoidHom) (g := (g i).toAddMonoidHom) (hfg i)

/-- **Long exact sequences: the third graded module.** In a long exact sequence
`⋯ → Uⁱ → Vⁱ → Wⁱ → Uⁱ⁺¹ → ⋯` over a Noetherian ring, `W` is finitely generated when `U` and `V`
are. -/
theorem GradedFG.of_longExact_right [IsNoetherianRing R]
    (hgd : ∀ i, Function.Exact (g i) (d i)) (hU : GradedFG R U) (hV : GradedFG R V) :
    GradedFG R W := by
  obtain ⟨hUf, m, hm⟩ := hU
  obtain ⟨hVf, n, hn⟩ := hV
  refine ⟨fun i => ?_, max m n, fun i hi => ?_⟩
  · have := hUf (i + 1)
    have := hVf i
    exact module_finite_of_exact (hgd i)
  · have := hm (i + 1) (by omega)
    have := hn i (lt_of_le_of_lt (le_max_right _ _) hi)
    exact subsingleton_of_exact (f := (g i).toAddMonoidHom) (g := (d i).toAddMonoidHom) (hgd i)

/-- **Long exact sequences: the first graded module.** In a long exact sequence
`0 → U⁰ → V⁰ → W⁰ → U¹ → ⋯` over a Noetherian ring, `U` is finitely generated when `V` and `W`
are. -/
theorem GradedFG.of_longExact_left [IsNoetherianRing R] (hf₀ : Function.Injective (f 0))
    (hdf : ∀ i, Function.Exact (d i) (f (i + 1))) (hV : GradedFG R V) (hW : GradedFG R W) :
    GradedFG R U := by
  obtain ⟨hVf, m, hm⟩ := hV
  obtain ⟨hWf, n, hn⟩ := hW
  refine ⟨fun i => ?_, max m n + 1, fun i hi => ?_⟩
  · cases i with
    | zero =>
      have := hVf 0
      exact Module.Finite.of_injective (f 0) hf₀
    | succ i =>
      have := hWf i
      have := hVf (i + 1)
      exact module_finite_of_exact (hdf i)
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := hn i (by omega)
    have := hm (i + 1) (by omega)
    exact subsingleton_of_exact (f := (d i).toAddMonoidHom) (g := (f (i + 1)).toAddMonoidHom)
      (hdf i)

end Algebra

section Cohomology

variable {R : Type v} [CommRing R]

/-- **`Ȟ*(X, A; M)` is finitely generated** (Bredon, p. 165): every `Ȟⁱ(X, A; M)` is a finitely
generated `R`-module and `Ȟⁱ(X, A; M) = 0` for all large `i`. -/
def CohomologyFG (X : Type u) [TopologicalSpace X] (A : Set X) (M : ModuleCat.{max u v} R) :
    Prop :=
  GradedFG R fun i => cohomology PUnit.{1} X A M i

variable {X : Type u} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) {M : ModuleCat.{max u v} R}

/-- **The exact sequence of a triple, the middle term**: for `B ⊆ A ⊆ X` over a Noetherian ring,
if `Ȟ*(X, A; M)` and `Ȟ*_X(A, B; M)` are finitely generated, so is `Ȟ*(X, B; M)`. -/
theorem CohomologyFG.of_triple_middle [IsNoetherianRing R] (hA : CohomologyFG X A M)
    (hAB : GradedFG R fun i => cohomologyIn PUnit.{1} X hBA M i) : CohomologyFG X B M :=
  GradedFG.of_longExact_middle (fun i => (cohomologyMapOfSubset PUnit.{1} .rel hBA M i).hom)
    (fun i => (cohomologyToIn PUnit.{1} .rel hBA M i).hom)
    (fun i => exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hBA M i) hA hAB

/-- **The exact sequence of a triple, the relative term**: for `B ⊆ A ⊆ X` over a Noetherian
ring, if `Ȟ*(X, A; M)` and `Ȟ*(X, B; M)` are finitely generated, so is `Ȟ*_X(A, B; M)`. -/
theorem CohomologyFG.of_triple_right [IsNoetherianRing R] (hA : CohomologyFG X A M)
    (hB : CohomologyFG X B M) : GradedFG R fun i => cohomologyIn PUnit.{1} X hBA M i :=
  GradedFG.of_longExact_right (fun i => (cohomologyToIn PUnit.{1} .rel hBA M i).hom)
    (fun i => (cohomologyInConnecting PUnit.{1} .rel hBA M i).hom)
    (fun i => exact_cohomologyToIn_connecting PUnit.{1} .rel hBA M i) hA hB

end Cohomology

end TopComb.Cech
