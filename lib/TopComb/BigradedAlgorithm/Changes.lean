module

public import TopComb.BigradedAlgorithm.Homology

/-! # Homogeneous changes of coordinates and strictly lower grades -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable {a : I → Grade} {b : J → Grade} {g : Grade} {M : Matrix I J K}

/-- A vector with support strictly below the specified grade. -/
def Below (a : I → Grade) (g : Grade) (x : I → K) : Prop :=
  ∀ i, x i ≠ 0 → a i < g

theorem below_iff {x : I → K} :
    Below a g x ↔ x ∈ piece K a g ∧ ∀ i, a i = g → x i = 0 := by
  constructor
  · exact fun h => ⟨fun i hi => by_contra fun hn => hi (h i hn).le,
      fun i hi => by_contra fun hn => (h i hn).ne hi⟩
  rintro ⟨hp, he⟩ i hi
  exact lt_of_le_of_ne (by_contra fun hn => hi (hp i hn)) (fun h => hi (he i h))

theorem below_map [Fintype J] (h : Graded a b M) {x : J → K} (hx : Below b g x) :
    Below a g (M *ᵥ x) := by
  intro i hi
  by_contra hn
  exact hi (sum_eq_zero (fun j _ => by
    by_cases hj : x j = 0
    · exact mul_eq_zero_of_right _ hj
    exact mul_eq_zero_of_left (by_contra fun hm => hn ((h.le hm).trans_lt (hx j hj))) _))

theorem pad_mem {P : J → Prop} {x : Subtype P → K}
    (hx : x ∈ piece K (b ∘ Subtype.val) g) : pad P x ∈ piece K b g := by
  intro j hj
  rw [pad]
  split
  next h => exact hx ⟨j, h⟩ hj
  next => rfl

theorem pad_below {P : J → Prop} {x : Subtype P → K}
    (hx : Below (b ∘ Subtype.val) g x) : Below b g (pad P x) := by
  intro j hj
  by_cases h : P j
  · exact hx ⟨j, h⟩ (by simpa [pad, h] using hj)
  exact (hj (dite_eq_right h)).elim

theorem unpad_mem {P : J → Prop} {x : J → K} (hx : x ∈ piece K b g) :
    (fun i : Subtype P => x i.val) ∈ piece K (b ∘ Subtype.val) g :=
  fun _ h => hx _ h

/-- Graded invertible basis change. -/
structure Change (K : Type u) [Field K] (a : I → Grade) [Fintype I] where
  /-- Matrix with the new basis as columns. -/
  mat : Matrix I I K
  graded : Graded a a mat
  inj : Function.Injective mat.mulVec

namespace Change

variable [Fintype I] (C : Change K a)

theorem inv_mem {x : I → K} (hx : x ∈ piece K a g) : inverse C.mat *ᵥ x ∈ piece K a g := by
  let U := piece K a g
  let f : U →ₗ[K] U := C.mat.mulVecLin.restrict (fun _ hy => C.graded.mulVec hy)
  have hf : Function.Injective f := fun _ _ he => Subtype.ext
    (C.inj (congrArg Subtype.val he))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hf ⟨x, hx⟩
  have he : C.mat *ᵥ y.val = x := congrArg Subtype.val hy
  rw [← he, inverse_left C.inj]
  exact y.property

theorem inv_graded : Graded a a (inverse C.mat) := by
  intro i
  rw [← mulVec_single_one]
  exact C.inv_mem (single_mem i)

end Change

/-- Irredundancy expressed by strict support of every homogeneous relation. -/
def NoRedundancy [Fintype J] (M : Matrix I J K) (b : J → Grade) : Prop :=
  ∀ {g : Grade} {x : J → K}, x ∈ piece K b g → M *ᵥ x = 0 → Below b g x

end TopComb.BigradedAlgorithm
