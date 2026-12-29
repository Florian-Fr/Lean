module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

/-!
# Triangular maps preserve the volume

Let `F a` be measurable functions on `ℝ^ι`, and suppose that `F a x` depends only on the coordinates
`x b` whose rank `ρ b` is less than the rank of `a`. The map `x ↦ x + F x` is a bijection of `ℝ^ι`
that preserves the Lebesgue measure.

* `TopComb.measurePreserving_update_add`, `TopComb.bijective_update_add`: the change of one
  coordinate.
* `TopComb.measurePreserving_add_of_rank_lt`, `TopComb.bijective_add_of_rank_lt`: triangular maps.

A triangular map is a composition of changes of one coordinate, in the order of decreasing ranks. No
regularity of the functions `F a` is needed.
-/

@[expose] public section

open Finset MeasureTheory

namespace TopComb

variable {ι : Type*} [DecidableEq ι]

/-- The addition of a function of the other coordinates to one coordinate is bijective. -/
theorem bijective_update_add {a : ι} {f : (ι → ℝ) → ℝ}
    (h : ∀ x y : ι → ℝ, (∀ b ≠ a, x b = y b) → f x = f y) :
    Function.Bijective fun x : ι → ℝ => Function.update x a (x a + f x) := by
  have h1 (x : ι → ℝ) (c : ℝ) : f (Function.update x a c) = f x :=
    h _ _ fun b hb => Function.update_of_ne hb _ _
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => Function.update x a (x a - f x), ?_, ?_⟩ <;>
    intro x <;> simp [h1]

variable [Fintype ι]

/-- The addition of a measurable function of the other coordinates to one coordinate preserves the
Lebesgue measure. -/
theorem measurePreserving_update_add {a : ι} {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (h : ∀ x y : ι → ℝ, (∀ b ≠ a, x b = y b) → f x = f y) :
    MeasurePreserving fun x : ι → ℝ => Function.update x a (x a + f x) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ≠ a)
  have he : MeasurePreserving e := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ≠ a)
  let g : ({b // b ≠ a} → ℝ) → ℝ := fun u => f (e.symm (u, 0))
  have hg : Measurable g := hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have h1 : MeasurePreserving
      (fun p : ({b // b ≠ a} → ℝ) × ({b // ¬ b ≠ a} → ℝ) => (p.1, p.2 + fun _ => g p.1)) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun u w => w + fun _ => g u) ?_
      (Filter.Eventually.of_forall fun u => (measurePreserving_add_right volume _).map_eq)
    exact measurable_snd.add (Measurable.of_eval fun _ => hg.comp measurable_fst)
  have h2 : (fun x : ι → ℝ => Function.update x a (x a + f x)) = e.symm ∘
      (fun p : ({b // b ≠ a} → ℝ) × ({b // ¬ b ≠ a} → ℝ) => (p.1, p.2 + fun _ => g p.1)) ∘ e := by
    funext x
    refine e.injective ?_
    rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    have h3 : g (e x).1 = f x := h _ _ fun b hb => by
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hb]
    rw [h3]
    ext b
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, b.2]
    · obtain ⟨b, hb⟩ := b
      obtain rfl := not_not.1 hb
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  rw [h2]
  exact (he.symm e).comp (h1.comp he)

section Triangular

variable {ρ : ι → ℕ} {F : ι → (ι → ℝ) → ℝ}

omit [Fintype ι] in
private theorem triangular_step
    (h : ∀ a, ∀ x y : ι → ℝ, (∀ b, ρ b < ρ a → x b = y b) → F a x = F a y)
    {a : ι} {s : Finset ι} (ha : a ∉ s) (hs : ∀ b ∈ s, ρ a ≤ ρ b) :
    (fun (x : ι → ℝ) b => x b + if b ∈ insert a s then F b x else 0) =
      (fun x => Function.update x a (x a + F a x)) ∘
        fun (x : ι → ℝ) b => x b + if b ∈ s then F b x else 0 := by
  funext x b
  have h1 : F a (fun b => x b + if b ∈ s then F b x else 0) = F a x := h a _ _ fun b hb => by
    rw [ite_eq_right fun h2 => (hs b h2).not_gt hb, add_zero]
  rcases eq_or_ne b a with rfl | hb
  · simp [h1, ha]
  · simp [hb]

/-- **Triangular maps are bijective**: the map `x ↦ x + F x`, where `F a x` depends only on the
coordinates of a rank less than the rank of `a`. -/
theorem bijective_add_of_rank_lt
    (h : ∀ a, ∀ x y : ι → ℝ, (∀ b, ρ b < ρ a → x b = y b) → F a x = F a y) :
    Function.Bijective fun (x : ι → ℝ) a => x a + F a x := by
  suffices H : ∀ s : Finset ι,
      Function.Bijective fun (x : ι → ℝ) b => x b + if b ∈ s then F b x else 0 by
    simpa using H univ
  intro s
  induction s using Finset.induction_on_min_value ρ with
  | empty =>
    simp only [notMem_empty, ite_false, add_zero]
    exact Function.bijective_id
  | insert a s ha hs ih =>
    rw [triangular_step h ha hs]
    refine (bijective_update_add fun x y hxy => h a x y fun b hb => hxy b ?_).comp ih
    rintro rfl
    exact hb.false

/-- **Triangular maps preserve the volume**: the map `x ↦ x + F x`, where the functions `F a` are
measurable and `F a x` depends only on the coordinates of a rank less than the rank of `a`. -/
theorem measurePreserving_add_of_rank_lt (hF : ∀ a, Measurable (F a))
    (h : ∀ a, ∀ x y : ι → ℝ, (∀ b, ρ b < ρ a → x b = y b) → F a x = F a y) :
    MeasurePreserving fun (x : ι → ℝ) a => x a + F a x := by
  suffices H : ∀ s : Finset ι,
      MeasurePreserving fun (x : ι → ℝ) b => x b + if b ∈ s then F b x else 0 by
    simpa using H univ
  intro s
  induction s using Finset.induction_on_min_value ρ with
  | empty =>
    simp only [notMem_empty, ite_false, add_zero]
    exact MeasurePreserving.id volume
  | insert a s ha hs ih =>
    rw [triangular_step h ha hs]
    refine (measurePreserving_update_add (hF a) fun x y hxy => h a x y fun b hb => hxy b ?_).comp ih
    rintro rfl
    exact hb.false

end Triangular

end TopComb
