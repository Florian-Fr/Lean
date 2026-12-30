module

public import TopComb.ZigzagDistance.LevelSets

/-!
# Bases with a common set of interval labels

A label can disappear and can move to a different homological degree.
The vector of an absent label is zero. A compatible map carries a
source basis vector to the target vector with the same label.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

/-- A basis indexed by the labels present at one vertex of a diagram. -/
structure Frame (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V]
    {I : Type} (A : I → Prop) where
  /-- Active labels give the basis indices. -/
  basis : Basis {i // A i} k V

variable {k : Type u} [Field k] {I : Type} {A B C D : I → Prop}
variable {V W X Y Z : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

namespace Frame

variable (E : Frame k V A)

/-- Extend the basis by zero on absent labels. -/
def vec (i : I) : V := if h : A i then E.basis ⟨i,h⟩ else 0

/-- Extend the coordinate functionals by zero as well. -/
def coord (i : I) : V →ₗ[k] k := if h : A i then E.basis.coord ⟨i,h⟩ else 0

theorem on {i : I} (h : A i) : E.vec i = E.basis ⟨i,h⟩ := dite_eq_left h

theorem off {i : I} (h : ¬ A i) : E.vec i = 0 := dite_eq_right h

theorem coord_on {i : I} (h : A i) : E.coord i = E.basis.coord ⟨i,h⟩ := dite_eq_left h

theorem delta (i j : I) : E.coord i (E.vec j) = if i = j ∧ A i then 1 else 0 := by
  by_cases hi : A i
  · by_cases hj : A j
    · rw [coord_on E hi,on E hj,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
      simp [hi,eq_comm]
    rw [off E hj,map_zero,ite_eq_right]
    rintro ⟨rfl,h⟩
    exact hj h
  simp [coord,hi]

theorem ext {f g : V →ₗ[k] W} (h : ∀ i, A i → f (E.vec i) = g (E.vec i)) :
    f = g := by
  apply E.basis.ext
  rintro ⟨i,hi⟩
  simpa only [on E hi] using h i hi

theorem all_mem (S : Submodule k V) (h : ∀ i, A i → E.vec i ∈ S) (x : V) : x ∈ S := by
  suffices ⊤ ≤ S from this trivial
  rw [← E.basis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,hi⟩,rfl⟩
  exact (E.on hi) ▸ h i hi

theorem supported (S : Submodule k V) (x : V)
    (h : ∀ i, A i → E.coord i x ≠ 0 → E.vec i ∈ S) : x ∈ S := by
  rw [← E.basis.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Submodule.sum_mem
  rintro ⟨i,hi⟩ hm
  apply Submodule.smul_mem
  rw [← E.on hi]
  apply h i hi
  rw [coord_on E hi,Basis.coord_apply]
  exact Finsupp.mem_support_iff.mp hm

end Frame

/-- Compatibility on a single arrow. -/
def Carries (E : Frame k V A) (F : Frame k W B) (f : V →ₗ[k] W) :=
  ∀ i, A i → f (E.vec i) = F.vec i

theorem Carries.coordinate {E : Frame k V A} {F : Frame k W B} {f : V →ₗ[k] W}
    (h : Carries E F f) {i : I} (hi : A i) (hj : B i) (x : V) :
    F.coord i (f x) = E.coord i x := by
  suffices F.coord i ∘ₗ f = E.coord i from LinearMap.congr_fun this x
  apply E.ext
  intro j ha
  rw [LinearMap.comp_apply,h j ha,Frame.delta,Frame.delta]
  simp [hi,hj]

theorem Carries.comp {E : Frame k V A} {F : Frame k W B} {G : Frame k X C}
    {f : V →ₗ[k] W} {g : W →ₗ[k] X} (h : Carries E F f) (l : Carries F G g)
    (mid : ∀ i, A i → C i → B i) : Carries E G (g ∘ₗ f) := by
  intro i hi
  rw [LinearMap.comp_apply,h i hi]
  by_cases hj : B i
  · exact l i hj
  rw [F.off hj,map_zero,G.off (mt (mid i hi) hj)]

end TopComb.Pyramid
