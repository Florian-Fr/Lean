module

public import TopComb.Pyramid.Sweep

/-!
# Quotient labels for the relative half of the filtration

On passing to homology relative to an upper band, keep the full-band
labels outside the image of that band. The missing basis vectors come
from the kernel in the previous degree.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

variable {k : Type u} [Field k] {I : Type} {A B C D : I → Prop}
variable {V W X Y Z : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

/-- The surviving full-space vectors form a basis for the image in the pair. -/
theorem quotient_part {E : Frame k V A} {F : Frame k W B}
    {f : V →ₗ[k] W} {g : W →ₗ[k] X} (hf : Carries E F f) (he : Function.Exact f g) :
    Part (LinearMap.range g) (fun i => B i ∧ ¬ A i) (g ∘ F.vec) := by
  refine ⟨fun i _ => ⟨F.vec i,rfl⟩,?_,?_⟩
  · rintro T ht _ ⟨x,rfl⟩
    apply F.all_mem (T.comap g) _ x
    intro i hi
    by_cases ha : A i
    · rw [Submodule.mem_comap,← hf i ha,he.apply_apply_eq_zero]
      exact T.zero_mem
    exact ht i ⟨hi,ha⟩
  intro i hi
  have h0 : F.coord i ∘ₗ f = 0 := by
    apply E.ext
    intro j hj
    rw [LinearMap.comp_apply,hf j hj,F.delta,ite_eq_right]
    · rfl
    rintro ⟨rfl,_⟩
    exact hi.2 hj
  obtain ⟨l,hl⟩ := descend g (F.coord i) (by
    intro x hx
    obtain ⟨y,rfl⟩ := (he x).mp hx
    exact LinearMap.congr_fun h0 y)
  exact ⟨l,fun j _ => by rw [Function.comp_apply,hl,F.delta]; simp [hi.1]⟩

/-- Adjust a lift by an element from the fixed full space. This makes
the bases compatible along the entire sequence of relative groups. -/
theorem adjust {a : V →ₗ[k] X} {b : V →ₗ[k] Y} {f : X →ₗ[k] W}
    {g : Y →ₗ[k] Z} {u : X →ₗ[k] Y} {v : W →ₗ[k] Z}
    (h : Function.Exact a f) (h' : Function.Exact b g)
    (hu : u.comp a = b) (hv : g.comp u = v.comp f)
    {x : W} {y : Y} (hx : x ∈ LinearMap.range f) (hy : g y = v x) :
    ∃ w, f w = x ∧ u w = y := by
  obtain ⟨t,rfl⟩ := hx
  have hz : g (y - u t) = 0 := by
    rw [map_sub,hy,show g (u t) = v (f t) from LinearMap.congr_fun hv t,sub_self]
  obtain ⟨z,hz'⟩ := (h' _).mp hz
  refine ⟨t+a z,?_,?_⟩
  · rw [map_add,h.apply_apply_eq_zero,add_zero]
  rw [map_add,← LinearMap.comp_apply,hu,hz',add_comm,sub_add_cancel]

end TopComb.Pyramid
