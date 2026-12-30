module

public import TopComb.Pyramid.Image

/-!
# Reflection across a Mayer–Vietoris diamond

A source label with no surviving neighbor contributes to the sink
one degree higher. The change in each other label takes place in the
same degree. The two exterior vector spaces and their bases are fixed.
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

variable {E : Frame k V A} {L : Frame k W B} {R : Frame k X C}
    {f : V →ₗ[k] W} {g : V →ₗ[k] X} {p : W →ₗ[k] Y} {q : X →ₗ[k] Y}
    (hf : Carries E L f) (hg : Carries E R g)
    (he : Function.Exact (f.prod (-g)) (p.coprod q)) (hm : ∀ i, B i → C i → A i)

include hf hg he hm

theorem compatible {F : Frame k Y D}
    (ht : ∀ i, D i → (B i ∨ C i) → Remain A B C i)
    (hu : ∀ i, Remain A B C i → F.vec i = imageVec L R p q i) :
    Carries L F p ∧ Carries R F q := by
  constructor
  · intro i hi
    by_cases hh : Remain A B C i
    · rw [hu i hh,imageVec,ite_eq_left hi]
    rw [left_zero hf hg he i hi hh,F.off (fun h => hh (ht i h (.inl hi)))]
  intro i hi
  by_cases hh : Remain A B C i
  · rw [hu i hh,image_right hf hg he hm i hi]
  rw [right_zero hf hg he i hi hh,F.off (fun h => hh (ht i h (.inr hi)))]

/-- Reflection in degree zero, where the map into the union is surjective. -/
theorem base (hs : Function.Surjective (p.coprod q)) (hu : ∀ i, D i ↔ Remain A B C i) :
    ∃ F : Frame k Y D, Carries L F p ∧ Carries R F q := by
  have h := image_part hf hg he hm
  rw [LinearMap.range_eq_top.mpr hs,← show D = Remain A B C from funext fun i => propext (hu i)]
    at h
  obtain ⟨F,hF⟩ := complete _ h
  exact ⟨F,compatible hf hg he hm (fun i hi _ => (hu i).mp hi)
    (fun i hi => hF i ((hu i).mpr hi))⟩

omit hf hg he hm in
theorem connecting (δ : Y →ₗ[k] V)
    (u : Carries E L f) (v : Carries E R g) (h : Function.Exact δ (f.prod (-g))) :
    (∀ x, ∀ i, A i → E.coord i (δ x) ≠ 0 → Isolated A B C i) ∧
      ∃ b : I → Y, ∀ i, Isolated A B C i → δ (b i) = E.vec i := by
  constructor
  · intro x i hi hn
    have hz := h.apply_apply_eq_zero x
    have h₁ : f (δ x) = 0 := congrArg Prod.fst hz
    have h₂ : -(g (δ x)) = 0 := congrArg Prod.snd hz
    refine ⟨hi,fun hb => hn ?_,fun hc => hn ?_⟩
    · rw [← u.coordinate hi hb,h₁,map_zero]
    rw [← v.coordinate hi hc,neg_eq_zero.mp h₂,map_zero]
  have hh (i : I) : ∃ y, Isolated A B C i → δ y = E.vec i := by
    by_cases hi : Isolated A B C i
    · have h0 : (f.prod (-g)) (E.vec i) = 0 := by
        change (f (E.vec i),-(g (E.vec i))) = (0,0)
        rw [u i hi.1,v i hi.1,L.off hi.2.1,R.off hi.2.2,neg_zero]
      obtain ⟨y,hy⟩ := (h _).mp h0
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose b hb using hh
  exact ⟨b,hb⟩

/-- The strong diamond rule. The isolated labels at the source in the
previous degree must be distinct from all current side labels. -/
theorem reflect {A' B' C' : I → Prop}
    {U T : Type u} [AddCommGroup U] [Module k U] [AddCommGroup T] [Module k T]
    {E' : Frame k Z A'} {L' : Frame k U B'} {R' : Frame k T C'}
    {f' : Z →ₗ[k] U} {g' : Z →ₗ[k] T}
    (hf' : Carries E' L' f') (hg' : Carries E' R' g') (δ : Y →ₗ[k] Z)
    (hs : Function.Exact (p.coprod q) δ) (ht : Function.Exact δ (f'.prod (-g')))
    (hd : ∀ i, Isolated A' B' C' i → ¬ (B i ∨ C i))
    (hu : ∀ i, D i ↔ Remain A B C i ∨ Isolated A' B' C' i) :
    ∃ F : Frame k Y D, Carries L F p ∧ Carries R F q := by
  obtain ⟨hc,b,hb⟩ := connecting δ hf' hg' ht
  have h := image_part hf hg he hm
  rw [← hs.linearMap_ker_eq] at h
  obtain ⟨F,hF,_⟩ := splice δ E' _ b h (fun _ hi => hi.1) hc hb
    (fun i hi hj => hd i hj hi.1) hu
  refine ⟨F,compatible hf hg he hm ?_ hF⟩
  intro i hi hj
  exact ((hu i).mp hi).resolve_right (fun h => hd i h hj)

end TopComb.Pyramid
