module

public import TopComb.Pyramid.Splice

/-!
# The image term of an exact diamond

At a reflection from a source to a sink, the two sides are identified
on labels present at all three lower vertices. A label present in the
source and exactly one side dies. A label on just one side persists.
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

/-- Labels retained in the cokernel of the signed map. -/
def Remain (A B C : I → Prop) (i : I) := (B i ∨ C i) ∧ (A i → B i ∧ C i)

/-- A source summand supported on the middle vertex alone. -/
def Isolated (A B C : I → Prop) (i : I) := A i ∧ ¬ B i ∧ ¬ C i

variable {E : Frame k V A} {L : Frame k W B} {R : Frame k X C}
    {f : V →ₗ[k] W} {g : V →ₗ[k] X} {p : W →ₗ[k] Y} {q : X →ₗ[k] Y}

/-- The vectors of the two sides always have the same image on a common label. -/
theorem agree (hf : Carries E L f) (hg : Carries E R g)
    (he : Function.Exact (f.prod (-g)) (p.coprod q)) (i : I) (h : A i) :
    p (L.vec i) = q (R.vec i) := by
  have h0 := he.apply_apply_eq_zero (E.vec i)
  change p (f (E.vec i)) + q ((-g) (E.vec i)) = 0 at h0
  rwa [LinearMap.neg_apply,hf i h,hg i h,map_neg,← sub_eq_add_neg,sub_eq_zero] at h0

/-- A representative of the surviving label, using the left vector if available. -/
def imageVec (L : Frame k W B) (R : Frame k X C) (p : W →ₗ[k] Y) (q : X →ₗ[k] Y)
    (i : I) : Y := if B i then p (L.vec i) else q (R.vec i)

theorem image_right (hf : Carries E L f) (hg : Carries E R g)
    (he : Function.Exact (f.prod (-g)) (p.coprod q)) (hm : ∀ i, B i → C i → A i)
    (i : I) (hi : C i) : imageVec L R p q i = q (R.vec i) := by
  unfold imageVec
  split
  · rename_i h
    exact agree hf hg he i (hm i h hi)
  rfl

theorem left_zero (hf : Carries E L f) (hg : Carries E R g)
    (he : Function.Exact (f.prod (-g)) (p.coprod q))
    (i : I) (hi : B i) (h : ¬ Remain A B C i) : p (L.vec i) = 0 := by
  by_cases ha : A i
  · have hn : ¬ C i := fun hc => h ⟨.inl hi,fun _ => ⟨hi,hc⟩⟩
    rw [agree hf hg he i ha,R.off hn,map_zero]
  exact (h ⟨.inl hi,fun hi' => (ha hi').elim⟩).elim

theorem right_zero (hf : Carries E L f) (hg : Carries E R g)
    (he : Function.Exact (f.prod (-g)) (p.coprod q))
    (i : I) (hi : C i) (h : ¬ Remain A B C i) : q (R.vec i) = 0 := by
  by_cases ha : A i
  · have hn : ¬ B i := fun hb => h ⟨.inr hi,fun _ => ⟨hb,hi⟩⟩
    rw [← agree hf hg he i ha,L.off hn,map_zero]
  exact (h ⟨.inr hi,fun hi' => (ha hi').elim⟩).elim

theorem image_part (hf : Carries E L f) (hg : Carries E R g)
    (he : Function.Exact (f.prod (-g)) (p.coprod q)) (hm : ∀ i, B i → C i → A i) :
    Part (LinearMap.range (p.coprod q)) (Remain A B C) (imageVec L R p q) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    unfold imageVec
    split
    · exact ⟨(L.vec i,0),by simp⟩
    exact ⟨(0,R.vec i),by simp⟩
  · rintro T ht _ ⟨⟨x,y⟩,rfl⟩
    apply T.add_mem
    · refine L.all_mem (T.comap p) ?_ x
      intro i hi
      by_cases h : Remain A B C i
      · simpa only [imageVec,ite_eq_left hi,Submodule.mem_comap] using ht i h
      rw [Submodule.mem_comap,left_zero hf hg he i hi h]
      exact T.zero_mem
    refine R.all_mem (T.comap q) ?_ y
    intro i hi
    by_cases h : Remain A B C i
    · rw [Submodule.mem_comap,← image_right hf hg he hm i hi]
      exact ht i h
    rw [Submodule.mem_comap,right_zero hf hg he i hi h]
    exact T.zero_mem
  intro i hi
  let c := (L.coord i).coprod (R.coord i)
  have hz : c ∘ₗ (f.prod (-g)) = 0 := by
    apply E.ext
    intro j hj
    change L.coord i (f (E.vec j)) + R.coord i ((-g) (E.vec j)) = 0
    rw [LinearMap.neg_apply,hf j hj,hg j hj,map_neg,L.delta,R.delta]
    by_cases h : i = j
    · subst j
      simp [(hi.2 hj).1,(hi.2 hj).2]
    simp [h]
  obtain ⟨l,hl⟩ := descend (p.coprod q) c (by
    intro x hx
    obtain ⟨y,rfl⟩ := (he x).mp hx
    exact LinearMap.congr_fun hz y)
  refine ⟨l,fun j hj => ?_⟩
  rcases hj.1 with h | h
  · rw [imageVec,ite_eq_left h]
    have ht := hl (L.vec j,0)
    simp only [c,LinearMap.coprod_apply,map_zero,add_zero,L.delta] at ht
    rw [ht]
    by_cases h' : i = j
    · subst j
      simp [h]
    simp [h']
  rw [image_right hf hg he hm j h]
  have ht := hl (0,R.vec j)
  simp only [c,LinearMap.coprod_apply,map_zero,zero_add,R.delta] at ht
  rw [ht]
  by_cases h' : i = j
  · subst j
    simp [h]
  simp [h']

end TopComb.Pyramid
