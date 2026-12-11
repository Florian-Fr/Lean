module

public import TopologicalFLM.FaceCupTable

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {A F : Type} [DecidableEq A] [Field F] {fs : List (List A)}

def wordVec (fs : List (List A)) (n : ℕ) (f : List A → F) := read (faceWidth fs n) ((level fs n).map f)

omit [DecidableEq A] in
private theorem change_word (d : ℕ) {f g : List A → F} (he : ∀ w ∈ level fs d, f w = g w) :
    wordVec fs d f = wordVec fs d g := by
  funext j
  simp only [wordVec,read_map]
  exact he _ (List.get_mem ..)

theorem exact_differential (h : Presentation fs) (d : ℕ) (f : List A → F) :
    wordVec fs (d+1) (delta f) ∈ B F fs (d+1) := by
  apply (boundaries_iff ..).mpr
  refine ⟨read _ ((level fs d).map f),fun j => ?_⟩
  change delta (eval (level fs d) _) _ = _
  rw [wordVec,read_map]
  apply delta_congr
  intro i
  exact eval_write _ (level_nodup h d) _ (deleted_face h (List.get_mem _ j) i)

private theorem primitive {d : ℕ} {f : List A → F} (hx : wordVec fs (d+1) f ∈ B F fs (d+1)) :
    ∃ p : List A → F, ∀ w ∈ level fs (d+1), delta p w = f w := by
  obtain ⟨c,hc⟩ := (boundaries_iff ..).mp hx
  refine ⟨eval (level fs d) c,fun w hw => ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  exact (hc j).trans (read_map ..)

private theorem exact_zero {f : List A → F} (hx : wordVec fs 0 f ∈ B F fs 0) :
    ∀ w ∈ level fs 0, f w = 0 := by
  have eq : B F fs 0 = ⊥ := by simp [B,incoming,lower,space_nil]
  rw [eq,Submodule.mem_bot] at hx
  intro w hw
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  exact (read_map f j).symm.trans (congrFun hx j)

omit [DecidableEq A] in
private theorem write_zero (d : ℕ) {f : List A → F} (h : ∀ w ∈ level fs d, f w = 0) :
    wordVec fs d f = 0 := by funext j;rw [wordVec,read_map];exact h _ (List.get_mem ..)

theorem exact_cup_left (h : Presentation fs) (a b : ℕ) {f g : List A → F}
    (hf : wordVec fs a f ∈ B F fs a) (hg : Closed fs b g) :
    wordVec fs (a+b) (cup a f g) ∈ B F fs (a+b) := by
  cases a with
  | zero =>
    rw [write_zero _ (fun w hw => by rw [cup,exact_zero hf _ (front_mem h 0 b hw),zero_mul])]
    exact Submodule.zero_mem _
  | succ a =>
    obtain ⟨p,hp⟩ := primitive hf
    have same : wordVec fs ((a+1)+b) (cup (a+1) f g) =
        wordVec fs ((a+1)+b) (delta (cup a p g)) := by
      apply change_word;intro w hw
      have hback := hg _ (back_mem h a (b+1) (by simpa only [Nat.succ_add,Nat.add_succ] using hw))
      rw [delta_cup a p g w (by have := (mem_level.mp hw).2;omega)]
      simp [cup,hp _ (front_mem h (a+1) b hw),hback]
    rw [same,Nat.succ_add]
    exact exact_differential h (a+b) _

theorem exact_cup_right (h : Presentation fs) (a b : ℕ) {f g : List A → F}
    (hf : Closed fs a f) (hg : wordVec fs b g ∈ B F fs b) :
    wordVec fs (a+b) (cup a f g) ∈ B F fs (a+b) := by
  cases b with
  | zero =>
    rw [write_zero _ (fun w hw => by rw [cup,exact_zero hg _ (back_mem h a 0 hw),mul_zero])]
    exact Submodule.zero_mem _
  | succ b =>
    obtain ⟨p,hp⟩ := primitive hg
    let t := (-1:F)^a
    have sq : t*t = 1 := by dsimp [t];rw [← mul_pow];simp
    have same : wordVec fs (a+(b+1)) (cup a f g) = t • wordVec fs (a+(b+1)) (delta (cup a f p)) := by
      funext j
      let w := (level fs (a+(b+1))).get j
      have hw : w ∈ level fs (a+(b+1)) := List.get_mem .. 
      have hfront := hf _ (front_mem h (a+1) b (by simpa only [Nat.succ_add,Nat.add_succ] using hw))
      simp only [Pi.smul_apply,smul_eq_mul,wordVec,read_map]
      change cup a f g w = t * delta (cup a f p) w
      rw [delta_cup a f p w (by have := (mem_level.mp hw).2;omega)]
      simp only [cup,hfront,zero_mul,zero_add,hp _ (back_mem h a (b+1) hw)]
      change _ = t * (t * _)
      rw [← mul_assoc,sq,one_mul]
    rw [same]
    exact Submodule.smul_mem _ _ (exact_differential h (a+b) _)

/-- Changing either cocycle by a coboundary preserves the class of the computed cup product. -/
theorem cup_class_congr (h : Presentation fs) (a b : ℕ) (f f' g g' : List A → F)
    (hf : Closed fs a f') (hg : Closed fs b g)
    (ef : (B F fs a).mkQ (wordVec fs a f) = (B F fs a).mkQ (wordVec fs a f'))
    (eg : (B F fs b).mkQ (wordVec fs b g) = (B F fs b).mkQ (wordVec fs b g')) :
    (B F fs (a+b)).mkQ (wordVec fs (a+b) (cup a f g)) =
      (B F fs (a+b)).mkQ (wordVec fs (a+b) (cup a f' g')) := by
  have diff (d : ℕ) (u v : List A → F) : wordVec fs d (fun w => u w-v w) = wordVec fs d u - wordVec fs d v := by
    funext j;simp [wordVec,read_map]
  have e₁ := (Submodule.Quotient.eq _).mp ef
  have e₂ := (Submodule.Quotient.eq _).mp eg
  rw [← diff] at e₁ e₂
  have l := exact_cup_left h a b e₁ hg
  have r := exact_cup_right h a b hf e₂
  apply (Submodule.Quotient.eq _).mpr
  convert (B F fs (a+b)).add_mem l r using 1
  funext j;simp [wordVec,read_map,cup];ring

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
