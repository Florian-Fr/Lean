module

public import TopologicalFLM.SignedFaceMatrices

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {A F : Type} [DecidableEq A] [Field F]
abbrev faceWidth (fs : List (List A)) (n : ℕ) := (level fs n).length
def Z (F : Type) [Field F] (fs : List (List A)) (n : ℕ) :=
  cycles (F := F) (faceWidth fs n) (rows (level fs n) (level fs (n+1)))
def B (F : Type) [Field F] (fs : List (List A)) (n : ℕ) :=
  space (faceWidth fs n) (incoming (F := F) (lower fs n) (level fs n))

def Closed (fs : List (List A)) (d : ℕ) (f : List A → F) :=
  ∀ w ∈ level fs (d+1), delta f w = 0

omit [DecidableEq A] in
theorem front_mem {fs : List (List A)} (h : Presentation fs) (a b : ℕ) {w : List A}
    (hw : w ∈ level fs (a+b)) : w.take (a+1) ∈ level fs a := by
  obtain ⟨hm,hl⟩ := mem_level.mp hw
  have e : (w.take (a+1)).length = a+1 := by simp [hl]
  exact mem_level.mpr ⟨h.closed _ hm _ (List.take_sublist ..) (by intro k;simp [k] at e),e⟩
omit [DecidableEq A] in
theorem back_mem {fs : List (List A)} (h : Presentation fs) (a b : ℕ) {w : List A}
    (hw : w ∈ level fs (a+b)) : w.drop a ∈ level fs b := by
  obtain ⟨hm,hl⟩ := mem_level.mp hw
  have e : (w.drop a).length = b+1 := by simp [hl];omega
  exact mem_level.mpr ⟨h.closed _ hm _ (List.drop_sublist ..) (by intro k;simp [k] at e),e⟩

omit [DecidableEq A] in
theorem cup_closed {fs : List (List A)} (h : Presentation fs) (a b : ℕ) {f g : List A → F}
    (hf : Closed fs a f) (hg : Closed fs b g) : Closed fs (a+b) (cup a f g) := by
  intro w hw
  have hh : w ∈ level fs ((a+1)+b) := by simpa only [Nat.succ_add] using hw
  have hfront := hf _ (front_mem h (a+1) b hh)
  have hback := hg _ (back_mem h a (b+1) hw)
  rw [delta_cup a _ _ w (by have := (mem_level.mp hw).2;omega)]
  simp [cup,hfront,hback]

theorem closed_write {fs : List (List A)} (h : Presentation fs) (d : ℕ) {f : List A → F}
    (hf : Closed fs d f) : read _ ((level fs d).map f) ∈ Z F fs d := by
  apply (cycles_iff ..).mpr
  intro w hw
  exact (delta_congr w (fun i => eval_write _ (level_nodup h _) _ (deleted_face h hw i))).trans (hf w hw)

def cupVector (fs : List (List A)) (a b : ℕ) (x y : List F) :=
  (level fs (a+b)).map (cup a (value (level fs a) x) (value (level fs b) y))

theorem cupVector_closed {fs : List (List A)} (h : Presentation fs) (a b : ℕ) (x y : List F)
    (hx : read _ x ∈ Z F fs a) (hy : read _ y ∈ Z F fs b) :
    read _ (cupVector fs a b x y) ∈ Z F fs (a+b) := by
  apply closed_write h
  apply cup_closed h a b
  · rw [funext (value_eq (level fs a) x)];exact (cycles_iff ..).mp hx
  rw [funext (value_eq (level fs b) y)];exact (cycles_iff ..).mp hy

def productCoords [DecidableEq F] (fs : List (List A)) (a b : ℕ) (x y : List F) :=
  let d := a+b
  qcoords (faceWidth fs d) (incoming (lower fs d) (level fs d)) (basisFaces fs d) (cupVector fs a b x y)

def productTable (F : Type) [Field F] [DecidableEq F] (fs : List (List A)) (a b : ℕ) :=
  (basisFaces (F := F) fs a).map (fun x => (basisFaces fs b).map (fun y => productCoords fs a b x y))

theorem productCoords_correct [DecidableEq F] {fs : List (List A)} (h : Presentation fs)
    (a b : ℕ) (x y : List F) (hx : read _ x ∈ Z F fs a) (hy : read _ y ∈ Z F fs b) :
    let d := a+b
    let c := productCoords fs a b x y
    (B F fs d).mkQ (combine (faceWidth fs d) (basisFaces fs d) (read _ c)) =
      (B F fs d).mkQ (read _ (cupVector fs a b x y)) := by
  apply qcoords_correct
  rw [(basisFaces_spec ..).1]
  exact Submodule.mem_map_of_mem (cupVector_closed h a b x y hx hy)

theorem basisFaces_closed [DecidableEq F] (fs : List (List A)) (d : ℕ) (x : List F) (hx : x ∈ basisFaces fs d) :
    read _ x ∈ Z F fs d :=
  (reps_cycles (faceWidth fs d) (incoming (lower fs d) (level fs d)) (rows (level fs d) (level fs (d+1)))) (in_space_of_mem _ hx)

theorem table_correct [DecidableEq F] {fs : List (List A)} (h : Presentation fs) (a b : ℕ)
    (i : Fin (basisFaces (F := F) fs a).length) (j : Fin (basisFaces (F := F) fs b).length) :
    let x := (basisFaces fs a).get i
    let y := (basisFaces fs b).get j
    let c := entry [] (entry [] (productTable F fs a b) i.val) j.val
    (B F fs (a+b)).mkQ (combine (faceWidth fs (a+b)) (basisFaces fs (a+b)) (read _ c)) =
      (B F fs (a+b)).mkQ (read _ (cupVector fs a b x y)) := by
  have ix {S T : Type} (s : List S) (f : S → T) (a₀ : T) (k : Fin s.length) :
      entry a₀ (s.map f) k.val = f (s.get k) := by
    simp [entry,List.headD_eq_head?_getD,List.head?_drop,k.isLt]
  dsimp only
  rw [productTable,ix,ix]
  exact productCoords_correct h a b _ _ (basisFaces_closed _ _ _ (List.get_mem ..))
    (basisFaces_closed _ _ _ (List.get_mem ..))

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
