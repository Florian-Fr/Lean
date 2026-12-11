module

public import TopologicalFLM.FaceListTape

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
open Function TapeMachine.Bound

def rawTail (x : Label) : Label := ⟨(split x.bits).2⟩
def rawHead (x : Label) : Label := ⟨(split x.bits).1⟩
theorem rawTail_size (x : Label) : size (rawTail x) ≤ size x := by
  change (split x.bits).2.length ≤ x.bits.length
  by_cases h : x.bits=[]
  · simp [h,split]
  exact (suffix _ h).le
theorem rawHead_size (x : Label) : size (rawHead x) ≤ size x := by
  change (split x.bits).1.length ≤ x.bits.length
  generalize x.bits = w
  induction w using split.induct with
  | case1 => simp [split]
  | case2 x w ih => simp [split];omega
  | case3 x h₁ h₂ => cases x with
    | nil => decide
    | cons b t => cases b <;> cases t <;> simp_all [split]

theorem rawTail_poly : Poly rawTail := scan .right (by intro x;rfl) var rawTail_size
theorem rawHead_poly : Poly rawHead := scan .left (by intro x;rfl) var rawHead_size

def chunksN (x : Label) (n : ℕ) :=
  ((enum n (fun i => (rawTail^[i]) x)).filter (fun z => decide (z.bits ≠ []))).map rawHead
def chunks (x : Label) := chunksN x (size x)
def decodeFaces (x : Label) := (chunks x).map chunks
def encodeFaces (fs : Raw) : Label := ⟨enc fs⟩

theorem chunks_poly : Poly chunks := by
  have bound (i : ℕ) (x : Label) : size ((rawTail^[i]) x) ≤ size x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => exact (ih (rawTail x)).trans (rawTail_size x)
  have j : Poly (fun t : Label × ℕ => (rawTail^[t.2]) t.1) :=
    iter rawTail_poly left right var (by
      rintro ⟨x,n⟩ i _
      exact (bound i x).trans (by simp;omega))
  have nonempty : Poly (fun x : Label => decide (x.bits ≠ [])) :=
    (ident.choose (fixed false) (fixed true)).congr (by rintro ⟨w⟩;cases w <;> simp [size,enc])
  exact ((poly_enum (f := fun x i => (rawTail^[i]) x) measure j).filter (nonempty.comp right)).map (rawHead_poly.comp right)

theorem decode_poly : Poly decodeFaces := chunks_poly.map (chunks_poly.comp right)
theorem encode_poly : Poly encodeFaces := ident.raw

theorem chunks_encodedN (s : List Label) (n : ℕ) : chunksN ⟨enc s⟩ n = s.take n := by
  induction n generalizing s with
  | zero => simp [chunksN,enum]
  | succ n ih =>
    have step (x : Label) : chunksN x (n+1) =
        (if x.bits=[] then [] else [rawHead x]) ++ chunksN (rawTail x) n := by
      simp only [chunksN,enum,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
        Nat.succ_eq_add_one,iterate_succ_apply,iterate_zero_apply]
      by_cases h : x.bits=[] <;> simp [h]
    rw [step]
    cases s with
    | nil =>
      have h := ih []
      simpa [rawTail,split] using h
    | cons u s =>
      have e : pack (enc u) (enc s) ≠ [] := by cases u with | mk w => cases w <;> simp [pack,enc]
      simp [enc_cons,e,rawHead,rawTail,ih];rfl
theorem chunks_length (x : Label) : (chunks x).length ≤ size x := by
  unfold chunks chunksN
  simpa using List.length_filter_le (fun z : Label => decide (z.bits ≠ [])) (enum (size x) (fun i => (rawTail^[i]) x))
theorem decode_length (x : Label) : (decodeFaces x).length ≤ size x := by simpa [decodeFaces] using chunks_length x
theorem decode_encode (s : Raw) : decodeFaces (encodeFaces s) = s := by
  have h (l : List Label) : chunks ⟨enc l⟩ = l := by
    rw [chunks,chunks_encodedN];exact List.take_of_length_le (length_le l)
  let a : List Label := s.map (fun l => ⟨enc l⟩)
  have e : enc a = enc s := by induction s <;> simp_all [a,enc]
  change (chunks ⟨enc s⟩).map chunks = s
  rw [← e,h]
  simp [a,Function.comp_def,h]

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
