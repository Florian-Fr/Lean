module

public import TopologicalFLM.SignedFaceCost
public import TopologicalFLM.FaceTapeDecode
public import TopologicalFLM.FullFacePresentation

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {F A : Type} [Field F] [DecidableEq F] [DecidableEq A]

def expandCol (d : ℕ) (s : Columns F) (v : List F) :=
  enum d (fun i => dot (pad s.length v) (s.map (fun u => entry 0 u i)))

omit [DecidableEq F] in
theorem read_expand (d : ℕ) (s : Columns F) (v : List F) :
    read d (expandCol d s v) = combine d s (read _ v) := by
  funext i
  change entry 0 (enum d _) i.val = _
  rw [entry_enum,dot_eq s.length _ _ (by simp [pad]),read_pad]
  have h (j : Fin s.length) : read s.length (s.map (fun u => entry 0 u i.val)) j = entry 0 (s.get j) i.val := by
    simp [FieldMatrix.read,entry,List.headD_eq_head?_getD,List.head?_drop,j.isLt]
  simp only [form,LinearMap.coe_mk,AddHom.coe_mk,h,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul];rfl

abbrev rank (F : Type) [Field F] [DecidableEq F] (fs : List (List A)) (d : ℕ) := (basisFaces (F := F) fs d).length
def representative (fs : List (List A)) (d : ℕ) (x : List F) := expandCol (faceWidth fs d) (basisFaces fs d) x
def unitCoords (F : Type) [Field F] [DecidableEq F] (fs : List (List A)) :=
  qcoords (faceWidth fs 0) (incoming (lower fs 0) (level fs 0)) (basisFaces fs 0) ((level fs 0).map (fun _ => (1:F)))
def faceOps (F : Type) [Field F] [DecidableEq F] (fs : List (List A)) : Ops F (List F) where
  one := unitCoords F fs
  atoms d := units F (rank F fs d)
  times a b x y := productCoords fs a b (representative fs a x) (representative fs b y)
  thin d s := select (rank F fs d) [] s
  solve d s z := read s.length (coords (rank F fs d) s z)

section Cost
variable {E : Type} [Wire E] [Wire F] [Fintype F] {fs : E → Raw} {n : E → ℕ} {s : E → Columns F} {v : E → List F}
omit [DecidableEq F] in
theorem expandCol_poly (h : Faithful F) (hd : Poly n) (hs : Poly s) (hv : Poly v) :
    Poly (fun e => expandCol (n e) (s e) (v e)) := by
  have p : Poly (fun e => pad (s e).length (v e)) :=
    poly_enum (BinaryMatrix.length_poly.comp hs) ((entry_poly 0).comp ((hv.comp left).pair right))
  exact poly_enum hd (dot_poly h (p.comp left) ((hs.comp left).map ((entry_poly 0).comp (right.pair left.snd))))

theorem rank_poly (h : Faithful F) (hf : Poly fs) (hd : Poly n) : Poly (fun e => rank F (fs e) (n e)) :=
  BinaryMatrix.length_poly.comp (basisFaces_poly ⟨[]⟩ label_faithful h hf hd)
theorem representative_poly (h : Faithful F) (hf : Poly fs) (hd : Poly n) (hv : Poly v) :
    Poly (fun e => representative (fs e) (n e) (v e)) :=
  expandCol_poly h (BinaryMatrix.length_poly.comp (level_poly hf hd)) (basisFaces_poly ⟨[]⟩ label_faithful h hf hd) hv
theorem unitCoords_poly (h : Faithful F) (hf : Poly fs) : Poly (fun e => unitCoords F (fs e)) := by
  have z := level_poly hf (fixed 0)
  have b := basisFaces_poly ⟨[]⟩ label_faithful h hf (fixed 0)
  have inc := incoming_poly ⟨[]⟩ label_faithful h (lower_poly hf (fixed 0)) z
  exact (take_poly 0).comp ((coords_poly h (BinaryMatrix.length_poly.comp z) (append.comp (b.pair inc))
    (z.map (fixed 1))).pair (BinaryMatrix.length_poly.comp b))

/-- All six operations required by the facet program, with their bit-cost certificates. -/
def linearKit (h : Faithful F) : LinearKit F where
  scalar := h
  ambient := encodeFaces
  ops x := faceOps F (decodeFaces x)
  build := encode_poly
  unit := unitCoords_poly h decode_poly
  basis := units_poly.comp (rank_poly h (decode_poly.comp left) right)
  product := by
    let fs := fun x : Factors Label F => decodeFaces x.1.1.1.1
    have hf : Poly fs := decode_poly.comp left.fst.fst.fst
    exact productCoords_poly ⟨[]⟩ label_faithful h hf left.fst.fst.snd left.fst.snd
      (representative_poly h hf left.fst.fst.snd left.snd) (representative_poly h hf left.fst.snd right)
  eliminate := select_poly h (rank_poly h (decode_poly.comp left.fst) left.snd) (fixed []) right
  express := by
    apply (coords_poly h (rank_poly h (decode_poly.comp left.fst.fst) left.fst.snd) left.snd right).congr
    intro x;apply List.ext_getElem (by simp [faceOps,coords])
    intro i h₁ h₂
    simp only [faceOps,List.getElem_ofFn]
    have hi : i < x.1.2.length := by simpa [coords] using h₁
    exact (entry_get 0 _ ⟨i,h₁⟩).symm
  rank x d s := by
    let ls := decodeFaces x
    let k := rank F ls d
    have hk : k ≤ size x := (select_rank ..).trans ((List.length_filter_le _ ls).trans (decode_length x))
    exact ⟨(select_rank ..).trans hk,fun v hv => (select_shape k [] s v hv).le.trans hk⟩
end Cost

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
