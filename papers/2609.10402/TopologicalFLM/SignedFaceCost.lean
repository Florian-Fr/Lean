module

public import TopologicalFLM.FaceCupTable
public import TopologicalFLM.FaceListTape

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {A F E : Type} [DecidableEq A] [Wire A] [Wire E] [Field F] [DecidableEq F] [Fintype F] [Wire F]
variable {fs s t : E → List (List A)} {a b : E → ℕ} {v z : E → List F} {w u : E → List A}

omit [DecidableEq A] in
theorem level_poly (hf : Poly fs) (ha : Poly a) : Poly (fun e => level (fs e) (a e)) :=
  hf.filter ((BinaryMatrix.length_poly.comp right).equal (ha.inc.comp left) nat_faithful)
omit [DecidableEq A] in
theorem lower_poly (hf : Poly fs) (ha : Poly a) : Poly (fun e => lower (fs e) (a e)) :=
  (ha.chooseZero (fixed []) (level_poly hf (ha.minus (fixed 1)))).congr (by
    intro e;generalize a e = d;cases d <;> simp [lower])

omit [DecidableEq F] [Fintype F] in
theorem ind_poly (vert : Faithful A) (hu : Poly u) (hw : Poly w) :
    Poly (fun e => ind (F := F) (u e) (w e)) :=
  ((hu.equal hw vert.list).cond (fixed 1) (fixed 0)).congr (by intro e;simp [ind])

omit [DecidableEq F] in
theorem rows_poly (v₀ : A) (vert : Faithful A) (faith : Faithful F) (hs : Poly s) (ht : Poly t) :
    Poly (fun e => rows (F := F) (s e) (t e)) := ht.map ((hs.comp left).map
      (delta_poly (f := fun e : (E × List A) × List A => ind (F := F) e.2) v₀ faith left.snd (ind_poly vert left.snd right)))
omit [DecidableEq F] in
theorem incoming_poly (v₀ : A) (vert : Faithful A) (faith : Faithful F) (hs : Poly s) (ht : Poly t) :
    Poly (fun e => incoming (F := F) (s e) (t e)) := hs.map ((ht.comp left).map
      (delta_poly (f := fun e : (E × List A) × List A => ind (F := F) e.1.2) v₀ faith right (ind_poly vert left.fst.snd right)))
omit [DecidableEq F] in
theorem value_poly (vert : Faithful A) (faith : Faithful F) (hs : Poly s) (hv : Poly v) (hw : Poly w) :
    Poly (fun e => value (s e) (v e) (w e)) :=
  dot_poly faith (poly_enum (BinaryMatrix.length_poly.comp hs) ((entry_poly 0).comp ((hv.comp left).pair right)))
    (hs.map (ind_poly vert right (hw.comp left)))

theorem basisFaces_poly (v₀ : A) (vert : Faithful A) (faith : Faithful F) (hf : Poly fs) (ha : Poly a) :
    Poly (fun e => basisFaces (F := F) (fs e) (a e)) := by
  have s := level_poly hf ha
  exact reps_poly faith (BinaryMatrix.length_poly.comp s)
    (incoming_poly v₀ vert faith (lower_poly hf ha) s) (rows_poly v₀ vert faith s (level_poly hf ha.inc))

omit [DecidableEq F] in
theorem cupVector_poly (v₀ : A) (vert : Faithful A) (faith : Faithful F) (hf : Poly fs) (ha : Poly a)
    (hb : Poly b) (hv : Poly v) (hz : Poly z) : Poly (fun e => cupVector (fs e) (a e) (b e) (v e) (z e)) := by
  have mul := finite_lookup (faith.pair faith) (fun t : F × F => t.1*t.2) 0
  exact (level_poly hf (ha.plus hb)).map (mul.comp
    ((value_poly vert faith ((level_poly hf ha).comp left) (hv.comp left)
      ((take_poly v₀).comp (right.pair (ha.inc.comp left)))).pair
    (value_poly vert faith ((level_poly hf hb).comp left) (hz.comp left)
      (drop_poly.comp (right.pair (ha.comp left))))))

theorem productCoords_poly (v₀ : A) (vert : Faithful A) (faith : Faithful F) (hf : Poly fs) (ha : Poly a)
    (hb : Poly b) (hv : Poly v) (hz : Poly z) : Poly (fun e => productCoords (fs e) (a e) (b e) (v e) (z e)) := by
  have d := ha.plus hb
  have s := level_poly hf d
  have basis := basisFaces_poly v₀ vert faith hf d
  have inc := incoming_poly v₀ vert faith (lower_poly hf d) s
  exact (take_poly 0).comp ((coords_poly faith (BinaryMatrix.length_poly.comp s) (append.comp (basis.pair inc))
    (cupVector_poly v₀ vert faith hf ha hb hv hz)).pair (BinaryMatrix.length_poly.comp basis))

theorem productTable_poly (v₀ : A) (vert : Faithful A) (faith : Faithful F) (hf : Poly fs) (ha : Poly a)
    (hb : Poly b) : Poly (fun e => productTable F (fs e) (a e) (b e)) :=
  (basisFaces_poly v₀ vert faith hf ha).map (((basisFaces_poly v₀ vert faith hf hb).comp left).map
    (productCoords_poly v₀ vert faith (hf.comp left.fst) (ha.comp left.fst) (hb.comp left.fst) left.snd right))

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
