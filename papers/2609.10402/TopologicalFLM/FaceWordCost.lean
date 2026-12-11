module

public import TopologicalFLM.FaceWordSystems

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FaceWords
open TopComb

open BinaryMatrix
variable {E A : Type} [Wire E] [Wire A] [DecidableEq A]
variable {s : E → A → A} {vs u v : E → List A} {fs : E → Facets A}

theorem bool_faithful : Faithful Bool := by intro x y;cases x <;> cases y <;> decide
theorem not_poly : Poly Bool.not := (ident.cond (fixed false) (fixed true)).congr (by rintro (_|_) <;> rfl)
theorem and_poly : Poly (fun x : Bool × Bool => x.1 && x.2) :=
  (left.cond right (fixed false)).congr (by rintro ⟨(_|_),_⟩ <;> rfl)
theorem or_poly : Poly (fun x : Bool × Bool => x.1 || x.2) :=
  (left.cond (fixed true) right).congr (by rintro ⟨(_|_),_⟩ <;> rfl)
theorem lt_poly : Poly (fun x : ℕ × ℕ => decide (x.1 < x.2)) :=
  (right.chooseLE left (fixed false) (fixed true)).congr (by intro x;split_ifs <;> simp_all)
theorem min_poly : Poly (fun x : ℕ × ℕ => min x.1 x.2) :=
  (left.chooseLE right left right).congr (by intro x;rw [min_def])
theorem empty_poly {B : Type} [Wire B] : Poly (List.isEmpty (α := B)) :=
  (ident.chooseList (fixed true) (fixed false)).congr (by rintro (_|_) <;> rfl)

theorem included_poly (faith : Faithful A) (p : Poly u) (q : Poly v) :
    Poly (fun x => included (u x) (v x)) := by
  apply (empty_poly.comp (p.filter (not_poly.comp ((q.comp left).contains faith right)))).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [included,List.filter_eq_nil_iff]

theorem same_poly (faith : Faithful A) (p : Poly u) (q : Poly v) :
    Poly (fun x => same (u x) (v x)) :=
  and_poly.comp ((included_poly faith p q).pair (included_poly faith q p))

theorem orbitWord_poly (faith : Faithful A) (ps : Poly (fun x : E × A => s x.1 x.2)) (pf : Poly fs) (p : Poly u) :
    Poly (fun x => orbitWord (s x) (fs x) (u x)) :=
  pf.map (or_poly.comp ((same_poly faith right (p.comp left)).pair
    (same_poly faith right ((p.map ps).comp left))))

theorem number_poly (faith : Faithful A) (a₀ : A) (z : enc a₀ = []) (ps : Poly (fun x : E × A => s x.1 x.2))
    (p : Poly vs) : Poly (fun x : E × A => number (s x.1) (vs x.1) x.2) := by
  have idx := index_poly faith a₀ z
  exact min_poly.comp ((idx.comp ((p.comp left).pair right)).pair (idx.comp ((p.comp left).pair ps)))

theorem bucket_poly (faith : Faithful A) (a₀ : A) (z : enc a₀ = []) (ps : Poly (fun x : E × A => s x.1 x.2))
    (p : Poly vs) (q : Poly u) : Poly (fun x => bucket (s x) (vs x) (u x)) := by
  have r := number_poly faith a₀ z ps p
  exact (BinaryMatrix.length_poly.comp p).ranges.flat ((q.comp left).filter ((r.comp (left.fst.pair right)).equal left.snd nat_faithful))

theorem alternating_poly : Poly alternating := by
  have ix : Poly (fun x : List Bool × ℕ => atBit x.1 (x.2+1)) := atBit_poly.comp (left.pair right.inc)
  exact empty_poly.comp ((BinaryMatrix.length_poly.minus (fixed 1)).ranges.filter (atBit_poly.equal ix bool_faithful))

theorem value_poly (faith : Faithful A) (a₀ : A) (z : enc a₀ = []) (ps : Poly (fun x : E × A => s x.1 x.2))
    (p : Poly vs) (q : Poly u) : Poly (fun x => value (s x) (vs x) (u x)) := by
  have idx := index_poly faith a₀ z
  exact alternating_poly.comp ((bucket_poly faith a₀ z ps p q).map
    (lt_poly.comp ((idx.comp ((p.comp left).pair right)).pair (idx.comp ((p.comp left).pair ps)))))

theorem rows_poly (faith : Faithful A) (a₀ : A) (z : enc a₀ = []) (ps : Poly (fun x : E × A => s x.1 x.2))
    (p : Poly vs) (pf : Poly fs) {d : E → ℕ} (pd : Poly d) : Poly (fun x => rows (s x) (vs x) (fs x) (d x)) := by
  have ps' : Poly (fun x : (E × List A) × A => s x.1.1 x.2) := ps.comp (left.fst.pair right)
  have ps'' : Poly (fun x : ((E × List A) × A) × A => s x.1.1.1 x.2) := ps.comp (left.fst.fst.pair right)
  have remv : Poly (fun x : (E × List A) × A => removed x.1.2 x.2) := by
    apply (left.snd.filter (not_poly.comp (right.equal left.snd faith))).congr
    intro x;simp [removed]
  have r : Poly (fun x : E × List A => row (s x.1) (vs x.1) (fs x.1) x.2) :=
    (right.map (orbitWord_poly (s := fun x : (E × List A) × A => s x.1.1) faith ps'' (pf.comp left.fst) remv)).pair
      (value_poly (s := fun x : E × List A => s x.1) faith a₀ z ps' (p.comp left) right)
  exact (pf.filter ((BinaryMatrix.length_poly.comp right).equal (pd.inc.comp left) nat_faithful)).map r

def partner (a : Action) (v : Label) := (((a.filter (fun p => decide (p.1 = v))).map Prod.snd).headD v)
def ordinary (x : Input Action) := fullHeight (partner x.1) x.2

theorem partner_poly : Poly (fun x : Action × Label => partner x.1 x.2) := by
  have h : Poly (fun x : Action × Label => (x.1.filter (fun p => decide (p.1=x.2))).map Prod.snd) :=
    (left.filter (right.fst.equal left.snd label_faithful)).map right.snd
  exact (h.chooseList right ((front (⟨[]⟩ : Label) rfl).comp h)).congr
    (by rintro ⟨a,v⟩;unfold partner;generalize (a.filter _).map Prod.snd = l;cases l <;> simp)

theorem ordinary_poly : Poly ordinary := by
  have p : Poly (fun x : Input Action => x.2.flatten) := (right.flat right).congr (by simp)
  have ps : Poly (fun x : (Input Action × ℕ) × Label => partner x.1.1.1 x.2) :=
    partner_poly.comp (left.fst.fst.pair right)
  have r := rows_poly (s := fun x : Input Action × ℕ => partner x.1.1) label_faithful ⟨[]⟩ rfl ps (p.comp left) left.snd right
  exact (BinaryMatrix.length_poly.comp p).greatest (not_poly.comp ((consistent_poly bool_faithful.list [] rfl).comp r))

end TopologicalFLM.Algorithms.TapeMachine.FaceWords
