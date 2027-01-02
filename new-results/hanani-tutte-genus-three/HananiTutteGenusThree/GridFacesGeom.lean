import HananiTutteGenusThree.GridSquares

namespace HananiTutteGenusThree.Grid

open HananiTutteGenusThree.Ribbon

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- A rotation of the explicit grid graph, equipped with its cyclic coordinates.
The edge reversal and endpoints are the actual graph's. -/
structure GridRotation (F : Type) [DecidableEq F] where
  ribbon : RibbonData Dart KVertex KEdge F
  vertex_eq : ∀ d, ribbon.vertex d=tail d
  rev_eq : ∀ d, ribbon.rev d=rev d
  edge_eq : ∀ d, ribbon.edge d=d.1

namespace GridRotation

variable {F : Type} [DecidableEq F] (R : GridRotation F)

theorem faceNext_tail {a b : Dart}
    (h : R.ribbon.next (R.ribbon.rev a)=b) : tail b=head a := by
  have hv := R.ribbon.vertex_next (R.ribbon.rev a)
  rw [h] at hv
  simpa only [R.vertex_eq,R.rev_eq,head] using hv

theorem faceNext_no_backtrack {a b : Dart}
    (h : R.ribbon.next (R.ribbon.rev a)=b) : b≠rev a := by
  rw [← h,← R.rev_eq]
  exact R.ribbon.next_ne _

theorem faceNext_adj {a b : Dart}
    (h : R.ribbon.next (R.ribbon.rev a)=b) : Adj (tail a) (tail b) :=
  ⟨a,rfl,(R.faceNext_tail h).symm⟩

theorem reverse_from_endpoints {a b : Dart} (h1:tail b=head a) (h2:head b=tail a) :
    b=rev a := by
  apply dart_endpoints_injective
  exact Prod.ext (by simpa only [head] using h1) (by simpa only [head_rev] using h2)

/-- Every face has length at least four. The only possible shorter cycles would be
an immediate backtrack or a triangle, both impossible. -/
theorem face_cycle_ge_four (f : F)
    (C : CycleCoordinates (R.ribbon.rev.trans R.ribbon.next) R.ribbon.face f) : 4≤C.n+2 := by
  obtain ⟨n,p,hinj,hcover,hsucc⟩ := C
  change 4≤n+2
  by_contra! h
  have hn : n=0 ∨ n=1 := by omega
  rcases hn with rfl|rfl
  · have h01 : R.ribbon.next (R.ribbon.rev (p 0))=p 1 := hsucc 0
    have h10 : R.ribbon.next (R.ribbon.rev (p 1))=p 0 := hsucc 1
    exact R.faceNext_no_backtrack h01
      (reverse_from_endpoints (R.faceNext_tail h01) (R.faceNext_tail h10).symm)
  · have h01 : R.ribbon.next (R.ribbon.rev (p 0))=p 1 := hsucc 0
    have h12 : R.ribbon.next (R.ribbon.rev (p 1))=p 2 := hsucc 1
    have h20 : R.ribbon.next (R.ribbon.rev (p 2))=p 0 := hsucc 2
    exact triangle_free _ _ _ (R.faceNext_adj h01) (R.faceNext_adj h12) (R.faceNext_adj h20)

def faceLength (f : F) : Nat := (R.ribbon.face_cycle f).n+2

theorem faceLength_ge_four (f : F) : 4≤R.faceLength f :=
  R.face_cycle_ge_four f (R.ribbon.face_cycle f)


abbrev ShortFace := {f : F // R.faceLength f=4}

def shortIndex (f : R.ShortFace) (i : Fin 4) : Fin ((R.ribbon.face_cycle f.val).n+2) :=
  ⟨i.val,by change i.val<R.faceLength f.val; have h := f.prop; omega⟩

def shortDart (f : R.ShortFace) (i : Fin 4) : Dart :=
  (R.ribbon.face_cycle f.val).pos (R.shortIndex f i)

theorem shortDart_cover (f : R.ShortFace) (d : Dart) :
    R.ribbon.face d=f.val ↔ ∃ i : Fin 4, R.shortDart f i=d := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ((R.ribbon.face_cycle f.val).cover d).1 h
    have hi' := i.isLt
    change i.val<R.faceLength f.val at hi'
    let j : Fin 4 := ⟨i.val,by have hf := f.prop; omega⟩
    have he : R.shortIndex f j=i := Fin.ext rfl
    exact ⟨j,by unfold shortDart; rw [he,hi]⟩
  · rintro ⟨i,hi⟩
    exact ((R.ribbon.face_cycle f.val).cover d).2 ⟨R.shortIndex f i,hi⟩

theorem shortDart_succ (f : R.ShortFace) (i : Fin 4) :
    R.ribbon.next (R.ribbon.rev (R.shortDart f i))=R.shortDart f (i+1) := by
  have hn : R.shortIndex f i + 1=R.shortIndex f (i+1) := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one]
    change (i.val+1)%(R.faceLength f.val)=(i+1).val
    rw [Fin.val_add,Fin.val_one]
    exact congrArg (fun n => (i.val+1)%n) f.prop
  have h := (R.ribbon.face_cycle f.val).succ (R.shortIndex f i)
  change R.ribbon.next (R.ribbon.rev (R.shortDart f i))=
    (R.ribbon.face_cycle f.val).pos (R.shortIndex f i+1) at h
  rw [hn] at h
  exact h

def shortVertices (f : R.ShortFace) : Finset KVertex :=
  Finset.univ.image (fun i : Fin 4 => tail (R.shortDart f i))

/-- Every length-four face is a distinct-vertex grid square. -/
theorem shortFace_square (f : R.ShortFace) :
    ∃ c : Cell, R.shortVertices f = (unitSquare c).image Sum.inl := by
  let a := R.shortDart f 0
  let b := R.shortDart f 1
  let c := R.shortDart f 2
  let d := R.shortDart f 3
  have hab : R.ribbon.next (R.ribbon.rev a)=b := R.shortDart_succ f 0
  have hbc : R.ribbon.next (R.ribbon.rev b)=c := R.shortDart_succ f 1
  have hcd : R.ribbon.next (R.ribbon.rev c)=d := R.shortDart_succ f 2
  have hda : R.ribbon.next (R.ribbon.rev d)=a := R.shortDart_succ f 3
  have hac : tail a≠tail c := by
    intro he
    have hr : b=rev a := reverse_from_endpoints (R.faceNext_tail hab)
      ((R.faceNext_tail hbc).symm.trans he.symm)
    exact R.faceNext_no_backtrack hab hr
  have hbd : tail b≠tail d := by
    intro he
    have hr : c=rev b := reverse_from_endpoints (R.faceNext_tail hbc)
      ((R.faceNext_tail hcd).symm.trans he.symm)
    exact R.faceNext_no_backtrack hbc hr
  have hpq := R.faceNext_adj hab
  have hqr := R.faceNext_adj hbc
  have hrs := R.faceNext_adj hcd
  have hsp := R.faceNext_adj hda
  obtain ⟨p,q,r,s,hp,hq,hr,hs⟩ := four_cycle_grid _ _ _ _ hac hbd hpq hqr hrs hsp
  rw [hp,hr] at hac
  rw [hq,hs] at hbd
  rw [hp,hq] at hpq
  rw [hq,hr] at hqr
  rw [hr,hs] at hrs
  rw [hs,hp] at hsp
  obtain ⟨u,hu⟩ := grid_four_cycle_square p q r s
    (fun he => hac (congrArg Sum.inl he)) (fun he => hbd (congrArg Sum.inl he))
    (adj_gridStep hpq) (adj_gridStep hqr) (adj_gridStep hrs) (adj_gridStep hsp)
  refine ⟨u,?_⟩
  unfold shortVertices
  have hUniv : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  rw [hUniv,← hu]
  simp only [Finset.image_insert,Finset.image_singleton]
  change ({tail a,tail b,tail c,tail d} : Finset KVertex) =
    ({Sum.inl p,Sum.inl q,Sum.inl r,Sum.inl s} : Finset KVertex)
  rw [hp,hq,hr,hs]

noncomputable def faceCell (f : R.ShortFace) : Cell :=
  Classical.choose (R.shortFace_square f)

theorem faceCell_spec (f : R.ShortFace) :
    R.shortVertices f=(unitSquare (R.faceCell f)).image Sum.inl :=
  Classical.choose_spec (R.shortFace_square f)

end GridRotation
end HananiTutteGenusThree.Grid
