import HananiTutteGenusThree.GridPorts

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def interiorCoord (b : Block) (i j : Fin 8) : NatCoord :=
  (111+9*b.1.val+i.val,111+9*b.2.val+j.val)

def east (p : NatCoord) : NatCoord := (p.1+1,p.2)
def north (p : NatCoord) : NatCoord := (p.1,p.2+1)
def west (p : NatCoord) : NatCoord := (p.1-1,p.2)
def south (p : NatCoord) : NatCoord := (p.1,p.2-1)

def offset0 (i : Fin 8) : Fin 9 := ⟨i.val,by omega⟩
def offset1 (i : Fin 8) : Fin 9 := ⟨i.val+1,by omega⟩

theorem interior_bounds (b : Block) (i j : Fin 8) :
    111≤(interiorCoord b i j).1 ∧ (interiorCoord b i j).1≤889 ∧
    111≤(interiorCoord b i j).2 ∧ (interiorCoord b i j).2≤889 := by
  simp [interiorCoord]; omega

/-- Exact four quadrant corner identities. The local neighbor pairs are
(E,N), (W,N), (W,S), and (E,S). -/
theorem quadrants (b : Block) (i j : Fin 8) :
    let p := interiorCoord b i j
    let ne := blockCell b (offset1 i,offset1 j)
    let nw := blockCell b (offset0 i,offset1 j)
    let sw := blockCell b (offset0 i,offset0 j)
    let se := blockCell b (offset1 i,offset0 j)
    corner ne false false=toGrid p ∧ corner ne true false=toGrid (east p) ∧
    corner ne false true=toGrid (north p) ∧
    corner nw true false=toGrid p ∧ corner nw false false=toGrid (west p) ∧
    corner nw true true=toGrid (north p) ∧
    corner sw true true=toGrid p ∧ corner sw false true=toGrid (west p) ∧
    corner sw true false=toGrid (south p) ∧
    corner se false true=toGrid p ∧ corner se true true=toGrid (east p) ∧
    corner se false false=toGrid (south p) := by
  dsimp only
  have h := interior_bounds b i j
  simp only [corner,Bool.false_eq_true,ite_false,ite_true,toGrid,low,high,blockCell,offset0,offset1,interiorCoord,east,north,west,south,Prod.mk.injEq,Fin.ext_iff] at h ⊢
  repeat' apply And.intro <;> omega

theorem interior_darts (b : Block) (i j : Fin 8) :
    ∃ e n w s : Dart,
      (∀ d ∈ ({e,n,w,s} : Finset Dart), tail d=.inl (toGrid (interiorCoord b i j))) ∧
      head e=.inl (toGrid (east (interiorCoord b i j))) ∧
      head n=.inl (toGrid (north (interiorCoord b i j))) ∧
      head w=.inl (toGrid (west (interiorCoord b i j))) ∧
      head s=.inl (toGrid (south (interiorCoord b i j))) ∧
      e≠n ∧ n≠w ∧ w≠s ∧ s≠e ∧ e≠w ∧ n≠s := by
  let p := interiorCoord b i j
  have hh := interior_bounds b i j
  change 111≤p.1 ∧ p.1≤889 ∧ 111≤p.2 ∧ p.2≤889 at hh
  have hE : Adj (.inl (toGrid p)) (.inl (toGrid (east p))) :=
    horizontalAdj p (east p) (by omega) (by simp [east]; omega) rfl rfl (by omega)
  have hN : Adj (.inl (toGrid p)) (.inl (toGrid (north p))) :=
    verticalAdj p (north p) (by omega) (by simp [north]; omega) rfl rfl
  have hW : Adj (.inl (toGrid p)) (.inl (toGrid (west p))) :=
    adj_symm (horizontalAdj (west p) p (by simp [west]; omega) (by omega)
      (by simp [west]; omega) rfl (by simp [west]; omega))
  have hS : Adj (.inl (toGrid p)) (.inl (toGrid (south p))) :=
    adj_symm (verticalAdj (south p) p (by simp [south]; omega) (by omega)
      rfl (by simp [south]; omega))
  obtain ⟨e,hte,hhe⟩ := hE
  obtain ⟨n,htn,hhn⟩ := hN
  obtain ⟨w,htw,hhw⟩ := hW
  obtain ⟨s,hts,hhs⟩ := hS
  refine ⟨e,n,w,s,?_,hhe,hhn,hhw,hhs,?_⟩
  · intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> assumption
  have hge := toGrid_exact (east p) (by simp [east]; omega) (by simp [east]; omega)
  have hgn := toGrid_exact (north p) (by simp [north]; omega) (by simp [north]; omega)
  have hgw := toGrid_exact (west p) (by simp [west]; omega) (by simp [west]; omega)
  have hgs := toGrid_exact (south p) (by simp [south]; omega) (by simp [south]; omega)
  simp only [east,north,west,south] at hge hgn hgw hgs
  repeat' apply And.intro
  all_goals
    intro h
    have he := congrArg head h
    simp only [hhe,hhn,hhw,hhs,Sum.inl.injEq,east,north,west,south] at he
    have hx := congrArg (fun z : Coord => z.1.val) he
    have hy := congrArg (fun z : Coord => z.2.val) he
    omega

namespace GridRotation
variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)

theorem block_compass (b : Block) (hgood:∀ u, blockCell b u∈R.goodCells) (i j : Fin 8) :
    ∃ e n w s : Dart,
      (∀ d ∈ ({e,n,w,s} : Finset Dart), tail d=.inl (toGrid (interiorCoord b i j))) ∧
      head e=.inl (toGrid (east (interiorCoord b i j))) ∧
      head n=.inl (toGrid (north (interiorCoord b i j))) ∧
      head w=.inl (toGrid (west (interiorCoord b i j))) ∧
      head s=.inl (toGrid (south (interiorCoord b i j))) ∧
      ((R.ribbon.next e=n ∧ R.ribbon.next n=w ∧ R.ribbon.next w=s ∧ R.ribbon.next s=e) ∨
      (R.ribbon.next e=s ∧ R.ribbon.next s=w ∧ R.ribbon.next w=n ∧ R.ribbon.next n=e)) := by
  obtain ⟨e,n,w,s,ht,he,hn,hw,hs,hen,hnw,hws,hse,hew,hns⟩ := interior_darts b i j
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12⟩ := quadrants b i j
  have hte := ht e (by simp); have htn := ht n (by simp)
  have htw := ht w (by simp); have hts := ht s (by simp)
  have h1 := R.good_cell_corner_adjacent _ (hgood (offset1 i,offset1 j)) false false e n
    (hte.trans (congrArg Sum.inl q1.symm)) (htn.trans (congrArg Sum.inl q1.symm))
    (he.trans (congrArg Sum.inl q2.symm)) (hn.trans (congrArg Sum.inl q3.symm))
  have h2 := R.good_cell_corner_adjacent _ (hgood (offset0 i,offset1 j)) true false w n
    (htw.trans (congrArg Sum.inl q4.symm)) (htn.trans (congrArg Sum.inl q4.symm))
    (hw.trans (congrArg Sum.inl q5.symm)) (hn.trans (congrArg Sum.inl q6.symm))
  have h3 := R.good_cell_corner_adjacent _ (hgood (offset0 i,offset0 j)) true true w s
    (htw.trans (congrArg Sum.inl q7.symm)) (hts.trans (congrArg Sum.inl q7.symm))
    (hw.trans (congrArg Sum.inl q8.symm)) (hs.trans (congrArg Sum.inl q9.symm))
  have h4 := R.good_cell_corner_adjacent _ (hgood (offset1 i,offset0 j)) false true e s
    (hte.trans (congrArg Sum.inl q10.symm)) (hts.trans (congrArg Sum.inl q10.symm))
    (he.trans (congrArg Sum.inl q11.symm)) (hs.trans (congrArg Sum.inl q12.symm))
  exact ⟨e,n,w,s,ht,he,hn,hw,hs,
    compass_orientation R.ribbon.next e n w s hen hnw hws hse hew hns h1 h2.symm h3 h4.symm⟩

end GridRotation
#print axioms GridRotation.block_compass
end HananiTutteGenusThree.Grid
