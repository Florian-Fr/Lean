import HananiTutteGenusThree.UpperRibbon

/-!
# Exact face count of the glued rotation system

Each face label of `UpperFaces` is a single cycle of the face permutation: the four darts of a
grid square, the `4000` darts of the outer face, and the inner faces together with the hole
boundary segments spliced into them. Hence the glued ribbon surface has exactly
`999 983 + nf` faces and Euler characteristic exactly `k + nf - m`.

The grid part of a face walk is computed by the purely combinatorial step `gstep` on
(vertex, direction) pairs; the hole boundary walks are finite and checked by `decide`.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Equiv Equiv.Perm
open TopComb.TriangulatedSurfaces

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- One step of a face walk on (vertex, direction) pairs: cross the edge, then turn to the next
present direction after the reversed one. -/
def gstep (pj : Coord × Fin 4) : Coord × Fin 4 :=
  (nbr pj.1 pj.2,nextDir (pres (nbr pj.1 pj.2)) (pj.2+2))

variable {m k nf : Nat} (I : InnerData m k nf)

/-- The reversal of a present non-slot grid dart. -/
theorem pos_urev_occ {p : Coord} {j : Fin 4} (hp : pres p j = true) (hs : ¬ IsSlot p j) :
    pos I (urev (occ I p j)) = some (nbr p j,j+2) := by
  rw [occ,ite_eq_right hs]
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  fin_cases j
  · change decide (hPres x y ∨ rightPort (⟨x,hx⟩,⟨y,hy⟩)) = true at hp
    have hnr : ¬ rightPort (⟨x,hx⟩,⟨y,hy⟩) := fun h => hs (.inr ⟨h,rfl⟩)
    have hh : hPres x y := by simp only [decide_eq_true_eq] at hp; tauto
    have hh' : x<1000 ∧ y<1001 ∧ ¬ rem x y := ⟨hh.1,hy,hh.2⟩
    simp [gridOcc,hEdgeAt,hh',pos,high,nbr]
    omega
  · change decide (y<1000) = true at hp
    simp only [decide_eq_true_eq] at hp
    simp [gridOcc,vEdgeAt,pos,high,nbr,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hp]
    omega
  · change decide ((0<x ∧ hPres (x-1) y) ∨ leftPort (⟨x,hx⟩,⟨y,hy⟩)) = true at hp
    have hnl : ¬ leftPort (⟨x,hx⟩,⟨y,hy⟩) := fun h => hs (.inl ⟨h,rfl⟩)
    have hh : 0<x ∧ hPres (x-1) y := by simp only [decide_eq_true_eq] at hp; tauto
    have hh' : x-1<1000 ∧ y<1001 ∧ ¬ rem (x-1) y := ⟨hh.2.1,hy,hh.2.2⟩
    simp [gridOcc,hEdgeAt,hh',pos,low,nbr]
  · change decide (0<y) = true at hp
    simp only [decide_eq_true_eq] at hp
    simp [gridOcc,vEdgeAt,pos,low,nbr,Nat.mod_eq_of_lt hx]
    omega

/-- One face step from a present non-slot grid dart. -/
theorem faceperm_occ {p : Coord} {j : Fin 4} (hp : pres p j = true) (hs : ¬ IsSlot p j) :
    ufaceperm I (occ I p j) = occ I (gstep (p,j)).1 (gstep (p,j)).2 ∧
      pres (gstep (p,j)).1 (gstep (p,j)).2 = true := by
  have hr := pos_urev_occ I hp hs
  obtain ⟨-,hq⟩ := occ_pos I hr
  rw [ufaceperm_apply,unext_apply,unextFun_pos I hr]
  exact ⟨rfl,nextDir_pres _ _ hq⟩

/-- Iterating the face permutation along a walk of non-slot grid positions. -/
theorem faceperm_iter (pj : Coord × Fin 4) (n : Nat) (h0 : pres pj.1 pj.2 = true)
    (hs : ∀ i < n, ¬ IsSlot (gstep^[i] pj).1 (gstep^[i] pj).2) :
    (ufaceperm I)^[n] (occ I pj.1 pj.2) = occ I (gstep^[n] pj).1 (gstep^[n] pj).2 ∧
      pres (gstep^[n] pj).1 (gstep^[n] pj).2 = true := by
  induction n with
  | zero => exact ⟨rfl,h0⟩
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => hs i (by omega))
    have h3 := faceperm_occ I h2 (hs n (by omega))
    rw [Function.iterate_succ_apply',h1,h3.1,Function.iterate_succ_apply']
    exact ⟨rfl,h3.2⟩

theorem sameCycle_of_iter {d e : UDart m} (n : Nat) (h : (ufaceperm I)^[n] d = e) :
    (ufaceperm I).SameCycle d e := by
  rw [← h]; exact sameCycle_iterate _ _ _

/-! ## Grid squares -/

/-- The tail of the dart in direction `j` whose right-hand cell is `c`. -/
def cornerOf (c : Cell) : Fin 4 → Coord :=
  ![(⟨c.1.val,by omega⟩,⟨c.2.val+1,by omega⟩),(⟨c.1.val,by omega⟩,⟨c.2.val,by omega⟩),
    (⟨c.1.val+1,by omega⟩,⟨c.2.val,by omega⟩),(⟨c.1.val+1,by omega⟩,⟨c.2.val+1,by omega⟩)]

theorem cornerOf_char (p : Coord) (j : Fin 4) (c : Cell) (h : quadCell p (j-1) = some c) :
    p = cornerOf c j := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := c
  fin_cases j
  · change quadCell _ 3 = _ at h
    rw [quadCell3] at h
    split_ifs at h with h1
    simp only [Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq] at h
    apply Prod.ext <;> apply Fin.ext <;> simp [cornerOf] <;> omega
  · change quadCell _ 0 = _ at h
    rw [quadCell0] at h
    split_ifs at h with h1
    simp only [Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq] at h
    apply Prod.ext <;> apply Fin.ext <;> simp [cornerOf] <;> omega
  · change quadCell _ 1 = _ at h
    rw [quadCell1] at h
    split_ifs at h with h1
    simp only [Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq] at h
    apply Prod.ext <;> apply Fin.ext <;> simp [cornerOf] <;> omega
  · change quadCell _ 2 = _ at h
    rw [quadCell2] at h
    split_ifs at h with h1
    simp only [Option.some.injEq,Prod.mk.injEq,Fin.mk.injEq] at h
    apply Prod.ext <;> apply Fin.ext <;> simp [cornerOf] <;> omega

/-- The four sides of a square outside the holes are present and no side is a slot. -/
theorem cell_sides (c : Cell) (hc : ¬ HoleCell c) (j : Fin 4) :
    pres (cornerOf c j) j = true ∧ ¬ IsSlot (cornerOf c j) j := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := c
  unfold HoleCell at hc
  simp only at hc
  fin_cases j
  · change pres (⟨a,by omega⟩,⟨b+1,by omega⟩) 0 = true ∧ ¬ IsSlot (⟨a,by omega⟩,⟨b+1,by omega⟩) 0
    refine ⟨?_,?_⟩
    · change decide (hPres a (b+1) ∨ rightPort (⟨a,by omega⟩,⟨b+1,by omega⟩)) = true
      simp only [decide_eq_true_eq]; left; unfold hPres rem; omega
    · unfold IsSlot rightPort leftPort; simp only; omega
  · change pres (⟨a,by omega⟩,⟨b,by omega⟩) 1 = true ∧ ¬ IsSlot (⟨a,by omega⟩,⟨b,by omega⟩) 1
    refine ⟨?_,?_⟩
    · change decide (b<1000) = true; simp only [decide_eq_true_eq]; omega
    · unfold IsSlot rightPort leftPort; simp only; omega
  · change pres (⟨a+1,by omega⟩,⟨b,by omega⟩) 2 = true ∧ ¬ IsSlot (⟨a+1,by omega⟩,⟨b,by omega⟩) 2
    refine ⟨?_,?_⟩
    · change decide ((0<a+1 ∧ hPres (a+1-1) b) ∨ leftPort (⟨a+1,by omega⟩,⟨b,by omega⟩)) = true
      simp only [decide_eq_true_eq]; left; unfold hPres rem; omega
    · unfold IsSlot rightPort leftPort; simp only; omega
  · change pres (⟨a+1,by omega⟩,⟨b+1,by omega⟩) 3 = true ∧
      ¬ IsSlot (⟨a+1,by omega⟩,⟨b+1,by omega⟩) 3
    refine ⟨?_,?_⟩
    · change decide (0<b+1) = true; simp only [decide_eq_true_eq]; omega
    · unfold IsSlot rightPort leftPort; simp only; omega

theorem nextDir_succ (b : Fin 4 → Bool) (a : Fin 4) (h : b (a+1) = true) : nextDir b a = a+1 := by
  unfold nextDir; rw [ite_eq_left h]

/-- Around a square outside the holes, a face step turns from direction `j` to `j-1`. -/
theorem cell_gstep (c : Cell) (hc : ¬ HoleCell c) (j : Fin 4) :
    gstep (cornerOf c j,j) = (cornerOf c (j+3),j+3) := by
  have hn : nbr (cornerOf c j) j = cornerOf c (j+3) := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := c
    fin_cases j <;> simp [nbr,cornerOf] <;> omega
  unfold gstep
  simp only
  rw [hn]
  have h1 := (cell_sides c hc (j+3)).1
  have e : ∀ j : Fin 4, j+2+1 = j+3 := by decide
  rw [nextDir_succ _ _ (by rw [e j]; exact h1),e j]

theorem cell_sameCycle (c : Cell) (hc : ¬ HoleCell c) (j : Fin 4) :
    (ufaceperm I).SameCycle (occ I (cornerOf c j) j) (occ I (cornerOf c 0) 0) := by
  have step : ∀ j : Fin 4,
      ufaceperm I (occ I (cornerOf c j) j) = occ I (cornerOf c (j+3)) (j+3) := by
    intro j
    have h := (faceperm_occ I (cell_sides c hc j).1 (cell_sides c hc j).2).1
    rw [cell_gstep c hc j] at h
    exact h
  have s1 : ∀ j : Fin 4, (ufaceperm I).SameCycle (occ I (cornerOf c j) j)
      (occ I (cornerOf c (j+3)) (j+3)) := fun j => by
    rw [← step j]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  fin_cases j
  · exact SameCycle.refl _ _
  · exact s1 1
  · exact (s1 2).trans (s1 1)
  · exact (s1 3).trans ((s1 2).trans (s1 1))

/-! ## The outer face -/

def mkC (x y : Nat) (hx : x<1001) (hy : y<1001) : Coord := (⟨x,hx⟩,⟨y,hy⟩)

theorem nextDir_two (b : Fin 4 → Bool) (a : Fin 4) (h1 : b (a+1) = false) (h2 : b (a+2) = true) :
    nextDir b a = a+2 := by
  unfold nextDir; rw [ite_eq_right (by simp [h1]),ite_eq_left h2]

theorem nextDir_one (b : Fin 4 → Bool) (a : Fin 4) (h1 : b (a+1) = true) : nextDir b a = a+1 :=
  nextDir_succ b a h1

theorem bottom_step (x : Nat) (hx : x+1<1000) :
    gstep (mkC x 0 (by omega) (by omega),0) = (mkC (x+1) 0 (by omega) (by omega),0) := by
  have hn : nbr (mkC x 0 (by omega) (by omega)) 0 = mkC (x+1) 0 (by omega) (by omega) := by
    simp [nbr,mkC]; omega
  have h1 : pres (mkC (x+1) 0 (by omega) (by omega)) (0+2+1) = false := rfl
  have h2 : pres (mkC (x+1) 0 (by omega) (by omega)) (0+2+2) = true := by
    change decide (hPres (x+1) 0 ∨ rightPort (mkC (x+1) 0 (by omega) (by omega))) = true
    simp only [decide_eq_true_eq]; left; unfold hPres rem; omega
  unfold gstep; simp only; rw [hn,nextDir_two _ _ h1 h2]
  rfl

theorem right_step (y : Nat) (hy : y+1<1000) :
    gstep (mkC 1000 y (by omega) (by omega),1) = (mkC 1000 (y+1) (by omega) (by omega),1) := by
  have hn : nbr (mkC 1000 y (by omega) (by omega)) 1 = mkC 1000 (y+1) (by omega) (by omega) := by
    simp [nbr,mkC]; omega
  have h1 : pres (mkC 1000 (y+1) (by omega) (by omega)) (1+2+1) = false := by
    rw [show (1:Fin 4)+2+1 = 0 from rfl,pres0]
    simp [mkC,rightPort,hPres]
  have h2 : pres (mkC 1000 (y+1) (by omega) (by omega)) (1+2+2) = true := by
    change decide (y+1<1000) = true; simp only [decide_eq_true_eq]; omega
  unfold gstep; simp only; rw [hn,nextDir_two _ _ h1 h2]
  rfl

theorem top_step (x : Nat) (hx : 2≤x) (hx' : x≤1000) :
    gstep (mkC x 1000 (by omega) (by omega),2) = (mkC (x-1) 1000 (by omega) (by omega),2) := by
  have hn : nbr (mkC x 1000 (by omega) (by omega)) 2 = mkC (x-1) 1000 (by omega) (by omega) := by
    simp [nbr,mkC]
  have h1 : pres (mkC (x-1) 1000 (by omega) (by omega)) (2+2+1) = false := rfl
  have h2 : pres (mkC (x-1) 1000 (by omega) (by omega)) (2+2+2) = true := by
    change decide ((0<x-1 ∧ hPres (x-1-1) 1000) ∨
      leftPort (mkC (x-1) 1000 (by omega) (by omega))) = true
    simp only [decide_eq_true_eq]; left; unfold hPres rem; omega
  unfold gstep; simp only; rw [hn,nextDir_two _ _ h1 h2]
  rfl

theorem left_step (y : Nat) (hy : 2≤y) (hy' : y≤1000) :
    gstep (mkC 0 y (by omega) (by omega),3) = (mkC 0 (y-1) (by omega) (by omega),3) := by
  have hn : nbr (mkC 0 y (by omega) (by omega)) 3 = mkC 0 (y-1) (by omega) (by omega) := by
    simp [nbr,mkC]
  have h1 : pres (mkC 0 (y-1) (by omega) (by omega)) (3+2+1) = false := by
    rw [show (3:Fin 4)+2+1 = 2 from rfl,pres2]
    simp [mkC,leftPort]
  have h2 : pres (mkC 0 (y-1) (by omega) (by omega)) (3+2+2) = true := by
    change decide (0<y-1) = true; simp only [decide_eq_true_eq]; omega
  unfold gstep; simp only; rw [hn,nextDir_two _ _ h1 h2]
  rfl

theorem corner_steps :
    gstep (mkC 999 0 (by omega) (by omega),0) = (mkC 1000 0 (by omega) (by omega),1) ∧
    gstep (mkC 1000 999 (by omega) (by omega),1) = (mkC 1000 1000 (by omega) (by omega),2) ∧
    gstep (mkC 1 1000 (by omega) (by omega),2) = (mkC 0 1000 (by omega) (by omega),3) ∧
    gstep (mkC 0 1 (by omega) (by omega),3) = (mkC 0 0 (by omega) (by omega),0) := by
  decide

/-- The outer darts: bottom, right, top and left sides. -/
def OuterPos (pj : Coord × Fin 4) : Prop :=
  (pj.2=0 ∧ pj.1.2.val=0 ∧ pj.1.1.val<1000) ∨ (pj.2=1 ∧ pj.1.1.val=1000 ∧ pj.1.2.val<1000) ∨
  (pj.2=2 ∧ pj.1.2.val=1000 ∧ 0<pj.1.1.val) ∨ (pj.2=3 ∧ pj.1.1.val=0 ∧ 0<pj.1.2.val)

theorem outer_pres (pj : Coord × Fin 4) (h : OuterPos pj) :
    pres pj.1 pj.2 = true ∧ ¬ IsSlot pj.1 pj.2 := by
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,j⟩ := pj
  simp only [OuterPos] at h
  rcases h with ⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩
  · refine ⟨?_,?_⟩
    · change decide (hPres x y ∨ rightPort (⟨x,hx⟩,⟨y,hy⟩)) = true
      simp only [decide_eq_true_eq]; left; unfold hPres rem; omega
    · unfold IsSlot rightPort leftPort; simp only; omega
  · refine ⟨?_,?_⟩
    · change decide (y<1000) = true; simp only [decide_eq_true_eq]; omega
    · unfold IsSlot rightPort leftPort; simp only; omega
  · refine ⟨?_,?_⟩
    · change decide ((0<x ∧ hPres (x-1) y) ∨ leftPort (⟨x,hx⟩,⟨y,hy⟩)) = true
      simp only [decide_eq_true_eq]; left; unfold hPres rem; omega
    · unfold IsSlot rightPort leftPort; simp only; omega
  · refine ⟨?_,?_⟩
    · change decide (0<y) = true; simp only [decide_eq_true_eq]; omega
    · unfold IsSlot rightPort leftPort; simp only; omega

theorem outer_char (p : Coord) (j : Fin 4) (hp : pres p j = true) (h : quadCell p (j-1) = none) :
    OuterPos (p,j) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  unfold OuterPos
  simp only
  fin_cases j
  · change quadCell _ 3 = _ at h
    rw [quadCell3] at h
    change decide (hPres x y ∨ rightPort (⟨x,hx⟩,⟨y,hy⟩)) = true at hp
    simp only [decide_eq_true_eq] at hp
    unfold hPres rightPort at hp; simp only at hp
    split_ifs at h with h1
    left; refine ⟨rfl,?_,?_⟩ <;> omega
  · change quadCell _ 0 = _ at h
    rw [quadCell0] at h
    change decide (y<1000) = true at hp
    simp only [decide_eq_true_eq] at hp
    split_ifs at h with h1
    right; left; refine ⟨rfl,?_,?_⟩ <;> omega
  · change quadCell _ 1 = _ at h
    rw [quadCell1] at h
    change decide ((0<x ∧ hPres (x-1) y) ∨ leftPort (⟨x,hx⟩,⟨y,hy⟩)) = true at hp
    simp only [decide_eq_true_eq] at hp
    unfold leftPort at hp; simp only at hp
    split_ifs at h with h1
    right; right; left; refine ⟨rfl,?_,?_⟩ <;> omega
  · change quadCell _ 2 = _ at h
    rw [quadCell2] at h
    change decide (0<y) = true at hp
    simp only [decide_eq_true_eq] at hp
    split_ifs at h with h1
    right; right; right; refine ⟨rfl,?_,?_⟩ <;> omega

def outerBase : Coord × Fin 4 := (mkC 0 0 (by omega) (by omega),0)

theorem step_sameCycle (pj : Coord × Fin 4) (h : pres pj.1 pj.2 = true) (hs : ¬ IsSlot pj.1 pj.2) :
    (ufaceperm I).SameCycle (occ I pj.1 pj.2) (occ I (gstep pj).1 (gstep pj).2) := by
  have h1 := (faceperm_occ I h hs).1
  rw [← h1]
  exact sameCycle_apply_right.2 (SameCycle.refl _ _)

theorem outer_sameCycle (pj : Coord × Fin 4) (h : OuterPos pj) :
    (ufaceperm I).SameCycle (occ I outerBase.1 outerBase.2) (occ I pj.1 pj.2) := by
  have sc : ∀ pj : Coord × Fin 4, OuterPos pj → (ufaceperm I).SameCycle (occ I pj.1 pj.2)
      (occ I (gstep pj).1 (gstep pj).2) := fun pj h =>
    step_sameCycle I pj (outer_pres pj h).1 (outer_pres pj h).2
  -- bottom side
  have hb : ∀ x (hx : x<1000), (ufaceperm I).SameCycle (occ I outerBase.1 outerBase.2)
      (occ I (mkC x 0 (by omega) (by omega)) 0) := by
    intro x
    induction x with
    | zero => intro _; exact SameCycle.refl _ _
    | succ x ih =>
      intro hx
      have h1 := sc (mkC x 0 (by omega) (by omega),0) (.inl ⟨rfl,rfl,by simp [mkC]; omega⟩)
      rw [bottom_step x hx] at h1
      exact (ih (by omega)).trans h1
  have hr : ∀ y (hy : y<1000), (ufaceperm I).SameCycle (occ I outerBase.1 outerBase.2)
      (occ I (mkC 1000 y (by omega) (by omega)) 1) := by
    intro y
    induction y with
    | zero =>
      intro _
      have h1 := sc (mkC 999 0 (by omega) (by omega),0) (.inl ⟨rfl,rfl,by simp [mkC]⟩)
      rw [corner_steps.1] at h1
      exact (hb 999 (by omega)).trans h1
    | succ y ih =>
      intro hy
      have h1 := sc (mkC 1000 y (by omega) (by omega),1)
        (.inr (.inl ⟨rfl,rfl,by simp [mkC]; omega⟩))
      rw [right_step y hy] at h1
      exact (ih (by omega)).trans h1
  have ht : ∀ n (hn : n<1000), (ufaceperm I).SameCycle (occ I outerBase.1 outerBase.2)
      (occ I (mkC (1000-n) 1000 (by omega) (by omega)) 2) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := sc (mkC 1000 999 (by omega) (by omega),1) (.inr (.inl ⟨rfl,rfl,by simp [mkC]⟩))
      rw [corner_steps.2.1] at h1
      exact (hr 999 (by omega)).trans h1
    | succ n ih =>
      intro hn
      have h1 := sc (mkC (1000-n) 1000 (by omega) (by omega),2)
        (.inr (.inr (.inl ⟨rfl,rfl,by simp [mkC]; omega⟩)))
      rw [top_step (1000-n) (by omega) (by omega)] at h1
      have he : 1000-n-1 = 1000-(n+1) := by omega
      simp only [he] at h1
      exact (ih (by omega)).trans h1
  have hl : ∀ n (hn : n<1000), (ufaceperm I).SameCycle (occ I outerBase.1 outerBase.2)
      (occ I (mkC 0 (1000-n) (by omega) (by omega)) 3) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 := sc (mkC 1 1000 (by omega) (by omega),2)
        (.inr (.inr (.inl ⟨rfl,rfl,by simp [mkC]⟩)))
      rw [corner_steps.2.2.1] at h1
      exact (ht 999 (by omega)).trans h1
    | succ n ih =>
      intro hn
      have h1 := sc (mkC 0 (1000-n) (by omega) (by omega),3)
        (.inr (.inr (.inr ⟨rfl,rfl,by simp [mkC]; omega⟩)))
      rw [left_step (1000-n) (by omega) (by omega)] at h1
      have he : 1000-n-1 = 1000-(n+1) := by omega
      simp only [he] at h1
      exact (ih (by omega)).trans h1
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,j⟩ := pj
  simp only [OuterPos] at h
  rcases h with ⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩
  · subst h1; exact hb x h2
  · subst h1; exact hr y h2
  · subst h1
    have := ht (1000-x) (by omega)
    simp only [show 1000-(1000-x) = x by omega] at this
    exact this
  · subst h1
    have := hl (1000-y) (by omega)
    simp only [show 1000-(1000-y) = y by omega] at this
    exact this

/-! ## The hole boundaries -/

/-- Follow the face walk until the next port slot (with a step bound). -/
def holeWalk : Nat → Coord × Fin 4 → Option (Coord × Fin 4)
  | 0,_ => none
  | n+1,pj => if IsSlot pj.1 pj.2 then some pj else holeWalk n (gstep pj)

theorem holeWalk_spec (n : Nat) (pj r : Coord × Fin 4) (h : holeWalk n pj = some r) :
    ∃ k, (∀ i < k, ¬ IsSlot (gstep^[i] pj).1 (gstep^[i] pj).2) ∧ gstep^[k] pj = r ∧
      IsSlot r.1 r.2 := by
  induction n generalizing pj with
  | zero => simp [holeWalk] at h
  | succ n ih =>
    unfold holeWalk at h
    split_ifs at h with hs
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨0,fun i hi => by omega,rfl,hs⟩
    · obtain ⟨k,h1,h2,h3⟩ := ih (gstep pj) h
      refine ⟨k+1,fun i hi => ?_,by rw [Function.iterate_succ_apply]; exact h2,h3⟩
      rcases i with _|i
      · exact hs
      · rw [Function.iterate_succ_apply]; exact h1 i (by omega)

def holeCellOf (a : Fin 2) (b : Fin 9) : Cell :=
  (⟨if a.val=0 then 100 else 899,by split_ifs <;> omega⟩,⟨479+b.val,by omega⟩)

/-- Every dart along a hole boundary reaches, within twenty face steps, the port slot whose
terminal dart carries its face label. -/
def holeWalkCheck (a : Fin 2) (b : Fin 9) (j : Fin 4) : Bool :=
  let c := holeCellOf a b
  let p := cornerOf c j
  if pres p j && !decide (IsSlot p j) then
    match holeWalk 20 (p,j) with
    | some r => decide (slotOf r.1 = holeSlot p.1.val c)
    | none => false
  else true

theorem holeWalkCheck_all : ∀ a b j, holeWalkCheck a b j = true := by decide

theorem holeCell_of (c : Cell) (hc : HoleCell c) : ∃ a b, c = holeCellOf a b := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := c
  unfold HoleCell at hc
  simp only at hc
  refine ⟨if x=100 then 0 else 1,⟨y-479,by omega⟩,?_⟩
  apply Prod.ext <;> apply Fin.ext
  · simp only [holeCellOf]; split_ifs <;> simp_all
  · simp only [holeCellOf]; omega

theorem hole_sameCycle (p : Coord) (j : Fin 4) (hp : pres p j = true) (hs : ¬ IsSlot p j)
    (c : Cell) (hq : quadCell p (j-1) = some c) (hc : HoleCell c) :
    (ufaceperm I).SameCycle (occ I p j) (innerDart (I.term (holeSlot p.1.val c))) := by
  obtain ⟨a,b,rfl⟩ := holeCell_of c hc
  have hpc := cornerOf_char p j _ hq
  have hchk := holeWalkCheck_all a b j
  unfold holeWalkCheck at hchk
  simp only at hchk
  rw [← hpc] at hchk
  rw [ite_eq_left (by simp [hp,hs])] at hchk
  split at hchk
  · rename_i r hr
    simp only [decide_eq_true_eq] at hchk
    obtain ⟨n,h1,h2,h3⟩ := holeWalk_spec 20 (p,j) r hr
    have hit := (faceperm_iter I (p,j) n hp h1).1
    rw [h2] at hit
    have hocc : occ I r.1 r.2 = innerDart (I.term (slotOf r.1)) := by
      rw [occ,ite_eq_left h3]
    rw [hocc,hchk] at hit
    exact sameCycle_of_iter I n hit
  · exact absurd hchk (by simp)

/-- The first boundary dart after each port slot. -/
def portSegCheck (s : Fin 12) : Bool :=
  !decide (IsSlot (port s) (slotDir s + 1)) &&
    match quadCell (port s) (slotDir s + 1 - 1) with
    | some c => decide (HoleCell c) && decide (holeSlot (port s).1.val c = nextSlot s)
    | none => false

theorem portSegCheck_all : ∀ s, portSegCheck s = true := by decide

/-- One inner face step, possibly through a hole boundary segment. -/
theorem inner_step (c : IDart m) :
    (ufaceperm I).SameCycle (innerDart c) (innerDart (I.phi c)) := by
  have hrev : urev (innerDart c) = innerDart (c.1,!c.2) := rfl
  rcases ht : I.itail (c.1,!c.2) with v|s
  · have h : ufaceperm I (innerDart c) = innerDart (I.phi c) := by
      rw [ufaceperm_apply,hrev,unext_apply,unextFun_inner I ht]
      simp only [InnerData.phi,innerFaceNext,ht]
    rw [← h]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  · have hterm := I.tail_term _ _ ht
    have hpos := pos_inner_term I s
    obtain ⟨-,hp⟩ := occ_pos I hpos
    have hp' : pres (port s) (slotDir s + 1) = true := by
      rw [← port_nextDir]; exact nextDir_pres _ _ hp
    have h : ufaceperm I (innerDart c) = occ I (port s) (slotDir s + 1) := by
      rw [ufaceperm_apply,hrev,hterm,unext_apply,unextFun_pos I hpos,port_nextDir]
    have hphi : I.phi c = I.term (nextSlot s) := by
      simp only [InnerData.phi,innerFaceNext,ht]
    have hchk := portSegCheck_all s
    unfold portSegCheck at hchk
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at hchk
    obtain ⟨hs,hq⟩ := hchk
    split at hq
    · rename_i c' hc'
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hq
      have h2 := hole_sameCycle I (port s) (slotDir s + 1) hp' hs c' hc' hq.1
      rw [hq.2,← hphi] at h2
      rw [← h] at h2
      exact (sameCycle_apply_right.2 (SameCycle.refl _ _)).trans h2
    · exact absurd hq (by simp)

theorem inner_iter (c : IDart m) (n : Nat) :
    (ufaceperm I).SameCycle (innerDart c) (innerDart (I.phi^[n] c)) := by
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (inner_step I _)

/-! ## Each face label is one face cycle -/

noncomputable def innerBase (f : Fin nf) : IDart m := Classical.choose (I.face_reach f)

/-- A chosen dart of each face label. -/
noncomputable def canon : UFace nf → UDart m
  | .inl c => occ I (cornerOf c.val 0) 0
  | .inr (.inl _) => occ I outerBase.1 outerBase.2
  | .inr (.inr f) => innerDart (innerBase I f)

theorem inner_canon (c : IDart m) :
    (ufaceperm I).SameCycle (canon I (.inr (.inr (I.iface c)))) (innerDart c) := by
  have hb := Classical.choose_spec (I.face_reach (I.iface c))
  obtain ⟨i,hi⟩ := hb.2 c rfl
  have h := inner_iter I (innerBase I (I.iface c)) i
  have hi' : I.phi^[i] (innerBase I (I.iface c)) = c := hi
  rw [hi'] at h
  exact h

theorem canon_sameCycle (d : UDart m) : (ufaceperm I).SameCycle (canon I (uface I d)) d := by
  rcases isGrid_or_inner d with hd|⟨c,rfl⟩
  · obtain ⟨e,b⟩ := d
    have hpos : ∃ p j, pos I (e,b) = some (p,j) := by
      rcases hd with ⟨a,ha⟩|⟨a,ha⟩ <;> change e = _ at ha <;> subst ha <;> cases b <;>
        exact ⟨_,_,rfl⟩
    obtain ⟨p,j,hpj⟩ := hpos
    obtain ⟨hocc,hp⟩ := occ_pos I hpj
    have hs : ¬ IsSlot p j := by
      intro hs
      rw [occ,ite_eq_left hs] at hocc
      have h1 := congrArg Prod.fst hocc
      rcases hd with ⟨a,ha⟩|⟨a,ha⟩ <;> change e = _ at ha <;> rw [ha] at h1 <;>
        simp [innerDart] at h1
    rw [← hocc,uface_occ I hp]
    unfold cornerLabel
    rcases hq : quadCell p (j-1) with _|c
    · exact outer_sameCycle I (p,j) (outer_char p j hp hq)
    · by_cases hc : HoleCell c
      · simp only [cellLabel,hc,dite_true]
        exact ((inner_canon I _).trans (hole_sameCycle I p j hp hs c hq hc).symm)
      · simp only [cellLabel,hc,dite_false]
        rw [cornerOf_char p j c hq]
        exact (cell_sameCycle I c hc j).symm
  · rw [uface_inner]; exact inner_canon I c

theorem uface_sameCycle {a b : UDart m} (h : uface I a = uface I b) :
    (ufaceperm I).SameCycle a b := by
  have h1 := canon_sameCycle I a
  have h2 := canon_sameCycle I b
  rw [h] at h1
  exact h1.symm.trans h2

theorem card_ucyc_eq : Fintype.card (UCyc I) = 999983 + nf := by
  rw [← card_uface]
  have key : ∀ n : Nat, ∀ d, uface I (((ufaceperm I)^n) d) = uface I d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro d; rw [pow_succ',mul_apply,ufaceperm_apply,uface_next_rev,ih]
  let g : UCyc I → UFace nf :=
    Quotient.lift (s := SameCycle.setoid (ufaceperm I)) (uface I) (fun a b h => by
    obtain ⟨i,hi⟩ := (h : (ufaceperm I).SameCycle a b)
    rw [← hi]
    rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
    · rw [zpow_natCast,key]
    · rw [zpow_neg,zpow_natCast]
      have h2 := key n (((ufaceperm I)^n)⁻¹ a)
      rw [show ((ufaceperm I)^n) (((ufaceperm I)^n)⁻¹ a) = a by simp] at h2
      exact h2)
  apply Fintype.card_of_bijective (f := g)
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound (uface_sameCycle I hxy)
  · intro z
    obtain ⟨d,hd⟩ := uface_surjective I z
    exact ⟨ucyc I d,hd⟩

/-- **Exact Euler characteristic of the glued surface.** -/
theorem euler_eq : (gluedRibbon I).surface.eulerChar = (k:Int) + nf - m := by
  rw [(gluedRibbon I).eulerChar_ribbon,card_uvertex,card_uedge,card_udart]
  have h := card_ucyc_eq I
  change Fintype.card (UCyc I) = _ at h
  rw [h]
  push_cast
  ring

/-- The glued surface is the orientable surface of genus `g` with `2 - 2g = k + nf - m`. -/
theorem glued_surface_exact : ∃ g : Nat, 2 - 2*(g:Int) = (k:Int) + nf - m ∧
    Nonempty (TopComb.Nerve.Poly (gluedRibbon I).surface ≃ₜ
      WordSpace (SurfaceType.orientable g).word) := by
  obtain ⟨g,-,h2,h3,-⟩ := glued_surface I
  exact ⟨g,h2.symm.trans (euler_eq I),h3⟩

end HananiTutteGenusThree.Upper
