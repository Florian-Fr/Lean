import HananiTutteGenusThree.UpperCycles

/-!
# A cyclic chain of copies of a rotation system, joined by bridges

For a finite rotation system `R` (a `RibbonData`), a dart `a` and `n : ℕ`, we form `n+1`
disjoint copies of `R` and join copy `j` to copy `j+1` (indices modulo `n+1`) by one bridge
edge. The bridge `j` leaves copy `j` at the tail of `a`, inserted right after `a` in the
rotation, and enters copy `j+1` at the tail of `b = rev (next a)`, inserted right after `b`.
Both corners lie on the face of `R` through `next a`.

The faces of the new rotation system are the faces of the copies other than that face, together
with exactly two more faces: one consisting of the copies of `next a` and the incoming bridge
darts, the other of all remaining darts of the copies of that face and the outgoing bridge
darts. We give explicit face labels and cyclic coordinates. Hence the Euler characteristic of
the capped ribbon surface is `(n+1) χ(R) - 2n`, and if `R` is connected with surface of genus
`g`, the new surface is the closed orientable surface of genus `(n+1) g` (TopComb's
classification).
-/

namespace HananiTutteGenusThree.CorollaryDrawing

open Equiv Equiv.Perm HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper
open TopComb.TriangulatedSurfaces
open Fin.NatCast Fin.CommRing

set_option linter.unusedSectionVars false

variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype D] [Fintype V] [Fintype E] [Fintype F]

/-! ## Small tools -/

theorem sc_of_eq {α : Type} {p : Perm α} {x y : α} (h : p x = y) : p.SameCycle x y := by
  rw [← h]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)

theorem sc_of_eq2 {α : Type} {p : Perm α} {x y : α} (h : p (p x) = y) : p.SameCycle x y := by
  rw [← h]; exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))

/-- A chain of steps along `Fin (n+1)` gives a common cycle. -/
theorem sc_fin {α : Type} {p : Perm α} {n : Nat} (x : Fin (n+1) → α)
    (h : ∀ j, p.SameCycle (x j) (x (j+1))) (j : Fin (n+1)) : p.SameCycle (x 0) (x j) := by
  have key : ∀ m : Nat, p.SameCycle (x 0) (x (m : Fin (n+1))) := by
    intro m
    induction m with
    | zero => simpa using SameCycle.refl p (x 0)
    | succ m ih => rw [Nat.cast_succ]; exact ih.trans (h _)
  simpa using key j.val

/-- Cyclic coordinates read from an arbitrary starting position. -/
theorem cc_shift {α U : Type} {p : Perm α} {u : α → U} {x : U} (C : CycleCoordinates p u x)
    (p₀ : Fin (C.n+2)) (t : Nat) : C.pos (p₀ + (t : Fin (C.n+2))) = (⇑p)^[t] (C.pos p₀) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.cast_succ,← add_assoc,← C.succ,ih,Function.iterate_succ_apply']

theorem cc_iter_reach {α U : Type} {p : Perm α} {u : α → U} {x : U}
    (C : CycleCoordinates p u x) (p₀ : Fin (C.n+2)) (i : Fin (C.n+2)) :
    C.pos i = (⇑p)^[(i - p₀).val] (C.pos p₀) := by
  rw [← cc_shift C p₀,Fin.cast_val_eq_self,add_sub_cancel]

/-! ## The bridged rotation system -/

section Defs

variable (R : RibbonData D V E F) (n : Nat) (a : D)

/-- The dart after which the incoming bridge is inserted. -/
def bdart : D := R.rev (R.next a)

/-- Darts: copies of darts of `R`, and the two darts of each bridge. -/
abbrev BD (D : Type) (n : Nat) : Type := Fin (n+1) × D ⊕ Fin (n+1) × Bool
/-- Vertices: copies of vertices of `R`. -/
abbrev BV (V : Type) (n : Nat) : Type := Fin (n+1) × V
/-- Edges: copies of edges of `R`, and the bridges. -/
abbrev BE (E : Type) (n : Nat) : Type := Fin (n+1) × E ⊕ Fin (n+1)
/-- Face labels: copies of the faces other than the face of `rev a`, and two more faces. -/
abbrev BF : Type := {p : Fin (n+1) × F // p.2 ≠ R.face (R.rev a)} ⊕ Bool

instance bdDecEq : DecidableEq (BD D n) := fun x y => instDecidableEqSum x y
instance bvDecEq : DecidableEq (BV V n) := fun x y => instDecidableEqProd x y
instance beDecEq : DecidableEq (BE E n) := fun x y => instDecidableEqSum x y
instance bfDecEq : DecidableEq (BF R n a) := fun x y => instDecidableEqSum x y

theorem vertex_bdart : R.vertex (bdart R a) ≠ R.vertex a := by
  have h1 := R.vertex_rev_ne (R.next a)
  rw [R.vertex_next] at h1
  exact h1

theorem bdart_ne : bdart R a ≠ a := fun h => vertex_bdart R a (congrArg R.vertex h)

theorem next_bdart_ne : R.next (bdart R a) ≠ R.next a :=
  fun h => bdart_ne R a (R.next.injective h)

theorem rev_bdart : R.rev (bdart R a) = R.next a := by simp [bdart]

def bnextF : BD D n → BD D n
  | .inl (j,d) => if d = a then .inr (j,false) else if d = bdart R a then .inr (j-1,true)
      else .inl (j,R.next d)
  | .inr (j,false) => .inl (j,R.next a)
  | .inr (j,true) => .inl (j+1,R.next (bdart R a))

def bprevF : BD D n → BD D n
  | .inl (j,d) => if d = R.next a then .inr (j,false)
      else if d = R.next (bdart R a) then .inr (j-1,true) else .inl (j,R.next.symm d)
  | .inr (j,false) => .inl (j,a)
  | .inr (j,true) => .inl (j+1,bdart R a)

theorem bprev_bnext (x : BD D n) : bprevF R n a (bnextF R n a x) = x := by
  rcases x with ⟨j,d⟩|⟨j,_|_⟩
  · by_cases ha : d = a
    · subst ha; simp [bnextF,bprevF]
    by_cases hb : d = bdart R a
    · subst hb; simp [bnextF,bprevF,bdart_ne R a]
    have h1 : R.next d ≠ R.next a := fun h => ha (R.next.injective h)
    have h2 : R.next d ≠ R.next (bdart R a) := fun h => hb (R.next.injective h)
    simp [bnextF,bprevF,ha,hb,h1,h2]
  · simp [bnextF,bprevF]
  · simp [bnextF,bprevF,next_bdart_ne R a]

theorem bnext_bprev (x : BD D n) : bnextF R n a (bprevF R n a x) = x := by
  rcases x with ⟨j,d⟩|⟨j,_|_⟩
  · by_cases ha : d = R.next a
    · subst ha; simp [bnextF,bprevF]
    by_cases hb : d = R.next (bdart R a)
    · subst hb; simp [bnextF,bprevF,next_bdart_ne R a]
    have h1 : R.next.symm d ≠ a := fun h => ha (by rw [← h]; simp)
    have h2 : R.next.symm d ≠ bdart R a := fun h => hb (by rw [← h]; simp)
    simp [bnextF,bprevF,ha,hb,h1,h2]
  · simp [bnextF,bprevF]
  · simp [bnextF,bprevF,bdart_ne R a]

/-- The rotation of the bridged system. -/
def bnext : Perm (BD D n) := ⟨bnextF R n a,bprevF R n a,bprev_bnext R n a,bnext_bprev R n a⟩

def brevF : BD D n → BD D n
  | .inl (j,d) => .inl (j,R.rev d)
  | .inr (j,s) => .inr (j,!s)

theorem brev_brev (x : BD D n) : brevF R n (brevF R n x) = x := by
  rcases x with ⟨j,d⟩|⟨j,s⟩ <;> simp [brevF]

/-- Reversal of darts. -/
def brev : Perm (BD D n) := ⟨brevF R n,brevF R n,brev_brev R n,brev_brev R n⟩

def bvertex : BD D n → BV V n
  | .inl (j,d) => (j,R.vertex d)
  | .inr (j,false) => (j,R.vertex a)
  | .inr (j,true) => (j+1,R.vertex (bdart R a))

def bedge : BD D n → BE E n
  | .inl (j,d) => .inl (j,R.edge d)
  | .inr (j,_) => .inr j

/-- Face labels. -/
noncomputable def bface : BD D n → BF R n a
  | .inl (j,d) => if h : R.face d = R.face (R.rev a) then .inr (decide (d = R.next a))
      else .inl ⟨(j,R.face d),h⟩
  | .inr (_,s) => .inr s

@[simp] theorem bnext_inl_a (j : Fin (n+1)) : bnext R n a (.inl (j,a)) = .inr (j,false) := by
  simp [bnext,bnextF]

@[simp] theorem bnext_inl_b (j : Fin (n+1)) :
    bnext R n a (.inl (j,bdart R a)) = .inr (j-1,true) := by
  simp [bnext,bnextF,bdart_ne R a]

theorem bnext_inl (j : Fin (n+1)) {d : D} (ha : d ≠ a) (hb : d ≠ bdart R a) :
    bnext R n a (.inl (j,d)) = .inl (j,R.next d) := by
  simp [bnext,bnextF,ha,hb]

@[simp] theorem bnext_inr_false (j : Fin (n+1)) :
    bnext R n a (.inr (j,false)) = .inl (j,R.next a) := rfl

@[simp] theorem bnext_inr_true (j : Fin (n+1)) :
    bnext R n a (.inr (j,true)) = .inl (j+1,R.next (bdart R a)) := rfl

@[simp] theorem brev_inl (j : Fin (n+1)) (d : D) : brev R n (.inl (j,d)) = .inl (j,R.rev d) := rfl
@[simp] theorem brev_inr (j : Fin (n+1)) (s : Bool) : brev R n (.inr (j,s)) = .inr (j,!s) := rfl

theorem bvertex_next (x : BD D n) : bvertex R n a (bnext R n a x) = bvertex R n a x := by
  rcases x with ⟨j,d⟩|⟨j,_|_⟩
  · by_cases ha : d = a
    · subst ha; simp [bvertex]
    by_cases hb : d = bdart R a
    · subst hb; simp [bvertex]
    rw [bnext_inl R n a j ha hb]; simp [bvertex,R.vertex_next]
  · simp [bvertex,R.vertex_next]
  · simp [bvertex,R.vertex_next]

theorem bvertex_rev_ne (x : BD D n) : bvertex R n a (brev R n x) ≠ bvertex R n a x := by
  rcases x with ⟨j,d⟩|⟨j,_|_⟩
  · simp [bvertex,R.vertex_rev_ne d]
  · simp [bvertex,vertex_bdart R a]
  · simp [bvertex,Ne.symm (vertex_bdart R a)]

theorem bnext_ne (x : BD D n) : bnext R n a x ≠ x := by
  rcases x with ⟨j,d⟩|⟨j,_|_⟩
  · by_cases ha : d = a
    · subst ha; simp
    by_cases hb : d = bdart R a
    · subst hb; simp
    rw [bnext_inl R n a j ha hb]; simp [R.next_ne d]
  · simp
  · simp

/-- The face permutation `x ↦ next (rev x)` on copies of darts away from the special corners. -/
theorem bphi_inl (j : Fin (n+1)) {d : D} (ha : d ≠ R.rev a) (hb : d ≠ R.next a) :
    bnext R n a (brev R n (.inl (j,d))) = .inl (j,R.next (R.rev d)) := by
  rw [brev_inl]
  apply bnext_inl
  · intro h; apply ha; rw [← h]; simp
  · intro h; apply hb; rw [← rev_bdart R a,← h]; simp

theorem face_rev_a_next : R.face (R.next a) = R.face (R.rev a) := by
  have := R.face_next_rev (R.rev a)
  simpa using this

theorem bface_next_rev (x : BD D n) :
    bface R n a (bnext R n a (brev R n x)) = bface R n a x := by
  have hna : R.next a ≠ R.rev a := R.next_ne_rev a
  rcases x with ⟨j,d⟩|⟨j,_|_⟩
  · by_cases ha : d = R.rev a
    · subst ha
      simp [bface,hna.symm]
    by_cases hb : d = R.next a
    · subst hb
      have h1 : bnext R n a (brev R n (.inl (j,R.next a))) = .inr (j-1,true) := by
        rw [brev_inl,← rev_bdart R a,R.rev_sq,bnext_inl_b]
      rw [h1]
      simp [bface,face_rev_a_next R a]
    rw [bphi_inl R n a j ha hb]
    have hf := R.face_next_rev d
    have h1 : R.next (R.rev d) ≠ R.next a := by
      intro h; apply ha; rw [← R.rev_sq d,R.next.injective h]
    simp only [bface,hf,h1,hb,decide_false]
  · simp only [brev_inr,Bool.not_false,bnext_inr_true,bface]
    have hf : R.face (R.next (bdart R a)) = R.face (R.rev a) := by
      have := R.face_next_rev (R.next a)
      change R.face (R.next (bdart R a)) = _ at this
      rw [this,face_rev_a_next R a]
    simp [hf,next_bdart_ne R a]
  · simp [bface,face_rev_a_next R a]

/-! ### Vertex cycles -/

theorem sc_next (j : Fin (n+1)) (d : D) :
    (bnext R n a).SameCycle (.inl (j,d)) (.inl (j,R.next d)) := by
  by_cases ha : d = a
  · subst ha; exact sc_of_eq2 (by simp)
  by_cases hb : d = bdart R a
  · subst hb; exact sc_of_eq2 (by simp)
  exact sc_of_eq (bnext_inl R n a j ha hb)

theorem sc_next_iter (j : Fin (n+1)) (d : D) (i : Nat) :
    (bnext R n a).SameCycle (.inl (j,d)) (.inl (j,(⇑R.next)^[i] d)) := by
  induction i with
  | zero => exact SameCycle.refl _ _
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (sc_next R n a j _)

noncomputable def bvertexCycle (x : BV V n) :
    CycleCoordinates (bnext R n a) (bvertex R n a) x := by
  classical
  obtain ⟨j,v⟩ := x
  let C := R.vertex_cycle v
  have hC0 : R.vertex (C.pos 0) = v := (C.cover _).2 ⟨0,rfl⟩
  refine cycleCoordinatesOfSameCycle (bnext R n a) (bvertex R n a) (j,v) (.inl (j,C.pos 0))
    (by simp [bvertex,hC0]) (bnext_ne R n a _) (bvertex_next R n a) ?_
  have hcopy : ∀ d, R.vertex d = v → (bnext R n a).SameCycle (.inl (j,C.pos 0)) (.inl (j,d)) := by
    intro d hd
    obtain ⟨i,rfl⟩ := (C.cover d).1 hd
    rw [cc_iter_reach C 0 i]
    exact sc_next_iter R n a j _ _
  rintro (⟨j',d⟩|⟨j',_|_⟩) hx
  · simp only [bvertex,Prod.mk.injEq] at hx
    obtain ⟨rfl,hd⟩ := hx
    exact hcopy d hd
  · simp only [bvertex,Prod.mk.injEq] at hx
    obtain ⟨rfl,hd⟩ := hx
    exact (hcopy a hd).trans (sc_of_eq (bnext_inl_a R n a j'))
  · simp only [bvertex,Prod.mk.injEq] at hx
    obtain ⟨rfl,hd⟩ := hx
    have h := (hcopy (bdart R a) hd).trans (sc_of_eq (bnext_inl_b R n a (j'+1)))
    simpa using h

/-! ### Face cycles -/

/-- The face permutation of the bridged system. -/
def bphi : Perm (BD D n) := (brev R n).trans (bnext R n a)

@[simp] theorem bphi_apply (x : BD D n) : bphi R n a x = bnext R n a (brev R n x) := rfl

theorem bphi_ne (x : BD D n) : bphi R n a x ≠ x := by
  intro h
  have h1 := bvertex_next R n a (brev R n x)
  rw [← bphi_apply,h] at h1
  exact bvertex_rev_ne R n a x h1.symm

/-- The face permutation of `R`. -/
theorem phi_iter_sc (j : Fin (n+1)) (d : D) (t : Nat)
    (h : ∀ s < t, (⇑(R.rev.trans R.next))^[s] d ≠ R.rev a ∧
      (⇑(R.rev.trans R.next))^[s] d ≠ R.next a) :
    (bphi R n a).SameCycle (.inl (j,d)) (.inl (j,(⇑(R.rev.trans R.next))^[t] d)) := by
  induction t with
  | zero => exact SameCycle.refl _ _
  | succ t ih =>
    refine (ih (fun s hs => h s (by omega))).trans (sc_of_eq ?_)
    rw [Function.iterate_succ_apply',bphi_apply,bphi_inl R n a j (h t (by omega)).1
      (h t (by omega)).2]
    rfl

noncomputable def bfaceCycle (x : BF R n a) :
    CycleCoordinates ((brev R n).trans (bnext R n a)) (bface R n a) x := by
  classical
  have hinv : ∀ y, bface R n a (((brev R n).trans (bnext R n a)) y) = bface R n a y :=
    bface_next_rev R n a
  have hne : ∀ y, ((brev R n).trans (bnext R n a)) y ≠ y := bphi_ne R n a
  change CycleCoordinates (bphi R n a) (bface R n a) x
  rcases x with ⟨⟨j,f⟩,hf⟩|s
  · -- an ordinary face of copy `j`
    let C := R.face_cycle f
    have hC0 : R.face (C.pos 0) = f := (C.cover _).2 ⟨0,rfl⟩
    refine cycleCoordinatesOfSameCycle (bphi R n a) (bface R n a) _ (.inl (j,C.pos 0))
      (by simp [bface,hC0,hf]) (hne _) hinv ?_
    rintro (⟨j',d⟩|⟨j',s⟩) hx
    · simp only [bface] at hx
      split_ifs at hx with h
      simp only [Sum.inl.injEq,Subtype.mk.injEq,Prod.mk.injEq] at hx
      obtain ⟨rfl,hd⟩ := hx
      obtain ⟨i,rfl⟩ := (C.cover d).1 hd
      rw [cc_iter_reach C 0 i]
      apply phi_iter_sc
      intro s _
      have hfs : R.face ((⇑(R.rev.trans R.next))^[s] (C.pos 0)) = f := by
        rw [← cc_shift C 0 s]; exact (C.cover _).2 ⟨_,rfl⟩
      constructor
      · intro h'; rw [h'] at hfs; exact hf hfs.symm
      · intro h'; rw [h',face_rev_a_next] at hfs; exact hf hfs.symm
    · simp [bface] at hx
  · cases s with
    | true =>
      -- the copies of `next a` and the incoming bridge darts
      refine cycleCoordinatesOfSameCycle (bphi R n a) (bface R n a) _ (.inr (0,true))
        rfl (hne _) hinv ?_
      have hstep : ∀ j : Fin (n+1), (bphi R n a).SameCycle (.inr (j+1,true)) (.inr (j,true)) := by
        intro j
        refine sc_of_eq2 ?_
        rw [bphi_apply,bphi_apply,brev_inr,Bool.not_true,bnext_inr_false,brev_inl,
          ← rev_bdart R a,R.rev_sq,bnext_inl_b,add_sub_cancel_right]
      have hall : ∀ j : Fin (n+1), (bphi R n a).SameCycle (.inr (0,true)) (.inr (j,true)) :=
        sc_fin (fun j => (.inr (j,true) : BD D n)) (fun j => (hstep j).symm)
      rintro (⟨j,d⟩|⟨j,s⟩) hx
      · simp only [bface] at hx
        split_ifs at hx with h
        simp only [Sum.inr.injEq,decide_eq_true_eq] at hx
        subst hx
        have h1 : bphi R n a (.inr (j,true)) = .inl (j,R.next a) := by simp
        exact (hall j).trans (sc_of_eq h1)
      · simp only [bface,Sum.inr.injEq] at hx
        subst hx
        exact hall j
    | false =>
      -- all other darts of the copies of the face of `rev a`, and the outgoing bridge darts
      refine cycleCoordinatesOfSameCycle (bphi R n a) (bface R n a) _ (.inr (0,false))
        rfl (hne _) hinv ?_
      let fs := R.face (R.rev a)
      let C := R.face_cycle fs
      obtain ⟨p₀,hp₀⟩ := (C.cover (R.next a)).1 (face_rev_a_next R a)
      let L := C.n + 2
      let φ := R.rev.trans R.next
      have hφ : ∀ t : Nat, C.pos (p₀ + (t : Fin L)) = (⇑φ)^[t] (R.next a) := by
        intro t; rw [cc_shift C p₀ t,hp₀]
      -- the position of `rev a`
      have hrev : C.pos (p₀ + ((L-1 : Nat) : Fin L)) = R.rev a := by
        have h1 : ((L-1 : Nat) : Fin L) = -1 := by
          rw [Nat.cast_sub (by omega),Fin.natCast_self,Nat.cast_one,zero_sub]
        rw [h1,← sub_eq_add_neg]
        apply φ.injective
        show (R.rev.trans R.next) (C.pos (p₀ - 1)) = (R.rev.trans R.next) (R.rev a)
        rw [C.succ,sub_add_cancel,hp₀]
        simp
      have hcast : ∀ t u : Nat, t < L → u < L → (t : Fin L) = (u : Fin L) → t = u := by
        intro t u ht hu h
        have := congrArg Fin.val h
        rwa [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu] at this
      have hgood : ∀ s, 1 ≤ s → s < L-1 → (⇑φ)^[s] (R.next a) ≠ R.rev a ∧
          (⇑φ)^[s] (R.next a) ≠ R.next a := by
        intro s h1 h2
        constructor
        · intro h
          rw [← hφ,← hrev] at h
          have := hcast _ _ (by omega) (by omega) (add_left_cancel (C.inj h))
          omega
        · intro h
          rw [← hφ] at h
          conv_rhs at h => rw [← hp₀]
          have h' := C.inj h
          rw [add_eq_left] at h'
          have := hcast s 0 (by omega) (by omega) (by simpa using h')
          omega
      -- within copy `j`, all these darts are in one cycle with the copy of `φ (next a)`
      have hseg : ∀ (j : Fin (n+1)) (t : Nat), 1 ≤ t → t < L →
          (bphi R n a).SameCycle (.inl (j,(⇑φ)^[1] (R.next a)))
            (.inl (j,(⇑φ)^[t] (R.next a))) := by
        intro j t h1 h2
        have h := phi_iter_sc R n a j ((⇑φ)^[1] (R.next a)) (t-1) (fun s hs => by
          rw [← Function.iterate_add_apply]
          exact hgood (s+1) (by omega) (by omega))
        rwa [← Function.iterate_add_apply,show t-1+1 = t by omega] at h
      have hin : ∀ j : Fin (n+1), bphi R n a (.inr (j,false)) = .inl (j+1,(⇑φ)^[1] (R.next a)) := by
        intro j
        simp only [bphi_apply,brev_inr,Bool.not_false,bnext_inr_true,Function.iterate_one]
        rfl
      have hout : ∀ j : Fin (n+1),
          bphi R n a (.inl (j,(⇑φ)^[L-1] (R.next a))) = .inr (j,false) := by
        intro j
        rw [← hφ,hrev,bphi_apply,brev_inl,R.rev_sq,bnext_inl_a]
      have hstep : ∀ j : Fin (n+1), (bphi R n a).SameCycle (.inr (j,false)) (.inr (j+1,false)) := by
        intro j
        exact ((sc_of_eq (hin j)).trans (hseg (j+1) (L-1) (by omega) (by omega))).trans
          (sc_of_eq (hout (j+1)))
      have hall : ∀ j : Fin (n+1), (bphi R n a).SameCycle (.inr (0,false)) (.inr (j,false)) :=
        sc_fin (fun j => (.inr (j,false) : BD D n)) hstep
      rintro (⟨j,d⟩|⟨j,s⟩) hx
      · simp only [bface] at hx
        split_ifs at hx with h
        simp only [Sum.inr.injEq,decide_eq_false_iff_not] at hx
        obtain ⟨i,rfl⟩ := (C.cover d).1 h
        have hi := cc_iter_reach C p₀ i
        rw [hp₀] at hi
        have hi1 : 1 ≤ (i - p₀).val := by
          by_contra h0
          have : (i - p₀).val = 0 := by omega
          rw [this] at hi
          exact hx hi
        rw [hi]
        have := (hall (j-1)).trans ((sc_of_eq (hin (j-1))).trans
          (hseg (j-1+1) _ hi1 (i - p₀).isLt))
        rw [sub_add_cancel] at this
        exact this
      · simp only [bface,Sum.inr.injEq] at hx
        subst hx
        exact hall j

/-- **The bridged rotation system.** -/
noncomputable def bridged : RibbonData (BD D n) (BV V n) (BE E n) (BF R n a) where
  next := bnext R n a
  rev := brev R n
  vertex := bvertex R n a
  edge := bedge R n
  face := bface R n a
  rev_rev x := brev_brev R n x
  vertex_next := bvertex_next R n a
  vertex_rev_ne := bvertex_rev_ne R n a
  edge_fibre x y := by
    rcases x with ⟨j,d⟩|⟨j,s⟩ <;> rcases y with ⟨j',d'⟩|⟨j',s'⟩
    · simp only [bedge,Sum.inl.injEq,Prod.mk.injEq,brev_inl]
      constructor
      · rintro ⟨rfl,h⟩
        rcases (R.edge_fibre _ _).1 h with rfl|rfl
        · exact .inl ⟨rfl,rfl⟩
        · exact .inr ⟨rfl,rfl⟩
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact ⟨rfl,rfl⟩
        · exact ⟨rfl,(R.edge_fibre _ _).2 (.inr rfl)⟩
    · simp [bedge]
    · simp [bedge]
    · simp only [bedge,Sum.inr.injEq,brev_inr,Prod.mk.injEq]
      constructor
      · rintro rfl
        cases s <;> cases s' <;> simp
      · rintro (⟨rfl,-⟩|⟨rfl,-⟩) <;> rfl
  edge_surj := by
    rintro (⟨j,e⟩|j)
    · obtain ⟨d,rfl⟩ := R.edge_surj e
      exact ⟨.inl (j,d),rfl⟩
    · exact ⟨.inr (j,false),rfl⟩
  face_next_rev := bface_next_rev R n a
  vertex_cycle := bvertexCycle R n a
  face_cycle := bfaceCycle R n a

end Defs

/-! ## Euler characteristic, connectedness and the surface -/

section Surface

variable (R : RibbonData D V E F) (n : Nat) (a : D)

theorem card_bf :
    (Fintype.card (BF R n a) : Int) = (n+1) * (Fintype.card F : Int) - (n+1) + 2 := by
  classical
  have h1 : Fintype.card {p : Fin (n+1) × F // p.2 = R.face (R.rev a)} = n+1 := by
    rw [Fintype.card_congr (show {p : Fin (n+1) × F // p.2 = R.face (R.rev a)} ≃ Fin (n+1) from
      { toFun := fun p => p.1.1
        invFun := fun j => ⟨(j,R.face (R.rev a)),rfl⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.symm)
        right_inv := fun j => rfl })]
    simp
  have h2 := Fintype.card_subtype_compl (fun p : Fin (n+1) × F => p.2 = R.face (R.rev a))
  have h3 : Fintype.card (BF R n a) =
      Fintype.card {p : Fin (n+1) × F // ¬ p.2 = R.face (R.rev a)} + 2 := by
    simp [BF]
  have h4 : n+1 ≤ Fintype.card (Fin (n+1) × F) := by
    have h := Fintype.card_subtype_le (fun p : Fin (n+1) × F => p.2 = R.face (R.rev a))
    rw [h1] at h
    exact h
  rw [h3,h2,h1]
  simp only [Fintype.card_prod,Fintype.card_fin] at h4 ⊢
  push_cast [h4]
  ring

theorem bridged_euler :
    (bridged R n a).surface.eulerChar = (n+1) * R.surface.eulerChar - 2*n := by
  rw [(bridged R n a).eulerChar_ribbon,R.eulerChar_ribbon,card_bf]
  simp only [BD,BV,BE,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  ring

theorem bridged_connected
    (hc : ∀ x y : V, Relation.ReflTransGen
      (fun u w => ∃ d, R.vertex d = u ∧ R.vertex (R.rev d) = w) x y)
    (x y : BV V n) :
    Relation.ReflTransGen (fun u w => ∃ d, (bridged R n a).vertex d = u ∧
      (bridged R n a).vertex ((bridged R n a).rev d) = w) x y := by
  let Adj := fun u w : BV V n => ∃ d, (bridged R n a).vertex d = u ∧
      (bridged R n a).vertex ((bridged R n a).rev d) = w
  have hsymm : Std.Symm Adj := ⟨fun u w ⟨d,h1,h2⟩ => ⟨brev R n d,h2,by
    change bvertex R n a (brevF R n (brevF R n d)) = u
    rw [brev_brev]; exact h1⟩⟩
  have hcopy : ∀ (j : Fin (n+1)) (v w : V), Relation.ReflTransGen Adj (j,v) (j,w) := by
    intro j v w
    refine Relation.ReflTransGen.lift (fun v => ((j,v) : BV V n)) ?_ v w (hc v w)
    rintro u u' ⟨d,rfl,rfl⟩
    exact ⟨.inl (j,d),rfl,rfl⟩
  have hbridge : ∀ j : Fin (n+1), Adj (j,R.vertex a) (j+1,R.vertex (bdart R a)) :=
    fun j => ⟨.inr (j,false),rfl,rfl⟩
  have hroot : ∀ j : Fin (n+1), Relation.ReflTransGen Adj (0,R.vertex a) (j,R.vertex a) := by
    have key : ∀ m : Nat,
        Relation.ReflTransGen Adj (0,R.vertex a) ((m : Fin (n+1)),R.vertex a) := by
      intro m
      induction m with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ m ih =>
        rw [Nat.cast_succ]
        exact (ih.tail (hbridge _)).trans (hcopy _ _ _)
    intro j
    simpa using key j.val
  have hall : ∀ z : BV V n, Relation.ReflTransGen Adj (0,R.vertex a) z := by
    rintro ⟨j,v⟩
    exact (hroot j).trans (hcopy j _ _)
  exact (Std.Symm.symm _ _ (hall x)).trans (hall y)

/-- **The bridged rotation system realizes the closed orientable surface of genus `(n+1) g`**
if `R` is connected and realizes the surface of genus `g`. -/
theorem bridged_homeomorph
    (hc : ∀ x y : V, Relation.ReflTransGen
      (fun u w => ∃ d, R.vertex d = u ∧ R.vertex (R.rev d) = w) x y)
    (g : Nat) (he : R.surface.eulerChar = 2 - 2*(g:Int)) :
    Nonempty (TopComb.Nerve.Poly (bridged R n a).surface ≃ₜ
      WordSpace (SurfaceType.orientable ((n+1)*g)).word) := by
  have : Nonempty (BV V n) := ⟨(0,R.vertex a)⟩
  refine (bridged R n a).nonempty_homeomorph_orientable_surface
    (bridged_connected R n a hc) _ ?_
  rw [bridged_euler,he]
  push_cast
  ring

end Surface

end HananiTutteGenusThree.CorollaryDrawing
