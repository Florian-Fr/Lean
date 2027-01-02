import HananiTutteGenusThree.UpperGrid
import HananiTutteGenusThree.ConcreteRibbon

/-!
# The genus-two planarized gadget as inner rotation system

The verified 306-vertex planarization of the relative gadget `H` (vertices `U₀,U₁,U₂ = 0,1,2`,
terminals `P = 3`, `Q = 4`, crossing vertices `5, …, 305`) is turned into `InnerData` for the
gluing. Inner dart `(e,b)` is the certificate dart `2e+b`. Non-terminal vertex codes are
renumbered `0,1,2,5,…,305 ↦ 0,…,303`. The terminal dart of colour `s` at `P` or `Q` is attached
to the port of slot `s`. All rotation and face facts are inherited from the verified
`concreteRibbon`; the new finite checks concern only the terminals and a breadth-first forest
towards the terminals.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Planarization Equiv Equiv.Perm

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- For each renumbered non-terminal vertex, a dart towards a vertex closer to the terminals. -/
def gParent : List Nat := [
  0,340,884,9,186,2,205,245,22,20,16,11,14,84,908,82,86,18,80,230,78,65,454,76,32,614,603,789,
  766,920,947,34,1034,1059,68,39,92,43,59,94,494,560,620,599,783,45,50,47,90,41,207,171,173,
  177,182,179,769,906,944,1056,175,228,200,224,216,581,209,750,220,218,226,222,1166,242,203,
  101,198,345,466,568,579,191,104,320,531,131,845,970,133,1181,258,144,434,460,521,629,142,127,
  116,821,152,860,110,236,148,982,150,125,114,140,1198,1184,240,336,276,252,256,274,264,880,
  262,254,260,1130,250,1224,517,288,292,724,835,878,1000,290,1083,334,285,1222,338,328,309,705,
  307,326,989,324,1117,1126,1205,322,384,386,382,590,392,379,806,771,902,942,1049,420,483,554,
  610,411,418,443,399,445,1018,1036,441,377,352,350,397,394,347,810,405,407,355,456,586,366,
  663,574,739,364,450,448,458,452,368,475,656,588,572,486,802,498,492,496,500,488,502,728,504,
  882,1132,1226,523,527,525,529,633,540,825,828,562,542,564,1074,533,787,804,624,618,622,626,
  612,800,637,926,639,631,1040,635,643,583,808,601,605,737,698,837,998,678,1085,1122,674,1216,
  722,720,718,865,987,703,1207,714,785,931,818,791,814,958,823,1042,1072,748,776,816,830,1069,
  1124,874,1110,852,854,839,850,841,843,876,937,912,904,1038,918,1003,1120,1214,980,1099,1191,
  1076,1176,1032,1212,1113,1196,1209,1186]
def gDepth : List Nat := [
  11,10,10,0,0,10,9,10,9,9,8,9,11,11,12,5,3,6,4,10,7,3,8,9,5,9,5,9,9,9,6,8,7,4,8,5,10,4,2,6,8,
  1,7,3,7,7,6,7,8,8,3,5,10,8,9,11,11,12,6,4,7,5,10,4,8,6,10,8,11,10,8,9,5,7,11,9,8,10,9,9,10,
  11,7,10,10,7,9,8,9,10,9,9,6,7,5,2,4,4,8,6,8,3,4,5,10,1,6,6,5,5,9,9,7,9,10,2,1,9,7,2,3,2,4,8,
  5,2,10,2,2,10,8,3,4,3,5,9,6,3,11,3,1,3,6,8,5,4,7,5,8,4,7,6,9,8,10,7,7,10,7,7,6,8,5,9,10,6,11,
  10,10,8,7,9,5,7,7,9,9,10,6,6,10,5,9,10,9,4,9,11,10,8,11,12,7,8,3,6,10,9,9,8,9,11,9,5,8,6,4,
  10,3,1,2,1,1,1,5,7,6,8,6,9,5,6,2,8,1,7,10,8,8,5,8,6,4,10,10,8,6,9,5,5,7,11,9,6,8,10,10,6,5,6,
  8,7,6,10,6,4,5,6,5,6,7,8,7,7,5,3,10,5,9,4,4,8,11,6,4,5,8,5,5,6,8,7,6,9,7,8,4,7,2,5,6,9,5,7,7,
  7,9,8,6,10,9,8,6,8,9,8]

def code (c : IDart 614) : Nat := 2*c.1.val + (if c.2 then 1 else 0)
def decodeNat (n : Nat) : IDart 614 := (⟨(n/2)%614,Nat.mod_lt _ (by omega)⟩,decide (n%2=1))

theorem code_lt (c : IDart 614) : code c < 1228 := by
  unfold code; split_ifs <;> omega

theorem code_decode {n : Nat} (h : n<1228) : code (decodeNat n) = n := by
  unfold code decodeNat
  by_cases h2 : n%2=1 <;> simp [h2] <;> omega

theorem decode_code (c : IDart 614) : decodeNat (code c) = c := by
  obtain ⟨⟨e,he⟩,b⟩ := c
  cases b <;> simp [code,decodeNat] <;> omega

theorem code_injective : Function.Injective code := by
  intro a b h
  rw [← decode_code a,h,decode_code]

theorem code_flip (c : IDart 614) : code (c.1,!c.2) = Planarization.rev (code c) := by
  obtain ⟨⟨e,he⟩,b⟩ := c
  cases b <;> simp [code,Planarization.rev]

/-- The renumbering of non-terminal vertex codes. -/
def innerV (t : Nat) : Fin 304 := ⟨(if t<3 then t else t-2)%304,Nat.mod_lt _ (by omega)⟩
def vCode (v : Fin 304) : Nat := if v.val<3 then v.val else v.val+2

def slotOfCode (d : Nat) : Fin 12 := ⟨color d%12,Nat.mod_lt _ (by omega)⟩

def gTail (c : IDart 614) : Fin 304 ⊕ Fin 12 :=
  if Planarization.tail (code c)=3 ∨ Planarization.tail (code c)=4 then .inr (slotOfCode (code c))
  else .inl (innerV (Planarization.tail (code c)))
def gNext (c : IDart 614) : IDart 614 := decodeNat (nextDart (code c))
def gPrev (c : IDart 614) : IDart 614 := decodeNat (prevDart (code c))
def gTermCode (s : Fin 12) : Nat :=
  lg (row rotations (if s.val%4<2 then 3 else 4)) (s.val/4 + 3*(s.val%2))
def gTerm (s : Fin 12) : IDart 614 := decodeNat (gTermCode s)
def gFace (c : IDart 614) : Fin 306 := ⟨ng faceOf (code c)%306,Nat.mod_lt _ (by omega)⟩

/-- Terminal facts: each terminal dart is the dart of its colour, the terminal rotations are
the slot successions, and no edge joins two terminals. -/
def TermProps (s : Nat) : Prop :=
  let d := lg (row rotations (if s%4<2 then 3 else 4)) (s/4 + 3*(s%2))
  d<1228 ∧ (Planarization.tail d=3 ∨ Planarization.tail d=4) ∧ color d=s ∧
  nextDart d = lg (row rotations (if (nextSlotNat s)%4<2 then 3 else 4))
    ((nextSlotNat s)/4 + 3*((nextSlotNat s)%2))
where nextSlotNat (s : Nat) : Nat := [4,5,6,7,8,9,10,11,1,0,3,2].getD s 0

instance (s : Nat) : Decidable (TermProps s) := by unfold TermProps; infer_instance

theorem termProps (s : Fin 12) : TermProps s.val := by
  revert s; decide

def GadgetDartProps (d : Nat) : Prop :=
  ((Planarization.tail d=3 ∨ Planarization.tail d=4) →
      color d<12 ∧ gTermCode ⟨color d%12,Nat.mod_lt _ (by omega)⟩ = d) ∧
    ¬ ((Planarization.tail d=3 ∨ Planarization.tail d=4) ∧
      (Planarization.tail (Planarization.rev d)=3 ∨ Planarization.tail (Planarization.rev d)=4))

instance (d : Nat) : Decidable (GadgetDartProps d) := by unfold GadgetDartProps; infer_instance

def gadgetDartCheck (d : Nat) : Bool := decide (GadgetDartProps d)

theorem gadgetChunk0 : checkRange 0 307 gadgetDartCheck = true := by decide
theorem gadgetChunk1 : checkRange 307 307 gadgetDartCheck = true := by decide
theorem gadgetChunk2 : checkRange 614 307 gadgetDartCheck = true := by decide
theorem gadgetChunk3 : checkRange 921 307 gadgetDartCheck = true := by decide

theorem gadgetDartProps (d : Nat) (hd : d<1228) : GadgetDartProps d := by
  have h : gadgetDartCheck d = true := by
    by_cases h1 : d<307
    · exact checkRange_sound gadgetChunk0 (by omega) (by omega)
    by_cases h2 : d<614
    · exact checkRange_sound gadgetChunk1 (by omega) (by omega)
    by_cases h3 : d<921
    · exact checkRange_sound gadgetChunk2 (by omega) (by omega)
    · exact checkRange_sound gadgetChunk3 (by omega) (by omega)
  exact of_decide_eq_true h

def ParentProps2 (v : Nat) : Prop :=
  let c := lg gParent v
  c<1228 ∧ Planarization.tail c = vCode' v ∧
    (Planarization.tail (Planarization.rev c)=3 ∨ Planarization.tail (Planarization.rev c)=4 ∨
      lg gDepth (Planarization.tail (Planarization.rev c)) < lg gDepth (vCode' v))
where vCode' (v : Nat) : Nat := if v<3 then v else v+2

instance (v : Nat) : Decidable (ParentProps2 v) := by unfold ParentProps2; infer_instance

theorem parentProps2Check : checkRange 0 304 (fun v => decide (ParentProps2 v)) = true := by
  decide

theorem parentProps2 (v : Nat) (hv : v<304) : ParentProps2 v :=
  of_decide_eq_true (checkRange_sound parentProps2Check (by omega) (by omega))

theorem dp (c : IDart 614) : DartProps (code c) := dartProps _ (code_lt c)

theorem innerV_vCode (v : Fin 304) : innerV (vCode v) = v := by
  apply Fin.ext; unfold innerV vCode; split_ifs <;> simp_all; omega

theorem tail_of_gTail_inl {c : IDart 614} {v : Fin 304} (h : gTail c = .inl v) :
    Planarization.tail (code c) = vCode v ∧ ¬ (Planarization.tail (code c)=3 ∨
      Planarization.tail (code c)=4) := by
  have hb := (dp c).1
  unfold gTail at h
  split_ifs at h with h1
  simp only [Sum.inl.injEq] at h
  subst h
  refine ⟨?_,h1⟩
  unfold innerV vCode
  simp only
  split_ifs <;> omega

theorem gTail_inl_iff (c c' : IDart 614) (v : Fin 304) (h : gTail c = .inl v) :
    gTail c' = .inl v ↔ Planarization.tail (code c') = Planarization.tail (code c) := by
  obtain ⟨h1,h2⟩ := tail_of_gTail_inl h
  constructor
  · intro h'
    rw [(tail_of_gTail_inl h').1,h1]
  · intro he
    unfold gTail
    rw [he,ite_eq_right h2,h1,innerV_vCode]

theorem gNext_code (c : IDart 614) : code (gNext c) = nextDart (code c) :=
  code_decode (dp c).2.2.1

theorem gPrev_code (c : IDart 614) : code (gPrev c) = prevDart (code c) :=
  code_decode (dp c).2.2.2.1

theorem gTerm_code (s : Fin 12) : code (gTerm s) = gTermCode s :=
  code_decode (termProps s).1

theorem gTermCode_next (s : Fin 12) : nextDart (gTermCode s) = gTermCode (nextSlot s) := by
  revert s; decide

theorem gTail_term (s : Fin 12) : gTail (gTerm s) = .inr s := by
  obtain ⟨_,h2,h3,_⟩ := termProps s
  have h2' : Planarization.tail (gTermCode s) = 3 ∨ Planarization.tail (gTermCode s) = 4 := h2
  have h3' : color (gTermCode s) = s.val := h3
  unfold gTail
  rw [gTerm_code,ite_eq_left h2']
  congr 1
  apply Fin.ext
  change color (gTermCode s) % 12 = s.val
  rw [h3']
  exact Nat.mod_eq_of_lt s.isLt

theorem term_of_tail (c : IDart 614) (s : Fin 12) (h : gTail c = .inr s) : c = gTerm s := by
  unfold gTail at h
  split_ifs at h with h1
  simp only [Sum.inr.injEq] at h
  subst h
  obtain ⟨hc,he⟩ := (gadgetDartProps (code c) (code_lt c)).1 h1
  change gTermCode (slotOfCode (code c)) = code c at he
  apply code_injective
  rw [gTerm_code,he]

theorem gTail_rev (c : IDart 614) : gTail (c.1,!c.2) ≠ gTail c := by
  have hne := (dp c).2.2.2.2.2.2.2.2.1
  have hpq := (gadgetDartProps (code c) (code_lt c)).2
  have hv := (dp c).1
  have hv' := (dp (c.1,!c.2)).1
  rw [code_flip] at hv'
  unfold gTail
  rw [code_flip]
  split_ifs with h1 h2 h2
  · exact (hpq ⟨h2,h1⟩).elim
  · simp
  · simp
  · simp only [ne_eq,Sum.inl.injEq,innerV,Fin.ext_iff]
    intro h
    apply hne
    split_ifs at h <;> omega

theorem gNext_tail (c : IDart 614) (v : Fin 304) (h : gTail c = .inl v) :
    gTail (gNext c) = .inl v := by
  rw [gTail_inl_iff c _ v h,gNext_code]
  exact (dp c).2.2.2.2.2.2.2.1

theorem gPrev_tail (c : IDart 614) (v : Fin 304) (h : gTail c = .inl v) :
    gTail (gPrev c) = .inl v := by
  rw [gTail_inl_iff c _ v h,gPrev_code]
  have h1 := (dp (gPrev c)).2.2.2.2.2.2.2.1
  rw [← gNext_code,gPrev_code] at h1
  rw [← h1]
  congr 1
  rw [gNext_code,gPrev_code]
  exact (dp c).2.2.2.2.1

theorem gNext_prev (c : IDart 614) : gNext (gPrev c) = c := by
  apply code_injective
  rw [gNext_code,gPrev_code]; exact (dp c).2.2.2.2.1

theorem gPrev_next (c : IDart 614) : gPrev (gNext c) = c := by
  apply code_injective
  rw [gPrev_code,gNext_code]; exact (dp c).2.2.2.2.2.1

/-- The certificate dart of an inner dart. -/
def toD (c : IDart 614) : Planarization.D := ⟨code c,code_lt c⟩
def ofD (d : Planarization.D) : IDart 614 := decodeNat d.val

theorem ofD_toD (c : IDart 614) : ofD (toD c) = c := decode_code c
theorem toD_ofD (d : Planarization.D) : toD (ofD d) = d := Fin.ext (code_decode d.isLt)

theorem toD_next (c : IDart 614) : toD (gNext c) = concreteRibbon.next (toD c) :=
  Fin.ext (gNext_code c)

theorem gNext_ne (c : IDart 614) : gNext c ≠ c := by
  intro h
  apply concreteRibbon.next_ne (toD c)
  rw [← toD_next,h]

theorem iterate_toD (c : IDart 614) (i : Nat) :
    toD (gNext^[i] c) = (⇑concreteRibbon.next)^[i] (toD c) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,toD_next]

/-- Iterating the successor from the first coordinate reaches every coordinate. -/
theorem coords_iterate {D U : Type} {p : Perm D} {u : D → U} {x : U}
    (C : CycleCoordinates p u x) (i : Fin (C.n+2)) : C.pos i = (⇑p)^[i.val] (C.pos 0) := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',← ih (by omega),C.succ]
    congr 1
    exact Fin.ext (by rw [Fin.val_add,Fin.val_one]; exact (Nat.mod_eq_of_lt (by omega)).symm)

theorem gVertex_reach (v : Fin 304) : ∃ b, gTail b = .inl v ∧
    ∀ c, gTail c = .inl v → ∃ i, gNext^[i] b = c := by
  have hp := parentProps2 v.val v.isLt
  obtain ⟨hc,ht,-⟩ := hp
  let c0 := decodeNat (lg gParent v.val)
  have hc0 : Planarization.tail (code c0) = vCode v := by
    rw [code_decode hc]; exact ht
  have hnt : ¬ (Planarization.tail (code c0)=3 ∨ Planarization.tail (code c0)=4) := by
    rw [hc0]; unfold vCode; split_ifs <;> omega
  have hg0 : gTail c0 = .inl v := by
    unfold gTail; rw [ite_eq_right hnt,hc0,innerV_vCode]
  let C := concreteRibbon.vertex_cycle (concreteRibbon.vertex (toD c0))
  refine ⟨ofD (C.pos 0),?_,?_⟩
  · have h0 := (C.cover (C.pos 0)).2 ⟨0,rfl⟩
    rw [gTail_inl_iff c0 _ v hg0]
    have h1 := congrArg Fin.val h0
    change Planarization.tail (C.pos 0).val = Planarization.tail (code c0) at h1
    change Planarization.tail (code (decodeNat (C.pos 0).val)) = _
    rw [code_decode (C.pos 0).isLt]
    exact h1
  · intro c hcv
    have hv : concreteRibbon.vertex (toD c) = concreteRibbon.vertex (toD c0) := by
      apply Fin.ext
      exact (gTail_inl_iff c0 c v hg0).1 hcv
    obtain ⟨i,hi⟩ := (C.cover (toD c)).1 hv
    refine ⟨i.val,?_⟩
    apply code_injective
    have h1 := iterate_toD (ofD (C.pos 0)) i.val
    rw [toD_ofD,← coords_iterate C i,hi] at h1
    exact congrArg Fin.val h1

/-- The inner face successor is the certificate face successor. -/
theorem phi_toD (c : IDart 614) :
    toD (innerFaceNext gTail gNext gTerm c) = concreteRibbon.next (concreteRibbon.rev (toD c)) := by
  apply Fin.ext
  change code (innerFaceNext gTail gNext gTerm c) = nextDart (Planarization.rev (code c))
  unfold innerFaceNext
  rcases h : gTail (c.1,!c.2) with v|s
  · simp only
    rw [gNext_code,code_flip]
  · simp only
    have ht := term_of_tail _ s h
    rw [← code_flip,ht,gTerm_code,gTerm_code]
    exact (gTermCode_next s).symm

theorem phi_iterate (c : IDart 614) (i : Nat) :
    toD ((innerFaceNext gTail gNext gTerm)^[i] c) =
      (⇑(concreteRibbon.rev.trans concreteRibbon.next))^[i] (toD c) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih,phi_toD]; rfl

theorem gFace_toD (c : IDart 614) : gFace c = concreteRibbon.face (toD c) := by
  apply Fin.ext
  change ng faceOf (code c) % 306 = ng faceOf (code c)
  exact Nat.mod_eq_of_lt (dp c).2.2.2.2.2.2.2.2.2.1

theorem gFace_step (c : IDart 614) : gFace (innerFaceNext gTail gNext gTerm c) = gFace c := by
  rw [gFace_toD,gFace_toD,phi_toD]
  exact concreteRibbon.face_next_rev _

theorem gFace_reach (f : Fin 306) : ∃ b, gFace b = f ∧
    ∀ c, gFace c = f → ∃ i, (innerFaceNext gTail gNext gTerm)^[i] b = c := by
  let C := concreteRibbon.face_cycle f
  refine ⟨ofD (C.pos 0),?_,?_⟩
  · rw [gFace_toD,toD_ofD]; exact (C.cover _).2 ⟨0,rfl⟩
  · intro c hc
    rw [gFace_toD] at hc
    obtain ⟨i,hi⟩ := (C.cover (toD c)).1 hc
    refine ⟨i.val,?_⟩
    apply code_injective
    have h1 := phi_iterate (ofD (C.pos 0)) i.val
    rw [toD_ofD,← coords_iterate C i,hi] at h1
    exact congrArg Fin.val h1

theorem gConnect : ∃ depth : Fin 304 → Nat, ∀ v, ∃ c, gTail c = .inl v ∧
    ∀ w, gTail (c.1,!c.2) = .inl w → depth w < depth v := by
  refine ⟨fun v => lg gDepth (vCode v),fun v => ?_⟩
  obtain ⟨hc,ht,hstep⟩ := parentProps2 v.val v.isLt
  let c := decodeNat (lg gParent v.val)
  have hcode : code c = lg gParent v.val := code_decode hc
  have hnt : ¬ (Planarization.tail (code c)=3 ∨ Planarization.tail (code c)=4) := by
    rw [hcode,ht]; unfold ParentProps2.vCode'; split_ifs <;> omega
  refine ⟨c,?_,?_⟩
  · unfold gTail; rw [ite_eq_right hnt,hcode,ht]
    congr 1
    apply Fin.ext; unfold innerV ParentProps2.vCode'; split_ifs <;> simp_all; omega
  · intro w hw
    obtain ⟨h1,h2⟩ := tail_of_gTail_inl hw
    rw [code_flip,hcode] at h1 h2
    rcases hstep with h|h|h
    · exact (h2 (.inl h)).elim
    · exact (h2 (.inr h)).elim
    · rw [h1] at h
      change lg gDepth (vCode w) < lg gDepth (vCode v)
      convert h using 2
      unfold vCode ParentProps2.vCode'; rfl

/-- The planarized genus-two gadget as inner rotation data. -/
def gadgetData : InnerData 614 304 306 where
  itail := gTail
  inext := gNext
  iprev := gPrev
  term := gTerm
  iface := gFace
  term_tail := gTail_term
  tail_term := term_of_tail
  rev_tail := gTail_rev
  next_tail := gNext_tail
  prev_tail := gPrev_tail
  next_prev c _ _ := gNext_prev c
  prev_next c _ _ := gPrev_next c
  next_ne c _ _ := gNext_ne c
  vertex_reach := gVertex_reach
  face_step := gFace_step
  face_reach := gFace_reach
  connect := gConnect

end HananiTutteGenusThree.Upper
