module

public import TopComb.Evasive.FourFifths.SatChecker
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
open TopComb.Evasive.FourFifths.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Base := Fin 544 → Bool
abbrev Term := Nat × Nat
abbrev Equation := List (Fin 544 × Int)

def pos (i : Nat) : Nat := 2*i+1
def neg (i : Nat) : Nat := 2*i

def bitVal (a : Nat → Bool) (l : Nat) : Bool := a (litAtom l) == litPol l

theorem bitVal_true (a : Nat → Bool) (l : Nat) : bitVal a l = true ↔ LitSat a l := by
  simp [bitVal, LitSat]

theorem bitVal_neg (a : Nat → Bool) (l : Nat) : bitVal a (litNeg l) = !(bitVal a l) := by
  unfold bitVal
  rw [litAtom_neg,litPol_neg]
  cases a (litAtom l) <;> cases litPol l <;> rfl

@[simp] theorem atom_pos (i : Nat) : litAtom (pos i) = i := by
  unfold litAtom pos
  omega

@[simp] theorem atom_neg (i : Nat) : litAtom (neg i) = i := by
  unfold litAtom neg
  omega

@[simp] theorem pol_pos (i : Nat) : litPol (pos i) = true := by
  unfold litPol pos
  have h : (2*i+1)%2=1 := by omega
  simp [h]

@[simp] theorem pol_neg (i : Nat) : litPol (neg i) = false := by
  unfold litPol neg
  have h : (2*i)%2=0 := by omega
  simp [h]

def baseAssign (w : Base) (i : Nat) : Bool :=
  if h : i < 544 then w ⟨i,h⟩ else false

def baseLit (w : Base) (l : Nat) : Bool := bitVal (baseAssign w) l

@[simp] theorem base_pos (w : Base) (i : Fin 544) : baseLit w (pos i.val) = w i := by
  simp [baseLit,bitVal,baseAssign,i.isLt]

@[simp] theorem base_neg (w : Base) (i : Fin 544) : baseLit w (neg i.val) = !(w i) := by
  simp [baseLit,bitVal,baseAssign,i.isLt]

def weightSum (w : Base) : List Term → Nat
  | [] => 0
  | (l,k)::xs => (if baseLit w l then k else 0) + weightSum w xs

theorem weightSum_eq_map (w : Base) (ts : List Term) :
    weightSum w ts = (ts.map fun t => if baseLit w t.1 then t.2 else 0).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rcases t; simp [weightSum,ih]

theorem weightSum_perm (w : Base) {ts us : List Term} (h : ts.Perm us) :
    weightSum w ts = weightSum w us := by
  rw [weightSum_eq_map,weightSum_eq_map]
  exact (h.map _).sum_eq

def reachMask : List Term → Nat
  | [] => 1
  | (_,k)::xs => reachMask xs ||| (reachMask xs <<< k)

theorem reach_sum (w : Base) (ts : List Term) :
    (reachMask ts).testBit (weightSum w ts) = true := by
  induction ts with
  | nil => simp [reachMask,weightSum]
  | cons t ts ih =>
    rcases t with ⟨l,k⟩
    cases h : baseLit w l with
    | false =>
      simp [reachMask,weightSum,h,Nat.testBit_or,ih]
    | true =>
      have hk : k + weightSum w ts ≥ k := by omega
      have he : k+weightSum w ts-k=weightSum w ts := by omega
      simp [reachMask,weightSum,h,Nat.testBit_or,Nat.testBit_shiftLeft,hk,he,ih]

def normalizeTerms (ones zeros : List (Fin 544)) : Equation → List Term
  | [] => []
  | (i,c)::E =>
    if i ∈ ones ∨ i ∈ zeros then normalizeTerms ones zeros E
    else if 0 ≤ c then (pos i.val,c.toNat)::normalizeTerms ones zeros E
    else (neg i.val,(-c).toNat)::normalizeTerms ones zeros E

def normalizeTarget (ones zeros : List (Fin 544)) : Equation → Int
  | [] => 0
  | (i,c)::E =>
    (if i ∈ ones then -c else if i ∈ zeros then 0 else if 0 ≤ c then 0 else -c)
      + normalizeTarget ones zeros E

def eqValue (w : Base) (E : Equation) : Int :=
  (E.map fun (i,c) => c*(if w i then 1 else 0)).sum

theorem norm_identity (w : Base) (ones zeros : List (Fin 544))
    (ho : ∀ i ∈ ones, w i = true) (hz : ∀ i ∈ zeros, w i = false) (E : Equation) :
    (weightSum w (normalizeTerms ones zeros E) : Int) =
      eqValue w E + normalizeTarget ones zeros E := by
  induction E with
  | nil => rfl
  | cons t E ih =>
    rcases t with ⟨i,c⟩
    by_cases h1 : i ∈ ones
    · have hw := ho i h1
      simp [normalizeTerms,normalizeTarget,eqValue,h1,hw,ih]
      ring
    · by_cases h0 : i ∈ zeros
      · have hw := hz i h0
        simp [normalizeTerms,normalizeTarget,eqValue,h1,h0,hw,ih]
      · by_cases hc : 0≤c
        · cases hw : w i <;>
            simp [normalizeTerms,normalizeTarget,eqValue,h1,h0,hc,weightSum,hw,ih,
              Int.toNat_of_nonneg hc]
          ring
        · have hc' : 0≤ -c := by omega
          cases hw : w i <;>
            simp [normalizeTerms,normalizeTarget,eqValue,h1,h0,hc,weightSum,hw,ih,
              Int.toNat_of_nonneg hc']
          all_goals ring

structure EqData where
  terms : List Term
  target : Int
deriving Inhabited, DecidableEq

def normalizedOK (ones zeros : List (Fin 544)) (E : Equation) (d : EqData) : Prop :=
  d.terms.Perm (normalizeTerms ones zeros E) ∧ d.target = normalizeTarget ones zeros E

theorem normalized_sound (w : Base) (ones zeros : List (Fin 544))
    (ho : ∀ i ∈ ones, w i = true) (hz : ∀ i ∈ zeros, w i = false) (E : Equation) (d : EqData)
    (h : normalizedOK ones zeros E d) (he : eqValue w E = 0) :
    (weightSum w d.terms : Int) = d.target := by
  rw [weightSum_perm w h.1,norm_identity w ones zeros ho hz E,he,zero_add,h.2]

inductive Ref where
  | fixed (b : Bool)
  | var (a : Nat)
deriving Inhabited, DecidableEq

structure Node where
  eqid : Nat
  idx : Nat
  target : Int
  low : Ref
  high : Ref
deriving Inhabited, DecidableEq

def evalRef (a : Nat → Bool) : Ref → Bool
  | .fixed b => b
  | .var i => a i

def augmented (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node) (i : Nat) : Bool :=
  if h : i<544 then w ⟨i,h⟩ else
    let u := nodes (i-544)
    decide ((weightSum w ((eqs u.eqid).terms.drop u.idx) : Int) = u.target)

theorem augmented_base (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (i : Nat) (hi : i<544) :
    augmented w eqs nodes i = baseAssign w i := by
  simp [augmented,baseAssign,hi]

theorem augmented_aux (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (k : Nat) :
    augmented w eqs nodes (544+k) =
      decide ((weightSum w ((eqs (nodes k).eqid).terms.drop (nodes k).idx) : Int)
        = (nodes k).target) := by
  simp [augmented, show ¬544+k<544 by omega]

def refOK (eqs : Nat → EqData) (nodes : Nat → Node) (e i : Nat) (t : Int) : Ref → Prop
  | .fixed false => t<0 ∨ (reachMask ((eqs e).terms.drop i)).testBit t.toNat = false
  | .fixed true => (eqs e).terms.drop i = [] ∧ t=0
  | .var a => 544≤a ∧ (nodes (a-544)).eqid=e ∧ (nodes (a-544)).idx=i ∧
      (nodes (a-544)).target=t

instance (eqs : Nat → EqData) (nodes : Nat → Node) (e i : Nat) (t : Int) (r : Ref) :
    Decidable (refOK eqs nodes e i t r) := by
  cases r with
  | fixed b => cases b <;> unfold refOK <;> infer_instance
  | var a => unfold refOK; infer_instance

theorem ref_correct (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (e i : Nat) (t : Int) (r : Ref) (h : refOK eqs nodes e i t r) :
    evalRef (augmented w eqs nodes) r =
      decide ((weightSum w ((eqs e).terms.drop i) : Int) = t) := by
  cases r with
  | fixed b =>
    cases b with
    | false =>
      change false = decide ((weightSum w ((eqs e).terms.drop i) : Int) = t)
      symm
      apply decide_eq_false
      intro he
      rcases h with hneg|hbit
      · omega
      · have ht : t.toNat = weightSum w ((eqs e).terms.drop i) := by omega
        rw [ht, reach_sum] at hbit
        contradiction
    | true =>
      obtain ⟨h1,h2⟩ := h
      simp [evalRef,h1,h2,weightSum]
  | var a =>
    obtain ⟨ha,h1,h2,h3⟩ := h
    simp [evalRef,augmented,show ¬a<544 by omega,h1,h2,h3]

def nodeTerm (eqs : Nat → EqData) (u : Node) : Term :=
  ((eqs u.eqid).terms)[u.idx]!

def nodeOK (eqs : Nat → EqData) (nodes : Nat → Node) (k : Nat) : Prop :=
  let u := nodes k
  let t := nodeTerm eqs u
  u.idx < (eqs u.eqid).terms.length ∧ litAtom t.1<544 ∧
    refOK eqs nodes u.eqid (u.idx+1) u.target u.low ∧
    refOK eqs nodes u.eqid (u.idx+1) (u.target - t.2) u.high

instance (eqs : Nat → EqData) (nodes : Nat → Node) (k : Nat) :
    Decidable (nodeOK eqs nodes k) := by unfold nodeOK; infer_instance

theorem node_correct (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (k : Nat) (h : nodeOK eqs nodes k) :
    augmented w eqs nodes (544+k) =
      if bitVal (augmented w eqs nodes) (nodeTerm eqs (nodes k)).1
      then evalRef (augmented w eqs nodes) (nodes k).high
      else evalRef (augmented w eqs nodes) (nodes k).low := by
  obtain ⟨hi,hl,hlo,hhi⟩ := h
  rw [augmented_aux,ref_correct _ _ _ _ _ _ _ hhi,ref_correct _ _ _ _ _ _ _ hlo]
  have he : bitVal (augmented w eqs nodes) (nodeTerm eqs (nodes k)).1 =
      baseLit w (nodeTerm eqs (nodes k)).1 := by
    unfold bitVal baseLit bitVal
    rw [augmented_base _ _ _ _ hl]
  rw [he]
  have hd := List.drop_eq_getElem_cons hi
  have ht : ((eqs (nodes k).eqid).terms)[(nodes k).idx] =
      nodeTerm eqs (nodes k) := by
    simp [nodeTerm,hi]
  rw [ht] at hd
  rw [hd]
  cases he' : baseLit w (nodeTerm eqs (nodes k)).1
  · simp [weightSum,he']
  · simp [weightSum,he']; omega

theorem clause_any (a : Nat → Bool) (c : List Nat) :
    ClauseSat a c ↔ c.any (bitVal a) = true := by
  simp [ClauseSat,List.any_eq_true,bitVal_true]

def refClause (u v : Nat) (r : Ref) (b : Bool) : Option (List Nat) :=
  match r with
  | .fixed x => if x=b then none else some [u,v]
  | .var i => some [u,v,if b then pos i else neg i]

theorem refClause_sound (a : Nat → Bool) (u v : Nat) (r : Ref) (b : Bool)
    (hs : (bitVal a u || bitVal a v || (evalRef a r == b)) = true)
    (c : List Nat) (hc : refClause u v r b = some c) : ClauseSat a c := by
  rw [clause_any]
  cases r with
  | fixed x =>
    cases x <;> cases b <;> simp [refClause] at hc ⊢
    all_goals subst c
    all_goals simpa [evalRef] using hs
  | var i =>
    cases b <;> simp [refClause] at hc
    all_goals subst c
    all_goals simpa [evalRef,bitVal,Bool.or_assoc] using hs

def nodeClause (eqs : Nat → EqData) (nodes : Nat → Node) (k kind : Nat) :
    Option (List Nat) :=
  let u := nodes k
  let x := (nodeTerm eqs u).1
  let z := pos (544+k)
  match kind with
  | 0 => refClause (litNeg x) (litNeg z) u.high true
  | 1 => refClause (litNeg x) z u.high false
  | 2 => refClause x (litNeg z) u.low true
  | 3 => refClause x z u.low false
  | _ => none

theorem nodeClause_sound (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (k kind : Nat) (h : nodeOK eqs nodes k) (hk : kind<4)
    (c : List Nat) (hc : nodeClause eqs nodes k kind = some c) :
    ClauseSat (augmented w eqs nodes) c := by
  let a := augmented w eqs nodes
  let x := (nodeTerm eqs (nodes k)).1
  let z := pos (544+k)
  have hz : bitVal a z =
      (if bitVal a x then evalRef a (nodes k).high else evalRef a (nodes k).low) := by
    simpa [a,x,z,bitVal] using node_correct w eqs nodes k h
  interval_cases kind
  · apply refClause_sound a (litNeg x) (litNeg z) (nodes k).high true _ c hc
    rw [bitVal_neg,bitVal_neg,hz]
    cases hx : bitVal a x <;> cases hh : evalRef a (nodes k).high <;> simp
  · apply refClause_sound a (litNeg x) z (nodes k).high false _ c hc
    rw [bitVal_neg,hz]
    cases hx : bitVal a x <;> cases hh : evalRef a (nodes k).high <;> simp
  · apply refClause_sound a x (litNeg z) (nodes k).low true _ c hc
    rw [bitVal_neg,hz]
    cases hx : bitVal a x <;> cases hh : evalRef a (nodes k).low <;> simp
  · apply refClause_sound a x z (nodes k).low false _ c hc
    rw [hz]
    cases hx : bitVal a x <;> cases hh : evalRef a (nodes k).low <;> simp

def rootOK (eqs : Nat → EqData) (nodes : Nat → Node) (e root : Nat) : Prop :=
  544 ≤ root ∧ (nodes (root-544)).eqid=e ∧ (nodes (root-544)).idx=0 ∧
    (nodes (root-544)).target=(eqs e).target

instance (eqs : Nat → EqData) (nodes : Nat → Node) (e r : Nat) :
    Decidable (rootOK eqs nodes e r) := by unfold rootOK; infer_instance

theorem root_sound (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (e r : Nat) (h : rootOK eqs nodes e r)
    (he : (weightSum w (eqs e).terms : Int)=(eqs e).target) :
    augmented w eqs nodes r = true := by
  obtain ⟨hr,h1,h2,h3⟩ := h
  simp [augmented,show ¬r<544 by omega,h1,h2,h3,he]

abbrev Arc := Fin 544 × Fin 544
abbrev HClause := List (Fin 544) × List (Fin 544)

def positiveUnit (i : Fin 544) : List Nat := [pos i.val]
def negativeUnit (i : Fin 544) : List Nat := [neg i.val]
def arcClause (a : Arc) : List Nat := [neg a.1.val,pos a.2.val]
def homClause (c : HClause) : List Nat :=
  c.1.map (pos ∘ Fin.val) ++ c.2.map (neg ∘ Fin.val)

theorem pos_lit (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (i : Fin 544) (h : w i = true) :
    LitSat (augmented w eqs nodes) (pos i.val) := by
  simp [LitSat, augmented, i.isLt,h]

theorem neg_lit (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (i : Fin 544) (h : w i = false) :
    LitSat (augmented w eqs nodes) (neg i.val) := by
  simp [LitSat, augmented, i.isLt,h]

theorem positiveUnit_sound (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (i : Fin 544) (h : w i = true) :
    ClauseSat (augmented w eqs nodes) (positiveUnit i) :=
  ⟨pos i.val, by simp [positiveUnit], pos_lit w eqs nodes i h⟩

theorem negativeUnit_sound (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (i : Fin 544) (h : w i = false) :
    ClauseSat (augmented w eqs nodes) (negativeUnit i) :=
  ⟨neg i.val, by simp [negativeUnit], neg_lit w eqs nodes i h⟩

theorem arcClause_sound (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (a : Arc) (h : w a.1 = true → w a.2 = true) :
    ClauseSat (augmented w eqs nodes) (arcClause a) := by
  cases h1 : w a.1 with
  | false => exact ⟨neg a.1.val,by simp [arcClause],neg_lit w eqs nodes a.1 h1⟩
  | true => exact ⟨pos a.2.val,by simp [arcClause],pos_lit w eqs nodes a.2 (h h1)⟩

theorem homClause_sound (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (a : HClause) (h : (∃ i ∈ a.1, w i=true) ∨ ∃ i ∈ a.2, w i=false) :
    ClauseSat (augmented w eqs nodes) (homClause a) := by
  rcases h with ⟨i,hi,hw⟩|⟨i,hi,hw⟩
  · exact ⟨pos i.val,List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩),
      pos_lit w eqs nodes i hw⟩
  · exact ⟨neg i.val,List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩),
      neg_lit w eqs nodes i hw⟩

def prefixFormula (ones zeros : List (Fin 544)) (arcs : List Arc) (clauses : List HClause) :
    List (List Nat) :=
  ones.map positiveUnit ++ zeros.map negativeUnit ++ arcs.map arcClause ++ clauses.map homClause

theorem prefixFormula_sound (w : Base) (eqs : Nat → EqData) (nodes : Nat → Node)
    (ones zeros : List (Fin 544)) (arcs : List Arc) (clauses : List HClause)
    (ho : ∀ i∈ones,w i=true) (hz : ∀ i∈zeros,w i=false)
    (ha : ∀ a∈arcs,w a.1=true→w a.2=true)
    (hc : ∀ c∈clauses,(∃ i∈c.1,w i=true) ∨ ∃ i∈c.2,w i=false)
    (c : List Nat) (hm : c∈prefixFormula ones zeros arcs clauses) :
    ClauseSat (augmented w eqs nodes) c := by
  simp only [prefixFormula,List.mem_append,List.mem_map] at hm
  rcases hm with (((⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)
  · exact positiveUnit_sound w eqs nodes i (ho i hi)
  · exact negativeUnit_sound w eqs nodes i (hz i hi)
  · exact arcClause_sound w eqs nodes i (ha i hi)
  · exact homClause_sound w eqs nodes i (hc i hi)

def originClause (prefSize nodeCount rootCount : Nat) (pref : Nat → Option (List Nat))
    (eqs : Nat → EqData) (nodes : Nat → Node) (roots codes : Nat → Nat)
    (i : Nat) : Option (List Nat) :=
  if i<prefSize then pref i else
    let code := codes (i-prefSize)
    if code<4*nodeCount then nodeClause eqs nodes (code/4) (code%4)
    else if code-4*nodeCount<rootCount then some [pos (roots (code-4*nodeCount))]
    else none

theorem originClause_sound (w : Base) (eqs : Nat→EqData) (nodes : Nat→Node)
    (prefSize nodeCount rootCount : Nat) (pref : Nat→Option (List Nat))
    (roots codes : Nat→Nat)
    (hp : ∀ i<prefSize,∀ c,pref i=some c→ClauseSat (augmented w eqs nodes) c)
    (hn : ∀ k<nodeCount,nodeOK eqs nodes k)
    (hr : ∀ k<rootCount,augmented w eqs nodes (roots k)=true)
    (i : Nat) (c : List Nat) (hc : originClause prefSize nodeCount rootCount
      pref eqs nodes roots codes i=some c) :
    ClauseSat (augmented w eqs nodes) c := by
  unfold originClause at hc
  split at hc
  · exact hp _ (by assumption) _ hc
  · dsimp only at hc
    split at hc
    · rename_i h
      have h1 : codes (i-prefSize)/4<nodeCount := by omega
      exact nodeClause_sound w eqs nodes _ _ (hn _ h1) (by omega) _ hc
    · split at hc
      · rename_i h
        have hv := hr _ h
        injection hc with he
        rw [← he]
        exact ⟨pos (roots (codes (i-prefSize)-4*nodeCount)),by simp,by simp [LitSat,hv]⟩
      · contradiction

end TopComb.Evasive.FourFifths.BDDSemantics
