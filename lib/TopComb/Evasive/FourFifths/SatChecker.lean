module

public import Std
public import Std.Sat.CNF.Sat

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate

def litPol (l : Nat) : Bool := l % 2 == 1
def litAtom (l : Nat) : Nat := l / 2
def litNeg (l : Nat) : Nat := if litPol l then l-1 else l+1
def LitSat (a : Nat→Bool) (l : Nat) : Prop := a (litAtom l) = litPol l
def ClauseSat (a : Nat→Bool) (c : List Nat) : Prop := ∃ l∈c, LitSat a l

theorem litAtom_neg (l : Nat) : litAtom (litNeg l)=litAtom l := by
  unfold litAtom litNeg litPol
  split <;> rename_i h
  · have hh : l%2=1 := beq_iff_eq.mp h
    omega
  · have hh : l%2≠1 := by intro he; apply h; simp [he]
    omega

theorem litPol_neg (l : Nat) : litPol (litNeg l)= !(litPol l) := by
  unfold litNeg litPol
  split <;> rename_i h
  · have hh : l%2=1 := beq_iff_eq.mp h
    have h0 : (l-1)%2=0 := by omega
    simp [hh,h0]
  · have hh : l%2≠1 := by intro he; apply h; simp [he]
    have h0 : l%2=0 := by omega
    have h1 : (l+1)%2=1 := by omega
    simp [h0,h1]

theorem sat_neg_iff (a : Nat→Bool) (l : Nat) : LitSat a (litNeg l) ↔ ¬ LitSat a l := by
  unfold LitSat
  rw [litAtom_neg,litPol_neg]
  cases a (litAtom l) <;> cases litPol l <;> simp

def agrees (a : Nat→Bool) (m : Nat) : Prop := ∀ l, m.testBit l=true → LitSat a l

theorem agrees_or (a : Nat→Bool) (m l : Nat) (h : agrees a m) (hl : LitSat a l) :
    agrees a (m ||| (1 <<< l)) := by
  intro j hj
  rw [Nat.testBit_or,Bool.or_eq_true] at hj
  rcases hj with hj|hj
  · exact h j hj
  · rw [show (1 <<< l)=2^l by simp [Nat.shiftLeft_eq]] at hj
    have he : l=j := by simpa [Nat.testBit_two_pow] using hj
    simpa [← he] using hl

def falseMask : List Nat → Nat
| [] => 0
| l::ls => falseMask ls ||| (1 <<< litNeg l)

theorem agrees_falseMask (a : Nat→Bool) (c : List Nat) (hc : ¬ ClauseSat a c) :
    agrees a (falseMask c) := by
  induction c with
  | nil =>
    intro l h
    simp [falseMask] at h
  | cons l ls ih =>
    have hn : ¬ LitSat a l := by intro h; exact hc ⟨l,by simp,h⟩
    have ht : ¬ ClauseSat a ls := by
      rintro ⟨x,hx,hs⟩
      exact hc ⟨x,by simp [hx],hs⟩
    exact agrees_or a _ _ (ih ht) ((sat_neg_iff a l).mpr hn)

def live (m : Nat) (c : List Nat) : List Nat :=
  c.filter fun l => !(m.testBit (litNeg l))

theorem live_sat (a : Nat→Bool) (m : Nat) (c : List Nat)
    (hm : agrees a m) (hc : ClauseSat a c) : ClauseSat a (live m c) := by
  rcases hc with ⟨l,hl,hs⟩
  refine ⟨l,?_,hs⟩
  rw [live,List.mem_filter]
  refine ⟨hl,?_⟩
  cases h : m.testBit (litNeg l)
  · rfl
  · exfalso
    exact ((sat_neg_iff a l).mp (hm _ h)) hs

def runRup (db : Nat→List Nat) (m : Nat) : List Nat → Bool
| [] => false
| h::hs =>
  match live m (db h) with
  | [] => true
  | l::[] => runRup db (m ||| (1 <<< l)) hs
  | _ => false

theorem runRup_sound (db : Nat→List Nat) (a : Nat→Bool) (hs : List Nat) :
    ∀ m, agrees a m → (∀ h∈hs, ClauseSat a (db h)) → runRup db m hs=true → False := by
  induction hs with
  | nil => intro m hm ha hr; simp [runRup] at hr
  | cons h hs ih =>
    intro m hm ha hr
    have hc := live_sat a m (db h) hm (ha h (by simp))
    simp only [runRup] at hr
    split at hr
    · next he =>
      rw [he] at hc
      simp [ClauseSat] at hc
    · next l he =>
      rw [he] at hc
      rcases hc with ⟨j,hj,hjs⟩
      have hjl : j=l := by simpa using hj
      subst j
      exact ih _ (agrees_or a _ _ hm hjs) (fun j hj=>ha j (by simp [hj])) hr
    · contradiction

def rup (db : Nat→List Nat) (c : List Nat) (hs : List Nat) : Bool :=
  runRup db (falseMask c) hs

theorem rup_sound (db : Nat→List Nat) (c : List Nat) (hs : List Nat)
    (a : Nat→Bool) (h : ∀ i∈hs, ClauseSat a (db i)) (hr : rup db c hs=true) :
    ClauseSat a c := by
  classical
  apply Classical.byContradiction
  intro hn
  exact runRup_sound db a hs _ (agrees_falseMask a c hn) h hr

def decode : Nat → Nat → List Nat
| 0,_ => []
| k+1,z => (z &&& 131071) :: decode k (z >>> 17)

def getPacked (a : Array (Nat×Nat)) (i : Nat) : List Nat :=
  let p := a[i]!
  decode p.1 p.2

def validStep (db hints : Nat→List Nat) (n i : Nat) : Bool :=
    (hints i).all (fun j => j<n+i) && rup db (db (n+i)) (hints i)

theorem validStep_sound (db hints : Nat→List Nat) (n i : Nat)
    (a : Nat→Bool) (ha : ∀ j<n+i, ClauseSat a (db j))
    (h : validStep db hints n i=true) : ClauseSat a (db (n+i)) := by
  rw [validStep,Bool.and_eq_true,List.all_eq_true] at h
  exact rup_sound db _ _ a (fun j hj=>ha j (by simpa using h.1 j hj)) h.2

def validBlock (db hints : Nat→List Nat) (n start count : Nat) : Bool :=
    (List.range count).all fun j => validStep db hints n (start+j)

theorem validBlock_sound (db hints : Nat→List Nat) (n start count : Nat)
    (h : validBlock db hints n start count=true) (i : Nat) (hi : start≤i) (hi' : i<start+count) :
    validStep db hints n i=true := by
  rw [validBlock,List.all_eq_true] at h
  have hm := h (i-start) (by simp; omega)
  simpa [Nat.add_sub_of_le hi] using hm

theorem allClauses (db hints : Nat→List Nat) (n d : Nat)
    (a : Nat→Bool) (h0 : ∀ i<n, ClauseSat a (db i))
    (hv : ∀ i<d, validStep db hints n i=true) :
    ∀ i<n+d, ClauseSat a (db i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h:i<n
    · exact h0 i h
    · have hi' : n≤i := by omega
      have hid : i-n<d := by omega
      have hstep := validStep_sound db hints n (i-n) a (fun j hj => ih j (by omega) (by omega)) (hv _ hid)
      simpa [Nat.add_sub_of_le hi'] using hstep

def toClause (c : List Nat) : Std.Sat.CNF.Clause Nat :=
  Std.Sat.CNF.Clause.ofLiterals (c.map fun l => (litAtom l, litPol l))

theorem clauseSat_iff (a : Nat→Bool) (c : List Nat) :
    ClauseSat a c ↔ Std.Sat.CNF.Clause.Sat a (toClause c) := by
  rw [Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  simp only [← Std.Sat.CNF.Clause.mem_literals_iff,toClause,
    Std.Sat.CNF.Clause.literals_ofLiterals,List.mem_map]
  constructor
  · rintro ⟨l,hl,hs⟩
    exact ⟨(litAtom l,litPol l),⟨l,hl,rfl⟩,hs⟩
  · rintro ⟨p,⟨l,hl,rfl⟩,hs⟩
    exact ⟨l,hl,hs⟩

def initialFormula (db : Nat→List Nat) (n : Nat) : Std.Sat.CNF Nat :=
  ⟨((List.range n).map fun i => toClause (db i)).toArray⟩

theorem unsat_of_valid (db hints : Nat→List Nat) (n d : Nat) (hd : 0<d)
    (hv : ∀ i<d, validStep db hints n i=true)
    (he : db (n+d-1)=[]) : (initialFormula db n).Unsat := by
  rw [Std.Sat.CNF.unsat_iff_not_sat]
  intro a ha
  have h0 : ∀ i<n, ClauseSat a (db i) := by
    intro i hi
    apply (clauseSat_iff _ _).mpr
    apply Std.Sat.CNF.sat_of_mem ha
    rw [Std.Sat.CNF.Internal.mem_iff]
    simp [initialFormula, List.mem_map]
    exact ⟨i,by simpa using hi,rfl⟩
  have hc := allClauses db hints n d a h0 hv (n+d-1) (by omega)
  rw [he] at hc
  simp [ClauseSat] at hc

end TopComb.Evasive.FourFifths.Certificate
