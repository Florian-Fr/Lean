module

public import TopComb.Evasive.FourFifths.BDDData
public import TopComb.Evasive.FourFifths.FastClauseData

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
open TopComb.Evasive.FourFifths.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def AllRange (p : Nat → Prop) (s n : Nat) : Prop :=
  ∀ j : Nat, j<n → p (s+j)

def checkRange (p : Nat → Bool) (s n : Nat) : Bool :=
  (List.range n).all fun j => p (s+j)

theorem checkRange_sound {p : Nat → Prop} {q : Nat → Bool} (hq : ∀ i, q i=true → p i)
    {s n} (h : checkRange q s n=true) : AllRange p s n := by
  intro j hj
  apply hq
  exact List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem allRange_join {p : Nat→Prop} {s n m}
    (a : AllRange p s n) (b : AllRange p (s+n) m) : AllRange p s (n+m) := by
  intro j hj
  by_cases h : j<n
  · exact a j h
  · have t := b (j-n) (by omega)
    have e : s+n+(j-n)=s+j := by omega
    rw [e] at t
    exact t

instance (o z : List (Fin 544)) (e : Equation) (d : EqData) :
  Decidable (normalizedOK o z e d) := by unfold normalizedOK; infer_instance

def nodeCheck (k : Nat) : Bool := decide (nodeOK eqData nodeAt k)
def clauseCheck (k : Nat) : Bool :=
    decide (originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt k = some (fastDb k))
def normalizationCheck (k : Nat) : Bool := decide (normalizedOK ones zeros equationsA[k]! (eqData k))
def rootCheck (k : Nat) : Bool := decide (rootOK eqData nodeAt k (rootAt k))

theorem nodeCheck_sound (i : Nat) (h : nodeCheck i=true) : nodeOK eqData nodeAt i := of_decide_eq_true h
theorem clauseCheck_sound (i : Nat) (h : clauseCheck i=true) :
    originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (fastDb i) := of_decide_eq_true h
theorem normCheck_sound (i : Nat) (h : normalizationCheck i=true) :
    normalizedOK ones zeros equationsA[i]! (eqData i) := of_decide_eq_true h
theorem rootCheck_sound (i : Nat) (h : rootCheck i=true) : rootOK eqData nodeAt i (rootAt i) := of_decide_eq_true h

theorem arr_get_mem {α : Type} (a : Array α) (i : Nat) (x : α)
    (h : a[i]? = some x) : x ∈ a.toList := by
  rcases Array.getElem?_eq_some_iff.mp h with ⟨hi,he⟩
  rw [← he]
  exact Array.mem_def.mp (Array.getElem_mem hi)

theorem prefixAt_sound (w : Base)
    (ho : ∀ i∈ones,w i=true) (hz : ∀ i∈zeros,w i=false)
    (ha : ∀ a∈arcs,w a.1=true→w a.2=true)
    (hc : ∀ c∈clauses,(∃ i∈c.1,w i=true) ∨ ∃ i∈c.2,w i=false)
    (i : Nat) (v : List Nat) (h : prefixAt i=some v) :
    ClauseSat (augmented w eqData nodeAt) v := by
  unfold prefixAt at h
  split at h
  · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    exact positiveUnit_sound w eqData nodeAt x (ho x (arr_get_mem _ _ _ hx))
  · split at h
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      exact negativeUnit_sound w eqData nodeAt x (hz x (arr_get_mem _ _ _ hx))
    · split at h
      · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨a,h1,h2⟩ := Option.bind_eq_some_iff.mp hx
        have hm : x∈arcs := by
          unfold arcs
          exact List.mem_flatMap.mpr ⟨a,arr_get_mem _ _ _ h1,arr_get_mem _ _ _ h2⟩
        exact arcClause_sound w eqData nodeAt x (ha x hm)
      · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
        exact homClause_sound w eqData nodeAt x (hc x (arr_get_mem _ _ _ hx))

end TopComb.Evasive.FourFifths.BDDSemantics

