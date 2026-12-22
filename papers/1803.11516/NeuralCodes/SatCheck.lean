module

public import NeuralCodes.SatBlocks

/-!
# Correctness of the clause checks

An accepted body parses into triples of well-formed literals. A clause must have a
literal whose variable occurs in the certificate with the required value. Missing
certificate bits can therefore be set to false. Conversely, a satisfying assignment
supplies a certificate with one bit for each variable.
-/

@[expose] public section

namespace NeuralCodes.Cook.Cert

open NeuralCodes.SAT

variable {m : ℕ} {l : List ℕ} {z : List Bool}

/-- Exactly the first clause and the aligned suffixes of the remaining body are checked. -/
theorem body_cons_iff (a b c : ℕ) :
    Body m z (a :: b :: c :: l) ↔ Check m z (a :: b :: c :: l) ∧ Body m z l := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨h _ ⟨[], rfl⟩ (by simp) hn, ?_, fun r hr => h r (hr.trans ⟨[a, b, c], rfl⟩)⟩
    simp only [List.length_cons] at hn
    omega
  · rintro ⟨ha, hn, h⟩
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro r hr hp hl
    simp only [List.suffix_cons_iff] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact ha
    · simp only [List.length_cons] at hl
      omega
    · simp only [List.length_cons] at hl
      omega
    exact h r hr hp hl

private theorem read_body :
    ∀ l : List ℕ, Body m z l → ∃ cs, readTriples m l = some cs
  | [], _ => ⟨[], rfl⟩
  | [_], h => by have := h.1; simp at this
  | [_, _], h => by have := h.1; simp at this
  | a :: b :: c :: t, h => by
    obtain ⟨⟨hit, -⟩, ht⟩ := (body_cons_iff a b c).mp h
    obtain ⟨cs, he⟩ := read_body t ht
    have ha : a / 2 < m := hit 0
    have hb : b / 2 < m := hit 1
    have hc : c / 2 < m := hit 2
    have hh : a < 2 * m ∧ b < 2 * m ∧ c < 2 * m := by omega
    exact ⟨readClause a b c hh :: cs, by rw [readTriples, dite_eq_left hh, he]; rfl⟩

private def Matches (z : List Bool) (cl : Fin 3 → Fin m × Bool) :=
  ∃ k, z[(cl k).1.val]? = some (cl k).2

private theorem literal_parts (x : Fin m × Bool) :
    literalIndex x / 2 = x.1.val ∧ decide (literalIndex x % 2 = 1) = x.2 := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [literalIndex]; omega

private theorem check_iff (cl : Fin 3 → Fin m × Bool) :
    Check m z (literalIndex (cl 0) :: literalIndex (cl 1) :: literalIndex (cl 2) :: l) ↔
      Matches z cl := by
  let r := literalIndex (cl 0) :: literalIndex (cl 1) :: literalIndex (cl 2) :: l
  have h (k : Fin 3) : r[k.val]?.getD 0 = literalIndex (cl k) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
  change Check m z r ↔ _
  unfold Check Matches
  simp only [h, (literal_parts _).1, (literal_parts _).2, Fin.isLt, implies_true, true_and]

private theorem triples_iff (cs : List (Fin 3 → Fin m × Bool)) :
    Body m z (triples cs) ↔ ∀ cl ∈ cs, Matches z cl := by
  induction cs with
  | nil =>
    have h : Body m z [] := by
      refine ⟨rfl, fun r hr hp _ => ?_⟩
      have := hr.length_le
      simp at this
      simp [this] at hp
    simp [show triples ([] : List (Fin 3 → Fin m × Bool)) = [] from rfl, h]
  | cons cl cs ih =>
    change Body m z
      (literalIndex (cl 0) :: literalIndex (cl 1) :: literalIndex (cl 2) :: triples cs) ↔ _
    rw [body_cons_iff, check_iff, ih, List.forall_mem_cons]

/-- Passing the clause checks yields a satisfiable formula. -/
theorem body_sound (h : Body m z l) : SAT.threeSAT (SAT.blocks (m :: l)) := by
  obtain ⟨cs, he⟩ := read_body l h
  have hp : readEntries (m :: l) = some (fromClauses cs) := by simp [readEntries, he]
  have hlist := entries_read hp
  refine ⟨fromClauses cs, by rw [encode, hlist], fun i => z[i.val]?.getD false, fun j => ?_⟩
  have ht : triples cs = l := by simpa [Instance.entries, fromClauses] using hlist
  rw [← ht] at h
  obtain ⟨k, hk⟩ := (triples_iff cs).mp h _ (cs.get_mem j)
  refine ⟨k, ?_⟩
  change z[(cs.get j k).1.val]?.getD false = (cs.get j k).2
  rw [hk]
  rfl

/-- Every satisfying assignment passes the clause checks with a certificate no longer
than the encoded formula. -/
theorem body_complete {w : List Bool} (hw : SAT.threeSAT w) :
    ∃ z : List Bool, z.length ≤ w.length ∧
      ∃ (m : ℕ) (l : List ℕ), w = SAT.blocks (m :: l) ∧ Body m z l := by
  obtain ⟨p, rfl, x, hx⟩ := hw
  refine ⟨List.ofFn x, ?_, p.vars, triples (List.ofFn p.formula), rfl, ?_⟩
  · rw [List.length_ofFn]
    have := encode_lower p
    omega
  apply (triples_iff _).mpr
  intro cl hcl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcl
  obtain ⟨k, hk⟩ := hx j
  exact ⟨k, by simp [hk]⟩

end NeuralCodes.Cook.Cert
