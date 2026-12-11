module

public import TopologicalFLM.SheetOrderCorrection
public import TopologicalFLM.SheetHeightCertificate
import all TopologicalFLM.SheetElimination

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Tuples
open TopComb

open Height
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

def orbitValue (g : Key V → Bool) (a : Finset V) := BinaryElimination.bit (g (key t.s a))

theorem power_on_ordered (a : Finset V) {n : ℕ} (hc : a.card = n+2) :
    powers (vertexBit t) (n+1) (ordered t.s a) = BinaryElimination.bit (changes t.s (ordered t.s a)) := by
  rw [←FaceOrder.list_vertex _ a hc, powers_consecutive, consecutive_eq_changes]

theorem solution_boundary (g : Key V → Bool) {n : ℕ} (a : Finset V) (hc : a.card = n+2)
    (hg : Satisfies g (equation t.s a)) :
    faceDelta (orbitValue t g) a = powers (vertexBit t) (n+1) (ordered t.s a) := by
  rw [power_on_ordered t a hc]
  have e := congrArg BinaryElimination.bit hg
  change BinaryElimination.bit (((a.sort (· ≤ ·)).map (fun v => key t.s (a.erase v))).map g |>.foldl xor false) = _ at e
  rw [BinaryElimination.bit_fold] at e
  simp only [List.map_map,Function.comp_def,show BinaryElimination.bit false = 0 from rfl,zero_add] at e
  change ((a.sort (· ≤ ·)).map (fun v => orbitValue t g (a.erase v))).sum = _ at e
  rw [← List.sum_toFinset _ (a.sort_nodup (· ≤ ·)),Finset.sort_toFinset] at e
  exact e

/-- An actual solution on face orbits gives a primitive on arbitrary tuples in a face. -/
def primitive (g : Key V → Bool) (n : ℕ) (l : List V) :=
  extend (orbitValue t g) l + correction t n l

theorem primitive_flip (g : Key V → Bool) (n : ℕ) (l : List V) (ha : l.toFinset ∈ K)
    (hl : l.length = n+1) : primitive t g n (l.map t.s) = primitive t g n l := by
  have e : key t.s (l.toFinset.image t.s) = key t.s l.toFinset := (key_eq _ t.ss).2 (Or.inr rfl)
  simp only [primitive,correction_flip t n l ha hl,extend,List.nodup_map_iff t.s.injective,
    mapped_finset,orbitValue,e]

theorem primitive_delta (g : Key V → Bool) (n : ℕ)
    (hg : ∀ a ∈ K, a.card = n+2 → Satisfies g (equation t.s a))
    (l : List V) (ha : l.toFinset ∈ K) (hl : l.length = n+2) :
    delta (primitive t g n) l = powers (vertexBit t) (n+1) l := by
  unfold primitive
  rw [delta_add,delta_extend,delta_correction t n l ha hl]
  by_cases hn : l.Nodup
  · have hc := (List.toFinset_card_of_nodup hn).trans hl
    have e := solution_boundary t g l.toFinset hc (hg _ ha hc)
    simp only [sorted,extend,hn,ite_true,e]
    generalize powers (vertexBit t) (n+1) (ordered t.s l.toFinset) = b
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · simp [sorted,extend,hn]

end TopologicalFLM.Algorithms.Sheets.Tuples
