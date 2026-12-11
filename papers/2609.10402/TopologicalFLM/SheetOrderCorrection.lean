module

public import TopologicalFLM.OrbitTuplePullback

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Tuples
open TopComb

open Height
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

theorem bit_flip (v : V) : vertexBit t (t.s v) = vertexBit t v + 1 := by
  simpa only [map_vertex,sheetLabel_vertex] using sheetLabel_flip t (K.vertex v)

private theorem weight_flip (f : List V → F) (l : List V) (hne : l ≠ [])
    (hf : f (l.map t.s) = f l) :
    weight (vertexBit t) f (l.map t.s) = weight (vertexBit t) f l + f l := by
  cases l with
  | nil => contradiction
  | cons x l =>
    change vertexBit t (t.s x) * f ((x::l).map t.s) = vertexBit t x * f (x::l) + f (x::l)
    rw [hf,bit_flip,add_mul,one_mul]

/-- Compare the first-vertex primitives before and after sorting. -/
def seed (n : ℕ) (l : List V) : F :=
  let f := weight (vertexBit t) (powers (vertexBit t) n)
  f l + sorted t f l

theorem delta_seed (n : ℕ) (l : List V) (ha : l.toFinset ∈ K) (hl : l.length = n+2) :
    delta (seed t n) l = powers (vertexBit t) (n+1) l + sorted t (powers (vertexBit t) (n+1)) l := by
  unfold seed
  rw [delta_add,delta_sorted t _ _ ha hl]
  rfl

theorem seed_flip (n : ℕ) (l : List V) (ha : l.toFinset ∈ K) (hl : l.length = n+1) :
    seed t n (l.map t.s) = seed t n l + (powers (vertexBit t) n l + sorted t (powers (vertexBit t) n) l) := by
  let A := powers (vertexBit t) n
  let B := weight (vertexBit t) A
  have eq (u : List V) (hu : u.length = n+1) : B (u.map t.s) = B u + A u :=
    weight_flip t A u (fun e => by simp [e] at hu)
      (powers_flip _ t.s (bit_flip t) n u hu)
  change B (l.map t.s) + sorted t B (l.map t.s) = B l + sorted t B l + (A l + sorted t A l)
  rw [eq l hl,sorted_flip t B l ha,sorted_congr t _ (fun u => B u + A u) l
    (fun u h => eq u (h.trans hl)), sorted_add]
  abel

/-- An equivariant cochain whose coboundary corrects the vertex order in the cup formula. -/
def correction : ℕ → List V → F
  | 0 => seed t 0
  | n+1 => fun l => seed t (n+1) l + delta (weight (vertexBit t) (correction n)) l

theorem delta_correction (n : ℕ) (l : List V) (ha : l.toFinset ∈ K) (hl : l.length = n+2) :
    delta (correction t n) l = powers (vertexBit t) (n+1) l + sorted t (powers (vertexBit t) (n+1)) l := by
  cases n with
  | zero => exact delta_seed t 0 l ha hl
  | succ n =>
    change delta (fun a => seed t (n+1) a + delta _ a) l = _
    rw [delta_add,delta_squared,add_zero,delta_seed t (n+1) l ha hl]

theorem correction_flip (n : ℕ) (l : List V) (ha : l.toFinset ∈ K) (hl : l.length = n+1) :
    correction t n (l.map t.s) = correction t n l := by
  induction n generalizing l with
  | zero =>
    rcases List.length_eq_one_iff.mp hl with ⟨x,rfl⟩
    rw [correction,seed_flip t 0 _ ha hl]
    simp [powers,sorted,extend,CharTwo.add_self_eq_zero]
  | succ n ih =>
    let c := correction t n
    let w := weight (vertexBit t) c
    have e : delta w (l.map t.s) = delta w l + delta c l := by
      rw [delta_map,←delta_add]
      apply Finset.sum_congr rfl
      intro i _
      let u := l.eraseIdx i.val
      have hu : u.length = n+1 := by
        change (l.eraseIdx i.val).length = _
        rw [List.length_eraseIdx,ite_eq_left i.isLt,hl]
        omega
      apply weight_flip t c u (fun e => by simp [e] at hu)
      exact ih u (erase_carried l ha hl i) hu
    change seed t (n+1) (l.map t.s) + delta w (l.map t.s) = seed t (n+1) l + delta w l
    rw [seed_flip t (n+1) l ha hl,e,show delta c l = _ from delta_correction t n l ha hl]
    generalize powers (vertexBit t) (n+1) l + sorted t (powers (vertexBit t) (n+1)) l = a
    calc
      _ = seed t (n+1) l + delta w l + (a+a) := by abel
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

end TopologicalFLM.Algorithms.Sheets.Tuples
