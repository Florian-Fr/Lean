import RandomThresholds.Pruning
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact quantitative bookkeeping for parallel pruning, marked separator
skeletons, and support defects. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

section Phases

/-- A geometric removal process also obeys the exponential bound used for
the number of active phases. -/
theorem phase_exp_bound (s : ℕ → ℕ) {a : ℝ} (_ha : 0 ≤ a) (ha' : a ≤ 1)
    (hstep : ∀ n, (s (n+1):ℝ) ≤ (1-a)*(s n:ℝ)) (n : ℕ) :
    (s n:ℝ) ≤ Real.exp (-(n:ℝ)*a)*(s 0:ℝ) := by
  have hnon : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hpow : (1-a)^n ≤ Real.exp (-(n:ℝ)*a) := by
    calc
      (1-a)^n ≤ (Real.exp (-a))^n :=
        pow_le_pow_left₀ hnon (Real.one_sub_le_exp_neg a) n
      _ = Real.exp (-(n:ℝ)*a) := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact (shrinking_iterate (fun i => (s i:ℝ)) (1-a) hnon hstep n).trans
    (mul_le_mul_of_nonneg_right hpow (by positivity))

/-- The quantitative phase cutoff: for positive initial mass, more than
log(initial mass)/a phases forces the active set to be empty. -/
theorem phase_zero_of_log_bound (s : ℕ → ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hstep : ∀ n, (s (n+1):ℝ) ≤ (1-a)*(s n:ℝ))
    (hpos : 0 < s 0) (n : ℕ) (hn : Real.log (s 0:ℝ) < (n:ℝ)*a) :
    s n = 0 := by
  have hp : 0 < (s 0:ℝ) := by exact_mod_cast hpos
  have hlt : (s n:ℝ) < 1 := by
    refine (phase_exp_bound s ha ha' hstep n).trans_lt ?_
    rw [← Real.exp_log hp, ← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)

/-- With a uniform fraction 1/K of active faces removed each phase, the
number of phases is bounded by a logarithmic budget in any real K≥1. -/
theorem phase_zero_of_reciprocal (s : ℕ → ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hstep : ∀ n, (s (n+1):ℝ) ≤ (1-1/K)*(s n:ℝ))
    (hpos : 0 < s 0) (n : ℕ) (hn : K * Real.log (s 0:ℝ) < (n:ℝ)) :
    s n = 0 := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  apply phase_zero_of_log_bound s (by positivity : 0 ≤ 1/K)
    ((div_le_one hKpos).mpr hK) hstep hpos n
  rw [mul_one_div]
  exact (lt_div_iff₀ hKpos).mpr (by rwa [mul_comm])

end Phases

section RootedDegrees

variable {V : Type*} [DecidableEq V]

/-- The number of children of a vertex in an explicit finite parent map. -/
def children (S : Finset V) (root : V) (parent : V → V) (v : V) : Finset V :=
  (S.erase root).filter fun w => parent w = v

/-- Every non-root vertex has exactly one parent in the vertex set. -/
theorem sum_children (S : Finset V) (root : V) (parent : V → V)
    (hroot : root ∈ S) (hpar : ∀ w ∈ S.erase root, parent w ∈ S) :
    (∑ v ∈ S, (children S root parent v).card) = S.card-1 := by
  rw [← Finset.card_erase_of_mem hroot]
  unfold children
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w ∈ S.erase root, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_eq_single_of_mem (parent w) (hpar w hw)]
      · simp
      · intro v _ hv
        simp [Ne.symm hv]
    _ = _ := by simp

omit [DecidableEq V] in
/-- In any finite parent tree, the number of branching vertices is at
most the number of leaves minus one. This uses only the degree identity. -/
theorem branching_le_leaves (S : Finset V) (d : V → ℕ)
    (hn : 0 < S.card) (hdeg : ∑ v ∈ S, d v = S.card-1) :
    (S.filter fun v => 2 ≤ d v).card + 1 ≤ (S.filter fun v => d v = 0).card := by
  let B := S.filter fun v => 2 ≤ d v
  let U := S.filter fun v => d v = 1
  let L := S.filter fun v => d v = 0
  have hpoint (v : V) :
      (if 2 ≤ d v then 2 else 0) + (if d v = 1 then 1 else 0) ≤ d v := by
    split <;> split <;> omega
  have hsum := Finset.sum_le_sum (s := S) fun v _ => hpoint v
  rw [Finset.sum_add_distrib] at hsum
  have hb : (∑ v ∈ S, if 2 ≤ d v then (2:ℕ) else 0) = 2*B.card := by
    rw [← Finset.sum_filter]
    simp [B,Nat.mul_comm]
  have hu : (∑ v ∈ S, if d v = 1 then (1:ℕ) else 0) = U.card := by
    exact (Finset.card_filter _ _).symm
  rw [hb,hu,hdeg] at hsum
  have hpart : B.card+U.card+L.card = S.card := by
    have hpoint' (v : V) :
        (if 2 ≤ d v then (1:ℕ) else 0) + (if d v = 1 then 1 else 0) +
          (if d v = 0 then 1 else 0) = 1 := by
      split <;> split <;> split <;> omega
    simp only [B,U,L,Finset.card_filter, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun v _ => hpoint' v).trans (by simp)
  change B.card+1 ≤ L.card
  omega

/-- Suppressing unmarked one-child nodes leaves at most twice the marked
count plus one skeleton nodes; the root is the permitted leaf exception. -/
theorem marked_skeleton_card (S M : Finset V) (root : V) (d : V → ℕ)
    (hroot : root ∈ S) (hdeg : ∑ v ∈ S, d v = S.card-1)
    (hleaf : ∀ v ∈ S, d v = 0 → v ∈ M ∨ v = root) :
    (M ∪ (S.filter fun v => 2 ≤ d v) ∪ {root}).card ≤ 2*M.card+1 := by
  have hn : 0 < S.card := Finset.card_pos.mpr ⟨root,hroot⟩
  have hbl := branching_le_leaves S d hn hdeg
  have hls : S.filter (fun v => d v = 0) ⊆ M ∪ {root} := by
    intro v hv
    rcases hleaf v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2 with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
  have hl := Finset.card_le_card hls
  have hmr := Finset.card_union_le M {root}
  have hms := Finset.card_union_le M (S.filter fun v => 2 ≤ d v)
  have hs := Finset.card_union_le (M ∪ (S.filter fun v => 2 ≤ d v)) {root}
  simp only [Finset.card_singleton] at hmr hs
  omega

end RootedDegrees

section Defect

variable {E F : Type*}

/-- Double-count the incidences of a finite collection of triangles,
each with exactly three distinct edges from the edge set. -/
theorem sum_three_incidence (edges : Finset E) (faces : Finset F)
    (inc : E → F → Prop) [DecidableRel inc]
    (htri : ∀ f ∈ faces, (edges.filter fun e => inc e f).card = 3) :
    ∑ e ∈ edges, (faces.filter fun f => inc e f).card = 3*faces.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ faces, (3:ℕ) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact (Finset.card_filter _ _).symm.trans (htri f hf)
    _ = _ := by simp [Nat.mul_comm]

/-- Degree-excess accounting over the rationals/integers, with degree-one
edges deducted and all higher positive excesses retained. -/
theorem degree_excess_sum (edges : Finset E) (d : E → ℕ)
    (hpos : ∀ e ∈ edges, 1 ≤ d e) :
    (∑ e ∈ edges, (d e : ℤ)) =
      2*(edges.card:ℤ) - ((edges.filter fun e => d e = 1).card:ℤ) +
      ∑ e ∈ edges, ((d e - 2:ℕ):ℤ) := by
  have hpoint (e : E) (he : e ∈ edges) :
      (d e:ℤ) = 2 - (if d e = 1 then 1 else 0) + ((d e-2:ℕ):ℤ) := by
    have hd := hpos e he
    split <;> omega
  calc
    _ = ∑ e ∈ edges, (2 - (if d e = 1 then 1 else 0) + ((d e-2:ℕ):ℤ)) :=
      Finset.sum_congr rfl hpoint
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
      simp [mul_comm]

/-- Exact Euler/incidence identity for pure triangular supports. b is the
sum of the excess over degree two; d1 is the number of degree-one edges. -/
theorem support_defect_identity (v e f d1 b ell chi : ℤ)
    (hEuler : chi = v-e+f) (hInc : 3*f = 2*e-d1+b) :
    e-3*v+ell+3 = 3*(1-chi)+b+(ell-d1) := by omega

theorem support_defect_nonnegative (v e f d1 b ell chi : ℤ)
    (hEuler : chi = v-e+f) (hInc : 3*f = 2*e-d1+b)
    (hchi : chi ≤ 1) (hb : 0 ≤ b) (hfree : d1 ≤ ell) :
    0 ≤ e-3*v+ell+3 := by
  rw [support_defect_identity v e f d1 b ell chi hEuler hInc]
  omega

/-- The whole actual filling support has at most twice the per-component
linear budget, provided every used component has at least one boundary use. -/
theorem support_component_budget {I : Type*} (S : Finset I) (q ell : I → ℕ)
    (C L B : ℕ) (hpositive : ∀ i ∈ S, 1 ≤ ell i)
    (hsize : ∀ i ∈ S, q i ≤ C*L*(ell i+1))
    (hsum : ∑ i ∈ S, ell i ≤ B) :
    ∑ i ∈ S, q i ≤ 2*C*L*B := by
  calc
    ∑ i ∈ S, q i ≤ ∑ i ∈ S, C*L*(ell i+1) := Finset.sum_le_sum hsize
    _ ≤ ∑ i ∈ S, (2*C*L)*ell i := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hpositive i hi
      calc
        C*L*(ell i+1) ≤ C*L*(2*ell i) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*C*L*ell i := by ring
    _ = (2*C*L)*(∑ i ∈ S, ell i) := by rw [Finset.mul_sum]
    _ ≤ 2*C*L*B := Nat.mul_le_mul_left _ hsum

end Defect

#print axioms phase_exp_bound
#print axioms phase_zero_of_reciprocal
#print axioms sum_children
#print axioms branching_le_leaves
#print axioms marked_skeleton_card
#print axioms sum_three_incidence
#print axioms degree_excess_sum
#print axioms support_defect_identity
#print axioms support_component_budget

end RandomThresholds.Pruning
