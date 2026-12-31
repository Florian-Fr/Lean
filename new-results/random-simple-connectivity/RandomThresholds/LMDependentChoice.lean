import RandomThresholds.OrdinaryFormalSingularity
import Mathlib.Data.Fintype.BigOperators
open Finset
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMDependentChoice
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Tuples of independent choices from a fixed finite neighborhood. -/
def tupleSet (k : ℕ) (A : Finset V) : Finset (Fin k → V) :=
  univ.filter fun t => ∀ i, t i ∈ A

theorem tupleSet_card (k : ℕ) (A : Finset V) :
    (tupleSet k A).card=A.card^k := by
  unfold tupleSet
  rw [← Fintype.card_piFinset_const A k]
  congr 1
  ext t
  simp

/-- Common neighbors of all sampled tuple entries, expressed by any
    neighborhood system; symmetry is not needed for the counting lemma. -/
def common (N : V → Finset V) {k : ℕ} (t : Fin k → V) : Finset V :=
  univ.filter fun x => ∀ i, t i ∈ N x

theorem common_sum (N : V → Finset V) (k : ℕ) :
    ∑ t : Fin k → V, (common N t).card = ∑ x : V, (N x).card^k := by
  simp only [common,card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← tupleSet_card k (N x)]
  simp only [tupleSet,Finset.card_filter]

def badPairs (N : V → Finset V) (B : ℕ) : Finset (V × V) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ (N e.1 ∩ N e.2).card < B

def badTuples (N : V → Finset V) (B k : ℕ) : Finset (Fin k → V) :=
  (badPairs N B).biUnion fun e => tupleSet k (N e.1 ∩ N e.2)

theorem badTuples_card (N : V → Finset V) (B k : ℕ) :
    (badTuples N B k).card ≤ (Fintype.card V)^2 * B^k := by
  unfold badTuples
  apply (Finset.card_biUnion_le).trans
  calc
    ∑ e ∈ badPairs N B, (tupleSet k (N e.1 ∩ N e.2)).card
      ≤ ∑ _e ∈ badPairs N B, B^k := by
        apply Finset.sum_le_sum
        intro e he
        rw [tupleSet_card]
        apply Nat.pow_le_pow_left
        exact (Finset.mem_filter.mp he).2.2.le
    _ = (badPairs N B).card * B^k := by simp
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      have h := Finset.card_le_univ (badPairs N B)
      simpa [Fintype.card_prod,pow_two] using h

theorem common_good_pair (N : V → Finset V) (B k : ℕ)
    {t : Fin k → V} (ht : t ∉ badTuples N B k) {x y : V}
    (hx : x ∈ common N t) (hy : y ∈ common N t) (hne : x ≠ y) :
    B ≤ (N x ∩ N y).card := by
  by_contra! H
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨(x,y),?_,?_⟩
  · simp [badPairs,hne,H]
  · simp only [tupleSet,mem_filter,mem_univ,true_and,mem_inter]
    intro i
    exact ⟨(mem_filter.mp hx).2 i,(mem_filter.mp hy).2 i⟩

/-- Exact deterministic dependent-choice criterion. If the expected common
    neighborhood exceeds the target plus the worst penalty for all bad tuples,
    there is a common neighborhood of size at least m with no bad pair.
    The inequality is integral and has no asymptotic or probabilistic premise. -/
theorem exists_common_large_good (N : V → Finset V) (B k m : ℕ)
    (h : m*(Fintype.card V)^k+(Fintype.card V)^3*B^k <
      ∑ x : V,(N x).card^k) :
    ∃ C : Finset V, m≤C.card ∧
      ∀ x∈C,∀ y∈C,x≠y→B≤(N x∩N y).card := by
  by_contra! H
  have hsmall (t : Fin k → V) (ht : t ∉ badTuples N B k) :
      (common N t).card < m := by
    by_contra! hlarge
    obtain ⟨x,hx,y,hy,hne,hle⟩ := H (common N t) hlarge
    exact (not_lt_of_ge (common_good_pair N B k ht hx hy hne)) hle
  have hp (t : Fin k → V) :
      (common N t).card ≤ m + if t∈badTuples N B k then Fintype.card V else 0 := by
    split_ifs with ht
    · have hcard := Finset.card_le_univ (common N t)
      omega
    · have := hsmall t ht
      omega
  have hs := Finset.sum_le_sum (s := (univ : Finset (Fin k → V))) fun t _ => hp t
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_pi_const,
    nsmul_eq_mul,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    common_sum] at hs
  have hu := badTuples_card N B k
  have hv := Nat.mul_le_mul_right (Fintype.card V) hu
  have hx : (Fintype.card V)^2 * B^k * Fintype.card V =
      (Fintype.card V)^3*B^k := by ring
  rw [hx] at hv
  rw [Nat.mul_comm m] at h
  exact (not_lt_of_ge (hs.trans (Nat.add_le_add_left hv _))) h
/-- A dense neighborhood system has enough large individual neighborhoods
    to obtain the moment estimate without invoking a convexity theorem. -/
theorem degree_power_lower (N : V → Finset V) (b k : ℕ)
    (hn : 0<Fintype.card V) (h : 2*b*Fintype.card V ≤ ∑ x : V,(N x).card) :
    b^(k+1) ≤ ∑ x : V,(N x).card^k := by
  let H : Finset V := univ.filter fun x => b≤(N x).card
  have hc : b≤H.card := by
    by_contra! hh
    have hp (x : V) : (N x).card≤b+if x∈H then Fintype.card V else 0 := by
      split_ifs with hx
      · exact (Finset.card_le_univ (N x)).trans (Nat.le_add_left _ _)
      · simp [H] at hx
        omega
    have hs := Finset.sum_le_sum (s := (univ : Finset V)) fun x _ => hp x
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at hs
    exact False.elim (by
      have hh' := Nat.mul_lt_mul_of_pos_right hh hn
      have he : 2*b*Fintype.card V = Fintype.card V*b+b*Fintype.card V := by ring
      rw [he] at h
      exact (not_lt_of_ge h) (hs.trans_lt (Nat.add_lt_add_left hh' _)))
  calc
    b^(k+1) = b*b^k := by rw [pow_succ,Nat.mul_comm]
    _ ≤ H.card*b^k := Nat.mul_le_mul_right _ hc
    _ = ∑ _x ∈ H,b^k := by simp
    _ ≤ ∑ x ∈ H,(N x).card^k := by
      apply Finset.sum_le_sum
      intro x hx
      exact Nat.pow_le_pow_left (mem_filter.mp hx).2 _
    _ ≤ ∑ x : V,(N x).card^k := Finset.sum_le_sum_of_subset (Finset.subset_univ H)

end RandomThresholds.LMDependentChoice
