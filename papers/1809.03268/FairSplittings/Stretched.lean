module

public import FairSplittings.Defs
public import TopComb.Kneser.Stretched
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Fair splittings and the stretched moment curve

Theorem 6.2 of arXiv:1809.03268 is expressed through counting general position and colorful
tuples. Colorful tuples have no consecutive vertices in one part; two-part colorful tuples in
even dimension also avoid the edge joining the ends of the vertex order.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {q d n N : ℕ}

/-- Theorem 6.2 of arXiv:1809.03268: counting general position and the colorful characterization
of Tverberg tuples of the prescribed cardinality. The points are the stretched moment curve. -/
theorem theorem_6_2 (q d n : ℕ) (hq : 2 ≤ q) :
    (∀ S : Fin q → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
      (∑ i, (S i).card) ≤ (q - 1) * (d + 1) →
      ¬ IsTverbergTuple (stretchedPts d n) S) ∧
    (∀ S : Fin q → Finset (Fin n),
      (∑ i, (S i).card) = (q - 1) * (d + 1) + 1 →
      (IsTverbergTuple (stretchedPts d n) S ↔ IsColorfulTuple q d S)) := by
  refine ⟨fun S _ hcard hS => ?_, fun S hcard => ⟨fun hS => ?_, fun hS => ?_⟩⟩
  · have := card_le_of_isTverbergTuple_stretchedPts (by omega : 1 ≤ q) hS
    omega
  · exact isColorfulTuple_of_card_eq (by omega) hS hcard
  · exact (isTverbergTuple_of_isColorfulTuple (by omega) hS).1

/-- The affine-map form of Theorem 6.2 of arXiv:1809.03268. -/
theorem theorem_6_2_affine {S : Fin q → Finset (Fin (N + 1))} (hq : 2 ≤ q)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcard : (∑ i, (S i).card) = (q - 1) * (d + 1) + 1) :
    ImagesMeet (affMap (stretchedPts d (N + 1))) S ↔ IsColorfulTuple q d S := by
  rw [imagesMeet_affMap_stretched_iff hS]
  exact (theorem_6_2 q d (N + 1) hq).2 S hcard

/-- Consecutive positions occur in a common colorful window. -/
theorem colorful_ne_succ {c : Fin ((q - 1) * (d + 1) + 1) → Fin q}
    (hq : 2 ≤ q) (hc : Colorful q d c) (a : ℕ)
    (ha : a + 1 < (q - 1) * (d + 1) + 1) :
    c ⟨a, by omega⟩ ≠ c ⟨a + 1, ha⟩ := by
  have hq' : 0 < q - 1 := by omega
  have hk : a / (q - 1) < d + 1 := by
    apply (Nat.div_lt_iff_lt_mul hq').2
    rw [Nat.mul_comm]
    omega
  have hl : a % (q - 1) < q - 1 := Nat.mod_lt _ hq'
  have hdiv := Nat.div_add_mod a (q - 1)
  intro heq
  have hinj := (hc ⟨a / (q - 1), hk⟩).1
  have hpos₀ :
      (⟨(q - 1) * (a / (q - 1)) + a % (q - 1),
        window_lt hk (by omega)⟩ : Fin ((q - 1) * (d + 1) + 1)) = ⟨a, by omega⟩ := by
    apply Fin.ext
    exact hdiv
  have hpos₁ :
      (⟨(q - 1) * (a / (q - 1)) + (a % (q - 1) + 1),
        window_lt hk (by omega)⟩ : Fin ((q - 1) * (d + 1) + 1)) = ⟨a + 1, ha⟩ := by
    apply Fin.ext
    change (q - 1) * (a / (q - 1)) + (a % (q - 1) + 1) = a + 1
    omega
  have hsame : (⟨a % (q - 1), by omega⟩ : Fin q) = ⟨a % (q - 1) + 1, by omega⟩ :=
    hinj (by simpa only [hpos₀, hpos₁] using heq)
  have hbad : a % (q - 1) = a % (q - 1) + 1 := congrArg Fin.val hsame
  omega

/-- Successive occurrences of one color occupy strictly increasing window indices. -/
theorem colorful_div_lt_of_eq {c : Fin ((q - 1) * (d + 1) + 1) → Fin q}
    (hq : 2 ≤ q) (hc : Colorful q d c)
    {a b : Fin ((q - 1) * (d + 1) + 1)} (hab : a < b) (hcab : c a = c b) :
    a.val / (q - 1) < b.val / (q - 1) := by
  have hq' : 0 < q - 1 := by omega
  have hle : a.val / (q - 1) ≤ b.val / (q - 1) :=
    Nat.div_le_div_right (show a.val ≤ b.val from by omega)
  by_contra hnot
  have heq : a.val / (q - 1) = b.val / (q - 1) := by omega
  have hk : a.val / (q - 1) < d + 1 := by
    apply (Nat.div_lt_iff_lt_mul hq').2
    simpa only [Nat.mul_comm] using
      (show a.val < (q - 1) * (d + 1) from by omega)
  have hla : a.val % (q - 1) < q := (Nat.mod_lt _ hq').trans (by omega)
  have hlb : b.val % (q - 1) < q := (Nat.mod_lt _ hq').trans (by omega)
  have hposa :
      (⟨(q - 1) * (a.val / (q - 1)) + a.val % (q - 1),
        window_lt hk hla⟩ : Fin ((q - 1) * (d + 1) + 1)) = a := by
    apply Fin.ext
    exact Nat.div_add_mod a.val (q - 1)
  have hposb :
      (⟨(q - 1) * (a.val / (q - 1)) + b.val % (q - 1),
        window_lt hk hlb⟩ : Fin ((q - 1) * (d + 1) + 1)) = b := by
    apply Fin.ext
    dsimp only
    rw [heq]
    exact Nat.div_add_mod b.val (q - 1)
  have hsame : (⟨a.val % (q - 1), hla⟩ : Fin q) = ⟨b.val % (q - 1), hlb⟩ :=
    (hc ⟨a.val / (q - 1), hk⟩).1 (by simpa only [hposa, hposb] using hcab)
  have hmod : a.val % (q - 1) = b.val % (q - 1) := congrArg Fin.val hsame
  have ha := Nat.div_add_mod a.val (q - 1)
  have hb := Nat.div_add_mod b.val (q - 1)
  rw [← heq] at hb
  omega

/-- A part of a colorful tuple cannot contain consecutive vertices of the ambient order. -/
theorem isColorfulTuple_no_consecutive {S : Fin q → Finset (Fin n)}
    (hq : 2 ≤ q) (hS : IsColorfulTuple q d S) (i : Fin q)
    {v w : Fin n} (hv : v ∈ S i) (hw : w ∈ S i) : v.val + 1 ≠ w.val := by
  obtain ⟨e, c, hc, hparts⟩ := hS
  rw [hparts i] at hv hw
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
  have hca := (mem_filter.mp ha).2
  have hcb := (mem_filter.mp hb).2
  intro hab
  change (e a).val + 1 = (e b).val at hab
  have hab' : a < b := e.lt_iff_lt.mp (by change (e a).val < (e b).val; omega)
  have hstep : b.val = a.val + 1 := by
    by_contra hne
    have hz : a.val + 1 < (q - 1) * (d + 1) + 1 := by omega
    have hleft := e.strictMono (show a < ⟨a.val + 1, hz⟩ from by
      change a.val < a.val + 1
      omega)
    have hright := e.strictMono (show (⟨a.val + 1, hz⟩ : Fin _) < b from by
      change a.val + 1 < b.val
      omega)
    change (e a).val < (e ⟨a.val + 1, hz⟩).val at hleft
    change (e ⟨a.val + 1, hz⟩).val < (e b).val at hright
    omega
  have hne := colorful_ne_succ hq hc a.val (by omega)
  apply hne
  have hb' : (⟨a.val + 1, by omega⟩ : Fin ((q - 1) * (d + 1) + 1)) = b :=
    Fin.ext hstep.symm
  change c a = c ⟨a.val + 1, by omega⟩
  rw [hb']
  exact hca.trans hcb.symm

/-- A two-color colorful sequence alternates. -/
theorem colorful_two_val {c : Fin ((2 - 1) * (d + 1) + 1) → Fin 2}
    (hc : Colorful 2 d c) (a : ℕ) (ha : a < (2 - 1) * (d + 1) + 1) :
    (c ⟨a, ha⟩).val = ((c ⟨0, by omega⟩).val + a) % 2 := by
  induction a with
  | zero => simpa using (Nat.mod_eq_of_lt (c ⟨0, ha⟩).isLt).symm
  | succ a ih =>
    have ha' : a < (2 - 1) * (d + 1) + 1 := by omega
    have hprev := ih ha'
    have hne := colorful_ne_succ (by omega : 2 ≤ 2) hc a ha
    have hne' : (c ⟨a, ha'⟩).val ≠ (c ⟨a + 1, ha⟩).val :=
      fun h => hne (Fin.ext h)
    have hb₀ := (c ⟨a, ha'⟩).isLt
    have hb₁ := (c ⟨a + 1, ha⟩).isLt
    omega

/-- In even dimension a two-part colorful tuple is independent in the ambient cycle. -/
theorem isIndep_cycle_of_isColorfulTuple {S : Fin 2 → Finset (Fin n)}
    (hd : Even d) (hS : IsColorfulTuple 2 d S) (i : Fin 2) :
    IsIndep (SimpleGraph.cycleGraph n) (S i) := by
  have hconsec : ∀ {v w : Fin n}, v ∈ S i → w ∈ S i → v.val + 1 ≠ w.val :=
    fun hv hw => isColorfulTuple_no_consecutive (by omega : 2 ≤ 2) hS i hv hw
  obtain ⟨e, c, hc, hparts⟩ := hS
  intro v hv w hw hadj
  have hadj' : v.val + 1 = w.val ∨ w.val + 1 = v.val ∨
      (v.val = 0 ∧ w.val + 1 = n) ∨ (w.val = 0 ∧ v.val + 1 = n) := by
    rw [SimpleGraph.cycleGraph_adj'] at hadj
    rcases hadj with h | h
    · have hsub := Fin.intCast_val_sub_eq_sub_add_ite v w
      rw [h] at hsub
      split_ifs at hsub <;> omega
    · have hsub := Fin.intCast_val_sub_eq_sub_add_ite w v
      rw [h] at hsub
      split_ifs at hsub <;> omega
  rcases hadj' with h | h | h | h
  · exact hconsec hv hw h
  · exact hconsec hw hv h
  all_goals
    rw [hparts i] at hv hw
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hw
    have hca := (mem_filter.mp ha).2
    have hcb := (mem_filter.mp hb).2
    let z : Fin ((2 - 1) * (d + 1) + 1) := ⟨0, by omega⟩
    have hzero (x : Fin ((2 - 1) * (d + 1) + 1)) (hx : (e x).val = 0) : x.val = 0 := by
      by_contra hx'
      have hz := e.strictMono (show z < x from by
        change 0 < x.val
        omega)
      change (e z).val < (e x).val at hz
      omega
    have hlast (x : Fin ((2 - 1) * (d + 1) + 1)) (hx : (e x).val + 1 = n) :
        x.val = d + 1 := by
      by_contra hx'
      have hz : x.val + 1 < (2 - 1) * (d + 1) + 1 := by omega
      have hnext := e.strictMono (show x < ⟨x.val + 1, hz⟩ from by
        change x.val < x.val + 1
        omega)
      change (e x).val < (e ⟨x.val + 1, hz⟩).val at hnext
      have := (e ⟨x.val + 1, hz⟩).isLt
      omega
    have hpa : (c a).val = ((c z).val + a.val) % 2 := colorful_two_val hc a.val a.isLt
    have hpb : (c b).val = ((c z).val + b.val) % 2 := colorful_two_val hc b.val b.isLt
    have heq : (c a).val = (c b).val := congrArg Fin.val (hca.trans hcb.symm)
    obtain ⟨k, hk⟩ := hd
  · have ha₀ := hzero a h.1
    have hb₁ := hlast b h.2
    omega
  · have hb₀ := hzero b h.1
    have ha₁ := hlast a h.2
    omega

end FairSplittings
