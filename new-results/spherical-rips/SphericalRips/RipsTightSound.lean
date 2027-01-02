import SphericalRips.RipsTightCode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Soundness of the certificate checker of the graph enumeration

Manuscript, Appendix A, §"Reduction to graphs". The checker `chk` of `RipsTightCode` is sound:
if it accepts a tree at the root, then every *good* bit sequence has a leaf certificate. A bit
sequence `b` (a graph on the vertices `0, …, q-1`, `Good q b`) is good if it has `2q - 2` edges,
minimum degree three, at most two common neighbours per pair of vertices, and it is the
lexicographically largest among its relabellings (`code q b σ ≤ code q b id`). Every graph is
isomorphic to a good one if it has the first three properties (the relabelling with the largest
code), so this is the *orderly generation* of the graphs up to isomorphism.

* `chk_sound`: soundness of the checker, node by node (`NodeSound`).
* `walk_sound`: a lexicographic hint certifies that a relabelling has a larger code.
-/

namespace SphericalRips.TightEnum

open Finset

/-! ## Codes of bit sequences -/

/-- The number with binary digits `l`, most significant first. -/
def ofBits (l : List Bool) : ℕ := l.foldl (fun c x => 2 * c + x.toNat) 0

theorem foldl_bits (acc : ℕ) (l : List Bool) :
    l.foldl (fun c x => 2 * c + x.toNat) acc = acc * 2 ^ l.length + ofBits l := by
  induction l generalizing acc with
  | nil => simp [ofBits]
  | cons x l ih =>
    simp only [List.foldl_cons, ofBits, List.length_cons]
    rw [ih, ih (2 * 0 + x.toNat), pow_succ]
    ring

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons x l ih =>
    have h : ofBits (x :: l) = x.toNat * 2 ^ l.length + ofBits l := by
      simp only [ofBits, List.foldl_cons]; rw [foldl_bits]; simp [ofBits]
    have hx : x.toNat ≤ 1 := Bool.toNat_le x
    rw [h, List.length_cons, pow_succ]
    nlinarith

theorem ofBits_append_cons (c r : List Bool) (x : Bool) :
    ofBits (c ++ x :: r) = (2 * ofBits c + x.toNat) * 2 ^ r.length + ofBits r := by
  simp only [ofBits, List.foldl_append, List.foldl_cons]
  rw [foldl_bits]; rfl

/-- Lexicographic comparison of bit lists with a common prefix. -/
theorem ofBits_lt_ofBits (c r₁ r₂ : List Bool) (h : r₁.length = r₂.length) :
    ofBits (c ++ false :: r₁) < ofBits (c ++ true :: r₂) := by
  rw [ofBits_append_cons, ofBits_append_cons, h]
  have := ofBits_lt r₁
  rw [h] at this
  simp only [Bool.toNat_false, Bool.toNat_true, add_zero]
  nlinarith [Nat.zero_le (ofBits r₂)]

/-- The code of `b` relabelled by `σ`: the bits of the pairs `(σ i, σ j)`, most significant
first. -/
def code (q : ℕ) (b : ℕ → Bool) (σ : ℕ → ℕ) : ℕ :=
  ofBits ((pairList q).map fun ij => b (pidx q (σ ij.1) (σ ij.2)))

/-! ## Good bit sequences and sound nodes -/

/-- A **good** bit sequence: `2q - 2` edges, minimum degree three, at most two common
neighbours, and lexicographically largest among its relabellings. -/
structure Good (q : ℕ) (b : ℕ → Bool) : Prop where
  edges : ((range (nP q)).filter fun k => b k = true).card = nE q
  deg : ∀ v < q, 3 ≤ ((range q).filter fun u => adjF q b v u = true).card
  codeg : ∀ u < q, ∀ v < q, u ≠ v →
    ((range q).filter fun w => adjF q b u w = true ∧ adjF q b v w = true).card ≤ 2
  lex : ∀ σ : ℕ → ℕ, (∀ i < q, σ i < q) → (∀ i < q, ∀ j < q, σ i = σ j → i = j) →
    code q b σ ≤ code q b id

/-- The bit sequence `b` starts with the `m` bits of `p`. -/
def Agree (b : ℕ → Bool) (m p : ℕ) : Prop := ∀ k < m, b k = p.testBit k

/-- A node `(m, p)` is sound if every good extension has a leaf certificate. -/
def NodeSound (q m p : ℕ) : Prop :=
  ∀ b, Agree b m p → Good q b → ∃ p' c, Agree b (nP q) p' ∧ leafB q p'.testBit c = true

/-- The pair list enumerates the pair positions in order. -/
def PairOK (q : ℕ) : Prop :=
  ∀ n < (pairList q).length,
    pidx q ((pairList q).getD n (0, 0)).1 ((pairList q).getD n (0, 0)).2 = n

instance (q : ℕ) : Decidable (PairOK q) := by unfold PairOK; infer_instance

/-! ## Auxiliary Boolean tests -/

theorem nodupB_iff (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons x l ih => simp [nodupB, ih, List.nodup_cons]

theorem permB_spec {q : ℕ} {σ : List ℕ} (h : permB q σ = true) :
    (∀ i < q, lk σ i < q) ∧ (∀ i < q, ∀ j < q, lk σ i = lk σ j → i = j) := by
  simp only [permB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    nodupB_iff] at h
  obtain ⟨⟨hl, hlt⟩, hnd⟩ := h
  have hget : ∀ i (hi : i < q), lk σ i = σ[i]'(hl ▸ hi) := fun i hi => by
    simp [lk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hi)]
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [hget i hi]; exact hlt _ (List.getElem_mem _)
  · rw [hget i hi, hget j hj] at hij
    exact (hnd.getElem_inj_iff).1 hij

/-! ## The lexicographic hint -/

theorem walk_sound (q : ℕ) (σ : List ℕ) (m p : ℕ) (b : ℕ → Bool) (hb : Agree b m p) :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ),
      (∀ n < L.length, pidx q (L.getD n (0, 0)).1 (L.getD n (0, 0)).2 = k + n) →
      walk q σ m p L k = true →
      ∃ c r₁ r₂, L.map (fun ij => b (pidx q ij.1 ij.2)) = c ++ false :: r₁ ∧
        L.map (fun ij => b (pidx q (lk σ ij.1) (lk σ ij.2))) = c ++ true :: r₂ ∧
          r₁.length = r₂.length
  | [], _, _, h => by simp [walk] at h
  | (i, j) :: l, k, hL, h => by
    have h0 : pidx q i j = k := by simpa using hL 0 (by simp)
    have hL' : ∀ n < l.length, pidx q (l.getD n (0, 0)).1 (l.getD n (0, 0)).2 = k + 1 + n :=
      fun n hn => by
        have := hL (n + 1) (by simp; omega)
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 n] using this
    unfold walk at h
    split_ifs at h with hk ht heq
    · obtain ⟨c, r₁, r₂, h1, h2, h3⟩ := walk_sound q σ m p b hb l (k + 1) hL' h
      refine ⟨b (pidx q i j) :: c, r₁, r₂, ?_, ?_, h3⟩
      · simp [h1]
      · simp only [List.map_cons, h2, List.cons_append, List.cons.injEq, and_true]
        rw [h0, hb _ ht, hb _ hk, heq]
    · refine ⟨[], l.map (fun ij => b (pidx q ij.1 ij.2)),
        l.map (fun ij => b (pidx q (lk σ ij.1) (lk σ ij.2))), ?_, ?_, by simp⟩
      · simp only [List.map_cons, List.nil_append, List.cons.injEq, and_true]
        rw [h0, hb _ hk]
        cases hp : p.testBit k <;> simp_all
      · simp only [List.map_cons, List.nil_append, List.cons.injEq, and_true]
        rw [hb _ ht, h]

theorem code_lt_of_walk {q : ℕ} (hq : PairOK q) {σ : List ℕ} {m p : ℕ} {b : ℕ → Bool}
    (hb : Agree b m p) (h : walk q σ m p (pairList q) 0 = true) :
    code q b id < code q b (lk σ) := by
  obtain ⟨c, r₁, r₂, h1, h2, h3⟩ :=
    walk_sound q σ m p b hb (pairList q) 0 (fun n hn => by rw [hq n hn]; simp) h
  unfold code
  simp only [id]
  rw [h1, h2]
  exact ofBits_lt_ofBits c r₁ r₂ h3

/-! ## Counting lemmas -/

theorem card_filter_agree {b : ℕ → Bool} {m p : ℕ} (hb : Agree b m p) :
    ((range m).filter fun k => b k = true).card =
      ((range m).filter fun k => p.testBit k = true).card := by
  congr 1
  apply filter_congr
  intro k hk
  rw [hb k (mem_range.1 hk)]

theorem card_filter_range_split (b : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    ((range n).filter fun k => b k = true).card ≤
      ((range m).filter fun k => b k = true).card + (n - m) ∧
    ((range m).filter fun k => b k = true).card ≤
      ((range n).filter fun k => b k = true).card := by
  have hsplit : range n = range m ∪ Ico m n := by
    rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le m) hmn]
  have hdisj : Disjoint (range m) (Ico m n) := by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive 0 m n
  rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
  refine ⟨Nat.add_le_add_left ?_ _, Nat.le_add_right _ _⟩
  exact (card_filter_le _ _).trans (by simp)

theorem card_filter_succ_pow {p m : ℕ} (hp : p < 2 ^ m) :
    ((range (m + 1)).filter fun k => (p + 2 ^ m).testBit k = true).card =
      ((range m).filter fun k => p.testBit k = true).card + 1 := by
  have hm : (p + 2 ^ m).testBit m = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hp]; rfl
  rw [range_add_one, filter_insert]
  simp only [hm, ite_true]
  rw [card_insert_of_notMem (by simp)]
  congr 2
  apply filter_congr
  intro k hk
  rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (mem_range.1 hk)]

theorem card_filter_succ {p m : ℕ} (hp : p < 2 ^ m) :
    ((range (m + 1)).filter fun k => p.testBit k = true).card =
      ((range m).filter fun k => p.testBit k = true).card := by
  rw [range_add_one, filter_insert]
  simp [Nat.testBit_lt_two_pow hp]

/-! ## Soundness of the checker -/

theorem chk_sound {q : ℕ} (hq : PairOK q) {cuts : List (ℕ × ℕ)}
    (hc : ∀ c ∈ cuts, NodeSound q c.1 c.2) :
    ∀ (t : Tr) (m p e : ℕ), chk q cuts t m p e = true → m ≤ nP q → p < 2 ^ m →
      e = ((range m).filter fun k => p.testBit k = true).card → NodeSound q m p := by
  intro t
  induction t with
  | br t₁ t₀ ih₁ ih₀ =>
    intro m p e h hm hp he b hb hG
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hmN, h₁⟩, h₀⟩ := h
    have hp2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    by_cases hbm : b m = true
    · refine ih₁ (m + 1) (p + 2 ^ m) (e + 1) h₁ hmN (by omega)
        (by rw [card_filter_succ_pow hp, he]) b (fun k hk => ?_) hG
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [hb k hk, Nat.add_comm, Nat.testBit_two_pow_add_gt hk]
      · rw [hbm, Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hp]; rfl
    · refine ih₀ (m + 1) p e h₀ hmN (by omega) (by rw [card_filter_succ hp, he]) b
        (fun k hk => ?_) hG
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hb k hk
      · rw [Nat.testBit_lt_two_pow hp]; simpa using hbm
  | ed =>
    intro m p e h hm _ he b hb hG
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq] at h
    have h1 := card_filter_range_split b hm
    have h2 := card_filter_agree hb
    have h3 := hG.edges
    omega
  | dg v U =>
    intro m p e h _ _ _ b hb hG
    simp only [chk, dgB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true'] at h
    obtain ⟨⟨hv, hU⟩, hall⟩ := h
    have hsub : ((range q).filter fun u => adjF q b v u = true) ⊆ U.toFinset := by
      intro u hu
      simp only [mem_filter, mem_range, adjF, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hu
      obtain ⟨hu, huv, hbu⟩ := hu
      rcases hall u hu with (h | h) | ⟨hlt, hnb⟩
      · exact absurd h.symm huv
      · exact List.mem_toFinset.2 h
      · rw [hb _ hlt, hnb] at hbu; exact absurd hbu (by simp)
    have := (card_le_card hsub).trans (List.toFinset_card_le U)
    have := hG.deg v hv
    omega
  | cd u v w₁ w₂ w₃ =>
    intro m p e h _ _ _ b hb hG
    simp only [chk, cdB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne, and_assoc] at h
    obtain ⟨hu, hv, hw1, hw2, hw3, huv, h12, h13, h23, k1, k2, k3, k4, k5, k6⟩ := h
    have hkn : ∀ x y, kn q m p x y = true → adjF q b x y = true := by
      intro x y hxy
      simp only [kn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hxy
      obtain ⟨⟨hne, hlt⟩, hbit⟩ := hxy
      simp only [adjF, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨hne, by rw [hb _ hlt, hbit]⟩
    have hsub : ({w₁, w₂, w₃} : Finset ℕ) ⊆
        (range q).filter fun w => adjF q b u w = true ∧ adjF q b v w = true := by
      intro w hw'
      simp only [mem_insert, mem_singleton] at hw'
      simp only [mem_filter, mem_range]
      rcases hw' with rfl | rfl | rfl
      exacts [⟨hw1, hkn _ _ k1, hkn _ _ k2⟩, ⟨hw2, hkn _ _ k3, hkn _ _ k4⟩,
        ⟨hw3, hkn _ _ k5, hkn _ _ k6⟩]
    have h3 : ({w₁, w₂, w₃} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    have := card_le_card hsub
    have := hG.codeg u hu v hv huv
    omega
  | lx σ =>
    intro m p e h _ _ _ b hb hG
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hσ, hw⟩ := h
    obtain ⟨h1, h2⟩ := permB_spec hσ
    have := hG.lex (lk σ) h1 h2
    have := code_lt_of_walk hq hb hw
    omega
  | lf c =>
    intro m p e h _ _ _ b hb _
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨p, c, hb, h⟩
  | cut =>
    intro m p e h _ _ _
    simp only [chk, List.contains_iff_mem] at h
    exact hc _ h

end SphericalRips.TightEnum
