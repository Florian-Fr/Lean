module

public import TopComb.ShortIE.Repair
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-! # A single stage of the inclusion-exclusion algorithm

For Theorem 1.1 of arXiv:1207.2591, a stage visits the indices from
left to right, then adds at most one index per missed required region.
All comparisons in this selection are rational.
-/

@[expose] public section
namespace TopComb.ShortIE

open Finset

variable {n m b K : ℕ} {p : ℚ}

/-- A Venn diagram of a family indexed by `Fin n`. -/
abbrev Diagram (n : ℕ) := Finset (Finset (Fin n))

variable {V : Diagram n}

/-- The least element of a nonempty region as a singleton. -/
def first (A : Finset (Fin n)) : Finset (Fin n) :=
  if h : A.Nonempty then {A.min' h} else ∅

/-- The output of one stage, including the last corrections. -/
def block (V : Diagram n) (m b : ℕ) (p : ℚ) : Finset (Fin n) :=
  let H := pick V m b p (List.finRange n) ∅
  H ∪ (missing V m p H).biUnion first

theorem block_hits (m b : ℕ) (p : ℚ) {A : Finset (Fin n)} (ha : A ∈ V)
    (hn : A.Nonempty) (hr : required m p A) : ¬Disjoint A (block V m b p) := by
  let H := pick V m b p (List.finRange n) ∅
  intro hd
  have hm : A ∈ missing V m p H :=
    mem_filter.mpr ⟨ha,hr,hd.mono_right subset_union_left⟩
  have hy : A.min' hn ∈ (missing V m p H).biUnion first :=
    mem_biUnion.mpr ⟨A,hm,by simp [first,hn]⟩
  exact disjoint_left.mp hd (min'_mem _ hn) (mem_union_right _ hy)

theorem block_le (hm : 0 < m) (hv : #V ≤ m) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : (m : ℚ)*(1+p)^K < 2^b) (hk : ∀ A ∈ V, #A ≤ K) {A : Finset (Fin n)} (ha : A ∈ V) :
    #(A ∩ block V m b p) ≤ b := by
  let H := pick V m b p (List.finRange n) ∅
  let B := missing V m p H
  have he : energy V m b p H ∅ < 2 * 2^b := by
    apply (pick_le V m b p hp hp' _ (List.nodup_finRange n) ∅ (by simp)).trans_lt
    exact energy_start hm hv hp hb hk _ (by simp)
  have hs : A ∩ block V m b p ⊆ A ∩ H ∪ B.biUnion first := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_inter.mp hi
    exact mem_union.mpr ((mem_union.mp h').imp_left fun hh => mem_inter.mpr ⟨h,hh⟩)
  have hc : #(B.biUnion first) ≤ #B := by
    have ht (A : Finset (Fin n)) : #(first A) ≤ 1 := by unfold first; split <;> simp
    exact card_biUnion_le.trans (by simpa using sum_le_sum (s := B) (fun A _ => ht A))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left hc _).trans (energy_end ha he)))

end TopComb.ShortIE
