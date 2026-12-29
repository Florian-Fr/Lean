module

public import TopComb.FlagObstructions.Layers
public import TopComb.Tverberg.GraphConstraint

/-!
# Maximum independent sets in a cycle

A set of independent vertices and its one-step translate are disjoint. At maximum size
they cover the cycle except for a single vertex in odd length, and cover it entirely
in even length. Thus all the maximum sets alternate along the cycle, as in Theorem 10
of R. Woodroofe, arXiv:0810.0311.
-/

@[expose] public section
noncomputable section

open Fin.NatCast
open Finset SimpleGraph PreAbstractSimplicialComplex TopComb.IndCx

namespace TopComb.FlagObstructions

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n r : ℕ}
  (e : cycleGraph n ↪g G)

/-- The vertices of a specified induced cycle. -/
def points : Finset V := univ.image e

theorem mem_points (i : Fin n) : e i ∈ points e := mem_image_of_mem _ (mem_univ _)

theorem card_points : #(points e) = n := by
  rw [points,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]

/-- The independence complex of the indicated copy of the cycle. -/
abbrev onCycle := indPre G (points e)

variable [NeZero n]

omit [DecidableEq V] in
theorem cycle_adj (hn : 3 ≤ n) (u v : Fin n) :
    G.Adj (e u) (e v) ↔ v = u+1 ∨ u = v+1 := by
  rw [e.map_rel_iff,cycleGraph_adj']
  have he (x : Fin n) : x.val = 1 ↔ x = 1 := by
    rw [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [he,he,sub_eq_iff_eq_add',sub_eq_iff_eq_add',or_comm]

/-- The `r` alternating vertices starting at `a`. -/
def alternating (a : Fin n) (r : ℕ) : Finset V :=
  (range r).image fun j => e (a + ((2*j : ℕ) : Fin n))

theorem mem_alternating (a : Fin n) (hr : 0 < r) : e a ∈ alternating e a r :=
  mem_image.mpr ⟨0,mem_range.mpr hr,by simp⟩

theorem card_alternating (a : Fin n) (h : 2*r ≤ n) : #(alternating e a r) = r := by
  rw [alternating,card_image_of_injOn,card_range]
  intro i hi j hj he
  have eq := congrArg Fin.val (add_left_cancel (e.injective he))
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 2*i < n),
    Nat.mod_eq_of_lt (by omega : 2*j < n)] at eq
  omega

theorem alternating_mem (a : Fin n) (hn : 3 ≤ n) (h : 2*r ≤ n) (hr : 0 < r) :
    alternating e a r ∈ onCycle e := by
  refine ⟨⟨_,mem_alternating e a hr⟩,fun _ hx => ?_,fun u hu v hv => ?_⟩
  · obtain ⟨i,-,rfl⟩ := mem_image.mp hx
    exact mem_points _ _
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have hne (i j : ℕ) (hi : i < r) (hj : j < r) :
      a + ((2*i : ℕ) : Fin n) ≠ a + ((2*j : ℕ) : Fin n) + 1 := by
    rw [add_assoc,← Nat.cast_succ]
    intro h'
    have hh := congrArg Fin.val (add_left_cancel h')
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 2*i < n),
      Nat.mod_eq_of_lt (by omega : 2*j+1 < n)] at hh
    omega
  rw [cycle_adj e hn,not_or]
  exact ⟨hne _ _ (mem_range.mp hj) (mem_range.mp hi),hne _ _ (mem_range.mp hi) (mem_range.mp hj)⟩

/-- Indices of a set on a cycle. -/
def indices (s : Finset V) : Finset (Fin n) := {i | e i ∈ s}

/-- Vertices left over by a set of indices and its translate. -/
def gaps (s : Finset (Fin n)) := univ \ (s ∪ s.image (· + 1))

theorem mem_gaps {s : Finset (Fin n)} {i : Fin n} :
    i ∈ gaps s ↔ i ∉ s ∧ (∀ j ∈ s, j+1 ≠ i) := by
  simp only [gaps,mem_sdiff,mem_univ,true_and,mem_union,mem_image,not_or,not_exists,
    not_and,ne_eq]

theorem card_gaps (hn : 3 ≤ n) {s : Finset V} (hs : s ∈ onCycle e) :
    #(gaps (indices e s)) + 2 * #s = n := by
  let S := indices e s
  have h1 : S.image e = s := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs.2.1 hx)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  have hc : #S = #s := by rw [← card_image_of_injective _ e.injective,h1]
  have hd : Disjoint S (S.image (· + 1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj0
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hj0
    exact hs.2.2 _ (mem_filter.mp hj).2 _ (mem_filter.mp hi).2
      ((cycle_adj e hn _ _).mpr (.inl rfl))
  have hc' := card_le_card (subset_univ (S ∪ S.image (· + 1)))
  change #(univ \ (S ∪ S.image (· + 1))) + 2 * #s = n
  rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint hd,
    card_image_of_injective _ (add_left_injective 1),hc,card_univ,Fintype.card_fin]
  rw [card_union_of_disjoint hd,card_image_of_injective _ (add_left_injective 1),
    hc,card_univ,Fintype.card_fin] at hc'
  omega

theorem max_size (hn : 3 ≤ n) {s : Finset V} (hs : s ∈ onCycle e) : 2 * #s ≤ n :=
  (Nat.le_add_left _ _).trans_eq (card_gaps e hn hs)

/-- Consecutive indices of the alternating string are forced except at a gap. -/
private theorem step {s : Finset V} (hn : 3 ≤ n) (hs : s ∈ onCycle e)
    {i : Fin n} (hi : i ∈ indices e s) (hg : i+1+1 ∉ gaps (indices e s)) :
    i+1+1 ∈ indices e s := by
  by_contra hh
  refine hg (mem_gaps.mpr ⟨hh,fun j hj e' => ?_⟩)
  obtain rfl := add_right_cancel e'
  exact hs.2.2 _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
    ((cycle_adj e hn _ _).mpr (.inl rfl))

private theorem alternating_of_first {s : Finset V} (hn : 3 ≤ n) (hs : s ∈ onCycle e)
    (hc : #s = r) (a : Fin n) (ha : a ∈ indices e s)
    (hg : ∀ i < r, a + ((2*i : ℕ) : Fin n) ∉ gaps (indices e s)) : s = alternating e a r := by
  have hi (i) (h : i < r) : a + ((2*i : ℕ) : Fin n) ∈ indices e s := by
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      specialize hg _ h
      rw [Nat.mul_succ,Nat.cast_add,← add_assoc,show ((2:ℕ) : Fin n) = 1+1 by
        simpa using Nat.cast_succ (R := Fin n) 1,← add_assoc] at hg ⊢
      exact step e hn hs (ih (by omega)) hg
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (hi i (mem_range.mp hi'))).2
  · rw [card_alternating _ _ (by rw [← hc]; exact max_size e hn hs),hc]

theorem alternating_even {s : Finset V} (hn : 3 ≤ n) (hr : n = 2*r)
    (hs : s ∈ onCycle e) (hc : #s = r) :
    s = alternating e 0 r ∨ s = alternating e 1 r := by
  have he : gaps (indices e s) = ∅ := card_eq_zero.mp (by have := card_gaps e hn hs; omega)
  have hg (i : Fin n) : i ∉ gaps (indices e s) := by simp [he]
  by_cases h0 : 0 ∈ indices e s
  · exact .inl (alternating_of_first e hn hs hc 0 h0 (fun _ _ => hg _))
  have h1 : 1 ∈ indices e s := by
    by_contra hne
    refine hg 1 (mem_gaps.mpr ⟨hne,fun j hj hj' => ?_⟩)
    have h : j = 0 := by rw [← add_left_inj (1:Fin n),hj',zero_add]
    exact h0 (h ▸ hj)
  exact .inr (alternating_of_first e hn hs hc 1 h1 (fun _ _ => hg _))

theorem alternating_odd {s : Finset V} (hn : 3 ≤ n) (hr : n = 2*r+1)
    (hs : s ∈ onCycle e) (hc : #s = r) : ∃ a, s = alternating e a r := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (show #(gaps (indices e s)) = 1 by
    have := card_gaps e hn hs
    omega)
  have hg (i : ℕ) (hi : i < r) : b + 1 + ((2*i : ℕ) : Fin n) ∉ gaps (indices e s) := by
    rw [hb,mem_singleton,add_assoc,add_comm (1:Fin n),← Nat.cast_succ]
    intro he
    have he' : ((2*i+1 : ℕ) : Fin n) = 0 := add_left_cancel (he.trans (add_zero _).symm)
    have he'' := congrArg Fin.val he'
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 2*i+1 < n),Fin.val_zero] at he''
    omega
  refine ⟨_,alternating_of_first e hn hs hc (b+1) ?_ hg⟩
  by_contra h0
  have hbg : b ∈ gaps (indices e s) := by simp [hb]
  have h1 : b+1 ∉ gaps (indices e s) := by simpa using hg 0 (by omega)
  exact h1 (mem_gaps.mpr ⟨h0,fun _ hi e => (mem_gaps.mp hbg).1 (add_right_cancel e ▸ hi)⟩)

end TopComb.FlagObstructions
