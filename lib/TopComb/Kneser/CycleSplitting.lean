module

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fair splittings of colored cycles by two sets

Let the vertices of the cycle with `n` vertices be divided into `m` nonempty classes. M. Alishahi
and F. Meunier, *Fair splitting of colored paths*, arXiv:1704.02921, corollary of Theorem 1, find
two disjoint sets `S` and `T` that cover all vertices except for one in each class, contain at least
half the vertices minus one of each class, have the sizes `⌊(n - m) / 2⌋` and `⌈(n - m) / 2⌉`, and
such that `S` is independent and `T` induces at most `⌈(n - m) / 2⌉ - ⌊(n - m) / 2⌋` edges
(`exists_fair_splitting_cycle`).

The proof here is by Schrijver's theorem. The cyclically stable `k`-subsets of an `N`-cycle with
`N = 2k + m` cannot be colored properly by `m + 1` colors. Give a set a class of which it contains
more than half, or half including a fixed element, as its color, and one further color to the other
sets. This yields two disjoint sets that miss an element of every class
(`exists_disjoint_cyclicallyStable`). If `n - m` is odd, then an additional vertex is inserted into
the cycle.
-/

@[expose] public section

open Finset

namespace TopComb

/-- Let `V 1, …, V m` be nonempty sets of vertices of the cycle with `2 k + m` vertices, `k ≥ 1`.
There are two disjoint independent sets with `k` vertices each whose union misses a vertex of every
`V j`, and each of which contains at most half of every `V j`. -/
theorem exists_disjoint_cyclicallyStable {N k m : ℕ} (hk : 1 ≤ k) (hN : N = 2 * k + m)
    (V : Fin m → Finset (Fin N)) (hV : ∀ j, (V j).Nonempty) :
    ∃ A B : Finset (Fin N), A.IsCyclicallyStable ∧ B.IsCyclicallyStable ∧ A.card = k ∧ B.card = k ∧
      Disjoint A B ∧ (∀ j, ((A ∪ B) ∩ V j).card + 1 ≤ (V j).card) ∧
      (∀ j, 2 * (A ∩ V j).card ≤ (V j).card) ∧ ∀ j, 2 * (B ∩ V j).card ≤ (V j).card := by
  classical
  choose x hx using hV
  -- the sets with color `j`
  let bad (A : Finset (Fin N)) (j : Fin m) : Prop :=
    (V j).card < 2 * (A ∩ V j).card ∨ (V j).card = 2 * (A ∩ V j).card ∧ x j ∈ A
  let col (A : Finset (Fin N)) : Option (Fin m) := if h : ∃ j, bad A j then some h.choose else none
  obtain ⟨A, B, hAB, hcol⟩ : ∃ A B : Finset.cyclicallyStableFinsets N k,
      (SimpleGraph.schrijverGraph N k).Adj A B ∧ col A.1 = col B.1 := by
    by_contra! hno
    have h1 := (SimpleGraph.Coloring.mk (G := SimpleGraph.schrijverGraph N k)
      (fun A => col A.1) fun {A B} h => hno A B h).colorable.chromaticNumber_le
    rw [SimpleGraph.chromaticNumber_schrijverGraph hk (by omega), Fintype.card_option,
      Fintype.card_fin] at h1
    have h2 : N - 2 * k + 2 ≤ m + 1 := by exact_mod_cast h1
    omega
  have hdisj := (SimpleGraph.schrijverGraph_adj_iff_disjoint hk A B).1 hAB
  obtain ⟨hAk, hAs⟩ := mem_cyclicallyStableFinsets.1 A.2
  obtain ⟨hBk, hBs⟩ := mem_cyclicallyStableFinsets.1 B.2
  have hunion (j) : ((A.1 ∪ B.1) ∩ V j).card = (A.1 ∩ V j).card + (B.1 ∩ V j).card := by
    rw [union_inter_distrib_right, card_union_of_disjoint
      (hdisj.mono inter_subset_left inter_subset_left)]
  have hle (j) : (A.1 ∩ V j).card + (B.1 ∩ V j).card ≤ (V j).card := by
    rw [← hunion]
    exact card_le_card inter_subset_right
  -- disjoint sets do not have a common class as color
  have hnone : (¬ ∃ j, bad A.1 j) ∧ ¬ ∃ j, bad B.1 j := by
    by_cases h1 : ∃ j, bad A.1 j <;> by_cases h2 : ∃ j, bad B.1 j <;>
      simp only [col, h1, h2, dite_true, dite_false, Option.some.injEq, reduceCtorEq] at hcol
    · have h3 := h1.choose_spec
      have h4 := h2.choose_spec
      rw [← hcol] at h4
      have h5 := hle h1.choose
      rcases h3 with h3 | ⟨h3, h6⟩ <;> rcases h4 with h4 | ⟨h4, h7⟩ <;> try omega
      exact absurd h7 (disjoint_left.1 hdisj h6)
    · exact ⟨h1, h2⟩
  have hA (j) : 2 * (A.1 ∩ V j).card ≤ (V j).card :=
    not_lt.1 fun h => hnone.1 ⟨j, Or.inl h⟩
  have hB (j) : 2 * (B.1 ∩ V j).card ≤ (V j).card :=
    not_lt.1 fun h => hnone.2 ⟨j, Or.inl h⟩
  refine ⟨A.1, B.1, hAs, hBs, hAk, hBk, hdisj, fun j => ?_, hA, hB⟩
  by_contra! hlt
  have h1 := hA j
  have h2 := hB j
  have h3 := hunion j
  have h4 : (A.1 ∪ B.1) ∩ V j = V j := eq_of_subset_of_card_le inter_subset_right (by omega)
  rcases mem_union.1 (mem_inter.1 (h4.symm ▸ hx j)).1 with h5 | h5
  · exact hnone.1 ⟨j, Or.inr ⟨by omega, h5⟩⟩
  · exact hnone.2 ⟨j, Or.inr ⟨by omega, h5⟩⟩

variable {n m : ℕ}

/-- If two disjoint sets with `n - m` elements altogether miss an element of each of the `m`
classes, then they miss exactly one of each class. -/
theorem card_missed_eq_one (c : Fin n → Fin m) (U : Finset (Fin n)) (hU : U.card + m = n)
    (h : ∀ j, (U.filter fun v => c v = j).card + 1 ≤ (univ.filter fun v => c v = j).card)
    (j : Fin m) :
    (U.filter fun v => c v = j).card + 1 = (univ.filter fun v => c v = j).card := by
  have h1 : ∑ j, ((U.filter fun v => c v = j).card + 1) =
      ∑ j, (univ.filter fun v => c v = j).card := by
    rw [sum_add_distrib, ← card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _),
      ← card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)]
    simpa using hU
  exact (sum_eq_sum_iff_of_le fun j _ => h j).1 h1 j (mem_univ j)

/-- A set of vertices without two consecutive ones induces at most the edge between the first and
the last vertex of the cycle. -/
theorem edges_subset_of_isLinearlyStable (hn : 2 ≤ n) {T : Finset (Fin n)}
    (hT : T.IsLinearlyStable) :
    {e | e ∈ (SimpleGraph.cycleGraph n).edgeSet ∧ ∀ v ∈ e, v ∈ T} ⊆
      {s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} := by
  rintro e ⟨he, hv⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (SimpleGraph.cycleGraph n).Adj u v := he
    have hu := hv u (Sym2.mem_mk_left _ _)
    have hv := hv v (Sym2.mem_mk_right _ _)
    have hsub : ({u, v} : Finset (Fin n)) ⊆ T := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact hu
      · exact mem_singleton.1 hw ▸ hv
    have h1 : ¬ ({u, v} : Finset (Fin n)).IsCyclicallyStable := fun h =>
      h (by simp) (by simp) hadj.ne hadj
    rw [isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints hn] at h1
    have h2 : (⟨0, by omega⟩ : Fin n) ∈ ({u, v} : Finset (Fin n)) ∧
        (⟨n - 1, by omega⟩ : Fin n) ∈ ({u, v} : Finset (Fin n)) := by
      by_contra h3
      exact h1 ⟨hT.subset hsub, h3⟩
    simp only [mem_insert, mem_singleton] at h2
    have h3 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    obtain ⟨h4 | h4, h5 | h5⟩ := h2
    · exact absurd (h4.trans h5.symm) h3
    · exact Or.inl ⟨h4.symm, h5.symm⟩
    · exact Or.inr ⟨h5.symm, h4.symm⟩
    · exact absurd (h4.trans h5.symm) h3

/-- **Fair splittings of cycles** (M. Alishahi and F. Meunier, *Fair splitting of colored paths*,
arXiv:1704.02921, corollary of Theorem 1). Let the vertices of the cycle with `n ≥ 3` vertices be
divided into `m` nonempty classes. There are disjoint sets `S` and `T` of vertices that cover all
vertices except for one in each class, that contain at least half the vertices minus one of each
class, and such that `S` is independent and has `⌊(n - m) / 2⌋` elements, and `T` has
`⌈(n - m) / 2⌉` elements and induces no edge if `n - m` is even and at most one edge if `n - m` is
odd. -/
theorem exists_fair_splitting_cycle (hn : 3 ≤ n) (c : Fin n → Fin m) (hc : Function.Surjective c) :
    ∃ S T : Finset (Fin n), Disjoint S T ∧ S.card = (n - m) / 2 ∧ T.card = (n - m + 1) / 2 ∧
      (∀ j, (univ.filter fun v => c v = j ∧ v ∉ S ∧ v ∉ T).card = 1) ∧
      (∀ j, (univ.filter fun v => c v = j).card ≤ 2 * ((S.filter fun v => c v = j).card + 1)) ∧
      (∀ j, (univ.filter fun v => c v = j).card ≤ 2 * ((T.filter fun v => c v = j).card + 1)) ∧
      S.IsCyclicallyStable ∧ T.IsLinearlyStable ∧
      {e | e ∈ (SimpleGraph.cycleGraph n).edgeSet ∧ ∀ v ∈ e, v ∈ T}.ncard ≤ (n - m) % 2 := by
  classical
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_surjective c hc
  -- the conclusions about the classes follow from those on the halves
  suffices h : ∃ S T : Finset (Fin n), Disjoint S T ∧ S.card = (n - m) / 2 ∧
      T.card = (n - m + 1) / 2 ∧
      (∀ j, ((S ∪ T).filter fun v => c v = j).card + 1 ≤ (univ.filter fun v => c v = j).card) ∧
      (∀ j, 2 * (S.filter fun v => c v = j).card ≤ (univ.filter fun v => c v = j).card) ∧
      (∀ j, 2 * (T.filter fun v => c v = j).card ≤ (univ.filter fun v => c v = j).card) ∧
      S.IsCyclicallyStable ∧ T.IsLinearlyStable ∧ ((n - m) % 2 = 0 → T.IsCyclicallyStable) by
    obtain ⟨S, T, hST, hS, hT, h1, h2, h3, h4, h5, h6⟩ := h
    have hone := card_missed_eq_one c (S ∪ T) (by rw [card_union_of_disjoint hST]; omega) h1
    have hadd (j) : ((S ∪ T).filter fun v => c v = j).card =
        (S.filter fun v => c v = j).card + (T.filter fun v => c v = j).card := by
      rw [filter_union, card_union_of_disjoint (hST.mono (filter_subset _ _) (filter_subset _ _))]
    refine ⟨S, T, hST, hS, hT, fun j => ?_, fun j => ?_, fun j => ?_, h4, h5, ?_⟩
    · have h7 : (univ.filter fun v => c v = j ∧ v ∉ S ∧ v ∉ T) =
          (univ.filter fun v => c v = j) \ ((S ∪ T).filter fun v => c v = j) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
        tauto
      rw [h7, card_sdiff_of_subset (filter_subset_filter _ (subset_univ _)), ← hone j]
      omega
    · have := hone j; have := h3 j; have := hadd j; omega
    · have := hone j; have := h2 j; have := hadd j; omega
    · rcases Nat.mod_two_eq_zero_or_one (n - m) with h7 | h7
      · rw [h7, Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
        rintro e ⟨he, hv⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : (SimpleGraph.cycleGraph n).Adj u v := he
          exact h6 h7 (hv u (Sym2.mem_mk_left _ _)) (hv v (Sym2.mem_mk_right _ _)) hadj.ne hadj
      · rw [h7]
        exact (Set.ncard_le_ncard (edges_subset_of_isLinearlyStable (by omega) h5)).trans_eq
          (Set.ncard_singleton _)
  have hne (j) : (univ.filter fun v => c v = j).Nonempty := by
    obtain ⟨v, hv⟩ := hc j
    exact ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩
  have hinter (A : Finset (Fin n)) (j) :
      A ∩ (univ.filter fun v => c v = j) = A.filter fun v => c v = j := by
    ext v; simp
  rcases Nat.mod_two_eq_zero_or_one (n - m) with hpar | hpar
  · -- even case
    rcases Nat.eq_zero_or_pos ((n - m) / 2) with h0 | hk
    · exact ⟨∅, ∅, by simp, by simp; omega, by simp; omega,
        fun j => by simpa using hne j, by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨S, T, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_disjoint_cyclicallyStable hk
      (by omega : n = 2 * ((n - m) / 2) + m) _ hne
    simp only [hinter] at h6 h7 h8
    exact ⟨S, T, h5, h3, by omega, h6, h7, h8, h1, h2.isLinearlyStable, fun _ => h2⟩
  · -- odd case, with an additional vertex
    let e : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
    have he (v : Fin n) : e v = v.castSucc := rfl
    let V (j : Fin m) : Finset (Fin (n + 1)) := (univ.filter fun v => c v = j).map e
    -- the part of a set in the original cycle
    let P (A : Finset (Fin (n + 1))) : Finset (Fin n) := univ.filter fun v => e v ∈ A
    have hP (A j) : (A ∩ V j).card = ((P A).filter fun v => c v = j).card := by
      rw [← card_map e]
      congr 1
      ext w
      simp only [mem_inter, mem_map, mem_filter, mem_univ, true_and, V, P]
      constructor
      · rintro ⟨h1, v, h2, rfl⟩
        exact ⟨v, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
        exact ⟨h1, v, h2, rfl⟩
    have hPcard (A : Finset (Fin (n + 1))) :
        A.card = (P A).card + if Fin.last n ∈ A then 1 else 0 := by
      have h1 : (P A).map e = A.erase (Fin.last n) := by
        ext w
        simp only [mem_map, mem_filter, mem_univ, true_and, mem_erase, P]
        constructor
        · rintro ⟨v, h1, rfl⟩
          exact ⟨Fin.castSucc_ne_last v, h1⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨v, rfl⟩ := Fin.exists_castSucc_eq.2 h1
          exact ⟨v, h2, rfl⟩
      rw [← card_map e, h1]
      split_ifs with h2
      · rw [card_erase_of_mem h2, Nat.sub_add_cancel (card_pos.2 ⟨_, h2⟩)]
      · rw [erase_eq_of_notMem h2, add_zero]
    have hPstable {A : Finset (Fin (n + 1))} (hA : A.IsCyclicallyStable) :
        (P A).IsLinearlyStable ∧ (Fin.last n ∈ A → (P A).IsCyclicallyStable) := by
      obtain ⟨h1, h2⟩ :=
        (isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega) A).1 hA
      have h3 : (P A).IsLinearlyStable := by
        intro u hu v hv huv hadj
        refine h1 (mem_filter.1 (mem_coe.1 hu)).2 (mem_filter.1 (mem_coe.1 hv)).2
          (e.injective.ne huv) ?_
        rw [SimpleGraph.pathGraph_adj] at hadj ⊢
        exact hadj
      refine ⟨h3, fun hlast => ?_⟩
      rw [isCyclicallyStable_iff_isLinearlyStable_and_not_endpoints (by omega)]
      exact ⟨h3, fun h => h2 ⟨(mem_filter.1 h.1).2, hlast⟩⟩
    obtain ⟨A, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      exists_disjoint_cyclicallyStable (N := n + 1) (k := (n - m) / 2 + 1) (m := m) (by omega)
        (by omega) V fun j => (hne j).map
    have hVcard (j) : (V j).card = (univ.filter fun v => c v = j).card := card_map _
    have hPu (A B) : P (A ∪ B) = P A ∪ P B := by
      ext v; simp [P]
    simp only [hP, hVcard, hPu] at h6 h7 h8
    have hPd : Disjoint (P A) (P B) := disjoint_left.2 fun v hv hv' =>
      disjoint_left.1 h5 (mem_filter.1 hv).2 (mem_filter.1 hv').2
    -- the additional vertex is covered
    have hsum : (P A).card + (P B).card + m ≤ n := by
      have h9 := sum_le_sum fun j (_ : j ∈ univ) => h6 j
      rw [sum_add_distrib, ← card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _),
        ← card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _),
        card_union_of_disjoint hPd] at h9
      simpa using h9
    have hA := hPcard A
    have hB := hPcard B
    rw [h3] at hA
    rw [h4] at hB
    by_cases hl : Fin.last n ∈ A
    · have hl' : Fin.last n ∉ B := disjoint_left.1 h5 hl
      rw [ite_eq_left hl] at hA
      rw [ite_eq_right hl'] at hB
      exact ⟨P A, P B, hPd, by omega, by omega, h6, h7, h8, (hPstable h1).2 hl, (hPstable h2).1,
        fun h => by omega⟩
    · have hl' : Fin.last n ∈ B := by
        by_contra h
        rw [ite_eq_right hl] at hA
        rw [ite_eq_right h] at hB
        omega
      rw [ite_eq_right hl] at hA
      rw [ite_eq_left hl'] at hB
      exact ⟨P B, P A, hPd.symm, by omega, by omega,
        fun j => by rw [union_comm]; exact h6 j, h8, h7, (hPstable h2).2 hl',
        (hPstable h1).1, fun h => by omega⟩

end TopComb
