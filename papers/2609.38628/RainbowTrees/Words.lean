module

public import RainbowTrees.Paths
public import Mathlib.Data.List.Count

/-!
# Paths and words

Proposition 5.2 and Corollary 5.3 of arXiv:2609.38628. A word is a list `w : List C` of letters,
which are the colors of the edges of a path with `w.length + 1` vertices. An ordering of the
alphabet is a list `l` without repetitions that contains all letters, and `l.Sublist w`, written
`l <+ w`, states that `l` is a (not necessarily contiguous) subsequence of `w`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {C : Type*}

/-- **Orderings of an alphabet** (Section 5.2 of arXiv:2609.38628): lists that contain every letter
exactly once. -/
def IsOrdering (l : List C) : Prop := l.Nodup ∧ ∀ c, c ∈ l

/-! ### Coverings give missing orderings -/

/-- If the positions `0, …, |w|` are covered by sets `K c`, for the letters `c` of a set `S`, such
that no letter `c` occurs in `w` between two positions of `K c`, then some ordering of `S` is not
a subsequence of `w`. -/
theorem exists_not_sublist_of_cover : ∀ (w : List C) (S : Finset C) (K : C → ℕ → Prop),
    (∀ c a b, a ≤ w.length → b ≤ w.length → K c a → K c b → ∀ p, a ≤ p → p < b →
      w[p]? ≠ some c) → (∀ v ≤ w.length, ∃ c ∈ S, K c v) →
    ∃ l : List C, l.Nodup ∧ (∀ c, c ∈ l ↔ c ∈ S) ∧ ¬ l.Sublist w := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  subst hn
  intro S K hK hcov
  obtain ⟨c, hcS, hc0⟩ := hcov 0 (Nat.zero_le _)
  set b := Nat.findGreatest (K c) w.length with hb
  have hbK : K c b := Nat.findGreatest_spec (Nat.zero_le _) hc0
  have hble : b ≤ w.length := Nat.findGreatest_le _
  have hbmax : ∀ v ≤ w.length, b < v → ¬ K c v := fun v hv hbv =>
    Nat.findGreatest_is_greatest hbv hv
  have hno : ∀ p < b, w[p]? ≠ some c := fun p hp =>
    hK c 0 b (Nat.zero_le _) hble hc0 hbK p (Nat.zero_le _) hp
  rcases hble.eq_or_lt with hbw | hbw
  · -- the letter `c` does not occur
    refine ⟨c :: (S.erase c).toList, ?_, fun c' => ?_, fun h => ?_⟩
    · exact List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩
    · rw [List.mem_cons, Finset.mem_toList, mem_erase]
      constructor
      · rintro (rfl | h)
        exacts [hcS, h.2]
      · exact fun h => (em (c' = c)).imp id fun h' => ⟨h', h⟩
    · obtain ⟨p, hp, hpc⟩ := List.mem_iff_getElem.1 (h.subset List.mem_cons_self)
      exact hno p (hbw ▸ hp) (by rw [List.getElem?_eq_getElem hp, hpc])
  · -- the rest of the word after the position `b`
    have hlen : (w.drop (b + 1)).length = w.length - (b + 1) := List.length_drop
    obtain ⟨l, h1, h2, h3⟩ := ih _ (by rw [hlen]; omega) (w.drop (b + 1)) rfl (S.erase c)
      (fun c' x => K c' (x + (b + 1))) (fun c' x y hx hy hKx hKy p hxp hpy => by
        rw [List.getElem?_drop, Nat.add_comm]
        rw [hlen] at hx hy
        exact hK c' _ _ (by omega) (by omega) hKx hKy _ (by omega) (by omega)) fun v hv => by
        rw [hlen] at hv
        obtain ⟨c', hc', h⟩ := hcov (v + (b + 1)) (by omega)
        refine ⟨c', mem_erase.2 ⟨fun h' => ?_, hc'⟩, h⟩
        exact hbmax _ (by omega) (by omega) (h' ▸ h)
    refine ⟨c :: l, List.nodup_cons.2 ⟨fun h => notMem_erase c S ((h2 c).1 h), h1⟩, fun c' => ?_,
      fun h => h3 ?_⟩
    · rw [List.mem_cons, h2, mem_erase]
      constructor
      · rintro (rfl | h)
        exacts [hcS, h.2]
      · exact fun h => (em (c' = c)).imp id fun h' => ⟨h', h⟩
    · obtain ⟨r, s, hrs, hcr, hls⟩ := List.cons_sublist_iff.1 h
      obtain ⟨p, hp, hpc⟩ := List.mem_iff_getElem.1 hcr
      have hbp : b < r.length := by
        by_contra! hle
        refine hno p (hp.trans_le hle) ?_
        rw [hrs, List.getElem?_append_left hp, List.getElem?_eq_getElem hp, hpc]
      refine hls.trans ?_
      rw [hrs, List.drop_append_of_le_length (by omega)]
      exact List.sublist_append_right _ _

/-! ### Missing orderings give solutions -/

/-- If an ordering `l` is not a subsequence of `w`, then the positions `0, …, |w|` can be labeled
with letters of `l` such that the positions with the same letter are consecutive and no letter of
`w` between two consecutive positions with the same label is this label. -/
theorem exists_labeling_of_not_sublist : ∀ (l w : List C), l.Nodup → ¬ l.Sublist w →
    ∃ χ : ℕ → C, (∀ i, χ i ∈ l) ∧ (∀ i j m, i ≤ m → m ≤ j → j ≤ w.length → χ i = χ j → χ m = χ i) ∧
      ∀ p < w.length, χ p = χ (p + 1) → w[p]? ≠ some (χ p) := by
  intro l
  induction l with
  | nil => exact fun w _ h => absurd (List.nil_sublist w) h
  | cons c l ih =>
    intro w hl hw
    obtain ⟨hcl, hl⟩ := List.nodup_cons.1 hl
    by_cases hc : c ∈ w
    · obtain ⟨u, v, rfl, hcu⟩ := List.eq_append_cons_of_mem hc
      have hv : ¬ l.Sublist v := fun h =>
        hw ((h.cons_cons c).trans (List.sublist_append_right _ _))
      obtain ⟨χ, h1, h2, h3⟩ := ih v hl hv
      have hlen : (u ++ c :: v).length = u.length + 1 + v.length := by simp; omega
      have hne : ∀ i, χ i ≠ c := fun i h => hcl (h ▸ h1 i)
      refine ⟨fun i => if i ≤ u.length then c else χ (i - (u.length + 1)), fun i => ?_,
        fun i j m him hmj hj h => ?_, fun p hp h => ?_⟩
      · dsimp only
        split_ifs
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ (h1 _)]
      · dsimp only at h ⊢
        rw [hlen] at hj
        by_cases hi : i ≤ u.length
        · rw [ite_eq_left hi] at h ⊢
          by_cases hj' : j ≤ u.length
          · rw [ite_eq_left (hmj.trans hj')]
          · rw [ite_eq_right hj'] at h
            exact absurd h.symm (hne _)
        · rw [ite_eq_right hi, ite_eq_right (by omega)] at h
          rw [ite_eq_right hi, ite_eq_right (by omega)]
          exact h2 _ (j - (u.length + 1)) _ (by omega) (by omega) (by omega) h
      · dsimp only at h ⊢
        rw [hlen] at hp
        rcases lt_trichotomy p u.length with hpu | hpu | hpu
        · rw [ite_eq_left hpu.le, List.getElem?_append_left hpu]
          exact fun h => hcu (List.mem_of_getElem? h)
        · rw [ite_eq_left hpu.le, ite_eq_right (by omega)] at h
          exact absurd h.symm (hne _)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            show p + 1 - (u.length + 1) = p - (u.length + 1) + 1 by omega] at h
          rw [ite_eq_right (by omega), List.getElem?_append_right hpu.le,
            show p - u.length = p - (u.length + 1) + 1 by omega, List.getElem?_cons_succ]
          exact h3 _ (by omega) h
    · exact ⟨fun _ => c, fun _ => List.mem_cons_self, fun _ _ _ _ _ _ _ => rfl,
        fun p _ _ h => hc (List.mem_of_getElem? h)⟩

/-! ### The statements for paths -/

/-- **Proposition 5.2** of arXiv:2609.38628: for a path whose edges are colored by the word `w`
over the finite alphabet `C`, the following are equivalent: the instance has a solution; one can
choose a component of `T - E c` for every letter `c` so that the components cover the vertices;
some ordering of the alphabet is not a subsequence of `w`. -/
theorem proposition_5_2 [Fintype C] (w : List C) :
    List.TFAE [
      ∃ B, IsSolution (pathGraph (w.length + 1)) (colorClass w.get) B,
      ∃ K : ∀ c, ((pathGraph (w.length + 1)).deleteEdges
        (colorClass w.get c : Set _)).ConnectedComponent, ∀ v, ∃ c, v ∈ (K c).supp,
      ∃ l, IsOrdering l ∧ ¬ l.Sublist w] := by
  tfae_have 1 → 2 := fun ⟨B, hB⟩ => by
    obtain ⟨K, -, hK⟩ := hB.exists_components (isTree_pathGraph_add_one _)
    exact ⟨K, hK⟩
  tfae_have 2 → 3 := fun ⟨K, hK⟩ => by
    obtain ⟨l, h1, h2, h3⟩ := exists_not_sublist_of_cover w univ
      (fun c v => ∃ h : v < w.length + 1, (⟨v, h⟩ : Fin (w.length + 1)) ∈ (K c).supp)
      (fun c a b _ _ ⟨ha, hKa⟩ ⟨hb, hKb⟩ p hap hpb h => by
        have hp : p < w.length := by omega
        rw [List.getElem?_eq_getElem hp, Option.some_inj] at h
        exact notMem_of_mem_supp hKa hKb (p := ⟨p, hp⟩) hap hpb h)
      fun v hv => by
        obtain ⟨c, hc⟩ := hK ⟨v, Nat.lt_succ_of_le hv⟩
        exact ⟨c, mem_univ c, _, hc⟩
    exact ⟨l, ⟨h1, fun c => (h2 c).2 (mem_univ c)⟩, h3⟩
  tfae_have 3 → 1 := fun ⟨l, hl, hw⟩ => by
    obtain ⟨χ, -, h2, h3⟩ := exists_labeling_of_not_sublist l w hl.1 hw
    have hmem : ∀ (c : C) (v : Fin (w.length + 1)),
        v ∈ (univ.filter fun v : Fin (w.length + 1) => χ v = c) ↔ χ v = c := fun c v => by simp
    refine ⟨_, isAllocation_fibres fun v : Fin (w.length + 1) => χ v, fun c hc => ?_,
      fun c u hu v hv huv hE => ?_⟩
    · refine connected_of_convex hc fun a ha b hb m ham hmb => ?_
      rw [hmem] at ha hb ⊢
      rw [h2 a b m ham hmb (Nat.le_of_lt_succ b.2) (ha.trans hb.symm), ha]
    · rw [hmem] at hu hv
      have key : ∀ p : Fin w.length, χ p.castSucc = c → χ p.succ = c →
          pathEdge p ∉ colorClass w.get c := fun p h4 h5 h => by
        refine h3 p p.2 (h4.trans h5.symm) ?_
        rw [List.getElem?_eq_getElem p.2]
        exact congrArg some ((pathEdge_mem_colorClass.1 h).trans h4.symm)
      obtain ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_pathEdge huv
      · exact key p hu hv hE
      · rw [Sym2.eq_swap] at hE
        exact key p hv hu hE
  tfae_finish

/-! ### Words with few occurrences of every letter -/

/-- If a set `S` of letters that occur in a word is nonempty, then some letter `c ∈ S` has a first
occurrence that comes after all other letters of `S`. -/
theorem exists_last_first_occurrence (S : Finset C) (hS : S.Nonempty) : ∀ w : List C,
    (∀ c ∈ S, c ∈ w) → ∃ u c v, w = u ++ c :: v ∧ c ∈ S ∧ c ∉ u ∧ ∀ c' ∈ S, c' ≠ c → c' ∈ u := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun h => absurd (h _ hS.choose_spec) List.not_mem_nil
  | append_singleton w a ih =>
    intro h
    by_cases hw : ∀ c ∈ S, c ∈ w
    · obtain ⟨u, c, v, rfl, h1⟩ := ih hw
      exact ⟨u, c, v ++ [a], by simp, h1⟩
    · push Not at hw
      obtain ⟨c, hc, hcw⟩ := hw
      have hmem : ∀ c' ∈ S, c' ∈ w ∨ c' = a := fun c' hc' => by simpa using h c' hc'
      have hca : c = a := (hmem c hc).resolve_left hcw
      exact ⟨w, c, [], by rw [hca], hc, hcw, fun c' hc' hne =>
        (hmem c' hc').resolve_right fun h' => hne (h'.trans hca.symm)⟩

/-- If all orderings of a nonempty set of `k` letters are subsequences of a word, then one of
these letters occurs at least `k` times. -/
theorem exists_le_count (S : Finset C) : S.Nonempty → ∀ w : List C,
    (∀ l : List C, l.Nodup → (∀ c, c ∈ l ↔ c ∈ S) → l.Sublist w) → ∃ c ∈ S, #S ≤ w.count c := by
  induction hn : #S generalizing S with
  | zero => exact fun h => absurd (card_eq_zero.1 hn) h.ne_empty
  | succ n ih =>
    intro hS w hw
    have hocc : ∀ c ∈ S, c ∈ w := fun c hc =>
      (hw S.toList S.nodup_toList fun c => mem_toList).subset (mem_toList.2 hc)
    obtain ⟨u, c, v, rfl, hc, hcu, h⟩ := exists_last_first_occurrence S hS w hocc
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · refine ⟨c, hc, List.count_pos_iff.2 (hocc c hc)⟩
    have hcard : #(S.erase c) = n := by rw [card_erase_of_mem hc, hn, Nat.add_sub_cancel]
    obtain ⟨c', hc', hcount⟩ := ih (S.erase c) hcard (card_pos.1 (by omega)) v fun l hl hmem => by
      have h1 : (c :: l).Sublist (u ++ c :: v) := hw _
        (List.nodup_cons.2 ⟨fun h => notMem_erase c S ((hmem c).1 h), hl⟩) fun c'' => by
          rw [List.mem_cons, hmem, mem_erase]
          constructor
          · rintro (rfl | h)
            exacts [hc, h.2]
          · exact fun h => (em (c'' = c)).imp id fun h' => ⟨h', h⟩
      obtain ⟨r, s, hrs, hcr, hls⟩ := List.cons_sublist_iff.1 h1
      have hlen : u.length < r.length := by
        by_contra! hle
        refine hcu ?_
        have := (List.append_eq_append_iff.1 hrs)
        rcases this with ⟨t, h3, -⟩ | ⟨t, h3, -⟩
        · have : t = [] := List.length_eq_zero_iff.1 (by
            have := congrArg List.length h3
            rw [List.length_append] at this
            omega)
          rwa [h3, this, List.append_nil] at hcr
        · rw [h3]
          exact List.mem_append_left _ hcr
      refine hls.trans ?_
      have h4 : (u ++ c :: v).drop (u.length + 1) = v := by simp
      rw [← h4, hrs, List.drop_append_of_le_length (by omega)]
      exact List.sublist_append_right _ _
    refine ⟨c', mem_of_mem_erase hc', ?_⟩
    have h1 : 0 < u.count c' :=
      List.count_pos_iff.2 (h c' (mem_of_mem_erase hc') (ne_of_mem_erase hc'))
    rw [List.count_append, List.count_cons]
    omega

/-- **Corollary 5.3** of arXiv:2609.38628: if every letter occurs at most `k - 1` times in a word
over an alphabet with `k ≥ 1` letters, then some ordering of the alphabet is not a subsequence of
the word. -/
theorem corollary_5_3 [Fintype C] [Nonempty C] (w : List C)
    (hw : ∀ c, w.count c ≤ Fintype.card C - 1) : ∃ l, IsOrdering l ∧ ¬ l.Sublist w := by
  by_contra! h
  obtain ⟨c, -, hc⟩ := exists_le_count (univ : Finset C) univ_nonempty w fun l h1 h2 =>
    h l ⟨h1, fun c => (h2 c).2 (mem_univ c)⟩
  have h1 := hw c
  have h2 := Fintype.card_pos (α := C)
  rw [card_univ] at hc
  omega

end RainbowTrees
