module

public import TopComb.Necklace.BeadRounding
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Splittings of necklaces, given by the places of the cuts

The module `TopComb.Necklace.Beads` describes a splitting by a monotone sequence of cut positions,
with repetitions, and a distribution of the pieces. Here a splitting of a necklace with the beads
`0, …, N - 1` is given by the set `C` of the places where it is cut, a set of numbers strictly
between `0` and `N` (the cut `m` is between the beads `m - 1` and `m`), and the map that assigns to
each bead its pile. The map is constant on the segments: it can change only at a cut.

* `exists_cutSet_of_beadCount_eq_mul`: **the necklace theorem** of N. Alon and D. West and of
  N. Alon in this form.
* `le_card_cutSet_of_ordConnected`: if the beads of each color are consecutive, then so many cuts
  are necessary.
-/

public section

open Finset

namespace TopComb.Necklace

variable {N q k : ℕ}

/-- **The necklace theorem** (N. Alon and D. B. West, *The Borsuk–Ulam theorem and bisection of
necklaces* (1986), for `k = 2`; N. Alon, *Splitting necklaces* (1987)): an open necklace with
`k * a i` beads of color `i`, for `q` colors `i`, can be cut at a set `C` of at most `q (k - 1)`
places so that the segments can be arranged into `k` piles with exactly `a i` beads of color `i` in
each pile. -/
theorem exists_cutSet_of_beadCount_eq_mul (hk : 1 ≤ k) (b : Fin N → Fin q) (a : Fin q → ℕ)
    (hb : ∀ i, #{m | b m = i} = k * a i) :
    ∃ (C : Finset ℕ) (pile : Fin N → Fin k), #C ≤ q * (k - 1) ∧ (∀ m ∈ C, 0 < m ∧ m < N) ∧
      (∀ (m : ℕ) (hm : m + 1 < N), m + 1 ∉ C →
        pile ⟨m, m.lt_succ_self.trans hm⟩ = pile ⟨m + 1, hm⟩) ∧
      ∀ j i, #{m | pile m = j ∧ b m = i} = a i := by
  classical
  obtain ⟨c, T, hc, hT⟩ := exists_isSplitting hk b fun i => ⟨a i, hb i⟩
  have hex : ∀ m : Fin N, ∃ p, InPiece c p m := fun m => hc.exists_inPiece m.2
  choose P hP using hex
  refine ⟨((univ : Finset (Fin ((k - 1) * q))).image fun l => c l.castSucc.succ).filter
    fun m => 0 < m ∧ m < N, fun m => T (P m), ?_, fun m hm => (mem_filter.1 hm).2, ?_, ?_⟩
  · refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_fin, mul_comm]
  · intro m hm hmC
    refine congrArg T (inPiece_unique hc.1 (m := m + 1)
      ⟨(hP ⟨m, m.lt_succ_self.trans hm⟩).1.trans m.le_succ, ?_⟩
      (hP ⟨m + 1, hm⟩))
    refine lt_of_le_of_ne (Nat.succ_le_of_lt (hP ⟨m, m.lt_succ_self.trans hm⟩).2) fun h => hmC ?_
    set p := P ⟨m, m.lt_succ_self.trans hm⟩
    refine mem_filter.2 ⟨mem_image.2 ?_, m.succ_pos, hm⟩
    rcases Fin.eq_castSucc_or_eq_last p with ⟨l, hl⟩ | hl
    · exact ⟨l, mem_univ _, by rw [← hl]; exact h.symm⟩
    · rw [hl, Fin.succ_last] at h
      exact absurd (h.trans hc.2.2) (by simpa using hm.ne)
  · intro j i
    have hshare : ∀ j, #{m : Fin N | T (P m) = j ∧ b m = i} = beadShare b c T j i := by
      intro j
      refine congrArg Finset.card (filter_congr fun m _ => ?_)
      rw [and_comm]
      refine and_congr_right fun _ => ⟨fun h => ⟨P m, h, hP m⟩, ?_⟩
      rintro ⟨p, hp, hpm⟩
      rwa [inPiece_unique hc.1 (hP m) hpm]
    have hsum := sum_beadShare hc b T i
    rw [sum_congr rfl fun j' _ => hT i j' j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      beadCount, hb i] at hsum
    rw [hshare j]
    exact Nat.eq_of_mul_eq_mul_left hk hsum

/-- A map on the numbers `u, …, v` that changes only at the elements of `C` has at most
`#(C ∩ (u, v]) + 1` values. -/
theorem card_image_Icc_le {β : Type*} [DecidableEq β] (f : ℕ → β) (C : Finset ℕ) {u v : ℕ}
    (huv : u ≤ v) (h : ∀ m, u ≤ m → m < v → m + 1 ∉ C → f m = f (m + 1)) :
    #((Icc u v).image f) ≤ #(C.filter fun m => u < m ∧ m ≤ v) + 1 := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    have ih := ih fun m hm hmv => h m hm (hmv.trans v.lt_succ_self)
    have hI : Icc u (v + 1) = insert (v + 1) (Icc u v) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hsub : (C.filter fun m => u < m ∧ m ≤ v) ⊆ C.filter fun m => u < m ∧ m ≤ v + 1 :=
      monotone_filter_right _ fun m _ hm => ⟨hm.1, hm.2.trans v.le_succ⟩
    rw [hI, image_insert]
    by_cases hC : v + 1 ∈ C
    · have hlt : #(C.filter fun m => u < m ∧ m ≤ v) < #(C.filter fun m => u < m ∧ m ≤ v + 1) :=
        card_lt_card ⟨hsub, fun hs => by
          have := (mem_filter.1 (hs (mem_filter.2 ⟨hC, by omega, le_rfl⟩))).2.2
          omega⟩
      exact (card_insert_le _ _).trans (by omega)
    · rw [insert_eq_self.2 (mem_image.2 ⟨v, mem_Icc.2 ⟨huv, le_rfl⟩, h v huv v.lt_succ_self hC⟩)]
      exact ih.trans (Nat.succ_le_succ (card_le_card hsub))

/-- **Sharpness of the necklace theorem.** If the beads of each of the `q` colors are consecutive
and every one of the `k` piles contains a bead of every color, then the necklace is cut in at least
`q (k - 1)` places. -/
theorem le_card_cutSet_of_ordConnected (b : Fin N → Fin q)
    (hb : ∀ i, {m | b m = i}.OrdConnected) (C : Finset ℕ) (pile : Fin N → Fin k)
    (hC : ∀ (m : ℕ) (hm : m + 1 < N), m + 1 ∉ C →
      pile ⟨m, m.lt_succ_self.trans hm⟩ = pile ⟨m + 1, hm⟩)
    (h : ∀ j i, ∃ m, pile m = j ∧ b m = i) : q * (k - 1) ≤ #C := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  let f : ℕ → Option (Fin k) := fun m => if hm : m < N then some (pile ⟨m, hm⟩) else none
  let D : Fin q → Finset ℕ := fun i => C.filter fun m => ∃ hm : m < N, b ⟨m, hm⟩ = i
  have hD : ∀ i, k - 1 ≤ #(D i) := by
    intro i
    let S : Finset (Fin N) := univ.filter fun m => b m = i
    have hS : S.Nonempty := by
      obtain ⟨m, -, hm⟩ := h ⟨0, hk⟩ i
      exact ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩⟩
    have hu := (mem_filter.1 (S.min'_mem hS)).2
    have hv := (mem_filter.1 (S.max'_mem hS)).2
    have hmid : ∀ m (hm : m < N), (S.min' hS : ℕ) ≤ m → m ≤ S.max' hS → b ⟨m, hm⟩ = i :=
      fun m hm h1 h2 => (hb i).out hu hv ⟨h1, h2⟩
    have h1 := card_image_Icc_le f C (u := S.min' hS) (v := S.max' hS)
      (S.min'_le _ (S.max'_mem hS)) fun m _ hm hmC => by
        have hm' : m + 1 < N := (Nat.succ_le_of_lt hm).trans_lt (S.max' hS).2
        simp only [f, hm', m.lt_succ_self.trans hm', dite_eq_left]
        exact congrArg some (hC m hm' hmC)
    have h2 : (univ : Finset (Fin k)).image some ⊆ (Icc (S.min' hS : ℕ) (S.max' hS)).image f := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      obtain ⟨m, hm, hmi⟩ := h j i
      have hmS : m ∈ S := mem_filter.2 ⟨mem_univ _, hmi⟩
      exact mem_image.2 ⟨m, mem_Icc.2 ⟨S.min'_le _ hmS, S.le_max' _ hmS⟩, by simp [f, hm]⟩
    have h3 := card_le_card h2
    rw [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin] at h3
    have h4 : (C.filter fun m => (S.min' hS : ℕ) < m ∧ m ≤ S.max' hS) ⊆ D i :=
      monotone_filter_right _ fun m _ hm =>
        ⟨hm.2.trans_lt (S.max' hS).2, hmid m _ hm.1.le hm.2⟩
    have h5 := card_le_card h4
    omega
  have hdisj : ∀ i ∈ (univ : Finset (Fin q)), ∀ i' ∈ (univ : Finset (Fin q)), i ≠ i' →
      Disjoint (D i) (D i') := fun i _ i' _ hii => disjoint_left.2 fun m hm hm' => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hm
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hm'
    exact hii (h2.symm.trans h4)
  calc q * (k - 1) = ∑ _i : Fin q, (k - 1) := by simp
    _ ≤ ∑ i, #(D i) := sum_le_sum fun i _ => hD i
    _ = #(univ.biUnion D) := (card_biUnion hdisj).symm
    _ ≤ #C := card_le_card (biUnion_subset.2 fun i _ => filter_subset _ _)

end TopComb.Necklace
