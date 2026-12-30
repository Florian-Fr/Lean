module

public import TopComb.FlagDiameter.Basic

/-!
# Rank one and the flag case of the diameter estimate

A non-revisiting walk to a facet meeting the target set is cut at its first
intersection with that set. This ensures only one vertex is counted at the next layer.
-/

@[expose] public section

open Finset TopComb.BannerComplexes TopComb.FacetPaths

namespace TopComb.FlagDiameter

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)} {m k : ℕ}
  {X Z U : Finset ι} {Y : Set ι} {finish : Prop}

theorem routes_one (k : ℕ) : Routes S 1 k := by
  rintro X Y finish hX hc ⟨y, hy, hs⟩ hd ha
  have hgoal : finish → (↑({y} : Finset ι) : Set ι) = Y := by
    intro h
    obtain ⟨F, -, hF, rfl⟩ := hd h
    obtain ⟨z, rfl⟩ := card_eq_one.mp hF
    rw [show y = z from mem_singleton.mp hy]
  have hend : EndAt Y finish {y} (X ∪ {y}) := by
    refine ⟨hgoal, fun h => ⟨y, mem_singleton_self _, hy, ?_⟩⟩
    intro w hw hwy
    exact mem_singleton.mp ((mem_union.mp hw).resolve_left fun hx => ha h w hx hwy)
  obtain ⟨x, rfl⟩ := card_eq_one.mp hc
  have hv : ∀ z ∈ ({x} : Finset ι) ∪ {y}, {z} ∈ S := by
    intro z hz
    simp only [mem_union, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  by_cases he : x = y
  · subst x
    exact ⟨_, _, 0, ⟨⟨.nil, rfl⟩, hs, rfl, subset_union_left, subset_union_right, hv,
      Nat.zero_le _, fun _ => Subset.rfl⟩, hend⟩
  · have hadj : (facetPathGraph S 1).Adj {x} {y} :=
      facetPathGraph_adj.mpr ⟨⟨hX, hc⟩, ⟨hs, rfl⟩, by simp [he]⟩
    refine ⟨_, _, 1, ⟨⟨.cons hadj .nil, rfl⟩, hs, rfl, subset_union_left, subset_union_right,
      hv, ?_, fun _ => Subset.rfl⟩, hend⟩
    rw [singleton_union, card_pair he]
    simpa using Nat.one_le_two_pow (n := k)

theorem first_entry (p : (facetPathGraph S m).Walk X Z)
    (ha : ∀ x ∈ X, x ∉ Y) (hz : ∃ z ∈ Z, z ∈ Y) :
    ∃ i ≤ p.length, ∃ y ∈ p.getVert i, y ∈ Y ∧
      ∀ w ∈ (range (i + 1)).biUnion p.getVert, w ∈ Y → w = y := by
  classical
  let P := fun i => ∃ z ∈ p.getVert i, z ∈ Y
  have ht : P p.length := by simpa [P] using hz
  have hex : ∃ i, P i := ⟨_, ht⟩
  obtain ⟨y, hy, hY⟩ := Nat.find_spec hex
  refine ⟨_, Nat.find_min' hex ht, y, hy, hY, ?_⟩
  intro w hw hwY
  obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw
  have he : j = Nat.find hex := Nat.le_antisymm (Nat.le_of_lt_succ (mem_range.mp hj))
    (Nat.find_min' hex ⟨w, hwj, hwY⟩)
  subst j
  have hlo : ∀ {j}, j < Nat.find hex → ¬ P j := fun h => Nat.find_min hex h
  have hle := Nat.find_min' hex ht
  generalize Nat.find hex = i at *
  cases i with
  | zero => exact (ha y (by simpa using hy) hY).elim
  | succ i =>
    have hadj := facetPathGraph_adj.mp (p.adj_getVert_succ hle)
    have hsmall : (p.getVert (i + 1) \ p.getVert i).card ≤ 1 := by
      rw [card_sdiff, hadj.2.1.2]
      have := hadj.2.2
      omega
    exact card_le_one.mp hsmall w
      (mem_sdiff.mpr ⟨hwj, fun h => hlo (Nat.lt_succ_self i) ⟨w, h, hwY⟩⟩)
      y (mem_sdiff.mpr ⟨hy, fun h => hlo (Nat.lt_succ_self i) ⟨y, h, hY⟩⟩)

theorem routes_flag (hS : IsFlagFamily S m) (hm : 2 ≤ m) : Routes S m 0 := by
  intro X Y finish hX hc ht hd ha
  obtain ⟨F, hF, hFm, hFY, hfinish⟩ :
      ∃ F ∈ S, F.card = m ∧ (∃ y ∈ F, y ∈ Y) ∧ (finish → (F : Set ι) = Y) := by
    obtain ⟨y, hy, hyS⟩ := ht
    by_cases h : finish
    · obtain ⟨F, hF, hFm, rfl⟩ := hd h
      exact ⟨F, hF, hFm, ⟨y, hy, hy⟩, fun _ => rfl⟩
    · obtain ⟨F, hF, hyF, hFm⟩ := hS.exists_facet _ hyS
      exact ⟨F, hF, hFm, ⟨y, singleton_subset_iff.mp hyF, hy⟩, fun hh => (h hh).elim⟩
  obtain ⟨p, hp⟩ := hS.exists_isNonRevisiting X hX F hF hc hFm
  obtain ⟨i, hi, hgoal⟩ : ∃ i ≤ p.length,
      EndAt Y finish (p.getVert i) ((range (i + 1)).biUnion p.getVert) := by
    by_cases h : finish
    · exact ⟨_, le_rfl, fun _ => by simpa using hfinish h, fun hh => (hh h).elim⟩
    · obtain ⟨i, hi, he⟩ := first_entry p (ha h) hFY
      exact ⟨i, hi, fun hh => (h hh).elim, fun _ => he⟩
  have hv (j : ℕ) := mem_of_mem_support p ⟨hF, hFm⟩ _ (p.getVert_mem_support j)
  refine ⟨_, _, i, ⟨⟨p.take i, by rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hi]⟩,
    (hv i).1, (hv i).2, ?_, ?_, ?_, ?_, by omega⟩, hgoal⟩
  · exact fun x hx => mem_biUnion.mpr ⟨0, by simp, by simpa using hx⟩
  · exact fun x hx => mem_biUnion.mpr ⟨i, by simp, hx⟩
  · intro w hw
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp hw
    exact hS.down _ (hv j).1 _ (singleton_subset_iff.mpr hj)
  · have := hp.add_le_card_biUnion hc i hi
    rw [pow_zero, one_mul]
    omega

end TopComb.FlagDiameter
