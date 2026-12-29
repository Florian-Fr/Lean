module

public import TopComb.InfiniteMatchings.Obstruction
public import Mathlib.Data.Set.Countable
import TopComb.InfiniteMatchings.StepwiseMatching
import Mathlib.Logic.Relation

/-!
# The theorem of Podewski and Steffens on matchings in infinite bipartite graphs

Let a bipartite graph have sides `D` and `R`, and let every vertex of `R` have countably many
neighbours, for instance because `D` is countable. Then `D` can be matched into `R` if and only if
the graph has no Podewski–Steffens obstruction (`TopComb.InfiniteMatchings.IsObstruction`).

The main step is that from an unobstructed graph every vertex `m ∈ D` can be removed together with a
suitable neighbour such that the rest is unobstructed. By
`TopComb.InfiniteMatchings.not_isObstructed_of_isCritical` it suffices to consider the rest of the
graph after the removal of a maximal critical set and its neighbours, unless `m` belongs to the
critical set, where `m` is removed together with its partner. In a graph without nonempty critical
sets every neighbour `w` of `m` is suitable: if `Y` is critical after the removal of `m` and `w`,
and all neighbours of `a ∉ Y` other than `w` are neighbours of `Y`, then alternating paths starting
at `a` show that either `Y ∪ {a}` or a nonempty subset of `Y` is critical in the original graph.

## Main results

* `TopComb.InfiniteMatchings.IsUnobstructed.exists_remove`: the removal of a vertex and a suitable
  neighbour.
* `TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed`: the theorem for graphs in which every
  vertex of `R` has countably many neighbours.
* `TopComb.InfiniteMatchings.isEspousable_iff_isUnobstructed_of_countable`: the theorem of Podewski
  and Steffens for countable `D`.

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
* K.-P. Podewski, K. Steffens, *Injective choice functions for countable families*, J. Combin.
  Theory Ser. B 21 (1976), 40–46
-/

@[expose] public section

namespace TopComb.InfiniteMatchings

open Set

variable {M W : Type*} {r : M → W → Prop} {D : Set M} {R : Set W} {X Y : Set M}

/-- **Augmenting paths.** Let `k` be a matching of `Y` that does not cover `w`, and let
`a = f 0, f 1, …, f n` be a path such that `f i` is adjacent to the partner of `f (i + 1)` and `f n`
is adjacent to `w`. Then `Y ∪ {a}` can be matched into the union of `k '' Y` and `{w}`. -/
private theorem exists_matching_of_path {a : M} (f : ℕ → M) (hf : f 0 = a) (n : ℕ) :
    ∀ (Y : Set M) (k : M → W) (w : W), InjOn k Y → (∀ y ∈ Y, r y (k y)) → w ∉ k '' Y → a ∉ Y →
      (∀ i < n, f (i + 1) ∈ Y ∧ r (f i) (k (f (i + 1)))) → r (f n) w →
      ∃ l : M → W, InjOn l (insert a Y) ∧
        ∀ y ∈ insert a Y, r y (l y) ∧ l y ∈ insert w (k '' Y) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y k w hk hkr hw ha hpath hn
    by_cases hrep : ∃ i < n, f i = f n
    · obtain ⟨i, hi, hin⟩ := hrep
      exact ih i hi Y k w hk hkr hw ha (fun j hj ↦ hpath j (hj.trans hi)) (hin ▸ hn)
    push Not at hrep
    cases n with
    | zero =>
      rw [hf] at hn
      have hne : ∀ y ∈ Y, y ≠ a := fun y hy h ↦ ha (h ▸ hy)
      refine ⟨Function.update k a w, ?_, ?_⟩
      · rw [injOn_insert ha]
        refine ⟨hk.congr fun y hy ↦ (Function.update_of_ne (hne y hy) _ _).symm, ?_⟩
        rintro ⟨y, hy, hy'⟩
        rw [Function.update_of_ne (hne y hy), Function.update_self] at hy'
        exact hw ⟨y, hy, hy'⟩
      · rintro y (rfl | hy)
        · simp [hn]
        · rw [Function.update_of_ne (hne y hy)]
          exact ⟨hkr y hy, Or.inr ⟨y, hy, rfl⟩⟩
    | succ n =>
      obtain ⟨hyY, hyr⟩ := hpath n n.lt_succ_self
      set y := f (n + 1) with hy
      have hya : y ≠ a := fun h ↦ ha (h ▸ hyY)
      obtain ⟨l, hl, hl'⟩ := ih n n.lt_succ_self (Y \ {y}) k (k y) (hk.mono sdiff_subset)
        (fun z hz ↦ hkr z hz.1) (fun ⟨z, hz, hzy⟩ ↦ hz.2 (hk hz.1 hyY hzy)) (fun h ↦ ha h.1)
        (fun i hi ↦ ⟨⟨(hpath i (hi.trans n.lt_succ_self)).1, hrep (i + 1) (by omega)⟩,
          (hpath i (hi.trans n.lt_succ_self)).2⟩) hyr
      have hlk : ∀ z ∈ insert a (Y \ {y}), l z ∈ k '' Y := by
        intro z hz
        rcases (hl' z hz).2 with h | ⟨z', hz', h⟩
        · exact ⟨y, hyY, h.symm⟩
        · exact ⟨z', hz'.1, h⟩
      have hynot : y ∉ insert a (Y \ {y}) := by
        rintro (h | h)
        · exact hya h
        · exact h.2 rfl
      have hins : insert a Y = insert y (insert a (Y \ {y})) := by
        rw [insert_comm, insert_sdiff_singleton, insert_eq_of_mem hyY]
      have hne : ∀ z ∈ insert a (Y \ {y}), z ≠ y := fun z hz h ↦ hynot (h ▸ hz)
      refine ⟨Function.update l y w, ?_, ?_⟩
      · rw [hins, injOn_insert hynot]
        refine ⟨hl.congr fun z hz ↦ (Function.update_of_ne (hne z hz) _ _).symm, ?_⟩
        rintro ⟨z, hz, hz'⟩
        rw [Function.update_of_ne (hne z hz), Function.update_self] at hz'
        exact hw (hz' ▸ hlk z hz)
      · rw [hins]
        rintro z (rfl | hz)
        · simp [hn]
        · rw [Function.update_of_ne (hne z hz)]
          exact ⟨(hl' z hz).1, Or.inr (hlk z hz)⟩

/-- Let `Y` be critical after the removal of the vertex `w`, and let all neighbours of `a ∉ Y` other
than `w` be neighbours of `Y`. Then every matching of `Y ∪ {a}` covers `w` and all neighbours of
`Y`. -/
private theorem subset_image_of_isCritical_sdiff {a : M} {w : W}
    (hY : IsCritical r (R \ {w}) Y) (haY : a ∉ Y)
    (hsub : neighbors r (R \ {w}) {a} ⊆ neighbors r (R \ {w}) Y) {l : M → W}
    (hl : IsMatchingOn r R (insert a Y) l) :
    insert w (neighbors r (R \ {w}) Y) ⊆ l '' insert a Y := by
  classical
  obtain ⟨k, hk⟩ := hY.1
  have hkY := hY.image_eq hk
  have hlY := hl.mono (subset_insert a Y)
  have hval : ∀ z ∈ insert a Y, l z ≠ w → l z ∈ neighbors r (R \ {w}) Y := by
    rintro z (rfl | hz) hzw
    · exact hsub ⟨⟨hl.mem z (mem_insert _ _), hzw⟩, z, rfl, hl.rel z (mem_insert _ _)⟩
    · exact ⟨⟨hlY.mem z hz, hzw⟩, z, hz, hlY.rel z hz⟩
  have hla : l a ∉ l '' Y := fun ⟨z, hz, hza⟩ ↦
    haY (hl.injOn (Or.inr hz) (mem_insert _ _) hza ▸ hz)
  by_cases hw : w ∈ l '' Y
  · -- Replace `l` by `k` along the alternating path that ends at `w`.
    obtain ⟨y, hy, hyw⟩ := hw
    have hwl : w ∈ l '' insert a Y := ⟨y, Or.inr hy, hyw⟩
    have hva : l a ≠ w := fun h ↦ hla ⟨y, hy, hyw.trans h.symm⟩
    rw [insert_subset_iff]
    refine ⟨hwl, fun u hu ↦ ?_⟩
    by_contra hul
    let rel : M → M → Prop := fun b c ↦ b ∈ Y ∧ c ∈ Y ∧ l c = k b
    have hrel : Relator.RightUnique rel := fun b c d hc hd ↦
      hlY.injOn hc.2.1 hd.2.1 (hc.2.2.trans hd.2.2.symm)
    let B : Set M := {b | Relation.ReflTransGen rel y b}
    have hBk : ∀ b ∈ Y, b ∈ B → ∀ c ∈ Y, c ∉ B → k b ≠ l c := fun b hb hbB c hc hcB h ↦
      hcB (hbB.tail ⟨hb, hc, h.symm⟩)
    have hm : IsMatchingOn r (R \ {w}) Y fun b ↦ if b ∈ B then k b else l b := by
      refine ⟨fun b hb c hc h ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
      · by_cases h1 : b ∈ B <;> by_cases h2 : c ∈ B
        · simp only [h1, h2, ite_true] at h
          exact hk.injOn hb hc h
        · simp only [h1, h2, ite_true, ite_false] at h
          exact absurd h (hBk b hb h1 c hc h2)
        · simp only [h1, h2, ite_true, ite_false] at h
          exact absurd h.symm (hBk c hc h2 b hb h1)
        · simp only [h1, h2, ite_false] at h
          exact hlY.injOn hb hc h
      · by_cases h1 : b ∈ B
        · simpa only [h1, ite_true] using hk.mem b hb
        · simp only [h1, ite_false]
          refine ⟨hlY.mem b hb, fun h ↦ h1 ?_⟩
          rw [hlY.injOn hb hy (h.trans hyw.symm)]
          exact Relation.ReflTransGen.refl
      · by_cases h1 : b ∈ B
        · simpa only [h1, ite_true] using hk.rel b hb
        · simpa only [h1, ite_false] using hlY.rel b hb
    have hend : ∀ v ∈ neighbors r (R \ {w}) Y, v ∉ l '' Y → ∃ b ∈ Y, b ∈ B ∧ k b = v := by
      intro v hv hvl
      obtain ⟨b, hb, hbv⟩ := hY.2 _ hm hv
      by_cases h1 : b ∈ B
      · simp only [h1, ite_true] at hbv
        exact ⟨b, hb, h1, hbv⟩
      · simp only [h1, ite_false] at hbv
        exact absurd ⟨b, hb, hbv⟩ hvl
    have hterm : ∀ b c, k b ∉ l '' Y → Relation.ReflTransGen rel b c → b = c := by
      intro b c hb hbc
      rcases hbc.cases_head with h | ⟨d, hd, -⟩
      · exact h
      · exact absurd ⟨d, hd.2.1, hd.2.2⟩ hb
    have huY : u ∉ l '' Y := fun h ↦ hul (image_mono (subset_insert a Y) h)
    obtain ⟨b, -, hbB, hbu⟩ := hend u hu huY
    obtain ⟨c, -, hcB, hcv⟩ := hend (l a) (hval a (mem_insert _ _) hva) hla
    have hbc : b = c := by
      rcases Relation.ReflTransGen.total_of_right_unique hrel hbB hcB with h | h
      · exact hterm b c (hbu ▸ huY) h
      · exact (hterm c b (hcv ▸ hla) h).symm
    exact hul ⟨a, mem_insert _ _, by rw [← hcv, ← hbc, hbu]⟩
  · have hm : IsMatchingOn r (R \ {w}) Y l :=
      ⟨hlY.injOn, fun y hy ↦ ⟨hlY.mem y hy, fun h ↦ hw ⟨y, hy, h⟩⟩, hlY.rel⟩
    have hsub' := hY.2 l hm
    have hlaw : l a = w := by
      by_contra h
      exact hla (hsub' (hval a (mem_insert _ _) h))
    rw [insert_subset_iff]
    exact ⟨⟨a, mem_insert _ _, hlaw⟩, hsub'.trans (image_mono (subset_insert a Y))⟩

/-- In a graph in which the empty set is the only critical set and every vertex of `D` has a
neighbour, the removal of a vertex `m ∈ D` and of any vertex `w` leaves an unobstructed graph. -/
private theorem IsReduced.not_isObstructed_sdiff (h : IsReduced r D R) (m : M) {w : W}
    (hw : w ∈ R) : ¬ IsObstructed r (D \ {m}) (R \ {w}) := by
  classical
  rintro ⟨Y, hYD, hY, a, ha, haY⟩
  have hYD' : Y ⊆ D := fun y hy ↦ (hYD hy).1
  obtain ⟨k, hk⟩ := hY.1
  have hkY := hY.image_eq hk
  have hkr : IsMatchingOn r R Y k := ⟨hk.injOn, fun y hy ↦ (hk.mem y hy).1, hk.rel⟩
  have hwk : w ∉ k '' Y := fun ⟨y, hy, hyw⟩ ↦ (hk.mem y hy).2 hyw
  have hnb : ∀ z ∈ insert a Y, ∀ u ∈ R, r z u → u ≠ w → u ∈ k '' Y := by
    rintro z (rfl | hz) u hu hr huw
    · exact hkY ▸ haY ⟨⟨hu, huw⟩, z, rfl, hr⟩
    · exact hkY ▸ ⟨⟨hu, huw⟩, z, hz, hr⟩
  -- The set `Y ∪ {a}` cannot be matched, because it would be critical.
  have hno : ¬ ∃ l, IsMatchingOn r R (insert a Y) l := by
    intro hl
    refine (insert_nonempty a Y).ne_empty
      (h.eq_empty _ (insert_subset ha.1.1 hYD') ⟨hl, fun l hl ↦ ?_⟩)
    refine Subset.trans ?_ (subset_image_of_isCritical_sdiff hY ha.2 haY hl)
    rintro u ⟨hu, z, hz, hr⟩
    by_cases huw : u = w
    · exact Or.inl huw
    · exact Or.inr (hkY ▸ hnb z hz u hu hr huw)
  -- The set of vertices that can be reached from `a` by alternating paths.
  let S : Set M := {z | ∃ (n : ℕ) (f : ℕ → M), f 0 = a ∧
    (∀ i < n, f (i + 1) ∈ Y ∧ r (f i) (k (f (i + 1)))) ∧ f n = z}
  have haS : a ∈ S := ⟨0, fun _ ↦ a, rfl, by simp, rfl⟩
  have hSw : ∀ z ∈ S, ¬ r z w := by
    rintro _ ⟨n, f, hf, hpath, rfl⟩ hr
    obtain ⟨l, hl, hl'⟩ := exists_matching_of_path f hf n Y k w hk.injOn hk.rel hwk ha.2 hpath hr
    refine hno ⟨l, hl, fun y hy ↦ ?_, fun y hy ↦ (hl' y hy).1⟩
    rcases (hl' y hy).2 with h | ⟨z, hz, h⟩
    · exact h ▸ hw
    · exact h ▸ hkr.mem z hz
  have hSk : ∀ z ∈ S, ∀ y ∈ Y, r z (k y) → y ∈ S := by
    rintro _ ⟨n, f, hf, hpath, rfl⟩ y hy hr
    refine ⟨n + 1, fun i ↦ if i ≤ n then f i else y, by simpa using hf, fun i hi ↦ ?_, by simp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simpa [hi.le, Nat.succ_le_iff.2 hi] using hpath i hi
    · have hstep : y ∈ Y ∧ r (f i) (k y) := ⟨hy, hr⟩
      simpa [Nat.not_succ_le_self] using hstep
  have hcover : ∀ z ∈ insert a Y, z ∈ S → ∀ u ∈ R, r z u → ∃ y ∈ Y ∩ S, k y = u := by
    intro z hz hzS u hu hr
    obtain ⟨y, hy, rfl⟩ := hnb z hz u hu hr fun huw ↦ hSw z hzS (huw ▸ hr)
    exact ⟨y, ⟨hy, hSk z hzS y hy hr⟩, rfl⟩
  have hempty : Y ∩ S = ∅ := by
    refine h.eq_empty _ (inter_subset_left.trans hYD')
      ⟨⟨k, hkr.mono inter_subset_left⟩, fun l hl ↦ ?_⟩
    have hlk : ∀ y ∈ Y ∩ S, ∃ y' ∈ Y ∩ S, k y' = l y := fun y hy ↦
      hcover y (Or.inr hy.1) hy.2 _ (hl.mem y hy) (hl.rel y hy)
    have hne : ∀ y ∈ Y, y ∈ S → ∀ z ∈ Y, z ∉ S → l y ≠ k z := by
      intro y hy hyS z hz hzS he
      obtain ⟨y', hy', he'⟩ := hlk y ⟨hy, hyS⟩
      exact hzS (hk.injOn hy'.1 hz (he'.trans he) ▸ hy'.2)
    have hm : IsMatchingOn r (R \ {w}) Y fun y ↦ if y ∈ S then l y else k y := by
      refine ⟨fun y hy z hz he ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · by_cases h1 : y ∈ S <;> by_cases h2 : z ∈ S
        · simp only [h1, h2, ite_true] at he
          exact hl.injOn ⟨hy, h1⟩ ⟨hz, h2⟩ he
        · simp only [h1, h2, ite_true, ite_false] at he
          exact absurd he (hne y hy h1 z hz h2)
        · simp only [h1, h2, ite_true, ite_false] at he
          exact absurd he.symm (hne z hz h2 y hy h1)
        · simp only [h1, h2, ite_false] at he
          exact hk.injOn hy hz he
      · by_cases h1 : y ∈ S
        · simp only [h1, ite_true]
          obtain ⟨y', hy', he⟩ := hlk y ⟨hy, h1⟩
          exact he ▸ hk.mem y' hy'.1
        · simpa only [h1, ite_false] using hk.mem y hy
      · by_cases h1 : y ∈ S
        · simpa only [h1, ite_true] using hl.rel y ⟨hy, h1⟩
        · simpa only [h1, ite_false] using hk.rel y hy
    rintro u ⟨hu, y, hy, hr⟩
    obtain ⟨y', hy', rfl⟩ := hcover y (Or.inr hy.1) hy.2 u hu hr
    obtain ⟨z, hz, hzy⟩ := hY.2 _ hm (hk.image_subset ⟨y', hy'.1, rfl⟩)
    by_cases h1 : z ∈ S
    · simp only [h1, ite_true] at hzy
      exact ⟨z, ⟨hz, h1⟩, hzy⟩
    · simp only [h1, ite_false] at hzy
      exact absurd (hk.injOn hz hy'.1 hzy ▸ hy'.2) h1
  obtain ⟨u, hu, z, rfl, hr⟩ := h.nonempty a ha.1.1
  obtain ⟨y, hy, -⟩ := hcover z (mem_insert _ _) haS u hu hr
  exact (hempty ▸ hy : y ∈ (∅ : Set M))

private theorem exists_remove_of_not_isObstructed [Nonempty W] (h : ¬ IsObstructed r D R) {m : M}
    (hm : m ∈ D) : ∃ w ∈ R, r m w ∧ ¬ IsObstructed r (D \ {m}) (R \ {w}) := by
  classical
  obtain ⟨X, -, hX, hred⟩ := exists_isCritical_isReduced h
  by_cases hmX : m ∈ X
  · obtain ⟨f, hf⟩ := hX.1
    have hfX := hX.image_eq hf
    refine ⟨f m, hf.mem m hmX, hf.rel m hmX, ?_⟩
    have hins : insert m (X \ {m}) = X := by simp [insert_eq_of_mem hmX]
    have hc : IsCritical r (R \ {f m}) (X \ {m}) := by
      refine ⟨⟨f, hf.injOn.mono sdiff_subset, fun y hy ↦ ⟨hf.mem y hy.1, fun he ↦
        hy.2 (hf.injOn hy.1 hmX he)⟩, fun y hy ↦ hf.rel y hy.1⟩, fun g hg ↦ ?_⟩
      have hne : ∀ y ∈ X, y ≠ m → Function.update g m (f m) y = g y := fun y _ hy ↦
        Function.update_of_ne hy _ _
      have hg' : IsMatchingOn r R X (Function.update g m (f m)) := by
        refine ⟨fun y hy z hz he ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · by_cases h1 : y = m <;> by_cases h2 : z = m
          · rw [h1, h2]
          · rw [h1, Function.update_self, hne z hz h2] at he
            exact absurd he.symm (hg.mem z ⟨hz, h2⟩).2
          · rw [h2, Function.update_self, hne y hy h1] at he
            exact absurd he (hg.mem y ⟨hy, h1⟩).2
          · rw [hne y hy h1, hne z hz h2] at he
            exact hg.injOn ⟨hy, h1⟩ ⟨hz, h2⟩ he
        · by_cases h1 : y = m
          · rw [h1, Function.update_self]
            exact hf.mem m hmX
          · rw [hne y hy h1]
            exact (hg.mem y ⟨hy, h1⟩).1
        · by_cases h1 : y = m
          · rw [h1, Function.update_self]
            exact hf.rel m hmX
          · rw [hne y hy h1]
            exact hg.rel y ⟨hy, h1⟩
      rintro u ⟨hu, y, hy, hr⟩
      obtain ⟨z, hz, hzu⟩ := hX.2 _ hg' ⟨hu.1, y, hy.1, hr⟩
      by_cases h1 : z = m
      · rw [h1, Function.update_self] at hzu
        exact absurd hzu.symm hu.2
      · rw [hne z hz h1] at hzu
        exact ⟨z, ⟨hz, h1⟩, hzu⟩
    refine not_isObstructed_of_isReduced hc ?_
    convert hred using 1
    · ext z
      simp only [mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun h4 ↦ h3 ⟨h4, h2⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h3 ↦ h2 (h3 ▸ hmX)⟩, fun h3 ↦ h2 h3.1⟩
    · ext u
      constructor
      · rintro ⟨hu, hu'⟩
        refine ⟨hu.1, fun hu3 ↦ hu' ⟨hu, ?_⟩⟩
        rw [← hfX] at hu3
        obtain ⟨y, hy, rfl⟩ := hu3
        exact ⟨y, ⟨hy, fun he ↦ hu.2 (congrArg f he)⟩, hf.rel y hy⟩
      · rintro ⟨hu, hu'⟩
        refine ⟨⟨hu, fun he ↦ hu' ?_⟩, fun ⟨_, y, hy, hr⟩ ↦ hu' ⟨hu, y, hy.1, hr⟩⟩
        rw [he]
        exact ⟨hf.mem m hmX, m, hmX, hf.rel m hmX⟩
  · obtain ⟨w, hw, z, rfl, hr⟩ := hred.nonempty m ⟨hm, hmX⟩
    refine ⟨w, hw.1, hr, ?_⟩
    have hrest := hred.not_isObstructed_sdiff z hw
    have hnb : neighbors r (R \ {w}) X = neighbors r R X := by
      ext u
      refine ⟨fun ⟨hu, h'⟩ ↦ ⟨hu.1, h'⟩, fun hu ↦ ⟨⟨hu.1, fun he ↦ hw.2 (he ▸ hu)⟩, hu.2⟩⟩
    have hc : IsCritical r (R \ {w}) X := by
      obtain ⟨f, hf⟩ := hX.1
      refine ⟨⟨f, hf.injOn, fun y hy ↦ ⟨hf.mem y hy, fun he ↦ ?_⟩, hf.rel⟩, fun g hg ↦ ?_⟩
      · exact hw.2 (he ▸ hf.image_subset ⟨y, hy, rfl⟩)
      · rw [hnb]
        exact hX.2 g ⟨hg.injOn, fun y hy ↦ (hg.mem y hy).1, hg.rel⟩
    refine not_isObstructed_of_isCritical hc ?_
    rwa [hnb, sdiff_sdiff_comm, sdiff_sdiff_comm (s := R)]

/-- **Removal of a vertex and a neighbour.** For every vertex `m ∈ D` of an unobstructed bipartite
graph with sides `D` and `R` there is a neighbour `w ∈ R` such that the graph without `m` and `w` is
unobstructed. This is Lemma 4.5 of arXiv:2301.10312 (K.-P. Podewski, K. Steffens). -/
theorem IsUnobstructed.exists_remove (h : IsUnobstructed r D R) {m : M} (hm : m ∈ D) :
    ∃ w ∈ R, r m w ∧ IsUnobstructed r (D \ {m}) (R \ {w}) := by
  obtain ⟨w, -⟩ := h.neighbors_nonempty hm
  have : Nonempty W := ⟨w⟩
  simp_rw [isUnobstructed_iff] at h ⊢
  exact exists_remove_of_not_isObstructed h hm

/-- Obstructions of a subgraph with sides `D' ⊆ D` and `R' ⊆ R` are obstructions of the graph if no
vertex of `D'` is adjacent to a vertex of `R \ R'`. -/
theorem IsUnobstructed.mono {D' : Set M} {R' : Set W} (h : IsUnobstructed r D R) (hD : D' ⊆ D)
    (hR : R' ⊆ R) (hrest : ∀ m ∈ D', ∀ w ∈ R \ R', ¬ r m w) : IsUnobstructed r D' R' := by
  have hnb : ∀ X ⊆ D', neighbors r R' X = neighbors r R X := by
    intro X hX
    ext w
    refine ⟨fun ⟨hw, h'⟩ ↦ ⟨hR hw, h'⟩, fun ⟨hw, m, hm, hr⟩ ↦ ⟨?_, m, hm, hr⟩⟩
    by_contra hw'
    exact hrest m (hX hm) w ⟨hw, hw'⟩ hr
  have hmat : ∀ {F}, IsMatching r D' R' F → IsMatching r D R F := fun hF ↦
    ⟨fun p hp ↦ hD (hF.fst_mem p hp), fun p hp ↦ hR (hF.snd_mem p hp), hF.rel, hF.injOn_fst,
      hF.injOn_snd⟩
  rintro ⟨F, a, ⟨⟨hF, hw⟩, ha, haF⟩, -, hc⟩
  have hFD : Prod.fst '' F ⊆ D' := image_subset_iff.2 hF.fst_mem
  have hwave : IsWave r D R F := ⟨hmat hF, by rw [← hnb _ hFD, hw]⟩
  refine h ⟨F, a, ⟨hwave, ⟨hD ha.1, ha.2⟩, ?_⟩, hwave, fun K hK hKF ↦ hc K ?_ hKF⟩
  · rwa [← hnb _ (singleton_subset_iff.2 ha.1)]
  · have hKD : ∀ p ∈ K, p.1 ∈ D' := fun p hp ↦ hFD (hKF ▸ ⟨p, hp, rfl⟩)
    refine ⟨hKD, fun p hp ↦ ?_, hK.rel, hK.injOn_fst, hK.injOn_snd⟩
    by_contra hp'
    exact hrest p.1 (hKD p hp) p.2 ⟨hK.snd_mem p hp, hp'⟩ (hK.rel p hp)

/-- **Unobstructed graphs are espousable.** If every vertex of `R` has countably many neighbours in
`D`, then `D` can be matched into `R` if and only if the graph is unobstructed. This is Theorem 4.6
of arXiv:2301.10312. -/
theorem isEspousable_iff_isUnobstructed (hcount : ∀ w ∈ R, {m | m ∈ D ∧ r m w}.Countable) :
    IsEspousable r D R ↔ IsUnobstructed r D R := by
  refine ⟨IsEspousable.isUnobstructed, fun h ↦ ?_⟩
  -- Restrict the relation to the sides of the graph.
  let r' : M → W → Prop := fun m w ↦ m ∈ D ∧ w ∈ R ∧ r m w
  have hcount' : ∀ w, {m | r' m w}.Countable := by
    intro w
    by_cases hw : w ∈ R
    · refine (hcount w hw).mono fun m hm ↦ ?_
      exact ⟨hm.1, hm.2.2⟩
    · refine countable_empty.mono fun m hm ↦ ?_
      exact hw hm.2.1
  let P : Set M → Set W → Prop := fun D' R' ↦ D' ⊆ D ∧ R' ⊆ R ∧ IsUnobstructed r D' R'
  have hrest : ∀ D₁ D₂ R₁ R₂, D₂ ⊆ D₁ → R₂ ⊆ R₁ → (∀ m ∈ D₂, ∀ w ∈ R₁ \ R₂, ¬ r' m w) →
      P D₁ R₁ → P D₂ R₂ := by
    rintro D₁ D₂ R₁ R₂ hD hR hrest ⟨h1, h2, h3⟩
    exact ⟨hD.trans h1, hR.trans h2, h3.mono hD hR fun m hm w hw hr ↦
      hrest m hm w hw ⟨h1 (hD hm), h2 hw.1, hr⟩⟩
  have hstep : ∀ D₁ R₁, P D₁ R₁ → ∀ m ∈ D₁, ∃ w ∈ R₁, r' m w ∧ P (D₁ \ {m}) (R₁ \ {w}) := by
    rintro D₁ R₁ ⟨h1, h2, h3⟩ m hm
    obtain ⟨w, hw, hr, h'⟩ := h3.exists_remove hm
    exact ⟨w, hw, ⟨h1 hm, h2 hw, hr⟩, sdiff_subset.trans h1, sdiff_subset.trans h2, h'⟩
  obtain ⟨f, hf, hf'⟩ := exists_injective_of_step hcount' hrest hstep ⟨Subset.rfl, Subset.rfl, h⟩
  refine ⟨range fun m : D ↦ ((m : M), f m), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact m.2
  · rintro _ ⟨m, rfl⟩
    exact (hf' m).1
  · rintro _ ⟨m, rfl⟩
    exact (hf' m).2.2.2
  · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ he
    rw [Subtype.ext (show (m : M) = m' from he)]
  · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ he
    rw [hf (show f m = f m' from he)]
  · ext m
    simp

/-- **The theorem of Podewski and Steffens.** If `D` is countable, then `D` can be matched into `R`
if and only if the graph is unobstructed. This is Theorem 4.4 of arXiv:2301.10312. -/
theorem isEspousable_iff_isUnobstructed_of_countable (hD : D.Countable) :
    IsEspousable r D R ↔ IsUnobstructed r D R :=
  isEspousable_iff_isUnobstructed fun _ _ ↦ hD.mono fun _ hm ↦ hm.1

end TopComb.InfiniteMatchings
