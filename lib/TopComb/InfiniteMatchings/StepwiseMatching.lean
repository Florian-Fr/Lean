module

public import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Infix
import Mathlib.Order.Zorn

/-!
# Matchings of infinite bipartite graphs, constructed one vertex after the other

Consider a bipartite graph with sides `M` and `W` and edge relation `r`, and a property `P D R` of
its induced subgraphs with sides `D ⊆ M` and `R ⊆ W` such that

* from a subgraph with property `P`, every vertex of `D` can be removed together with a suitable
  neighbour in `R` such that property `P` is preserved;
* property `P` passes to a subgraph with sides `D' ⊆ D` and `R' ⊆ R` if no vertex of `D'` is
  adjacent to a vertex of `R \ R'`.

If every vertex of `W` has countably many neighbours, then the first side of every subgraph with
property `P` can be matched into the second.

The proof is the argument of R. Aharoni and H. Guo for tight matrices and for unobstructed graphs.
Removing pairs one after the other, one obtains in countably many steps a matching such that all
neighbours of the used vertices of `W` are matched. The rest of the graph has property `P`, by the
second condition, and Zorn's lemma finishes the proof.

## Main results

* `TopComb.InfiniteMatchings.exists_injective_of_step`.

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
-/

@[expose] public section

namespace TopComb.InfiniteMatchings

open Set

variable {M W : Type*}

/-- The set `F` of pairs is a matching of the bipartite graph with edge relation `r` and sides `D`
and `R`, and `D`-neighbours of matched vertices of `R` are matched. -/
private structure IsClosedMatching (r : M → W → Prop) (D : Set M) (R : Set W)
    (F : Set (M × W)) : Prop where
  fst_mem : ∀ p ∈ F, p.1 ∈ D
  snd_mem : ∀ p ∈ F, p.2 ∈ R
  rel : ∀ p ∈ F, r p.1 p.2
  injOn_fst : InjOn Prod.fst F
  injOn_snd : InjOn Prod.snd F
  closed : ∀ p ∈ F, ∀ m ∈ D, r m p.2 → m ∈ Prod.fst '' F

/-- The list `L` consists of the pairs of a matching, and the graph that remains when the vertices
of the pairs are removed has property `P`. -/
private structure IsGoodList (r : M → W → Prop) (P : Set M → Set W → Prop) (D : Set M)
    (R : Set W) (L : List (M × W)) : Prop where
  fst_mem : ∀ p ∈ L, p.1 ∈ D
  snd_mem : ∀ p ∈ L, p.2 ∈ R
  rel : ∀ p ∈ L, r p.1 p.2
  injOn_fst : InjOn Prod.fst {p | p ∈ L}
  injOn_snd : InjOn Prod.snd {p | p ∈ L}
  rest : P (D \ Prod.fst '' {p | p ∈ L}) (R \ Prod.snd '' {p | p ∈ L})

variable {r : M → W → Prop} {P : Set M → Set W → Prop} {D : Set M} {R : Set W}

private theorem IsGoodList.exists_extension
    (hstep : ∀ D R, P D R → ∀ m ∈ D, ∃ w ∈ R, r m w ∧ P (D \ {m}) (R \ {w}))
    {L : List (M × W)} (hL : IsGoodList r P D R L) (m : M) (hm : m ∈ D) :
    ∃ L', IsGoodList r P D R L' ∧ L <+: L' ∧ m ∈ Prod.fst '' {p | p ∈ L'} := by
  by_cases h : m ∈ Prod.fst '' {p | p ∈ L}
  · exact ⟨L, hL, List.prefix_rfl, h⟩
  obtain ⟨w, hw, hrw, hP⟩ := hstep _ _ hL.rest m ⟨hm, h⟩
  have hset : {p | p ∈ L ++ [(m, w)]} = insert (m, w) {p | p ∈ L} := by
    ext p
    simp [or_comm]
  refine ⟨L ++ [(m, w)], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, List.prefix_append _ _, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hL.fst_mem p hp
    · rw [List.mem_singleton.1 hp]
      exact hm
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hL.snd_mem p hp
    · rw [List.mem_singleton.1 hp]
      exact hw.1
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hL.rel p hp
    · rw [List.mem_singleton.1 hp]
      exact hrw
  · rw [hset, injOn_insert (fun h' ↦ h ⟨_, h', rfl⟩)]
    exact ⟨hL.injOn_fst, h⟩
  · rw [hset, injOn_insert (fun h' ↦ hw.2 ⟨_, h', rfl⟩)]
    exact ⟨hL.injOn_snd, hw.2⟩
  · rw [hset, image_insert_eq, image_insert_eq]
    convert hP using 1
    · ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      tauto
    · ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      tauto
  · exact ⟨(m, w), by simp, rfl⟩

/-- Every vertex of `D` is matched by a closed matching. -/
private theorem exists_isClosedMatching (hcount : ∀ w, {m | r m w}.Countable)
    (hstep : ∀ D R, P D R → ∀ m ∈ D, ∃ w ∈ R, r m w ∧ P (D \ {m}) (R \ {w}))
    (h : P D R) (m₀ : M) (hm₀ : m₀ ∈ D) :
    ∃ F, IsClosedMatching r D R F ∧ m₀ ∈ Prod.fst '' F := by
  classical
  have : Nonempty M := ⟨m₀⟩
  choose e he using fun w ↦ countable_iff_exists_subset_range.1 (hcount w)
  have hnil : IsGoodList r P D R [] := by
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simpa using h⟩
  obtain ⟨L₀, hL₀, -, hmL₀⟩ := hnil.exists_extension hstep m₀ hm₀
  have key : ∀ (n : ℕ) (L : {L // IsGoodList r P D R L}), ∃ L' : {L // IsGoodList r P D R L},
      L.1 <+: L'.1 ∧ ∀ p, L.1[n.unpair.1]? = some p → e p.2 n.unpair.2.unpair.1 ∈ D →
        e p.2 n.unpair.2.unpair.1 ∈ Prod.fst '' {q | q ∈ L'.1} := by
    intro n L
    cases hp : L.1[n.unpair.1]? with
    | none => exact ⟨L, List.prefix_rfl, by simp⟩
    | some p =>
      by_cases hD : e p.2 n.unpair.2.unpair.1 ∈ D
      · obtain ⟨L', hL', hpre, hmem⟩ := L.2.exists_extension hstep _ hD
        refine ⟨⟨L', hL'⟩, hpre, fun q hq _ ↦ ?_⟩
        cases hq
        exact hmem
      · refine ⟨L, List.prefix_rfl, fun q hq hq' ↦ ?_⟩
        cases hq
        exact absurd hq' hD
  choose next hnext hnext' using key
  let s : ℕ → {L // IsGoodList r P D R L} := fun n ↦ Nat.rec ⟨L₀, hL₀⟩ next n
  have hs : ∀ n, s (n + 1) = next n (s n) := fun _ ↦ rfl
  have hpre : ∀ a b, a ≤ b → (s a).1 <+: (s b).1 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ b _ ih => exact ih.trans (hs b ▸ hnext b (s b))
  let F : Set (M × W) := {p | ∃ n, p ∈ (s n).1}
  have hF : ∀ p ∈ F, ∀ q ∈ F, ∃ n, p ∈ (s n).1 ∧ q ∈ (s n).1 := by
    rintro p ⟨a, ha⟩ q ⟨b, hb⟩
    exact ⟨max a b, (hpre _ _ (le_max_left a b)).subset ha,
      (hpre _ _ (le_max_right a b)).subset hb⟩
  refine ⟨F, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro p ⟨n, hn⟩
    exact (s n).2.fst_mem p hn
  · rintro p ⟨n, hn⟩
    exact (s n).2.snd_mem p hn
  · rintro p ⟨n, hn⟩
    exact (s n).2.rel p hn
  · intro p hp q hq hpq
    obtain ⟨n, hn, hn'⟩ := hF p hp q hq
    exact (s n).2.injOn_fst hn hn' hpq
  · intro p hp q hq hpq
    obtain ⟨n, hn, hn'⟩ := hF p hp q hq
    exact (s n).2.injOn_snd hn hn' hpq
  · rintro p ⟨N, hN⟩ m hm hr
    obtain ⟨b, rfl⟩ := he p.2 hr
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hN
    let n := Nat.pair a (Nat.pair b N)
    have hNn : N ≤ n := (Nat.right_le_pair b N).trans (Nat.right_le_pair a _)
    have hget : (s n).1[a]? = some p := by
      obtain ⟨t, ht⟩ := hpre N n hNn
      have hlt : a < (s N).1.length := (List.getElem?_eq_some_iff.1 ha).1
      rw [← ht, List.getElem?_append_left hlt, ha]
    have := hnext' n (s n) p (by simpa [n] using hget) (by simpa [n] using hm)
    obtain ⟨q, hq, hq'⟩ := this
    exact ⟨q, ⟨n + 1, hq⟩, by simpa [n] using hq'⟩
  · obtain ⟨p, hp, rfl⟩ := hmL₀
    exact ⟨p, ⟨0, hp⟩, rfl⟩

/-- **Matchings constructed step by step.** Let `P D R` be a property of the induced subgraphs of a
bipartite graph, with sides `D ⊆ M` and `R ⊆ W`, such that every vertex `m ∈ D` can be removed
together with a suitable neighbour in `R`, and such that `P` passes to subgraphs with sides
`D' ⊆ D` and `R' ⊆ R` if no vertex of `D'` is adjacent to a vertex of `R \ R'`. If every vertex of
`W` has countably many neighbours, then `D` can be matched into `R` whenever `P D R` holds. This is
the common argument of Sections 3.2 and 4 of arXiv:2301.10312. -/
theorem exists_injective_of_step (hcount : ∀ w, {m | r m w}.Countable)
    (hrest : ∀ D D' R R', D' ⊆ D → R' ⊆ R → (∀ m ∈ D', ∀ w ∈ R \ R', ¬ r m w) → P D R → P D' R')
    (hstep : ∀ D R, P D R → ∀ m ∈ D, ∃ w ∈ R, r m w ∧ P (D \ {m}) (R \ {w}))
    (h : P D R) :
    ∃ f : D → W, Function.Injective f ∧ ∀ m : D, f m ∈ R ∧ r m (f m) := by
  obtain ⟨F, hF⟩ : ∃ F, Maximal (IsClosedMatching r D R) F := by
    refine zorn_subset {F | IsClosedMatching r D R F} fun c hc hchain ↦
      ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun F hF ↦ subset_sUnion_of_mem hF⟩
    · rintro p ⟨F, hF, hp⟩
      exact (hc hF).fst_mem p hp
    · rintro p ⟨F, hF, hp⟩
      exact (hc hF).snd_mem p hp
    · rintro p ⟨F, hF, hp⟩
      exact (hc hF).rel p hp
    · rintro p ⟨F, hF, hp⟩ q ⟨F', hF', hq⟩ hpq
      rcases hchain.total hF hF' with h | h
      · exact (hc hF').injOn_fst (h hp) hq hpq
      · exact (hc hF).injOn_fst hp (h hq) hpq
    · rintro p ⟨F, hF, hp⟩ q ⟨F', hF', hq⟩ hpq
      rcases hchain.total hF hF' with h | h
      · exact (hc hF').injOn_snd (h hp) hq hpq
      · exact (hc hF).injOn_snd hp (h hq) hpq
    · rintro p ⟨F, hF, hp⟩ m hm hr
      exact image_mono (subset_sUnion_of_mem hF) ((hc hF).closed p hp m hm hr)
  have hcover : ∀ m ∈ D, m ∈ Prod.fst '' F := by
    by_contra! hne
    obtain ⟨m₀, hm₀, hm₀F⟩ := hne
    have hP : P (D \ Prod.fst '' F) (R \ Prod.snd '' F) := by
      refine hrest D _ R _ sdiff_subset sdiff_subset ?_ h
      rintro m ⟨hm, hmF⟩ w ⟨hw, hw'⟩ hr
      obtain ⟨p, hp, rfl⟩ : w ∈ Prod.snd '' F := by
        by_contra hwF
        exact hw' ⟨hw, hwF⟩
      exact hmF (hF.prop.closed p hp m hm hr)
    obtain ⟨F', hF', hm₀F'⟩ := exists_isClosedMatching hcount hstep hP m₀ ⟨hm₀, hm₀F⟩
    have hunion : IsClosedMatching r D R (F ∪ F') := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro p (hp | hp)
        · exact hF.prop.fst_mem p hp
        · exact (hF'.fst_mem p hp).1
      · rintro p (hp | hp)
        · exact hF.prop.snd_mem p hp
        · exact (hF'.snd_mem p hp).1
      · rintro p (hp | hp)
        · exact hF.prop.rel p hp
        · exact hF'.rel p hp
      · rintro p (hp | hp) q (hq | hq) hpq
        · exact hF.prop.injOn_fst hp hq hpq
        · exact absurd ⟨p, hp, hpq⟩ (hF'.fst_mem q hq).2
        · exact absurd ⟨q, hq, hpq.symm⟩ (hF'.fst_mem p hp).2
        · exact hF'.injOn_fst hp hq hpq
      · rintro p (hp | hp) q (hq | hq) hpq
        · exact hF.prop.injOn_snd hp hq hpq
        · exact absurd ⟨p, hp, hpq⟩ (hF'.snd_mem q hq).2
        · exact absurd ⟨q, hq, hpq.symm⟩ (hF'.snd_mem p hp).2
        · exact hF'.injOn_snd hp hq hpq
      · rw [image_union]
        rintro p (hp | hp) m hm hr
        · exact Or.inl (hF.prop.closed p hp m hm hr)
        · by_cases hmF : m ∈ Prod.fst '' F
          · exact Or.inl hmF
          · exact Or.inr (hF'.closed p hp m ⟨hm, hmF⟩ hr)
    exact hm₀F (image_mono (subset_union_right.trans (hF.le_of_ge hunion subset_union_left))
      hm₀F')
  choose g hg hg' using fun m : D ↦ hcover m m.2
  refine ⟨fun m ↦ (g m).2, fun m m' hmm ↦ ?_, fun m ↦ ⟨hF.prop.snd_mem _ (hg m), ?_⟩⟩
  · have := hF.prop.injOn_snd (hg m) (hg m') hmm
    exact Subtype.ext (by rw [← hg' m, ← hg' m', this])
  · have := hF.prop.rel _ (hg m)
    rwa [hg' m] at this

end TopComb.InfiniteMatchings
