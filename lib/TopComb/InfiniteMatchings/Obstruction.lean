module

public import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Prod
import Mathlib.Order.Zorn

/-!
# Obstructions to matchings in infinite bipartite graphs

A bipartite graph is given by its sides `D : Set M` and `R : Set W` and a relation
`r : M → W → Prop`; the edges are the pairs `(m, w) ∈ D ×ˢ R` with `r m w`. It is *espousable* if a
matching covers `D`. For infinite graphs K.-P. Podewski and K. Steffens introduced the following
obstruction: a matching `F` whose vertices in `R` are all neighbours of its vertices in `D` (a
*wave*), such that every other matching of the same vertices of `D` uses the same vertices of `R`
(the wave is *critical*), and one more vertex `a ∈ D` all of whose neighbours belong to `F`.

This module contains the definitions, the statement that espousable graphs are unobstructed, and the
decomposition of an unobstructed graph into a critical wave and a graph without nonempty critical
waves, in which every vertex of `D` has a neighbour. The theorem of Podewski and Steffens is in
`TopComb.InfiniteMatchings.PodewskiSteffens`.

## Main definitions

* `TopComb.InfiniteMatchings.IsMatching`, `TopComb.InfiniteMatchings.IsEspousable`,
  `TopComb.InfiniteMatchings.IsWave`, `TopComb.InfiniteMatchings.IsCriticalWave`,
  `TopComb.InfiniteMatchings.IsImpediment`, `TopComb.InfiniteMatchings.IsObstruction`,
  `TopComb.InfiniteMatchings.IsUnobstructed`.

## Main results

* `TopComb.InfiniteMatchings.IsEspousable.isUnobstructed`.
* `TopComb.InfiniteMatchings.not_isObstructed_of_isCritical`.

## References

* R. Aharoni, H. Guo, *Tight infinite matrices*,
  [arXiv:2301.10312](https://arxiv.org/abs/2301.10312)
* K.-P. Podewski, K. Steffens, *Injective choice functions for countable families*, J. Combin.
  Theory Ser. B 21 (1976), 40–46
-/

@[expose] public section

namespace TopComb.InfiniteMatchings

open Set

variable {M W : Type*}

/-! ### Definitions -/

/-- The set `F` of pairs is a matching of the bipartite graph with sides `D` and `R` and edge
relation `r`. -/
structure IsMatching (r : M → W → Prop) (D : Set M) (R : Set W) (F : Set (M × W)) : Prop where
  /-- The first vertices of the edges are in `D`. -/
  fst_mem : ∀ p ∈ F, p.1 ∈ D
  /-- The second vertices of the edges are in `R`. -/
  snd_mem : ∀ p ∈ F, p.2 ∈ R
  /-- The pairs are edges. -/
  rel : ∀ p ∈ F, r p.1 p.2
  /-- Different edges have different first vertices. -/
  injOn_fst : InjOn Prod.fst F
  /-- Different edges have different second vertices. -/
  injOn_snd : InjOn Prod.snd F

/-- A bipartite graph with sides `D` and `R` is *espousable* if it has a matching that covers `D`
(arXiv:2301.10312, Definition 4.1). -/
def IsEspousable (r : M → W → Prop) (D : Set M) (R : Set W) : Prop :=
  ∃ F, IsMatching r D R F ∧ Prod.fst '' F = D

/-- The set of neighbours in `R` of the vertices of `X`. -/
def neighbors (r : M → W → Prop) (R : Set W) (X : Set M) : Set W :=
  {w | w ∈ R ∧ ∃ m ∈ X, r m w}

/-- A matching `F` is a *wave* if the neighbours of the vertices of `F` in `D` are the vertices of
`F` in `R` (arXiv:2301.10312, Definition 4.3 (1)). -/
def IsWave (r : M → W → Prop) (D : Set M) (R : Set W) (F : Set (M × W)) : Prop :=
  IsMatching r D R F ∧ neighbors r R (Prod.fst '' F) = Prod.snd '' F

/-- A wave `F` is *critical* if every matching of the vertices of `F` in `D` uses the same vertices
in `R` as `F` (arXiv:2301.10312, Definition 4.3 (2)). -/
def IsCriticalWave (r : M → W → Prop) (D : Set M) (R : Set W) (F : Set (M × W)) : Prop :=
  IsWave r D R F ∧
    ∀ K, IsMatching r D R K → Prod.fst '' K = Prod.fst '' F → Prod.snd '' K = Prod.snd '' F

/-- A pair `(F, a)` is an *impediment* if `F` is a wave and `a` is a vertex of `D` that is not
covered by `F` and all of whose neighbours are covered by `F` (arXiv:2301.10312, Definition
4.3 (3)). -/
def IsImpediment (r : M → W → Prop) (D : Set M) (R : Set W) (F : Set (M × W)) (a : M) : Prop :=
  IsWave r D R F ∧ a ∈ D \ Prod.fst '' F ∧ neighbors r R {a} ⊆ Prod.snd '' F

/-- An impediment `(F, a)` is a *Podewski–Steffens obstruction* if `F` is critical
(arXiv:2301.10312, Definition 4.3 (4)). -/
def IsObstruction (r : M → W → Prop) (D : Set M) (R : Set W) (F : Set (M × W)) (a : M) : Prop :=
  IsImpediment r D R F a ∧ IsCriticalWave r D R F

/-- A bipartite graph is *unobstructed* if it has no Podewski–Steffens obstruction
(arXiv:2301.10312, Section 4). -/
def IsUnobstructed (r : M → W → Prop) (D : Set M) (R : Set W) : Prop :=
  ¬ ∃ F a, IsObstruction r D R F a

variable {r : M → W → Prop} {D : Set M} {R : Set W} {X Y : Set M}

theorem neighbors_mono (h : X ⊆ Y) : neighbors r R X ⊆ neighbors r R Y :=
  fun _ ⟨hw, m, hm, hr⟩ ↦ ⟨hw, m, h hm, hr⟩

/-- If a vertex `a` of an unobstructed graph belongs to `D`, then it has a neighbour. -/
theorem IsUnobstructed.neighbors_nonempty (h : IsUnobstructed r D R) {a : M} (ha : a ∈ D) :
    (neighbors r R {a}).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hwave : IsWave r D R ∅ :=
    ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, by simp [neighbors]⟩
  refine h ⟨∅, a, ⟨hwave, by simpa using ha, by simp [hne]⟩, hwave, fun K _ hK ↦ ?_⟩
  rw [image_empty, image_eq_empty] at hK
  rw [hK]

/-! ### Matchings and critical sets in terms of functions -/

/-- The function `f` is a matching of the set `X` into `R`. -/
structure IsMatchingOn (r : M → W → Prop) (R : Set W) (X : Set M) (f : M → W) : Prop where
  /-- The function is injective on `X`. -/
  injOn : InjOn f X
  /-- The vertices are mapped into `R`. -/
  mem : ∀ m ∈ X, f m ∈ R
  /-- Every vertex is adjacent to its image. -/
  rel : ∀ m ∈ X, r m (f m)

/-- The set `X` is *critical*: it can be matched into `R`, and every such matching covers all
neighbours of `X`. -/
def IsCritical (r : M → W → Prop) (R : Set W) (X : Set M) : Prop :=
  (∃ f, IsMatchingOn r R X f) ∧ ∀ f, IsMatchingOn r R X f → neighbors r R X ⊆ f '' X

/-- Obstructions in terms of critical sets: a critical set `X ⊆ D` and a further vertex `a` of `D`
all of whose neighbours are neighbours of `X`. -/
def IsObstructed (r : M → W → Prop) (D : Set M) (R : Set W) : Prop :=
  ∃ X ⊆ D, IsCritical r R X ∧ ∃ a ∈ D \ X, neighbors r R {a} ⊆ neighbors r R X

theorem IsMatchingOn.mono {f : M → W} (hf : IsMatchingOn r R Y f) (h : X ⊆ Y) :
    IsMatchingOn r R X f :=
  ⟨hf.injOn.mono h, fun m hm ↦ hf.mem m (h hm), fun m hm ↦ hf.rel m (h hm)⟩

theorem IsMatchingOn.image_subset {f : M → W} (hf : IsMatchingOn r R X f) :
    f '' X ⊆ neighbors r R X := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨hf.mem m hm, m, hm, hf.rel m hm⟩

theorem IsCritical.image_eq (hX : IsCritical r R X) {f : M → W} (hf : IsMatchingOn r R X f) :
    f '' X = neighbors r R X :=
  hf.image_subset.antisymm (hX.2 f hf)

/-- The graph of a matching function is a matching. -/
theorem IsMatchingOn.isMatching {f : M → W} (hf : IsMatchingOn r R X f) (hX : X ⊆ D) :
    IsMatching r D R (graphOn f X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact hX hm
  · rintro _ ⟨m, hm, rfl⟩
    exact hf.mem m hm
  · rintro _ ⟨m, hm, rfl⟩
    exact hf.rel m hm
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ h
    rw [show m = m' from h]
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ h
    rw [hf.injOn hm hm' h]

/-- Every matching is the graph of a matching function. -/
theorem IsMatching.exists_isMatchingOn [Nonempty W] {F : Set (M × W)} (hF : IsMatching r D R F) :
    ∃ f, IsMatchingOn r R (Prod.fst '' F) f ∧ f '' (Prod.fst '' F) = Prod.snd '' F := by
  obtain ⟨f, hf⟩ := exists_eq_graphOn_image_fst.2 hF.injOn_fst
  have hmem : ∀ m ∈ Prod.fst '' F, (m, f m) ∈ F := fun m hm ↦ by
    rw [hf]
    exact ⟨m, hm, rfl⟩
  refine ⟨f, ⟨fun m hm m' hm' h ↦ ?_, fun m hm ↦ hF.snd_mem _ (hmem m hm),
    fun m hm ↦ hF.rel _ (hmem m hm)⟩, ?_⟩
  · exact congrArg Prod.fst (hF.injOn_snd (hmem m hm) (hmem m' hm') h)
  · conv_rhs => rw [hf]
    rw [image_snd_graphOn]

theorem isCriticalWave_iff [Nonempty W] {F : Set (M × W)} (hF : IsMatching r D R F) :
    IsCriticalWave r D R F ↔ IsCritical r R (Prod.fst '' F) := by
  obtain ⟨f, hf, hfF⟩ := hF.exists_isMatchingOn
  have hD : Prod.fst '' F ⊆ D := image_subset_iff.2 hF.fst_mem
  constructor
  · rintro ⟨⟨-, hw⟩, hc⟩
    refine ⟨⟨f, hf⟩, fun g hg ↦ ?_⟩
    have := hc _ (hg.isMatching hD) (image_fst_graphOn _ _)
    rw [image_snd_graphOn] at this
    rw [hw, this]
  · intro h
    refine ⟨⟨hF, by rw [← h.image_eq hf, hfF]⟩, fun K hK hKF ↦ ?_⟩
    obtain ⟨g, hg, hgK⟩ := hK.exists_isMatchingOn
    rw [hKF] at hg hgK
    rw [← hgK, h.image_eq hg, ← h.image_eq hf, hfF]

/-- The two descriptions of obstructions agree. -/
theorem isUnobstructed_iff [Nonempty W] : IsUnobstructed r D R ↔ ¬ IsObstructed r D R := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨F, a, ⟨⟨hF, hw⟩, ha, haF⟩, hc⟩
    exact ⟨Prod.fst '' F, image_subset_iff.2 hF.fst_mem, (isCriticalWave_iff hF).1 hc, a, ha,
      by rwa [hw]⟩
  · rintro ⟨X, hXD, hX, a, ha, haX⟩
    obtain ⟨f, hf⟩ := hX.1
    have hF := hf.isMatching hXD
    have hc : IsCriticalWave r D R (graphOn f X) := by
      rw [isCriticalWave_iff hF, image_fst_graphOn]
      exact hX
    refine ⟨graphOn f X, a, ⟨hc.1, by rwa [image_fst_graphOn], ?_⟩, hc⟩
    rwa [image_snd_graphOn, hX.image_eq hf]

/-- Espousable graphs are unobstructed (arXiv:2301.10312, Section 4). -/
theorem IsEspousable.isUnobstructed (h : IsEspousable r D R) : IsUnobstructed r D R := by
  intro hob
  have : Nonempty W := by
    obtain ⟨F, hF, hFD⟩ := h
    obtain ⟨_, a, ⟨_, ha, _⟩, _⟩ := hob
    obtain ⟨p, -⟩ := hFD.symm.subset ha.1
    exact ⟨p.2⟩
  refine isUnobstructed_iff.2 ?_ hob
  rintro ⟨X, hXD, hX, a, ha, haX⟩
  obtain ⟨F, hF, hFD⟩ := h
  obtain ⟨f, hf, -⟩ := hF.exists_isMatchingOn
  rw [hFD] at hf
  obtain ⟨x, hx, hxa⟩ := hX.2 f (hf.mono hXD) (haX ⟨hf.mem a ha.1, a, rfl, hf.rel a ha.1⟩)
  exact ha.2 (hf.injOn (hXD hx) ha.1 hxa ▸ hx)

/-! ### Critical sets in the rest of a graph -/

/-- The union of a critical set `X` and a set that is critical in the rest of the graph, where `X`
and its neighbours are removed, is critical. -/
theorem IsCritical.union (hX : IsCritical r R X) (hdisj : Disjoint X Y)
    (hY : IsCritical r (R \ neighbors r R X) Y) : IsCritical r R (X ∪ Y) := by
  classical
  obtain ⟨f, hf⟩ := hX.1
  obtain ⟨g, hg⟩ := hY.1
  refine ⟨⟨fun m ↦ if m ∈ X then f m else g m, ?_, ?_, ?_⟩, fun k hk ↦ ?_⟩
  · have hne : ∀ m ∈ X, ∀ m' ∈ Y, f m ≠ g m' := fun m hm m' hm' h ↦
      (hg.mem m' hm').2 (h ▸ hf.image_subset ⟨m, hm, rfl⟩)
    intro m hm m' hm' h
    by_cases h1 : m ∈ X <;> by_cases h2 : m' ∈ X
    · simp only [h1, h2, ite_true] at h
      exact hf.injOn h1 h2 h
    · simp only [h1, h2, ite_true, ite_false] at h
      exact absurd h (hne m h1 m' (hm'.resolve_left h2))
    · simp only [h1, h2, ite_true, ite_false] at h
      exact absurd h.symm (hne m' h2 m (hm.resolve_left h1))
    · simp only [h1, h2, ite_false] at h
      exact hg.injOn (hm.resolve_left h1) (hm'.resolve_left h2) h
  · intro m hm
    by_cases h1 : m ∈ X
    · simpa [h1] using hf.mem m h1
    · simpa [h1] using (hg.mem m (hm.resolve_left h1)).1
  · intro m hm
    by_cases h1 : m ∈ X
    · simpa [h1] using hf.rel m h1
    · simpa [h1] using hg.rel m (hm.resolve_left h1)
  · have hkX := hX.2 k (hk.mono subset_union_left)
    have hkY : IsMatchingOn r (R \ neighbors r R X) Y k := by
      refine ⟨hk.injOn.mono subset_union_right, fun m hm ↦ ⟨hk.mem m (Or.inr hm), fun h ↦ ?_⟩,
        fun m hm ↦ hk.rel m (Or.inr hm)⟩
      obtain ⟨x, hx, hxm⟩ := hkX h
      exact disjoint_left.1 hdisj hx (hk.injOn (Or.inl hx) (Or.inr hm) hxm ▸ hm)
    rintro w ⟨hw, m, hm, hr⟩
    by_cases hwX : w ∈ neighbors r R X
    · exact image_mono subset_union_left (hkX hwX)
    · rcases hm with hm | hm
      · exact absurd ⟨hw, m, hm, hr⟩ hwX
      · exact image_mono subset_union_right (hY.2 k hkY ⟨⟨hw, hwX⟩, m, hm, hr⟩)

/-- The empty set is the only critical set, and every vertex of `D` has a neighbour. -/
structure IsReduced (r : M → W → Prop) (D : Set M) (R : Set W) : Prop where
  /-- There are no nonempty critical sets. -/
  eq_empty : ∀ X ⊆ D, IsCritical r R X → X = ∅
  /-- Every vertex of `D` has a neighbour. -/
  nonempty : ∀ a ∈ D, (neighbors r R {a}).Nonempty

/-- An unobstructed graph has a critical set such that the rest of the graph is reduced. -/
theorem exists_isCritical_isReduced [Nonempty W] (h : ¬ IsObstructed r D R) :
    ∃ X ⊆ D, IsCritical r R X ∧ IsReduced r (D \ X) (R \ neighbors r R X) := by
  obtain ⟨F, hF⟩ : ∃ F, Maximal (fun F ↦ IsMatching r D R F ∧ IsCritical r R (Prod.fst '' F))
      F := by
    refine zorn_subset {F | IsMatching r D R F ∧ IsCritical r R (Prod.fst '' F)}
      fun c hc hchain ↦ ?_
    have hmat : IsMatching r D R (⋃₀ c) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro p ⟨F, hF, hp⟩
        exact (hc hF).1.fst_mem p hp
      · rintro p ⟨F, hF, hp⟩
        exact (hc hF).1.snd_mem p hp
      · rintro p ⟨F, hF, hp⟩
        exact (hc hF).1.rel p hp
      · rintro p ⟨F, hF, hp⟩ q ⟨F', hF', hq⟩ hpq
        rcases hchain.total hF hF' with h | h
        · exact (hc hF').1.injOn_fst (h hp) hq hpq
        · exact (hc hF).1.injOn_fst hp (h hq) hpq
      · rintro p ⟨F, hF, hp⟩ q ⟨F', hF', hq⟩ hpq
        rcases hchain.total hF hF' with h | h
        · exact (hc hF').1.injOn_snd (h hp) hq hpq
        · exact (hc hF).1.injOn_snd hp (h hq) hpq
    refine ⟨⋃₀ c, ⟨hmat, ?_, ?_⟩, fun F hF ↦ subset_sUnion_of_mem hF⟩
    · obtain ⟨f, hf, -⟩ := hmat.exists_isMatchingOn
      exact ⟨f, hf⟩
    · rintro f hf w ⟨hw, _, ⟨p, ⟨F, hF, hp⟩, rfl⟩, hr⟩
      have hsub : Prod.fst '' F ⊆ Prod.fst '' ⋃₀ c := image_mono (subset_sUnion_of_mem hF)
      exact image_mono hsub ((hc hF).2.2 f (hf.mono hsub) ⟨hw, p.1, ⟨p, hp, rfl⟩, hr⟩)
  obtain ⟨hFm, hFc⟩ := hF.prop
  have hFD : Prod.fst '' F ⊆ D := image_subset_iff.2 hFm.fst_mem
  refine ⟨Prod.fst '' F, hFD, hFc, fun X hX hXc ↦ ?_, fun a ha ↦ ?_⟩
  · have hdisj : Disjoint (Prod.fst '' F) X := disjoint_left.2 fun m hm hm' ↦ (hX hm').2 hm
    have hc := hFc.union hdisj hXc
    obtain ⟨f, hf, hfF⟩ := hFm.exists_isMatchingOn
    obtain ⟨g, hg⟩ := hXc.1
    have hgm := hg.isMatching hX
    have hu : IsMatching r D R (F ∪ graphOn g X) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro p (hp | hp)
        · exact hFm.fst_mem p hp
        · exact (hgm.fst_mem p hp).1
      · rintro p (hp | hp)
        · exact hFm.snd_mem p hp
        · exact (hgm.snd_mem p hp).1
      · rintro p (hp | hp)
        · exact hFm.rel p hp
        · exact hgm.rel p hp
      · rintro p (hp | hp) q (hq | hq) hpq
        · exact hFm.injOn_fst hp hq hpq
        · exact absurd ⟨p, hp, hpq⟩ (hgm.fst_mem q hq).2
        · exact absurd ⟨q, hq, hpq.symm⟩ (hgm.fst_mem p hp).2
        · exact hgm.injOn_fst hp hq hpq
      · have hsub : Prod.snd '' F ⊆ neighbors r R (Prod.fst '' F) := hfF ▸ hf.image_subset
        rintro p (hp | hp) q (hq | hq) hpq
        · exact hFm.injOn_snd hp hq hpq
        · exact absurd (hsub ⟨p, hp, hpq⟩) (hgm.snd_mem q hq).2
        · exact absurd (hsub ⟨q, hq, hpq.symm⟩) (hgm.snd_mem p hp).2
        · exact hgm.injOn_snd hp hq hpq
    have hle := hF.le_of_ge (y := F ∪ graphOn g X)
      ⟨hu, by rwa [image_union, image_fst_graphOn]⟩ subset_union_left
    refine eq_empty_of_forall_notMem fun m hm ↦ (hX hm).2 ?_
    exact ⟨(m, g m), hle (Or.inr ⟨m, hm, rfl⟩), rfl⟩
  · by_contra hne
    refine h ⟨Prod.fst '' F, hFD, hFc, a, ha, fun w hw ↦ ?_⟩
    by_contra hw'
    exact hne ⟨w, ⟨hw.1, hw'⟩, hw.2⟩

/-- If the rest of a graph after the removal of a critical set and its neighbours is reduced, then
the graph is unobstructed. -/
theorem not_isObstructed_of_isReduced (hX : IsCritical r R X)
    (h : IsReduced r (D \ X) (R \ neighbors r R X)) : ¬ IsObstructed r D R := by
  classical
  rintro ⟨Y, hYD, hY, a, ha, haY⟩
  obtain ⟨k, hk⟩ := hY.1
  have hkY := hY.image_eq hk
  -- The vertices of `Y` that are matched outside the neighbours of `X` form a critical set.
  have hempty : {y ∈ Y | k y ∉ neighbors r R X} = ∅ := by
    refine h.eq_empty _ (fun y hy ↦ ⟨hYD hy.1, fun hyX ↦ hy.2 ?_⟩) ⟨⟨k, ?_⟩, fun l hl ↦ ?_⟩
    · exact ⟨hk.mem y hy.1, y, hyX, hk.rel y hy.1⟩
    · exact ⟨hk.injOn.mono fun y hy ↦ hy.1, fun y hy ↦ ⟨hk.mem y hy.1, hy.2⟩,
        fun y hy ↦ hk.rel y hy.1⟩
    · have hne : ∀ y ∈ {y ∈ Y | k y ∉ neighbors r R X}, ∀ y' ∈ Y, k y' ∈ neighbors r R X →
          l y ≠ k y' := fun y hy y' _ hy' he ↦ (hl.mem y hy).2 (he ▸ hy')
      have hl' : IsMatchingOn r R Y fun y ↦ if k y ∈ neighbors r R X then k y else l y := by
        refine ⟨fun y hy y' hy' he ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · by_cases h1 : k y ∈ neighbors r R X <;> by_cases h2 : k y' ∈ neighbors r R X
          · simp only [h1, h2, ite_true] at he
            exact hk.injOn hy hy' he
          · simp only [h1, h2, ite_true, ite_false] at he
            exact absurd he.symm (hne y' ⟨hy', h2⟩ y hy h1)
          · simp only [h1, h2, ite_true, ite_false] at he
            exact absurd he (hne y ⟨hy, h1⟩ y' hy' h2)
          · simp only [h1, h2, ite_false] at he
            exact hl.injOn ⟨hy, h1⟩ ⟨hy', h2⟩ he
        · by_cases h1 : k y ∈ neighbors r R X
          · simpa [h1] using hk.mem y hy
          · simpa [h1] using (hl.mem y ⟨hy, h1⟩).1
        · by_cases h1 : k y ∈ neighbors r R X
          · simpa [h1] using hk.rel y hy
          · simpa [h1] using hl.rel y ⟨hy, h1⟩
      rintro w ⟨hw, y, hy, hr⟩
      obtain ⟨y', hy', rfl⟩ := hY.2 _ hl' ⟨hw.1, y, hy.1, hr⟩
      by_cases h1 : k y' ∈ neighbors r R X
      · simp only [h1, ite_true] at hw
        exact absurd h1 hw.2
      · simp only [h1, ite_false]
        exact ⟨y', ⟨hy', h1⟩, rfl⟩
  have hsub : neighbors r R Y ⊆ neighbors r R X := by
    rw [← hkY]
    rintro _ ⟨y, hy, rfl⟩
    by_contra hy'
    exact (hempty ▸ (⟨hy, hy'⟩ : y ∈ {y ∈ Y | k y ∉ neighbors r R X}) : y ∈ (∅ : Set M))
  have hmem : ∀ z ∈ D, neighbors r R {z} ⊆ neighbors r R Y → z ∈ X := by
    intro z hz hzY
    by_contra hzX
    obtain ⟨w, hw, hw'⟩ := h.nonempty z ⟨hz, hzX⟩
    exact hw.2 (hsub (hzY ⟨hw.1, hw'⟩))
  have hYX : Y ⊆ X := fun y hy ↦ hmem y (hYD hy) (neighbors_mono (singleton_subset_iff.2 hy))
  have haX : a ∈ X := hmem a ha.1 haY
  obtain ⟨f, hf⟩ := hX.1
  obtain ⟨y, hy, hya⟩ := hY.2 f (hf.mono hYX) (haY ⟨hf.mem a haX, a, rfl, hf.rel a haX⟩)
  exact ha.2 (hf.injOn (hYX hy) haX hya ▸ hy)

/-- If the rest of a graph after the removal of a critical set and its neighbours is unobstructed,
then the graph is unobstructed. -/
theorem not_isObstructed_of_isCritical [Nonempty W] (hX : IsCritical r R X)
    (h : ¬ IsObstructed r (D \ X) (R \ neighbors r R X)) : ¬ IsObstructed r D R := by
  obtain ⟨Y, hYD, hY, hred⟩ := exists_isCritical_isReduced h
  have hdisj : Disjoint X Y := disjoint_left.2 fun m hm hm' ↦ (hYD hm').2 hm
  refine not_isObstructed_of_isReduced (hX.union hdisj hY) ?_
  convert hred using 1
  · rw [sdiff_sdiff]
  · ext w
    simp only [neighbors, mem_sdiff, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hw, hw'⟩
      exact ⟨⟨hw, fun ⟨_, m, hm, hr⟩ ↦ hw' ⟨hw, m, Or.inl hm, hr⟩⟩,
        fun ⟨_, m, hm, hr⟩ ↦ hw' ⟨hw, m, Or.inr hm, hr⟩⟩
    · rintro ⟨hw, hw'⟩
      refine ⟨hw.1, fun ⟨_, m, hm, hr⟩ ↦ ?_⟩
      rcases hm with hm | hm
      · exact hw.2 ⟨hw.1, m, hm, hr⟩
      · exact hw' ⟨hw, m, hm, hr⟩

end TopComb.InfiniteMatchings
