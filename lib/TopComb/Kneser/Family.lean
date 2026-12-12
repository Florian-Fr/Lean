module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Tactic.FinCases

/-!
# Colorings of Kneser hypergraphs

The family formulation of the hypergraphs in Section 4 of arXiv:1607.01003. A hyperedge is
an indexed family of pairwise disjoint members. For families of nonempty sets and `r ≥ 2`,
its members are automatically distinct. Color classes, minimal members, and the graph case
are related to the natural-number chromatic invariant.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

variable {α : Type*} {r k l : ℕ} {F G : Set (Finset α)}

/-- A family with no `r` pairwise disjoint members, as used in Section 4 of
arXiv:1607.01003. -/
def NoDisjointFamily (r : ℕ) (F : Set (Finset α)) : Prop :=
  ∀ σ : Fin r → Finset α, (∀ i, σ i ∈ F) →
    ¬ ∀ i j, i ≠ j → Disjoint (σ i) (σ j)

/-- A proper coloring of the family hypergraph `[F,r]` of arXiv:1607.01003, Section 4.
Colors are natural numbers below `k`, allowing zero colors for an empty vertex family. -/
def FamilyColorable (r k : ℕ) (F : Set (Finset α)) : Prop :=
  ∃ c : Finset α → ℕ, (∀ σ ∈ F, c σ < k) ∧
    ∀ σ : Fin r → Finset α, (∀ i, σ i ∈ F) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j)

/-- The least number of colors of `[F,r]`, Section 4 of arXiv:1607.01003. For a finite
universe, `r ≥ 2`, and nonempty members of `F`, a finite coloring always exists. -/
def familyChromatic (r : ℕ) (F : Set (Finset α)) : ℕ :=
  sInf {k | FamilyColorable r k F}

/-- A subfamily also has no `r` pairwise disjoint members. -/
theorem NoDisjointFamily.mono (h : NoDisjointFamily r F) (hGF : G ⊆ F) :
    NoDisjointFamily r G :=
  fun σ hσ => h σ (fun i => hGF (hσ i))

/-- A coloring restricts to any subfamily. -/
theorem FamilyColorable.mono (h : FamilyColorable r k F) (hGF : G ⊆ F) :
    FamilyColorable r k G := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun σ hσ => hc σ (hGF hσ), fun σ hσ => hp σ (fun i => hGF (hσ i))⟩

/-- A coloring with `k` colors is also a coloring with at least `k` colors. -/
theorem FamilyColorable.mono_colors (h : FamilyColorable r k F) (hkl : k ≤ l) :
    FamilyColorable r l F := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun σ hσ => lt_of_lt_of_le (hc σ hσ) hkl, hp⟩

/-- The empty family admits zero colors when hyperedges have positive size. -/
theorem familyColorable_empty (hr : 0 < r) : FamilyColorable r k (∅ : Set (Finset α)) := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro σ hσ
  exact False.elim (hσ ⟨0, hr⟩)

/-- Zero-colorability is equivalent to having no vertices. -/
theorem familyColorable_zero_iff (hr : 0 < r) : FamilyColorable r 0 F ↔ F = ∅ := by
  constructor
  · rintro ⟨c, hc, _⟩
    exact Set.eq_empty_iff_forall_notMem.mpr fun σ hσ => Nat.not_lt_zero _ (hc σ hσ)
  · rintro rfl
    exact familyColorable_empty hr

/-- One color suffices exactly when there is no hyperedge. -/
theorem familyColorable_one_iff : FamilyColorable r 1 F ↔ NoDisjointFamily r F := by
  constructor
  · rintro ⟨c, hc, hp⟩ σ hσ hd
    obtain ⟨i, j, hij⟩ := hp σ hσ hd
    have hi := hc (σ i) (hσ i)
    have hj := hc (σ j) (hσ j)
    exact hij (by omega)
  · intro h
    exact ⟨fun _ => 0, by simp, fun σ hσ hd => False.elim (h σ hσ hd)⟩

/-- Proper colorings are covers by families with no `r` pairwise disjoint members
(Section 4 of arXiv:1607.01003). The positive-size hypothesis excludes an empty hyperedge. -/
theorem familyColorable_iff_cover (hr : 0 < r) : FamilyColorable r k F ↔
    ∃ C : Fin k → Set (Finset α), (∀ i, NoDisjointFamily r (C i)) ∧ F ⊆ ⋃ i, C i := by
  classical
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun i => {s | s ∈ F ∧ c s = i.val}, ?_, ?_⟩
    · intro a σ hσ hd
      obtain ⟨i, j, hij⟩ := hp σ (fun i => (hσ i).1) hd
      exact hij ((hσ i).2.trans (hσ j).2.symm)
    · intro s hs
      exact Set.mem_iUnion.mpr ⟨⟨c s, hc s hs⟩, hs, rfl⟩
  · rintro ⟨C, hC, hcov⟩
    have has (s : Finset α) (hs : s ∈ F) : ∃ i, s ∈ C i := Set.mem_iUnion.mp (hcov hs)
    let idx (s : Finset α) (hs : s ∈ F) : Fin k := Classical.choose (has s hs)
    have hidx (s : Finset α) (hs : s ∈ F) : s ∈ C (idx s hs) :=
      Classical.choose_spec (has s hs)
    let c (s : Finset α) : ℕ := if hs : s ∈ F then (idx s hs).val else 0
    refine ⟨c, ?_, ?_⟩
    · intro s hs
      simp [c, hs]
    · intro σ hσ hd
      by_contra hmono
      have heq (i j : Fin r) : c (σ i) = c (σ j) := by
        by_contra h
        exact hmono ⟨i, j, h⟩
      let i₀ : Fin r := ⟨0, hr⟩
      apply hC (idx (σ i₀) (hσ i₀)) σ _ hd
      intro i
      have e : idx (σ i) (hσ i) = idx (σ i₀) (hσ i₀) :=
        Fin.ext (by simpa [c, hσ] using heq i i₀)
      simpa only [e] using hidx (σ i) (hσ i)

/-- For two members, the family condition is Mathlib's intersecting-family predicate. -/
theorem noDisjointFamily_two_iff [DecidableEq α] : NoDisjointFamily 2 F ↔ F.Intersecting := by
  constructor
  · intro h s hs t ht hd
    apply h ![s, t] (by intro i; fin_cases i <;> simpa) _
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hd.symm]
  · intro h σ hσ hd
    exact h (hσ 0) (hσ 1) (hd 0 1 (by decide))

/-- Lemma 4.1 of arXiv:1607.01003: retaining the inclusion-minimal members preserves
colorability. A member contains a minimal member because it is a finite set. -/
theorem familyColorable_minimals : FamilyColorable r k F ↔
    FamilyColorable r k {σ | σ ∈ F ∧ ∀ τ ∈ F, τ ⊆ σ → τ = σ} := by
  classical
  constructor
  · exact fun h => h.mono fun _ hσ => hσ.1
  · intro h
    obtain ⟨c, hc, hp⟩ := h
    have hex (s : Finset α) (hs : s ∈ F) :
        ∃ t, t ⊆ s ∧ t ∈ F ∧ ∀ u ∈ F, u ⊆ t → u = t := by
      obtain ⟨t, hts, ht, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ F) s hs
      exact ⟨t, hts, ht, fun u hu hut => (hmin hu hut).antisymm hut |>.symm⟩
    let pick (s : Finset α) : Finset α := if hs : s ∈ F then Classical.choose (hex s hs) else s
    have hpick (s : Finset α) (hs : s ∈ F) :
        pick s ⊆ s ∧ pick s ∈ F ∧ ∀ u ∈ F, u ⊆ pick s → u = pick s := by
      simpa [pick, hs] using Classical.choose_spec (hex s hs)
    refine ⟨c ∘ pick, fun s hs => hc _ (hpick s hs).2, ?_⟩
    intro σ hσ hd
    exact hp (pick ∘ σ) (fun i => (hpick _ (hσ i)).2)
      (fun i j hij => (hd i j hij).mono (hpick _ (hσ i)).1 (hpick _ (hσ j)).1)

/-- The chromatic equality in Lemma 4.1 of arXiv:1607.01003. -/
theorem familyChromatic_minimals : familyChromatic r F =
    familyChromatic r {σ | σ ∈ F ∧ ∀ τ ∈ F, τ ⊆ σ → τ = σ} := by
  unfold familyChromatic
  congr 1
  ext k
  exact familyColorable_minimals

/-- The graph of distinct disjoint members, used in Section 3 of arXiv:1607.01003. -/
def kneserGraph (F : Set (Finset α)) : SimpleGraph F where
  Adj a b := a ≠ b ∧ Disjoint a.val b.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Graph colorings are equivalent to covers by intersecting families when every member
is nonempty, as in Section 3 of arXiv:1607.01003. -/
theorem colorable_iff_intersecting_cover [DecidableEq α] (hne : ∅ ∉ F) :
    (kneserGraph F).Colorable k ↔
      ∃ C : Fin k → Set (Finset α), (∀ i, (C i).Intersecting) ∧ F = ⋃ i, C i := by
  classical
  constructor
  · rintro ⟨c⟩
    let C (i : Fin k) := {s | ∃ hs : s ∈ F, c ⟨s, hs⟩ = i}
    refine ⟨C, ?_, ?_⟩
    · rintro i s ⟨hs, cs⟩ t ⟨ht, ct⟩ disj
      have ne : s ≠ t := by
        rintro rfl
        have empty : s = ∅ := disjoint_self.mp disj
        exact hne (empty ▸ hs)
      exact c.valid (show (kneserGraph F).Adj ⟨s, hs⟩ ⟨t, ht⟩ from
        ⟨fun h => ne (congrArg Subtype.val h), disj⟩) (cs.trans ct.symm)
    · ext s
      constructor
      · intro hs
        exact Set.mem_iUnion.mpr ⟨c ⟨s, hs⟩, hs, rfl⟩
      · intro hs
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
        exact hi.choose
  · rintro ⟨C, intersecting, cover⟩
    have has (s : F) : ∃ i, s.val ∈ C i := Set.mem_iUnion.mp (cover ▸ s.property)
    choose color mem using has
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro a b adj same
    exact intersecting (color b) (same ▸ mem a) (mem b) adj.2

/-- The family and graph colorability notions agree for nonempty sets, Section 3 of
arXiv:1607.01003. -/
theorem familyColorable_two_iff (hne : ∅ ∉ F) :
    FamilyColorable 2 k F ↔ (kneserGraph F).Colorable k := by
  classical
  rw [familyColorable_iff_cover (by decide), colorable_iff_intersecting_cover hne]
  constructor
  · rintro ⟨C, hC, hcov⟩
    refine ⟨fun i => F ∩ C i, ?_, ?_⟩
    · intro i
      exact (noDisjointFamily_two_iff.mp (hC i)).mono Set.inter_subset_right
    · ext s
      constructor
      · intro hs
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hs)
        exact Set.mem_iUnion.mpr ⟨i, hs, hi⟩
      · intro hs
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
        exact hi.1
  · rintro ⟨C, hC, hcov⟩
    exact ⟨C, fun i => noDisjointFamily_two_iff.mpr (hC i), hcov.le⟩

/-- A finite family of nonempty sets admits an injective coloring for every `r ≥ 2`. -/
theorem exists_familyColorable [Fintype α] (hr : 2 ≤ r) (hne : ∅ ∉ F) :
    ∃ k, FamilyColorable r k F := by
  classical
  let e := Fintype.equivFin (Finset α)
  refine ⟨Fintype.card (Finset α), fun s => (e s).val, fun s _ => (e s).isLt, ?_⟩
  intro σ hσ hd
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  refine ⟨i, j, ?_⟩
  intro h
  have he : σ i = σ j := e.injective (Fin.ext h)
  have hdis : Disjoint (σ i) (σ i) := by
    simpa only [← he] using hd i j (by simp [i, j])
  have hempty : σ i = ∅ := disjoint_self.mp hdis
  exact hne (hempty ▸ hσ i)

/-- Any finite coloring bounds the natural-number chromatic invariant. -/
theorem familyChromatic_le (h : FamilyColorable r k F) : familyChromatic r F ≤ k :=
  csInf_le (OrderBot.bddBelow _) h

/-- For finite nonempty-set families the least color count is attained. -/
theorem familyColorable_familyChromatic [Fintype α] (hr : 2 ≤ r) (hne : ∅ ∉ F) :
    FamilyColorable r (familyChromatic r F) F :=
  csInf_mem (s := {k | FamilyColorable r k F}) (exists_familyColorable hr hne)

/-- Chromatic upper bounds are equivalent to colorability for finite nonempty-set families. -/
theorem familyChromatic_le_iff [Fintype α] (hr : 2 ≤ r) (hne : ∅ ∉ F) :
    familyChromatic r F ≤ k ↔ FamilyColorable r k F :=
  ⟨fun h => (familyColorable_familyChromatic hr hne).mono_colors h, familyChromatic_le⟩

/-- A chromatic lower bound follows by bounding every finite coloring. -/
theorem le_familyChromatic [Fintype α] (hr : 2 ≤ r) (hne : ∅ ∉ F) {m : ℕ}
    (h : ∀ k, FamilyColorable r k F → m ≤ k) : m ≤ familyChromatic r F :=
  h _ (familyColorable_familyChromatic hr hne)

/-- Failure of `k`-colorability gives a strict chromatic lower bound. -/
theorem lt_familyChromatic_iff [Fintype α] (hr : 2 ≤ r) (hne : ∅ ∉ F) :
    k < familyChromatic r F ↔ ¬ FamilyColorable r k F := by
  rw [← not_le, familyChromatic_le_iff hr hne]

end TopComb
