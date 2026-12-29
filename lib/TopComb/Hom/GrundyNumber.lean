module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.CompletePartialOrder

/-!
# The Grundy number of a graph

A covering of a graph `G` is a partition `I₁, …, I_k` of the vertices into nonempty independent sets
such that each `Iᵢ` is a maximal independent set in the subgraph that is induced on
`Iᵢ ∪ ⋯ ∪ I_k` (`TopComb.IsGreedyCovering`). The largest number of sets in a covering is the Grundy
number of `G` (`TopComb.grundyNumber`), which is denoted by `χ̇(G)` in the paper of A. Engström
below. Coverings correspond to the first-fit colorings, in which every vertex of color `i` has
neighbors of all colors `j < i` (`TopComb.IsFirstFitOn`).

* `TopComb.chromaticNumber_le_grundyNumber`: `χ(G) ≤ χ̇(G)`;
* `TopComb.grundyNumber_le_maxDegree_add_one`: `χ̇(G)` is at most the maximum degree plus one;
* `TopComb.grundyNumber_induce_le`: the Grundy number is monotone for induced subgraphs;
* `TopComb.grundyNumber_induce_compl_lt`: it decreases if a maximal independent set is removed.

## References

* A. Engström, *A short proof of a conjecture on the higher connectivity of graph coloring
  complexes*, Proc. Amer. Math. Soc. 134 (2006), 3703–3705, arXiv:math/0505460, Section 1.
-/

@[expose] public section

namespace TopComb

variable {V : Type*} {G : SimpleGraph V}

/-! ### First-fit colorings -/

/-- The map `c` is a first-fit coloring of the subgraph induced on `S`: adjacent vertices have
different colors, and every vertex of color `i` has neighbors of all colors `j < i`. -/
def IsFirstFitOn (G : SimpleGraph V) (S : Set V) (c : V → ℕ) : Prop :=
  (∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w) ∧ ∀ v ∈ S, ∀ j < c v, ∃ w ∈ S, G.Adj v w ∧ c w = j

/-- A first-fit coloring extends to finitely many further vertices. -/
theorem IsFirstFitOn.exists_union {S : Set V} {c : V → ℕ} (h : IsFirstFitOn G S c) (hS : S.Finite)
    {D : Set V} (hD : D.Finite) : ∃ c', IsFirstFitOn G (S ∪ D) c' ∧ ∀ v ∈ S, c' v = c v := by
  classical
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨c, by rwa [Set.union_empty], fun _ _ => rfl⟩
  | @insert a D _ hD ih =>
    obtain ⟨c', hc', heq⟩ := ih
    rw [Set.union_insert]
    by_cases ha : a ∈ S ∪ D
    · exact ⟨c', by rwa [Set.insert_eq_of_mem ha], heq⟩
    have hex : ∃ j, ∀ w ∈ S ∪ D, G.Adj a w → c' w ≠ j := by
      obtain ⟨j, hj⟩ := ((hS.union hD).image c').exists_notMem
      exact ⟨j, fun w hw _ h => hj ⟨w, hw, h⟩⟩
    have hne : ∀ w ∈ S ∪ D, w ≠ a := fun w hw h => ha (h ▸ hw)
    refine ⟨Function.update c' a (Nat.find hex), ⟨?_, ?_⟩, fun v hv => ?_⟩
    · rintro v (rfl | hv) w (rfl | hw) hvw
      · exact (G.irrefl hvw).elim
      · rw [Function.update_self, Function.update_of_ne (hne w hw)]
        exact (Nat.find_spec hex w hw hvw).symm
      · rw [Function.update_self, Function.update_of_ne (hne v hv)]
        exact Nat.find_spec hex v hv hvw.symm
      · rw [Function.update_of_ne (hne w hw), Function.update_of_ne (hne v hv)]
        exact hc'.1 v hv w hw hvw
    · rintro v (rfl | hv) j hj
      · rw [Function.update_self] at hj
        have := Nat.find_min hex hj
        push Not at this
        obtain ⟨w, hw, hvw, hwj⟩ := this
        exact ⟨w, Or.inr hw, hvw, by rwa [Function.update_of_ne (hne w hw)]⟩
      · rw [Function.update_of_ne (hne v hv)] at hj
        obtain ⟨w, hw, hvw, hwj⟩ := hc'.2 v hv j hj
        exact ⟨w, Or.inr hw, hvw, by rwa [Function.update_of_ne (hne w hw)]⟩
    · rw [Function.update_of_ne (hne v (Or.inl hv)), heq v hv]

/-! ### Coverings -/

/-- **Definition 1.1 of arXiv:math/0505460** (A. Engström): the sets `I 0, …, I (k - 1)` are a
partition of the vertices into nonempty independent sets, and each `I i` is a maximal independent
set in the subgraph that is induced on the union of the sets `I j` with `i ≤ j`. -/
def IsGreedyCovering (G : SimpleGraph V) {k : ℕ} (I : Fin k → Set V) : Prop :=
  (∀ v, ∃! i, v ∈ I i) ∧ ∀ i, (I i).Nonempty ∧
    Maximal (fun M => M ⊆ ⋃ j ≥ i, I j ∧ G.IsIndepSet M) (I i)

/-- **The Grundy number** `χ̇(G)`: the maximal number of sets in a covering of `G`. -/
noncomputable def grundyNumber (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ I : Fin k → Set V, IsGreedyCovering G I}

theorem IsGreedyCovering.exists_isFirstFitOn {k : ℕ} {I : Fin k → Set V}
    (h : IsGreedyCovering G I) :
    ∃ c : V → ℕ, IsFirstFitOn G Set.univ c ∧ ∀ i v, v ∈ I i ↔ c v = i := by
  choose c hc huniq using h.1
  have hiff : ∀ i v, v ∈ I i ↔ (c v : ℕ) = i := fun i v =>
    ⟨fun hv => congrArg _ (huniq v i hv).symm, fun hv => Fin.ext hv ▸ hc v⟩
  refine ⟨fun v => c v, ⟨fun v _ w _ hvw hcvw => ?_, fun v _ j hj => ?_⟩, hiff⟩
  · exact (h.2 (c v)).2.prop.2 (hc v) ((hiff _ w).mpr hcvw.symm) hvw.ne hvw
  · let i : Fin k := ⟨j, hj.trans (c v).2⟩
    have hvi : v ∉ I i := fun hv => hj.ne' ((hiff i v).mp hv)
    by_contra! hcon
    refine hvi ((h.2 i).2.le_of_ge (y := insert v (I i)) ⟨?_, ?_⟩ (Set.subset_insert _ _)
      (Set.mem_insert _ _))
    · refine Set.insert_subset ?_ (h.2 i).2.prop.1
      exact Set.mem_iUnion₂.mpr ⟨c v, (show i ≤ c v from hj.le), hc v⟩
    · refine (h.2 i).2.prop.2.insert fun w hw _ => ?_
      have := hcon w (Set.mem_univ w)
      exact ⟨fun hvw => this hvw ((hiff i w).mp hw), fun hwv => this hwv.symm ((hiff i w).mp hw)⟩

theorem IsFirstFitOn.isGreedyCovering {c : V → ℕ} (h : IsFirstFitOn G Set.univ c) {v : V}
    (hv : ∀ w, c w ≤ c v) :
    IsGreedyCovering G fun i : Fin (c v + 1) => {w | c w = i} := by
  refine ⟨fun w => ⟨⟨c w, Nat.lt_succ_of_le (hv w)⟩, rfl, fun i hi => Fin.ext hi.symm⟩,
    fun i => ⟨?_, ⟨?_, ?_⟩, fun M hM hle w hw => ?_⟩⟩
  · rcases (Nat.lt_succ_iff.mp i.2).lt_or_eq with hi | hi
    · obtain ⟨w, -, -, hw⟩ := h.2 v (Set.mem_univ v) i hi
      exact ⟨w, hw⟩
    · exact ⟨v, hi.symm⟩
  · exact fun w hw => Set.mem_iUnion₂.mpr ⟨i, le_rfl, hw⟩
  · intro a ha b hb _ hab
    exact h.1 a (Set.mem_univ a) b (Set.mem_univ b) hab (ha.trans hb.symm)
  · obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp (hM.1 hw)
    by_contra hwi
    have hlt : (i : ℕ) < c w := by
      have h₁ : (i : ℕ) ≤ j := hj
      have h₂ : c w = j := hwj
      have h₃ : c w ≠ i := hwi
      omega
    obtain ⟨x, -, hwx, hx⟩ := h.2 w (Set.mem_univ w) i hlt
    exact hM.2 hw (hle hx) hwx.ne hwx

variable [Finite V]

theorem bddAbove_covering (G : SimpleGraph V) :
    BddAbove {k | ∃ I : Fin k → Set V, IsGreedyCovering G I} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨I, hI⟩
  choose f hf using fun i => (hI.2 i).1
  have hinj : Function.Injective f := fun i j hij =>
    (hI.1 (f i)).unique (hf i) (hij ▸ hf j)
  simpa using Nat.card_le_card_of_injective f hinj

/-- The colors of a first-fit coloring of an induced subgraph are smaller than the Grundy number. -/
theorem IsFirstFitOn.lt_grundyNumber {S : Set V} {c : V → ℕ} (h : IsFirstFitOn G S c) {v : V}
    (hv : v ∈ S) : c v < grundyNumber G := by
  obtain ⟨c', hc', heq⟩ := h.exists_union S.toFinite (D := Sᶜ) (Set.toFinite _)
  rw [Set.union_compl_self] at hc'
  have : Nonempty V := ⟨v⟩
  obtain ⟨w, hw⟩ := Finite.exists_max c'
  have h₁ : c' w + 1 ≤ grundyNumber G :=
    le_csSup (bddAbove_covering G) ⟨_, hc'.isGreedyCovering hw⟩
  have h₂ := hw v
  rw [heq v hv] at h₂
  omega

/-- The Grundy number is attained by a first-fit coloring. -/
theorem exists_isFirstFitOn_grundyNumber (G : SimpleGraph V) [Nonempty V] :
    ∃ c, IsFirstFitOn G Set.univ c ∧ (∀ w, c w < grundyNumber G) ∧
      ∃ v, c v + 1 = grundyNumber G := by
  have hne : {k | ∃ I : Fin k → Set V, IsGreedyCovering G I}.Nonempty := by
    have h : IsFirstFitOn G ∅ fun _ => 0 := ⟨by simp, by simp⟩
    obtain ⟨c, hc, -⟩ := h.exists_union Set.finite_empty (D := Set.univ) Set.finite_univ
    rw [Set.empty_union] at hc
    obtain ⟨w, hw⟩ := Finite.exists_max c
    exact ⟨_, _, hc.isGreedyCovering hw⟩
  obtain ⟨I, hI⟩ := Nat.sSup_mem hne (bddAbove_covering G)
  obtain ⟨c, hc, hiff⟩ := hI.exists_isFirstFitOn
  have hpos : 0 < sSup {k | ∃ I : Fin k → Set V, IsGreedyCovering G I} := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨i, -⟩ := hI.1 v
    exact i.pos
  refine ⟨c, hc, fun w => hc.lt_grundyNumber (Set.mem_univ w), ?_⟩
  obtain ⟨v, hv⟩ := (hI.2 ⟨_, Nat.sub_lt hpos one_pos⟩).1
  refine ⟨v, ?_⟩
  have h := (hiff _ v).mp hv
  rw [h, grundyNumber]
  exact Nat.sub_add_cancel hpos

omit [Finite V] in
theorem grundyNumber_eq_zero [IsEmpty V] : grundyNumber G = 0 := by
  refine (congrArg sSup (Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩)).trans (csSup_singleton 0)
  · exact ⟨Fin.elim0, isEmptyElim, fun i => i.elim0⟩
  · rintro k ⟨I, hI⟩
    by_contra hk
    obtain ⟨v, -⟩ := (hI.2 ⟨0, Nat.pos_of_ne_zero hk⟩).1
    exact isEmptyElim v

theorem grundyNumber_pos [Nonempty V] : 0 < grundyNumber G := by
  obtain ⟨c, -, -, v, hv⟩ := exists_isFirstFitOn_grundyNumber G
  omega

/-! ### Inequalities -/

/-- The chromatic number is at most the Grundy number. -/
theorem chromaticNumber_le_grundyNumber : G.chromaticNumber ≤ grundyNumber G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.chromaticNumber_eq_zero_of_isEmpty]
    exact zero_le
  obtain ⟨c, hc, hlt, -⟩ := exists_isFirstFitOn_grundyNumber G
  refine SimpleGraph.Colorable.chromaticNumber_le ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨c v, hlt v⟩) fun {v w} hvw h => ?_⟩
  exact hc.1 v (Set.mem_univ v) w (Set.mem_univ w) hvw (Fin.mk.inj_iff.mp h)

omit [Finite V] in
/-- **Lemma 1.2 of arXiv:math/0505460** (A. Engström): the Grundy number is at most the maximum
degree plus one. -/
theorem grundyNumber_le_maxDegree_add_one [Fintype V] [DecidableRel G.Adj] :
    grundyNumber G ≤ G.maxDegree + 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [grundyNumber_eq_zero]
    exact Nat.zero_le _
  obtain ⟨c, hc, -, v, hv⟩ := exists_isFirstFitOn_grundyNumber G
  rw [← hv]
  refine Nat.add_le_add_right (le_trans ?_ (G.degree_le_maxDegree v)) 1
  have hsub : Finset.range (c v) ⊆ (G.neighborFinset v).image c := fun j hj => by
    obtain ⟨w, -, hvw, hw⟩ := hc.2 v (Set.mem_univ v) j (Finset.mem_range.mp hj)
    exact Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw, hw⟩
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Lemma 1.3 of arXiv:math/0505460** (A. Engström): the Grundy number of an induced subgraph is
at most the Grundy number of the graph. -/
theorem grundyNumber_induce_le (S : Set V) : grundyNumber (G.induce S) ≤ grundyNumber G := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · rw [grundyNumber_eq_zero]
    exact Nat.zero_le _
  obtain ⟨c, hc, -, v, hv⟩ := exists_isFirstFitOn_grundyNumber (G.induce S)
  let c' : V → ℕ := fun w => if h : w ∈ S then c ⟨w, h⟩ else 0
  have hc' : ∀ w : S, c' w = c w := fun w => dite_eq_left w.2
  have h : IsFirstFitOn G S c' := by
    refine ⟨fun a ha b hb hab => ?_, fun a ha j hj => ?_⟩
    · rw [hc' ⟨a, ha⟩, hc' ⟨b, hb⟩]
      exact hc.1 _ (Set.mem_univ _) _ (Set.mem_univ _) hab
    · rw [hc' ⟨a, ha⟩] at hj
      obtain ⟨b, -, hab, hb⟩ := hc.2 _ (Set.mem_univ _) j hj
      exact ⟨b, b.2, hab, (hc' b).trans hb⟩
  have := h.lt_grundyNumber v.2
  rw [hc' v] at this
  omega

/-- **Lemma 1.4 of arXiv:math/0505460** (A. Engström): if `I` is a maximal independent set of a
graph with at least one vertex, then the Grundy number of the subgraph induced on the complement of
`I` is smaller than the Grundy number of the graph. -/
theorem grundyNumber_induce_compl_lt [Nonempty V] {I : Set V} (hI : Maximal G.IsIndepSet I) :
    grundyNumber (G.induce Iᶜ) < grundyNumber G := by
  classical
  rcases isEmpty_or_nonempty (Iᶜ : Set V) with hS | hS
  · rw [grundyNumber_eq_zero]
    exact grundyNumber_pos
  obtain ⟨c, hc, -, v, hv⟩ := exists_isFirstFitOn_grundyNumber (G.induce Iᶜ)
  let c' : V → ℕ := fun w => if h : w ∈ Iᶜ then c ⟨w, h⟩ + 1 else 0
  have hc' : ∀ w : (Iᶜ : Set V), c' w = c w + 1 := fun w => dite_eq_left w.2
  have hc₀ : ∀ w ∈ I, c' w = 0 := fun w hw => dite_eq_right (not_not.mpr hw)
  have h : IsFirstFitOn G Set.univ c' := by
    refine ⟨fun a _ b _ hab => ?_, fun a _ j hj => ?_⟩
    · by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
      · exact (hI.prop ha hb hab.ne hab).elim
      · rw [hc₀ a ha, hc' ⟨b, hb⟩]
        omega
      · rw [hc₀ b hb, hc' ⟨a, ha⟩]
        omega
      · rw [hc' ⟨a, ha⟩, hc' ⟨b, hb⟩]
        exact fun h => hc.1 ⟨a, ha⟩ (Set.mem_univ _) ⟨b, hb⟩ (Set.mem_univ _) hab (by omega)
    · have ha : a ∉ I := fun ha => by
        rw [hc₀ a ha] at hj
        omega
      rw [hc' ⟨a, ha⟩] at hj
      rcases j with _ | j
      · by_contra! hcon
        refine ha (hI.le_of_ge (y := insert a I) (hI.prop.insert fun w hw _ => ?_)
          (Set.subset_insert _ _) (Set.mem_insert _ _))
        exact ⟨fun h => hcon w (Set.mem_univ w) h (hc₀ w hw),
          fun h => hcon w (Set.mem_univ w) h.symm (hc₀ w hw)⟩
      · obtain ⟨b, -, hab, hb⟩ := hc.2 ⟨a, ha⟩ (Set.mem_univ _) j (by omega)
        exact ⟨b, Set.mem_univ _, hab, by rw [hc' b, hb]⟩
  have := h.lt_grundyNumber (Set.mem_univ v.1)
  rw [hc' v] at this
  omega

end TopComb
