module

public import TopComb.Boxicity.IntersectionDimension
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith

/-!
# The boxicity of a graph

A *box representation* of a graph `G` in `ℝ^d` consists of nonempty boxes `[a v, b v] ⊆ ℝ^d` with
sides parallel to the axes, one for each vertex, such that two vertices are adjacent if and only if
their boxes intersect. The *boxicity* of `G` is the least `d` for which there is a box
representation in `ℝ^d`. An *interval graph* is a graph with a representation by intervals of the
real line.

* `boxicity_eq_intersectionDim`: the boxicity is the intersection dimension for interval graphs.
* `exists_isBoxRepresentation`: every graph on a finite vertex set has a box representation.
* `IsIntervalGraph.isC4Free`: interval graphs have no induced cycle of length `4`.
* `isC4Free_iff_isTwoK2Free_compl`: a graph has no induced cycle of length `4` if and only if its
  complement has no induced pair of disjoint edges.
-/

@[expose] public section

open SimpleGraph Set

namespace TopComb.Boxicity

variable {V W : Type*}

/-! ### Boxes -/

/-- A representation of `G` as the intersection graph of the nonempty boxes `[a v, b v] ⊆ ℝ^d`. -/
def IsBoxRepresentation {d : ℕ} (G : SimpleGraph V) (a b : V → Fin d → ℝ) : Prop :=
  (∀ v, a v ≤ b v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (Icc (a u) (b u) ∩ Icc (a v) (b v)).Nonempty)

/-- The boxicity of `G`: the least `d` such that `G` is the intersection graph of boxes in `ℝ^d`. -/
noncomputable def boxicity (G : SimpleGraph V) : ℕ :=
  sInf {d | ∃ a b : V → Fin d → ℝ, IsBoxRepresentation G a b}

/-- An interval graph: the intersection graph of nonempty closed intervals of the real line. -/
def IsIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ a b : V → ℝ, (∀ v, a v ≤ b v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (Icc (a u) (b u) ∩ Icc (a v) (b v)).Nonempty)

theorem inter_Icc_nonempty_iff {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') :
    (Icc a b ∩ Icc a' b').Nonempty ↔ a ≤ b' ∧ a' ≤ b := by
  rw [Icc_inter_Icc, nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  exact ⟨fun h => ⟨h.1.2, h.2.1⟩, fun hh => ⟨⟨h, hh.1⟩, hh.2, h'⟩⟩

/-- Two boxes intersect if and only if their projections to all axes do. -/
theorem inter_Icc_nonempty_iff_forall {d : ℕ} (a b a' b' : Fin d → ℝ) :
    (Icc a b ∩ Icc a' b').Nonempty ↔ ∀ i, (Icc (a i) (b i) ∩ Icc (a' i) (b' i)).Nonempty := by
  simp only [Icc_inter_Icc, nonempty_Icc, Pi.le_def]
  rfl

/-- A graph has a representation by boxes in `ℝ^d` if and only if it is the intersection of `d`
interval graphs. -/
theorem exists_isBoxRepresentation_iff {d : ℕ} {G : SimpleGraph V} :
    (∃ a b : V → Fin d → ℝ, IsBoxRepresentation G a b) ↔
      ∃ H : Fin d → SimpleGraph V, (∀ i, H i ∈ {H | IsIntervalGraph H}) ∧ G = ⨅ i, H i := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    let H (i : Fin d) : SimpleGraph V :=
      { Adj := fun u v => u ≠ v ∧ (Icc (a u i) (b u i) ∩ Icc (a v i) (b v i)).Nonempty
        symm := ⟨fun u v h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
        loopless := ⟨fun u h => h.1 rfl⟩ }
    refine ⟨H, fun i => ⟨fun v => a v i, fun v => b v i, fun v => hab v i, fun u v huv =>
      ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩⟩, ?_⟩
    ext u v
    rw [iInf_adj]
    by_cases huv : u = v
    · simp [huv]
    · rw [h u v huv, inter_Icc_nonempty_iff_forall]
      exact ⟨fun h => ⟨fun i => ⟨huv, h i⟩, huv⟩, fun h i => (h.1 i).2⟩
  · rintro ⟨H, hH, rfl⟩
    choose a b hab h using hH
    refine ⟨fun v i => a i v, fun v i => b i v, fun v i => hab i v, fun u v huv => ?_⟩
    rw [iInf_adj, inter_Icc_nonempty_iff_forall]
    exact ⟨fun h' i => (h i u v huv).1 (h'.1 i), fun h' => ⟨fun i => (h i u v huv).2 (h' i), huv⟩⟩

/-- **The boxicity is the intersection dimension for interval graphs.** -/
theorem boxicity_eq_intersectionDim (G : SimpleGraph V) :
    boxicity G = intersectionDim {H | IsIntervalGraph H} G := by
  unfold boxicity intersectionDim
  simp only [exists_isBoxRepresentation_iff]

/-- The complete graph without one edge is an interval graph. -/
theorem isIntervalGraph_top_sdiff_edge (u v : V) : IsIntervalGraph (⊤ \ edge u v) := by
  classical
  refine ⟨fun w => if w = v ∧ u ≠ v then 1 else 0, fun w => if w = u ∧ u ≠ v then 0 else 1,
    fun w => ?_, fun x y hxy => ?_⟩
  · dsimp only
    split_ifs with h h' h' <;> first | exact (h'.2 (h'.1.symm.trans h.1)).elim | norm_num
  · have hle (w : V) : (if w = v ∧ u ≠ v then (1 : ℝ) else 0) ≤ if w = u ∧ u ≠ v then 0 else 1 := by
      split_ifs with h h' h' <;> first | exact (h'.2 (h'.1.symm.trans h.1)).elim | norm_num
    have hle' (w w' : V) : ((if w = v ∧ u ≠ v then (1 : ℝ) else 0) ≤
        if w' = u ∧ u ≠ v then 0 else 1) ↔ ¬ (w = v ∧ w' = u ∧ u ≠ v) := by
      split_ifs with h h' h'
      · exact iff_of_false (by norm_num) fun hh => hh ⟨h.1, h'.1, h.2⟩
      · exact iff_of_true le_rfl fun hh => h' ⟨hh.2.1, hh.2.2⟩
      · exact iff_of_true le_rfl fun hh => h ⟨hh.1, hh.2.2⟩
      · exact iff_of_true zero_le_one fun hh => h ⟨hh.1, hh.2.2⟩
    rw [inter_Icc_nonempty_iff (hle x) (hle y), hle', hle', sdiff_adj, edge_adj, top_adj]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨fun ⟨h1, h2, h3⟩ => h ⟨Or.inr ⟨h1, h2⟩, hxy⟩,
        fun ⟨h1, h2, h3⟩ => h ⟨Or.inl ⟨h2, h1⟩, hxy⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hxy, ?_⟩
      rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact h2 ⟨rfl, rfl, hxy⟩
      · exact h1 ⟨rfl, rfl, hxy.symm⟩

/-- Every graph on a finite vertex set has a box representation. -/
theorem exists_isBoxRepresentation [Finite V] (G : SimpleGraph V) :
    ∃ (d : ℕ) (a b : V → Fin d → ℝ), IsBoxRepresentation G a b := by
  obtain ⟨d, h⟩ := exists_eq_iInf (𝒜 := {H | IsIntervalGraph H}) isIntervalGraph_top_sdiff_edge G
  exact ⟨d, exists_isBoxRepresentation_iff.2 h⟩

/-- Every graph on a finite vertex set has a box representation in the dimension `boxicity G`. -/
theorem exists_isBoxRepresentation_boxicity [Finite V] (G : SimpleGraph V) :
    ∃ a b : V → Fin (boxicity G) → ℝ, IsBoxRepresentation G a b :=
  Nat.sInf_mem (s := {d | ∃ a b : V → Fin d → ℝ, IsBoxRepresentation G a b})
    (exists_isBoxRepresentation G)

/-! ### Induced cycles of length four -/

/-- A graph without induced cycles of length `4`. -/
def IsC4Free (G : SimpleGraph V) : Prop := ¬ (cycleGraph 4).IsIndContained G

/-- The graph `2K₂`, the disjoint union of two edges. -/
abbrev twoK2 : SimpleGraph (Fin 2 ⊕ Fin 2) := completeGraph (Fin 2) ⊕g completeGraph (Fin 2)

/-- A graph without an induced disjoint union of two edges. -/
def IsTwoK2Free (G : SimpleGraph V) : Prop := ¬ twoK2.IsIndContained G

/-- The complement of the cycle of length `4` is the disjoint union of two edges. -/
def twoK2IsoComplCycle : twoK2 ≃g (cycleGraph 4)ᶜ where
  toFun := Sum.elim ![0, 2] ![1, 3]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' {a b} := by
    change (cycleGraph 4)ᶜ.Adj (Sum.elim ![0, 2] ![1, 3] a) (Sum.elim ![0, 2] ![1, 3] b) ↔ _
    rw [compl_adj, cycleGraph_adj]
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp <;> decide

/-- A graph has no induced cycle of length `4` if and only if its complement has no induced disjoint
union of two edges. -/
theorem isC4Free_iff_isTwoK2Free_compl {G : SimpleGraph V} : IsC4Free G ↔ IsTwoK2Free Gᶜ := by
  unfold IsC4Free IsTwoK2Free
  rw [← compl_isIndContained_compl]
  exact not_congr ⟨fun ⟨f⟩ => ⟨twoK2IsoComplCycle.toEmbedding.trans f⟩,
    fun ⟨f⟩ => ⟨twoK2IsoComplCycle.symm.toEmbedding.trans f⟩⟩

/-- Two edges `x y` and `z w` on four vertices without an edge between them are an induced disjoint
union of two edges. -/
theorem isTwoK2Free_iff {G : SimpleGraph V} : IsTwoK2Free G ↔ ∀ x y z w, G.Adj x y → G.Adj z w →
    x ≠ z → x ≠ w → y ≠ z → y ≠ w → G.Adj x z ∨ G.Adj x w ∨ G.Adj y z ∨ G.Adj y w := by
  constructor
  · intro h x y z w hxy hzw h1 h2 h3 h4
    by_contra! hne
    obtain ⟨n1, n2, n3, n4⟩ := hne
    refine h ⟨⟨⟨Sum.elim ![x, y] ![z, w], ?_⟩, ?_⟩⟩
    · rintro (i | i) (j | j) hij <;> fin_cases i <;> fin_cases j <;>
        simp_all [hxy.ne, hxy.ne', hzw.ne, hzw.ne', eq_comm]
    · intro i j
      change G.Adj (Sum.elim ![x, y] ![z, w] i) (Sum.elim ![x, y] ![z, w] j) ↔ _
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [hxy, hxy.symm, hzw, hzw.symm, n1, n2, n3, n4, G.adj_comm z, G.adj_comm w]
  · rintro h ⟨f⟩
    have hinj {i j} (hij : i ≠ j) : f i ≠ f j := f.injective.ne hij
    have hadj (i j) : G.Adj (f i) (f j) ↔ twoK2.Adj i j := f.map_adj_iff
    have := h (f (.inl 0)) (f (.inl 1)) (f (.inr 0)) (f (.inr 1))
      ((hadj _ _).2 (by simp)) ((hadj _ _).2 (by simp)) (hinj (by simp)) (hinj (by simp))
      (hinj (by simp)) (hinj (by simp))
    simp only [hadj] at this
    simp at this

/-- **Interval graphs have no induced cycle of length `4`.** -/
theorem IsIntervalGraph.isC4Free {G : SimpleGraph V} (hG : IsIntervalGraph G) : IsC4Free G := by
  obtain ⟨a, b, hab, h⟩ := hG
  rintro ⟨f⟩
  have key (i j : Fin 4) (hij : i ≠ j) :
      (cycleGraph 4).Adj i j ↔ a (f i) ≤ b (f j) ∧ a (f j) ≤ b (f i) := by
    rw [← f.map_adj_iff, h _ _ (f.injective.ne hij), inter_Icc_nonempty_iff (hab _) (hab _)]
  have h01 := (key 0 1 (by decide)).1 (by decide)
  have h12 := (key 1 2 (by decide)).1 (by decide)
  have h23 := (key 2 3 (by decide)).1 (by decide)
  have h30 := (key 3 0 (by decide)).1 (by decide)
  have h02 := mt (key 0 2 (by decide)).2 (by decide)
  have h13 := mt (key 1 3 (by decide)).2 (by decide)
  rw [not_and_or, not_le, not_le] at h02 h13
  rcases h02 with h02 | h02 <;> rcases h13 with h13 | h13 <;> linarith [h01.1, h01.2, h12.1, h12.2,
    h23.1, h23.2, h30.1, h30.2]

/-- Graphs induced by `C₄`-free graphs are `C₄`-free. -/
theorem IsC4Free.comap {G : SimpleGraph V} (hG : IsC4Free G) (f : W ↪ V) :
    IsC4Free (G.comap f) :=
  fun h => hG (h.trans ⟨SimpleGraph.Embedding.comap f G⟩)

/-- The complete graph without one edge is `C₄`-free. -/
theorem isC4Free_top_sdiff_edge (u v : V) : IsC4Free (⊤ \ edge u v) :=
  (isIntervalGraph_top_sdiff_edge u v).isC4Free

/-- The intersection dimension for a set of `C₄`-free graphs that contains all complete graphs
without one edge is at least the intersection dimension for all `C₄`-free graphs. -/
theorem intersectionDim_isC4Free_le [Finite V] {𝒜 : Set (SimpleGraph V)}
    (h : ∀ H ∈ 𝒜, IsC4Free H) (h𝒜 : ∀ u v : V, ⊤ \ edge u v ∈ 𝒜) (G : SimpleGraph V) :
    intersectionDim {H | IsC4Free H} G ≤ intersectionDim 𝒜 G :=
  intersectionDim_anti (fun H hH => h H hH) h𝒜 G

end TopComb.Boxicity
