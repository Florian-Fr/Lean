module

public import TopComb.Nerve.Circular.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Circular complete graphs

The graph `K_{n/d}` has vertices `Fin n` and edges at cyclic distance at least `d`.
We prove its chromatic number and identify its neighborhood complex with `N(n,n-2d)`,
as used in Section 4 of arXiv:1410.4336. The independent-set bound uses an injective
folding of two intervals into `Fin d`; independent sets need not lie in one interval.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve TopComb.Nerve.Circular
open scoped BigOperators

namespace NerveArcs

/-- The circular complete graph `K_{n/d}` from Section 4 of arXiv:1410.4336. -/
def circularComplete (n d : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ d ≤ Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ n - d
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, by simpa only [Nat.dist_comm] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem circularComplete_adj {n d : ℕ} {i j : Fin n} :
    (circularComplete n d).Adj i j ↔
      i ≠ j ∧ d ≤ Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ n - d :=
  Iff.rfl

/-- Every independent vertex set of `K_{n/d}` has at most `d` vertices. -/
theorem card_independent_le {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n)
    (S : Finset (Fin n))
    (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (circularComplete n d).Adj i j) :
    S.card ≤ d := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := S.exists_min_image Fin.val hS
    have hpos : ∀ i ∈ S, i.val - a.val < d ∨ n - d < i.val - a.val := by
      intro i hi
      have hnot := hind a ha i hi
      rw [circularComplete_adj, Nat.dist_eq_sub_of_le (hmin i hi)] at hnot
      by_cases hai : a = i
      · subst i
        simp only [Nat.sub_self]
        omega
      · omega
    let f : Fin n → ℕ := fun i =>
      if i.val - a.val < d then i.val - a.val else i.val - a.val - (n - d)
    have hf : Set.MapsTo f S (Finset.range d) := by
      intro i hi
      have h := hpos i hi
      have hlt := i.isLt
      simp only [Finset.mem_coe, Finset.mem_range, f]
      split_ifs <;> omega
    have hinj : Set.InjOn f (S : Set (Fin n)) := by
      intro i hi j hj heq
      have hmi := hmin i hi
      have hmj := hmin j hj
      have hpi := hpos i hi
      have hpj := hpos j hj
      have hnot := hind i hi j hj
      rw [circularComplete_adj] at hnot
      dsimp [f] at heq
      split_ifs at heq with hfi hfj
      · apply Fin.ext
        omega
      · have hne : i ≠ j := by intro he; subst j; omega
        have hij : i.val ≤ j.val := by omega
        rw [Nat.dist_eq_sub_of_le hij] at hnot
        omega
      · have hne : i ≠ j := by intro he; subst j; omega
        have hji : j.val ≤ i.val := by omega
        rw [Nat.dist_eq_sub_of_le_right hji] at hnot
        omega
      · apply Fin.ext
        omega
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hf hinj
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.zero_le]

/-- A coloring by consecutive blocks of at most `d` vertices. -/
def blockColoring {n d : ℕ} (hd : 1 ≤ d) :
    (circularComplete n d).Coloring (Fin ((n + d - 1) / d)) :=
  SimpleGraph.Coloring.mk
    (fun i => ⟨i.val / d, by
      have h := i.isLt
      apply Nat.lt_of_succ_le
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).2
      have hm := Nat.div_mul_le_self i.val d
      have hn : n + d - 1 + 1 = n + d := by omega
      nlinarith⟩)
    (by
      intro i j hij heq
      have heq' : i.val / d = j.val / d := congrArg Fin.val heq
      have hi := Nat.mod_lt i.val (by omega : 0 < d)
      have hj := Nat.mod_lt j.val (by omega : 0 < d)
      have hi' := Nat.mod_add_div i.val d
      have hj' := Nat.mod_add_div j.val d
      rw [heq'] at hi'
      rcases le_total i.val j.val with hle | hle
      · have hdist := Nat.dist_eq_sub_of_le hle
        rw [circularComplete_adj, hdist] at hij
        omega
      · have hdist := Nat.dist_eq_sub_of_le_right hle
        rw [circularComplete_adj, hdist] at hij
        omega)

/-- Any coloring of a circular complete graph uses at least `⌈n/d⌉` colors. -/
theorem color_count_lower_bound {n d m : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n)
    (c : (circularComplete n d).Coloring (Fin m)) :
    (n + d - 1) / d ≤ m := by
  classical
  have hfiber : ∀ b : Fin m, (Finset.univ.filter fun a : Fin n => c a = b).card ≤ d := by
    intro b
    apply card_independent_le hd hn
    intro i hi j hj hij
    exact c.valid hij ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hsum : n ≤ m * d := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = ∑ b : Fin m, (Finset.univ.filter fun a : Fin n => c a = b).card :=
        Finset.card_eq_sum_card_fiberwise (by simp [Set.MapsTo])
      _ ≤ ∑ _b : Fin m, d := Finset.sum_le_sum fun b _ => hfiber b
      _ = m * d := by simp
  apply (Nat.div_le_iff_le_mul (by omega : 0 < d)).2
  omega

/-- The chromatic number of `K_{n/d}` is `⌈n/d⌉` (Section 4, arXiv:1410.4336). -/
theorem chromaticNumber_circularComplete {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    (circularComplete n d).chromaticNumber = ((n + d - 1) / d : ℕ) := by
  apply le_antisymm
  · exact SimpleGraph.Colorable.chromaticNumber_le ⟨blockColoring hd⟩
  · rw [SimpleGraph.le_chromaticNumber_iff_coloring]
    intro m c
    exact color_count_lower_bound hd hn c

/-- Natural-number division gives the usual real ceiling in the chromatic formula. -/
theorem ceil_div_eq {n d : ℕ} (hd : 1 ≤ d) :
    ⌈(n : ℝ) / d⌉₊ = (n + d - 1) / d := by
  apply eq_of_forall_ge_iff
  intro m
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d),
    Nat.div_le_iff_le_mul (by omega : 0 < d)]
  norm_cast
  omega

/-- The ceiling form of the chromatic formula from Section 4,
arXiv:1410.4336. -/
theorem chromaticNumber_circularComplete_eq_ceil {n d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    (circularComplete n d).chromaticNumber = (⌈(n : ℝ) / d⌉₊ : ℕ) := by
  rw [ceil_div_eq hd, chromaticNumber_circularComplete hd hn]

theorem chromaticNumber_circularComplete_ne_top {n d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    (circularComplete n d).chromaticNumber ≠ ⊤ := by
  rw [chromaticNumber_circularComplete hd hn]
  exact ENat.natCast_ne_top _

/-- The nonempty finite vertex sets having a common neighbor. -/
def neighborhoodPre {V : Type*} (G : SimpleGraph V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ v, ∀ u ∈ s, G.Adj v u}
  isRelLowerSet_faces := by
    rintro s ⟨hne, v, hv⟩
    exact ⟨hne, fun t hts ht => ⟨ht, v, fun u hu => hv u (hts hu)⟩⟩

theorem mem_neighborhoodPre {V : Type*} {G : SimpleGraph V} {s : Finset V} :
    s ∈ neighborhoodPre G ↔ s.Nonempty ∧ ∃ v, ∀ u ∈ s, G.Adj v u :=
  Iff.rfl

/-- The neighborhood complex of a graph with no isolated vertices. -/
def neighborhoodComplex {V : Type*} (G : SimpleGraph V)
    (hG : ∀ u, ∃ v, G.Adj v u) : AbstractSimplicialComplex V :=
  (neighborhoodPre G).toAbstractSimplicialComplex _ fun u => by
    obtain ⟨v, hv⟩ := hG u
    exact ⟨Finset.singleton_nonempty u, v, by simpa using hv⟩

open Fin.NatCast in
/-- The neighbors of `v` form the arc `[v+d,v+n-d]_n`. -/
theorem circularComplete_adj_iff_mem_interval {n d : ℕ} [NeZero n]
    (hd : 1 ≤ d) (hn : 2 * d ≤ n) (v u : Fin n) :
    (circularComplete n d).Adj v u ↔
      u ∈ cyclicInterval n (v + (d : Fin n)) (n - 2 * d) := by
  have hdlt : d < n := by omega
  have hklt : n - 2 * d < n := by omega
  rw [circularComplete_adj, mem_cyclicInterval_iff hklt,
    val_add_natCast_of_lt v hdlt]
  have hv := v.isLt
  have hu := u.isLt
  have heq : v = u ↔ v.val = u.val := Fin.ext_iff
  by_cases hvu : v.val ≤ u.val
  · rw [Nat.dist_eq_sub_of_le hvu]
    split_ifs <;> omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega : u.val ≤ v.val)]
    split_ifs <;> omega

open Fin.NatCast in
/-- Circular complete graphs in the paper's parameter range have no isolated vertices. -/
theorem circularComplete_no_isolated {n d : ℕ} [NeZero n]
    (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    ∀ u, ∃ v, (circularComplete n d).Adj v u := by
  intro u
  refine ⟨u - (d : Fin n), ?_⟩
  rw [circularComplete_adj_iff_mem_interval hd hn, sub_add_cancel]
  exact mem_cyclicInterval_self u _

open Fin.NatCast in
/-- The neighborhood complex of `K_{n/d}` is `N(n,n-2d)` (Section 4,
arXiv:1410.4336). The two precomplexes have exactly the same nonempty faces. -/
theorem neighborhoodPre_circularComplete {n d : ℕ} [NeZero n]
    (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    neighborhoodPre (circularComplete n d) = nervePre n (n - 2 * d) := by
  classical
  rw [nervePre_eq]
  apply SetLike.ext
  intro s
  rw [mem_neighborhoodPre, mem_generated]
  constructor
  · rintro ⟨hs, v, hv⟩
    refine ⟨hs, _, ⟨v + (d : Fin n), rfl⟩, ?_⟩
    intro u hu
    exact (circularComplete_adj_iff_mem_interval hd hn v u).mp (hv u hu)
  · rintro ⟨hs, _, ⟨v, rfl⟩, hv⟩
    refine ⟨hs, v - (d : Fin n), ?_⟩
    intro u hu
    rw [circularComplete_adj_iff_mem_interval hd hn, sub_add_cancel]
    exact hv hu

end NerveArcs
