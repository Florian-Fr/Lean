module

public import TopComb.Index.Sphere
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.Algebra.Monoid
public import TopComb.Index.Basic
public import TopComb.Index.FlagComplex
public import TopComb.Index.Signed

@[expose] public section

/-!
# Box complexes of graphs

The box complex `B₀(G)` of a graph as the flag complex of its signed vertices (`BoxComplex.graph`),
and the standard inequalities `χ(G) ≥ ind |B₀(G)| + 1 ≥ coind |B₀(G)| + 1 ≥ ω(G)` ([2609.10402,
§5.4]; `BoxComplex.coloring_index`, `BoxComplex.index_le_colors`, `BoxComplex.clique_coindex`,
`BoxComplex.cliqueNum_coindex`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Graphs.lean`
(general part), `TopologicalFLM/BoxComplex.lean`.
-/

noncomputable section
open Set Topology
namespace TopComb

namespace BoxComplex
variable {V : Type*} (G : SimpleGraph V)
open Signed
/-- B₀ allows either shore to be empty. -/
def compatible : Label V → Label V → Prop
  | .inl _, .inl _ => True
  | .inr _, .inr _ => True
  | .inl i, .inr j => G.Adj i j
  | .inr i, .inl j => G.Adj i j

def graph : FlagComplex.Data (Label V) where
  R := compatible G
  s := flip V
  ss := twice
  symm := by rintro (a|a) (b|b) h <;> first | exact True.intro | exact G.adj_symm h
  swap := by rintro (a|a) (b|b) <;> rfl
  noPair := by rintro (a|a) <;> exact G.loopless.irrefl _

variable [Fintype V] [Nonempty V]
abbrev involution := FlagComplex.flip (graph G)

end BoxComplex

end TopComb

end

/-! The standard box-complex inequalities cited in [2609.10402, §5.4],
χ(G) ≥ ind |B₀(G)| + 1 ≥ coind |B₀(G)| + 1 ≥ ω(G). A proper colouring with d+1 colours
gives an odd map to the d-sphere, and a clique on d+1 vertices spans the boundary of a
(d+1)-dimensional cross-polytope inside B₀(G). -/

@[expose] public section

noncomputable section
open Set Topology Finset
namespace TopComb

namespace BoxComplex
open Signed Examples
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem flip_inl (p : FlagComplex.points (graph G)) (v : V) :
    (involution G p).val (.inl v) = p.val (.inr v) := rfl

theorem flip_inr (p : FlagComplex.points (graph G)) (v : V) :
    (involution G p).val (.inr v) = p.val (.inl v) := rfl

/-- A proper colouring with d+1 colours bounds the index of the box complex by d. -/
theorem coloring_index {d : ℕ} (c : G.Coloring (Fin (d+1))) : IndexLE (involution G) d := by
  classical
  let y (k : Fin (d+1)) (p : FlagComplex.points (graph G)) : ℝ :=
    ∑ v ∈ univ.filter (fun v => c v = k), (p.val (.inl v) - p.val (.inr v))
  refine indexLE_of_coordinates y (fun k => ?_) (fun k p => ?_) (fun p => ?_)
  · exact continuous_finsetSum _ fun v _ =>
      ((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val)
  · simp only [y,flip_inl,flip_inr,← Finset.sum_neg_distrib,neg_sub]
  · by_contra! h
    have hp := p.property
    have nonneg (l : Label V) : 0 ≤ p.val l := hp.1.1 l
    have zero (v : V) : p.val (.inl v) = 0 ∧ p.val (.inr v) = 0 := by
      have hk := h (c v)
      by_cases hpos : ∃ a, c a = c v ∧ p.val (.inl a) ≠ 0
      · exfalso
        obtain ⟨a,ha,hne⟩ := hpos
        have hb (b : V) (hb : c b = c v) : p.val (.inr b) = 0 := by
          by_contra hb'
          have hadj : G.Adj a b := hp.2 (.inl a) (.inr b) hne hb'
          exact c.valid hadj (ha.trans hb.symm)
        have hs : y (c v) p = ∑ b ∈ univ.filter (fun b => c b = c v), p.val (.inl b) := by
          refine sum_congr rfl fun b hb' => ?_
          rw [hb b (mem_filter.mp hb').2,sub_zero]
        rw [hs] at hk
        exact hne ((sum_eq_zero_iff_of_nonneg (fun b _ => nonneg _)).mp hk a (by simp [ha]))
      · push Not at hpos
        have hs : y (c v) p = -∑ b ∈ univ.filter (fun b => c b = c v), p.val (.inr b) := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun b hb' => ?_
          rw [hpos b (mem_filter.mp hb').2,zero_sub]
        rw [hs,neg_eq_zero] at hk
        exact ⟨hpos v rfl,(sum_eq_zero_iff_of_nonneg (fun b _ => nonneg _)).mp hk v (by simp)⟩
    have hsum := hp.1.2
    rw [Fintype.sum_sum_type] at hsum
    simp [zero] at hsum

/-- χ(G) ≥ ind |B₀(G)| + 1: a proper colouring with t colours bounds the index by t-1. -/
theorem index_le_colors [Nonempty V] {t : ℕ} (h : G.Colorable t) : index (involution G) ≤ ↑((t : ℝ) - 1) := by
  obtain ⟨c⟩ := h
  rcases t with _|d
  · exact (c (Classical.arbitrary V)).elim0
  · exact (coloring_index G c).index_le (by push_cast; linarith)

/-- A clique on d+1 vertices gives coind |B₀(G)| ≥ d. -/
theorem clique_coindex {d : ℕ} (c : Fin (d+1) → V) (hc : ∀ i j, i ≠ j → G.Adj (c i) (c j)) :
    CoindexGE (involution G) d := by
  classical
  let L (x : Sphere d) : ℝ := ∑ i, |x.val i|
  have hL (x : Sphere d) : 0 < L x := by
    have hx : x.val ≠ 0 := by
      intro h
      have := x.property
      simp [h] at this
    obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ 0 := by
      by_contra! h
      exact hx (by ext i; exact h i)
    exact (abs_pos.mpr hi).trans_le (single_le_sum (fun j _ => abs_nonneg (x.val j)) (mem_univ i))
  let q (x : Sphere d) : Label V → ℝ := Sum.elim
    (fun v => (∑ i ∈ univ.filter (fun i => c i = v), max (x.val i) 0) / L x)
    (fun v => (∑ i ∈ univ.filter (fun i => c i = v), max (-x.val i) 0) / L x)
  have pos {x : Sphere d} {v : V} (h : (∑ i ∈ univ.filter (fun i => c i = v), max (x.val i) 0) / L x ≠ 0) :
      ∃ i, c i = v ∧ 0 < x.val i := by
    obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp h).1
    exact ⟨i,(mem_filter.mp hi).2,lt_of_not_ge fun h => hne (max_eq_right h)⟩
  have neg {x : Sphere d} {v : V} (h : (∑ i ∈ univ.filter (fun i => c i = v), max (-x.val i) 0) / L x ≠ 0) :
      ∃ i, c i = v ∧ x.val i < 0 := by
    obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp h).1
    exact ⟨i,(mem_filter.mp hi).2,neg_pos.mp (lt_of_not_ge fun h => hne (max_eq_right h))⟩
  have hq (x : Sphere d) : q x ∈ FlagComplex.points (graph G) := by
    refine ⟨⟨fun l => ?_,?_⟩,fun l m hl hm => ?_⟩
    · rcases l with v|v <;> exact div_nonneg (sum_nonneg fun i _ => le_max_right _ _) (hL x).le
    · rw [Fintype.sum_sum_type]
      simp only [q,Sum.elim_inl,Sum.elim_inr]
      rw [← Finset.sum_div,← Finset.sum_div,← add_div,
        Finset.sum_fiberwise univ c (fun i => max (x.val i) 0),
        Finset.sum_fiberwise univ c (fun i => max (-x.val i) 0),← sum_add_distrib]
      simp_rw [max_zero_add_max_neg_zero_eq_abs_self]
      exact div_self (hL x).ne'
    · rcases l with a|a <;> rcases m with b|b
      · exact trivial
      · obtain ⟨i,rfl,hi⟩ := pos hl
        obtain ⟨j,rfl,hj⟩ := neg hm
        exact hc i j (fun e => by rw [e] at hi; linarith)
      · obtain ⟨i,rfl,hi⟩ := neg hl
        obtain ⟨j,rfl,hj⟩ := pos hm
        exact hc i j (fun e => by rw [e] at hi; linarith)
      · exact trivial
  have hcont : Continuous fun x : Sphere d => q x := by
    refine continuous_pi fun l => ?_
    rcases l with v|v
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun x => (hL x).ne')
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun x => (hL x).ne')
  refine ⟨⟨fun x => ⟨q x,hq x⟩,hcont.subtype_mk _⟩,fun x => Subtype.ext (funext fun l => ?_)⟩
  have hLn : L (-x) = L x := by simp [L]
  rcases l with v|v
  · change q (-x) (.inl v) = q x (.inr v)
    simp [q,hLn]
  · change q (-x) (.inr v) = q x (.inl v)
    simp [q,hLn]

/-- ω(G) - 1 ≤ coind |B₀(G)|. -/
theorem cliqueNum_coindex [Nonempty V] : CoindexGE (involution G) (G.cliqueNum - 1) := by
  classical
  obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
  have hpos : 0 < G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  have hcard : G.cliqueNum - 1 + 1 = s.card := by rw [hs.card_eq]; omega
  let c (i : Fin (G.cliqueNum - 1 + 1)) : V := (s.equivFin.symm (Fin.cast hcard i)).val
  refine clique_coindex G c fun i j hij => hs.isClique (s.equivFin.symm _).property
    (s.equivFin.symm _).property fun e => hij ?_
  exact Fin.cast_injective hcard (s.equivFin.symm.injective (Subtype.ext e))

end BoxComplex

end TopComb

end

end
