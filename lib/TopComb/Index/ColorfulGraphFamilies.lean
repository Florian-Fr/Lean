module

public import TopComb.Combinatorics.WideColoring
public import TopComb.Index.MycielskiBoxComplex
public import TopComb.Index.PrescribedBipartition

@[expose] public section

/-!
# Graphs with sharp topological lower bound for the chromatic number

Families of finite graphs with `χ(G) = coind B₀(G) + 1`, to which the theorem of Simonyi and Tardos
on colorful complete bipartite subgraphs (`TopComb.hasPrescribedBipartitions_of_coindexGE`) applies
(G. Simonyi and G. Tardos, *Colorful subgraphs in Kneser-like graphs*, Corollary 5):

* the graphs `W(s, t)` for `s ≥ 1` and `t ≥ 2`
  (`TopComb.BoxComplex.coindexGE_wideColoringGraph`);
* the circular complete graphs `K_{p/q}` for which `⌈p/q⌉ = 2m + 1` is odd
  (`TopComb.BoxComplex.coindexGE_circularCompleteGraph`);
* the generalized Mycielski graphs of all such graphs
  (`TopComb.hasPrescribedBipartitions_mycielskiGraph`).

The first two follow from the existence of graphs with a wide `t`-coloring and coindex `t - 1`
(`TopComb.exists_isWideColoring_coindexGE`), here iterated generalized Mycielski graphs of an edge,
and from the homomorphisms of `TopComb.Combinatorics.WideColoring`. For `K_{p/q}` with `⌈p/q⌉` even
and `p/q` not an integer the conclusion on complete bipartite subgraphs does not hold
(`TopComb.not_hasPrescribedBipartitions_circularCompleteGraph`). Kneser and Schrijver graphs, Borsuk
graphs and the graphs `U(t + 1, ⌊(t + 3)/2⌋)` are in `TopComb.Index.PrescribedBipartition`,
`TopComb.Index.BorsukGraph` and `TopComb.Index.LocalColoringGraph`.

## References

* G. Simonyi, G. Tardos, *Colorful subgraphs in Kneser-like graphs*, European J. Combin. 28 (2007),
  2188–2200, arXiv:math/0512019.
-/

open Finset

namespace TopComb

open Examples

/-- For all `s` and `d` there is a finite graph without isolated vertices that has an `s`-wide
coloring with `d + 2` colors and an odd map from `Sᵈ⁺¹` to its box complex `B₀`. -/
theorem exists_isWideColoring_coindexGE {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : V → Fin (d + 2)),
      IsWideColoring G s c ∧ (∀ v, ∃ w, G.Adj v w) ∧
        CoindexGE (BoxComplex.involution G) (d + 1) := by
  induction d with
  | zero =>
    refine ⟨Fin 2, inferInstance, ⊤, fun v => v, fun u v p hp hlt => ?_, fun v => ⟨v + 1, ?_⟩,
      BoxComplex.clique_coindex _ id fun i j h => h⟩
    · -- in an edge the parity of the length of a walk tells whether its ends are equal
      have key : p.length % 2 = (u.val + v.val) % 2 := by
        clear hp hlt
        induction p with
        | nil => simp only [SimpleGraph.Walk.length_nil]; omega
        | cons h p ih =>
          have h1 := Fin.val_ne_of_ne h.ne
          rw [SimpleGraph.Walk.length_cons]
          omega
      intro huv
      have huv' : u.val = v.val := congrArg Fin.val huv
      obtain ⟨k, hk⟩ := hp
      omega
    · fin_cases v <;> simp
  | succ d ih =>
    obtain ⟨V, _, G, c, hc, hG, h⟩ := ih
    refine ⟨Option (V × Fin (4 * s)), inferInstance, mycielskiGraph (4 * s) G, wideExtension s c,
      hc.mycielskiGraph, ?_, BoxComplex.coindexGE_mycielskiGraph (by omega) h⟩
    have hV : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      exact not_isEmpty_iff.2 h.nonempty (BoxComplex.isEmpty_points_of_colorable_zero G
        (G.colorable_zero_iff.2 hV))
    rintro (_ | ⟨v, i⟩)
    · exact ⟨some (hV.some, ⟨0, by omega⟩), rfl⟩
    · obtain ⟨w, hw⟩ := hG v
      by_cases hi : i.val + 1 = 4 * s
      · exact ⟨some (w, i), hw, Or.inr (Or.inr ⟨hi, hi⟩)⟩
      · exact ⟨some (w, ⟨i.val + 1, by have := i.2; omega⟩), hw, Or.inl rfl⟩

namespace BoxComplex

/-- `coind B₀(W(s, t)) ≥ t - 1` for `t = d + 2` and `s ≥ 1`. -/
theorem coindexGE_wideColoringGraph {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    CoindexGE (involution (wideColoringGraph s (d + 2))) (d + 1) := by
  obtain ⟨V, _, G, c, hc, hG, h⟩ := exists_isWideColoring_coindexGE hs d
  exact coindexGE_of_hom (hc.toHom hs hG) h

/-- `coind B₀(K_{p/q}) ≥ 2m` for `p/q > 2m`. -/
theorem coindexGE_circularCompleteGraph {p q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (h : 2 * m * q < p) : CoindexGE (involution (circularCompleteGraph p q)) (2 * m) := by
  obtain ⟨s, hs, ⟨f⟩⟩ := nonempty_hom_circularCompleteGraph hq hm h
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = d + 1 := ⟨2 * m - 1, by omega⟩
  rw [hd] at f ⊢
  exact coindexGE_of_hom f (coindexGE_wideColoringGraph hs d)

end BoxComplex

/-! ### Chromatic numbers -/

/-- `W(s, t)` has chromatic number `t` for `s ≥ 1` and `t = d + 2`. -/
theorem chromaticNumber_wideColoringGraph {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    (wideColoringGraph s (d + 2)).chromaticNumber = (d + 2 : ℕ) :=
  le_antisymm (SimpleGraph.Colorable.chromaticNumber_le
      ⟨(isWideColoring_wideColoringGraph s (d + 2)).toColoring hs⟩)
    (BoxComplex.coindexGE_succ_le_chromaticNumber _ (BoxComplex.coindexGE_wideColoringGraph hs d))

/-! ### Colorful complete bipartite subgraphs -/

/-- Corollary 5(v) of arXiv:math/0512019: the graphs `W(s, t)` for `s ≥ 1` and `t ≥ 2`. -/
theorem hasPrescribedBipartitions_wideColoringGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) :
    HasPrescribedBipartitions (wideColoringGraph s t) t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact hasPrescribedBipartitions_of_coindexGE (BoxComplex.coindexGE_wideColoringGraph hs d)

/-- Corollary 5(vi) of arXiv:math/0512019: the circular complete graphs `K_{p/q}` for which
`t = ⌈p/q⌉` is odd and at least `3`. -/
theorem hasPrescribedBipartitions_circularCompleteGraph {p q t : ℕ} (hq : 1 ≤ q) (ht : Odd t)
    (ht3 : 3 ≤ t) (h1 : (t - 1) * q < p) :
    HasPrescribedBipartitions (circularCompleteGraph p q) t := by
  obtain ⟨m, rfl⟩ := ht
  exact hasPrescribedBipartitions_of_coindexGE
    (BoxComplex.coindexGE_circularCompleteGraph hq (by omega) (by simpa using h1))

/-- Corollary 5(vii) of arXiv:math/0512019: the generalized Mycielski graphs `M_r(G)` with `t + 1`
colors for a graph `G` with `coind B₀(G) ≥ t - 1`, where `t = d + 1`. By
`TopComb.BoxComplex.coindexGE_mycielskiGraph` the graph `M_r(G)` satisfies the hypothesis for
`d + 1`, so this covers iterated constructions. -/
theorem hasPrescribedBipartitions_mycielskiGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d r : ℕ} (hr : 1 ≤ r) (h : CoindexGE (BoxComplex.involution G) d) :
    HasPrescribedBipartitions (mycielskiGraph r G) (d + 2) :=
  hasPrescribedBipartitions_of_coindexGE (BoxComplex.coindexGE_mycielskiGraph hr h)

/-- Section 3.2.6 of arXiv:math/0512019: if `⌈p/q⌉ = 2m` is even and `p/q` is not an integer, the
proper coloring `i ↦ ⌊i/q⌋` of `K_{p/q}` with `2m` colors has no complete bipartite subgraph with
all even colors on one side and all odd colors on the other side. -/
theorem not_hasPrescribedBipartitions_circularCompleteGraph {p q m : ℕ} (hm : 1 ≤ m)
    (h2 : p < 2 * m * q) :
    ¬ HasPrescribedBipartitions (circularCompleteGraph p q) (2 * m) := by
  intro h
  have hq : 0 < q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h2
  let c : (circularCompleteGraph p q).Coloring (Fin (2 * m)) := SimpleGraph.Coloring.mk
    (fun i => ⟨i.val / q, (Nat.div_lt_iff_lt_mul hq).2 (i.2.trans h2)⟩) fun {i j} hij heq => by
      have h3 : i.val / q = j.val / q := congrArg Fin.val heq
      have h4 := Nat.div_add_mod i.val q
      have h5 := Nat.div_add_mod j.val q
      have h6 := Nat.mod_lt i.val hq
      have h7 := Nat.mod_lt j.val hq
      rw [h3] at h4
      have := hij.2.1
      omega
  obtain ⟨f, hf, hadj⟩ := h c (univ.filter fun i => i.val % 2 = 0)
  have hc (k : ℕ) (hk : k < 2 * m) : k * q ≤ (f ⟨k, hk⟩).val ∧ (f ⟨k, hk⟩).val < (k + 1) * q := by
    have h3 : (f ⟨k, hk⟩).val / q = k := congrArg Fin.val (hf ⟨k, hk⟩)
    exact ⟨(Nat.le_div_iff_mul_le hq).1 h3.ge, (Nat.div_lt_iff_lt_mul hq).1 (by omega)⟩
  have hadj' {j k : ℕ} (hj : j < 2 * m) (hk : k < 2 * m) (hjk : (j + k) % 2 = 1) :
      (circularCompleteGraph p q).Adj (f ⟨j, hj⟩) (f ⟨k, hk⟩) := by
    rcases Nat.mod_two_eq_zero_or_one j with h3 | h3
    · exact hadj _ (by simp [h3]) _ (by simp; omega)
    · exact (hadj ⟨k, hk⟩ (by simp; omega) ⟨j, hj⟩ (by simp; omega)).symm
  have hstep (k : ℕ) (hk : k < 2 * m) :
      (f ⟨0, by omega⟩).val + k * q ≤ (f ⟨k, hk⟩).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 := ih (by omega)
      have h4 := (hadj' (j := k) (k := k + 1) (by omega) hk (by omega)).2.1
      have h5 := hc k (by omega)
      have h6 := hc (k + 1) hk
      rw [Nat.add_mul, one_mul] at h6 ⊢
      rw [Nat.add_mul, one_mul] at h5
      omega
  have h3 := hstep (2 * m - 1) (by omega)
  have h4 := (hadj' (j := 0) (k := 2 * m - 1) (by omega) (by omega) (by omega)).2.2
  have h5 : 2 * m * q = (2 * m - 1) * q + q := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

end TopComb
