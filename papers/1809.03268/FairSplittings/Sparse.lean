module

public import FairSplittings.Padding

/-!
# Sparse graphs with a path

Theorems 5.3(a) and 5.5 of arXiv:1809.03268. After adding a part of new isolated vertices, the
vertex count is `(q - 1) * n + 1` with `n` at least the number of parts plus one. Engström's
obstruction (Theorem 5.1) and Theorem 4.4 give an almost fair splitting of the enlarged vertex
set, which restricts to the original one. Enough new vertices can always be added, so the proof
does not use the bound `|V| ≥ (q - 1)(m + 2) + 1` of Theorem 5.3(a)
(`theorem_5_3_a_general`). Theorem 5.5 follows from this form, for every number of parts.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {q m N : ℕ}

/-- Theorem 5.3(a) of arXiv:1809.03268 with the library's neighbourhood counts, for a graph `G`
covered by a simple path `P` and a graph `G₀` satisfying Engström's condition. -/
theorem exists_almostFair_of_engstrom_path (hpp : IsPrimePow q)
    (G P G₀ : SimpleGraph (Fin (N + 1))) [DecidableRel G₀.Adj] (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hP : IsSimplePath P) (hG : G ≤ G₀ ⊔ P)
    (h : ∀ v, 2 * (IndCx.nbr G₀ univ v).card + (IndCx.nbr2 G₀ univ v).card < q) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting c S := by
  classical
  have hq := hpp.two_le
  obtain ⟨n', N', hNN, hpad, rfl, hn'⟩ := exists_padding hq N m
  have hV' := padColor_parts_large hNN c hV hpad
  have hno := not_exists_srMap_of_engstrom (n := n') hpp (G₀.map (padEmb hNN)) le_rfl
    (engstrom_map G₀ (padEmb hNN) (by omega) h)
  obtain ⟨S, hS, hfair⟩ := theorem_4_4 hq (m := m + 1) hn' (G₀.map (padEmb hNN))
    (padColor _ c) hV' le_rfl hno (G.map (padEmb hNN)) (P.map (padEmb hNN))
    (hP.map_padEmb hNN) (by
      intro x y hxy
      obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hxy
      rcases hG hab with h₀ | h₁
      · exact Or.inl (SimpleGraph.map_adj_apply.mpr h₀)
      · exact Or.inr (SimpleGraph.map_adj_apply.mpr h₁))
  exact ⟨fun i => restrictPad hNN (S i), fun i => (hS i).restrictPad,
    almostFair_restrictPad hNN c hfair⟩

/-- Theorem 5.3(a) of arXiv:1809.03268 without the bound on the number of vertices. -/
theorem theorem_5_3_a_general (hpp : IsPrimePow q) (G P : SimpleGraph (Fin (N + 1)))
    [DecidableRel G.Adj] [DecidableRel P.Adj] (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hP : IsSimplePath P)
    (h : ∀ v, 2 * (G \ P).degree v + (distTwo (G \ P) v).card < q) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting c S := by
  refine exists_almostFair_of_engstrom_path hpp G P (G \ P) c hV hP (fun v w hvw => ?_)
    (engstrom_nbr_of_degree (G \ P) h)
  by_cases hp : P.Adj v w
  · exact Or.inr hp
  · exact Or.inl ⟨hvw, hp⟩

/-- **Theorem 5.3(a) of arXiv:1809.03268**: let `q` be a prime power, let the parts of the
vertex set have at least `q - 1` vertices each and let there be at least `(q - 1)(m + 2) + 1`
vertices. If, after deleting the edges of a simple path `P` from `G`, every vertex satisfies
`2 |N(v)| + |N²(v)| < q`, then `G` has an almost fair splitting by `q` independent sets. -/
theorem theorem_5_3_a (hpp : IsPrimePow q) (G P : SimpleGraph (Fin (N + 1)))
    [DecidableRel G.Adj] [DecidableRel P.Adj] (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (_hN : (q - 1) * (m + 2) + 1 ≤ N + 1)
    (hP : IsSimplePath P)
    (h : ∀ v, 2 * (G \ P).degree v + (distTwo (G \ P) v).card < q) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep G (S i)) ∧
      IsAlmostFairSplitting c S :=
  theorem_5_3_a_general hpp G P c hV hP h

/-- The graph without edges is a simple path (of no vertices). -/
theorem isSimplePath_bot : IsSimplePath (⊥ : SimpleGraph (Fin (N + 1))) :=
  ⟨0, Fin.castLEEmb (Nat.zero_le _), fun v w => by simp⟩

/-- **Theorem 5.5 of arXiv:1809.03268**: for a prime power `q` with `2 |N(v)| + |N²(v)| < q` for
every vertex `v` of `G`, and parts with at least `2q - 1` vertices each, there are `q` pairwise
disjoint independent sets, each meeting every part. -/
theorem theorem_5_5 (hpp : IsPrimePow q) (G : SimpleGraph (Fin (N + 1))) [DecidableRel G.Adj]
    (c : Fin (N + 1) → Fin m) (h : ∀ v, 2 * G.degree v + (distTwo G v).card < q)
    (hV : ∀ j, 2 * q - 1 ≤ (part c j).card) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i i', i ≠ i' → Disjoint (S i) (S i')) ∧
      (∀ i, IsIndep G (S i)) ∧ ∀ i j, (S i ∩ part c j).Nonempty := by
  have hq := hpp.two_le
  obtain ⟨S, hS, hfair⟩ := exists_almostFair_of_engstrom_path hpp G ⊥ G c
    (fun j => by have := hV j; omega) isSimplePath_bot le_sup_left
    (engstrom_nbr_of_degree G h)
  refine ⟨S, hfair.disjoint, hS, fun i j => ?_⟩
  have hl := hfair.large i j
  have h2 : 2 ≤ ((part c j).card + 1) / q :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by have := hV j; omega)
  exact card_pos.mp (by omega)

end FairSplittings
