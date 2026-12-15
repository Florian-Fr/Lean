module

public import EuclideanRips.LinkParity
public import EuclideanRips.Angles
public import EuclideanRips.Apex
public import EuclideanRips.Crosspolytope
public import TopComb.Nerve.Models

/-!
# The vertex links of a planar 2-dimensional normal pseudomanifold

Section 6 of arXiv:1602.04131 (Proposition 6.2). Let `X ⊆ ℝ²` be finite with `R(X)` a
2-dimensional normal pseudomanifold and `v ∈ X`. The link of `v` is a cycle `P 0, …, P (m − 1)`
(`exists_isLinkCycle`). Translated by `−v`, this closed polygon satisfies the hypotheses of the
planar angular lemma `cycle_le_four`:
* no edge passes through `v` (`notMem_segment_link`): the second triangle `{P i, P (i+1), C}` on
  the edge would give `dist v C < 1`, and `{v, P i, P (i+1), C}` would be a face;
* the ray from `v` through `P j` meets no edge `[P i, P (i+1)]` with `j` far from `i`
  (`smul_notMem_segment_link`): beyond the edge `P j` would lie in the triangle
  `{v, P i, P (i+1)}`, and before it Proposition 3.2 applies to the triangle
  `{P i, P (i+1), C}` and the segment `[P j, v]`;
* a generic ray from `v` meets an even number of edges (`even_card_range_rayMeets_link`).
Hence `m = 4` and `R(X_v)` is the boundary `O_1` of the square (`links_two`).
-/

@[expose] public section

noncomputable section

open Finset TopComb
open TopComb.Pseudomanifold (IsNormalPseudomanifold)

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanRips

/-! ### The link polygon -/

variable {X : Finset E2} {v : E2} {m : ℕ} {P : ℕ → E2} (hc : IsLinkCycle X v m P)
include hc

theorem IsLinkCycle.mod_lt (i : ℕ) : i % m < m :=
  Nat.mod_lt i (lt_of_lt_of_le (by norm_num) hc.four_le)

theorem IsLinkCycle.dist_succ (i : ℕ) : dist (P i) (P (i + 1)) < 1 :=
  (hc.dist_lt_one_iff i (i + 1)).2 (Or.inr (Or.inl rfl))

theorem IsLinkCycle.ne_succ (i : ℕ) : P i ≠ P (i + 1) := by
  have := hc.four_le
  rw [Ne, hc.eq_iff, add_one_mod_eq (by omega)]
  have := hc.mod_lt i
  split_ifs <;> omega

theorem IsLinkCycle.mem_X (i : ℕ) : P i ∈ X := (mem_linkPts.1 (hc.mem i)).2.1

theorem IsLinkCycle.ne_center (i : ℕ) : P i ≠ v := (mem_linkPts.1 (hc.mem i)).1

theorem IsLinkCycle.dist_center (i : ℕ) : dist v (P i) < 1 := by
  rw [dist_comm]
  exact (mem_linkPts.1 (hc.mem i)).2.2

variable (hX : IsNormalPseudomanifold (Rips X 1) 2) (hv : v ∈ X)
include hX hv

/-- The second triangle `{P i, P (i + 1), C}` on an edge of the link: its third vertex is at
distance at least `1` from `v`. -/
theorem IsLinkCycle.exists_third (i : ℕ) :
    ∃ C ∈ X, C ≠ P i ∧ C ≠ P (i + 1) ∧ dist (P i) C < 1 ∧ dist (P (i + 1)) C < 1 ∧
      ¬dist v C < 1 := by
  obtain ⟨C, hC, hCv, hCa, hCb, hCa', hCb'⟩ :=
    exists_commonNbr_ne hX (hc.mem_X i) (hc.mem_X (i + 1)) (hc.ne_succ i) (hc.dist_succ i) v
  refine ⟨C, hC, hCa, hCb, by rw [dist_comm]; exact hCa', by rw [dist_comm]; exact hCb',
    fun h => not_adjacent_triangle hX (hc.mem_X i) (hc.mem_X (i + 1)) hC hv (hc.ne_succ i)
      hCa.symm hCb.symm (hc.ne_center i).symm (hc.ne_center (i + 1)).symm hCv.symm
      (hc.dist_succ i) (by rw [dist_comm]; exact hCb') (by rw [dist_comm]; exact hCa')
      (hc.dist_center i) (hc.dist_center (i + 1)) h⟩

/-- No edge of the link of `v` passes through `v`. -/
theorem notMem_segment_link (i : ℕ) : (0 : E2) ∉ segment ℝ (P i - v) (P (i + 1) - v) := by
  intro h
  rw [mem_segment_sub_iff, add_zero] at h
  obtain ⟨C, -, -, -, hC1, hC2, hCv⟩ := hc.exists_third hX hv i
  exact hCv ((convex_ball C 1).segment_subset (by rwa [Metric.mem_ball])
    (by rwa [Metric.mem_ball]) h)

/-- The ray from `v` through a vertex `P j` of the link meets no edge `[P i, P (i + 1)]` incident
neither to `P j` nor to one of its neighbors. -/
theorem smul_notMem_segment_link (i j : ℕ) (h1 : j % m ≠ (i + m - 1) % m) (h2 : j % m ≠ i % m)
    (h3 : j % m ≠ (i + 1) % m) (h4 : j % m ≠ (i + 2) % m) (s : ℝ) (hs : 0 < s) :
    s • (P j - v) ∉ segment ℝ (P i - v) (P (i + 1) - v) := by
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hc.four_le
  have hi := hc.mod_lt i
  have hj := hc.mod_lt j
  have hi1 := hc.mod_lt (i + 1)
  have e1 := add_one_mod_eq hm i
  have e2 := add_one_mod_eq hm j
  have e3 := add_sub_one_mod_eq hm i
  have e4 := add_one_mod_eq hm (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring] at e4
  have hfi : ¬dist (P i) (P j) < 1 := by
    rw [hc.dist_lt_one_iff]
    split_ifs at e1 e2 e3 e4 <;> omega
  have hfi' : ¬dist (P (i + 1)) (P j) < 1 := by
    rw [hc.dist_lt_one_iff, show i + 1 + 1 = i + 2 by ring]
    split_ifs at e1 e2 e3 e4 <;> omega
  intro h
  rw [mem_segment_sub_iff] at h
  obtain ⟨α, β, hα, hβ, hαβ, hx⟩ := h
  have h0 := congrArg (fun x : E2 => x 0) hx
  have h1' := congrArg (fun x : E2 => x 1) hx
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1'
  rcases le_total 1 s with hs1 | hs1
  · -- `P j` lies in the triangle `{v, P i, P (i + 1)}`
    have hPj : P j = (1 - 1 / s) • v + (α / s) • P i + (β / s) • P (i + 1) := by
      ext k
      fin_cases k <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
        field_simp <;> linarith
    apply hfi
    rw [dist_comm, hPj]
    exact dist_combo_lt_one (hc.dist_center i) (by simp) (by rw [dist_comm]; exact hc.dist_succ i)
      (by rw [sub_nonneg, div_le_one hs]; exact hs1) (div_nonneg hα hs.le) (div_nonneg hβ hs.le)
      (by field_simp; linarith)
  · -- the segment `[P j, v]` meets the triangle `{P i, P (i + 1), C}`
    obtain ⟨C, hC, hCi, hCi', hiC, hi'C, hCv⟩ := hc.exists_third hX hv i
    have hmeet : (convexHull ℝ {P j, v} ∩ convexHull ℝ {P i, P (i + 1), C}).Nonempty := by
      refine ⟨v + s • (P j - v), ?_, ?_⟩
      · rw [convexHull_pair]
        refine ⟨s, 1 - s, hs.le, by linarith, by ring, ?_⟩
        simp only [smul_sub, sub_smul, one_smul]
        abel
      · refine convexHull_mono
          (Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))) ?_
        rw [convexHull_pair, ← hx]
        exact ⟨α, β, hα, hβ, hαβ, rfl⟩
    obtain ⟨Z, hZ, hZd⟩ := proposition_3_2 (hc.dist_succ i) hi'C
      (by rw [dist_comm]; exact hiC) (by rw [dist_comm]; exact hc.dist_center j) hmeet
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ hZd
    rcases hZ with rfl | rfl | rfl | rfl | rfl
    · exact hfi (hZd _ (by simp))
    · exact hfi' (hZd _ (by simp))
    · exact hCv (by rw [dist_comm]; exact hZd _ (by simp))
    · exact hfi (by rw [dist_comm]; exact hZd _ (by simp))
    · exact hCv (hZd _ (by simp))

open Classical in
/-- A generic ray from `v` meets an even number of edges of the link polygon. -/
theorem even_card_range_rayMeets_link :
    ∃ Z : Finset E2, ∀ u : E2, u ≠ 0 → (∀ z ∈ Z, ∀ s : ℝ, 0 < s → z ≠ s • u) →
      (∀ i, ∀ s : ℝ, 0 < s → P i - v ≠ s • u) →
      Even ((range m).filter
        fun i => ∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ (P i - v) (P (i + 1) - v)).card := by
  refine ⟨X.image (· - v) ∪ X.image (v - ·), fun u hu hZ _ => ?_⟩
  have hgen : ∀ x ∈ X, x ≠ v → cross u (x - v) ≠ 0 := by
    intro x hx hxv h
    obtain ⟨t, ht⟩ := exists_eq_smul_of_cross_eq_zero hu h
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · exact hZ (v - x) (mem_union_right _ (mem_image_of_mem _ hx)) (-t) (by linarith)
        (by rw [neg_smul, ← ht, neg_sub])
    · exact hxv (sub_eq_zero.1 (by rw [ht, zero_smul]))
    · exact hZ (x - v) (mem_union_left _ (mem_image_of_mem _ hx)) t ht0 ht
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hc.four_le
  have hmod : ∀ k, P (k % m) = P k := fun k => (hc.eq_iff _ _).2 (Nat.mod_mod k m)
  have hsucc : ∀ k, P (k % m + 1) = P (k + 1) :=
    fun k => (hc.eq_iff _ _).2 ((Nat.mod_modEq k m).add_right 1)
  have hcard : ((range m).filter
      fun i => ∃ s : ℝ, 0 < s ∧ s • u ∈ segment ℝ (P i - v) (P (i + 1) - v)).card =
      ((edgesMet X v u).filter fun e => insert v e ∈ Rips X 1).card := by
    refine card_bij (fun i _ => ({P i, P (i + 1)} : Finset E2)) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi ⊢
      have hpair := pair_mem_Rips_one.2 ⟨hc.mem_X i, hc.mem_X (i + 1), hc.dist_succ i⟩
      refine ⟨mem_edgesMet.2 ⟨hpair, card_pair (hc.ne_succ i), ?_, rayMeets_pair.2 hi.2⟩,
        insert_mem_Rips hpair hv ?_⟩
      · simp [(hc.ne_center i).symm, (hc.ne_center (i + 1)).symm]
      · simp [hc.dist_center i, hc.dist_center (i + 1)]
    · intro i hi j hj h
      simp only [mem_filter, mem_range] at hi hj
      have e1 := add_one_mod_eq hm i
      have e2 := add_one_mod_eq hm j
      have := hc.four_le
      rcases eq_or_eq_of_pair_eq h (hc.ne_succ j) with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rwa [hc.eq_iff, Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at h1
      · rw [hc.eq_iff] at h1 h2
        simp only [Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at h1 h2 e1 e2
        split_ifs at e1 e2 <;> omega
    · intro e he
      rw [mem_filter, mem_edgesMet] at he
      obtain ⟨⟨-, he2, hve, hM⟩, hins⟩ := he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
      have hR := (mem_Rips_iff one_pos).1 hins
      simp only [mem_insert, mem_singleton, not_or] at hve
      obtain ⟨i, rfl⟩ := hc.surj a (mem_linkPts.2 ⟨Ne.symm hve.1, hR.2.1 (by simp),
        hR.2.2 a (by simp) v (by simp)⟩)
      obtain ⟨j, rfl⟩ := hc.surj b (mem_linkPts.2 ⟨Ne.symm hve.2, hR.2.1 (by simp),
        hR.2.2 b (by simp) v (by simp)⟩)
      rcases (hc.dist_lt_one_iff i j).1 (hR.2.2 _ (by simp) _ (by simp)) with h | h | h
      · exact absurd ((hc.eq_iff i j).2 h) hab
      · have hPj : P (i + 1) = P j := (hc.eq_iff _ _).2 h.symm
        refine ⟨i % m, mem_filter.2 ⟨mem_range.2 (hc.mod_lt i), ?_⟩, ?_⟩
        · rw [hmod, hsucc, hPj, ← rayMeets_pair]
          exact hM
        · rw [hmod, hsucc, hPj]
      · have hPi : P (j + 1) = P i := (hc.eq_iff _ _).2 h.symm
        refine ⟨j % m, mem_filter.2 ⟨mem_range.2 (hc.mod_lt j), ?_⟩, ?_⟩
        · rw [hmod, hsucc, hPi, ← rayMeets_pair, pair_comm]
          exact hM
        · rw [hmod, hsucc, hPi, pair_comm]
  rw [hcard]
  exact even_card_linkEdges_rayMeets hX hv hu hgen

omit hc hX hv

/-- The labels `0, 1, 2, 3` of the vertices `(0, false), (1, false), (0, true), (1, true)` of
`O_1` around the square. -/
def squareIndex (p : Fin 2 × Bool) : ℕ := p.1 + if p.2 then 2 else 0

theorem squareIndex_injective (p q : Fin 2 × Bool) :
    squareIndex p % 4 = squareIndex q % 4 → p = q := by
  revert p q
  decide

theorem exists_squareIndex_eq (n : ℕ) (hn : n < 4) : ∃ p, squareIndex p = n := by
  revert n
  decide

theorem squareIndex_adjacent_iff (p q : Fin 2 × Bool) :
    (squareIndex p % 4 = squareIndex q % 4 ∨ squareIndex q % 4 = (squareIndex p + 1) % 4 ∨
      squareIndex p % 4 = (squareIndex q + 1) % 4) ↔ ¬(p.1 = q.1 ∧ p.2 ≠ q.2) := by
  revert p q
  decide

/-- Proposition 6.2 of arXiv:1602.04131, the link of a vertex: if `R(X)`, `X ⊆ ℝ²` finite, is a
2-dimensional normal pseudomanifold, then the link `R(X_v)` of every vertex `v` is isomorphic to
the boundary `O_1` of the square. -/
theorem links_two (X : Finset E2) (hX : IsNormalPseudomanifold (Rips X 1) 2) (v : E2)
    (hv : v ∈ X) : ∃ f : Fin 2 × Bool ↪ E2, Finset.univ.map f = linkPts X v ∧
      Rips (linkPts X v) 1 = (Nerve.crossBoundary 2).map f := by
  obtain ⟨m, P, hc⟩ := exists_isLinkCycle hX hv
  have hle : m ≤ 4 := cycle_le_four (fun i => P i - v)
    (fun i => by simp only [hc.periodic]) (notMem_segment_link hc hX hv)
    (fun i j h1 h2 h3 h4 s hs => smul_notMem_segment_link hc hX hv i j h1 h2 h3 h4 s hs)
    (even_card_range_rayMeets_link hc hX hv)
  obtain rfl : m = 4 := le_antisymm hle hc.four_le
  let f : Fin 2 × Bool ↪ E2 :=
    ⟨fun p => P (squareIndex p), fun p q h => squareIndex_injective p q ((hc.eq_iff _ _).1 h)⟩
  have hmap : univ.map f = linkPts X v := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      exact hc.mem _
    · intro hx
      obtain ⟨i, rfl⟩ := hc.surj x hx
      obtain ⟨p, hp⟩ := exists_squareIndex_eq (i % 4) (Nat.mod_lt _ (by norm_num))
      exact ⟨p, (hc.eq_iff _ _).2 (by simp only [hp, Nat.mod_mod])⟩
  refine ⟨f, hmap, ?_⟩
  rw [← hmap]
  refine (Rips_eq_map_iff f rfl).2 fun p q => (hc.dist_lt_one_iff _ _).trans
    ((squareIndex_adjacent_iff p q).trans ?_)
  obtain ⟨i, b⟩ := p
  obtain ⟨k, c⟩ := q
  simp only [Prod.mk.injEq, ne_eq]
  tauto

end EuclideanRips
