module

public import PaperLib.Combinatorics.Hypergraph.FractionalMatching

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# Füredi's bound for hypergraphs of bounded rank

For a finite hypergraph `H` whose hyperedges are nonempty and have at most `r ≥ 1` vertices,
every fractional matching `w` has weight at most `(r - 1 + 1/r) ν(H)`
(`fracMatchingWeight_le_of_rank_le`), so `ν*(H) ≤ (r - 1 + 1/r) ν(H)`. This is the general
half of Theorem 1 of Z. Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*,
Combinatorica **1** (1981), 155–162; the partite half is
`Hypergraph.IsPartite.fracMatchingWeight_le_of_matchingNum_le` (vendored PaperLib).

The proof is the fractional local-ratio argument of Y. H. Chan and L. C. Lau (*On linear and
semidefinite programming relaxations for hypergraph matching*, Math. Program. 135 (2012)) in the
form of O. Parekh and D. Pritchard (arXiv:1604.00322, §2, Lemmas "count" and "highvalue"):

* replace `w` by a fractional matching of at least the same weight whose positive hyperedges have
  linearly independent incidence vectors on the tight vertices
  (`HasNonemptyEdges.exists_linearIndependent_tightIncVec_of_isFracMatching`), so that there are
  at most as many positive hyperedges as tight vertices
  (`card_posEdgesFinset_le_card_tightVertsFinset`);
* double counting then gives a tight vertex of degree at most `r` in the support, hence a
  positive hyperedge `f` with `w f ≥ 1/r` (`exists_heavy_edge_of_rank_le`);
* the hyperedges meeting `f` carry total weight at most
  `|f| - (|f| - 1) w f ≤ r - 1 + 1/r`, and deleting the vertices of `f` lowers the matching
  number by at least one, so induction on the matching number concludes.

The hypothesis `HasNonemptyEdges` excludes the empty hyperedge, on which a fractional matching is
unconstrained.

## Main results

* `TopComb.exists_heavy_edge_of_rank_le`: the heavy hyperedge of an extreme-type fractional
  matching.
* `TopComb.fracMatchingWeight_le_of_rank_le_of_matchingNum_le`,
  `TopComb.fracMatchingWeight_le_of_rank_le`: Füredi's rank bound for fractional matchings.
* `TopComb.exists_isFracVertexCover_cost_le_of_rank_le`: the same bound for the fractional
  covering number.
-/

open scoped Finset
open Hypergraph

namespace TopComb

private lemma furedi_sum_incEdges_eq {V : Type*} [Finite V]
    (H : Hypergraph V) (w : Set V → ℝ) (v : V) :
    ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e =
      ∑ e ∈ (Set.toFinite E(H)).toFinset,
        @ite ℝ (v ∈ e) (Classical.propDecidable _) (w e) 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [mem_incEdges_iff, and_comm]

variable {V : Type*} [Fintype V]

/-- If the positive hyperedges of a fractional matching `w` of a hypergraph of rank at most `r`
have linearly independent incidence vectors on the tight vertices, then some positive hyperedge
`f` has `w f ≥ 1/r`. -/
theorem exists_heavy_edge_of_rank_le {r : ℕ} {H : Hypergraph V}
    (hrank : ∀ e ∈ E(H), e.ncard ≤ r) {w : Set V → ℝ} (hw : H.IsFracMatching' w)
    (hli : LinearIndependent ℝ (H.tightIncVec w)) (hne_pos : (H.posEdgesFinset w).Nonempty) :
    ∃ f ∈ H.posEdgesFinset w, 1 ≤ (r : ℝ) * w f := by
  classical
  by_contra! hall_lt
  let Epos := H.posEdgesFinset w
  let T := H.tightVertsFinset w
  have hcard_le : Epos.card ≤ T.card := card_posEdgesFinset_le_card_tightVertsFinset hli
  have hdeg_gt : ∀ v ∈ T, r + 1 ≤ (Epos.filter (v ∈ ·)).card := fun v hvT ↦ by
    have hload1 : H.vertexLoad w v = 1 := (mem_tightVertsFinset_iff.mp hvT).2
    set Ev := Epos.filter (v ∈ ·)
    have hsum_Ev : ∑ e ∈ Ev, w e = 1 := by
      rw [← hload1, vertexLoad_apply]
      have hsub : Ev ⊆ (Set.toFinite (H.incEdges v)).toFinset := fun e he ↦ by
        obtain ⟨he_pos, hve⟩ := Finset.mem_filter.mp he
        exact (Set.Finite.mem_toFinset _).mpr
          (mem_incEdges_iff.mpr ⟨(mem_posEdgesFinset_iff.mp he_pos).1, hve⟩)
      refine Finset.sum_subset hsub fun e he_inc he_nEv ↦ ?_
      rw [Set.Finite.mem_toFinset, mem_incEdges_iff] at he_inc
      have he_npos : e ∉ Epos := fun h ↦ he_nEv (Finset.mem_filter.mpr ⟨h, he_inc.2⟩)
      exact le_antisymm
        (not_lt.mp fun hpos ↦ he_npos (mem_posEdgesFinset_iff.mpr ⟨he_inc.1, hpos⟩)) (hw.nonneg e)
    rcases Ev.eq_empty_or_nonempty with hEv_emp | hEv_ne
    · rw [hEv_emp] at hsum_Ev; simp at hsum_Ev
    · have hmul_lt : ∑ e ∈ Ev, ((r : ℝ) * w e) < ∑ _ ∈ Ev, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hEv_ne fun e he ↦ hall_lt e (Finset.mem_of_mem_filter e he)
      rw [← Finset.mul_sum, hsum_Ev, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hmul_lt
      have : r < Ev.card := by exact_mod_cast hmul_lt
      omega
  have he_inter_le : ∀ e ∈ Epos, (T.filter (· ∈ e)).card ≤ r := fun e he ↦ by
    refine le_trans ?_ (hrank e (mem_posEdgesFinset_iff.mp he).1)
    rw [Set.ncard_eq_toFinset_card e (Set.toFinite e)]
    exact Finset.card_le_card fun v hv ↦
      (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hv).2
  have hdouble : ∑ v ∈ T, (Epos.filter (v ∈ ·)).card = ∑ e ∈ Epos, (T.filter (· ∈ e)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hsum_ge : (r + 1) * T.card ≤ ∑ v ∈ T, (Epos.filter (v ∈ ·)).card :=
    (show (r + 1) * T.card = ∑ _ ∈ T, (r + 1) by simp [mul_comm]).trans_le
      (Finset.sum_le_sum hdeg_gt)
  have hsum_le : ∑ e ∈ Epos, (T.filter (· ∈ e)).card ≤ r * Epos.card :=
    (Finset.sum_le_sum he_inter_le).trans_eq (by simp [mul_comm])
  have hpos : 0 < Epos.card := Finset.card_pos.mpr hne_pos
  have hrT : r * Epos.card ≤ r * T.card := Nat.mul_le_mul_left r hcard_le
  have := (hsum_ge.trans_eq hdouble).trans (hsum_le.trans hrT)
  nlinarith

/-- **Füredi's rank bound.** If the hyperedges of `H` are nonempty and have at most `r ≥ 1`
vertices and `ν(H) ≤ p`, then every fractional matching of `H` has weight at most
`(r - 1 + 1/r) p`. -/
theorem fracMatchingWeight_le_of_rank_le_of_matchingNum_le {r p : ℕ} (hr : 1 ≤ r)
    {H : Hypergraph V} (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r)
    (hν : H.matchingNum ≤ (p : ℕ∞)) {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r : ℝ) - 1 + 1 / r) * p := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ0 : 0 ≤ (r : ℝ) - 1 + 1 / r := by
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  induction p generalizing H w with
  | zero =>
    have hemp : E(H) = ∅ := by
      by_contra hne_E
      have hpos : 0 < H.matchingNum :=
        H.matchingNum_pos_iff_edgeSet_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr hne_E)
      exact (not_lt_of_ge hν) (by simpa using hpos)
    have hfin_emp : (Set.toFinite E(H)).toFinset = ∅ := by ext e; simp [hemp]
    rw [fracMatchingWeight_def, hfin_emp]; simp
  | succ p ih =>
    obtain ⟨w₁, hw₁, hw₀_le, hli⟩ := hne.exists_linearIndependent_tightIncVec_of_isFracMatching hw
    let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
    rcases (H.posEdgesFinset w₁).eq_empty_or_nonempty with hemp_pos | hne_pos
    · have hw₁_zero : H.fracMatchingWeight w₁ = 0 := by
        rw [fracMatchingWeight_def]
        refine Finset.sum_eq_zero fun e he ↦ le_antisymm (not_lt.mp fun hpos ↦ ?_) (hw₁.nonneg e)
        exact Finset.notMem_empty e
          (hemp_pos ▸ mem_posEdgesFinset_iff.mpr ⟨(Set.Finite.mem_toFinset _).mp he, hpos⟩)
      exact hw₀_le.trans (hw₁_zero.trans_le (by positivity))
    · obtain ⟨f, hf_pos, hwf⟩ := exists_heavy_edge_of_rank_le hrank hw₁ hli hne_pos
      have hfE : f ∈ E(H) := (mem_posEdgesFinset_iff.mp hf_pos).1
      have hf_ne : f.Nonempty := (hasNonemptyEdges_def H).mp hne f hfE
      let H' : Hypergraph V := H.deleteVertices f
      have hν' : H'.matchingNum ≤ (p : ℕ∞) := by
        rw [matchingNum_def]
        refine sSup_le ?_
        rintro _ ⟨M, hM, rfl⟩
        rw [Set.mem_ofPred_eq, isMatching_iff] at hM
        have hf_notMem_M : f ∉ M := fun hfM ↦ by
          obtain ⟨x, hxf⟩ := hf_ne
          exact Set.disjoint_left.mp (mem_deleteVertices_edgeSet_iff.mp (hM.1 hfM)).2 hxf hxf
        have hM_ins : H.IsMatching (insert f M) := by
          rw [isMatching_iff]
          refine ⟨Set.insert_subset hfE
            (fun e he ↦ (mem_deleteVertices_edgeSet_iff.mp (hM.1 he)).1), ?_⟩
          rw [Set.pairwise_insert_of_symm]
          exact ⟨hM.2, fun e he _ ↦ (mem_deleteVertices_edgeSet_iff.mp (hM.1 he)).2.symm⟩
        have hins_le : (insert f M).encard ≤ ((p + 1 : ℕ) : ℕ∞) :=
          hM_ins.encard_le_matchingNum.trans hν
        rw [Set.encard_insert_of_notMem hf_notMem_M] at hins_le
        have hMf : M.Finite := Set.toFinite M
        rw [hMf.encard_eq_coe_toFinset_card] at hins_le ⊢
        have hcard_le : hMf.toFinset.card + 1 ≤ p + 1 := by exact_mod_cast hins_le
        exact Nat.cast_le.mpr (by omega)
      obtain ⟨hw₁_ind, hw₁_ind_wt⟩ :=
        (H.isSubhypergraph_deleteVertices f).isFracMatching_indicator hw₁
      have hdisj_bound :
          ∑ e ∈ E₀.filter (fun e ↦ Disjoint e f), w₁ e ≤ ((r : ℝ) - 1 + 1 / r) * p := by
        have hfin_eq : (Set.toFinite E(H')).toFinset = E₀.filter (fun e ↦ Disjoint e f) := by
          ext e; simp [H', E₀, mem_deleteVertices_edgeSet_iff]
        rw [← hfin_eq, ← hw₁_ind_wt]
        exact ih (hne.deleteVertices f)
          (fun e he ↦ hrank e (mem_deleteVertices_edgeSet_iff.mp he).1) hν' hw₁_ind
      let E_hit : Finset (Set V) := E₀.filter fun e ↦ ¬ Disjoint e f
      have hf_in_hit : f ∈ E_hit := Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr hfE,
          let ⟨x, hxf⟩ := hf_ne; Set.not_disjoint_iff.mpr ⟨x, hxf, hxf⟩⟩
      let f₀ : Finset V := (Set.toFinite f).toFinset
      set s : ℝ := (f₀.card : ℝ) with hs_def
      have hs_le : s ≤ r := by
        have : f₀.card ≤ r := by
          rw [← Set.ncard_eq_toFinset_card f (Set.toFinite f)]; exact hrank f hfE
        rw [hs_def]; exact_mod_cast this
      have hs_ge : 1 ≤ s := by
        have : 0 < f₀.card := Finset.card_pos.mpr
          (let ⟨x, hxf⟩ := hf_ne; ⟨x, (Set.Finite.mem_toFinset _).mpr hxf⟩)
        rw [hs_def]; exact_mod_cast this
      have hload_f_eq :
          ∑ v ∈ f₀, H.vertexLoad w₁ v = ∑ e ∈ E₀, ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e := by
        simp only [vertexLoad_apply]
        rw [Finset.sum_congr rfl (fun v _ ↦ furedi_sum_incEdges_eq H w₁ v), Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [show (∑ v ∈ f₀, if v ∈ e then w₁ e else 0) =
            ∑ v ∈ f₀, (if v ∈ e then (1 : ℝ) else 0) * w₁ e from
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
          ← Finset.sum_mul, Finset.card_filter]
        push_cast; rfl
      have hhit_term : ∀ e ∈ E_hit,
          (1 + if e = f then s - 1 else 0) * w₁ e ≤ ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e :=
        fun e he ↦ by
        by_cases hef : e = f
        · subst hef
          have hfilt_self : f₀.filter (· ∈ e) = f₀ :=
            Finset.filter_eq_self.mpr fun v hv ↦ (Set.Finite.mem_toFinset _).mp hv
          simp [hfilt_self, hs_def]
        · simp only [hef, ite_false, add_zero, one_mul]
          obtain ⟨x, hxe, hxf⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp he).2
          have hcard1 : (1 : ℝ) ≤ ((f₀.filter (· ∈ e)).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr
              ⟨x, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hxf, hxe⟩⟩
          exact le_mul_of_one_le_left (hw₁.nonneg e) hcard1
      have hhit_sum_le : (∑ e ∈ E_hit, w₁ e) + (s - 1) * w₁ f ≤ s := by
        have hsplit_hit :
            ∑ e ∈ E_hit, (1 + if e = f then s - 1 else 0) * w₁ e =
              (∑ e ∈ E_hit, w₁ e) + (s - 1) * w₁ f := by
          have hcongr : ∀ e ∈ E_hit,
              (1 + if e = f then s - 1 else 0) * w₁ e =
                w₁ e + (if e = f then (s - 1) * w₁ e else 0) :=
            fun _ _ ↦ by split_ifs <;> ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq' E_hit f]
          simp [hf_in_hit]
        calc
          (∑ e ∈ E_hit, w₁ e) + (s - 1) * w₁ f
            = ∑ e ∈ E_hit, (1 + if e = f then s - 1 else 0) * w₁ e := hsplit_hit.symm
          _ ≤ ∑ e ∈ E_hit, ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e := Finset.sum_le_sum hhit_term
          _ ≤ ∑ e ∈ E₀, ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦
                mul_nonneg (Nat.cast_nonneg _) (hw₁.nonneg e)
          _ = ∑ v ∈ f₀, H.vertexLoad w₁ v := hload_f_eq.symm
          _ ≤ ∑ _ ∈ f₀, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
              rw [vertexLoad_apply]; exact hw₁.sum_incEdges_le_one v
          _ = s := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      -- the hyperedges meeting `f` carry weight at most `r - 1 + 1/r`
      have hhit_le : ∑ e ∈ E_hit, w₁ e ≤ (r : ℝ) - 1 + 1 / r := by
        have h1 : (s - 1) * 1 ≤ (s - 1) * ((r : ℝ) * w₁ f) :=
          mul_le_mul_of_nonneg_left hwf (by linarith)
        have h2 : s * ((r : ℝ) - 1) ≤ (r : ℝ) * ((r : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hs_le (by linarith)
        have h3 : (r : ℝ) * (∑ e ∈ E_hit, w₁ e) ≤ (r : ℝ) * ((r : ℝ) - 1 + 1 / r) := by
          have hr' : (r : ℝ) * (1 / r) = 1 := by field_simp
          nlinarith
        exact le_of_mul_le_mul_left h3 hr0
      have htotal_w₁ : H.fracMatchingWeight w₁ ≤ ((r : ℝ) - 1 + 1 / r) * ((p + 1 : ℕ) : ℝ) := by
        rw [fracMatchingWeight_def,
          ← Finset.sum_filter_add_sum_filter_not E₀ (fun e ↦ Disjoint e f)]
        push_cast
        linarith
      exact hw₀_le.trans htotal_w₁

/-- **Füredi's rank bound**, `ν*(H) ≤ (r - 1 + 1/r) ν(H)`: if the hyperedges of `H` are nonempty
and have at most `r ≥ 1` vertices, every fractional matching of `H` has weight at most
`(r - 1 + 1/r) ν(H)`. -/
theorem fracMatchingWeight_le_of_rank_le {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r : ℝ) - 1 + 1 / r) * H.matchingNum.toNat := by
  have hlt : H.matchingNum < ⊤ := H.matchingNum_lt_top (Set.toFinite _)
  exact fracMatchingWeight_le_of_rank_le_of_matchingNum_le hr hne hrank
    (ENat.natCast_toNat hlt.ne).ge hw

/-- **Füredi's rank bound, covering form**, `τ*(H) ≤ (r - 1 + 1/r) ν(H)`: under the same
hypotheses `H` has a fractional vertex cover of cost at most `(r - 1 + 1/r) ν(H)`. -/
theorem exists_isFracVertexCover_cost_le_of_rank_le {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) :
    ∃ y : V → ℝ, H.IsFracVertexCover y ∧
      fracVertexCoverCost y ≤ ((r : ℝ) - 1 + 1 / r) * H.matchingNum.toNat :=
  (hne.exists_isFracVertexCover_cost_le_iff _).mpr
    fun _ hw ↦ fracMatchingWeight_le_of_rank_le hr hne hrank hw

end TopComb
