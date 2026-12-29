module

public import PaperLib.Combinatorics.Hypergraph.FractionalMatching
public import TopComb.Combinatorics.IndependentSetBrooks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional matchings and disjoint projective planes

Let `H` be a finite hypergraph whose hyperedges have at most `r ≥ 3` vertices. The theorem of
Z. Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*, Combinatorica **1**
(1981), 155–162, says that if `H` contains at most `q` pairwise disjoint projective planes of order
`r - 1`, then `τ*(H) ≤ (r - 1) ν(H) + q / r`. In particular, `τ*(H) ≤ (r - 1) ν(H)` if `H` does not
contain a projective plane of order `r - 1`.

The proof considers a fractional matching with linearly independent incidence vectors of the
positive hyperedges on the tight vertices. If some positive hyperedge is met by hyperedges of weight
at most `r - 1`, the bound follows by induction on the matching number. Otherwise all positive
hyperedges have `r` vertices and weight `1 / r`, all their vertices have degree `r`, and two of them
have at most one common vertex. The graph of intersections of these hyperedges has degrees at most
`r (r - 1)`, and the bound follows from `TopComb.exists_isIndepSet_of_degree_le`, since a complete
subgraph with `r (r - 1) + 1` vertices is a projective plane.

## Main results

* `TopComb.fracMatchingWeight_le_of_projectivePlanes`: the theorem of Füredi for fractional
  matchings.
* `TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes`: the theorem for fractional covers.
* `TopComb.fracMatchingWeight_le_of_no_projectivePlane`: the case without projective planes.
* `TopComb.exists_projectivePlanes_of_le_fracMatchingWeight`: if a fractional matching has the
  maximal weight `(r - 1 + 1 / r) ν(H)`, then `H` contains `ν(H)` disjoint projective planes.
-/

@[expose] public section

open Finset Hypergraph

namespace TopComb

/-- The sets in `P` are the lines of a projective plane with `r` points on each line, that is, a
projective plane of order `r - 1`: there are `r (r - 1) + 1` lines with `r` points each, any two
lines have exactly one common point, and any two points are on exactly one line. The points are the
elements of the lines. -/
structure IsProjectivePlaneFamily {V : Type*} (r : ℕ) (P : Set (Set V)) : Prop where
  ncard_eq : P.ncard = r * (r - 1) + 1
  ncard_line : ∀ e ∈ P, e.ncard = r
  inter : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → ∃! v, v ∈ e ∧ v ∈ f
  pair : ∀ u ∈ ⋃₀ P, ∀ v ∈ ⋃₀ P, u ≠ v → ∃! e, e ∈ P ∧ u ∈ e ∧ v ∈ e

variable {V : Type*} [Fintype V]

/-- The graph of intersections of sets. -/
private def meetGraph (V : Type*) : SimpleGraph (Set V) where
  Adj e f := e ≠ f ∧ ¬ Disjoint e f
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- **Regular linear hypergraphs.** Let `E` be a finite family of sets with `r ≥ 3` elements such
that two different sets have at most one common element, and every element of a set is in exactly
`r` sets. There are pairwise disjoint sets `M ⊆ E` and disjoint projective planes `𝒬` in `E` such
that `|E| ≤ r (r - 1) |M| + |𝒬|`. -/
theorem exists_matching_and_projectivePlanes {r : ℕ} (hr : 3 ≤ r) (E : Finset (Set V))
    (hcard : ∀ e ∈ E, e.ncard = r)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ u v, u ∈ e → u ∈ f → v ∈ e → v ∈ f → u = v)
    (hdeg : ∀ e ∈ E, ∀ v ∈ e, #{f ∈ E | v ∈ f} = r) :
    ∃ M ⊆ E, (M : Set (Set V)).PairwiseDisjoint id ∧ ∃ 𝒬 : Finset (Set (Set V)),
      (∀ P ∈ 𝒬, P ⊆ E ∧ IsProjectivePlaneFamily r P) ∧
        (𝒬 : Set (Set (Set V))).PairwiseDisjoint Set.sUnion ∧ #E ≤ r * (r - 1) * #M + #𝒬 := by
  have hcard' : ∀ e ∈ E, #(Set.toFinite e).toFinset = r := fun e he => by
    rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e), hcard e he]
  have hΔ : 3 ≤ r * (r - 1) := by
    calc 3 ≤ 3 * 2 := by norm_num
      _ ≤ _ := Nat.mul_le_mul hr (by omega)
  -- The degrees in the graph of intersections.
  have hdeg' : ∀ e ∈ E, #{f ∈ E | (meetGraph V).Adj e f} ≤ r * (r - 1) := fun e he => by
    calc #{f ∈ E | (meetGraph V).Adj e f}
        ≤ #((Set.toFinite e).toFinset.biUnion fun v => {f ∈ E | v ∈ f}.erase e) := by
          refine card_le_card fun f hf => ?_
          obtain ⟨hfE, hne, hmeet⟩ := mem_filter.mp hf
          obtain ⟨v, hve, hvf⟩ := Set.not_disjoint_iff.mp hmeet
          exact mem_biUnion.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hve,
            mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hfE, hvf⟩⟩⟩
      _ ≤ ∑ v ∈ (Set.toFinite e).toFinset, #({f ∈ E | v ∈ f}.erase e) := card_biUnion_le
      _ = ∑ _v ∈ (Set.toFinite e).toFinset, (r - 1) := sum_congr rfl fun v hv => by
          have hve := (Set.Finite.mem_toFinset _).mp hv
          rw [card_erase_of_mem (mem_filter.mpr ⟨he, hve⟩), hdeg e he v hve]
      _ = r * (r - 1) := by rw [sum_const, hcard' e he, smul_eq_mul]
  obtain ⟨M, hME, hM, 𝒦, h𝒦, hdisj, hle⟩ := exists_isIndepSet_of_degree_le hΔ E hdeg'
  -- The sets which meet a member of a complete subgraph belong to it.
  have hclosed : ∀ K ∈ 𝒦, ∀ e ∈ K, ∀ f ∈ E, ∀ v, v ∈ e → v ∈ f → f ∈ K := by
    intro K hK e he f hf v hve hvf
    obtain ⟨h1, h2, h3⟩ := h𝒦 K hK
    by_cases hef : e = f
    · exact hef ▸ he
    · exact mem_of_adj_of_isClique hdeg' h1 h3 h2 he hf
        ⟨hef, Set.not_disjoint_iff.mpr ⟨v, hve, hvf⟩⟩
  refine ⟨M, hME, fun e he f hf hef => ?_, 𝒦.image fun K : Finset (Set V) => (K : Set (Set V)),
    fun P hP => ?_,
    fun P hP Q hQ hPQ => ?_, ?_⟩
  · by_contra h
    exact hM he hf hef ⟨hef, h⟩
  · obtain ⟨K, hK, rfl⟩ := mem_image.mp hP
    obtain ⟨h1, h2, h3⟩ := h𝒦 K hK
    refine ⟨coe_subset.mpr h1, by rw [Set.ncard_coe_finset, h2], fun e he => hcard e (h1 he),
      fun e he f hf hef => ?_, ?_⟩
    · obtain ⟨v, hve, hvf⟩ := Set.not_disjoint_iff.mp (h3 he hf hef).2
      exact ⟨v, ⟨hve, hvf⟩, fun u hu => hlin e (h1 he) f (h1 hf) hef u v hu.1 hu.2 hve hvf⟩
    · rintro u ⟨e, he, hue⟩ v ⟨g, hg, hvg⟩ huv
      suffices h : ∃ f ∈ K, u ∈ f ∧ v ∈ f by
        obtain ⟨f, hf, huf, hvf⟩ := h
        refine ⟨f, ⟨hf, huf, hvf⟩, fun f' ⟨hf', huf', hvf'⟩ => ?_⟩
        by_contra hne
        exact huv (hlin f' (h1 hf') f (h1 hf) hne u v huf' huf hvf' hvf)
      by_cases hug : u ∈ g
      · exact ⟨g, hg, hug, hvg⟩
      -- The `r` lines through `u` meet `g` in different points.
      have h4 : ∀ f ∈ {f ∈ E | u ∈ f}, f ∈ K ∧ ∃ x, x ∈ f ∧ x ∈ g := fun f hf => by
        obtain ⟨hfE, huf⟩ := mem_filter.mp hf
        have hfK := hclosed K hK e he f hfE u hue huf
        exact ⟨hfK, Set.not_disjoint_iff.mp (h3 hfK hg (by rintro rfl; exact hug huf)).2⟩
      have : Nonempty V := ⟨u⟩
      choose! φ hφ using fun f hf => (h4 f hf).2
      have h5 : ({f ∈ E | u ∈ f}).image φ = (Set.toFinite g).toFinset := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
          exact (Set.Finite.mem_toFinset _).mpr (hφ f hf).2
        · rw [card_image_of_injOn, hcard' g (h1 hg), hdeg e (h1 he) u hue]
          intro f hf f' hf' hff
          have hf2 := mem_filter.mp (mem_coe.mp hf)
          have hf2' := mem_filter.mp (mem_coe.mp hf')
          by_contra hne
          have h6 := hlin f hf2.1 f' hf2'.1 hne u (φ f) hf2.2 hf2'.2 (hφ f hf).1
            (hff ▸ (hφ f' hf').1)
          exact hug (h6 ▸ (hφ f hf).2)
      have h6 : v ∈ ({f ∈ E | u ∈ f}).image φ := h5 ▸ (Set.Finite.mem_toFinset _).mpr hvg
      obtain ⟨f, hf, rfl⟩ := mem_image.mp h6
      exact ⟨f, (h4 f hf).1, (mem_filter.mp hf).2, (hφ f hf).1⟩
  · obtain ⟨K, hK, rfl⟩ := mem_image.mp (mem_coe.mp hP)
    obtain ⟨L, hL, rfl⟩ := mem_image.mp (mem_coe.mp hQ)
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨e, he, hve⟩ ⟨f, hf, hvf⟩
    have h1 := hclosed K hK e he f ((h𝒦 L hL).1 hf) v hve hvf
    exact disjoint_left.mp (hdisj hK hL fun h => hPQ (by rw [h])) h1 hf
  · rwa [card_image_of_injective _ coe_injective]

/-- The load of a vertex as a sum over the positive hyperedges. -/
private theorem vertexLoad_eq_sum_pos {H : Hypergraph V} {w : Set V → ℝ} (hw : H.IsFracMatching' w)
    (v : V) [DecidablePred fun e : Set V => v ∈ e] :
    H.vertexLoad w v = ∑ e ∈ H.posEdgesFinset w with v ∈ e, w e := by
  rw [vertexLoad_apply]
  refine (sum_subset (fun e he => ?_) fun e he h => ?_).symm
  · obtain ⟨h1, h2⟩ := mem_filter.mp he
    exact (Set.Finite.mem_toFinset _).mpr
      (mem_incEdges_iff.mpr ⟨(mem_posEdgesFinset_iff.mp h1).1, h2⟩)
  · rw [Set.Finite.mem_toFinset, mem_incEdges_iff] at he
    exact le_antisymm (not_lt.mp fun hpos => h (mem_filter.mpr
      ⟨mem_posEdgesFinset_iff.mpr ⟨he.1, hpos⟩, he.2⟩)) (hw.nonneg e)

private theorem fracMatchingWeight_eq_sum_pos {H : Hypergraph V} {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) : H.fracMatchingWeight w = ∑ e ∈ H.posEdgesFinset w, w e := by
  rw [fracMatchingWeight_def]
  refine (sum_subset (fun e he => (Set.Finite.mem_toFinset _).mpr
    (mem_posEdgesFinset_iff.mp he).1) fun e he h => ?_).symm
  exact le_antisymm (not_lt.mp fun hpos => h (mem_posEdgesFinset_iff.mpr
    ⟨(Set.Finite.mem_toFinset _).mp he, hpos⟩)) (hw.nonneg e)

open Classical in
omit [Fintype V] in
/-- The sum of the numbers of common vertices of `f` with the positive hyperedges, weighted by a
function `g`. -/
private theorem sum_card_inter (P : Finset (Set V)) (f : Finset V) (g : Set V → ℝ) :
    ∑ v ∈ f, ∑ e ∈ P with v ∈ e, g e = ∑ e ∈ P, (#{v ∈ f | v ∈ e} : ℝ) * g e := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

open Classical in
/-- A lower bound for the sum in `sum_card_inter`: hyperedges that meet `f` have at least one common
vertex with `f`, and `f` has `|f|`. -/
private theorem le_sum_card_inter {P : Finset (Set V)} {f : Set V} (hf : f ∈ P) (hne : f.Nonempty)
    {g : Set V → ℝ} (hg : ∀ e, 0 ≤ g e) :
    (∑ e ∈ P with ¬ Disjoint e f, g e) + (#(Set.toFinite f).toFinset - 1 : ℝ) * g f ≤
      ∑ e ∈ P, (#{v ∈ (Set.toFinite f).toFinset | v ∈ e} : ℝ) * g e := by
  have hf' : f ∈ {e ∈ P | ¬ Disjoint e f} := mem_filter.mpr ⟨hf, by simpa using hne.ne_empty⟩
  calc (∑ e ∈ P with ¬ Disjoint e f, g e) + (#(Set.toFinite f).toFinset - 1 : ℝ) * g f
      = ∑ e ∈ P with ¬ Disjoint e f,
          (g e + if e = f then (#(Set.toFinite f).toFinset - 1 : ℝ) * g f else 0) := by
        rw [sum_add_distrib, sum_ite_eq' _ f, ite_eq_left hf']
    _ ≤ ∑ e ∈ P with ¬ Disjoint e f, (#{v ∈ (Set.toFinite f).toFinset | v ∈ e} : ℝ) * g e := by
        refine sum_le_sum fun e he => ?_
        split_ifs with hef
        · subst hef
          rw [filter_true_of_mem fun v hv => (Set.Finite.mem_toFinset _).mp hv]
          linarith
        · obtain ⟨x, hxe, hxf⟩ := Set.not_disjoint_iff.mp (mem_filter.mp he).2
          have h1 : (1 : ℝ) ≤ #{v ∈ (Set.toFinite f).toFinset | v ∈ e} := by
            exact_mod_cast card_pos.mpr ⟨x, mem_filter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr hxf, hxe⟩⟩
          rw [add_zero]
          exact le_mul_of_one_le_left (hg e) h1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (hg e)

open Classical in
/-- **The structure of an extreme fractional matching without light hyperedges.** Let the positive
hyperedges of `w` have linearly independent incidence vectors on the tight vertices. If every
positive hyperedge is met by hyperedges of total weight more than `r - 1`, then all positive
hyperedges have weight `1 / r` and `r` vertices, each of their vertices is in `r` of them, and two
of them have at most one common vertex. -/
theorem regular_of_forall_lt_sum_meeting {r : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) (hli : LinearIndependent ℝ (H.tightIncVec w))
    (hheavy : ∀ f ∈ H.posEdgesFinset w,
      (r : ℝ) - 1 < ∑ e ∈ H.posEdgesFinset w with ¬ Disjoint e f, w e) :
    (∀ e ∈ H.posEdgesFinset w, w e = 1 / r) ∧ (∀ e ∈ H.posEdgesFinset w, e.ncard = r) ∧
      (∀ e ∈ H.posEdgesFinset w, ∀ v ∈ e, #{f ∈ H.posEdgesFinset w | v ∈ f} = r) ∧
      ∀ e ∈ H.posEdgesFinset w, ∀ f ∈ H.posEdgesFinset w, e ≠ f →
        ∀ u v, u ∈ e → u ∈ f → v ∈ e → v ∈ f → u = v := by
  obtain ⟨P, hP⟩ : ∃ P, P = H.posEdgesFinset w := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = H.tightVertsFinset w := ⟨_, rfl⟩
  have hPE : ∀ e ∈ P, e ∈ E(H) ∧ 0 < w e := fun e he => mem_posEdgesFinset_iff.mp (hP ▸ he)
  have hPne : ∀ e ∈ P, e.Nonempty := fun e he => (hasNonemptyEdges_def H).mp hne e (hPE e he).1
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  -- The sizes and the weights of the positive hyperedges.
  have hsize : ∀ f ∈ P, #(Set.toFinite f).toFinset = r ∧ ((r : ℝ) - 1) * w f < 1 := fun f hf => by
    have h1 := le_sum_card_inter hf (hPne f hf) hw.nonneg
    rw [← sum_card_inter] at h1
    have h2 : ∑ v ∈ (Set.toFinite f).toFinset, ∑ e ∈ P with v ∈ e, w e ≤
        #(Set.toFinite f).toFinset := by
      calc _ ≤ ∑ _v ∈ (Set.toFinite f).toFinset, (1 : ℝ) := sum_le_sum fun v _ => by
            rw [hP, ← vertexLoad_eq_sum_pos hw, vertexLoad_apply]
            exact hw.sum_incEdges_le_one v
        _ = _ := by simp
    have h3 := hheavy f (hP ▸ hf)
    rw [← hP] at h3
    have h4 : #(Set.toFinite f).toFinset ≤ r := by
      rw [← Set.ncard_eq_toFinset_card f (Set.toFinite f)]
      exact hrank f (hPE f hf).1
    have h5 : 0 < #(Set.toFinite f).toFinset := card_pos.mpr
      ((Set.Finite.toFinset_nonempty _).mpr (hPne f hf))
    have h6 : #(Set.toFinite f).toFinset = r := by
      by_contra hcon
      have h7 : (#(Set.toFinite f).toFinset : ℝ) + 1 ≤ r := by exact_mod_cast (by omega)
      have h8 : (1 : ℝ) ≤ #(Set.toFinite f).toFinset := by exact_mod_cast h5
      nlinarith [(hPE f hf).2]
    rw [h6] at h1 h2
    exact ⟨h6, by linarith⟩
  -- The degrees of the tight vertices.
  have hload : ∀ v ∈ T, ∑ e ∈ P with v ∈ e, w e = 1 := fun v hv => by
    rw [hP, ← vertexLoad_eq_sum_pos hw]
    exact (mem_tightVertsFinset_iff.mp (hT ▸ hv)).2
  have hdeg_ge : ∀ v ∈ T, r ≤ #{e ∈ P | v ∈ e} := fun v hv => by
    have h1 := hload v hv
    have h2 : ({e ∈ P | v ∈ e}).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty.mp hcon] at h1
      simp at h1
    have h3 : ∑ e ∈ P with v ∈ e, ((r : ℝ) - 1) * w e < ∑ _e ∈ P with v ∈ _e, (1 : ℝ) :=
      sum_lt_sum_of_nonempty h2 fun e he => (hsize e (mem_filter.mp he).1).2
    rw [← mul_sum, h1, sum_const, nsmul_eq_mul, mul_one, mul_one] at h3
    have h4 : (r : ℝ) < #{e ∈ P | v ∈ e} + 1 := by linarith
    have h5 : r < #{e ∈ P | v ∈ e} + 1 := by exact_mod_cast h4
    omega
  have hPT : #P ≤ #T := by
    rw [hP, hT]
    exact card_posEdgesFinset_le_card_tightVertsFinset hli
  have hinter_le : ∀ e ∈ P, #{v ∈ T | v ∈ e} ≤ r := fun e he => by
    rw [← (hsize e he).1]
    exact card_le_card fun v hv => (Set.Finite.mem_toFinset _).mpr (mem_filter.mp hv).2
  have hdouble : ∑ v ∈ T, #{e ∈ P | v ∈ e} = ∑ e ∈ P, #{v ∈ T | v ∈ e} := by
    simp only [card_filter]
    exact sum_comm
  have h1 : ∑ _v ∈ T, r ≤ ∑ v ∈ T, #{e ∈ P | v ∈ e} := sum_le_sum hdeg_ge
  have h2 : ∑ e ∈ P, #{v ∈ T | v ∈ e} ≤ ∑ _e ∈ P, r := sum_le_sum hinter_le
  have h3 : ∑ _e ∈ P, r ≤ ∑ _v ∈ T, r := by
    rw [sum_const, sum_const]
    exact Nat.mul_le_mul_right r hPT
  have hdeg : ∀ v ∈ T, #{e ∈ P | v ∈ e} = r := fun v hv =>
    ((sum_eq_sum_iff_of_le hdeg_ge).mp (by omega) v hv).symm
  have hsub : ∀ e ∈ P, ∀ v ∈ e, v ∈ T := fun e he v hve => by
    have h4 := (sum_eq_sum_iff_of_le hinter_le).mp (by omega) e he
    have h5 : {v ∈ T | v ∈ e} = (Set.toFinite e).toFinset :=
      eq_of_subset_of_card_le (fun u hu => (Set.Finite.mem_toFinset _).mpr (mem_filter.mp hu).2)
        (by rw [(hsize e he).1, h4])
    exact (mem_filter.mp (h5 ▸ (Set.Finite.mem_toFinset _).mpr hve : v ∈ {v ∈ T | v ∈ e})).1
  -- The weights.
  have hweight : ∀ e ∈ P, w e = 1 / r := by
    subst hP hT
    have h4 := Fintype.linearIndependent_iff.mp hli (fun e => w e - 1 / r) (by
      ext v
      have h5 := hload v v.2
      have h6 := hdeg v v.2
      rw [Finset.sum_apply, Pi.zero_apply]
      simp only [Pi.smul_apply, tightIncVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [sum_coe_sort (H.posEdgesFinset w) (fun e => if (v : V) ∈ e then w e - 1 / r else 0),
        ← sum_filter, sum_sub_distrib, h5, sum_const, h6, nsmul_eq_mul]
      field_simp
      ring)
    exact fun e he => sub_eq_zero.mp (h4 ⟨e, he⟩)
  subst hP
  refine ⟨hweight, fun e he => ?_, fun e he v hve => hdeg v (hsub e he v hve), ?_⟩
  · rw [Set.ncard_eq_toFinset_card e (Set.toFinite e), (hsize e he).1]
  · -- Two common vertices would give fewer than `r (r - 1)` hyperedges that meet `f`.
    intro e he f hf hef u v hue huf hve hvf
    by_contra huv
    obtain ⟨P, hP⟩ : ∃ P, P = H.posEdgesFinset w := ⟨_, rfl⟩
    rw [← hP] at he hf hweight hsize hdeg hsub hheavy
    have h4 : (r : ℝ) * (r - 1) < #{e ∈ P | ¬ Disjoint e f} := by
      have h5 := hheavy f hf
      rw [sum_congr rfl fun e he => hweight e (mem_filter.mp he).1, sum_const, nsmul_eq_mul,
        mul_one_div, lt_div_iff₀ hr0] at h5
      linarith
    have h5 : ∑ g ∈ P, (#{v ∈ (Set.toFinite f).toFinset | v ∈ g} : ℝ) * 1 = r * r := by
      rw [← sum_card_inter]
      calc _ = ∑ _v ∈ (Set.toFinite f).toFinset, (r : ℝ) := sum_congr rfl fun v hv => by
            rw [sum_const, nsmul_eq_mul, mul_one,
              hdeg v (hsub f hf v ((Set.Finite.mem_toFinset _).mp hv))]
        _ = r * r := by rw [sum_const, (hsize f hf).1, nsmul_eq_mul]
    have heP : e ∈ P.erase f := mem_erase.mpr ⟨hef, he⟩
    have h6 : ∀ g, (0 : ℝ) ≤ if g = e then 0 else 1 := fun g => by split_ifs <;> norm_num
    have h7 := le_sum_card_inter hf ((hPne f (hP ▸ hf))) h6
    have h8 : ∑ g ∈ P, (#{v ∈ (Set.toFinite f).toFinset | v ∈ g} : ℝ) * (if g = e then 0 else 1) +
        #{v ∈ (Set.toFinite f).toFinset | v ∈ e} = r * r := by
      rw [← h5, ← sum_erase_add _ _ he, ← sum_erase_add P (fun g =>
        (#{v ∈ (Set.toFinite f).toFinset | v ∈ g} : ℝ) * 1) he, ite_eq_left rfl, mul_zero, add_zero,
        mul_one]
      exact congrArg (· + _) (sum_congr rfl fun g hg => by rw [ite_eq_right (ne_of_mem_erase hg)])
    have h9 : ((2 : ℕ) : ℝ) ≤ #{v ∈ (Set.toFinite f).toFinset | v ∈ e} := by
      refine Nat.cast_le.mpr (one_lt_card.mpr ⟨u, ?_, v, ?_, huv⟩)
      · exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr huf, hue⟩
      · exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hvf, hve⟩
    have h10 : ∑ g ∈ P with ¬ Disjoint g f, (if g = e then (0 : ℝ) else 1) + 1 =
        #{e ∈ P | ¬ Disjoint e f} := by
      have h11 : e ∈ {g ∈ P | ¬ Disjoint g f} :=
        mem_filter.mpr ⟨he, Set.not_disjoint_iff.mpr ⟨u, hue, huf⟩⟩
      rw [← sum_erase_add _ _ h11, ite_eq_left rfl, add_zero,
        sum_congr rfl fun g hg => ite_eq_right (ne_of_mem_erase hg), sum_const, nsmul_eq_mul,
        mul_one, ← card_erase_add_one h11]
      push_cast
      ring
    rw [ite_eq_right (Ne.symm hef), (hsize f hf).1] at h7
    push_cast at h9
    linarith

/-- **Füredi's theorem on fractional matchings and projective planes** (Z. Füredi, *Maximum degree
and fractional matchings in uniform hypergraphs*, Combinatorica **1** (1981), 155–162, theorem on
p. 157). Let the hyperedges of `H` be nonempty with at most `r` vertices, `r ≥ 3`, and let
`ν(H) ≤ p`. If `H` contains at most `q` pairwise disjoint projective planes of order `r - 1`, then
every fractional matching of `H` has weight at most `(r - 1) p + q / r`. -/
theorem fracMatchingWeight_le_of_projectivePlanes_of_matchingNum_le {r p q : ℕ} (hr : 3 ≤ r)
    {H : Hypergraph V} (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r)
    (hν : H.matchingNum ≤ (p : ℕ∞))
    (hq : ∀ 𝒬 : Finset (Set (Set V)), (∀ P ∈ 𝒬, P ⊆ E(H) ∧ IsProjectivePlaneFamily r P) →
      (𝒬 : Set (Set (Set V))).PairwiseDisjoint Set.sUnion → #𝒬 ≤ q)
    {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r : ℝ) - 1) * p + q / r := by
  classical
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hq0 : (0 : ℝ) ≤ q / r := by positivity
  induction p generalizing H w with
  | zero =>
    have hemp : E(H) = ∅ := by
      by_contra hne_E
      have hpos : 0 < H.matchingNum :=
        H.matchingNum_pos_iff_edgeSet_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr hne_E)
      exact (not_lt_of_ge hν) (by simpa using hpos)
    have hfin_emp : (Set.toFinite E(H)).toFinset = ∅ := by ext e; simp [hemp]
    rw [fracMatchingWeight_def, hfin_emp]
    simpa using hq0
  | succ p ih =>
    obtain ⟨w₁, hw₁, hle, hli⟩ := hne.exists_linearIndependent_tightIncVec_of_isFracMatching hw
    refine hle.trans ?_
    rw [fracMatchingWeight_eq_sum_pos hw₁]
    by_cases hheavy : ∀ f ∈ H.posEdgesFinset w₁,
        (r : ℝ) - 1 < ∑ e ∈ H.posEdgesFinset w₁ with ¬ Disjoint e f, w₁ e
    · obtain ⟨h1, h2, h3, h4⟩ :=
        regular_of_forall_lt_sum_meeting (by omega) hne hrank hw₁ hli hheavy
      obtain ⟨M, hME, hM, 𝒬, h𝒬, hdisj, hcard⟩ := exists_matching_and_projectivePlanes hr _ h2 h4 h3
      have hPE : ∀ e ∈ H.posEdgesFinset w₁, e ∈ E(H) := fun e he =>
        (mem_posEdgesFinset_iff.mp he).1
      have hMcard : #M ≤ p + 1 := by
        have h5 : H.IsMatching (M : Set (Set V)) := by
          rw [isMatching_iff]
          exact ⟨fun e he => hPE e (hME he), hM⟩
        have h6 := h5.encard_le_matchingNum.trans hν
        rw [Set.encard_coe_eq_coe_finsetCard] at h6
        exact_mod_cast h6
      have h𝒬card := hq 𝒬 (fun P hP => ⟨fun e he => hPE e ((h𝒬 P hP).1 he), (h𝒬 P hP).2⟩) hdisj
      have h5 : (#(H.posEdgesFinset w₁) : ℝ) ≤ r * (r - 1) * (p + 1 : ℕ) + q := by
        have h6 : (#(H.posEdgesFinset w₁) : ℝ) ≤ r * ((r - 1 : ℕ) : ℝ) * #M + #𝒬 := by
          exact_mod_cast hcard
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h6
        have h7 : (#M : ℝ) ≤ (p + 1 : ℕ) := by exact_mod_cast hMcard
        have h8 : (#𝒬 : ℝ) ≤ q := by exact_mod_cast h𝒬card
        have h9 : (r : ℝ) * (r - 1) * #M ≤ r * (r - 1) * (p + 1 : ℕ) :=
          mul_le_mul_of_nonneg_left h7 (mul_nonneg hr0.le (by linarith))
        linarith
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ hr0]
      refine h5.trans_eq ?_
      field_simp
    · push Not at hheavy
      obtain ⟨f, hf, hlight⟩ := hheavy
      have hfE : f ∈ E(H) := (mem_posEdgesFinset_iff.mp hf).1
      have hf_ne : f.Nonempty := (hasNonemptyEdges_def H).mp hne f hfE
      have hsubE : ∀ e ∈ E(H.deleteVertices f), e ∈ E(H) := fun e he =>
        (mem_deleteVertices_edgeSet_iff.mp he).1
      have hν' : (H.deleteVertices f).matchingNum ≤ (p : ℕ∞) := by
        rw [matchingNum_def]
        refine sSup_le ?_
        rintro _ ⟨M, hM, rfl⟩
        rw [Set.mem_ofPred_eq, isMatching_iff] at hM
        have hfM : f ∉ M := fun hfM => by
          obtain ⟨x, hx⟩ := hf_ne
          exact Set.disjoint_left.mp (mem_deleteVertices_edgeSet_iff.mp (hM.1 hfM)).2 hx hx
        have hM' : H.IsMatching (insert f M) := by
          rw [isMatching_iff]
          refine ⟨Set.insert_subset hfE fun e he => hsubE e (hM.1 he), ?_⟩
          rw [Set.pairwise_insert_of_symm]
          exact ⟨hM.2, fun e he _ => (mem_deleteVertices_edgeSet_iff.mp (hM.1 he)).2.symm⟩
        have h1 : (insert f M).encard ≤ ((p + 1 : ℕ) : ℕ∞) :=
          hM'.encard_le_matchingNum.trans hν
        rw [Set.encard_insert_of_notMem hfM] at h1
        have hMf : M.Finite := Set.toFinite M
        rw [hMf.encard_eq_coe_toFinset_card] at h1 ⊢
        have h2 : #hMf.toFinset + 1 ≤ p + 1 := by exact_mod_cast h1
        exact Nat.cast_le.mpr (by omega)
      obtain ⟨hw₂, hw₂'⟩ := (H.isSubhypergraph_deleteVertices f).isFracMatching_indicator hw₁
      have h1 := ih (hne.deleteVertices f) (fun e he => hrank e (hsubE e he)) hν'
        (fun 𝒬 h𝒬 => hq 𝒬 fun P hP => ⟨fun e he => hsubE e ((h𝒬 P hP).1 he), (h𝒬 P hP).2⟩) hw₂
      rw [hw₂'] at h1
      have h2 : ∑ e ∈ H.posEdgesFinset w₁ with Disjoint e f, w₁ e ≤
          ∑ e ∈ (Set.toFinite E(H.deleteVertices f)).toFinset, w₁ e := by
        refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => hw₁.nonneg e
        obtain ⟨h3, h4⟩ := mem_filter.mp he
        exact (Set.Finite.mem_toFinset _).mpr
          (mem_deleteVertices_edgeSet_iff.mpr ⟨(mem_posEdgesFinset_iff.mp h3).1, h4⟩)
      rw [← sum_filter_add_sum_filter_not (H.posEdgesFinset w₁) fun e => Disjoint e f]
      push_cast
      linarith

/-- **Füredi's theorem on fractional matchings and projective planes** (1981): the bound
`(r - 1) ν(H) + q / r`, where `H` contains at most `q` pairwise disjoint projective planes of order
`r - 1`. -/
theorem fracMatchingWeight_le_of_projectivePlanes {r q : ℕ} (hr : 3 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r)
    (hq : ∀ 𝒬 : Finset (Set (Set V)), (∀ P ∈ 𝒬, P ⊆ E(H) ∧ IsProjectivePlaneFamily r P) →
      (𝒬 : Set (Set (Set V))).PairwiseDisjoint Set.sUnion → #𝒬 ≤ q)
    {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r : ℝ) - 1) * H.matchingNum.toNat + q / r :=
  fracMatchingWeight_le_of_projectivePlanes_of_matchingNum_le hr hne hrank
    (ENat.natCast_toNat (H.matchingNum_lt_top (Set.toFinite _)).ne).ge hq hw

/-- **Füredi's theorem, covering form** (1981), `τ*(H) ≤ (r - 1) ν(H) + q / r`: if `H` contains at
most `q` pairwise disjoint projective planes of order `r - 1`, it has a fractional vertex cover of
this cost. -/
theorem exists_isFracVertexCover_cost_le_of_projectivePlanes {r q : ℕ} (hr : 3 ≤ r)
    {H : Hypergraph V} (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r)
    (hq : ∀ 𝒬 : Finset (Set (Set V)), (∀ P ∈ 𝒬, P ⊆ E(H) ∧ IsProjectivePlaneFamily r P) →
      (𝒬 : Set (Set (Set V))).PairwiseDisjoint Set.sUnion → #𝒬 ≤ q) :
    ∃ y : V → ℝ, H.IsFracVertexCover y ∧
      fracVertexCoverCost y ≤ ((r : ℝ) - 1) * H.matchingNum.toNat + q / r :=
  (hne.exists_isFracVertexCover_cost_le_iff _).mpr
    fun _ hw => fracMatchingWeight_le_of_projectivePlanes hr hne hrank hq hw

/-- **Füredi's theorem without projective planes** (1981), `ν*(H) ≤ (r - 1) ν(H)`: the case that `H`
does not contain a projective plane of order `r - 1`. -/
theorem fracMatchingWeight_le_of_no_projectivePlane {r : ℕ} (hr : 3 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r)
    (hno : ∀ P ⊆ E(H), ¬ IsProjectivePlaneFamily r P) {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r : ℝ) - 1) * H.matchingNum.toNat := by
  have h := fracMatchingWeight_le_of_projectivePlanes (q := 0) hr hne hrank (fun 𝒬 h𝒬 _ =>
    (card_eq_zero.mpr (eq_empty_of_forall_notMem fun P hP =>
      hno P (h𝒬 P hP).1 (h𝒬 P hP).2)).le) hw
  simpa using h

/-- **The extremal case of Füredi's bound** (1981, part of Corollary 1). If the hyperedges of `H`
are nonempty with at most `r ≥ 3` vertices, and some fractional matching has weight at least
`(r - 1 + 1 / r) ν(H)`, then `H` contains `ν(H)` pairwise disjoint projective planes of order
`r - 1`. -/
theorem exists_projectivePlanes_of_le_fracMatchingWeight {r : ℕ} (hr : 3 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ r) {w : Set V → ℝ}
    (hw : H.IsFracMatching' w)
    (hle : ((r : ℝ) - 1 + 1 / r) * H.matchingNum.toNat ≤ H.fracMatchingWeight w) :
    ∃ 𝒬 : Finset (Set (Set V)), (∀ P ∈ 𝒬, P ⊆ E(H) ∧ IsProjectivePlaneFamily r P) ∧
      (𝒬 : Set (Set (Set V))).PairwiseDisjoint Set.sUnion ∧ H.matchingNum.toNat ≤ #𝒬 := by
  by_contra! hcon
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hν : 0 < H.matchingNum.toNat := (Nat.zero_le _).trans_lt (hcon ∅ (by simp) (by simp))
  have h1 := fracMatchingWeight_le_of_projectivePlanes (q := H.matchingNum.toNat - 1) hr hne hrank
    (fun 𝒬 h𝒬 hd => Nat.le_sub_one_of_lt (hcon 𝒬 h𝒬 hd)) hw
  rw [Nat.cast_sub hν, Nat.cast_one, sub_div] at h1
  have h2 : 0 < 1 / (r : ℝ) := by positivity
  have h3 : ((r : ℝ) - 1 + 1 / r) * H.matchingNum.toNat =
      ((r : ℝ) - 1) * H.matchingNum.toNat + H.matchingNum.toNat / r := by ring
  linarith

end TopComb
