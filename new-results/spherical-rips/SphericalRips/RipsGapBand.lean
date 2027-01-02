import SphericalRips.RipsCircuits
import SphericalRips.RipsLift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Convex.Extreme

/-!
# Balancing polytopes in the no-small-circuit band (Lemma `lem:band`)

For a finite set `S` of labels with points `xᵢ ∈ ℝ^m`, the balancing polytope
`P(S) = {p ≥ 0 : ∑ pᵢ = 1, ∑ pᵢ xᵢ = 0}` (manuscript, §`subsec:dependences`) is encoded by
`IsBal x S p`. We work under the hypothesis `NoSmall x S`: every balanced vector uses at least
`m + 1 = d + 1` labels. By Lemma `lem:norm` this holds when the pair bound is `-α` with
`α (m - 1) < 1` (`noSmall_of_pairBound`), i.e. for diameters in the no-small-circuit band.

Within the band, a *vertex* is a balanced vector with exactly `m + 1` positive coordinates (its
support is a positive basis). We prove the facts of Lemma `lem:band` that the stationary gap
uses, in a purely combinatorial form:
* `IsVert.eq_of_spt_subset`: a vertex is the only balanced vector supported in its support;
* `exists_vert_pos`: a balanced vector with `pᵢ > 0` dominates a vertex with `pᵢ > 0`
  (vertices of the face spanned by a support);
* `exists_exchange`: a `(m+2)`-set containing a vertex support contains a second one (an edge);
* `not_three_verts`: a `(m+2)`-set contains at most two vertex supports (edges are segments);
* `exists_descent`: if some balanced `q` has `qᵢ < uᵢ` at a vertex `u`, then an adjacent vertex
  `v` has `vᵢ < uᵢ` (simplex-method descent along an edge);
* `isVert_iff_mem_extremePoints`: vertices are exactly the extreme points of `P(S)`.
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace SphericalRips

section Band

variable {m : ℕ} {ι : Type*} (x : ι → Eu m) (S : Finset ι)

/-- `p` is a balancing probability vector supported in `S` (a point of `P(S)`). -/
def IsBal (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ i, i ∉ S → p i = 0) ∧ ∑ i ∈ S, p i = 1 ∧ ∑ i ∈ S, p i • x i = 0

/-- Affine dependences supported in `S`: the directions of `P(S)`. -/
def depSub : Submodule ℝ (ι → ℝ) where
  carrier := {δ | (∀ i, i ∉ S → δ i = 0) ∧ ∑ i ∈ S, δ i = 0 ∧ ∑ i ∈ S, δ i • x i = 0}
  add_mem' := by
    rintro a b ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩
    refine ⟨fun i hi => by simp [ha0 i hi, hb0 i hi], ?_, ?_⟩
    · simp [sum_add_distrib, ha1, hb1]
    · simp [add_smul, sum_add_distrib, ha2, hb2]
  zero_mem' := ⟨fun _ _ => rfl, by simp, by simp⟩
  smul_mem' := by
    rintro c a ⟨ha0, ha1, ha2⟩
    refine ⟨fun i hi => by simp [ha0 i hi], ?_, ?_⟩
    · simp [← mul_sum, ha1]
    · simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← smul_sum, ha2, smul_zero]

/-- The support of `p` inside `S`. -/
def spt (p : ι → ℝ) : Finset ι := S.filter (fun i => p i ≠ 0)

/-- A vertex of `P(S)`: a balanced vector with exactly `m + 1` nonzero coordinates. -/
def IsVert (p : ι → ℝ) : Prop := IsBal x S p ∧ (spt S p).card = m + 1

/-- No positive dependence on at most `m` labels (the no-small-circuit band). -/
def NoSmall : Prop := ∀ p, IsBal x S p → m + 1 ≤ (spt S p).card

variable {x S}

theorem mem_spt {p : ι → ℝ} {i : ι} : i ∈ spt S p ↔ i ∈ S ∧ p i ≠ 0 := mem_filter

theorem spt_subset (p : ι → ℝ) : spt S p ⊆ S := filter_subset _ _

theorem IsBal.eq_zero_of_not_mem {p : ι → ℝ} (hp : IsBal x S p) {i : ι}
    (hi : i ∉ spt S p) : p i = 0 := by
  by_cases h : i ∈ S
  · by_contra h'; exact hi (mem_spt.mpr ⟨h, h'⟩)
  · exact hp.2.1 i h

theorem IsBal.pos_of_mem {p : ι → ℝ} (hp : IsBal x S p) {i : ι} (hi : i ∈ spt S p) :
    0 < p i := lt_of_le_of_ne (hp.1 i) (mem_spt.mp hi).2.symm

theorem IsBal.mem_spt_iff {p : ι → ℝ} (hp : IsBal x S p) {i : ι} :
    i ∈ spt S p ↔ 0 < p i := by
  refine ⟨hp.pos_of_mem, fun h => ?_⟩
  by_contra hi; rw [hp.eq_zero_of_not_mem hi] at h; exact lt_irrefl _ h

theorem IsBal.sub_mem {p q : ι → ℝ} (hp : IsBal x S p) (hq : IsBal x S q) :
    (q - p) ∈ depSub x S := by
  refine ⟨fun i hi => by simp [hp.2.1 i hi, hq.2.1 i hi], ?_, ?_⟩
  · simp [sum_sub_distrib, hp.2.2.1, hq.2.2.1]
  · simp [sub_smul, sum_sub_distrib, hp.2.2.2, hq.2.2.2]

theorem IsBal.add_dep {p δ : ι → ℝ} (hp : IsBal x S p) (hδ : δ ∈ depSub x S)
    (hnn : ∀ i, 0 ≤ p i + δ i) : IsBal x S (p + δ) := by
  obtain ⟨h0, h1, h2⟩ := hδ
  refine ⟨hnn, fun i hi => by simp [hp.2.1 i hi, h0 i hi], ?_, ?_⟩
  · simp [sum_add_distrib, hp.2.2.1, h1]
  · simp [add_smul, sum_add_distrib, hp.2.2.2, h2]

/-- A nonzero dependence has a negative coordinate in `S`. -/
theorem exists_neg_of_dep {δ : ι → ℝ} (hδ : δ ∈ depSub x S) (hne : ∃ i, δ i ≠ 0) :
    ∃ j ∈ S, δ j < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hne
  have hiS : i ∈ S := by by_contra h; exact hi (hδ.1 i h)
  have := (sum_eq_zero_iff_of_nonneg hcon).mp hδ.2.1 i hiS
  exact hi this

/-- The ratio test: moving from a balanced `p` along a dependence `δ` until a coordinate with
`δⱼ < 0` vanishes. -/
theorem ratio_test {p δ : ι → ℝ} (hp : IsBal x S p) (hδ : δ ∈ depSub x S)
    (hneg : ∃ j ∈ S, δ j < 0) (hpos : ∀ j ∈ S, δ j < 0 → 0 < p j) :
    ∃ t : ℝ, 0 < t ∧ IsBal x S (p + t • δ) ∧ ∃ j ∈ S, δ j < 0 ∧ p j + t * δ j = 0 := by
  set N := S.filter (fun j => δ j < 0) with hN
  have hNne : N.Nonempty := by
    obtain ⟨j, hj, hj'⟩ := hneg; exact ⟨j, mem_filter.mpr ⟨hj, hj'⟩⟩
  obtain ⟨j₀, hj₀, hmin⟩ := exists_min_image N (fun j => p j / (-δ j)) hNne
  obtain ⟨hj₀S, hj₀neg⟩ := mem_filter.mp hj₀
  set t := p j₀ / (-δ j₀) with ht
  have htpos : 0 < t := div_pos (hpos j₀ hj₀S hj₀neg) (by linarith)
  refine ⟨t, htpos, hp.add_dep (Submodule.smul_mem _ t hδ) (fun i => ?_), j₀, hj₀S, hj₀neg, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : δ i < 0
    · by_cases hiS : i ∈ S
      · have h1 := hmin i (mem_filter.mpr ⟨hiS, hi⟩)
        rw [le_div_iff₀ (by linarith)] at h1
        nlinarith
      · rw [hδ.1 i hiS]; simpa using hp.1 i
    · push Not at hi; nlinarith [hp.1 i]
  · have hne : δ j₀ ≠ 0 := hj₀neg.ne
    rw [ht, div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hne]; ring

/-- Dependences exist on every set of at least `m + 2` labels. -/
theorem exists_dep (U : Finset ι) (hUS : U ⊆ S) (hU : m + 2 ≤ U.card) :
    ∃ δ ∈ depSub x S, (∀ i, i ∉ U → δ i = 0) ∧ ∃ i, δ i ≠ 0 := by
  classical
  have hnli : ¬ LinearIndependent ℝ (fun i : U => app (x i) 1) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  set δ : ι → ℝ := fun i => if h : i ∈ U then g ⟨i, h⟩ else 0 with hδ
  have hout : ∀ i, i ∉ U → δ i = 0 := fun i hi => by simp [hδ, hi]
  have hsumU : ∑ i ∈ U, δ i • app (x i) 1 = 0 := by
    rw [← sum_coe_sort U]
    convert hg using 2 with i
    simp [hδ, i.2]
  simp only [smul_app, mul_one] at hsumU
  rw [sum_app, ← app_zero] at hsumU
  obtain ⟨h1, h2⟩ := app_inj hsumU
  have e1 : ∑ i ∈ S, δ i • x i = ∑ i ∈ U, δ i • x i :=
    (sum_subset hUS fun i _ hi => by rw [hout i hi, zero_smul]).symm
  have e2 : ∑ i ∈ S, δ i = ∑ i ∈ U, δ i :=
    (sum_subset hUS fun i _ hi => hout i hi).symm
  refine ⟨δ, ⟨fun i hi => hout i (fun h => hi (hUS h)), by rw [e2, h2], by rw [e1, h1]⟩,
    hout, i₀, ?_⟩
  simpa [hδ, i₀.2] using hi₀

/-- Adjacency of two supports of equal size is symmetric. -/
theorem exists_insert_symm [DecidableEq ι] {A B : Finset ι} (hAB : A.card = B.card) {l : ι}
    (h : B ⊆ insert l A) : ∃ l', A ⊆ insert l' B := by
  by_cases hsub : A ⊆ B
  · exact ⟨l, hsub.trans (subset_insert _ _)⟩
  obtain ⟨a, haA, haB⟩ := not_subset.mp hsub
  refine ⟨a, fun y hy => ?_⟩
  by_contra hyn
  rw [mem_insert, not_or] at hyn
  have h1 : ({a, y} : Finset ι) ⊆ A \ B := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_sdiff.mpr ⟨haA, haB⟩
    · rw [mem_singleton.mp hz]; exact mem_sdiff.mpr ⟨hy, hyn.2⟩
  have h2 : (B \ A) ⊆ {l} := by
    intro z hz
    obtain ⟨hzB, hzA⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp (h hzB) with rfl | h'
    · exact mem_singleton_self _
    · exact absurd h' hzA
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  rw [card_pair (Ne.symm hyn.1)] at c1
  rw [card_singleton] at c2
  have e1 := card_sdiff_add_card_inter A B
  have e2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at e2
  omega

variable [DecidableEq ι] (hN : NoSmall x S)
include hN

/-- A dependence supported in the support of a vertex vanishes (the positive basis is affinely
independent). -/
theorem IsVert.dep_eq_zero {p δ : ι → ℝ} (hp : IsVert x S p) (hδ : δ ∈ depSub x S)
    (hsupp : ∀ i, i ∉ spt S p → δ i = 0) : ∀ i, δ i = 0 := by
  by_contra hne
  push Not at hne
  have hneg := exists_neg_of_dep hδ hne
  obtain ⟨t, -, hbal, j, hjS, hjneg, hj0⟩ := ratio_test hp.1 hδ hneg (fun j _ hj => by
    have : j ∈ spt S p := by by_contra h; rw [hsupp j h] at hj; exact lt_irrefl _ hj
    exact hp.1.pos_of_mem this)
  have hsub : spt S (p + t • δ) ⊆ (spt S p).erase j := by
    intro i hi
    obtain ⟨hiS, hi0⟩ := mem_spt.mp hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi0
    refine mem_erase.mpr ⟨fun e => by subst e; exact hi0 hj0, ?_⟩
    by_contra h
    rw [hp.1.eq_zero_of_not_mem h, hsupp i h] at hi0; simp at hi0
  have hj : j ∈ spt S p := by
    by_contra h; rw [hsupp j h] at hjneg; exact lt_irrefl _ hjneg
  have := card_le_card hsub
  rw [card_erase_of_mem hj, hp.2] at this
  have := hN _ hbal
  omega

/-- Uniqueness: a vertex is the only balanced vector supported in its support. -/
theorem IsVert.eq_of_spt_subset {p q : ι → ℝ} (hp : IsVert x S p) (hq : IsBal x S q)
    (hsub : spt S q ⊆ spt S p) : q = p := by
  have h := hp.dep_eq_zero hN (hp.1.sub_mem hq) (fun i hi => by
    simp [hp.1.eq_zero_of_not_mem hi, hq.eq_zero_of_not_mem (fun h => hi (hsub h))])
  funext i; have := h i; simp only [Pi.sub_apply] at this; linarith

/-- Two vertices with the same support are equal. -/
theorem IsVert.eq_of_spt_eq {p q : ι → ℝ} (hp : IsVert x S p) (hq : IsVert x S q)
    (h : spt S q = spt S p) : q = p :=
  hp.eq_of_spt_subset hN hq.1 h.le

/-- A balanced vector with `qᵢ > 0` dominates a vertex `p` with `pᵢ > 0`. -/
theorem exists_vert_pos {q : ι → ℝ} (hq : IsBal x S q) {i : ι} (hi : 0 < q i) :
    ∃ p, IsVert x S p ∧ spt S p ⊆ spt S q ∧ 0 < p i := by
  induction h : (spt S q).card using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    by_cases hsmall : (spt S q).card ≤ m + 1
    · exact ⟨q, ⟨hq, le_antisymm hsmall (hN q hq)⟩, le_rfl, hi⟩
    push Not at hsmall
    have hc2 : m + 2 ≤ (spt S q).card := by omega
    obtain ⟨δ₀, hδ₀, hout, hne⟩ := exists_dep (spt S q) (spt_subset q) hc2
    -- orient `δ` so that `δ i ≥ 0`
    obtain ⟨δ, hδ, hout', hne', hδi⟩ : ∃ δ ∈ depSub x S, (∀ j, j ∉ spt S q → δ j = 0) ∧
        (∃ j, δ j ≠ 0) ∧ 0 ≤ δ i := by
      by_cases hs : 0 ≤ δ₀ i
      · exact ⟨δ₀, hδ₀, hout, hne, hs⟩
      · refine ⟨-δ₀, Submodule.neg_mem _ hδ₀, fun j hj => by simp [hout j hj], ?_, ?_⟩
        · obtain ⟨j, hj⟩ := hne; exact ⟨j, by simpa using hj⟩
        · simp only [Pi.neg_apply]; linarith
    obtain ⟨t, ht, hbal, j, hjS, hjneg, hj0⟩ := ratio_test hq hδ (exists_neg_of_dep hδ hne')
      (fun j _ hj => by
        have : j ∈ spt S q := by by_contra h; rw [hout' j h] at hj; exact lt_irrefl _ hj
        exact hq.pos_of_mem this)
    have hjq : j ∈ spt S q := by
      by_contra h; rw [hout' j h] at hjneg; exact lt_irrefl _ hjneg
    have hsub : spt S (q + t • δ) ⊆ (spt S q).erase j := by
      intro l hl
      obtain ⟨hlS, hl0⟩ := mem_spt.mp hl
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl0
      refine mem_erase.mpr ⟨fun e => by subst e; exact hl0 hj0, ?_⟩
      by_contra h
      rw [hq.eq_zero_of_not_mem h, hout' l h] at hl0; simp at hl0
    have hcard : (spt S (q + t • δ)).card < n := by
      have := card_le_card hsub
      rw [card_erase_of_mem hjq] at this
      have : 0 < (spt S q).card := card_pos.mpr ⟨j, hjq⟩
      omega
    have hpos' : 0 < (q + t • δ) i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
    obtain ⟨p, hp, hps, hpi⟩ := ih _ hcard hbal hpos' rfl
    exact ⟨p, hp, hps.trans (hsub.trans (erase_subset _ _)), hpi⟩

/-- Every nonempty `P(S)` has a vertex. -/
theorem exists_vert {q : ι → ℝ} (hq : IsBal x S q) : ∃ p, IsVert x S p := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ S, 0 < q i := by
    by_contra h; push Not at h
    have := sum_nonpos h; rw [hq.2.2.1] at this; linarith
  obtain ⟨p, hp, -⟩ := exists_vert_pos hN hq hi
  exact ⟨p, hp⟩

omit hN in
/-- The support of a vertex inside an `(m+2)`-set misses exactly one label. -/
theorem IsVert.exists_erase {p : ι → ℝ} (hp : IsVert x S p) {U : Finset ι}
    (hU : U.card = m + 2) (hpU : spt S p ⊆ U) : ∃ u ∈ U, spt S p = U.erase u := by
  have : (U \ spt S p).card = 1 := by rw [card_sdiff_of_subset hpU, hU, hp.2]; omega
  obtain ⟨u, hu⟩ := card_eq_one.mp this
  have hum : u ∈ U \ spt S p := by rw [hu]; exact mem_singleton_self u
  obtain ⟨huU, hup⟩ := mem_sdiff.mp hum
  refine ⟨u, huU, eq_of_subset_of_card_le (fun l hl => mem_erase.mpr ⟨?_, hpU hl⟩) ?_⟩
  · rintro rfl; exact hup hl
  · rw [card_erase_of_mem huU, hU, hp.2]; omega

/-- **Edges** (Lemma `lem:band`): an `(m+2)`-set `U ⊆ S` containing the support of a vertex `p`
contains the support of a second vertex. -/
theorem exists_exchange {p : ι → ℝ} (hp : IsVert x S p) {U : Finset ι} (hUS : U ⊆ S)
    (hU : U.card = m + 2) (hpU : spt S p ⊆ U) :
    ∃ q, IsVert x S q ∧ spt S q ⊆ U ∧ q ≠ p := by
  obtain ⟨u₀, hu₀U, hpe⟩ := hp.exists_erase hU hpU
  have hu₀p : u₀ ∉ spt S p := by rw [hpe]; exact notMem_erase u₀ U
  have hU2 : m + 2 ≤ U.card := by omega
  obtain ⟨δ₀, hδ₀, hout, hne⟩ := exists_dep U hUS hU2
  have hsuppU : ∀ δ : ι → ℝ, (∀ i, i ∉ U → δ i = 0) → δ u₀ = 0 → ∀ i, i ∉ spt S p → δ i = 0 := by
    intro δ hδout hδu i hi
    by_cases hiU : i ∈ U
    · have : i = u₀ := by
        by_contra hne; exact hi (by rw [hpe]; exact mem_erase.mpr ⟨hne, hiU⟩)
      rw [this, hδu]
    · exact hδout i hiU
  -- `δ₀ u₀ ≠ 0`, else `δ₀` is supported in the vertex support
  have hδu : δ₀ u₀ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hne
    exact hi (hp.dep_eq_zero hN hδ₀ (hsuppU δ₀ hout h0) i)
  obtain ⟨δ, hδ, hout', hδpos⟩ : ∃ δ ∈ depSub x S, (∀ i, i ∉ U → δ i = 0) ∧ 0 < δ u₀ := by
    rcases lt_or_gt_of_ne hδu with h | h
    · exact ⟨-δ₀, Submodule.neg_mem _ hδ₀, fun i hi => by simp [hout i hi],
        by simp only [Pi.neg_apply]; linarith⟩
    · exact ⟨δ₀, hδ₀, hout, h⟩
  obtain ⟨t, ht, hbal, j, hjS, hjneg, hj0⟩ := ratio_test hp.1 hδ
    (exists_neg_of_dep hδ ⟨u₀, hδpos.ne'⟩) (fun j _ hj => by
      have hjU : j ∈ U := by by_contra h; rw [hout' j h] at hj; exact lt_irrefl _ hj
      have hju : j ≠ u₀ := by rintro rfl; linarith
      exact hp.1.pos_of_mem (by rw [hpe]; exact mem_erase.mpr ⟨hju, hjU⟩))
  have hjU : j ∈ U := by by_contra h; rw [hout' j h] at hjneg; exact lt_irrefl _ hjneg
  have hsub : spt S (p + t • δ) ⊆ U.erase j := by
    intro l hl
    obtain ⟨hlS, hl0⟩ := mem_spt.mp hl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl0
    refine mem_erase.mpr ⟨fun e => by subst e; exact hl0 hj0, ?_⟩
    by_contra h
    rw [hout' l h, hp.1.eq_zero_of_not_mem (fun h' => h (hpU h'))] at hl0; simp at hl0
  have hcard : (spt S (p + t • δ)).card = m + 1 := by
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hjU, hU] at h1
    have h2 := hN _ hbal
    omega
  refine ⟨p + t • δ, ⟨hbal, hcard⟩, hsub.trans (erase_subset _ _), fun e => ?_⟩
  have := congrFun e u₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp.1.eq_zero_of_not_mem hu₀p] at this
  nlinarith

/-- **Edges are segments** (Lemma `lem:band`): an `(m+2)`-set contains at most two vertex
supports. -/
theorem not_three_verts {U : Finset ι} (hU : U.card = m + 2) {p₁ p₂ p₃ : ι → ℝ}
    (h₁ : IsVert x S p₁) (h₂ : IsVert x S p₂) (h₃ : IsVert x S p₃) (s₁ : spt S p₁ ⊆ U)
    (s₂ : spt S p₂ ⊆ U) (s₃ : spt S p₃ ⊆ U) (n₁₂ : p₁ ≠ p₂) (n₁₃ : p₁ ≠ p₃)
    (n₂₃ : p₂ ≠ p₃) : False := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁.exists_erase hU s₁
  obtain ⟨u₂, hu₂, e₂⟩ := h₂.exists_erase hU s₂
  obtain ⟨u₃, hu₃, e₃⟩ := h₃.exists_erase hU s₃
  have d₁₂ : u₁ ≠ u₂ := by
    rintro rfl; exact n₁₂ (h₂.eq_of_spt_eq hN h₁ (by rw [e₁, e₂]))
  have d₁₃ : u₁ ≠ u₃ := by
    rintro rfl; exact n₁₃ (h₃.eq_of_spt_eq hN h₁ (by rw [e₁, e₃]))
  have d₂₃ : u₂ ≠ u₃ := by
    rintro rfl; exact n₂₃ (h₃.eq_of_spt_eq hN h₂ (by rw [e₂, e₃]))
  have pos : ∀ {p : ι → ℝ} {u v : ι}, IsVert x S p → spt S p = U.erase u → v ∈ U → v ≠ u →
      0 < p v := fun hp e hv hne => hp.1.pos_of_mem (by rw [e]; exact mem_erase.mpr ⟨hne, hv⟩)
  have zero : ∀ {p : ι → ℝ} {u : ι}, IsVert x S p → spt S p = U.erase u → p u = 0 :=
    fun hp e => hp.1.eq_zero_of_not_mem (by rw [e]; exact notMem_erase _ _)
  have out : ∀ {p : ι → ℝ} {u l : ι}, IsVert x S p → spt S p = U.erase u → l ∉ U → p l = 0 :=
    fun hp e hl => hp.1.eq_zero_of_not_mem (by rw [e]; exact fun h => hl (mem_of_mem_erase h))
  set δ := p₂ - p₁
  set ε := p₃ - p₁
  have hδ : δ ∈ depSub x S := h₁.1.sub_mem h₂.1
  have hε : ε ∈ depSub x S := h₁.1.sub_mem h₃.1
  have hδu : 0 < δ u₁ := by
    simp only [δ, Pi.sub_apply, zero h₁ e₁]; linarith [pos h₂ e₂ hu₁ d₁₂]
  have hεu : 0 < ε u₁ := by
    simp only [ε, Pi.sub_apply, zero h₁ e₁]; linarith [pos h₃ e₃ hu₁ d₁₃]
  set c := ε u₁ / δ u₁ with hc
  have hcpos : 0 < c := div_pos hεu hδu
  have hγ : ε - c • δ ∈ depSub x S := Submodule.sub_mem _ hε (Submodule.smul_mem _ c hδ)
  have hγ0 := h₁.dep_eq_zero hN hγ (fun l hl => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ε, δ]
    by_cases hlU : l ∈ U
    · have : l = u₁ := by
        by_contra hne; exact hl (by rw [e₁]; exact mem_erase.mpr ⟨hne, hlU⟩)
      subst this
      have : c * (p₂ l - p₁ l) = p₃ l - p₁ l := by
        rw [hc]; simp only [ε, δ, Pi.sub_apply] at hδu ⊢
        field_simp
      linarith
    · rw [out h₁ e₁ hlU, out h₂ e₂ hlU, out h₃ e₃ hlU]; ring)
  have a₂ := hγ0 u₂
  have a₃ := hγ0 u₃
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ε, δ, zero h₂ e₂, zero h₃ e₃] at a₂ a₃
  have q₃ := pos h₃ e₃ hu₂ d₂₃
  have q₁ := pos h₁ e₁ hu₂ d₁₂.symm
  have r₁ := pos h₁ e₁ hu₃ d₁₃.symm
  have r₂ := pos h₂ e₂ hu₃ d₂₃.symm
  have hlt : c < 1 := by nlinarith
  nlinarith [mul_pos hcpos r₂, mul_pos (sub_pos.mpr hlt) r₁]

/-- **Descent along an edge** (the simplex method): if a balanced `q` has `qᵢ < uᵢ` at a vertex
`u`, some vertex `v` adjacent to `u` (supports differing by one exchange) has `vᵢ < uᵢ`. -/
theorem exists_descent {u q : ι → ℝ} (hu : IsVert x S u) (hq : IsBal x S q) {i : ι}
    (hlt : q i < u i) :
    ∃ v, IsVert x S v ∧ v ≠ u ∧ (∃ j, spt S v ⊆ insert j (spt S u)) ∧ v i < u i := by
  set B := spt S u with hB
  have hex : ∀ j ∈ S \ B, ∃ v, IsVert x S v ∧ spt S v ⊆ insert j B ∧ v ≠ u := by
    intro j hj
    obtain ⟨hjS, hjB⟩ := mem_sdiff.mp hj
    exact exists_exchange hN hu (insert_subset hjS (spt_subset u))
      (by rw [card_insert_of_notMem hjB, hu.2]) (subset_insert _ _)
  choose! V hV using hex
  have hVjj : ∀ j ∈ S \ B, 0 < V j j := by
    intro j hj
    obtain ⟨hv, hvs, hvu⟩ := hV j hj
    refine hv.1.pos_of_mem ?_
    by_contra hjn
    apply hvu
    exact hu.eq_of_spt_subset hN hv.1 (fun l hl => by
      rcases mem_insert.mp (hvs hl) with rfl | h
      · exact absurd hl hjn
      · exact h)
  set r : ι → ℝ := (q - u) - ∑ j ∈ S \ B, (q j / V j j) • (V j - u) with hr
  have hrdep : r ∈ depSub x S := by
    refine Submodule.sub_mem _ (hu.1.sub_mem hq) (Submodule.sum_mem _ fun j hj => ?_)
    exact Submodule.smul_mem _ _ (hu.1.sub_mem (hV j hj).1.1)
  have hrsupp : ∀ l, l ∉ B → r l = 0 := by
    intro l hl
    simp only [hr, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hu.1.eq_zero_of_not_mem hl]
    by_cases hlS : l ∈ S
    · have hlSB : l ∈ S \ B := mem_sdiff.mpr ⟨hlS, hl⟩
      rw [sum_eq_single l]
      · field_simp [(hVjj l hlSB).ne']; ring
      · intro j hj hjl
        have : V j l = 0 := (hV j hj).1.1.eq_zero_of_not_mem (fun h => by
          rcases mem_insert.mp ((hV j hj).2.1 h) with e | e
          · exact hjl e.symm
          · exact hl e)
        rw [this]; ring
      · intro h; exact absurd hlSB h
    · rw [hq.2.1 l hlS]
      rw [sum_eq_zero fun j hj => by rw [(hV j hj).1.1.2.1 l hlS]; ring]; ring
  have hri := hu.dep_eq_zero hN hrdep hrsupp i
  simp only [hr, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hri
  have hneg : ∑ j ∈ S \ B, q j / V j j * (V j i - u i) < 0 := by linarith
  obtain ⟨j, hj, hjneg⟩ : ∃ j ∈ S \ B, q j / V j j * (V j i - u i) < 0 := by
    by_contra h; push Not at h
    exact absurd (sum_nonneg h) (not_le.mpr hneg)
  have hcoef : 0 ≤ q j / V j j := div_nonneg (hq.1 j) (hVjj j hj).le
  obtain ⟨hv, hvs, hvu⟩ := hV j hj
  refine ⟨V j, hv, hvu, ⟨j, hvs⟩, ?_⟩
  by_contra hge; push Not at hge
  have : 0 ≤ q j / V j j * (V j i - u i) := mul_nonneg hcoef (by linarith)
  linarith

/-- **Vertices are extreme points** (Lemma `lem:band`): in the band, the balanced vectors with
exactly `m + 1` nonzero coordinates are exactly the extreme points of `P(S)`. -/
theorem isVert_iff_mem_extremePoints (p : ι → ℝ) :
    IsVert x S p ↔ p ∈ Set.extremePoints ℝ {q | IsBal x S q} := by
  constructor
  · intro hp
    refine mem_extremePoints.mpr ⟨hp.1, fun q₁ hq₁ q₂ hq₂ hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hpq⟩ := hseg
    have hsub : ∀ {q : ι → ℝ} {c : ℝ}, IsBal x S q → (∀ l, c * q l ≤ p l) → 0 < c →
        spt S q ⊆ spt S p := by
      intro q c hq hle hc l hl
      have hql := hq.pos_of_mem hl
      exact mem_spt.mpr ⟨spt_subset q hl, by nlinarith [hle l]⟩
    have h1 : ∀ l, a * q₁ l ≤ p l := fun l => by
      rw [← hpq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hq₂ : IsBal x S q₂).1 l]
    have h2 : ∀ l, b * q₂ l ≤ p l := fun l => by
      rw [← hpq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hq₁ : IsBal x S q₁).1 l]
    exact ⟨hp.eq_of_spt_subset hN hq₁ (hsub hq₁ h1 ha),
      hp.eq_of_spt_subset hN hq₂ (hsub hq₂ h2 hb)⟩
  · intro hext
    have hp : IsBal x S p := hext.1
    refine ⟨hp, le_antisymm ?_ (hN p hp)⟩
    by_contra hlt
    push Not at hlt
    have hc2 : m + 2 ≤ (spt S p).card := by omega
    obtain ⟨δ, hδ, hout, hne⟩ := exists_dep (spt S p) (spt_subset p) hc2
    have hposδ : ∀ (ε : ι → ℝ), (∀ i, i ∉ spt S p → ε i = 0) → ∀ j ∈ S, ε j < 0 → 0 < p j :=
      fun ε hε j _ hj => hp.pos_of_mem (by by_contra h; rw [hε j h] at hj; exact lt_irrefl _ hj)
    obtain ⟨t, ht, hbal, -⟩ := ratio_test hp hδ (exists_neg_of_dep hδ hne) (hposδ δ hout)
    have hnδ : -δ ∈ depSub x S := Submodule.neg_mem _ hδ
    obtain ⟨t', ht', hbal', -⟩ := ratio_test hp hnδ
      (exists_neg_of_dep hnδ (by obtain ⟨i, hi⟩ := hne; exact ⟨i, by simpa using hi⟩))
      (hposδ (-δ) (fun i hi => by simp [hout i hi]))
    have hseg : p ∈ openSegment ℝ (p + t • δ) (p + t' • -δ) := by
      refine ⟨t' / (t + t'), t / (t + t'), by positivity, by positivity, by field_simp; ring, ?_⟩
      funext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      field_simp; ring
    have := (mem_extremePoints.mp hext).2 _ hbal _ hbal' hseg
    obtain ⟨i, hi⟩ := hne
    have e := congrFun this.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have : t * δ i = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hi h

end Band

end SphericalRips
