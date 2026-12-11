module

public import TopComb.Unknot.SunnySequence

@[expose] public section

/-!
# Zeeman's Lemma 20: a column collapses onto a sunny collapsible polyhedron

Zeeman, *Seminar on combinatorial topology*, Ch. IV, Lemma 20. The model is the column
`P = Q × [lo, top]` over a simplex `Q = conv e`. Let `X ⊆ P` lie strictly above the base, and let
`X` have a linear sunny collapse sequence `X = Y₀ ⊇ … ⊇ Y_N = {pt}` (`TopComb.IsSunnySeq`) by unions
of non-vertical simplices (Lemma 22 (ii)). Assume moreover Zeeman's δ-wedge condition at each step
(`TopComb.WedgeCond`). Then `P ↘ X` (`TopComb.collapses_column_of_wedge`; the wedge condition is
discharged in `TopComb.collapses_column`, WedgeLemma.lean). The proof has three parts:
1. `P ↘ L₀ = base ∪ X ∪ ↓X`, by sweeping from the top face (`TopComb.collapses_under`);
2. `L₀ ↘ L_N`, by Zeeman's steps (`TopComb.collapses_sunnySeq`);
3. `L_N = base ∪ X ∪ [foot, pt] ↘ X`, by collapsing the base simplex to the foot of the arc and
   then the arc to `pt` (`TopComb.collapses_convexHull_point`).
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `V` is a finite union of non-vertical simplices over `Q`. -/
def IsNonverticalPoly (Q : Set F) (V : Set (F × ℝ)) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℕ) (s : ∀ i, Fin (d i + 1) → F × ℝ),
    (∀ i, AffineIndependent ℝ fun j => (s i j).1) ∧ (∀ i, projHull (s i) ⊆ Q) ∧
      V = ⋃ i, convexHull ℝ (range (s i))

theorem IsNonverticalPoly.isCompact [FiniteDimensional ℝ F] {Q : Set F} {V : Set (F × ℝ)}
    (h : IsNonverticalPoly Q V) : IsCompact V := by
  obtain ⟨n, d, s, -, -, rfl⟩ := h
  exact isCompact_iUnion fun i => (finite_range _).isCompact_convexHull (𝕜 := ℝ)

theorem IsNonverticalPoly.fst_mem {Q : Set F} {V : Set (F × ℝ)} (h : IsNonverticalPoly Q V)
    {q : F × ℝ} (hq : q ∈ V) : q.1 ∈ Q := by
  obtain ⟨n, d, s, -, hsQ, rfl⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  refine hsQ i ?_
  have : q.1 ∈ (LinearMap.fst ℝ F ℝ) '' convexHull ℝ (range (s i)) := ⟨q, hi, rfl⟩
  rw [LinearMap.image_convexHull, ← range_comp] at this
  exact this

/-- **Finite unions of non-vertical simplices have under-representations.** -/
theorem IsNonverticalPoly.hasUnderRep [FiniteDimensional ℝ F] {Q : Set F} (hQ : IsConvexCell Q)
    {lo : ℝ} {V : Set (F × ℝ)} (h : IsNonverticalPoly Q V) (hlo : ∀ q ∈ V, lo ≤ q.2) :
    HasUnderRep Q lo V := by
  obtain ⟨n, d, s, hs, hsQ, rfl⟩ := h
  have hg := fun i => exists_graph (hs i)
  choose g hgv hgraph using hg
  refine ⟨n + 1, Fin.cons Q fun i => projHull (s i),
    Fin.cons (ContinuousAffineMap.const ℝ F lo) g, fun j => ?_, fun j y hy => ?_,
    fun y hy => ⟨0, by simpa using hy⟩, ?_⟩
  · cases j using Fin.cases with
    | zero => simpa using hQ
    | succ i => simpa using isCell_projHull (hs i)
  · cases j using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cons_succ] at hy ⊢
      have hmem : (y, g i y) ∈ convexHull ℝ (range (s i)) := by
        rw [hgraph i]
        exact ⟨hy, rfl⟩
      exact hlo _ (mem_iUnion.2 ⟨i, hmem⟩)
  · ext q
    constructor
    · rintro ⟨hq1, hq2, j, hj, hle⟩
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hle
        change q.2 ≤ lo at hle
        exact Or.inl ⟨hq1, le_antisymm hle hq2⟩
      | succ i =>
        simp only [Fin.cons_succ] at hj hle
        refine Or.inr ⟨hq2, (q.1, g i q.1), mem_iUnion.2 ⟨i, ?_⟩, rfl, hle⟩
        rw [hgraph i]
        exact ⟨hj, rfl⟩
    · rintro (⟨hq1, hq2⟩ | ⟨hq2, p, hp, hp1, hp2⟩)
      · exact ⟨hq1, hq2.ge, 0, by simpa using hq1, by simp [hq2]⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        rw [hgraph i] at hi
        refine ⟨hsQ i (hp1 ▸ hi.1), hq2, i.succ, ?_, ?_⟩
        · simp only [Fin.cons_succ]
          exact hp1 ▸ hi.1
        · simp only [Fin.cons_succ]
          rw [hp1, ← hi.2]
          exact hp2

/-- The base over a simplex is a simplex. -/
theorem base_convexHull_eq {n : ℕ} (e : Fin (n + 1) → F) (lo : ℝ) :
    base (convexHull ℝ (range e)) lo = convexHull ℝ (range fun i => (e i, lo)) := by
  ext q
  rw [← simplexBaryMap_image_modelSimplex, ← simplexBaryMap_image_modelSimplex]
  constructor
  · rintro ⟨⟨w, hw, hwq⟩, hq2⟩
    refine ⟨w, hw, Prod.ext ?_ ?_⟩
    · simp only [simplexBaryMap_apply, Prod.fst_sum, Prod.smul_fst] at hwq ⊢
      exact hwq
    · simp only [simplexBaryMap_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← Finset.sum_mul,
        hw.2, one_mul]
      exact hq2.symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, hw, ?_⟩, ?_⟩
    · simp only [simplexBaryMap_apply, Prod.fst_sum, Prod.smul_fst]
    · simp only [simplexBaryMap_apply, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← Finset.sum_mul,
        hw.2, one_mul]

/-- The arc below a point is a segment. -/
theorem downAbove_singleton {lo : ℝ} {pt : F × ℝ} (hpt : lo ≤ pt.2) :
    downAbove lo {pt} = convexHull ℝ (range ![(pt.1, lo), pt]) := by
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
    convexHull_pair]
  ext q
  constructor
  · rintro ⟨hq2, p, rfl, hq1, hle⟩
    rcases hpt.eq_or_lt with h | h
    · have hq : q = p := Prod.ext hq1 (le_antisymm hle (h ▸ hq2))
      rw [hq]
      exact right_mem_segment ℝ _ _
    · set b := (q.2 - lo) / (p.2 - lo)
      have hp : 0 < p.2 - lo := sub_pos.2 h
      refine ⟨1 - b, b, ?_, ?_, by ring, Prod.ext ?_ ?_⟩
      · rw [sub_nonneg, div_le_one hp]
        linarith
      · exact div_nonneg (sub_nonneg.2 hq2) hp.le
      · simp [hq1, ← add_smul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, b]
        field_simp
        ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, pt, rfl, ?_, ?_⟩
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [show a = 1 - b by linarith]
      nlinarith [mul_nonneg hb (sub_nonneg.2 hpt)]
    · simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, hab, one_smul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [show b = 1 - a by linarith]
      nlinarith [mul_nonneg ha (sub_nonneg.2 hpt)]

/-- **Zeeman's Lemma 20** (column form, conditional on the δ-wedges). Let `Q = conv e` be a
simplex and `P = Q × [lo, top]`. Let `X ⊆ P` lie strictly above the base, and let
`X = Y 0 ⊇ … ⊇ Y N = {pt}` be a linear sunny collapse sequence through finite unions of non-vertical
simplices over `Q`. If every step admits a δ-wedge (`WedgeCond`), then `P ↘ X`. -/
theorem collapses_column_of_wedge [FiniteDimensional ℝ F] {n : ℕ} {e : Fin (n + 1) → F}
    (he : AffineIndependent ℝ e) {lo top : ℝ} {X : Set (F × ℝ)}
    (hXlo : ∀ q ∈ X, lo < q.2) (hXtop : ∀ q ∈ X, q.2 ≤ top)
    {N : ℕ} {Y : ℕ → Set (F × ℝ)} {dim : ℕ → ℕ} {c : ∀ k, Fin (dim k + 2) → F × ℝ}
    (hseq : IsSunnySeq N Y dim c) (hY0 : Y 0 = X) {pt : F × ℝ} (hYN : Y N = {pt})
    (hpoly : ∀ k ≤ N, IsNonverticalPoly (convexHull ℝ (range e)) (Y k))
    (hwedge : ∀ k < N, WedgeCond (convexHull ℝ (range e)) lo (c k) (Y (k + 1))) :
    Collapses {q | q.1 ∈ convexHull ℝ (range e) ∧ lo ≤ q.2 ∧ q.2 ≤ top} X := by
  set Q := convexHull ℝ (range e) with hQdef
  have hQ : IsConvexCell Q :=
    ⟨he.range.isConvexPolyhedron_convexHull, (finite_range _).isCompact_convexHull (𝕜 := ℝ)⟩
  have hYX : ∀ k ≤ N, Y k ⊆ X := fun k hk => hY0 ▸ hseq.antitone (Nat.zero_le k) hk
  have hXc : IsClosed X := hY0 ▸ (hpoly 0 (Nat.zero_le N)).isCompact.isClosed
  have hXQ : ∀ q ∈ X, q.1 ∈ Q := fun q hq => (hpoly 0 (Nat.zero_le N)).fst_mem (hY0 ▸ hq)
  have hptX : pt ∈ X := hYX N le_rfl (hYN ▸ rfl)
  have hlotop : lo ≤ top := (hXlo pt hptX).le.trans (hXtop pt hptX)
  have hrep : ∀ k ≤ N, HasUnderRep Q lo (Y k) := fun k hk =>
    (hpoly k hk).hasUnderRep hQ fun q hq => (hXlo q (hYX k hk hq)).le
  have hcQ : ∀ k < N, projHull (c k) ⊆ Q := by
    intro k hk y hy
    have : y ∈ (LinearMap.fst ℝ F ℝ) '' convexHull ℝ (range (c k)) := by
      rw [LinearMap.image_convexHull, ← range_comp]
      exact hy
    obtain ⟨q, hq, rfl⟩ := this
    exact hXQ q (hYX k hk.le (hseq.simplex_subset hk hq))
  -- part 2: Zeeman's steps
  have h2 := collapses_sunnySeq hQ lo hXc (fun q hq => (hXlo q hq).le) hseq hY0 hcQ hrep hwedge
  -- part 1: the column onto `L₀`
  have h1 : Collapses {q | q.1 ∈ Q ∧ lo ≤ q.2 ∧ q.2 ≤ top} (base Q lo ∪ X ∪ downAbove lo (Y 0)) := by
    obtain ⟨n₀, D, g, hD, hglo, hcov, hU⟩ := hrep 0 (Nat.zero_le N)
    have hL0 : base Q lo ∪ X ∪ downAbove lo (Y 0) = X ∪ under Q lo D g := by
      rw [hU]
      ext q
      simp only [mem_union]
      tauto
    have hP : {q : F × ℝ | q.1 ∈ Q ∧ lo ≤ q.2 ∧ q.2 ≤ top} =
        (X ∪ under Q lo D g) ∪
          under Q lo (fun _ : Fin 1 => Q) (fun _ => ContinuousAffineMap.const ℝ F top) := by
      apply Set.Subset.antisymm
      · rintro q ⟨h1, h2, h3⟩
        exact Or.inr ⟨h1, h2, 0, h1, h3⟩
      · rintro q ((hq | hq) | ⟨h1, h2, _j, _hj, h3⟩)
        · exact ⟨hXQ q hq, (hXlo q hq).le, hXtop q hq⟩
        · rw [hU] at hq
          rcases hq with ⟨h1, h2⟩ | ⟨h2, p, hp, hp1, hp2⟩
          · exact ⟨h1, h2.ge, h2 ▸ hlotop⟩
          · rw [hY0] at hp
            exact ⟨hp1 ▸ hXQ p hp, h2, hp2.trans (hXtop p hp)⟩
        · exact ⟨h1, h2, h3⟩
    rw [hP, hL0]
    refine collapses_under hQ lo D g _ _ hD (fun _ => hQ) hglo hcov
      (hXc.union (isClosed_under hQ.2.isClosed lo D g fun j => (hD j).2.isClosed))
      subset_union_right ?_
    refine eq_empty_iff_forall_notMem.2 fun q ⟨⟨_, hqD⟩, hqL⟩ => hqD ?_
    rcases hqL with hqX | hqD'
    · rw [hU]
      exact Or.inr ⟨(hXlo q hqX).le, q, hY0 ▸ hqX, rfl, le_rfl⟩
    · exact hqD'
  -- part 3: the base and the arc onto `X`
  have hpt := hXlo pt hptX
  set foot : F × ℝ := (pt.1, lo)
  have hseg := downAbove_singleton (lo := lo) hpt.le
  have hsegc : IsClosed (downAbove lo {pt}) := by
    rw [hseg]
    exact ((finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hbase := base_convexHull_eq e lo
  have hfoot : foot ∈ base Q lo := ⟨hXQ pt hptX, rfl⟩
  have hfootseg : foot ∈ downAbove lo {pt} := ⟨le_rfl, pt, rfl, rfl, hpt.le⟩
  have hind : AffineIndependent ℝ fun i => (e i, lo) := by
    refine AffineIndependent.of_comp (LinearMap.fst ℝ F ℝ).toAffineMap ?_
    exact he
  have h3 : Collapses (base Q lo ∪ (X ∪ downAbove lo {pt})) ({foot} ∪ (X ∪ downAbove lo {pt})) := by
    have := collapses_convexHull_point hind (hbase ▸ hfoot)
    rw [← hbase] at this
    refine this.union_right (hXc.union hsegc) ?_
    rintro q ⟨hq | hq, hqb⟩
    · exact absurd hqb.2 (hXlo q hq).ne'
    · obtain ⟨-, p, rfl, hp1, -⟩ := hq
      exact Prod.ext hp1 hqb.2
  have hXseg : X ∩ downAbove lo {pt} ⊆ {pt} := by
    rintro q ⟨hqX, _, p, hp, hq1, hq2⟩
    rw [mem_singleton_iff] at hp
    rw [hp] at hq1 hq2
    by_contra hne
    have hqY : q ∉ Y N := by rw [hYN]; exact hne
    cases N with
    | zero => exact hqY (hY0 ▸ hqX)
    | succ k =>
      obtain ⟨j, hjk, hqj, hqj1⟩ := hseq.exists_removed (hY0 ▸ hqX) k hqY
      have := hseq.sunny j (Nat.lt_succ_of_le hjk) q hqj hqj1 pt
        (hseq.antitone (hjk.trans (Nat.le_succ k)) le_rfl (hYN ▸ rfl)) hq1.symm
      exact hne (Prod.ext hq1 (le_antisymm hq2 this))
  have h4 : Collapses (downAbove lo {pt} ∪ X) ({pt} ∪ X) := by
    have hne : foot ≠ pt := fun h => hpt.ne (congrArg Prod.snd h)
    have hmem : pt ∈ convexHull ℝ (range ![foot, pt]) :=
      subset_convexHull ℝ _ ⟨1, rfl⟩
    have := collapses_convexHull_point (affineIndependent_of_ne ℝ hne) hmem
    rw [← hseg] at this
    exact this.union_right hXc hXseg
  have e1 : base Q lo ∪ X ∪ downAbove lo (Y N) = base Q lo ∪ (X ∪ downAbove lo {pt}) := by
    rw [hYN, Set.union_assoc]
  have e2 : {foot} ∪ (X ∪ downAbove lo {pt}) = downAbove lo {pt} ∪ X := by
    rw [Set.union_comm X, ← Set.union_assoc, Set.singleton_union, insert_eq_of_mem hfootseg]
  have e3 : {pt} ∪ X = X := by rw [Set.singleton_union, insert_eq_of_mem hptX]
  have := (h1.trans h2)
  rw [e1] at this
  have h34 := h3.trans (e2 ▸ h4)
  rw [e3] at h34
  exact this.trans h34

end TopComb
