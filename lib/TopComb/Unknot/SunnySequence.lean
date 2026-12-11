module

public import TopComb.Unknot.ZeemanStep

@[expose] public section

/-!
# Lemma 20 along a linear sunny collapse sequence

The interface between Zeeman's Lemmas 23 and 20 is a **linear sunny collapse sequence**
`X = Y₀ ⊇ Y₁ ⊇ … ⊇ Y_N`. Here:
* `Y_k = Y_{k+1} ∪ σ_k`, with `σ_k = conv(c_k)` a linear simplex;
* the facets of `σ_k` through `c_k 0` stay in `Y_{k+1}`;
* no point removed at step `k` (a point of `Y_k \ Y_{k+1}`) lies strictly below a point of `Y_k`;
* conversely, the points of `σ_k` that stay in `Y_{k+1}` lie on facets through `c_k 0`.

`TopComb.collapses_sunnySeq` runs Zeeman's step (`TopComb.collapses_shadowAbove`) along such a sequence.
It proves `L₀ ↘ L_N`, where `L_k = base ∪ X ∪ ↓Y_k` and `↓` is the part of the down-set at height
at least `lo`.

Two families of hypotheses remain:
* `HasUnderRep`: each `↓Y_k ∪ base` is a region under finitely many affine graphs over cells. This
  holds when `Y_k` is a finite union of non-vertical simplices (Lemma 22 (ii)).
* `WedgeStmt`: for each step, a δ-wedge exists.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The part of the down-set of `V` at height at least `lo`: the points below a point of `V`. -/
def downAbove (lo : ℝ) (V : Set (F × ℝ)) : Set (F × ℝ) :=
  {q | lo ≤ q.2 ∧ ∃ p ∈ V, q.1 = p.1 ∧ q.2 ≤ p.2}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem downAbove_union (lo : ℝ) (V W : Set (F × ℝ)) :
    downAbove lo (V ∪ W) = downAbove lo V ∪ downAbove lo W := by
  ext q
  constructor
  · rintro ⟨h, p, hp | hp, h1, h2⟩
    · exact Or.inl ⟨h, p, hp, h1, h2⟩
    · exact Or.inr ⟨h, p, hp, h1, h2⟩
  · rintro (⟨h, p, hp, h1, h2⟩ | ⟨h, p, hp, h1, h2⟩)
    · exact ⟨h, p, Or.inl hp, h1, h2⟩
    · exact ⟨h, p, Or.inr hp, h1, h2⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem subset_downAbove {lo : ℝ} {V : Set (F × ℝ)} (hV : ∀ q ∈ V, lo ≤ q.2) :
    V ⊆ downAbove lo V :=
  fun q hq => ⟨hV q hq, q, hq, rfl, le_rfl⟩

/-- The base `Q × {lo}`. -/
def base (Q : Set F) (lo : ℝ) : Set (F × ℝ) := {q | q.1 ∈ Q ∧ q.2 = lo}

/-- `↓V ∪ base` is the region under finitely many affine graphs over cells covering `Q`, all
at height at least `lo`. -/
def HasUnderRep (Q : Set F) (lo : ℝ) (V : Set (F × ℝ)) : Prop :=
  ∃ (n : ℕ) (D : Fin n → Set F) (g : Fin n → F →ᴬ[ℝ] ℝ), (∀ j, IsConvexCell (D j)) ∧
    (∀ j, ∀ y ∈ D j, lo ≤ g j y) ∧ (∀ y ∈ Q, ∃ j, y ∈ D j) ∧
      under Q lo D g = base Q lo ∪ downAbove lo V

/-- **The wedge condition** for step `k`: the δ-wedge below `σ = conv c` stays above `lo` and
meets `base ∪ ↓Y_{k+1}` only in `σ` (Zeeman's wedge). -/
def WedgeCond {m : ℕ} (Q : Set F) (lo : ℝ) (c : Fin (m + 2) → F × ℝ) (V : Set (F × ℝ)) :
    Prop :=
  ∃ δ > 0, (∀ q ∈ wedge c δ, lo ≤ q.2) ∧
    wedge c δ ∩ (base Q lo ∪ downAbove lo V) ⊆ convexHull ℝ (range c)

/-- A **linear sunny collapse sequence** `Y 0 ⊇ Y 1 ⊇ … ⊇ Y N`. Step `k`
removes the simplex `conv (c k)` (of dimension `dim k + 1`) from its facet opposite `c k 0`. -/
structure IsSunnySeq (N : ℕ) (Y : ℕ → Set (F × ℝ)) (dim : ℕ → ℕ)
    (c : ∀ k, Fin (dim k + 2) → F × ℝ) : Prop where
  step : ∀ k < N, Y k = Y (k + 1) ∪ convexHull ℝ (range (c k))
  nonvertical : ∀ k < N, AffineIndependent ℝ fun i => (c k i).1
  facets : ∀ k < N, ∀ w ∈ modelSimplex (dim k + 1), (∃ l : Fin (dim k + 1), w l.succ = 0) →
    simplexBaryMap (c k) w ∈ Y (k + 1)
  sunny : ∀ k < N, ∀ q ∈ Y k, q ∉ Y (k + 1) → ∀ p ∈ Y k, p.1 = q.1 → p.2 ≤ q.2
  /-- The cell condition `σ_k ∩ Y_{k+1} ⊆ a·∂τ` (only facets through `c k 0` stay). -/
  cell : ∀ k < N, ∀ w ∈ modelSimplex (dim k + 1), simplexBaryMap (c k) w ∈ Y (k + 1) →
    ∃ l : Fin (dim k + 1), w l.succ = 0

namespace IsSunnySeq

variable {N : ℕ} {Y : ℕ → Set (F × ℝ)} {dim : ℕ → ℕ} {c : ∀ k, Fin (dim k + 2) → F × ℝ}

theorem antitone (h : IsSunnySeq N Y dim c) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    Y k ⊆ Y j := by
  induction hjk with
  | refl => exact subset_rfl
  | @step k hjk ih =>
    have hkN : k < N := hk
    rw [h.step k hkN] at ih
    exact (subset_union_left).trans (ih hkN.le)

theorem simplex_subset (h : IsSunnySeq N Y dim c) {k : ℕ} (hk : k < N) :
    convexHull ℝ (range (c k)) ⊆ Y k := by
  rw [h.step k hk]
  exact subset_union_right

/-- A point of `Y 0` missing from `Y (k+1)` was removed at some step `j ≤ k`. -/
theorem exists_removed (_h : IsSunnySeq N Y dim c) {q : F × ℝ} (hq : q ∈ Y 0) :
    ∀ k, q ∉ Y (k + 1) → ∃ j ≤ k, q ∈ Y j ∧ q ∉ Y (j + 1) := by
  intro k
  induction k with
  | zero => exact fun hq1 => ⟨0, le_rfl, hq, hq1⟩
  | succ k ih =>
    intro hq2
    by_cases hq1 : q ∈ Y (k + 1)
    · exact ⟨k + 1, le_rfl, hq1, hq2⟩
    · obtain ⟨j, hj, h1, h2⟩ := ih hq1
      exact ⟨j, hj.trans (Nat.le_succ k), h1, h2⟩

end IsSunnySeq

/-- **Lemma 20 along a sunny sequence.** With `L k = base ∪ X ∪ ↓(Y k)`, `L 0 ↘ L N`. -/
theorem collapses_sunnySeq [FiniteDimensional ℝ F] {Q : Set F} (hQ : IsConvexCell Q) (lo : ℝ)
    {X : Set (F × ℝ)} (hX : IsClosed X) (hXlo : ∀ q ∈ X, lo ≤ q.2) {N : ℕ}
    {Y : ℕ → Set (F × ℝ)} {dim : ℕ → ℕ} {c : ∀ k, Fin (dim k + 2) → F × ℝ}
    (hseq : IsSunnySeq N Y dim c) (hY0 : Y 0 = X)
    (hcQ : ∀ k < N, projHull (c k) ⊆ Q)
    (hrep : ∀ k ≤ N, HasUnderRep Q lo (Y k))
    (hwedge : ∀ k < N, WedgeCond Q lo (c k) (Y (k + 1))) :
    Collapses (base Q lo ∪ X ∪ downAbove lo (Y 0)) (base Q lo ∪ X ∪ downAbove lo (Y N)) := by
  have hYX : ∀ k ≤ N, Y k ⊆ X := fun k hk => hY0 ▸ hseq.antitone (Nat.zero_le k) hk
  suffices H : ∀ k ≤ N, Collapses (base Q lo ∪ X ∪ downAbove lo (Y 0))
      (base Q lo ∪ X ∪ downAbove lo (Y k)) from H N le_rfl
  intro k
  induction k with
  | zero => exact fun _ => Collapses.refl _
  | succ k ih =>
    intro hk
    have hkN : k < N := hk
    refine (ih hkN.le).trans ?_
    obtain ⟨n, D, gD, hD, hglo, hcov, hU⟩ := hrep (k + 1) hk
    obtain ⟨δ, hδ, hlo, hW⟩ := hwedge k hkN
    set L := base Q lo ∪ X ∪ downAbove lo (Y (k + 1)) with hL
    have hLeq : L = X ∪ under Q lo D gD := by
      rw [hL, hU]
      ext q
      simp only [mem_union]
      tauto
    have hσX : convexHull ℝ (range (c k)) ⊆ X :=
      (hseq.simplex_subset hkN).trans (hYX k hkN.le)
    have heq : base Q lo ∪ X ∪ downAbove lo (Y k) = L ∪ shadowAbove lo (c k) := by
      rw [hseq.step k hkN, downAbove_union, hL]
      have : shadowAbove lo (c k) = downAbove lo (convexHull ℝ (range (c k))) := rfl
      rw [this]
      ext q
      simp only [mem_union]
      tauto
    rw [heq]
    refine collapses_shadowAbove hQ lo (hseq.nonvertical k hkN) (hcQ k hkN) hδ D gD hD hglo hcov
      ?_ ?_ ?_ ?_ ?_ hlo ?_
    · rw [hLeq]
      exact hX.union (isClosed_under hQ.2.isClosed lo D gD fun j => (hD j).2.isClosed)
    · rw [hLeq]
      exact subset_union_right
    · exact hσX.trans (by rw [hL]; exact Set.subset_union_right.trans Set.subset_union_left)
    · intro w hw hl
      rw [hU]
      have hmem := hseq.facets k hkN w hw hl
      refine Or.inr ⟨hXlo _ (hYX (k + 1) hk hmem), _, hmem, rfl, le_rfl⟩
    · rintro q ⟨hqL, hqsh⟩ hqU
      rw [hU] at hqU
      have hqX : q ∈ X := by
        rcases hqL with (hq | hq) | hq
        · exact absurd (Or.inl hq) hqU
        · exact hq
        · exact absurd (Or.inr hq) hqU
      have hqY : q ∉ Y (k + 1) := fun h => hqU (Or.inr ⟨hXlo q hqX, q, h, rfl, le_rfl⟩)
      rw [← hY0] at hqX
      obtain ⟨j, hjk, hqj, hqj1⟩ := hseq.exists_removed hqX k hqY
      obtain ⟨-, p, hp, hp1, hp2⟩ := hqsh
      have hpY : p ∈ Y j := hseq.antitone hjk hkN.le (hseq.simplex_subset hkN hp)
      have := hseq.sunny j (hjk.trans_lt hkN) q hqj hqj1 p hpY hp1.symm
      have hqp : q = p := Prod.ext hp1 (le_antisymm hp2 this)
      exact hqp ▸ hp
    · intro q hq
      exact hW (by rw [← hU]; exact hq)

end TopComb
