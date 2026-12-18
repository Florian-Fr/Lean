module

public import BeyondPrimePowers.Birch.LocalParity
public import BeyondPrimePowers.Birch.GridParity

@[expose] public section

/-!
# Sampling a disk away from the drawing

A sufficiently fine square mesh admits a single choice of nearby off-trace points for each
image point. Every cell, with its perturbed corners, fits in a local ball.
-/

namespace BeyondPrimePowers.Birch

open Set
open scoped unitInterval

noncomputable section

/-- The position at parameter `t` in the `j`th mesh interval. The clipping makes this a total
function of the natural-number index. -/
def meshArc (n j : ℕ) (t : I) : I :=
  ⟨min (((j : ℝ) + (t : ℝ)) / (n : ℝ)) 1,
    le_min (div_nonneg (add_nonneg (Nat.cast_nonneg _) t.prop.1) (Nat.cast_nonneg _)) zero_le_one,
    min_le_right _ _⟩

/-- The `j`th mesh point in the unit interval. -/
def meshPoint (n j : ℕ) : I := meshArc n j 0

@[simp] theorem meshArc_zero (n j : ℕ) : meshArc n j 0 = meshPoint n j := rfl

@[simp] theorem meshArc_one (n j : ℕ) : meshArc n j 1 = meshPoint n (j + 1) := by
  apply Subtype.ext
  simp [meshArc, meshPoint, Nat.cast_add]

@[simp] theorem meshPoint_zero (n : ℕ) : meshPoint n 0 = 0 := by
  apply Subtype.ext
  simp [meshArc, meshPoint]

@[simp] theorem meshPoint_last (n : ℕ) (hn : 0 < n) : meshPoint n n = 1 := by
  apply Subtype.ext
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [meshArc, meshPoint, hn']

theorem continuous_meshArc (n j : ℕ) : Continuous (meshArc n j) := by
  apply Continuous.subtype_mk
  fun_prop

theorem coe_meshArc_of_lt {n j : ℕ} (hj : j < n) (t : I) :
    ((meshArc n j t : I) : ℝ) = ((j : ℝ) + (t : ℝ)) / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact min_eq_left ((div_le_one hn).mpr (by linarith [t.prop.2]))

private theorem dist_meshArc_le {n j : ℕ} (hj : j < n) (t : I) :
    dist (meshArc n j t) (meshPoint n j) ≤ 1 / (n : ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [Subtype.dist_eq, Real.dist_eq, coe_meshArc_of_lt hj,
    show ((meshPoint n j : I) : ℝ) = (j : ℝ) / (n : ℝ) by
      exact (coe_meshArc_of_lt hj (0 : I)).trans (by simp),
    ← sub_div, add_sub_cancel_left, abs_of_nonneg (div_nonneg t.prop.1 hn)]
  exact div_le_div_of_nonneg_right t.prop.2 hn

variable {N : ℕ} (D : Drawing N)

theorem Drawing.exists_diskMesh (hN : 3 ≤ N + 1) (F : C(I × I, ℂ)) :
    ∃ n : ℕ, 0 < n ∧ ∃ sample : ℂ → ↥(D.traceᶜ),
      (∀ z ∉ D.trace, (sample z).val = z) ∧
      ∀ i < n, ∀ j < n, ∃ (c : ℂ) (r : ℝ),
        Nonempty (D.LocalRegion (Metric.ball c r)) ∧
        ∀ s t : I,
          F (meshArc n i s, meshArc n j t) ∈ Metric.ball c r ∧
          (sample (F (meshArc n i s, meshArc n j t))).val ∈ Metric.ball c r := by
  choose r hr hLocal using D.exists_localRegion_ball hN
  have hcover : range F ⊆ ⋃ c, Metric.ball c (r c) := by
    intro z _
    exact mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hr z)⟩
  obtain ⟨δ, hδ, hNum⟩ := lebesgue_number_lemma_of_metric (isCompact_range F.continuous)
    (fun _ => Metric.isOpen_ball) hcover
  obtain ⟨ε, hε, hUniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (δ / 3) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
  let n := n₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnε : 1 / (n : ℝ) < ε := by simpa [n] using hn₀
  have hsample (z : ℂ) : ∃ w : ↥(D.traceᶜ), dist w.val z < δ / 3 ∧
      (z ∉ D.trace → w.val = z) := by
    by_cases hz : z ∉ D.trace
    · exact ⟨⟨z,hz⟩,by simpa only [dist_self] using (show 0 < δ / 3 by positivity),fun _ => rfl⟩
    · obtain ⟨w,hw,hd⟩ := (D.dense_compl_trace hN).exists_dist_lt z (show 0 < δ / 3 by positivity)
      exact ⟨⟨w,hw⟩,by simpa only [dist_comm] using hd,fun he => (hz he).elim⟩
  choose sample hNear hFixed using hsample
  refine ⟨n,hn,sample,hFixed,?_⟩
  intro i hi j hj
  let corner := F (meshPoint n i, meshPoint n j)
  obtain ⟨c,hc⟩ := hNum corner (mem_range_self _)
  refine ⟨c,r c,hLocal c,?_⟩
  intro s t
  let p := F (meshArc n i s, meshArc n j t)
  have hdParam : dist (meshArc n i s, meshArc n j t)
      (meshPoint n i, meshPoint n j) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_meshArc_le hi s).trans_lt hnε, (dist_meshArc_le hj t).trans_lt hnε⟩
  have hp : dist p corner < δ / 3 := hUniform hdParam
  have hs := hNear p
  have hd := dist_triangle (sample p).val p corner
  exact ⟨hc (Metric.mem_ball.mpr (by linarith)),hc (Metric.mem_ball.mpr (by linarith))⟩

/-- A parametrized portion of the boundary of a square filling. -/
def meshBoundaryArc (F : C(I × I, ℂ)) (n j : ℕ) :
    Path (F (1,meshPoint n j)) (F (1,meshPoint n (j + 1))) where
  toFun t := F (1,meshArc n j t)
  continuous_toFun := F.continuous.comp (continuous_const.prodMk (continuous_meshArc n j))
  source' := by simp
  target' := by simp

namespace Drawing.Viewpoint

variable {D} {q : ℕ} {x y : ℂ}

/-- With zero edge labels at both endpoints and a path in the complement of the trace, all the
vertex transports coincide. -/
theorem pathBit_eq_of_edgeLabels_zero (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (η : Path x y) (hη : ∀ t, η t ∉ D.trace)
    (hx : ∀ i j, (D.edgeLabel X.offTrace X.lifts).label i j = 0)
    (hy : ∀ i j, (D.edgeLabel Y.offTrace Y.lifts).label i j = 0)
    (i j : Fin (N + 1)) :
    X.pathBit Y η i = X.pathBit Y η j := by
  have hd (s t) : D.edge i j s ≠ η t := fun h => hη t (h ▸ D.edge_mem_trace i j s)
  have h := D.vertexTransport_square X.offTrace Y.offTrace η X.lifts Y.lifts i j hd
  change _ + _ = (D.edgeLabel X.offTrace X.lifts).label i j +
    (D.edgeLabel Y.offTrace Y.lifts).label i j at h
  rw [hx, hy, add_zero, ← X.pathBit_of_avoids Y η i, ← X.pathBit_of_avoids Y η j] at h
  simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_left h

theorem majorityBit_eq_of_edgeLabels_zero (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (η : Path x y) (hη : ∀ t, η t ∉ D.trace) (hN : N + 1 = 3 * q) (hq : 2 ≤ q)
    (hx : ∀ i j, (D.edgeLabel X.offTrace X.lifts).label i j = 0)
    (hy : ∀ i j, (D.edgeLabel Y.offTrace Y.lifts).label i j = 0)
    (i : Fin (N + 1)) :
    X.majorityBit Y η = X.pathBit Y η i := by
  have hc := X.commonIndices_card_lower Y ∅ hN hq (by simp)
  have hp : 0 < (X.commonIndices Y ∅).card := by omega
  unfold majorityBit
  have he j := pathBit_eq_of_edgeLabels_zero X Y η hη hx hy j i
  rcases bit_eq_zero_or_one (X.pathBit Y η i) with h | h
  · simp [he, h]
  · simp [he, h, show (X.commonIndices Y ∅).card < 2 * (X.commonIndices Y ∅).card by omega]

end Drawing.Viewpoint

/-- A disk filling forces the boundary sum of transport bits at each index to be zero, when
component labels exist throughout the complement and the boundary has zero edge labels. -/
theorem Drawing.exists_mesh_boundary_sum_eq_zero {q : ℕ} (hN : N + 1 = 3 * q) (hq : 2 ≤ q)
    (F : C(I × I, ℂ)) (hseam : ∀ s : I, F (s,1) = F (s,0))
    (hcenter : ∀ t : I, F (0,t) = F (0,0)) (hboundary : ∀ t : I, F (1,t) ∉ D.trace)
    (V : (u : ↥(D.traceᶜ)) → D.Viewpoint q u.val)
    (hEmpty : ∀ t : I, ∀ i j, (D.edgeLabel (V ⟨F (1,t), hboundary t⟩).offTrace
      (V ⟨F (1,t), hboundary t⟩).lifts).label i j = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∑ j ∈ Finset.range n,
      (V ⟨F (1,meshPoint n j), hboundary _⟩).pathBit
        (V ⟨F (1,meshPoint n (j + 1)), hboundary _⟩) (meshBoundaryArc F n j) i = 0 := by
  obtain ⟨n,hn,sample,hFixed,hCells⟩ := D.exists_diskMesh (by omega) F
  let A (i j : ℕ) := sample (F (meshPoint n i,meshPoint n j))
  let d (u v : ↥(D.traceᶜ)) := (V u).chordBit (V v)
  have hGrid : ∑ j ∈ Finset.range n, d (A n j) (A n (j + 1)) = 0 := by
    apply grid_boundary_sum_eq_zero A d n n (fun u => Viewpoint.chordBit_refl (V u))
    · intro i hi j hj
      obtain ⟨c,r,⟨L⟩,hCell⟩ := hCells i hi j hj
      apply Viewpoint.chordBit_cell _ _ _ _ hN hq L (convex_ball c r)
      · exact (hCell 0 0).2
      · simpa only [meshArc_zero, meshArc_one] using (hCell 0 1).2
      · simpa only [meshArc_zero, meshArc_one] using (hCell 1 0).2
      · simpa only [meshArc_zero, meshArc_one] using (hCell 1 1).2
    · intro i _
      simp [A, meshPoint_last n hn, hseam]
    · intro j _
      simp [A, hcenter]
  refine ⟨n,hn,fun i => ?_⟩
  rw [← hGrid]
  apply Finset.sum_congr rfl
  intro j hj
  let u : ↥(D.traceᶜ) := ⟨F (1,meshPoint n j),hboundary _⟩
  let v : ↥(D.traceᶜ) := ⟨F (1,meshPoint n (j + 1)),hboundary _⟩
  have hu : A n j = u := Subtype.ext (by
    simp only [A, meshPoint_last n hn, u]
    exact hFixed _ (hboundary _))
  have hv : A n (j + 1) = v := Subtype.ext (by
    simp only [A, meshPoint_last n hn, v]
    exact hFixed _ (hboundary _))
  rw [hu,hv]
  obtain ⟨c,r,⟨L⟩,hCell⟩ := hCells (n - 1) (by omega) j (Finset.mem_range.mp hj)
  let η := meshBoundaryArc F n j
  have hArc (t : I) : η t ∈ Metric.ball c r := by
    have he : n - 1 + 1 = n := by omega
    change F (1,meshArc n j t) ∈ Metric.ball c r
    simpa only [meshArc_one, he, meshPoint_last n hn] using (hCell 1 t).1
  have hChord (t : I) : Viewpoint.chord u.val v.val t ∈ Metric.ball c r :=
    Viewpoint.chord_mem_convex (convex_ball c r) ((show η 0 = u.val from η.source) ▸ hArc 0)
      ((show η 1 = v.val from η.target) ▸ hArc 1) t
  have hEqual := Viewpoint.majorityBit_eq_of_convex (V u) (V v) hN hq L (convex_ball c r)
    η (Viewpoint.chord u.val v.val) hArc hChord
  change (V u).pathBit (V v) η i = (V u).chordBit (V v)
  rw [← (V u).majorityBit_eq_of_edgeLabels_zero (V v) η
    (fun t => hboundary (meshArc n j t)) hN hq (hEmpty _) (hEmpty _) i]
  exact hEqual

end

end BeyondPrimePowers.Birch
