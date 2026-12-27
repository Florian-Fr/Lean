module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.NumberTheory.Harmonic.Bounds
public import TopComb.Combinatorics.DeletionRecurrence
public import TopComb.LowerEnvelopes.MinimizationDiagrams
public import TopComb.LowerEnvelopes.VertexLevels

/-!
# The complexity of the lower envelope of triangles in space

Let `σ(n)` be the largest number of pieces of the lower envelope of `n` segments in the plane. The
recurrence for the number of the germs of edges at the inner vertices of the lower envelope of `n`
polygons with `e` sides gives the bound `576 e n σ(n) ln n`. Therefore the
projection of the lower envelope has at most `4608 e n σ(n) ln n + e n (7 e + 42) σ(n)` vertices,
edges and polygons. This contains the bound of order `n σ(n) log n` for triangles, in all positions.

## Main definitions

* `TopComb.LowerEnvelopes.triangleFamily p hp`: the family of polygons for the triangles in space
  with the corners `p i k`, whose projections have an inner point.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.ncard_germs_le`: the number of germs.
* `TopComb.LowerEnvelopes.PolygonFamily.ncard_faces_le_mul_log`: the complexity of the projection.
* `TopComb.LowerEnvelopes.convexHull_eq_triangleFamily`: the triangles are the polygons of the
  family.
* `TopComb.LowerEnvelopes.iInter_affineSpan_eq_iff`: triangles whose planes meet in one point.
* `TopComb.LowerEnvelopes.lowest_triangleFamily`: the lowest triangles above a point.

## References

* B. Tagansky, *A new technique for analyzing substructures in arrangements of piecewise linear
  surfaces*, Discrete Comput. Geom. 16 (1996), 455–479.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Finset

namespace TopComb.LowerEnvelopes

namespace PolygonFamily

variable {ι κ : Type*} {F : PolygonFamily ι κ} {S : Finset ι}

/-- Two polygons have no inner vertex. -/
private theorem germs_eq_empty (hS : #S ≤ 2) : F.germs S = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ⟨x, u⟩ ⟨-, -, h, -⟩
  have h1 := h.three_le_ncard (finite_lowest x)
  have h2 := Set.ncard_le_ncard (fun i hi => hi.1 : F.lowest S x ⊆ S) S.finite_toSet
  rw [Set.ncard_coe_finset] at h2
  exact absurd (h1.trans (h2.trans hS)) (by norm_num)

private theorem sum_inv_le_log {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ Ico 2 n, (1 : ℝ) / m ≤ Real.log n := by
  have h1 := harmonic_le_one_add_log (n - 1)
  have h2 : ((harmonic (n - 1) : ℚ) : ℝ) = 1 + ∑ m ∈ Ico 2 n, (1 : ℝ) / m := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    have h3 : Icc 1 (n - 1) = Ico 1 n := by
      ext m
      simp only [mem_Icc, mem_Ico]
      omega
    rw [h3, sum_eq_sum_Ico_succ_bot (by omega)]
    simp
  have h3 : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1)) (by exact_mod_cast Nat.sub_le n 1)
  linarith

/-- **The number of germs**: for `n ≥ 2` polygons with `e` sides there are at most
`576 e n σ(n) ln n` germs of edges at the inner vertices of the projection of the lower
envelope. -/
theorem ncard_germs_le [Fintype κ] (hS : 2 ≤ #S) :
    ((F.germs S).ncard : ℝ) ≤
      576 * Fintype.card κ * (#S * maxSegmentPieces #S) * Real.log #S := by
  classical
  set n := #S with hn
  set E : ℝ := (Fintype.card κ : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the largest number of germs for subfamilies with `m` polygons
  let f : ℕ → ℕ := fun m => (S.powersetCard m).sup fun T => (F.germs T).ncard
  have hf : ∀ T ⊆ S, (F.germs T).ncard ≤ f #T := fun T hT =>
    le_sup (f := fun T => (F.germs T).ncard) (mem_powersetCard.2 ⟨hT, rfl⟩)
  have h2 : f 2 = 0 := by
    refine Nat.le_zero.1 (Finset.sup_le fun T hT => ?_)
    rw [germs_eq_empty (mem_powersetCard.1 hT).2.le, Set.ncard_empty]
  have hrec : ∀ m : ℕ, 2 < m → ((m : ℝ) - 2) * f m ≤
      m * (f (m - 1) + 96 * E * maxSegmentPieces (m - 1 + 1)) := by
    intro m hm
    have hm2 : (2 : ℝ) < m := by exact_mod_cast hm
    rcases (S.powersetCard m).eq_empty_or_nonempty with h0 | h0
    · have h1 : f m = 0 := by simp [f, h0]
      rw [h1, Nat.cast_zero, mul_zero]
      positivity
    · obtain ⟨T, hT, hTm⟩ := exists_mem_eq_sup _ h0 fun T => (F.germs T).ncard
      obtain ⟨hTS, hTc⟩ := mem_powersetCard.1 hT
      have h1 := sub_two_mul_ncard_germs_le (F := F) (S := T)
      have h3 : ∑ h ∈ T, (F.germs (T.erase h)).ncard ≤ #T * f (m - 1) := by
        rw [← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun h hh => ?_
        have h4 := hf (T.erase h) ((erase_subset _ _).trans hTS)
        rwa [card_erase_of_mem hh, hTc] at h4
      have h4 : m * f m ≤ m * f (m - 1) + 2 * f m +
          96 * (m * Fintype.card κ * maxSegmentPieces m) := by
        rw [hTc] at h1 h3
        change m * (S.powersetCard m).sup _ ≤ _ + 2 * (S.powersetCard m).sup _ + _
        rw [hTm]
        omega
      have h5 : (m : ℝ) * f m ≤ m * f (m - 1) + 2 * f m + 96 * (m * E * maxSegmentPieces m) := by
        rw [hE]
        exact_mod_cast h4
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      linarith
  have h3 := div_choose_le_add_sum (k := 2) (f := fun m => (f m : ℝ))
    (e := fun m => 96 * E * maxSegmentPieces (m + 1)) (by exact_mod_cast hrec) hS
  rw [h2, Nat.cast_zero, zero_add] at h3
  have h4 : ∑ m ∈ Ico 2 n, 96 * E * maxSegmentPieces (m + 1) / (m.choose 2 : ℕ) ≤
      ∑ m ∈ Ico 2 n, 1152 * E * (maxSegmentPieces n / n) * (1 / m) := by
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hm2, hmn⟩ := mem_Ico.1 hm
    have h5 : (n : ℝ) * maxSegmentPieces (m + 1) ≤ 2 * (m + 1) * maxSegmentPieces n := by
      exact_mod_cast mul_maxSegmentPieces_le (Nat.succ_pos m) hmn
    have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    rw [Nat.cast_choose_two]
    have h6 : (maxSegmentPieces (m + 1) : ℝ) ≤ 2 * (m + 1) * (maxSegmentPieces n / n) := by
      rw [← mul_div_assoc, le_div_iff₀ hn0]
      linarith
    have h7 : (0 : ℝ) ≤ maxSegmentPieces n / n := by positivity
    rw [div_le_iff₀ (by nlinarith)]
    have h8 : 1152 * E * (maxSegmentPieces n / n) * (1 / m) * ((m : ℝ) * (m - 1) / 2) =
        96 * E * (6 * (m - 1) * (maxSegmentPieces n / n)) := by
      field_simp
      ring
    rw [h8]
    refine mul_le_mul_of_nonneg_left (h6.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) h7
  rw [← mul_sum] at h4
  have h5 := h3.trans (h4.trans (mul_le_mul_of_nonneg_left (sum_inv_le_log hS) (by positivity)))
  have h6 : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos hS
  rw [div_le_iff₀ h6, Nat.cast_choose_two] at h5
  have h7 : ((F.germs S).ncard : ℝ) ≤ f n := by exact_mod_cast hf S subset_rfl
  refine h7.trans (h5.trans ?_)
  have h8 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  calc 1152 * E * (maxSegmentPieces n / n) * Real.log n * ((n : ℝ) * (n - 1) / 2)
      ≤ 1152 * E * (maxSegmentPieces n / n) * Real.log n * ((n : ℝ) * n / 2) := by
        gcongr
        linarith
    _ = _ := by
        field_simp
        ring

/-- **The complexity of the lower envelope of polygons in space**: for `n ≥ 1` polygons with `e`
sides, in all positions, the projection of the lower envelope has at most
`4608 e n σ(n) ln n + e (7 e + 42) n σ(n)` vertices, edges and polygons. -/
theorem ncard_faces_le_mul_log [Fintype κ] [Nonempty κ] (hS : S.Nonempty) :
    (PlanarDiagram.faces (F.lowest S)).Finite ∧
    ((PlanarDiagram.faces (F.lowest S)).ncard : ℝ) ≤
      Fintype.card κ * (#S * maxSegmentPieces #S) *
        (4608 * Real.log #S + (7 * Fintype.card κ + 42)) := by
  obtain ⟨h1, h2⟩ := ncard_faces_le (F := F) hS
  refine ⟨h1, ?_⟩
  have h3 : ((PlanarDiagram.faces (F.lowest S)).ncard : ℝ) ≤ 8 * (F.germs S).ncard +
      #S * Fintype.card κ *
        (7 * (#S * Fintype.card κ) + 39 * maxSegmentPieces #S + 3) := by exact_mod_cast h2
  have h4 : ((F.germs S).ncard : ℝ) ≤
      576 * Fintype.card κ * (#S * maxSegmentPieces #S) * Real.log #S := by
    rcases Nat.lt_or_ge #S 2 with h | h
    · rw [germs_eq_empty (by omega), Set.ncard_empty, Nat.cast_zero]
      have := Real.log_natCast_nonneg #S
      positivity
    · exact ncard_germs_le h
  have h5 : (#S : ℝ) ≤ maxSegmentPieces #S := by exact_mod_cast le_maxSegmentPieces _
  have h6 : (1 : ℝ) ≤ #S := by exact_mod_cast hS.card_pos
  have h7 : (7 * (#S * Fintype.card κ) + 39 * maxSegmentPieces #S + 3 : ℝ) ≤
      (7 * Fintype.card κ + 42) * maxSegmentPieces #S := by
    have := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) #S) (Nat.cast_nonneg (Fintype.card κ)))
  linarith

end PolygonFamily

/-! ### Triangles -/

variable {ι : Type*} (p : ι → Fin 3 → (ℝ × ℝ) × ℝ)
  (hp : ∀ i, AffineIndependent ℝ fun k => (p i k).1)

/-- The projections of the corners of the triangle `i` as an affine basis of the plane. -/
noncomputable def cornerBasis (i : ι) : AffineBasis (Fin 3) ℝ (ℝ × ℝ) :=
  ⟨fun k => (p i k).1, hp i, by
    rw [AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one (hp i), Fintype.card_fin,
      Module.finrank_prod, Module.finrank_self]⟩

@[simp]
theorem cornerBasis_apply (i : ι) (k : Fin 3) : cornerBasis p hp i k = (p i k).1 := rfl

/-- The affine function on the plane whose graph contains the triangle `i`. -/
noncomputable def heightFunction (i : ι) : ℝ × ℝ →ᵃ[ℝ] ℝ :=
  ∑ k, (p i k).2 • (cornerBasis p hp i).coord k

theorem heightFunction_apply (i : ι) (x : ℝ × ℝ) :
    heightFunction p hp i x = ∑ k, (p i k).2 * (cornerBasis p hp i).coord k x := by
  simp only [heightFunction, Fin.sum_univ_three, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- **A family of triangles in space** with the corners `p i k`. No triangle is vertical: the
projections of its corners do not lie on a line. The walls are given by the barycentric
coordinates. -/
noncomputable def triangleFamily : PolygonFamily ι (Fin 3) where
  f := heightFunction p hp
  wall i k := (cornerBasis p hp i).coord k
  linear_wall_ne_zero i k h := by
    have h1 := (cornerBasis p hp i).coord_apply_eq k
    have h2 := (cornerBasis p hp i).coord_apply_ne (i := k) (j := k + 1) (by simp)
    have h3 := ((cornerBasis p hp i).coord k).linear_apply_vsub (cornerBasis p hp i k)
      (cornerBasis p hp i (k + 1))
    rw [h1, h2, h] at h3
    norm_num at h3
  isBounded_dom i := by
    rw [← (cornerBasis p hp i).convexHull_eq_nonneg_coord]
    exact isBounded_convexHull.2 (Set.finite_range _).isBounded

theorem dom_triangleFamily (i : ι) : (triangleFamily p hp).dom i =
    convexHull ℝ (Set.range fun k => (p i k).1) :=
  ((cornerBasis p hp i).convexHull_eq_nonneg_coord).symm

/-- **The triangles** are the graphs of the affine functions of the family on the projections. -/
theorem convexHull_eq_triangleFamily (i : ι) : convexHull ℝ (Set.range (p i)) =
    {v | v.1 ∈ (triangleFamily p hp).dom i ∧ v.2 = (triangleFamily p hp).f i v.1} := by
  set b := cornerBasis p hp i with hb
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [dom_triangleFamily]
      exact subset_convexHull ℝ _ ⟨k, rfl⟩
    · change _ = heightFunction p hp i (b k)
      rw [heightFunction_apply,
        sum_eq_single k (fun l _ hl => by rw [b.coord_apply_ne hl, mul_zero])
          (fun h => absurd (mem_univ k) h), b.coord_apply_eq, mul_one]
  · rintro v ⟨hv, hv'⟩ v' ⟨hw, hw'⟩ s t hs ht hst
    refine ⟨?_, ?_⟩
    · rw [dom_triangleFamily] at hv hw ⊢
      exact convex_convexHull ℝ _ hv hw hs ht hst
    · change s * v.2 + t * v'.2 = (triangleFamily p hp).f i (s • v.1 + t • v'.1)
      rw [Convex.combo_affine_apply hst, hv', hw', smul_eq_mul, smul_eq_mul]
  · rintro ⟨x, z⟩ ⟨hx, hz⟩
    have h1 : ((x, z) : (ℝ × ℝ) × ℝ) = ∑ k, b.coord k x • p i k := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (b.linear_combination_coord_eq_self x).symm
      · rw [Prod.snd_sum]
        refine hz.trans ((heightFunction_apply p hp i x).trans (sum_congr rfl fun k _ => ?_))
        exact mul_comm _ _
    rw [h1]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hx k) (b.sum_coord_apply_eq_one x)
      fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩

/-- The planes that contain the triangles are the graphs of the affine functions of the family. -/
theorem affineSpan_eq_triangleFamily (i : ι) :
    (affineSpan ℝ (Set.range (p i)) : Set ((ℝ × ℝ) × ℝ)) =
      {v | v.2 = (triangleFamily p hp).f i v.1} := by
  set b := cornerBasis p hp i with hb
  have hcorner : ∀ k, (p i k).2 = (triangleFamily p hp).f i (p i k).1 := fun k => by
    have h := subset_convexHull ℝ (Set.range (p i)) ⟨k, rfl⟩
    rw [convexHull_eq_triangleFamily p hp] at h
    exact h.2
  refine Set.Subset.antisymm (fun v hv => ?_) ?_
  · refine affineSpan_induction (p := fun v => v.2 = (triangleFamily p hp).f i v.1) hv ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact hcorner k
    · intro c u v w hu hv hw
      have h1 : (c • (u -ᵥ v) +ᵥ w).1 = w.1 + (c • u.1 + (-c) • v.1) := by
        simp only [vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_sub,
          neg_smul]
        abel
      have h2 : (triangleFamily p hp).f i u.1 - (triangleFamily p hp).f i v.1 =
          (triangleFamily p hp).slope i (u.1 - v.1) := by
        have := (triangleFamily p hp).f_add i v.1 (u.1 - v.1)
        rw [add_sub_cancel] at this
        rw [this, add_sub_cancel_left]
      have h3 : c • u.1 + (-c) • v.1 = c • (u.1 - v.1) := by
        rw [neg_smul, smul_sub, sub_eq_add_neg]
      rw [h1, h3, PolygonFamily.f_add, map_smul, ← h2, ← hu, ← hv, ← hw]
      simp only [vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      ring
  · rintro ⟨x, z⟩ hz
    have h1 : ((x, z) : (ℝ × ℝ) × ℝ) = ∑ k, b.coord k x • p i k := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (b.linear_combination_coord_eq_self x).symm
      · rw [Prod.snd_sum]
        refine Eq.trans hz ((heightFunction_apply p hp i x).trans (sum_congr rfl fun k _ => ?_))
        exact mul_comm _ _
    have h2 := b.sum_coord_apply_eq_one x
    rw [h1, ← Finset.affineCombination_eq_linear_combination _ _ _ h2]
    exact affineCombination_mem_affineSpan h2 _

/-- The planes of triangles with a common point `v` meet only in `v` if and only if the gradients of
the triangles do not lie on a line. -/
theorem iInter_affineSpan_eq_iff {T : Set ι} {v : (ℝ × ℝ) × ℝ}
    (hv : ∀ i ∈ T, v.2 = (triangleFamily p hp).f i v.1) :
    (⋂ i ∈ T, (affineSpan ℝ (Set.range (p i)) : Set ((ℝ × ℝ) × ℝ))) = {v} ↔
      Spread (triangleFamily p hp).slope T := by
  simp only [affineSpan_eq_triangleFamily p hp]
  constructor
  · intro h
    by_contra h1
    simp only [Spread, not_forall, not_exists, not_and, not_not] at h1
    obtain ⟨d, hd, h1⟩ := h1
    obtain ⟨c, hc⟩ : ∃ c, ∀ i ∈ T, (triangleFamily p hp).slope i d = c := by
      rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact ⟨0, by simp⟩
      · exact ⟨_, fun j hj => h1 j hj i hi⟩
    have h2 : (v.1 + d, v.2 + c) ∈ ({v} : Set ((ℝ × ℝ) × ℝ)) := by
      rw [← h]
      refine Set.mem_iInter₂.2 fun i hi => ?_
      simp only [Set.mem_ofPred_eq]
      rw [PolygonFamily.f_add, hc i hi, hv i hi]
    exact hd (by simpa using congrArg Prod.fst (Set.mem_singleton_iff.1 h2))
  · intro h
    refine Set.Subset.antisymm (fun u hu => ?_) ?_
    · have h1 : ∀ i ∈ T, (triangleFamily p hp).slope i (u.1 - v.1) = u.2 - v.2 := by
        intro i hi
        have h2 := (triangleFamily p hp).f_add i v.1 (u.1 - v.1)
        rw [add_sub_cancel, ← hv i hi, ← show u.2 = _ from Set.mem_iInter₂.1 hu i hi] at h2
        linarith
      have h3 : u.1 = v.1 := by
        by_contra h3
        obtain ⟨i, hi, j, hj, hij⟩ := h _ (sub_ne_zero.2 h3)
        exact hij ((h1 i hi).trans (h1 j hj).symm)
      obtain ⟨i, hi, -⟩ := h (1, 0) (by simp)
      refine Prod.ext h3 ?_
      have h4 := h1 i hi
      rw [h3, sub_self, map_zero] at h4
      linarith
    · rintro _ rfl
      exact Set.mem_iInter₂.2 hv

/-- A wall of a projected triangle is the line through two corners. -/
theorem mem_affineSpan_of_wall_eq_zero {i : ι} {k : Fin 3} {x : ℝ × ℝ}
    (h : (triangleFamily p hp).wall i k x = 0) :
    ∃ l m, l ≠ m ∧ x ∈ affineSpan ℝ {(p i l).1, (p i m).1} := by
  set b := cornerBasis p hp i with hb
  have h0 : b.coord k x = 0 := h
  refine ⟨k + 1, k + 2, by simp, ?_⟩
  have h1 := b.linear_combination_coord_eq_self x
  have h2 := b.sum_coord_apply_eq_one x
  have h3 : ∀ {M : Type} [AddCommMonoid M] (g : Fin 3 → M),
      ∑ j, g j = g k + g (k + 1) + g (k + 2) := by
    intro M _ g
    rw [Fin.sum_univ_three]
    fin_cases k
    · rfl
    · change g 0 + g 1 + g 2 = g 1 + g 2 + g 0
      abel
    · change g 0 + g 1 + g 2 = g 2 + g 0 + g 1
      abel
  rw [h3, h0, zero_smul, zero_add] at h1
  rw [h3, h0, zero_add] at h2
  have h4 : x = AffineMap.lineMap (p i (k + 1)).1 (p i (k + 2)).1 (b.coord (k + 2) x) := by
    rw [AffineMap.lineMap_apply_module, ← eq_sub_of_add_eq h2]
    exact h1.symm
  rw [h4]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The projection of an edge of a triangle lies on a wall. -/
theorem exists_wall_eq_zero_of_mem_segment {i : ι} {k l : Fin 3} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (p i k).1 (p i l).1) : ∃ m, (triangleFamily p hp).wall i m x = 0 := by
  obtain ⟨m, hmk, hml⟩ : ∃ m : Fin 3, m ≠ k ∧ m ≠ l := by
    fin_cases k <;> fin_cases l <;> decide
  refine ⟨m, ?_⟩
  obtain ⟨s, t, -, -, hst, rfl⟩ := hx
  change (cornerBasis p hp i).coord m _ = 0
  rw [Convex.combo_affine_apply hst, ← cornerBasis_apply p hp, ← cornerBasis_apply p hp,
    AffineBasis.coord_apply_ne _ hmk, AffineBasis.coord_apply_ne _ hml, smul_zero, smul_zero,
    add_zero]

/-- The lowest triangles of a subfamily above a point. -/
theorem lowest_triangleFamily_eq (S : Finset ι) (x : ℝ × ℝ) : (triangleFamily p hp).lowest S x =
    {i | i ∈ S ∧ ∃ z, (x, z) ∈ convexHull ℝ (Set.range (p i)) ∧
      ∀ j ∈ S, ∀ z', (x, z') ∈ convexHull ℝ (Set.range (p j)) → z ≤ z'} := by
  ext i
  simp only [convexHull_eq_triangleFamily p hp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hi, h1, h2⟩
    exact ⟨hi, (triangleFamily p hp).f i x, ⟨h1, rfl⟩, fun j hj z hz =>
      (h2 j hj hz.1).trans_eq (Eq.symm hz.2)⟩
  · rintro ⟨hi, y, ⟨h1, h3⟩, h2⟩
    exact ⟨hi, h1, fun j hj hxj => (Eq.symm h3).trans_le (h2 j hj _ ⟨hxj, rfl⟩)⟩

/-- The lowest triangles above a point are those whose regions in the minimization diagram contain
the point. -/
theorem lowest_triangleFamily [Fintype ι] (x : ℝ × ℝ) : (triangleFamily p hp).lowest univ x =
    {i | x ∈ minimizationRegion (fun i => convexHull ℝ (Set.range (p i))) i} := by
  rw [lowest_triangleFamily_eq]
  simp only [mem_univ, true_and, forall_const, minimizationRegion, Set.mem_ofPred_eq]

end TopComb.LowerEnvelopes
