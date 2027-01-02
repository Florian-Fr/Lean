module

public import TauCeti.Analysis.Convex.Topology
public import TauCeti.Topology.FilledHull
public import TopComb.Planar.CrossingIndex

/-!
# The crossing index of a simple polygon

In linear coordinates of the plane, the crossing index of a point `z` with respect to a simple
polygon is `0` if `z` is outside of the polygon, and it is a constant `c = ±1` if `z` is inside. The
region of the polygon is the filled hull of the polygonal curve, that is, the curve with the bounded
component of its complement. The constant depends on the orientations of the polygon and of the
coordinates.

## Main results

* `TopComb.Planar.IsSimplePolygon.map`: linear images of simple polygons.
* `TopComb.Planar.IsSimplePolygon.exists_abs_crossingIndex_sub`: the crossing index changes by `±1`
  at an edge.
* `TopComb.Planar.IsSimplePolygon.exists_crossingIndex_eq`: the crossing index of a simple polygon.
-/

@[expose] public section

open Set Filter Topology TauCeti

namespace TopComb.Planar

section Map

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} [NeZero n]

theorem edge_map (L : E ≃L[ℝ] F) (p : Fin n → E) (i : Fin n) :
    edge (fun j => L (p j)) i = L '' edge p i :=
  (image_segment ℝ (L : E →ₗ[ℝ] F).toAffineMap (p i) (p (i + 1))).symm

theorem polygon_map (L : E ≃L[ℝ] F) (p : Fin n → E) :
    polygon (fun j => L (p j)) = L '' polygon p := by
  rw [polygon, polygon, image_iUnion]
  exact iUnion_congr (edge_map L p)

/-- The image of a simple polygon under a linear isomorphism is a simple polygon. -/
theorem IsSimplePolygon.map {p : Fin n → E} (hp : IsSimplePolygon p) (L : E ≃L[ℝ] F) :
    IsSimplePolygon fun j => L (p j) where
  three_le := hp.three_le
  injective := L.injective.comp hp.injective
  inter_subset i j hij := by
    rw [edge_map, edge_map, ← image_inter L.injective]
    refine (image_mono (hp.inter_subset i j hij)).trans ?_
    rw [image_inter L.injective, image_pair, image_pair]

end Map

/-- At an edge that is not horizontal the crossing index of a simple polygon changes by `±1`. -/
theorem IsSimplePolygon.exists_abs_crossingIndex_sub {n : ℕ} [NeZero n] {q : Fin n → ℝ × ℝ}
    (hq : IsSimplePolygon q) {i : Fin n} (hi : (q i).2 ≠ (q (i + 1)).2) :
    ∃ z ∉ polygon q, ∃ w ∉ polygon q, |crossingIndex q z - crossingIndex q w| = 1 := by
  -- a height that is not the height of a vertex
  obtain ⟨y, hy, hyq⟩ := (Ioo_infinite (min_lt_max.2 hi)).exists_notMem_finite
    (finite_range fun j => (q j).2)
  have hy' (j : Fin n) : (q j).2 ≠ y := fun h => hyq ⟨j, h⟩
  set x₀ := lineAt (q i) (q (i + 1)) y with hx₀
  have hmem : (x₀, y) ∈ edge q i :=
    lineAt_mem_segment hi (Ioo_subset_Icc_self.trans Icc_min_max.le hy)
  have honly {m : Fin n} (hm : m ≠ i) : (x₀, y) ∉ edge q m := fun h => hm
    (hq.eq_of_mem_edge hmem (fun h => hy' i (congrArg Prod.snd h).symm)
      (fun h => hy' (i + 1) (congrArg Prod.snd h).symm) h)
  have hsign : |crossingSign (q i) (q (i + 1)) y| = 1 := by
    rw [crossingSign]
    rcases lt_or_gt_of_ne hi with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hy
      rw [ite_eq_left hy.2, ite_eq_right hy.1.not_gt]
      simp
    · rw [min_eq_right h.le, max_eq_left h.le] at hy
      rw [ite_eq_right hy.1.not_gt, ite_eq_left hy.2]
      simp
  have hcont : Tendsto (fun x : ℝ => (x, y)) (𝓝 x₀) (𝓝 (x₀, y)) := by
    exact (Continuous.prodMk_left y).tendsto x₀
  -- near the point nothing changes for the other edges
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ m, m ≠ i → (x, y) ∉ edge q m ∧
      crossing (q m) (q (m + 1)) (x, y) = crossing (q m) (q (m + 1)) (x₀, y) := by
    refine eventually_all.2 fun m => ?_
    by_cases hm : m = i
    · exact .of_forall fun x h => absurd hm h
    have h2 : ∀ᶠ x in 𝓝 x₀, (x, y) ∉ edge q m :=
      hcont.eventually ((TauCeti.isCompact_segment ℝ (q m)
        (q (m + 1))).isClosed.isOpen_compl.mem_nhds (honly hm))
    by_cases h3 : crossingSign (q m) (q (m + 1)) y = 0
    · filter_upwards [h2] with x hx _
      exact ⟨hx, by rw [crossing, crossing, h3, zero_mul, zero_mul]⟩
    · obtain ⟨hab, hym⟩ := mem_uIcc_of_crossingSign_ne_zero h3
      have h4 : x₀ ≠ lineAt (q m) (q (m + 1)) y := fun h =>
        honly hm (h ▸ lineAt_mem_segment hab hym)
      have h5 : ∀ᶠ x in 𝓝 x₀, (x < lineAt (q m) (q (m + 1)) y ↔
          x₀ < lineAt (q m) (q (m + 1)) y) := by
        rcases lt_or_gt_of_ne h4 with h | h
        · filter_upwards [eventually_lt_nhds h] with x hx
          exact iff_of_true hx h
        · filter_upwards [eventually_gt_nhds h] with x hx
          exact iff_of_false hx.not_gt h.not_gt
      filter_upwards [h2, h5] with x hx hx' _
      refine ⟨hx, ?_⟩
      simp only [crossing, hx']
  have hout {x : ℝ} (hx : x ≠ x₀) (h : ∀ m, m ≠ i → (x, y) ∉ edge q m ∧
      crossing (q m) (q (m + 1)) (x, y) = crossing (q m) (q (m + 1)) (x₀, y)) :
      (x, y) ∉ polygon q := by
    rw [mem_polygon]
    rintro ⟨m, hm⟩
    by_cases hmi : m = i
    · subst hmi
      exact hx (eq_lineAt_of_mem_segment hi hm)
    · exact (h m hmi).1 hm
  obtain ⟨x₁, h2, hx₁⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Iio x₀))).exists
  obtain ⟨x₂, h3, hx₂⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi x₀))).exists
  refine ⟨(x₁, y), hout (ne_of_lt hx₁) h2, (x₂, y), hout (ne_of_gt hx₂) h3, ?_⟩
  rw [crossingIndex, crossingIndex, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [crossing, crossing, ite_eq_left (show x₁ < lineAt _ _ y from hx₁),
      ite_eq_right (show ¬ x₂ < lineAt _ _ y from (not_lt.2 (le_of_lt hx₂))), mul_one, mul_zero,
      sub_zero, hsign]
  · intro m _ hm
    rw [(h2 m hm).2, (h3 m hm).2, sub_self]
  · exact fun h => absurd (Finset.mem_univ i) h

variable {n : ℕ} [NeZero n] {p : Fin n → EuclideanSpace ℝ (Fin 2)}

/-- A vertical line in linear coordinates is connected and unbounded. -/
theorem isPreconnected_verticalLine (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) (x : ℝ) :
    IsPreconnected {w | (L w).1 = x} ∧ ¬ Bornology.IsBounded {w | (L w).1 = x} := by
  constructor
  · have h : {w | (L w).1 = x} = ((LinearMap.fst ℝ ℝ ℝ).comp
        (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)) ⁻¹' {x} := rfl
    rw [h]
    exact ((convex_singleton x).linear_preimage _).isPreconnected
  · intro h
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1
      ((L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).lipschitzWith.isBounded_image h)
    have h1 := hM (x, M + 1) ⟨L.symm (x, M + 1), by simp, by simp⟩
    have h2 := (norm_snd_le (x, M + 1)).trans h1
    rw [Real.norm_eq_abs, abs_le] at h2
    linarith [h2.2]

/-- **The crossing index of a simple polygon** in linear coordinates is zero outside of the polygon
and a constant `c = ±1` inside. -/
theorem IsSimplePolygon.exists_crossingIndex_eq (hp : IsSimplePolygon p)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) : ∃ c : ℤ, |c| = 1 ∧ ∀ z ∉ polygon p,
      (z ∈ filledHull (polygon p) → crossingIndex (fun i => L (p i)) (L z) = c) ∧
        (z ∉ filledHull (polygon p) → crossingIndex (fun i => L (p i)) (L z) = 0) := by
  obtain ⟨A, B, ⟨-, hcomp, -, -⟩, hA, hB⟩ := hp.jordan
  have hC {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ polygon p) :
      connectedComponentIn (polygon p)ᶜ z = A ∨ connectedComponentIn (polygon p)ᶜ z = B := by
    have h1 : connectedComponentIn (polygon p)ᶜ z ∈
        PaperLib.GraphMinor.Surface.componentsIn (univ \ polygon p) := by
      rw [← compl_eq_univ_sdiff]
      exact ⟨z, hz, rfl⟩
    rwa [hcomp] at h1
  have hmap {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ⊆ (polygon p)ᶜ) :
      Disjoint (L '' S) (polygon fun i => L (p i)) := by
    rw [polygon_map, disjoint_image_iff L.injective]
    exact disjoint_compl_left.mono_left hS
  have hconst {z w : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ polygon p) (hw : w ∉ polygon p)
      (h : connectedComponentIn (polygon p)ᶜ z = connectedComponentIn (polygon p)ᶜ w) :
      crossingIndex (fun i => L (p i)) (L z) = crossingIndex (fun i => L (p i)) (L w) :=
    crossingIndex_eq_of_isPreconnected
      (isPreconnected_connectedComponentIn.image L L.continuous.continuousOn)
      (hmap (connectedComponentIn_subset _ _)) ⟨z, mem_connectedComponentIn hz, rfl⟩
      ⟨w, h ▸ mem_connectedComponentIn hw, rfl⟩
  have hzero {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ polygon p)
      (h : z ∉ filledHull (polygon p)) :
      crossingIndex (fun i => L (p i)) (L z) = 0 := by
    refine crossingIndex_eq_zero
      (isPreconnected_connectedComponentIn.image L L.continuous.continuousOn)
      (hmap (connectedComponentIn_subset _ _)) (fun hb => h (mem_filledHull_iff.2 ?_))
      ⟨z, mem_connectedComponentIn hz, rfl⟩
    have h1 := (L.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).lipschitzWith.isBounded_image hb
    rw [← image_comp] at h1
    simpa using h1
  -- there is an edge that is not horizontal
  obtain ⟨i, hi⟩ : ∃ i, (L (p i)).2 ≠ (L (p (i + 1))).2 := by
    by_contra! hcon
    have hnat (k : ℕ) : (L (p (Fin.ofNat n k))).2 = (L (p 0)).2 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
          ext
          simp [Fin.val_add]
        rw [h, ← hcon, ih]
    have hall (j : Fin n) : (L (p j)).2 = (L (p 0)).2 := by
      have := hnat j
      rwa [Fin.ofNat_val_eq_self] at this
    have hline : polygon p ⊆ {w | (L w).2 = (L (p 0)).2} := by
      intro w hw
      obtain ⟨j, hj⟩ := mem_polygon.1 hw
      have h1 : Convex ℝ {w | (L w).2 = (L (p 0)).2} := by
        have h : {w | (L w).2 = (L (p 0)).2} = ((LinearMap.snd ℝ ℝ ℝ).comp
          (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)) ⁻¹' {(L (p 0)).2} := rfl
        rw [h]
        exact (convex_singleton _).linear_preimage _
      exact h1.segment_subset (hall j) (hall (j + 1)) hj
    have hAmem : A ∈ PaperLib.GraphMinor.Surface.componentsIn (univ \ polygon p) := by
      rw [hcomp]
      exact Or.inl rfl
    obtain ⟨z, hz, rfl⟩ := hAmem
    by_cases h3 : (L z).2 = (L (p 0)).2
    · obtain ⟨h1, h2⟩ := isPreconnected_verticalLine L (L z).1
      refine h2 (hA.subset (h1.subset_connectedComponentIn rfl fun w hw =>
        ⟨mem_univ _, fun hwp => hz.2 ?_⟩))
      have h4 : w = z := L.injective (Prod.ext hw ((hline hwp).trans h3.symm))
      exact h4 ▸ hwp
    · obtain ⟨h1, h2⟩ := isPreconnected_verticalLine (L.trans (.prodComm ℝ ℝ ℝ)) (L z).2
      refine h2 (hA.subset (h1.subset_connectedComponentIn rfl fun w hw =>
        ⟨mem_univ _, fun hwp => h3 ?_⟩))
      exact (show (L w).2 = (L z).2 from hw).symm.trans (hline hwp)
  obtain ⟨z, hz, w, hw, hzw⟩ := (hp.map L).exists_abs_crossingIndex_sub hi
  obtain ⟨z, rfl⟩ := L.surjective z
  obtain ⟨w, rfl⟩ := L.surjective w
  rw [polygon_map, L.injective.mem_set_image] at hz hw
  have hsame {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ polygon p) (hy : y ∉ polygon p)
      (hx' : x ∈ filledHull (polygon p)) (hy' : y ∈ filledHull (polygon p)) :
      crossingIndex (fun i => L (p i)) (L x) = crossingIndex (fun i => L (p i)) (L y) :=
    hconst hx hy (((hC hx).resolve_right fun h => hB (h ▸ mem_filledHull_iff.1 hx')).trans
      ((hC hy).resolve_right fun h => hB (h ▸ mem_filledHull_iff.1 hy')).symm)
  by_cases hz' : z ∈ filledHull (polygon p)
  · by_cases hw' : w ∈ filledHull (polygon p)
    · rw [hsame hz hw hz' hw', sub_self, abs_zero] at hzw
      exact absurd hzw zero_ne_one
    · rw [hzero hw hw', sub_zero] at hzw
      exact ⟨_, hzw, fun x hx => ⟨fun h => hsame hx hz h hz', hzero hx⟩⟩
  · rw [hzero hz hz', zero_sub, abs_neg] at hzw
    have hw' : w ∈ filledHull (polygon p) := by
      by_contra hw'
      rw [hzero hw hw', abs_zero] at hzw
      exact zero_ne_one hzw
    exact ⟨_, hzw, fun x hx => ⟨fun h => hsame hx hw h hw', hzero hx⟩⟩

end TopComb.Planar
