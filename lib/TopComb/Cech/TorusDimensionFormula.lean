module

public import TopComb.Cech.TorusDimensionPieces

/-!
# Borel's formula for a torus with a nonempty fixed sphere

The relative orbit pair for a circle with the same fixed points as the torus
has cohomology concentrated in one parity. The torus preserves its total rank
upon passage to fixed points. Splitting those fixed points into the finitely
many pieces outside the stationary set gives the dimension formula.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open Set MulAction BorelFormula
open scoped QuotientAction Classical Pointwise

universe u

variable {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]
  (c : Fin k → ℤ)

/-- The relative subset in a piece is precisely the image of the circle
fixed points on that subgroup fixed space. -/
theorem preimage_core (H : Subtorus k) :
    (fixedPointsOrbitHomeomorph c H.val) ⁻¹' (Subtype.val ⁻¹' core c X) =
      core c (fixedPoints H.val X) := by
  ext ξ
  obtain ⟨y, rfl⟩ : ∃ y, orbitMk (torusCircle c).range (fixedPoints H.val X) y = ξ :=
    ⟨ξ.out, Quotient.out_eq ξ⟩
  rw [mem_preimage, mem_preimage, coe_fixedPointsOrbitHomeomorph, fixedPointsOrbitMap_orbitMk]
  unfold core
  rw [orbit_image_iff, orbit_image_iff]
  exact ⟨fun h t => Subtype.ext (h t), fun h t => congrArg Subtype.val (h t)⟩

variable [ParacompactSpace X]
  (hc : fixedPoints (torusCircle c).range (moving k X) = ∅)

include hc in
/-- The relative cohomology ranks of the fixed part of the quotient are
the sums of the ranks on the orbit pairs of the individual fixed subspaces. -/
theorem fixed_orbit_rank (s : Finset (Subtorus k)) (hs : ∀ H, H ∈ s ↔ Active k X H) (i : ℕ) :
    pieceRank (Smith.fieldCoeff.{0,u} ℚ) (core c X)
        (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range X)) i =
      ∑ H ∈ s, orbitRank (torusCircle c).range (fixedPoints H.val X) i := by
  have : T2Space (orbitRel.Quotient (torusCircle c).range X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient (torusCircle c).range X) :=
    paracompactSpace_orbitRel_quotient
  rw [fixed_orbit_union c hc s hs,
    rank_union_finset (Smith.fieldCoeff.{0,u} ℚ) s (piece c X) (closed_core c)
      (fun H _ => isClosed_image_fixedPoints c H.val) (fun H _ J _ => piece_overlap c hc H J)]
  exact Finset.sum_congr rfl fun H _ => rankENat_congr
    (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0,u} ℚ) i
      (fixedPointsOrbitHomeomorph c H.val)
      (preimage_core c H)).toLinearEquiv

variable {n r : ℕ} (hX : TorusFinitistic k X)
  (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite)
  (hF : IsRatCohomologySphere (fixedPoints (Fin k → Circle) X) r)

include hc hF in
omit [T2Space X] [ContinuousSMul (Fin k → Circle) X] [ParacompactSpace X] in
/-- On every subgroup fixed space the chosen circle has the same fixed sphere. -/
theorem fixed_piece_sphere (H : Subtorus k) :
    IsRatCohomologySphere (fixedPoints (torusCircle c).range (fixedPoints H.val X)) r := by
  have e : fixedPoints (torusCircle c).range (fixedPoints H.val X) =
      (Subtype.val ⁻¹' fixedPoints (Fin k → Circle) X) := by
    ext x
    rw [← circle_fixed_eq c hc]
    exact ⟨fun h t => congrArg Subtype.val (h t), fun h t => Subtype.ext (h t)⟩
  have hsub : fixedPoints (Fin k → Circle) X ⊆ fixedPoints H.val X :=
    fun _ hx g => hx g
  rw [e]
  exact hF.of_homeomorph (preimageValHomeomorphOfSubset hsub).symm

include hX hfin hF in
/-- Choose the fixed sphere dimensions on all codimension-one subtori.
The inactive ones have precisely the stationary dimension. -/
theorem exists_dimensions (hS : IsRatCohomologySphere X n) :
    ∃ d : Subtorus k → ℕ, ∀ H, d H ≤ n ∧ IsRatCohomologySphere (fixedPoints H.val X) (d H) ∧
      (¬ Active k X H → d H = r) := by
  have h (H : Subtorus k) : ∃ j ≤ n, IsRatCohomologySphere (fixedPoints H.val X) j := by
    rcases fixedPoints_codimOneSubtori_isRatCohomologySphere hX hfin hS H.property with
      ⟨he, _⟩ | ⟨j, hj, hs, _⟩
    · obtain ⟨x, hx⟩ := nonempty_of_isRatCohomologySphere hF
      exact (he.false ⟨x, fun g => hx g⟩).elim
    exact ⟨j, hj, hs⟩
  choose d hd hsp using h
  refine ⟨d, fun H => ⟨hd H, hsp H, fun hn => (hsp H).eq ?_⟩⟩
  rw [(not_active_iff H).mp hn]
  exact hF

include hc hfin hF in
/-- Relative orbit ranks for every codimension-one fixed sphere. -/
theorem orbit_ranks_piece (hB : Finitistic (orbitRel.Quotient (torusCircle c).range X))
    (H : Subtorus k) {j : ℕ} (hS : IsRatCohomologySphere (fixedPoints H.val X) j) :
    r ≤ j ∧ Even (j - r) ∧
      ∀ i, orbitRank (torusCircle c).range (fixedPoints H.val X) i = (profile j r i : ℕ∞) := by
  have : ParacompactSpace (fixedPoints H.val X) :=
    (isClosed_fixedPoints_subgroup H.val).isClosedEmbedding_subtypeVal.paracompactSpace
  refine circle_range (G := Fin k → Circle) (torusCircle c)
    (continuous_torusCircle c) ?_ ?_ hS (fixed_piece_sphere c hc hF H)
  · refine hfin.subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨x.val, Subgroup.ext fun t => ?_⟩
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact (hB.subtype_of_isClosed (isClosed_image_fixedPoints c H.val)).of_homeomorph
    (fixedPointsOrbitHomeomorph c H.val).symm

include hc hX hfin in
/-- Since the relative orbit cohomology is supported in a single parity,
its total rank agrees with that of its torus fixed part. -/
theorem total_rank {a b : ℕ}
    (hr : ∀ i, orbitRank (torusCircle c).range X i = (profile a b i : ℕ∞)) :
    ∑' i, pieceRank (Smith.fieldCoeff.{0,u} ℚ) (core c X)
        (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range X)) i =
      ∑' i, orbitRank (torusCircle c).range X i := by
  have : T2Space (orbitRel.Quotient (torusCircle c).range X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient (torusCircle c).range X) :=
    paracompactSpace_orbitRel_quotient
  have hA (g : Fin k → Circle) : g • core c X ⊆ core c X := by
    rintro _ ⟨x, hx, rfl⟩
    change g • x ∈ core c X
    rwa [stationary_core c hc hx g]
  have hv (i : ℕ) (hi : i % 2 = b % 2) : Subsingleton
      (cohomology PUnit.{1} (orbitRel.Quotient (torusCircle c).range X) (core c X)
        (Smith.fieldCoeff.{0,u} ℚ) i) := by
    apply Smith.subsingleton_of_rankENat_eq_zero (k := ℚ)
    change orbitRank _ X _ = _
    rw [hr, profile, ite_eq_right (fun h => h.2.2 hi), Nat.cast_zero]
  rcases Nat.even_or_odd b with he | ho
  · exact (torus_fixed_even (torusFinitistic_quotient c hX)
      (finite_range_stabilizer_quotient _ hfin) (Smith.fieldCoeff.{0,u} ℚ) (closed_core c) hA
        (fun i hi => hv i ((Nat.even_iff.mp hi).trans (Nat.even_iff.mp he).symm))).2
  exact (torus_fixed_odd (torusFinitistic_quotient c hX)
    (finite_range_stabilizer_quotient _ hfin) (Smith.fieldCoeff.{0,u} ℚ) (closed_core c) hA
      (fun i hi => hv i ((Nat.odd_iff.mp hi).trans (Nat.odd_iff.mp ho).symm))).2

include hX hfin hF in
/-- **Borel's formula** with nonempty stationary sphere. Only the finitely
many fixed spheres of strictly greater dimension contribute. -/
theorem formula (hS : IsRatCohomologySphere X n) :
    r ≤ n ∧ Even (n - r) ∧ ∃ (d : Subtorus k → ℕ) (s : Finset (Subtorus k)),
      (∀ H, r ≤ d H ∧ d H ≤ n ∧ Even (d H - r) ∧
        IsRatCohomologySphere (fixedPoints H.val X) (d H)) ∧
      (∀ H, H ∈ s ↔ r < d H) ∧ n - r = ∑ H ∈ s, (d H - r) := by
  obtain ⟨c, hc⟩ := exists_circle hfin
  let s := (finite_active hfin).toFinset
  have hs (H : Subtorus k) : H ∈ s ↔ Active k X H := (finite_active hfin).mem_toFinset
  have hB := hX _ (isCompact_range_torusCircle c).isClosed (isConnected_range_torusCircle c)
  obtain ⟨hr, he, hO⟩ := circle_range (torusCircle c) (continuous_torusCircle c) hfin hB hS
    (by rw [circle_fixed_eq c hc]; exact hF :
      IsRatCohomologySphere (fixedPoints (torusCircle c).range X) r)
  obtain ⟨d, hd⟩ := exists_dimensions hX hfin hF hS
  have hP (H : Subtorus k) := orbit_ranks_piece c hc hfin hF hB H (hd H).2.1
  refine ⟨hr, he, d, s.filter (fun H => r < d H),
    fun H => ⟨(hP H).1, (hd H).1, (hP H).2.1, (hd H).2.1⟩, ?_, ?_⟩
  · intro H
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp fun h => (hs H).mpr ?_
    exact by_contra fun hn => h.ne ((hd H).2.2 hn).symm
  have ht := total_rank c hc hX hfin hO
  have hdeg (i : ℕ) :
      pieceRank (Smith.fieldCoeff.{0,u} ℚ) (core c X)
        (fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range X)) i =
          ((∑ H ∈ s, profile (d H) r i : ℕ) : ℕ∞) := by
    rw [fixed_orbit_rank c hc s hs i, Nat.cast_sum]
    exact Finset.sum_congr rfl fun H _ => (hP H).2.2 i
  rw [tsum_congr hdeg, tsum_congr hO, tsum_natCast_eq_sum_range (N := n)
    (fun i hi => Finset.sum_eq_zero fun H _ => profile_vanish ((hd H).1.trans hi)),
    tsum_natCast_eq_sum_range (N := n) (fun _ hi => profile_vanish hi)] at ht
  have h := Nat.cast_injective ht
  rw [Finset.sum_comm, sum_profile n r n le_rfl] at h
  have hdv (a : ℕ) (ha : Even a) : 2 * (a / 2) = a := by
    obtain ⟨t, ht⟩ := ha
    omega
  rw [Finset.sum_filter_of_ne (fun H _ hne => by omega)]
  calc n - r = 2 * ((n - r) / 2) := (hdv _ he).symm
       _ = ∑ H ∈ s, (d H - r) := by
        rw [← h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun H _ => by
          rw [sum_profile _ _ _ (hd H).1, hdv _ (hP H).2.1]

end TopComb.Cech.TorusDimension
