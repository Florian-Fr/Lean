module

public import TopComb.GeometryOfNumbers.CongruenceLattices
public import TopComb.GeometryOfNumbers.LatticeConstant
public import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-!
# The theorem of Minkowski and Hlawka

Let `C` be a compact set in a real vector space of dimension `d`.

## Main results

* `GeometryOfNumbers.exists_lattice_of_isCompact`: for `d ≥ 2` and `c > vol(C)` there is a lattice
  of determinant at most `c` without a nonzero point in `C`.
* `GeometryOfNumbers.exists_lattice_of_starConvex`: if `C` is star-shaped about the origin and
  `d ≥ 1`, there is such a lattice of determinant exactly `c`, for every `c > vol(C)`.
* `GeometryOfNumbers.exists_lattice_of_starConvex_zeta`: for `d ≥ 2` it suffices that
  `ζ(d) c > vol(C)`, and that `2 ζ(d) c > vol(C)` if moreover `C = -C`.
* `GeometryOfNumbers.latticeConstant_le_measureReal`,
  `GeometryOfNumbers.zeta_mul_latticeConstant_le_measureReal`,
  `GeometryOfNumbers.two_mul_zeta_mul_latticeConstant_le_measureReal`: the bounds `Δ(C) ≤ vol(C)`,
  `ζ(d) Δ(C) ≤ vol(C)` and `2 ζ(d) Δ(C) ≤ vol(C)` for the lattice constant.

The proof takes the average of the number of points over lattices that are given by congruences
modulo a prime number. For star-shaped sets it suffices to count the points that come from primitive
integer vectors, which are fewer by the factor `ζ(d)`. If `C = -C`, these points come in pairs.

## References

* E. Hlawka, *Zur Geometrie der Zahlen*, Math. Z. 49 (1943), 285–312.
* C. A. Rogers, *Packing and covering*, Cambridge University Press, 1964.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 2.2.
-/

noncomputable section

open Filter Metric Module MeasureTheory Set Bornology
open scoped Topology Pointwise

namespace TopComb.GeometryOfNumbers

section Outer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A compact set lies in a bounded measurable set of nearly the same volume whose boundary has
measure zero. -/
theorem exists_superset_frontier_null {C : Set E} (hC : IsCompact C) {v : ℝ} (hv : μ.real C < v) :
    ∃ U, C ⊆ U ∧ IsBounded U ∧ MeasurableSet U ∧ μ (frontier U) = 0 ∧ μ.real U < v := by
  have hv0 : 0 ≤ v := measureReal_nonneg.trans hv.le
  have hv' : μ C < ENNReal.ofReal v := by
    rw [← ofReal_measureReal hC.measure_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).2 hv
  obtain ⟨O, hCO, hO, hOv⟩ := C.exists_isOpen_lt_of_lt _ hv'
  obtain ⟨U, h1, h2, h3, h4, h5⟩ : ∃ U, C ⊆ U ∧ U ⊆ O ∧ IsBounded U ∧ MeasurableSet U ∧
      μ (frontier U) = 0 := by
    refine hC.induction_on (p := fun s => ∃ U, s ⊆ U ∧ U ⊆ O ∧ IsBounded U ∧ MeasurableSet U ∧
      μ (frontier U) = 0) ⟨∅, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨U, h1, h2⟩
      exact ⟨U, hst.trans h1, h2⟩
    · rintro s t ⟨U, h1, h2, h3, h4, h5⟩ ⟨V, g1, g2, g3, g4, g5⟩
      refine ⟨U ∪ V, union_subset_union h1 g1, union_subset h2 g2, h3.union g3, h4.union g4, ?_⟩
      refine measure_mono_null ((frontier_union_subset U V).trans
        (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null h5 g5)
    · intro x hx
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x (hCO hx)
      refine ⟨closedBall x (r / 2), mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds x (by positivity)), closedBall x (r / 2), Subset.rfl,
        (closedBall_subset_ball (by linarith)).trans hrO, isBounded_closedBall,
        isClosed_closedBall.measurableSet, (convex_closedBall x _).addHaar_frontier μ⟩
  refine ⟨U, h1, h3, h4, h5, ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_lt_of_lt_ofReal ((measure_mono h2).trans_lt hOv)

end Outer

section Coordinates

variable {d : ℕ} {C : Set (Fin d → ℝ)}

/-- The theorem for arbitrary compact sets, in coordinates. -/
private theorem exists_lattice_pi (hd : 2 ≤ d) (hC : IsCompact C) {c : ℝ}
    (hc : volume.real C < c) :
    ∃ Λ : Submodule ℤ (Fin d → ℝ), (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ ≤ c ∧ ∀ x ∈ Λ, x ∈ C → x = 0 := by
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨U, hCU, hUb, hUm, hUf, hUv⟩ := exists_superset_frontier_null volume hC hc
  have h1 := tendsto_ncard_ne_zero_div_pow hUb hUm hUf
  rw [Fintype.card_fin] at h1
  obtain ⟨p, hp, a, n, ha, hn, hle, -, hlt⟩ := exists_congruenceLattice_ncard_lt hd
    (P := {z | z ≠ 0}) (by simp) hUb h1 (measureReal_nonneg.trans_lt hc) (m := 1)
    (by simpa using hUv)
  obtain ⟨hΛ, hcov⟩ := scaledLattice_covolume ha hn
  refine ⟨scaledLattice a n, hΛ, hcov.trans_le hle, fun x hx hxC => ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_scaledLattice.1 hx
  by_contra h0
  have hfin : {z : Fin d → ℤ | (z ∈ {z | z ≠ 0} ∧ z ∈ dilatePoints U n) ∧
      z ∈ congruenceLattice p a}.Finite :=
    (finite_dilatePoints hUb hn).subset fun z hz => hz.1.2
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 (by ext; simp)
  have h2 := (ncard_pos hfin).2 ⟨z, ⟨hz0, hCU hxC⟩, hz⟩
  have h3 : ({z : Fin d → ℤ | (z ∈ {z | z ≠ 0} ∧ z ∈ dilatePoints U n) ∧
      z ∈ congruenceLattice p a}.ncard) < 1 := by exact_mod_cast hlt
  omega

/-- The theorem for star-shaped sets, in coordinates. -/
private theorem exists_lattice_pi_zeta (hd : 2 ≤ d) (hC : IsCompact C) (hs : StarConvex ℝ 0 C)
    {c : ℝ} (hc : volume.real C < (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d) * c ∨ (∀ x ∈ C, -x ∈ C) ∧
      volume.real C < 2 * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d) * c) :
    ∃ Λ : Submodule ℤ (Fin d → ℝ), (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ ≤ c ∧ ∀ x ∈ Λ, x ∈ C → x = 0 := by
  set ζ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ d with hζdef
  have hζ : 0 < ζ := one_pos.trans_le (one_le_tsum hd)
  obtain ⟨m, hm0, hm, hms⟩ : ∃ m : ℕ, 0 < m ∧ volume.real C < m * ζ * c ∧
      (m = 1 ∨ m = 2 ∧ ∀ x ∈ C, -x ∈ C) := by
    rcases hc with h | ⟨h1, h2⟩
    · exact ⟨1, one_pos, by simpa using h, Or.inl rfl⟩
    · exact ⟨2, two_pos, by simpa using h2, Or.inr ⟨rfl, h1⟩⟩
  have hc0 : 0 < c := by
    have h := measureReal_nonneg.trans_lt hm
    exact pos_of_mul_pos_right h (by positivity)
  obtain ⟨U, hCU, hUb, hUm, hUf, hUv⟩ := exists_superset_frontier_null volume hC hm
  have h1 := tendsto_ncard_primitive_div_pow (by simpa using hd) hUb hUm hUf
  rw [Fintype.card_fin, ← hζdef] at h1
  obtain ⟨p, hp, a, n, ha, hn, hle, hred, hlt⟩ := exists_congruenceLattice_ncard_lt hd
    (P := {z | vecGcd z = 1}) (by
      change ¬ vecGcd (0 : Fin d → ℤ) = 1
      rw [vecGcd_eq_zero_iff.2 rfl]
      exact zero_ne_one) hUb h1 hc0 (m := m) (by
        rw [div_lt_iff₀ hζ]
        linarith)
  obtain ⟨hΛ, hcov⟩ := scaledLattice_covolume ha hn
  have hfin : {z : Fin d → ℤ | (z ∈ {z | vecGcd z = 1} ∧ z ∈ dilatePoints U n) ∧
      z ∈ congruenceLattice p a}.Finite :=
    (finite_dilatePoints hUb hn).subset fun z hz => hz.1.2
  -- no primitive vector of the lattice comes from a point of `C`
  have hprim : ∀ w : Fin d → ℤ, vecGcd w = 1 → w ∈ congruenceLattice p a →
      (n : ℝ)⁻¹ • (fun i => (w i : ℝ)) ∉ C := by
    intro w hw hwa hwC
    have hlt' : ({z : Fin d → ℤ | (z ∈ {z | vecGcd z = 1} ∧ z ∈ dilatePoints U n) ∧
      z ∈ congruenceLattice p a}.ncard) < m := by exact_mod_cast hlt
    rcases hms with rfl | ⟨rfl, hsym⟩
    · have h2 := (ncard_pos hfin).2 ⟨w, ⟨hw, hCU hwC⟩, hwa⟩
      omega
    · have hneg : w ≠ -w := by
        intro h
        have h0 : w = 0 := by
          ext i
          have := congrFun h i
          simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
          omega
        rw [h0, vecGcd_eq_zero_iff.2 rfl] at hw
        exact zero_ne_one hw
      have hsub : ({w, -w} : Set (Fin d → ℤ)) ⊆ {z : Fin d → ℤ | (z ∈ {z | vecGcd z = 1} ∧
          z ∈ dilatePoints U n) ∧ z ∈ congruenceLattice p a} := by
        rintro z (rfl | rfl)
        · exact ⟨⟨hw, hCU hwC⟩, hwa⟩
        · refine ⟨⟨by simpa [vecGcd] using hw, hCU ?_⟩, neg_mem hwa⟩
          have h := hsym _ hwC
          rw [← smul_neg] at h
          convert h using 2
          ext i
          simp
      have h2 := ncard_le_ncard hsub hfin
      rw [ncard_pair hneg] at h2
      omega
  refine ⟨scaledLattice a n, hΛ, hcov.trans_le hle, fun x hx hxC => ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_scaledLattice.1 hx
  by_contra h0
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0 (by ext; simp)
  obtain ⟨w, hw, hzw⟩ := exists_eq_vecGcd_smul hz0
  set g := vecGcd z with hg
  have hg0 : g ≠ 0 := fun h => hz0 (vecGcd_eq_zero_iff.1 h)
  have hpg : ¬ p ∣ g := fun h =>
    hred z (hCU hxC) hz0 ((reduction_eq_zero_iff p).2 h)
  have hgp : (g : ZMod p) ≠ 0 := fun h => hpg ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hwa : w ∈ congruenceLattice p a := by
    obtain ⟨t, ht⟩ := mem_congruenceLattice.1 hz
    refine mem_congruenceLattice.2 ⟨(g : ZMod p)⁻¹ * t, ?_⟩
    rw [mul_smul, ht, hzw]
    ext i
    simp [inv_mul_cancel_left₀ hgp]
  refine hprim w hw hwa ?_
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg0
  have h2 := hs.smul_mem hxC (t := (g : ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ hg1)
  convert h2 using 1
  rw [hzw]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  field_simp

end Coordinates

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {C : Set E}

/-- Coordinates in which the measure is a multiple of the Lebesgue measure. The preimage of a
lattice is a lattice, and the determinants have the same factor as the volumes. -/
private theorem exists_coordinates :
    ∃ (e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ)) (κ : ℝ), 0 < κ ∧
      (∀ s : Set E, μ.real s = κ * volume.real (e '' s)) ∧
      ∀ Λ : Submodule ℤ (Fin (finrank ℝ E) → ℝ), (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) →
        (∃ _ : DiscreteTopology (ZLattice.comap ℝ Λ e.toLinearMap),
          IsZLattice ℝ (ZLattice.comap ℝ Λ e.toLinearMap)) ∧
        ZLattice.covolume (ZLattice.comap ℝ Λ e.toLinearMap) μ = κ * ZLattice.covolume Λ := by
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := (finBasis ℝ E).equivFunL
  have hH : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  set k := (μ.map e).addHaarScalarFactor volume
  have hk : μ.map e = k • (volume : Measure (Fin (finrank ℝ E) → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hk0 : 0 < k := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hmap : ∀ s : Set (Fin (finrank ℝ E) → ℝ), (μ.map e).real s = k * volume.real s := fun s => by
    rw [hk, measureReal_nnreal_smul_apply]
  refine ⟨e, k, by exact_mod_cast hk0, fun s => ?_, fun Λ ⟨_, _⟩ => ⟨⟨inferInstance, inferInstance⟩,
    ?_⟩⟩
  · have h : μ.map e (e '' s) = μ (e ⁻¹' (e '' s)) :=
      e.toHomeomorph.toMeasurableEquiv.map_apply _
    rw [← hmap, measureReal_def, measureReal_def, h, e.injective.preimage_image]
  · rw [ZLattice.covolume_comap Λ (μ.map e) μ (e := e) ⟨e.continuous.measurable, rfl⟩]
    have hF := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ Λ) (μ.map e)
    have hF' := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ Λ)
      (volume : Measure (Fin (finrank ℝ E) → ℝ))
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ _ hF,
      ZLattice.covolume_eq_measure_fundamentalDomain Λ _ hF', hmap]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem starConvex_image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (hs : StarConvex ℝ 0 C) : StarConvex ℝ 0 (e '' C) := by
  have h := hs.linear_image (e : E →ₗ[ℝ] F)
  simpa using h

/-- **The theorem of Minkowski and Hlawka for compact sets.** Let `C` be a compact set in a space of
dimension at least `2`. For every `c > vol(C)` there is a lattice of determinant at most `c` that
has no nonzero point in `C`. -/
theorem exists_lattice_of_isCompact (hd : 2 ≤ finrank ℝ E) (hC : IsCompact C) {c : ℝ}
    (hc : μ.real C < c) :
    ∃ Λ : Submodule ℤ E, (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ μ ≤ c ∧ ∀ x ∈ Λ, x ∈ C → x = 0 := by
  obtain ⟨e, κ, hκ, hvol, hcov⟩ := exists_coordinates μ
  obtain ⟨Λ, hΛ, h1, h2⟩ := exists_lattice_pi hd (hC.image e.continuous) (c := c / κ) (by
    rw [lt_div_iff₀' hκ, ← hvol]
    exact hc)
  obtain ⟨h3, h4⟩ := hcov Λ hΛ
  refine ⟨_, h3, ?_, fun x hx hxC => ?_⟩
  · rw [h4]
    exact (le_div_iff₀' hκ).1 h1
  · exact e.map_eq_zero_iff.1 (h2 _ hx ⟨x, hxC, rfl⟩)

/-- If a lattice has no nonzero point in a set `C` that is star-shaped about the origin, then there
is such a lattice for every larger determinant. -/
theorem exists_covolume_eq_of_starConvex (hd : 1 ≤ finrank ℝ E) (hs : StarConvex ℝ 0 C)
    {Λ : Submodule ℤ E} (hΛ : ∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ)
    (h : ∀ x ∈ Λ, x ∈ C → x = 0) {c : ℝ} (hc : ZLattice.covolume Λ μ ≤ c) :
    ∃ Λ' : Submodule ℤ E, (∃ _ : DiscreteTopology Λ', IsZLattice ℝ Λ') ∧
      ZLattice.covolume Λ' μ = c ∧ ∀ x ∈ Λ', x ∈ C → x = 0 := by
  obtain ⟨_, _⟩ := hΛ
  have hpos := ZLattice.covolume_pos Λ μ
  have h1 : 1 ≤ c / ZLattice.covolume Λ μ := (one_le_div hpos).2 hc
  set t : ℝ := (c / ZLattice.covolume Λ μ) ^ ((finrank ℝ E : ℝ)⁻¹) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow h1 (by positivity)
  have ht0 : 0 < t := by linarith
  have htn : t ^ finrank ℝ E = c / ZLattice.covolume Λ μ :=
    Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have : NeZero t := ⟨ht0.ne'⟩
  refine ⟨t • Λ, ⟨inferInstance, inferInstance⟩, ?_, ?_⟩
  · rw [ZLattice.covolume_smul _ μ, abs_of_pos ht0, htn, div_mul_cancel₀ _ hpos.ne']
  · rintro x ⟨y, hy, hyx⟩ hxC
    have hyx' : t • y = x := hyx
    have h2 := hs.smul_mem hxC (t := t⁻¹) (by positivity) (inv_le_one_of_one_le₀ ht1)
    rw [← hyx', smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at h2
    rw [← hyx', h y hy h2, smul_zero]

/-- **The theorem of Minkowski and Hlawka with the factor `ζ(d)`.** Let `C` be a compact set in a
space of dimension `d ≥ 2` that is star-shaped about the origin. If `vol(C) < ζ(d) c`, or if
`C = -C` and `vol(C) < 2 ζ(d) c`, then there is a lattice of determinant `c` that has no nonzero
point in `C`. -/
theorem exists_lattice_of_starConvex_zeta (hd : 2 ≤ finrank ℝ E) (hC : IsCompact C)
    (hs : StarConvex ℝ 0 C) {c : ℝ}
    (hc : μ.real C < (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ finrank ℝ E) * c ∨ (∀ x ∈ C, -x ∈ C) ∧
      μ.real C < 2 * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ finrank ℝ E) * c) :
    ∃ Λ : Submodule ℤ E, (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ μ = c ∧ ∀ x ∈ Λ, x ∈ C → x = 0 := by
  obtain ⟨e, κ, hκ, hvol, hcov⟩ := exists_coordinates μ
  obtain ⟨Λ, hΛ, h1, h2⟩ := exists_lattice_pi_zeta hd (hC.image e.continuous)
    (starConvex_image e hs) (c := c / κ) (by
      refine hc.imp (fun h => ?_) (fun h => ⟨?_, ?_⟩)
      · rw [← mul_div_assoc, lt_div_iff₀' hκ, ← hvol]
        exact h
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, h.1 x hx, map_neg e x⟩
      · rw [← mul_div_assoc, lt_div_iff₀' hκ, ← hvol]
        exact h.2)
  obtain ⟨h3, h4⟩ := hcov Λ hΛ
  refine exists_covolume_eq_of_starConvex μ (by omega) hs h3 (fun x hx hxC => ?_) ?_
  · exact e.map_eq_zero_iff.1 (h2 _ hx ⟨x, hxC, rfl⟩)
  · rw [h4]
    exact (le_div_iff₀' hκ).1 h1

/-- The case of dimension one: multiples of a vector. -/
private theorem exists_lattice_of_finrank_eq_one (hd : finrank ℝ E = 1) (hs : StarConvex ℝ 0 C)
    (hb : IsBounded C) {c : ℝ} (hc : μ.real C < c) :
    ∃ Λ : Submodule ℤ E, (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ μ = c ∧ ∀ x ∈ Λ, x ∈ C → x = 0 := by
  have hc0 : 0 < c := measureReal_nonneg.trans_lt hc
  let b₀ : Basis (Fin 1) ℝ E := (finBasis ℝ E).reindex (finCongr hd)
  set A := μ.real (ZSpan.fundamentalDomain b₀)
  have hA : 0 < A := ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b₀)
    (ZSpan.fundamentalDomain_isBounded b₀).measure_lt_top.ne
  have hr : ∀ {r : ℝ} (hr : r ≠ 0), ∃ b : Basis (Fin 1) ℝ E, b 0 = r • b₀ 0 ∧
      μ.real (ZSpan.fundamentalDomain b) = |r| * A := by
    intro r hr
    let b := b₀.isUnitSMul (w := fun _ => r) fun _ => hr.isUnit
    have hb0 : b 0 = r • b₀ 0 := b₀.isUnitSMul_apply _ 0
    refine ⟨b, hb0, ?_⟩
    rw [ZSpan.measureReal_fundamentalDomain b μ b₀, Basis.det_apply, Matrix.det_fin_one,
      Basis.toMatrix_apply, hb0]
    simp [A]
  obtain ⟨b, hb0, hbA⟩ := hr (r := c / A) (by positivity)
  obtain ⟨b', hb0', hbA'⟩ := hr (r := -(c / A)) (by simp [hc0.ne', hA.ne'])
  rw [abs_neg] at hbA'
  rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hA.ne'] at hbA hbA'
  have hdom : ∀ b : Basis (Fin 1) ℝ E, b 0 ∈ C → μ.real (ZSpan.fundamentalDomain b) ≤ μ.real C := by
    intro b hbC
    refine measureReal_mono (fun x hx => ?_) hb.measure_lt_top.ne
    have h1 := (ZSpan.mem_fundamentalDomain b).1 hx 0
    have h2 : b.repr x 0 • b 0 = x := by
      conv_rhs => rw [← b.sum_repr x, Fin.sum_univ_one]
    rw [← h2]
    exact hs.smul_mem hbC h1.1 h1.2.le
  refine ⟨Submodule.span ℤ (range b), ⟨inferInstance, inferInstance⟩, ?_, fun x hx hxC => ?_⟩
  · rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b μ), hbA]
  · obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    rw [Fin.sum_univ_one] at hxC ⊢
    by_contra h0
    have hm : m 0 ≠ 0 := fun h => h0 (by rw [h, zero_smul])
    have hm1 : (1 : ℝ) ≤ |(m 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h2 := hs.smul_mem hxC (t := |(m 0 : ℝ)|⁻¹) (by positivity) (inv_le_one_of_one_le₀ hm1)
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at h2
    have hm' : (m 0 : ℝ) ≠ 0 := by exact_mod_cast hm
    rcases abs_choice (m 0 : ℝ) with h | h
    · rw [h, inv_mul_cancel₀ hm', one_smul] at h2
      linarith [hdom b h2]
    · rw [h, inv_neg, neg_mul, inv_mul_cancel₀ hm', neg_smul, one_smul, hb0, ← neg_smul,
        ← hb0'] at h2
      linarith [hdom b' h2]

/-- **The theorem of Minkowski and Hlawka.** Let `C` be a compact set in a space of dimension at
least `1` that is star-shaped about the origin. For every `c > vol(C)` there is a lattice of
determinant `c` that has no nonzero point in `C`. -/
theorem exists_lattice_of_starConvex (hd : 1 ≤ finrank ℝ E) (hC : IsCompact C)
    (hs : StarConvex ℝ 0 C) {c : ℝ} (hc : μ.real C < c) :
    ∃ Λ : Submodule ℤ E, (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ μ = c ∧ ∀ x ∈ Λ, x ∈ C → x = 0 := by
  rcases hd.eq_or_lt with h1 | h2
  · exact exists_lattice_of_finrank_eq_one μ h1.symm hs hC.isBounded hc
  · refine exists_lattice_of_starConvex_zeta μ h2 hC hs (Or.inl (hc.trans_le ?_))
    have hc0 : 0 < c := measureReal_nonneg.trans_lt hc
    exact le_mul_of_one_le_left hc0.le (one_le_tsum h2)

private theorem latticeConstant_le_of_forall {v : ℝ}
    (h : ∀ c, v < c → ∃ Λ : Submodule ℤ E, (∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ) ∧
      ZLattice.covolume Λ μ = c ∧ ∀ x ∈ Λ, x ∈ C → x = 0) : latticeConstant C μ ≤ v := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨Λ, hΛ, hcov, hx⟩ := h c hc
  rw [← hcov]
  exact IsAdmissibleLattice.latticeConstant_le μ
    ⟨hΛ, fun x hxΛ hxC => hx x hxΛ (interior_subset hxC)⟩

/-- **The theorem of Minkowski and Hlawka** for the lattice constant: `Δ(C) ≤ vol(C)` for every
nonempty compact set `C` that is star-shaped about the origin. -/
theorem latticeConstant_le_measureReal (hC : IsCompact C) (hs : StarConvex ℝ 0 C)
    (hne : C.Nonempty) : latticeConstant C μ ≤ μ.real C := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hd
  · have hE : Subsingleton E := finrank_zero_iff.1 h0
    obtain ⟨Λ, hΛ⟩ := exists_isAdmissibleLattice hC.isBounded
    obtain ⟨⟨_, _⟩, -⟩ := id hΛ
    refine (hΛ.latticeConstant_le μ).trans ?_
    have hF := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ Λ) μ
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hF, hne.eq_univ]
    exact measureReal_mono (subset_univ _) (hne.eq_univ ▸ hC.measure_lt_top.ne)
  · exact latticeConstant_le_of_forall μ fun c hc => exists_lattice_of_starConvex μ hd hC hs hc

/-- `ζ(d) Δ(C) ≤ vol(C)` for a compact set in dimension `d ≥ 2` that is star-shaped about the
origin. -/
theorem zeta_mul_latticeConstant_le_measureReal (hd : 2 ≤ finrank ℝ E) (hC : IsCompact C)
    (hs : StarConvex ℝ 0 C) :
    (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ finrank ℝ E) * latticeConstant C μ ≤ μ.real C := by
  have hζ : 0 < ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ finrank ℝ E := one_pos.trans_le (one_le_tsum hd)
  rw [← le_div_iff₀' hζ]
  exact latticeConstant_le_of_forall μ fun c hc =>
    exists_lattice_of_starConvex_zeta μ hd hC hs (Or.inl ((div_lt_iff₀' hζ).1 hc))

/-- **The theorem of Minkowski and Hlawka** for symmetric sets: `2 ζ(d) Δ(C) ≤ vol(C)` for a
compact set `C = -C` in dimension `d ≥ 2` that is star-shaped about the origin. -/
theorem two_mul_zeta_mul_latticeConstant_le_measureReal (hd : 2 ≤ finrank ℝ E) (hC : IsCompact C)
    (hs : StarConvex ℝ 0 C) (hsym : ∀ x ∈ C, -x ∈ C) :
    2 * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ finrank ℝ E) * latticeConstant C μ ≤ μ.real C := by
  have hζ : 0 < 2 * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ finrank ℝ E :=
    mul_pos two_pos (one_pos.trans_le (one_le_tsum hd))
  rw [← le_div_iff₀' hζ]
  exact latticeConstant_le_of_forall μ fun c hc =>
    exists_lattice_of_starConvex_zeta μ hd hC hs (Or.inr ⟨hsym, (div_lt_iff₀' hζ).1 hc⟩)

end General

end TopComb.GeometryOfNumbers
