module

public import TopComb.Subdivisions.SecondaryPolytope

/-!
# Bistellar flips of triangulations of a point configuration

Let `z` be an affine dependence of the points of a cell of a subdivision `S`, and suppose that all
affine dependences of the points of cells of `S` are multiples of `z`: `S.IsAlmostTriangulation z`.
Then `z` is a circuit of the configuration.

* `Subdivision.IsAlmostTriangulation.isTriangulation_le_iff`: exactly two triangulations refine `S`.
  One consists of the nonempty subsets of cells of `S` that do not contain all labels `i` with
  `0 < z i`, the other one of those that do not contain all labels `i` with `z i < 0`:
  `Subdivision.IsAlmostTriangulation.mem_refineBy_iff`.
* `isTriangulation_iff_of_circuit`: **a circuit has exactly two triangulations**, and both are
  regular. More generally this holds for each configuration with a one-dimensional space of
  dependences.
* `Subdivision.IsFlip T T'`: the triangulations `T` and `T'` are the two triangulations that refine
  a subdivision as above. This is the bistellar flip at the circuit `z`.
* `vectorSpan_secondaryFace`: the face of the secondary polytope that belongs to a regular
  subdivision `S` is parallel to the space that is spanned by the dependences of the cells of `S`.
* `isFlip_of_adj`: **the edges of the secondary polytope are flips**, and
  `reflTransGen_isFlip`: **any two regular triangulations are connected by flips**, through regular
  triangulations.
* `card_isFlip_ge`: a regular triangulation of `n` points that span a space of dimension `d` admits
  at least `n - d - 1` flips to regular triangulations.

## References

* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
* I. Gelfand, M. Kapranov, A. Zelevinsky, *Discriminants, resultants and multidimensional
  determinants*.
-/

@[expose] public section

open MeasureTheory Finset Module Topology
open Set (range)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ι → E} {h k z : ι → ℝ} {C F : Finset ι}

theorem IsDependence.mem_dependences (hz : IsDependence a C z) : z ∈ dependences a := ⟨hz.1, hz.2.1⟩

/-- Heights on a cell that are orthogonal to the dependences of the cell are the values of an affine
function. -/
theorem exists_affineMap_of_forall_dependence (H : ∀ z, IsDependence a C z → ∑ i, z i * k i = 0) :
    ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ i ∈ C, ℓ (a i) = k i := by
  classical
  let R : Submodule ℝ (ι → ℝ) :=
    { carrier := {k | ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ i ∈ C, ℓ (a i) = k i}
      zero_mem' := ⟨0, fun i _ => rfl⟩
      add_mem' := by
        rintro k k' ⟨ℓ, hℓ⟩ ⟨ℓ', hℓ'⟩
        exact ⟨ℓ + ℓ', fun i hi => congrArg₂ (· + ·) (hℓ i hi) (hℓ' i hi)⟩
      smul_mem' := by
        rintro c k ⟨ℓ, hℓ⟩
        exact ⟨c • ℓ, fun i hi => congrArg (c * ·) (hℓ i hi)⟩ }
  by_contra hk
  obtain ⟨f, hfk, hf⟩ := Submodule.exists_le_ker_of_notMem (show k ∉ R from hk)
  have hfh (y : ι → ℝ) : f y = ∑ i, f (Pi.single i 1) * y i := by
    conv_lhs => rw [← univ_sum_single y, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    simp [Pi.single_apply]
  refine hfk ?_
  rw [hfh]
  have hdep : (fun i => f (Pi.single i 1)) ∈ dependences a := by
    rw [mem_dependences_iff_forall]
    intro ℓ
    rw [← hfh fun i => ℓ (a i)]
    exact hf ⟨ℓ, fun i _ => rfl⟩
  refine H _ ⟨hdep.1, hdep.2, fun i hi => ?_⟩
  by_contra hiC
  exact hi (hf ⟨0, fun j hj => by
    rw [Pi.single_eq_of_ne (by rintro rfl; exact hiC hj)]; rfl⟩)

/-- A nonzero dependence has a positive entry. -/
theorem exists_pos_of_mem_dependences (hz : z ∈ dependences a) (h0 : z ≠ 0) : ∃ i, 0 < z i := by
  by_contra H
  push Not at H
  exact h0 (funext fun i => (sum_eq_zero_iff_of_nonpos fun i _ => H i).1 hz.1 i (mem_univ i))

/-- The two parts of a dependence give two convex combinations of the same point. -/
theorem exists_radon (hz : z ∈ dependences a) (h0 : z ≠ 0) :
    ∃ (x : E) (w w' : ι → ℝ), IsRep a w x ∧ IsRep a w' x ∧ (∀ i, w i ≠ 0 ↔ 0 < z i) ∧
      ∀ i, w' i ≠ 0 ↔ z i < 0 := by
  obtain ⟨j, hj⟩ := exists_pos_of_mem_dependences hz h0
  set σ := ∑ i, max (z i) 0 with hσ
  have hσ0 : 0 < σ :=
    sum_pos' (fun i _ => le_max_right _ _) ⟨j, mem_univ j, lt_max_of_lt_left hj⟩
  have hsub (i : ι) : max (z i) 0 = z i + max (-z i) 0 := by
    rcases le_total (z i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have hσ' : ∑ i, max (-z i) 0 = σ := by
    rw [hσ]
    simp_rw [hsub]
    rw [sum_add_distrib, hz.1, zero_add]
  have hx : ∑ i, max (z i) 0 • a i = ∑ i, max (-z i) 0 • a i := by
    simp_rw [hsub, add_smul, sum_add_distrib, hz.2, zero_add]
  refine ⟨σ⁻¹ • ∑ i, max (z i) 0 • a i, fun i => σ⁻¹ * max (z i) 0, fun i => σ⁻¹ * max (-z i) 0,
    ⟨fun i => by positivity, by rw [← mul_sum, inv_mul_cancel₀ hσ0.ne'], ?_⟩,
    ⟨fun i => by positivity, by rw [← mul_sum, hσ', inv_mul_cancel₀ hσ0.ne'], ?_⟩,
    fun i => ?_, fun i => ?_⟩
  · simp_rw [mul_smul, ← smul_sum]
  · simp_rw [mul_smul, ← smul_sum, hx]
  · rw [mul_ne_zero_iff, and_iff_right (inv_ne_zero hσ0.ne')]
    simp
  · rw [mul_ne_zero_iff, and_iff_right (inv_ne_zero hσ0.ne')]
    simp

namespace Subdivision

/-- A subdivision is an almost triangulation with circuit `z` if `z` is a nonzero dependence of the
points of a cell and all dependences of the points of cells are multiples of `z`. -/
structure IsAlmostTriangulation (S : Subdivision a) (z : ι → ℝ) : Prop where
  ne_zero : z ≠ 0
  exists_cell : ∃ C ∈ S.cells, IsDependence a C z
  eq_smul {C : Finset ι} {y : ι → ℝ} : C ∈ S.cells → IsDependence a C y → ∃ c : ℝ, y = c • z

namespace IsAlmostTriangulation

variable {S T : Subdivision a}

theorem mem_dependences (hS : S.IsAlmostTriangulation z) : z ∈ dependences a := by
  obtain ⟨C, -, hC⟩ := hS.exists_cell
  exact hC.mem_dependences

theorem neg (hS : S.IsAlmostTriangulation z) : S.IsAlmostTriangulation (-z) where
  ne_zero := neg_ne_zero.2 hS.ne_zero
  exists_cell := by
    obtain ⟨C, hC, hz⟩ := hS.exists_cell
    exact ⟨C, hC, by simp [hz.1], by simp [hz.2.1], fun i hi => hz.2.2 i (by simpa using hi)⟩
  eq_smul hC hy := by
    obtain ⟨c, rfl⟩ := hS.eq_smul hC hy
    exact ⟨-c, by simp⟩

variable [FiniteDimensional ℝ E]

/-- A cell that contains the positive part of the circuit contains the whole circuit. -/
theorem subset_of_pos_subset (hS : S.IsAlmostTriangulation z) (hC : C ∈ S.cells)
    (hpos : ∀ i, 0 < z i → i ∈ C) (i : ι) (hi : z i ≠ 0) : i ∈ C := by
  obtain ⟨D, hD, hzD⟩ := hS.exists_cell
  obtain ⟨x, w, w', hw, hw', hwz, hwz'⟩ := exists_radon hS.mem_dependences hS.ne_zero
  have hwD : ∀ i, w i ≠ 0 → i ∈ D := fun i hi => hzD.2.2 i ((hwz i).1 hi).ne'
  have hwD' : ∀ i, w' i ≠ 0 → i ∈ D := fun i hi => hzD.2.2 i ((hwz' i).1 hi).ne
  obtain ⟨B, v, hB, hv, hvB⟩ := exists_carrier (mem_convexHull_image_iff.2 ⟨w, hw, hwD⟩)
  have hne : B.Nonempty := by
    obtain ⟨i, hi⟩ := hv.exists_ne_zero
    exact ⟨i, (hvB i).1 hi⟩
  have hBC : B ⊆ C := subset_of_isRep (S.mem_of_isCellFace hD hB hne) hC hv hvB hw
    fun i hi => hpos i ((hwz i).1 hi)
  refine hBC ?_
  rcases hi.lt_or_gt with h | h
  · exact hB.mem_of_isRep hv (fun i => (hvB i).1) hw' hwD' i ((hwz' i).2 h)
  · exact hB.mem_of_isRep hv (fun i => (hvB i).1) hw hwD i ((hwz i).2 h)

/-- The cells of the refinement of an almost triangulation by heights `h` with `0 < ∑ i, z i * h i`:
the nonempty subsets of cells that do not contain the positive part of the circuit. -/
theorem mem_refineBy_iff (hS : S.IsAlmostTriangulation z) (hh : 0 < ∑ i, z i * h i) :
    F ∈ (S.refineBy h).cells ↔ F.Nonempty ∧ (∃ C ∈ S.cells, F ⊆ C) ∧ ∃ i, 0 < z i ∧ i ∉ F := by
  classical
  constructor
  · rintro ⟨hne, C, hC, ℓ, hℓ, hF⟩
    refine ⟨hne, ⟨C, hC, fun i hi => ((hF i).1 hi).1⟩, ?_⟩
    by_contra H
    push Not at H
    have hzC := hS.subset_of_pos_subset hC fun i hi => ((hF i).1 (H i hi)).1
    have h0 : ∑ i, z i * ℓ (a i) = 0 := mem_dependences_iff_forall.1 hS.mem_dependences ℓ
    have : ∑ i, z i * h i ≤ ∑ i, z i * ℓ (a i) := by
      refine sum_le_sum fun i _ => ?_
      rcases lt_trichotomy (z i) 0 with hi | hi | hi
      · exact mul_le_mul_of_nonpos_left (hℓ i (hzC i hi.ne)) hi.le
      · simp [hi]
      · rw [((hF i).1 (H i hi)).2]
    linarith
  · rintro ⟨hne, ⟨C, hC, hFC⟩, j, hj, hjF⟩
    refine ⟨hne, C, hC, ?_⟩
    -- slack variables `u` that vanish exactly on `F`
    set s := ∑ i, z i * h i with hs
    set τ := ∑ i ∈ univ.erase j, if i ∈ F then 0 else z i with hτ
    set t := s / (|τ| + 1) with ht
    have ht0 : 0 < t := by positivity
    have htτ : t * τ < s := by
      calc t * τ ≤ t * |τ| := mul_le_mul_of_nonneg_left (le_abs_self τ) ht0.le
        _ < t * (|τ| + 1) := by nlinarith
        _ = s := by rw [ht]; field_simp
    let u : ι → ℝ := fun i => if i ∈ F then 0 else if i = j then (s - t * τ) / z j else t
    have hu0 : ∀ i, 0 ≤ u i := by
      intro i
      simp only [u]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (by linarith) hj.le
      · exact ht0.le
    have huF : ∀ i, u i = 0 ↔ i ∈ F := by
      intro i
      simp only [u]
      split_ifs with h1 h2
      · simp [h1]
      · simp only [h1, iff_false]
        exact (div_pos (by linarith) hj).ne'
      · simp only [h1, iff_false]
        exact ht0.ne'
    have husum : ∑ i, z i * u i = s := by
      rw [← add_sum_erase _ _ (mem_univ j)]
      have h1 : z j * u j = s - t * τ := by
        simp only [u, hjF, ite_false, ite_true]
        field_simp
      have h2 : ∑ i ∈ univ.erase j, z i * u i = t * τ := by
        rw [hτ, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hij : i ≠ j := (mem_erase.1 hi).1
        by_cases hiF : i ∈ F
        · simp [u, hiF]
        · simp only [u, hiF, hij, ite_false]
          ring
      rw [h1, h2]
      ring
    obtain ⟨ℓ, hℓ⟩ := exists_affineMap_of_forall_dependence (a := a) (C := C) (k := h - u) (by
      intro y hy
      obtain ⟨c, rfl⟩ := hS.eq_smul hC hy
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, mul_assoc, sum_sub_distrib,
        ← mul_sum]
      rw [husum, sub_self])
    refine ⟨ℓ, fun i hi => ?_, fun i => ?_⟩
    · rw [hℓ i hi, Pi.sub_apply]; linarith [hu0 i]
    · rw [← huF]
      constructor
      · intro hi
        have hiC := hFC ((huF i).1 hi)
        exact ⟨hiC, by rw [hℓ i hiC, Pi.sub_apply, hi, sub_zero]⟩
      · rintro ⟨hiC, hi⟩
        rw [hℓ i hiC, Pi.sub_apply] at hi
        linarith

omit [FiniteDimensional ℝ E] in
theorem sum_mul_self_pos (hS : S.IsAlmostTriangulation z) : 0 < ∑ i, z i * z i := by
  refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h => hS.ne_zero ?_
  exact funext fun i => mul_self_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h.symm i (mem_univ i))

/-- The cells of the first of the two triangulations that refine an almost triangulation. -/
theorem mem_refineBy_self_iff (hS : S.IsAlmostTriangulation z) :
    F ∈ (S.refineBy z).cells ↔ F.Nonempty ∧ (∃ C ∈ S.cells, F ⊆ C) ∧ ∃ i, 0 < z i ∧ i ∉ F :=
  hS.mem_refineBy_iff hS.sum_mul_self_pos

/-- The cells of the second of the two triangulations that refine an almost triangulation. -/
theorem mem_refineBy_neg_iff (hS : S.IsAlmostTriangulation z) :
    F ∈ (S.refineBy (-z)).cells ↔
      F.Nonempty ∧ (∃ C ∈ S.cells, F ⊆ C) ∧ ∃ i, z i < 0 ∧ i ∉ F := by
  simpa using hS.neg.mem_refineBy_self_iff (F := F)

theorem isTriangulation_refineBy (hS : S.IsAlmostTriangulation z) :
    (S.refineBy z).IsTriangulation := by
  intro F hF
  obtain ⟨-, ⟨C, hC, hFC⟩, j, hj, hjF⟩ := hS.mem_refineBy_self_iff.1 hF
  rw [affineIndependent_cell_iff]
  intro y hy
  obtain ⟨c, rfl⟩ := hS.eq_smul hC ⟨hy.1, hy.2.1, fun i hi => hFC (hy.2.2 i hi)⟩
  have h0 : c * z j = 0 := not_not.1 (mt (hy.2.2 j) hjF)
  rw [(mul_eq_zero.1 h0).resolve_right hj.ne', zero_smul]

theorem refineBy_ne (hS : S.IsAlmostTriangulation z) : S.refineBy z ≠ S.refineBy (-z) := by
  classical
  intro H
  obtain ⟨j, hj⟩ := exists_pos_of_mem_dependences hS.mem_dependences hS.ne_zero
  obtain ⟨j', hj'⟩ := exists_pos_of_mem_dependences hS.neg.mem_dependences hS.neg.ne_zero
  have hj' : z j' < 0 := by simpa using hj'
  obtain ⟨C, hC, hzC⟩ := hS.exists_cell
  -- the negative part of the circuit is a cell of the first triangulation only
  have h1 : ({i | z i < 0} : Finset ι) ∈ (S.refineBy z).cells :=
    hS.mem_refineBy_self_iff.2 ⟨⟨j', by simpa using hj'⟩,
      ⟨C, hC, fun i hi => hzC.2.2 i (by simp at hi; exact hi.ne)⟩, j, hj, by simp [hj.le]⟩
  rw [H, hS.mem_refineBy_neg_iff] at h1
  obtain ⟨-, -, i, hi, hi'⟩ := h1
  exact hi' (by simpa using hi)

/-- **Exactly two triangulations refine an almost triangulation.** -/
theorem isTriangulation_le_iff (hS : S.IsAlmostTriangulation z) :
    T.IsTriangulation ∧ T ≤ S ↔ T = S.refineBy z ∨ T = S.refineBy (-z) := by
  constructor
  · rintro ⟨hT, hTS⟩
    by_cases H : ∀ F ∈ T.cells, ∃ i, 0 < z i ∧ i ∉ F
    · exact .inl (hS.isTriangulation_refineBy.eq_of_le fun F hF =>
        ⟨F, hS.mem_refineBy_self_iff.2 ⟨T.nonempty hF, hTS F hF, H F hF⟩, subset_rfl⟩)
    push Not at H
    obtain ⟨F, hF, hzF⟩ := H
    refine .inr (hS.neg.isTriangulation_refineBy.eq_of_le fun G hG =>
      ⟨G, hS.mem_refineBy_neg_iff.2 ⟨T.nonempty hG, hTS G hG, ?_⟩, subset_rfl⟩)
    by_contra hzG
    push Not at hzG
    obtain ⟨x, w, w', hw, hw', hwz, hwz'⟩ := exists_radon hS.mem_dependences hS.ne_zero
    have := hT.isRep_unique hF hG hw (fun i hi => hzF i ((hwz i).1 hi)) hw'
      fun i hi => hzG i ((hwz' i).1 hi)
    obtain ⟨j, hj⟩ := exists_pos_of_mem_dependences hS.mem_dependences hS.ne_zero
    have h1 := (hwz j).2 hj
    rw [this, hwz'] at h1
    exact lt_asymm hj h1
  · rintro (rfl | rfl)
    · exact ⟨hS.isTriangulation_refineBy, S.refineBy_le z⟩
    · exact ⟨hS.neg.isTriangulation_refineBy, S.refineBy_le (-z)⟩

end IsAlmostTriangulation

variable [FiniteDimensional ℝ E]

/-- Two triangulations differ by a **bistellar flip** if they are the two triangulations that refine
an almost triangulation. -/
def IsFlip (T T' : Subdivision a) : Prop :=
  ∃ (S : Subdivision a) (z : ι → ℝ), S.IsAlmostTriangulation z ∧ T = S.refineBy z ∧
    T' = S.refineBy (-z)

variable {T T' : Subdivision a}

theorem IsFlip.symm (hT : IsFlip T T') : IsFlip T' T := by
  obtain ⟨S, z, hS, rfl, rfl⟩ := hT
  exact ⟨S, -z, hS.neg, rfl, by rw [neg_neg]⟩

theorem IsFlip.ne (hT : IsFlip T T') : T ≠ T' := by
  obtain ⟨S, z, hS, rfl, rfl⟩ := hT
  exact hS.refineBy_ne

theorem IsFlip.isTriangulation (hT : IsFlip T T') : T.IsTriangulation := by
  obtain ⟨S, z, hS, rfl, -⟩ := hT
  exact hS.isTriangulation_refineBy

/-- **The description of a flip by its circuit**: there is a dependence `z` such that the simplices
that do not contain the positive part nor the negative part of `z` are the same in both
triangulations, all other simplices of `T` contain the negative part and all other simplices of `T'`
the positive part. -/
theorem IsFlip.exists_circuit (hT : IsFlip T T') : ∃ z ∈ dependences a, z ≠ 0 ∧
    (∀ F ∈ T.cells, (F ∈ T'.cells ↔ ∃ i, z i < 0 ∧ i ∉ F) ∧ ∃ i, 0 < z i ∧ i ∉ F) ∧
      ∀ F ∈ T'.cells, (F ∈ T.cells ↔ ∃ i, 0 < z i ∧ i ∉ F) ∧ ∃ i, z i < 0 ∧ i ∉ F := by
  obtain ⟨S, z, hS, rfl, rfl⟩ := hT
  refine ⟨z, hS.mem_dependences, hS.ne_zero, fun F hF => ?_, fun F hF => ?_⟩
  · rw [hS.mem_refineBy_self_iff] at hF
    rw [hS.mem_refineBy_neg_iff]
    tauto
  · rw [hS.mem_refineBy_neg_iff] at hF
    rw [hS.mem_refineBy_self_iff]
    tauto

end Subdivision

open Subdivision

variable [FiniteDimensional ℝ E]

/-- The trivial subdivision of a configuration whose dependences are the multiples of `z`. -/
theorem isAlmostTriangulation_top (hz : z ≠ 0) (hspan : dependences a = ℝ ∙ z) :
    (⊤ : Subdivision a).IsAlmostTriangulation z where
  ne_zero := hz
  exists_cell := by
    have hzd : z ∈ dependences a := hspan ▸ Submodule.mem_span_singleton_self z
    obtain ⟨i, -⟩ := exists_pos_of_mem_dependences hzd hz
    exact ⟨univ, mem_cells_top_iff.2 ⟨⟨i, mem_univ i⟩, IsCellFace.refl a univ⟩, hzd.1, hzd.2, by simp⟩
  eq_smul _ hy := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸ hy.mem_dependences)
    exact ⟨c, hc.symm⟩

/-- **A circuit has exactly two triangulations.** Let `z ≠ 0` span the space of the affine
dependences of the configuration. The two triangulations are the regular subdivisions for the
heights `z` and `-z`; their cells are the nonempty sets of labels that do not contain the positive
part, respectively the negative part, of `z`. -/
theorem isTriangulation_iff_of_circuit (hz : z ≠ 0) (hspan : dependences a = ℝ ∙ z)
    {T : Subdivision a} :
    T.IsTriangulation ↔ T = regularSubdivision a z ∨ T = regularSubdivision a (-z) := by
  have hS := isAlmostTriangulation_top hz hspan
  obtain ⟨C, hC, hzC⟩ := hS.exists_cell
  have huniv : univ ∈ (⊤ : Subdivision a).cells :=
    mem_cells_top_iff.2 ⟨((⊤ : Subdivision a).nonempty hC).mono (subset_univ C), IsCellFace.refl a univ⟩
  have key (h : ι → ℝ) (hT : ((⊤ : Subdivision a).refineBy h).IsTriangulation) :
      (⊤ : Subdivision a).refineBy h = regularSubdivision a h := by
    symm
    refine hT.eq_of_le fun F hF => ⟨F, ?_, subset_rfl⟩
    obtain ⟨hne, ℓ, hℓ, hF⟩ := hF
    exact ⟨hne, univ, huniv, ℓ, fun i _ => hℓ i, by simpa using hF⟩
  rw [← key z hS.isTriangulation_refineBy, ← key (-z) hS.neg.isTriangulation_refineBy,
    ← hS.isTriangulation_le_iff, and_iff_left le_top]

/-! ### The faces of the secondary polytope -/

/-- The space that is spanned by the affine dependences of the cells of a subdivision. -/
def Subdivision.cellDependences (S : Subdivision a) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {z | ∃ C ∈ S.cells, IsDependence a C z}

/-- If heights `k` are affine on every cell of the regular subdivision for `h`, then small changes
of `h` in the direction of `k` do not change this subdivision; here one of the two inclusions. -/
private theorem eventually_le_regularSubdivision
    (H : ∀ C ∈ (regularSubdivision a h).cells, ∀ z, IsDependence a C z → ∑ i, z i * k i = 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), regularSubdivision a h ≤ regularSubdivision a (h + ε • k) := by
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ C : Finset ι, C ∈ (regularSubdivision a h).cells →
      C ∈ (regularSubdivision a (h + ε • k)).cells := by
    refine Filter.eventually_all.2 fun C => ?_
    by_cases hC : C ∈ (regularSubdivision a h).cells
    swap
    · exact .of_forall fun _ h => (hC h).elim
    obtain ⟨m, hm⟩ := exists_affineMap_of_forall_dependence (H C hC)
    obtain ⟨hne, ℓ, hℓ, hCℓ⟩ := hC
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ℓ (a i) < h i → ℓ (a i) + ε * m (a i) < h i + ε * k i := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases hi : ℓ (a i) < h i
      · have h1 : ContinuousAt (fun ε : ℝ => ℓ (a i) + ε * m (a i)) 0 := by fun_prop
        have h2 : ContinuousAt (fun ε : ℝ => h i + ε * k i) 0 := by fun_prop
        filter_upwards [h1.eventually_lt h2 (by simpa using hi)] with ε hε _ using hε
      · exact .of_forall fun ε h' => (hi h').elim
    filter_upwards [hev] with ε hε _
    have hval (i : ι) : (ℓ + ε • m) (a i) = ℓ (a i) + ε * m (a i) := rfl
    have hval' (i : ι) : (h + ε • k) i = h i + ε * k i := rfl
    refine ⟨hne, ℓ + ε • m, fun i => ?_, fun i => ?_⟩
    · rw [hval, hval']
      rcases (hℓ i).lt_or_eq with h' | h'
      · exact (hε i h').le
      · rw [hm i ((hCℓ i).2 h'), h']
    · rw [hval, hval']
      constructor
      · intro hi
        rw [hm i hi, (hCℓ i).1 hi]
      · intro hi
        rcases (hℓ i).lt_or_eq with h' | h'
        · exact ((hε i h').ne hi).elim
        · exact (hCℓ i).2 h'
  filter_upwards [key] with ε hε C hC using ⟨C, hε C hC, subset_rfl⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem sum_gkzVector_add {T : Subdivision a} (ε : ℝ) :
    ∑ i, gkzVector μ T i * (h + ε • k) i =
      ∑ i, gkzVector μ T i * h i + ε * ∑ i, gkzVector μ T i * k i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The pairing with `k` is constant on the vectors of the triangulations that refine a regular
subdivision if and only if `k` is orthogonal to the dependences of its cells. -/
private theorem const_iff (ha : affineSpan ℝ (range a) = ⊤) :
    (∀ T T' : Subdivision a, T.IsTriangulation → T'.IsTriangulation → T ≤ regularSubdivision a h →
        T' ≤ regularSubdivision a h → ∑ i, gkzVector μ T i * k i = ∑ i, gkzVector μ T' i * k i) ↔
      ∀ C ∈ (regularSubdivision a h).cells, ∀ z, IsDependence a C z → ∑ i, z i * k i = 0 := by
  constructor
  · intro H C hC z hz
    have hc : ContinuousAt (fun ε : ℝ => h + ε • k) 0 := by fun_prop
    have hc : Filter.Tendsto (fun ε : ℝ => h + ε • k) (𝓝 0) (𝓝 h) := by
      simpa [ContinuousAt] using hc.tendsto
    obtain ⟨ε, hε, hε0⟩ := (((hc.eventually (eventually_regularSubdivision_le a h)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    have hε0 : 0 < ε := hε0
    obtain ⟨T, hT, hTε⟩ := (regularSubdivision a (h + ε • k)).exists_isTriangulation_le
    have hle : regularSubdivision a h ≤ regularSubdivision a (h + ε • k) := by
      rw [regularSubdivision_le_iff_forall]
      intro T' _ hT' hT'h
      rw [← lowerHullIntegral_eq_iff μ ha hT', ← (lowerHullIntegral_eq_iff μ ha hT _).2 hTε,
        sum_gkzVector_add, sum_gkzVector_add, H T' T hT' hT hT'h (hTε.trans hε),
        (lowerHullIntegral_eq_iff μ ha hT' h).2 hT'h,
        (lowerHullIntegral_eq_iff μ ha hT h).2 (hTε.trans hε)]
    obtain ⟨-, ℓ, -, hCℓ⟩ := id hC
    obtain ⟨D, ⟨-, ℓ', -, hDℓ⟩, hCD⟩ := hle C hC
    have h1 := hz.sum_mul_eq_zero (h := h) fun i hi => (hCℓ i).1 hi
    have h2 := hz.sum_mul_eq_zero (h := h + ε • k) fun i hi => (hDℓ i).1 (hCD hi)
    have h3 : ∑ i, z i * (h + ε • k) i = ∑ i, z i * h i + ε * ∑ i, z i * k i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [h3, h1, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left hε0.ne'
  · intro H T T' hT hT' hTh hT'h
    obtain ⟨ε, hε, hε0⟩ := (((eventually_le_regularSubdivision H).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    have hε0 : 0 < ε := hε0
    have h1 := (lowerHullIntegral_eq_iff μ ha hT _).2 (hTh.trans hε)
    rw [← (lowerHullIntegral_eq_iff μ ha hT' _).2 (hT'h.trans hε), sum_gkzVector_add,
      sum_gkzVector_add, (lowerHullIntegral_eq_iff μ ha hT h).2 hTh,
      (lowerHullIntegral_eq_iff μ ha hT' h).2 hT'h, add_right_inj] at h1
    exact mul_left_cancel₀ hε0.ne' h1

/-- **The direction of a face of the secondary polytope**: the face that belongs to a regular
subdivision is parallel to the space that is spanned by the dependences of the cells. In particular
its dimension is the dimension of this space. -/
theorem vectorSpan_secondaryFace (ha : affineSpan ℝ (range a) = ⊤)
    (S : {S : Subdivision a // S.IsRegular}) :
    vectorSpan ℝ (secondaryFaceOrderIso μ ha S : Set (ι → ℝ)) = S.1.cellDependences := by
  classical
  obtain ⟨_, h, rfl⟩ := S
  have hfun (f : (ι → ℝ) →ₗ[ℝ] ℝ) (y : ι → ℝ) : f y = ∑ i, y i * f (Pi.single i 1) := by
    conv_lhs => rw [← univ_sum_single y, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    simp [Pi.single_apply]
  rw [coe_secondaryFaceOrderIso, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  refine le_antisymm ?_ ?_
  · intro v hv
    by_contra hvn
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_le_ker_of_notMem hvn
    refine hfv (show v ∈ LinearMap.ker f from ?_)
    refine (Submodule.span_le.2 ?_ : vectorSpan ℝ _ ≤ LinearMap.ker f) hv
    rintro _ ⟨_, ⟨T, hT, rfl⟩, _, ⟨T', hT', rfl⟩, rfl⟩
    have := (const_iff μ (h := h) (k := fun i => f (Pi.single i 1)) ha).2 (fun C hC z hz => by
      rw [← hfun]
      exact hf (Submodule.subset_span ⟨C, hC, hz⟩)) T T' hT.1 hT'.1 hT.2 hT'.2
    simp [hfun f (gkzVector μ T), hfun f (gkzVector μ T'), this]
  · refine Submodule.span_le.2 ?_
    rintro z ⟨C, hC, hz⟩
    by_contra hvn
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_le_ker_of_notMem hvn
    refine hfv ?_
    rw [hfun]
    refine (const_iff μ (h := h) (k := fun i => f (Pi.single i 1)) ha).1 ?_ C hC z hz
    intro T T' hT hT' hTh hT'h
    have hmem {T : Subdivision a} (hT : T.IsTriangulation) (hTh : T ≤ regularSubdivision a h) :
        gkzVector μ T ∈ gkzVector μ '' {T | T.IsTriangulation ∧ T ≤ regularSubdivision a h} :=
      ⟨T, ⟨hT, hTh⟩, rfl⟩
    have := hf (vsub_mem_vectorSpan ℝ (hmem hT hTh) (hmem hT' hT'h))
    rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero, hfun, hfun f (gkzVector μ T')] at this

theorem affineDim_secondaryFace (ha : affineSpan ℝ (range a) = ⊤)
    (S : {S : Subdivision a // S.IsRegular}) :
    Convex.affineDim (secondaryFaceOrderIso μ ha S : Set (ι → ℝ)) = finrank ℝ S.1.cellDependences := by
  rw [Convex.affineDim, vectorSpan_secondaryFace]

/-- The regular subdivision of an edge of the secondary polytope is an almost triangulation. -/
theorem exists_isAlmostTriangulation (ha : affineSpan ℝ (range a) = ⊤)
    (S : {S : Subdivision a // S.IsRegular})
    (h1 : Convex.affineDim (secondaryFaceOrderIso μ ha S : Set (ι → ℝ)) = 1) :
    ∃ z, S.1.IsAlmostTriangulation z := by
  rw [affineDim_secondaryFace] at h1
  have hne : ∃ C ∈ S.1.cells, ∃ z, IsDependence a C z ∧ z ≠ 0 := by
    by_contra H
    push Not at H
    have : S.1.cellDependences = ⊥ := by
      rw [cellDependences, Submodule.span_eq_bot]
      rintro z ⟨C, hC, hz⟩
      exact H C hC z hz
    rw [this, finrank_bot] at h1
    exact zero_ne_one h1
  obtain ⟨C, hC, z, hz, h0⟩ := hne
  refine ⟨z, h0, ⟨C, hC, hz⟩, fun {D y} hD hy => ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨z, Submodule.subset_span ⟨C, hC, hz⟩⟩ :
    S.1.cellDependences) (fun h => h0 (congrArg Subtype.val h))).1 h1
    ⟨y, Submodule.subset_span ⟨D, hD, hy⟩⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **The edges of the secondary polytope are bistellar flips.** -/
theorem isFlip_of_adj (ha : affineSpan ℝ (range a) = ⊤)
    {T T' : {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation}}
    (h : (TopComb.Polytopes.graph (secondaryPolytope μ a)).Adj (regularTriangulationEquiv μ ha T)
      (regularTriangulationEquiv μ ha T')) : IsFlip T.1 T'.1 := by
  obtain ⟨hne, hface⟩ := h
  have hne' : gkzVector μ T.1 ≠ gkzVector μ T'.1 := fun H => hne (Subtype.ext H)
  obtain ⟨S, hS⟩ := (secondaryFaceOrderIso μ ha).surjective ⟨_, hface, ⟨_, left_mem_segment ℝ _ _⟩⟩
  have hS : (secondaryFaceOrderIso μ ha S : Set (ι → ℝ)) =
      segment ℝ (gkzVector μ T.1) (gkzVector μ T'.1) := congrArg Subtype.val hS
  have hdim : Convex.affineDim (secondaryFaceOrderIso μ ha S : Set (ι → ℝ)) = 1 := by
    rw [hS, Convex.affineDim, ← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    rw [vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.2 hne')
  obtain ⟨z, hz⟩ := exists_isAlmostTriangulation μ ha S hdim
  have hmem {T : Subdivision a} (hT : T.IsTriangulation)
      (h : gkzVector μ T ∈ (secondaryFaceOrderIso μ ha S : Set (ι → ℝ))) : T ≤ S.1 := by
    classical
    obtain ⟨_, k, rfl⟩ := S
    have := gkzPoint_mem_secondaryImageFace_iff μ (p := fun i => (Pi.single i 1 : ι → ℝ))
      (∑ i, k i • LinearMap.proj i) ha hT
    have hk : (fun i => (∑ i, k i • LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
        (Pi.single i (1 : ℝ))) = k := by
      ext j
      simp [LinearMap.sum_apply, Pi.single_apply]
    rw [hk, gkzPoint_single] at this
    exact this.1 h
  have h1 := hmem T.2.2 (by rw [hS]; exact left_mem_segment ℝ _ _)
  have h2 := hmem T'.2.2 (by rw [hS]; exact right_mem_segment ℝ _ _)
  have hTT' : T.1 ≠ T'.1 := fun H => hne' (by rw [H])
  rcases hz.isTriangulation_le_iff.1 ⟨T.2.2, h1⟩ with e | e <;>
    rcases hz.isTriangulation_le_iff.1 ⟨T'.2.2, h2⟩ with e' | e'
  · exact (hTT' (e.trans e'.symm)).elim
  · exact ⟨S.1, z, hz, e, e'⟩
  · exact IsFlip.symm ⟨S.1, z, hz, e', e⟩
  · exact (hTT' (e.trans e'.symm)).elim

include μ in
private theorem reflTransGen_isFlip_aux (ha : affineSpan ℝ (range a) = ⊤)
    (T T' : {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation}) :
    Relation.ReflTransGen (fun T T' : {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation} =>
      IsFlip T.1 T'.1) T T' := by
  set e := regularTriangulationEquiv μ ha
  have h := (TopComb.Polytopes.connected_graph (isPolytope_secondaryPolytope μ a)
    (secondaryPolytope_nonempty μ a)).preconnected (e T) (e T')
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have := h.lift (p := fun T T' : {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation} =>
      IsFlip T.1 T'.1) e.symm fun u v huv => isFlip_of_adj μ ha (by simpa [e] using huv)
  simpa [Function.onFun] using this

include μ in
private theorem card_isFlip_ge_aux (ha : affineSpan ℝ (range a) = ⊤) {T : Subdivision a}
    (hT : T.IsRegular) (hT' : T.IsTriangulation) :
    Fintype.card ι ≤
      {T' : Subdivision a | T'.IsRegular ∧ IsFlip T T'}.ncard + finrank ℝ E + 1 := by
  have hP := isPolytope_secondaryPolytope μ a
  have hv : gkzVector μ T ∈ (secondaryPolytope μ a).extremePoints ℝ := by
    rw [extremePoints_secondaryPolytope μ ha]
    exact ⟨T, ⟨hT, hT'⟩, rfl⟩
  have h1 := TopComb.Polytopes.affineDim_le_card_neighbors hP hv
  have h2 : (TopComb.Polytopes.neighbors (secondaryPolytope μ a) (gkzVector μ T)).ncard ≤
      {T' : Subdivision a | T'.IsRegular ∧ IsFlip T T'}.ncard := by
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
      (Set.ncard_image_le (f := gkzVector μ) (Set.toFinite _))
    intro w hw
    have hwe : w ∈ (secondaryPolytope μ a).extremePoints ℝ := hw.1
    have hw' := hwe
    rw [extremePoints_secondaryPolytope μ ha] at hw'
    obtain ⟨T', hT', rfl⟩ := hw'
    refine ⟨T', ⟨hT'.1, isFlip_of_adj μ ha (T := ⟨T, hT, ‹_›⟩) (T' := ⟨T', hT'⟩) ?_⟩, rfl⟩
    exact TopComb.Polytopes.graph_adj_iff_mem_neighbors.2 hw
  have := affineDim_secondaryPolytope μ ha
  omega

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Any two regular triangulations are connected by a sequence of flips** in which all
triangulations are regular. -/
theorem reflTransGen_isFlip (ha : affineSpan ℝ (range a) = ⊤)
    (T T' : {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation}) :
    Relation.ReflTransGen (fun T T' : {T : Subdivision a // T.IsRegular ∧ T.IsTriangulation} =>
      IsFlip T.1 T'.1) T T' := by
  borelize E
  exact reflTransGen_isFlip_aux Measure.addHaar ha T T'

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The number of flips**: a regular triangulation of `n` points that span a space of dimension
`d` admits at least `n - d - 1` flips to regular triangulations. -/
theorem card_isFlip_ge (ha : affineSpan ℝ (range a) = ⊤) {T : Subdivision a}
    (hT : T.IsRegular) (hT' : T.IsTriangulation) :
    Fintype.card ι ≤
      {T' : Subdivision a | T'.IsRegular ∧ IsFlip T T'}.ncard + finrank ℝ E + 1 := by
  borelize E
  exact card_isFlip_ge_aux Measure.addHaar ha hT hT'

end TopComb.Subdivisions
