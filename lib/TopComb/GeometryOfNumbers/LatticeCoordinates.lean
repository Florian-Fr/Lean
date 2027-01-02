module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
public import TauCeti.MeasureTheory.Group.GeometryOfNumbers.SuccessiveMinima
public import TopComb.GeometryOfNumbers.ShakingIntegerPoints

/-!
# Coordinates of a lattice basis, and the successive minima of a difference body

Let `Λ` be a full lattice in a Euclidean space `E` with a `ℤ`-basis `b`. In the coordinates of `b`
the lattice is the set of integer points, and the volume is divided by the covolume of `Λ`. For a
convex body `K` the successive minima of the symmetric body `(K - K) / 2` are compared with the
differences of points of `K`.

* `ncard_integerPoints_image_equivFun`, `image_equivFun_interior`, `volume_real_image_equivFun`:
  the number of lattice points, the interior and the volume in coordinates;
* `halfDifference K = (K - K) / 2`, a compact convex neighbourhood of `0`;
* `exists_lt_setFinrank_successiveMin`, `isLeast_successiveMin_halfDifference`: the successive
  minima of `(K - K) / 2` are positive and are the least dilation factors;
* `successiveMin_image_equivFun`: the successive minima in coordinates;
* `exists_basis_adapted`: **coordinates adapted to the successive minima**: there is a `ℤ`-basis `b`
  such that for every `j` two points of `K` have the same coordinates after the `j`-th one, and
  their `j`-th coordinates differ by at least `2 / λ j`.

## References

* A. Freyer, E. Lucas, *Interpolating between volume and lattice point enumerator with successive
  minima*, Monatsh. Math. 198 (2022), 717–740, Theorem 3.1.
-/

@[expose] public section

open Set Function MeasureTheory Module Submodule
open scoped Pointwise NNReal Topology

namespace TopComb.GeometryOfNumbers

/-! ### Coordinates of a lattice basis -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} [Fintype ι]
  (b : Basis ι ℤ Λ)

/-- The points of a lattice are the points with integer coordinates in a basis of the lattice. -/
theorem mem_lattice_iff_exists_int {x : E} :
    x ∈ Λ ↔ ∃ z : ι → ℤ, (b.ofZLatticeBasis ℝ Λ).equivFun x = fun i => (z i : ℝ) := by
  have h : x ∈ Λ ↔ x ∈ span ℤ (range (b.ofZLatticeBasis ℝ Λ)) := by rw [b.ofZLatticeBasis_span ℝ]
  rw [h, Basis.mem_span_iff_repr_mem]
  simp only [Set.mem_range, algebraMap_int_eq, eq_intCast]
  rw [Classical.skolem]
  exact exists_congr fun z => ⟨fun h => funext fun i => (h i).symm, fun h i => (congrFun h i).symm⟩

/-- The number of lattice points of `S` is the number of integer points of the image of `S` in the
coordinates of a lattice basis. -/
theorem ncard_integerPoints_image_equivFun (S : Set E) :
    (integerPoints ((b.ofZLatticeBasis ℝ Λ).equivFun '' S)).ncard = (S ∩ Λ).ncard := by
  set φ := (b.ofZLatticeBasis ℝ Λ).equivFun
  have h1 : Injective fun z : ι → ℤ => φ.symm fun i => (z i : ℝ) := fun z w h => by
    have := φ.symm.injective h
    exact funext fun i => by exact_mod_cast congrFun this i
  rw [← ncard_image_of_injective _ h1]
  congr 1
  ext x
  constructor
  · rintro ⟨z, ⟨y, hy, hyz⟩, rfl⟩
    have h2 : φ.symm (fun i => (z i : ℝ)) = y := by rw [← hyz]; simp
    exact ⟨by simpa [h2] using hy, (mem_lattice_iff_exists_int b).2 ⟨z, φ.apply_symm_apply _⟩⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨z, hz⟩ := (mem_lattice_iff_exists_int b).1 hx'
    exact ⟨z, ⟨x, hx, hz⟩, by simp only [← hz]; exact φ.symm_apply_apply x⟩

theorem image_equivFun_interior (S : Set E) :
    (b.ofZLatticeBasis ℝ Λ).equivFun '' interior S =
      interior ((b.ofZLatticeBasis ℝ Λ).equivFun '' S) :=
  (b.ofZLatticeBasis ℝ Λ).equivFunL.toHomeomorph.image_interior S

end Coordinates

/-- The volume in the coordinates of a lattice basis is the volume divided by the covolume. -/
theorem volume_real_image_equivFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Λ : Submodule ℤ E}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) {S : Set E}
    (hS : MeasurableSet S) :
    volume.real ((b.ofZLatticeBasis ℝ Λ).equivFun '' S) = volume.real S / ZLattice.covolume Λ := by
  rw [Measure.real, ZLattice.volume_image_eq_volume_div_covolume' Λ b hS.nullMeasurableSet,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (ZLattice.covolume_pos Λ volume).le, Measure.real]

/-! ### The symmetric body `(K - K) / 2` -/

section HalfDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- The symmetric body `(K - K) / 2`. -/
noncomputable def halfDifference (K : Set E) : Set E := (2⁻¹ : ℝ) • (K - K)

theorem mem_smul_halfDifference {r : ℝ} {x : E} :
    x ∈ r • halfDifference K ↔ ∃ p ∈ K, ∃ q ∈ K, x = (r / 2) • (p - q) := by
  simp only [halfDifference, smul_smul, mem_smul_set, mem_sub, exists_exists_and_exists_and_eq_and,
    div_eq_mul_inv]
  simp only [eq_comm]

theorem convex_halfDifference (hK : Convex ℝ K) : Convex ℝ (halfDifference K) :=
  (hK.sub hK).smul _

theorem isCompact_halfDifference (hK : IsCompact K) : IsCompact (halfDifference K) := by
  have h := ((hK.prod hK).image continuous_sub).smul (2⁻¹ : ℝ)
  rwa [Set.image_prod, Set.image2_sub] at h

/-- `(K - K) / 2` is a neighbourhood of `0` if `K` has interior points. -/
theorem halfDifference_mem_nhds (hi : (interior K).Nonempty) : halfDifference K ∈ 𝓝 (0 : E) := by
  obtain ⟨c, hc⟩ := hi
  have h1 : K - K ∈ 𝓝 (0 : E) := by
    refine Filter.mem_of_superset ((isOpen_interior.sub_right (t := {c})).mem_nhds ?_)
      (sub_subset_sub interior_subset (singleton_subset_iff.2 (interior_subset hc)))
    exact ⟨c, hc, c, rfl, sub_self c⟩
  simpa [halfDifference] using (set_smul_mem_nhds_zero_iff (by norm_num : (2⁻¹ : ℝ) ≠ 0)).2 h1

end HalfDifference

/-! ### Successive minima of `(K - K) / 2` -/

section Minima

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {K : Set E}

/-- For a compact convex set with interior points, the vectors of `Λ` in `r (K - K) / 2` span a
space of dimension greater than `i` if and only if `r` is at least the successive minimum with the
index `i`, where the indices start from `0`. -/
theorem lt_setFinrank_iff_successiveMin_le (hc : IsCompact K) (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) {i : ℕ} (hin : i < finrank ℝ E) {r : ℝ≥0} :
    i < Set.finrank ℝ ((r : ℝ) • halfDifference K ∩ Λ) ↔
      successiveMin Λ (halfDifference K) i ≤ r := by
  have h := setOf_lt_setFinrank_smul_inter_eq_Ici (L := Λ) (convex_halfDifference hK)
    (isCompact_halfDifference hc) (halfDifference_mem_nhds hi) (i := i)
    (by rwa [ZLattice.rank ℝ Λ])
  exact Set.ext_iff.1 h r

theorem successiveMin_halfDifference_pos (hc : IsCompact K) (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) {i : ℕ} (hin : i < finrank ℝ E) :
    0 < successiveMin Λ (halfDifference K) i := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have h1 := (lt_setFinrank_iff_successiveMin_le (Λ := Λ) hc hK hi hin (r := 0)).2 h.le
  have h2 : ((0 : ℝ≥0) : ℝ) • halfDifference K ∩ (Λ : Set E) ⊆ {0} := fun x hx => by
    obtain ⟨p, -, q, -, h⟩ := mem_smul_halfDifference.1 hx.1
    simpa using h
  have h3 := Submodule.finrank_mono (span_mono (R := ℝ) h2)
  rw [Set.finrank] at h1
  rw [span_zero_singleton, finrank_bot] at h3
  exact absurd (h1.trans_le h3) (by omega)

/-- The successive minimum of `(K - K) / 2` with the index `i`, counted from `0`, is the least
`r > 0` such that the vectors of `Λ` in `r (K - K) / 2` span a space of dimension at least
`i + 1`. -/
theorem isLeast_successiveMin_halfDifference (hc : IsCompact K) (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) {i : ℕ} (hin : i < finrank ℝ E) :
    IsLeast {r : ℝ | 0 < r ∧ i + 1 ≤ finrank ℝ (span ℝ (r • halfDifference K ∩ Λ))}
      (successiveMin Λ (halfDifference K) i) := by
  refine ⟨⟨successiveMin_halfDifference_pos hc hK hi hin,
    (lt_setFinrank_iff_successiveMin_le hc hK hi hin).2 le_rfl⟩, fun r hr => ?_⟩
  have h := (lt_setFinrank_iff_successiveMin_le (Λ := Λ) hc hK hi hin (r := ⟨r, hr.1.le⟩)).1 hr.2
  exact h

/-- The successive minima of `(K - K) / 2` are nondecreasing. -/
theorem successiveMin_halfDifference_mono (hc : IsCompact K) (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) {i j : ℕ} (hij : i ≤ j) (hj : j < finrank ℝ E) :
    successiveMin Λ (halfDifference K) i ≤ successiveMin Λ (halfDifference K) j :=
  (lt_setFinrank_iff_successiveMin_le hc hK hi (hij.trans_lt hj)).1
    (hij.trans_lt ((lt_setFinrank_iff_successiveMin_le hc hK hi hj).2 le_rfl))

/-- The lattice of the integer points of `ℝ^ι`. -/
noncomputable abbrev integerLattice (ι : Type*) [Finite ι] : Submodule ℤ (ι → ℝ) :=
  span ℤ (range (Pi.basisFun ℝ ι))

theorem mem_integerLattice {ι : Type*} [Finite ι] {x : ι → ℝ} :
    x ∈ integerLattice ι ↔ ∃ z : ι → ℤ, x = fun i => (z i : ℝ) := by
  rw [integerLattice, Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, eq_intCast]
  rw [Classical.skolem]
  exact exists_congr fun z => ⟨fun h => funext fun i => (h i).symm, fun h i => (congrFun h i).symm⟩

/-- The successive minima of `(K - K) / 2` are computed in the coordinates of a lattice basis. -/
theorem successiveMin_image_equivFun {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) (K : Set E) (i : ℕ) :
    successiveMin (integerLattice ι) (halfDifference ((b.ofZLatticeBasis ℝ Λ).equivFun '' K)) i =
      successiveMin Λ (halfDifference K) i := by
  set φ := (b.ofZLatticeBasis ℝ Λ).equivFun
  rw [successiveMin_def, successiveMin_def]
  congr 1
  ext r
  have h : r • halfDifference (φ '' K) ∩ (integerLattice ι : Set (ι → ℝ)) =
      φ '' (r • halfDifference K ∩ Λ) := by
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩ := mem_smul_halfDifference.1 hy
      refine ⟨((r : ℝ) / 2) • (p - q), ⟨mem_smul_halfDifference.2 ⟨p, hp, q, hq, rfl⟩, ?_⟩,
        by simp⟩
      obtain ⟨z, hz⟩ := mem_integerLattice.1 hy'
      exact (mem_lattice_iff_exists_int b).2 ⟨z, by rw [← hz]; simp [φ]⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_smul_halfDifference.1 hx
      exact ⟨mem_smul_halfDifference.2 ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, by simp⟩,
        mem_integerLattice.2 ((mem_lattice_iff_exists_int b).1 hx')⟩
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h, Set.finrank, Set.finrank,
    ← LinearEquiv.coe_coe φ, span_image, LinearEquiv.finrank_map_eq]

/-- **Coordinates adapted to the successive minima.** Let `λ_0 ≤ … ≤ λ_{n-1}` be the successive
minima of `(K - K) / 2`. There is a `ℤ`-basis of `Λ` such that for every `j` some points `p` and `q`
of `K` have the same coordinates with the indices greater than `j`, and their `j`-th coordinates
differ by at least `2 / λ_j`. -/
theorem exists_basis_adapted (hc : IsCompact K) (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℤ Λ, ∀ j : Fin n, ∃ p ∈ (b.ofZLatticeBasis ℝ Λ).equivFun '' K,
      ∃ q ∈ (b.ofZLatticeBasis ℝ Λ).equivFun '' K, (∀ h, j < h → p h = q h) ∧
        2 / (successiveMin Λ (halfDifference K) j : ℝ) ≤ q j - p j := by
  subst hn
  obtain ⟨e, he⟩ := exists_directional_basis (L := Λ) (convex_halfDifference hK)
    (isCompact_halfDifference hc) (halfDifference_mem_nhds hi)
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_span_image_eq_flag (L := Λ) e fun i => (he i).2
  refine ⟨b, fun j => ?_⟩
  set φ := (b.ofZLatticeBasis ℝ Λ).equivFun with hφ
  set r : ℝ := (successiveMin Λ (halfDifference K) j : ℝ) with hr
  have hrpos : 0 < r := successiveMin_halfDifference_pos hc hK hi j.2
  have h1 (h : Fin _) (hjh : j < h) : φ (e j) h = 0 :=
    ZLattice.equivFun_ofZLatticeBasis_apply_eq_zero hb h (subset_span ⟨j, hjh, rfl⟩)
  have h2 : φ (e j) j ≠ 0 := fun h0 => by
    have h3 : e j ∈ (b.ofZLatticeBasis ℝ Λ).flag j.castSucc := by
      refine ((b.ofZLatticeBasis ℝ Λ).mem_flag_iff_repr_eq_zero).2 fun h hh => ?_
      rcases (Fin.castSucc_le_castSucc_iff.1 hh).eq_or_lt with rfl | hlt
      · exact h0
      · exact h1 h hlt
    simp only [Basis.flag, Basis.ofZLatticeBasis_apply] at h3
    rw [hb, Basis.flag] at h3
    exact e.linearIndependent.notMem_span_image (by simp) h3
  obtain ⟨z, hz⟩ := (mem_lattice_iff_exists_int b).1 (he j).2
  have h3 : 1 ≤ |φ (e j) j| := by
    have h4 : φ (e j) j = z j := congrFun hz j
    rw [h4] at h2 ⊢
    exact_mod_cast Int.one_le_abs (by exact_mod_cast h2)
  obtain ⟨p, hp, q, hq, hpq⟩ := mem_smul_halfDifference.1 (he j).1
  have h4 (h : Fin _) : φ p h - φ q h = 2 / r * φ (e j) h := by
    have h5 : φ (e j) h = r / 2 * (φ p h - φ q h) := by
      rw [hpq]; simp [hr]
    rw [h5]; field_simp
  have h5 (h : Fin _) (hjh : j < h) : φ p h = φ q h := by
    have := h4 h; rw [h1 h hjh] at this; linarith
  have h6 : 0 < 2 / r := by positivity
  rcases le_total 0 (φ (e j) j) with h7 | h7
  · rw [abs_of_nonneg h7] at h3
    exact ⟨_, ⟨q, hq, rfl⟩, _, ⟨p, hp, rfl⟩, fun h hh => (h5 h hh).symm, by rw [h4]; nlinarith⟩
  · rw [abs_of_nonpos h7] at h3
    refine ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, h5, ?_⟩
    have := h4 j
    change 2 / r ≤ φ q j - φ p j
    nlinarith

end Minima

end TopComb.GeometryOfNumbers
