import SphericalRips.RipsSweepLawPole

/-!
# The rotation sweep on `B₈(r₇)` is non-zero

Manuscript, Section "The rotation sweep", Proposition `prop:sweep`: a step of an elementary proof
of `prop:sweep` (not the manuscript's, which uses the Borel construction and the Serre spectral
sequence). Let `S : H₂(B₇) → H₃(B₇)` be the rotation sweep of `B₇ = B₈(r₇)` (`x ↦ a_*(x × [K])`
for the rotation action of `K`, `SphericalRips.Sweep.sweep`) and `j : Q₃ → B₇` the
regular-tetrahedron map.

* On `(Q₃, C_Q)` there is a relative class `g` with relative sweep `c [Q₃]`, `c = ±6`
  (`SphericalRips.Sweep.sweepQ_eq`).
* `j` is a `K`-map of pairs `(Q₃, C_Q) → (B₇, K_B)` (module `RipsSweepLawPole`). Since
  `H₁(K_B) = 0`, the class `j_* g ∈ H₂(B₇, K_B)` lifts to `y ∈ H₂(B₇)`; since `H₃(K_B) = 0`, the map
  `H₃(B₇) → H₃(B₇, K_B)` is injective, and naturality of the sweep gives
  **`S(y) = c · j_*[Q₃]`** (`SphericalRips.SweepLaw.exists_sweep_seven`).
* By `thm:marked` (`MarkLadder.tetraGeneratesSeven`), `j_*[Q₃]` generates `H₃(B₇) ≅ ℤ/4`, so
  `c · j_*[Q₃] = 2 · j_*[Q₃] ≠ 0` (`SphericalRips.SweepLaw.sweep_seven_eq_two`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set

namespace SphericalRips.SweepLaw

open SphericalRips.ModelHom SphericalRips.MarkLadder SphericalRips.Sweep

/-- The class `j_*[Q₃] ∈ H₃(B₇)` of the regular tetrahedra. -/
def tetClass : HAbs B7 3 := (hs (TopCat.ofHom tetraSeven) 3).hom genQ

/-- **The sweep of a class of `H₂(B₇)` is `±6 j_*[Q₃]`.** -/
theorem exists_sweep_seven : ∃ (y : HAbs B7 2) (c : ℤ), (c = 6 ∨ c = -6) ∧
    sweep kClass actB 2 y = c • tetClass := by
  obtain ⟨g, c, hc, hg⟩ := sweepQ_eq
  let P := TopPair.ofSubset (X := TopCat.of B7) KB
  let z : HRel KB 2 := (relMap tetraSeven mapsTo_tetraSeven_CQ 2).hom g
  -- the relative sweep of `z` is the image of `c [Q₃]`
  have hπ : ∀ w : HAbs Q3 3, (relMap tetraSeven mapsTo_tetraSeven_CQ 3).hom ((relπ CQ 3).hom w) =
      (relπ KB 3).hom ((hs (TopCat.ofHom tetraSeven) 3).hom w) := fun w =>
    congrArg (fun φ ↦ φ.hom w) (TopPair.singularHomologyπ_naturality
      (TopPair.ofSubsetMap (TopCat.ofHom tetraSeven) mapsTo_tetraSeven_CQ) Rz 3).symm
  have hz : sweepRel kClass actB KB mapsTo_actB_KB 2 z = (relπ KB 3).hom (c • tetClass) := by
    rw [← sweepRel_naturality kClass actQ actB mapsTo_actQ mapsTo_actB_KB tetraSeven
      mapsTo_tetraSeven_CQ tetraSeven_actQ, hg, hπ, map_zsmul]
    rfl
  -- `z` lifts to `H₂(B₇)` because `H₁(K_B) = 0`
  obtain ⟨y, hy⟩ : ∃ y, (relπ KB 2).hom y = z := by
    have hex := P.singularHomology_exact_relative Rz 2 1 rfl
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
    exact hex (Subsingleton.elim (h := ModuleCat.subsingleton_of_isZero
      (isZero_KB (k := 1) one_ne_zero (by norm_num))) _ _)
  refine ⟨y, c, hc, ?_⟩
  -- `H₃(B₇) → H₃(B₇, K_B)` is injective because `H₃(K_B) = 0`
  have hd : (relπ KB 3).hom (sweep kClass actB 2 y - c • tetClass) = 0 := by
    rw [map_sub, sweepRel_relπ kClass actB KB mapsTo_actB_KB, hy, hz, sub_self]
  have hex := P.singularHomology_exact_space Rz 3
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  obtain ⟨w, hw⟩ := hex hd
  have hw0 : w = 0 := Subsingleton.elim (h := ModuleCat.subsingleton_of_isZero
    (isZero_KB (k := 3) (by norm_num) (by norm_num))) _ _
  rw [hw0, map_zero] at hw
  exact (sub_eq_zero.1 hw.symm)

/-- **`j_*[Q₃]` generates `H₃(B₇) ≅ ℤ/4`**: `4 j_*[Q₃] = 0` and `2 j_*[Q₃] ≠ 0`. -/
theorem tetClass_spec : (4 : ℤ) • tetClass = 0 ∧ (2 : ℤ) • tetClass ≠ 0 := by
  obtain ⟨hsurj, ⟨e⟩⟩ := tetraGeneratesSeven
  have h4 : ∀ x : HAbs B7 3, (4 : ℤ) • x = 0 := fun x => by
    apply e.injective
    rw [map_zsmul, map_zero, zsmul_eq_mul]
    have h : ((4 : ℤ) : ZMod 4) = 0 := by decide
    rw [h, zero_mul]
  refine ⟨h4 _, fun h2 => ?_⟩
  obtain ⟨u, hu⟩ := hsurj (e.symm 1)
  obtain ⟨m, rfl⟩ := eq_zsmul_genQ u
  have hx : (2 : ℤ) • e.symm 1 = 0 := by
    rw [← hu, map_zsmul]
    change (2 : ℤ) • m • tetClass = 0
    rw [zsmul_comm, h2, zsmul_zero]
  have := congrArg e hx
  rw [map_zsmul, AddEquiv.apply_symm_apply, map_zero, zsmul_eq_mul, mul_one] at this
  exact absurd this (by decide)

/-- **The sweep on `B₈(r₇)` takes the value `2 j_*[Q₃]`** (`prop:sweep` in `B₈(r₇)`, by an
elementary proof, not the manuscript's, which uses the Borel construction and the Serre spectral
sequence): there is `y ∈ H₂(B₇)` with `S(y) = 2 j_*[Q₃]`, an element of order two of
`H₃(B₇) ≅ ℤ/4`. -/
theorem sweep_seven_eq_two : ∃ y : HAbs B7 2, sweep kClass actB 2 y = (2 : ℤ) • tetClass := by
  obtain ⟨y, c, hc, hy⟩ := exists_sweep_seven
  refine ⟨y, hy.trans ?_⟩
  rcases hc with rfl | rfl
  · rw [show (6 : ℤ) = 4 + 2 by norm_num, add_zsmul, tetClass_spec.1, zero_add]
  · rw [show (-6 : ℤ) = (-2) * 4 + 2 by norm_num, add_zsmul, mul_zsmul, tetClass_spec.1,
      zsmul_zero, zero_add]

/-- **The sweep `H₂(B₈(r₇)) → H₃(B₈(r₇))` is non-zero.** -/
theorem sweep_seven_ne_zero : ∃ y : HAbs B7 2, sweep kClass actB 2 y ≠ 0 := by
  obtain ⟨y, hy⟩ := sweep_seven_eq_two
  exact ⟨y, hy ▸ tetClass_spec.2⟩

end SphericalRips.SweepLaw
