module

public import TopComb.RealSphereBundles.HopfBundleIndex

/-!
# The parity of the classes of bundles with a structure on suspensions

Let `Y` be a pointed compact Hausdorff space and let `S⁴ ∧ Y` be its fourfold suspension. If the
class of each bundle of type `-ε` over `Y` has the form `z + 2 u` with an integer `z`, then the same
holds for the bundles of type `ε` over `S⁴ ∧ Y` (`TopComb.RealSphereBundles.StructuredEven.step`).

For the proof let `E` be a bundle of type `ε` over `S⁴ ∧ Y`. By the Thom isomorphism the pullback of
its class to `Y × S⁴` is `k + y b`, with the Bott class `b` of `S⁴` and the rank `k` of `E`. The
pullback along the quaternionic Hopf map `ℂP³ → S⁴` is invariant under the quaternionic structure
`j` of `ℂ⁴`. Hence for odd `n` its index in degree `n` is given by a bundle of type `-ε` over `Y`. A
multiple of this index is the sum of an integer and of `(n + 2) y`, and `n + 2` is odd. Hence `y` is
the sum of an integer and of an element which is divisible by two.

By induction (`TopComb.RealSphereBundles.structuredEven_onePoint`) the condition holds for the
bundles of type `(-1)ʳ⁺¹` over the sphere `S⁴ʳ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology MeasureTheory Filter
open scoped Classical

namespace TopComb.RealSphereBundles

open BurnsideRing ContinuousBundle Quantization KTheory EquivariantThom UnitSphere
  HopfSpace PointedGSpace

section Step

variable (Y : PointedGSpace.{0} OneElementGroup)

/-- The map `Y × ℂP³ → S⁴ ∧ Y` given by the quaternionic Hopf map. -/
def smashHopf : Y × ProjSpace HopfSpace →[OneElementGroup] (suspension PlaneSpace).obj Y :=
  (repQuot PlaneSpace Y).comp ⟨fun p ↦ (p.1, lineHopf p.2), fun g p ↦
    Prod.ext rfl (map_smul lineHopf g p.2)⟩

theorem continuous_smashHopf : Continuous (smashHopf Y) :=
  (continuous_repQuot PlaneSpace Y).comp
    (continuous_fst.prodMk (continuous_lineHopf.comp continuous_snd))

variable {Y}

/-- The operators of the pullback of a bundle to `Y × ℂP³` are invariant under the quaternionic
structure of `ℂ⁴`. -/
theorem coordIdem_smashHopf_symmetry
    (A : ContinuousBundle OneElementGroup ((suspension PlaneSpace).obj Y)) (y : Y)
    (s : UnitSphere HopfSpace) :
    coordIdem ((pull (smashHopf Y) (continuous_smashHopf Y)).obj A)
        (y, Quantization.proj (symmetry.toHomeomorph s)) =
      coordIdem ((pull (smashHopf Y) (continuous_smashHopf Y)).obj A)
        (y, Quantization.proj s) := by
  have h : smashHopf Y (y, Quantization.proj (symmetry.toHomeomorph s)) =
      smashHopf Y (y, Quantization.proj s) :=
    congrArg (fun q ↦ repQuot PlaneSpace Y (y, q)) (lineHopf_symmetry s)
  rw [coordIdem_pull, coordIdem_pull, h]

variable (hY : IsCompactT2 Y)

/-- The pullback of the Thom isomorphism to `Y × ℂP³`. -/
theorem pull_smashHopf_thomEquiv (y : reducedContinuousK Y) :
    pullContinuousK (smashHopf Y) (continuous_smashHopf Y) (thomEquiv PlaneSpace hY y).1 =
      pullContinuousK (baseFst OneElementGroup Y (ProjSpace HopfSpace)) continuous_baseFst y.1 *
        pullLines Y (pullContinuousK lineHopf continuous_lineHopf
          (repBottK OneElementGroup PlaneSpace)) := by
  let i : Y × ProjSpace HopfSpace →[OneElementGroup] Y × OnePoint PlaneSpace :=
    ⟨fun p ↦ (p.1, lineHopf p.2), fun g p ↦ Prod.ext rfl (map_smul lineHopf g p.2)⟩
  have hi : Continuous i := continuous_fst.prodMk (continuous_lineHopf.comp continuous_snd)
  refine (pullContinuousK_comp i hi (repQuot PlaneSpace Y) (continuous_repQuot _ _) _).trans ?_
  rw [pull_thomEquiv, thomProd_apply, map_mul]
  congr 1
  · exact (pullContinuousK_comp i hi (baseFst OneElementGroup Y (OnePoint PlaneSpace))
      continuous_baseFst y.1).symm
  · exact (pullContinuousK_comp i hi (baseSnd OneElementGroup Y (OnePoint PlaneSpace))
      continuous_baseSnd _).symm.trans (pullContinuousK_comp
        (baseSnd OneElementGroup Y (ProjSpace HopfSpace)) continuous_baseSnd lineHopf
          continuous_lineHopf _)

/-- An element of the reduced group of the form `z + 2 u` with an integer `z` is divisible by two in
the reduced group. -/
theorem exists_reduced_eq_add_self (y : reducedContinuousK Y) (z : ℤ)
    (u : ContinuousK OneElementGroup Y) (h : y.1 = z + 2 * u) :
    ∃ v : reducedContinuousK Y, y = v + v := by
  obtain ⟨r, hr⟩ := exists_eq_intCast_point (pullContinuousK (baseMap Y) continuous_const u)
  have h1 := mem_reducedContinuousK.1 y.2
  rw [h, map_add, map_mul, map_intCast, map_ofNat, hr] at h1
  have h2 : z = -2 * r := by
    have h3 := congrArg (rankC PUnit.unit) h1
    rw [map_add, map_mul, map_intCast, map_ofNat, map_intCast, map_zero] at h3
    have h4 : z + 2 * r = 0 := by exact_mod_cast h3
    linarith
  refine ⟨⟨u - r, mem_reducedContinuousK.2 (by rw [map_sub, map_intCast, hr, sub_self])⟩,
    Subtype.ext ?_⟩
  change y.1 = (u - r) + (u - r)
  rw [h, h2]
  push_cast
  ring

include hY in
/-- **The fourfold suspension and the parity of bundles with a structure**: if the class of each
bundle of type `-ε` over `Y` has the form `z + 2 u` with an integer `z`, then this holds for the
bundles of type `ε` over `S⁴ ∧ Y`. -/
theorem StructuredEven.step {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (h : StructuredEven OneElementGroup (-ε) Y) :
    StructuredEven OneElementGroup ε ((suspension PlaneSpace).obj Y) := by
  intro A hA
  have := hY.compactSpace
  let S := (suspension PlaneSpace).obj Y
  let R := ContinuousK OneElementGroup Y
  obtain ⟨k, hk⟩ := exists_eq_intCast_point
    (pullContinuousK (baseMap S) continuous_const (bundleCls A))
  -- the reduced class
  let w : reducedContinuousK S := ⟨bundleCls A - k, mem_reducedContinuousK.2 (by
    rw [map_sub, map_intCast, hk, sub_self])⟩
  obtain ⟨y, hy⟩ := (thomEquiv PlaneSpace hY).surjective w
  suffices h1 : ∃ (z : ℤ) (u : R), y.1 = z + 2 * u by
    obtain ⟨z, u, hu⟩ := h1
    obtain ⟨v, rfl⟩ := exists_reduced_eq_add_self y z u hu
    refine ⟨k, (thomEquiv PlaneSpace hY v).1, ?_⟩
    have h2 : bundleCls A - k = (thomEquiv PlaneSpace hY v).1 + (thomEquiv PlaneSpace hY v).1 :=
      congrArg Subtype.val (hy.symm.trans ((thomEquiv PlaneSpace hY).map_add v v))
    rw [← two_mul] at h2
    exact sub_eq_iff_eq_add'.1 h2
  -- the index of the pullback along the Hopf map
  let B := (pull (smashHopf Y) (continuous_smashHopf Y)).obj A
  obtain ⟨F, hF, hF'⟩ := exists_isIndex_polyBundle (UnitSphere HopfSpace) B
  obtain ⟨m, hm⟩ := exists_mul_indexK_bott
  let β := pullLines Y (pullContinuousK lineHopf continuous_lineHopf
    (repBottK OneElementGroup PlaneSpace))
  have h2 : bundleCls B = (k : ContinuousK OneElementGroup (Y × ProjSpace HopfSpace)) +
      pullContinuousK (baseFst OneElementGroup Y (ProjSpace HopfSpace)) continuous_baseFst y.1 *
        β := by
    rw [← pull_smashHopf_thomEquiv hY, hy, ← pull_bundleCls, map_sub, map_intCast, add_sub_cancel]
  have h3 : bundleCls B * m = pullContinuousK (baseFst OneElementGroup Y (ProjSpace HopfSpace))
      continuous_baseFst ((m * k : ℤ) : R) * 1 + pullContinuousK
        (baseFst OneElementGroup Y (ProjSpace HopfSpace)) continuous_baseFst y.1 * (m • β) := by
    rw [h2, map_intCast, zsmul_eq_mul]
    push_cast
    ring
  have h4 := congrArg (indexK (UnitSphere HopfSpace)) h3
  rw [map_add, EquivariantThom.indexK_mul, EquivariantThom.indexK_mul, hm, indexK_one,
    mul_comm (bundleCls B), ← zsmul_eq_mul, map_zsmul, EquivariantThom.indexK_of hF] at h4
  have h5 : ∀ᶠ n : ℕ in atTop, m • (bundleCls (F n) : R) =
      ((m * k : ℤ) : R) * polyInt Y n + y.1 * ((n + 2 : ℕ) : R) := Germ.coe_eq.1 h4
  obtain ⟨n, ⟨hn, δ, hδ, hs, hFn⟩, i, hi⟩ :=
    ((h5.and hF').and_frequently Nat.frequently_odd).exists
  have h6 : (-1 : ℂ) ^ n * ε = -ε := by
    rw [Odd.neg_one_pow ⟨i, hi⟩, neg_one_mul]
  have h7 : IsStructured (-ε) (F n) := by
    rw [hFn, ← h6]
    exact isStructured_polyBundle hε symmetry (hA.pull _ (continuous_smashHopf Y))
      (coordIdem_smashHopf_symmetry A) hδ hs
  obtain ⟨z, u, hu⟩ := h _ h7
  refine ⟨m * z - m * k * ((n + 3).choose 3 : ℕ), m * u - (i + 1 : ℕ) * y.1, ?_⟩
  rw [hu, hi, polyInt, zsmul_eq_mul] at hn
  rw [hi]
  push_cast at hn ⊢
  linear_combination -hn

end Step

/-! ### Spheres -/

section Spheres

theorem finrank_planeSpace : Module.finrank ℝ PlaneSpace = 4 := by
  have h : Module.finrank ℂ PlaneSpace = 2 := finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2)
  rw [finrank_real_of_complex, h]

/-- **The parity of the classes of bundles with a structure over spheres**: the class of a bundle
with a structure of type `(-1)ʳ⁺¹` over the one-point compactification of `ℝ⁴ʳ` has the form
`z + 2 u` with an integer `z`. -/
theorem structuredEven_onePoint (r : ℕ) : StructuredEven OneElementGroup ((-1) ^ (r + 1))
    (OnePoint (TrivialRep OneElementGroup (4 * r))) := by
  induction r with
  | zero =>
    have : Subsingleton (TrivialRep OneElementGroup (4 * 0)) :=
      inferInstanceAs (Subsingleton (Fin 0 → ℝ))
    have : Finite (OnePoint (TrivialRep OneElementGroup (4 * 0))) :=
      inferInstanceAs (Finite (Option (TrivialRep OneElementGroup (4 * 0))))
    rw [zero_add, pow_one]
    exact structuredEven_of_discrete (G := OneElementGroup) _
  | succ r h =>
    let T (n : ℕ) := TrivialRep OneElementGroup n
    have : FiniteDimensional ℝ PlaneSpace := FiniteDimensional.complexToReal _
    let φ : (PlaneSpace × T (4 * r)) ≃ₗ[ℝ] T (4 * (r + 1)) := LinearEquiv.ofFinrankEq _ _ (by
      have h1 (n : ℕ) : Module.finrank ℝ (T n) = n := Module.finrank_fin_fun ℝ (n := n)
      rw [Module.finrank_prod, finrank_planeSpace, h1, h1]
      ring)
    have hs {X Y : Type} [MulAction OneElementGroup X] [MulAction OneElementGroup Y] (f : X → Y)
        (g : OneElementGroup) (x : X) : f (g • x) = g • f x := by
      rw [subsingleton_smul, subsingleton_smul]
    have h1 := h.of_homeomorph (smashZeroSphere OneElementGroup (T (4 * r))) (hs _)
    have h2 := StructuredEven.step (Y := (suspension (T (4 * r))).obj unitZeroSphere)
      (isCompactT2_unitSphere (4 * r)) (ε := (-1) ^ (r + 1 + 1)) (neg_one_pow_eq_or ℂ _)
        (by rwa [pow_succ (-1 : ℂ) (r + 1), mul_neg_one, neg_neg])
    exact (h2.of_homeomorph (sphereSumHomeomorph unitZeroSphere.smul_pt φ) (hs _)).of_homeomorph
      (smashZeroSphere OneElementGroup (T (4 * (r + 1)))).symm (hs _)

end Spheres

end TopComb.RealSphereBundles
