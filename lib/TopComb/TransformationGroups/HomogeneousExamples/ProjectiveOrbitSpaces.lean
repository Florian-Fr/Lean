module

public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction
public import TauCeti.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Projective spaces as orbit spaces of free actions

T. tom Dieck, *Transformation Groups*, I(2.7). Let `E` be a finite-dimensional normed space over
`𝕜 = ℝ` or `ℂ`. The scalars of norm one act freely on the unit sphere of `E`, with orbit space the
space `ℙ 𝕜 E` of lines (`TopComb.sphereOrbitSpaceHomeomorph`); for `𝕜 = ℝ` these scalars are
`{1, -1}` (`TopComb.antipodalOrbitSpaceHomeomorph`, stated for the group `ℤˣ`). The units `Kˣ` of a
field act freely on the nonzero vectors of a vector space `V`, with orbit space `ℙ K V`
(`TopComb.nonzeroOrbitSpaceHomeomorph`). TauCeti has the homeomorphisms of the spheres of `ℝⁿ⁺¹` and
`ℂⁿ⁺¹` for its own models `RealProjectiveSpace n` and `ComplexProjectiveSpace n`.
-/

@[expose] public section

open MulAction Metric Topology
open scoped LinearAlgebra.Projectivization

namespace TopComb

/-- The scalars of norm one act freely on the unit sphere of a normed space: if `z x = x` for one
point `x`, then `z = 1`. -/
theorem eq_one_of_sphere_smul_eq {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (z : sphere (0 : 𝕜) 1) (x : sphere (0 : E) 1)
    (h : z • x = x) : z = 1 := by
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x
  have h' : (z : 𝕜) • (x : E) = (1 : 𝕜) • (x : E) := by
    rw [one_smul]
    exact congrArg Subtype.val h
  exact Subtype.ext (smul_left_injective 𝕜 hx h')

section Sphere

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The line spanned by a unit vector. -/
def lineOfSphere (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : sphere (0 : E) 1) : ℙ 𝕜 E :=
  Projectivization.mk 𝕜 (x : E) (ne_zero_of_mem_sphere one_ne_zero x)

/-- Every line is spanned by a unit vector. -/
theorem lineOfSphere_surjective : Function.Surjective (lineOfSphere 𝕜 : sphere (0 : E) 1 → _) :=
  fun p => by
    obtain ⟨v, hv, h1, rfl⟩ := Projectivization.exists_norm_eq_one_mk_eq p
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩

/-- Two unit vectors span the same line exactly if they differ by a scalar of norm one. -/
theorem lineOfSphere_eq_iff (x y : sphere (0 : E) 1) :
    lineOfSphere 𝕜 x = lineOfSphere 𝕜 y ↔ ∃ z : sphere (0 : 𝕜) 1, z • y = x := by
  rw [lineOfSphere, lineOfSphere, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have hn : ‖a‖ = 1 := by
      simpa [norm_smul, norm_eq_of_mem_sphere] using congrArg norm ha
    exact ⟨⟨a, mem_sphere_zero_iff_norm.2 hn⟩, Subtype.ext ha⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, congrArg Subtype.val hz⟩

variable [FiniteDimensional 𝕜 E]

/-- If the orbits of a group action on the unit sphere of `E` are the sets of unit vectors on a
line, then the orbit space is the projective space of `E`. -/
noncomputable def orbitSpaceHomeomorphOfLines {H : Type*} [Group H] [MulAction H (sphere (0 : E) 1)]
    (h : ∀ x y : sphere (0 : E) 1, orbitRel H _ x y ↔ lineOfSphere 𝕜 x = lineOfSphere 𝕜 y) :
    orbitRel.Quotient H (sphere (0 : E) 1) ≃ₜ ℙ 𝕜 E :=
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : CompactSpace (orbitRel.Quotient H (sphere (0 : E) 1)) := Quotient.compactSpace
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift (lineOfSphere 𝕜) fun x y hxy => (h x y).1 hxy)
      ⟨by
        rintro ⟨x⟩ ⟨y⟩ hxy
        exact Quotient.sound ((h x y).2 hxy), fun p => by
        obtain ⟨x, rfl⟩ := lineOfSphere_surjective p
        exact ⟨Quotient.mk _ x, rfl⟩⟩)
    ((Projectivization.continuous_mk continuous_subtype_val _).quotient_lift _)

/-- **Projective space as the orbit space of the sphere** (tom Dieck, *Transformation Groups*,
I(2.7)): for `𝕜 = ℝ` or `ℂ`, the orbit space of the action of the scalars of norm one on the unit
sphere of `E` is the space of lines `ℙ 𝕜 E`. -/
noncomputable def sphereOrbitSpaceHomeomorph :
    orbitRel.Quotient (sphere (0 : 𝕜) 1) (sphere (0 : E) 1) ≃ₜ ℙ 𝕜 E :=
  orbitSpaceHomeomorphOfLines fun x y => by
    rw [lineOfSphere_eq_iff, orbitRel_apply, mem_orbit_iff]

/-- The homeomorphism sends the orbit of a unit vector to the line which it spans. -/
theorem sphereOrbitSpaceHomeomorph_mk (x : sphere (0 : E) 1) :
    sphereOrbitSpaceHomeomorph (𝕜 := 𝕜) (Quotient.mk _ x) = lineOfSphere 𝕜 x :=
  rfl

end Sphere

section Antipodal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Real projective space as the orbit space of the antipodal action** (tom Dieck,
*Transformation Groups*, I(2.7)): the orbit space of the unit sphere of `E` under the group
`ℤˣ = {1, -1}` is the space of lines in `E`. -/
noncomputable def antipodalOrbitSpaceHomeomorph :
    orbitRel.Quotient ℤˣ (sphere (0 : E) 1) ≃ₜ ℙ ℝ E :=
  orbitSpaceHomeomorphOfLines fun x y => by
    rw [lineOfSphere_eq_iff, orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨TauCeti.Sphere.intUnitsToUnitSphere u, Subtype.ext (by simp)⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      rcases eq_or_eq_neg_of_abs_eq (mem_sphere_zero_iff_norm.1 hz) with rfl | rfl
      · exact ⟨1, Subtype.ext (by simp)⟩
      · exact ⟨-1, Subtype.ext (by simp)⟩

/-- The homeomorphism sends the pair `{x, -x}` to the line spanned by `x`. -/
theorem antipodalOrbitSpaceHomeomorph_mk (x : sphere (0 : E) 1) :
    antipodalOrbitSpaceHomeomorph (Quotient.mk _ x) = lineOfSphere ℝ x :=
  rfl

end Antipodal

section Nonzero

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The units of a field act freely on the nonzero vectors. -/
theorem eq_one_of_units_smul_eq (z : Kˣ) (x : {v : V // v ≠ 0}) (h : z • x = x) : z = 1 := by
  have h' : (z : K) • (x : V) = (1 : K) • (x : V) := by
    rw [one_smul]
    exact congrArg Subtype.val h
  exact Units.ext (smul_left_injective K x.2 h')

variable [TopologicalSpace V]

/-- The orbit space of the action of `Kˣ` on the nonzero vectors of `V` is the space of lines
`ℙ K V`: the orbit of `v` corresponds to the line spanned by `v`. -/
def nonzeroOrbitSpaceHomeomorph :
    orbitRel.Quotient Kˣ {v : V // v ≠ 0} ≃ₜ ℙ K V :=
  Homeomorph.Quotient.congrRight fun x y => Units.orbitRel_nonZero_iff K V x y

/-- The homeomorphism sends the orbit of a nonzero vector to the line which it spans. -/
theorem nonzeroOrbitSpaceHomeomorph_mk (v : V) (hv : v ≠ 0) :
    nonzeroOrbitSpaceHomeomorph (Quotient.mk (orbitRel Kˣ {v : V // v ≠ 0}) ⟨v, hv⟩) =
      Projectivization.mk K v hv :=
  rfl

end Nonzero

end TopComb
