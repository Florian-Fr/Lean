module

public import TopComb.BorelCech.GysinProducts
public import TopComb.Cech.OddSphereProductsSpheres
public import TopComb.Cech.QuaternionGysinUnit
public import TopComb.CechBorel.FixedPointExercises.ComplexProjectiveCohomology
public import TopComb.CechBorel.InvolutionExamples.SkewInvolutions
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Module.Ball.Action
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# The cohomology ring of `SU(3)`

The group `SU(2)` of the unit quaternions acts freely on `SU(3)` by the multiplication from the
right, and the first column gives a homeomorphism of the orbit space and the unit sphere
`S⁵ ⊂ ℂ³`. The Gysin sequence of this action gives the Čech cohomology of `SU(3)`.

* `TopComb.specialUnitaryBlock`: the homomorphism `SU(2) → SU(3)`, `B ↦ diag(1, B)`;
* `TopComb.blockOrbitHomeomorph`: the homeomorphism `SU(3)/SU(2) ≅ S⁵`;
* `TopComb.Cech.cohomology_of_quaternion_action`: the cohomology groups of a compact space with a
  free action of the unit quaternions and orbit space `S⁵`;
* `TopComb.Cech.isOddSphereProduct_specialUnitaryGroup_three`: the ring `Ȟ^*(SU(3); ℤ)` is an
  exterior algebra on generators of the degrees `3` and `5`;
* `TopComb.Cech.isCohomologySphereProduct_specialUnitaryGroup_three`: the same over `ℤ_p`, in the
  form of a cohomology product of two spheres.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.8 (p. 414).
-/

@[expose] public section

noncomputable section

open Matrix Metric Function Module MulAction Set
open scoped Quaternion

namespace TopComb

section Column

/-- The homomorphism `SU(2) → SU(3)`, `B ↦ diag(1, B)`. -/
def specialUnitaryBlock : specialUnitaryGroup (Fin 2) ℂ →* specialUnitaryGroup (Fin 3) ℂ where
  toFun B := ⟨(UnitaryGroup.fromBlocksOne ℂ 1 2 ⟨B.1, B.2.1⟩).1, mem_specialUnitaryGroup_iff.2
    ⟨(UnitaryGroup.fromBlocksOne ℂ 1 2 ⟨B.1, B.2.1⟩).2, by
      rw [UnitaryGroup.coe_fromBlocksOne, det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]
      exact (mem_specialUnitaryGroup_iff.1 B.2).2⟩⟩
  map_one' := by
    have h := congrArg (fun U => U.1) (map_one (UnitaryGroup.fromBlocksOne ℂ 1 2))
    exact Subtype.ext h
  map_mul' A B := by
    have h := congrArg (fun U => U.1) (map_mul (UnitaryGroup.fromBlocksOne ℂ 1 2)
      ⟨A.1, A.2.1⟩ ⟨B.1, B.2.1⟩)
    exact Subtype.ext h

theorem coe_specialUnitaryBlock (B : specialUnitaryGroup (Fin 2) ℂ) :
    (specialUnitaryBlock B).1 = (UnitaryGroup.fromBlocksOne ℂ 1 2 ⟨B.1, B.2.1⟩).1 :=
  rfl

theorem continuous_specialUnitaryBlock : Continuous specialUnitaryBlock :=
  have h : Continuous fun B : specialUnitaryGroup (Fin 2) ℂ =>
      (⟨B.1, B.2.1⟩ : unitaryGroup (Fin 2) ℂ) := continuous_subtype_val.subtype_mk _
  (continuous_subtype_val.comp ((UnitaryGroup.continuous_fromBlocksOne (r := 1) 2).comp
    h)).subtype_mk _

theorem injective_specialUnitaryBlock : Injective specialUnitaryBlock := fun A B h => by
  have h1 : UnitaryGroup.fromBlocksOne ℂ 1 2 ⟨A.1, A.2.1⟩ =
      UnitaryGroup.fromBlocksOne ℂ 1 2 ⟨B.1, B.2.1⟩ :=
    Subtype.ext (congrArg (fun U : specialUnitaryGroup (Fin 3) ℂ => U.1) h)
  exact Subtype.ext (congrArg (fun U : unitaryGroup (Fin 2) ℂ => U.1)
    (UnitaryGroup.fromBlocksOne_injective ℂ 1 h1))

/-- The elements of `SU(3)` that fix the first basis vector are the elements `diag(1, B)`. -/
theorem mem_range_specialUnitaryBlock (A : specialUnitaryGroup (Fin 3) ℂ) :
    (∃ B, specialUnitaryBlock B = A) ↔
      A.1 *ᵥ (Pi.single 0 1 : Fin 3 → ℂ) = Pi.single 0 1 := by
  have h := UnitaryGroup.mem_range_fromBlocksOne_iff (r := 1) (m := 2) (A := ⟨A.1, A.2.1⟩)
  constructor
  · rintro ⟨B, rfl⟩
    exact h.1 ⟨⟨B.1, B.2.1⟩, Subtype.ext (coe_specialUnitaryBlock B).symm⟩ 0
  · intro hA
    obtain ⟨B, hB⟩ := h.2 fun i => by
      rw [Subsingleton.elim i 0]
      exact hA
    have hB' : (UnitaryGroup.fromBlocksOne ℂ 1 2 B).1 = A.1 :=
      congrArg (fun U : unitaryGroup (Fin (1 + 2)) ℂ => U.1) hB
    refine ⟨⟨B.1, mem_specialUnitaryGroup_iff.2 ⟨B.2, ?_⟩⟩,
      Subtype.ext ((coe_specialUnitaryBlock _).trans hB')⟩
    have h1 := congrArg Matrix.det hB'
    rw [UnitaryGroup.coe_fromBlocksOne, det_reindex_self, det_fromBlocks_zero₂₁, det_one,
      one_mul] at h1
    exact h1.trans (mem_specialUnitaryGroup_iff.1 A.2).2

/-- The first basis vector of `ℂ³`. -/
def baseVector : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The first column of an element of `SU(3)`, as a point of the unit sphere `S⁵`. -/
def firstColumn (A : specialUnitaryGroup (Fin 3) ℂ) : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 :=
  UnitaryGroup.toLinearIsometryEquiv (⟨A.1, A.2.1⟩ : unitaryGroup (Fin 3) ℂ) • baseVector

theorem ofLp_firstColumn (A : specialUnitaryGroup (Fin 3) ℂ) :
    (firstColumn A).1.ofLp = A.1 *ᵥ (Pi.single 0 1 : Fin 3 → ℂ) := by
  rw [firstColumn, LinearIsometryEquiv.coe_smul_unitSphere,
    UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

theorem continuous_firstColumn : Continuous firstColumn :=
  UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
    ((continuous_subtype_val.subtype_mk fun A => A.2.1).prodMk continuous_const)

/-- Two elements of `SU(3)` have the same first column if and only if they differ by an element
`diag(1, B)` from the right. -/
theorem firstColumn_eq_iff (A A' : specialUnitaryGroup (Fin 3) ℂ) :
    firstColumn A = firstColumn A' ↔ ∃ B, A' * specialUnitaryBlock B = A := by
  have h : firstColumn A = firstColumn A' ↔
      (A'⁻¹ * A).1 *ᵥ (Pi.single 0 1 : Fin 3 → ℂ) = Pi.single 0 1 := by
    have e : (A'⁻¹ * A).1 *ᵥ (Pi.single 0 1 : Fin 3 → ℂ) =
        A'⁻¹.1 *ᵥ (firstColumn A).1.ofLp := by
      rw [ofLp_firstColumn, mulVec_mulVec]
      rfl
    have e' : A'⁻¹.1 *ᵥ (firstColumn A').1.ofLp = Pi.single 0 1 := by
      rw [ofLp_firstColumn, mulVec_mulVec]
      change (A'⁻¹ * A').1 *ᵥ _ = _
      rw [inv_mul_cancel]
      exact one_mulVec _
    rw [e]
    refine ⟨fun h => h ▸ e', fun h => Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
    have h1 := congrArg (A'.1 *ᵥ ·) (h.trans e'.symm)
    simp only [mulVec_mulVec] at h1
    have h2 : A'.1 * A'⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A')
    rwa [h2, one_mulVec, one_mulVec] at h1
  rw [h, ← mem_range_specialUnitaryBlock]
  exact exists_congr fun B => ⟨fun h => by rw [h, mul_inv_cancel_left], fun h => by
    rw [← h, inv_mul_cancel_left]⟩

/-- Every unit vector of `ℂ³` is the first column of an element of `SU(3)`. -/
theorem surjective_firstColumn : Surjective firstColumn := fun x => by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) baseVector x
  obtain ⟨U, rfl⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective g
  have hdet : star U.1.det * U.1.det = 1 := by
    have := congrArg Matrix.det (mem_unitaryGroup_iff'.1 U.2)
    rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at this
  let d : Fin 3 → ℂ := ![1, star U.1.det, 1]
  have hd : diagonal d ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    ext i
    fin_cases i
    · simp [d]
    · simpa [d] using hdet
    · simp [d]
  refine ⟨⟨U.1 * diagonal d, mem_specialUnitaryGroup_iff.2 ⟨mul_mem U.2 hd, ?_⟩⟩, ?_⟩
  · rw [det_mul, det_diagonal, Fin.prod_univ_three]
    simpa [d, mul_comm] using hdet
  · rw [← hg]
    refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
    rw [ofLp_firstColumn, ← mulVec_mulVec, diagonal_mulVec_single]
    rw [LinearIsometryEquiv.coe_smul_unitSphere, UnitaryGroup.toLinearIsometryEquiv_apply]
    have h0 : d 0 * 1 = 1 := mul_one _
    rw [h0]
    rfl

end Column

section Action

/-- The homomorphism of the unit quaternions onto the subgroup `SU(2)` of `SU(3)`. -/
def quaternionBlock : unitary ℍ[ℝ] →* specialUnitaryGroup (Fin 3) ℂ :=
  specialUnitaryBlock.comp
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.toMulEquiv.toMonoidHom

theorem continuous_quaternionBlock : Continuous quaternionBlock :=
  continuous_specialUnitaryBlock.comp
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.continuous

theorem injective_quaternionBlock : Injective quaternionBlock :=
  injective_specialUnitaryBlock.comp
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.injective

/-- The action of the unit quaternions on `SU(3)`: `q` acts by the multiplication with
`diag(1, q)⁻¹` from the right. -/
@[reducible] def quaternionBlockAction :
    MulAction (unitary ℍ[ℝ]) (specialUnitaryGroup (Fin 3) ℂ) where
  smul q A := A * (quaternionBlock q)⁻¹
  one_smul A := by
    change A * (quaternionBlock 1)⁻¹ = A
    rw [map_one, inv_one, mul_one]
  mul_smul p q A := by
    change A * (quaternionBlock (p * q))⁻¹ = A * (quaternionBlock q)⁻¹ * (quaternionBlock p)⁻¹
    rw [map_mul, _root_.mul_inv_rev, mul_assoc]

attribute [local instance] quaternionBlockAction

theorem quaternionBlock_smul_def (q : unitary ℍ[ℝ]) (A : specialUnitaryGroup (Fin 3) ℂ) :
    q • A = A * (quaternionBlock q)⁻¹ :=
  rfl

theorem continuousSMul_quaternionBlock :
    ContinuousSMul (unitary ℍ[ℝ]) (specialUnitaryGroup (Fin 3) ℂ) :=
  ⟨continuous_snd.mul (continuous_quaternionBlock.comp continuous_fst).inv⟩

theorem quaternionBlock_free (q : unitary ℍ[ℝ]) (A : specialUnitaryGroup (Fin 3) ℂ)
    (h : q • A = A) : q = 1 := by
  rw [quaternionBlock_smul_def, mul_eq_left, inv_eq_one] at h
  exact injective_quaternionBlock (h.trans (map_one _).symm)

/-- **The orbit space `SU(3)/SU(2)`** is homeomorphic to the unit sphere `S⁵` of `ℂ³`; the orbit of
`A` corresponds to the first column of `A`. -/
def blockOrbitHomeomorph :
    orbitRel.Quotient (unitary ℍ[ℝ]) (specialUnitaryGroup (Fin 3) ℂ) ≃ₜ
      sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 :=
  (quotientHomeomorphRangeEq (π := Quotient.mk (orbitRel (unitary ℍ[ℝ]) _))
    isQuotientMap_quotient_mk' firstColumn continuous_firstColumn (fun A A' => by
      rw [firstColumn_eq_iff]
      refine Iff.trans ?_ (Quotient.eq (r := orbitRel _ _)).symm
      rw [orbitRel_apply, mem_orbit_iff]
      constructor
      · rintro ⟨B, rfl⟩
        refine ⟨(Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm B)⁻¹, ?_⟩
        rw [quaternionBlock_smul_def, map_inv, inv_inv]
        change A' * specialUnitaryBlock (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup
          (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm B)) = _
        rw [ContinuousMulEquiv.apply_symm_apply]
      · rintro ⟨q, hq⟩
        refine ⟨Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q⁻¹, ?_⟩
        rw [← hq, quaternionBlock_smul_def, ← map_inv]
        rfl) surjective_firstColumn.range_eq).trans (Homeomorph.Set.univ _)

end Action

namespace Cech

open BorelCech CategoryTheory

section Sphere

universe u v

/-- **The top cohomology of a sphere**: `Ȟᵐ(Sᵐ; M) ≅ M`, `m ≥ 1`, where `Sᵐ` is the unit sphere of
a real inner product space of dimension `m + 1`. -/
theorem nonempty_cohomology_sphere_top {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (hE : finrank ℝ E = m + 1) (hm : m ≠ 0) :
    Nonempty (cohomology PUnit.{1} (sphere (0 : E) 1) ∅ M m ≃ₗ[R] M) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have : Fact (finrank ℝ E = m + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact ⟨((cohomologyIsoOfHomeomorph .rel M (j + 1) (onePointHyperplaneHomeoUnitSphere hv).symm
    preimage_empty).toLinearEquiv.symm.trans (LinearEquiv.ofBijective _
      (bijective_restrictMap_singleton M (OnePoint.infty : OnePoint (Submodule.span ℝ {v})ᗮ)
        j)).symm).trans
    (onePointSphereEquiv M (Submodule.finrank_orthogonal_span_singleton hv0))⟩

end Sphere

section Quaternion

variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P] [MulAction (unitary ℍ[ℝ]) P]
  [ContinuousSMul (unitary ℍ[ℝ]) P] (hfree : ∀ (q : unitary ℍ[ℝ]) (x : P), q • x = x → q = 1)
  (e : orbitRel.Quotient (unitary ℍ[ℝ]) P ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
  {R : Type} [CommRing R] (M : ModuleCat.{0} R)

omit [CompactSpace P] [T2Space P] [ContinuousSMul (unitary ℍ[ℝ]) P] in
include e in
/-- The cohomology of the orbit space. -/
theorem cohomology_orbit_five (i : ℕ) :
    (i = 0 ∨ i = 5 → Nonempty (cohomology PUnit.{1} (orbitRel.Quotient (unitary ℍ[ℝ]) P) ∅ M i
      ≃ₗ[R] M)) ∧ (¬(i = 0 ∨ i = 5) →
        Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient (unitary ℍ[ℝ]) P) ∅ M i)) := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin 3)) := InnerProductSpace.rclikeToReal ℂ _
  have hE : finrank ℝ (EuclideanSpace ℂ (Fin 3)) = 5 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let E := (cohomologyIsoOfHomeomorph .rel M i e (A := ∅) (B := ∅) preimage_empty).toLinearEquiv
  refine ⟨?_, fun h => ?_⟩
  · rintro (rfl | rfl)
    · have : ConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :=
        isConnected_iff_connectedSpace.1 (isConnected_sphere (by
          rw [← finrank_eq_rank, hE]; norm_num) 0 zero_le_one)
      exact ⟨E.symm.trans (nonempty_cohomology_zero_equiv M).some⟩
    · exact ⟨E.symm.trans (nonempty_cohomology_sphere_top M hE (by norm_num)).some⟩
  · have := subsingleton_cohomology_sphere M hE (i := i) (fun h0 => h (Or.inl h0))
      fun h0 => h (Or.inr h0)
    exact E.symm.toEquiv.subsingleton

include hfree e

/-- **The cohomology groups of `SU(3)`**, for every compact Hausdorff space `P` with a free action
of the unit quaternions whose orbit space is homeomorphic to `S⁵`: `Ȟⁿ(P; M) ≅ M` for
`n = 0, 3, 5, 8`, and `Ȟⁿ(P; M) = 0` for all other `n`. -/
theorem cohomology_of_quaternion_action (n : ℕ) :
    (n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 8 → Nonempty (cohomology PUnit.{1} P ∅ M n ≃ₗ[R] M)) ∧
      (¬(n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 8) → Subsingleton (cohomology PUnit.{1} P ∅ M n)) := by
  have hB : Finitistic (orbitRel.Quotient (unitary ℍ[ℝ]) P) := finitistic_of_compactSpace
  have hT := EvenThom.isThomGroup_unitQuaternion.{0, 0} R
  have hH := cohomology_orbit_five e M
  by_cases h3 : n < 3
  · let φ := LinearEquiv.ofBijective _
      ⟨EvenThom.injective_orbitPullback (n := n) M hT hfree hB (by omega),
        EvenThom.surjective_orbitPullback (n := n) M hT hfree hB (by omega)⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : n = 0 := by omega
      exact ⟨φ.symm.trans ((hH 0).1 (Or.inl rfl)).some⟩
    · have := (hH n).2 (by omega)
      exact φ.symm.toEquiv.subsingleton
  obtain ⟨D, E, h1, h2, -⟩ := EvenThom.exists_gysin M hT hfree hB (n - 3) n (by omega)
  by_cases h5 : n = 5
  · subst h5
    obtain ⟨D', E', -, -, h3'⟩ := EvenThom.exists_gysin M hT hfree hB 1 4 (by omega)
    have := (hH 1).2 (by omega)
    have := (hH (5 - 3)).2 (by omega)
    have hi : Injective (EvenThom.orbitPullback (unitary ℍ[ℝ]) P M 5) :=
      (injective_iff_map_eq_zero _).2 fun x hx => by
        obtain ⟨w, rfl⟩ := (h3' x).1 hx
        rw [Subsingleton.elim w 0, map_zero]
    have hs : Surjective (EvenThom.orbitPullback (unitary ℍ[ℝ]) P M 5) := fun y =>
      (h1 y).1 (Subsingleton.elim _ _)
    exact ⟨fun _ => ⟨(LinearEquiv.ofBijective _ ⟨hi, hs⟩).symm.trans
      ((hH 5).1 (Or.inr rfl)).some⟩, fun h => absurd (by omega) h⟩
  have := (hH n).2 (by omega)
  have hi : Injective D := (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨w, rfl⟩ := (h1 x).1 hx
    rw [Subsingleton.elim w 0, map_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (hH (n + 1)).2 (by omega)
    have hs : Surjective D := fun y => (h2 y).1 (Subsingleton.elim _ _)
    exact ⟨(LinearEquiv.ofBijective D ⟨hi, hs⟩).trans ((hH (n - 3)).1 (by omega)).some⟩
  · have := (hH (n - 3)).2 (by omega)
    exact hi.subsingleton

/-- **The product of the generators**: over a field there are classes `x ∈ Ȟ³(P)`, `y ∈ Ȟ⁵(P)` with
`x ∪ y ≠ 0`. The boundary map of the Gysin sequence takes `x` to `1` and `x ∪ π^*b` to `b`. -/
theorem exists_ringCup_ne_zero_of_quaternion_action {k : Type} [Field k] :
    ∃ (x : CohomologyGroup k P 3) (y : CohomologyGroup k P 5),
      ringCup (rfl : 3 + 5 = 8) x y ≠ 0 := by
  have hB : Finitistic (orbitRel.Quotient (unitary ℍ[ℝ]) P) := finitistic_of_compactSpace
  have hT := EvenThom.isThomGroup_unitQuaternion.{0, 0} k
  let N := Smith.fieldCoeff.{0, 0} k
  have hH := cohomology_orbit_five e N
  have : T2Space (orbitRel.Quotient (unitary ℍ[ℝ]) P) := t2Space_orbitRel_quotient
  have hK : IsClosed (∅ : Set (orbitRel.Quotient (unitary ℍ[ℝ]) P)) := isClosed_empty
  have hu := EvenThom.isThom_freeThomClass hT hfree hB hK
  have := (hH 4).2 (by omega)
  obtain ⟨φ⟩ := (hH 5).1 (Or.inr rfl)
  have : Nontrivial N := inferInstanceAs (Nontrivial (ULift k))
  have := φ.toEquiv.nontrivial
  obtain ⟨b, hb⟩ := exists_ne (0 : CohomologyGroup k (orbitRel.Quotient (unitary ℍ[ℝ]) P) 5)
  obtain ⟨x, hx⟩ := (FreeGysin.exact_boundary_eulerCup N hK hu (i := 0) (n := 3) rfl
    (one PUnit.{1} _ k)).1 (Subsingleton.elim _ _)
  refine ⟨x, (FreeGysin.orbitPullback N ∅ 5).hom b, fun h0 => hb ?_⟩
  have h := FreeGysin.boundary_cup hK hu (Smith.smulPairing k N) (rfl : 3 + 5 = 8)
    (rfl : 4 + 0 = 3 + 1) (rfl : 4 + 5 = 8 + 1) (rfl : 0 + 5 = 5) x b
  rw [hx] at h
  refine ((ringCup_one_left _ b).symm.trans h.symm).trans ?_
  exact (congrArg _ h0).trans (map_zero _)

/-- Over a field the total dimension of the cohomology is at most `4`. -/
theorem tsum_rankENat_le_of_quaternion_action {k : Type} [Field k] :
    ∑' j, rankENat k (CohomologyGroup k P j) ≤ 4 := by
  have h := cohomology_of_quaternion_action hfree e (Smith.fieldCoeff.{0, 0} k)
  have hr : ∀ j, rankENat k (CohomologyGroup k P j) ≤
      if j ∈ ({0, 3, 5, 8} : Finset ℕ) then 1 else 0 := fun j => by
    split_ifs with hj
    · obtain ⟨φ⟩ := (h j).1 (by simpa using hj)
      rw [rankENat_congr φ]
      simp [rankENat]
    · have := (h j).2 (by simpa using hj)
      exact (rankENat_eq_zero (k := k) (A := CohomologyGroup k P j)).le
  refine (tsum_le_tsum hr).trans ?_
  rw [tsum_eq_sum (s := ({0, 3, 5, 8} : Finset ℕ)) fun j hj => ite_eq_right hj,
    Finset.sum_congr rfl fun j hj => ite_eq_left hj, Finset.sum_const, nsmul_one]
  norm_num

end Quaternion

section SpecialUnitary

attribute [local instance] quaternionBlockAction

/-- **The cohomology ring of `SU(3)` over `ℤ_p`** is an exterior algebra on generators of the
degrees `3` and `5`. -/
theorem isOddSphereProduct_mod_specialUnitaryGroup_three (p : ℕ) [Fact p.Prime] :
    IsOddSphereProduct (ZMod p) (specialUnitaryGroup (Fin 3) ℂ) ![3, 5] := by
  have := continuousSMul_quaternionBlock
  have hG := cohomology_of_quaternion_action quaternionBlock_free blockOrbitHomeomorph
    (Smith.fieldCoeff.{0, 0} (ZMod p))
  obtain ⟨x, y, hxy⟩ := exists_ringCup_ne_zero_of_quaternion_action quaternionBlock_free
    blockOrbitHomeomorph (k := ZMod p)
  refine isOddSphereProduct_of_prod_ne_zero (fun i => by fin_cases i <;> decide)
    (Fin.cons x (Fin.cons y finZeroElim)) (fun i => ?_) ?_ ?_
  · fin_cases i
    · have := (hG 6).2 (by omega)
      refine (of_mul_of_eq (rfl : 3 + 3 = 6) x x).trans ?_
      rw [Subsingleton.elim (ringCup _ x x) 0, map_zero]
    · have := (hG 10).2 (by omega)
      refine (of_mul_of_eq (rfl : 5 + 5 = 10) y y).trans ?_
      rw [Subsingleton.elim (ringCup _ y y) 0, map_zero]
  · intro h0
    refine hxy (DirectSum.of_injective 8 (Eq.trans ?_ (map_zero _).symm))
    rw [← h0, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    exact (of_mul_of_eq (rfl : 3 + 5 = 8) x y).symm
  · exact tsum_rankENat_le_of_quaternion_action quaternionBlock_free blockOrbitHomeomorph

/-- **The integral cohomology ring of `SU(3)`** is that of `S³ × S⁵`: an exterior algebra on
generators of the degrees `3` and `5`, `SU(3) ∼_ℤ S³ × S⁵` (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.8, p. 414). -/
theorem isOddSphereProduct_specialUnitaryGroup_three :
    IsOddSphereProduct ℤ (specialUnitaryGroup (Fin 3) ℂ) ![3, 5] := by
  have := continuousSMul_quaternionBlock
  have hG := cohomology_of_quaternion_action quaternionBlock_free blockOrbitHomeomorph intCoeff.{0}
  have h1 : Module.Free ℤ intCoeff.{0} := .of_equiv ULift.moduleEquiv.symm
  have h2 : Module.Finite ℤ intCoeff.{0} := .equiv ULift.moduleEquiv.symm
  have hF : ∀ i, Module.Free ℤ (CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) i) ∧
      Module.Finite ℤ (CohomologyGroup ℤ (specialUnitaryGroup (Fin 3) ℂ) i) := fun i => by
    by_cases h : i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 8
    · obtain ⟨φ⟩ := (hG i).1 h
      exact ⟨.of_equiv φ.symm, .equiv φ.symm⟩
    · have := (hG i).2 h
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨h3, h4⟩ := free_finite_directSum hF 9 fun i hi => (hG i).2 (by omega)
  exact isOddSphereProduct_int_of_free (fun i => by fin_cases i <;> decide) fun p _ =>
    isOddSphereProduct_mod_specialUnitaryGroup_three p

/-- **A basis of homogeneous elements**: let `v₀, …, v_{m-1}` be homogeneous elements of different
degrees `d_j` such that `v_j` is a basis of the summand of degree `d_j`, and let the other summands
be zero. Then `v₀, …, v_{m-1}` is a basis of the direct sum. -/
theorem bijective_sum_smul_of_homogeneous {k : Type*} [Field k] {A : ℕ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] {m : ℕ} {d : Fin m → ℕ}
    (hd : Function.Injective d)
    (v : ∀ j, A (d j)) (hv : ∀ j, v j ≠ 0) (hs : ∀ j (w : A (d j)), ∃ c : k, c • v j = w)
    (h0 : ∀ i, i ∉ Set.range d → Subsingleton (A i)) :
    Bijective fun c : Fin m → k => ∑ j, c j • DirectSum.of A (d j) (v j) := by
  let Φ : (Fin m → k) →ₗ[k] DirectSum ℕ A :=
    ∑ j, (LinearMap.toSpanSingleton k _ (DirectSum.of A (d j) (v j))) ∘ₗ LinearMap.proj j
  have hΦ : ∀ c, Φ c = ∑ j, c j • DirectSum.of A (d j) (v j) := fun c => by
    simp [Φ, LinearMap.toSpanSingleton_apply]
  have hb : Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => funext fun j => ?_,
      LinearMap.range_eq_top.1 (eq_top_iff.2 fun x _ => ?_)⟩
    · have h := congrArg (fun x : DirectSum ℕ A => x (d j)) hc
      simp only [hΦ, DirectSum.sum_apply, DirectSum.smul_apply] at h
      rw [Finset.sum_eq_single j, DirectSum.of_eq_same] at h
      · exact (smul_eq_zero.1 h).resolve_right (hv j)
      · intro i _ hij
        rw [DirectSum.of_eq_of_ne _ _ _ fun h => hij (hd h).symm, smul_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    · induction x using DirectSum.induction_on with
      | zero => exact Submodule.zero_mem _
      | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
      | of i w =>
        by_cases hi : i ∈ Set.range d
        · obtain ⟨j, rfl⟩ := hi
          obtain ⟨c, rfl⟩ := hs j w
          refine ⟨Pi.single j c, ?_⟩
          rw [hΦ, Finset.sum_eq_single j, Pi.single_eq_same]
          · exact (DirectSum.of_smul k (d j) c (v j)).symm
          · intro i _ hij
            rw [Pi.single_eq_of_ne hij, zero_smul]
          · exact fun h => absurd (Finset.mem_univ j) h
        · have := h0 i hi
          rw [Subsingleton.elim w 0, map_zero]
          exact Submodule.zero_mem _
  exact (funext hΦ : (Φ : (Fin m → k) → _) = _) ▸ hb

/-- **The cohomology of `SU(3)` over `ℤ_p`** is that of the product `S³ × S⁵`, in the form of
Theorem VII.8.1: `SU(3) ∼_p S³ × S⁵`. -/
theorem isCohomologySphereProduct_specialUnitaryGroup_three (p : ℕ) [Fact p.Prime] :
    IsCohomologySphereProduct (ZMod p) (specialUnitaryGroup (Fin 3) ℂ) 3 5 := by
  have := continuousSMul_quaternionBlock
  have hG := cohomology_of_quaternion_action quaternionBlock_free blockOrbitHomeomorph
    (Smith.fieldCoeff.{0, 0} (ZMod p))
  obtain ⟨x, y, hxy⟩ := exists_ringCup_ne_zero_of_quaternion_action quaternionBlock_free
    blockOrbitHomeomorph (k := ZMod p)
  let A := CohomologyGroup (ZMod p) (specialUnitaryGroup (Fin 3) ℂ)
  have h1 : (one PUnit.{1} _ (ZMod p) : A 0) ≠ 0 := fun h => hxy (by
    rw [← ringCup_one_left (zero_add 8) (ringCup (rfl : 3 + 5 = 8) x y), h, map_zero,
      LinearMap.zero_apply])
  have hx : x ≠ 0 := fun h => hxy (by rw [h, map_zero, LinearMap.zero_apply])
  have hy : y ≠ 0 := fun h => hxy (by rw [h, map_zero])
  have hs : ∀ i, (i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 8) → ∀ v : A i, v ≠ 0 → ∀ w : A i,
      ∃ c : ZMod p, c • v = w := fun i hi v hv w => by
    obtain ⟨φ⟩ := (hG i).1 hi
    let ψ : A i ≃ₗ[ZMod p] ZMod p := φ.trans ULift.moduleEquiv
    have hψ : ψ v ≠ 0 := fun h => hv (ψ.map_eq_zero_iff.1 h)
    exact ⟨ψ w / ψ v, ψ.injective (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hψ])⟩
  let v : ∀ j, A ((![0, 3, 5, 8] : Fin 4 → ℕ) j) := Fin.cons (one PUnit.{1} _ (ZMod p))
    (Fin.cons x (Fin.cons y (Fin.cons (ringCup (rfl : 3 + 5 = 8) x y) finZeroElim)))
  have hb := bijective_sum_smul_of_homogeneous (k := ZMod p) (A := A) (d := ![0, 3, 5, 8])
    (by decide) v (fun j => by
      fin_cases j
      exacts [h1, hx, hy, hxy]) (fun j => hs _ (by fin_cases j <;> decide) _ (by
      fin_cases j
      exacts [h1, hx, hy, hxy])) (fun i hi => (hG i).2 fun h => hi (by
      rcases h with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]))
  refine ⟨x, y, ?_, ?_, ?_⟩
  · refine (congrArg Bijective (funext fun c => Finset.sum_congr rfl fun j _ => ?_)).mpr hb
    fin_cases j
    · rfl
    · rfl
    · rfl
    · exact congrArg (c 3 • ·) (of_mul_of_eq (rfl : 3 + 5 = 8) x y)
  · have := (hG 6).2 (by omega)
    refine (of_mul_of_eq (rfl : 3 + 3 = 6) x x).trans ?_
    rw [Subsingleton.elim (ringCup _ x x) 0, map_zero]
    rfl
  · have := (hG 10).2 (by omega)
    refine (of_mul_of_eq (rfl : 5 + 5 = 10) y y).trans ?_
    rw [Subsingleton.elim (ringCup _ y y) 0, map_zero]
    rfl

end SpecialUnitary

end Cech

end TopComb
