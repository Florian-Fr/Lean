module

public import TopComb.MetricThickening.CriticalSphere.SimplexRotations
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# The simplex parameter space as a homogeneous space

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Finset Topology
open scoped Classical RealInnerProductSpace ContinuousMap

namespace TopComb.CriticalSphere.RegularFrame

variable {n : ℕ}

def rotationToOrthogonal (n : ℕ) : Rotation n →* Matrix.orthogonalGroup (Fin (n+1)) ℝ where
  toFun g := ⟨g.1, (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def rotationIsometry (g : Rotation n) : SphereAmbient n →ₗᵢ[ℝ] SphereAmbient n where
  toLinearMap := Matrix.toEuclideanLin g.1
  norm_map' := fun x => ContinuousLinearMap.norm_map_of_mem_unitary
    (orthogonalOp_mem_unitary (rotationToOrthogonal n) g) x

def rotatePoint (g : Rotation n) (x : AngSphere (SphereAmbient n)) :
    AngSphere (SphereAmbient n) := AngSphere.map (rotationIsometry g) x

@[simp] theorem coe_rotatePoint (g : Rotation n) (x : AngSphere (SphereAmbient n)) :
    (rotatePoint g x : SphereAmbient n) = Matrix.toEuclideanLin g.1 (x : SphereAmbient n) := rfl

theorem rotatePoint_mul (g h : Rotation n) (x : AngSphere (SphereAmbient n)) :
    rotatePoint (g * h) x = rotatePoint g (rotatePoint h x) := by
  apply AngSphere.ext
  simp only [coe_rotatePoint]
  change Matrix.toEuclideanLin (g.1 * h.1) _ = _
  rw [toEuclideanLin_mul]
  rfl

@[simp] theorem rotatePoint_one (x : AngSphere (SphereAmbient n)) : rotatePoint 1 x = x := by
  apply AngSphere.ext
  rw [coe_rotatePoint]
  change Matrix.toEuclideanLin 1 (x : SphereAmbient n) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

theorem continuous_rotatePoint_fixed (x : AngSphere (SphereAmbient n)) :
    Continuous (fun g : Rotation n => rotatePoint g x) := by
  have h : Continuous (rotationToOrthogonal n) := continuous_subtype_val.subtype_mk _
  have h' := (continuous_orthogonalOp (rotationToOrthogonal n) h).clm_apply
    (continuous_const (y := (x : SphereAmbient n)))
  exact AngSphere.homeomorph.symm.continuous.comp (h'.subtype_mk _)

theorem sphereMean_rotatePoint (g : Rotation n)
    (μ : FiniteProbability (AngSphere (SphereAmbient n))) :
    sphereMean (μ.map (rotatePoint g)) = Matrix.toEuclideanLin g.1 (sphereMean μ) := by
  rw [sphereMean, FiniteProbability.weights_map, Finsupp.sum_mapDomain_index
    (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
  simp [sphereMean, Finsupp.sum, map_sum, map_smul]

/-- A rotation maps uniform regular simplex laws to uniform regular simplex laws. -/
def rotateLaw (g : Rotation n) (μ : zeroMeanLaws (SphereAmbient n)) :
    zeroMeanLaws (SphereAmbient n) := by
  have hg := AngSphere.isometry_map (rotationIsometry g)
  refine ⟨⟨μ.1.1.map (rotatePoint g), ?_⟩, ?_⟩
  · rw [FiniteProbability.support_map]
    refine ⟨μ.1.2.1.image _, ?_⟩
    intro x hx y hy
    change x ∈ μ.1.1.weights.support.image (rotatePoint g) at hx
    change y ∈ μ.1.1.weights.support.image (rotatePoint g) at hy
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp hy
    rw [← hux, ← hvy]
    exact (hg.dist_eq u v).trans_le (μ.1.2.2 u hu v hv)
  · change sphereMean (μ.1.1.map (rotatePoint g)) = 0
    rw [sphereMean_rotatePoint, show sphereMean μ.1.1 = 0 from μ.2, map_zero]

@[simp] theorem rotateLaw_mul (g h : Rotation n) (μ : zeroMeanLaws (SphereAmbient n)) :
    rotateLaw (g * h) μ = rotateLaw g (rotateLaw h μ) := by
  apply Subtype.ext
  apply Subtype.ext
  change μ.1.1.map (rotatePoint (g * h)) = (μ.1.1.map (rotatePoint h)).map (rotatePoint g)
  rw [FiniteProbability.map_map]
  exact congrArg (fun f => μ.1.1.map f) (funext (rotatePoint_mul g h))

@[simp] theorem rotateLaw_one (μ : zeroMeanLaws (SphereAmbient n)) : rotateLaw 1 μ = μ := by
  apply Subtype.ext
  apply Subtype.ext
  change μ.1.1.map (rotatePoint 1) = μ.1.1
  rw [show rotatePoint (1 : Rotation n) = id from funext rotatePoint_one]
  exact FiniteProbability.map_id _

theorem continuous_rotateLaw_fixed (μ : zeroMeanLaws (SphereAmbient n)) :
    Continuous (fun g : Rotation n => rotateLaw g μ) := by
  rw [continuous_iff_continuousAt]
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun h : Rotation n =>
      μ.1.1.linearExt (fun x => dist (rotatePoint h x) (rotatePoint g x))) := by
    unfold FiniteProbability.linearExt Finsupp.sum
    exact continuous_finsetSum _ fun x _ =>
      continuous_const.mul ((continuous_rotatePoint_fixed x).dist continuous_const)
  have he : μ.1.1.linearExt (fun x => dist (rotatePoint g x) (rotatePoint g x)) = 0 := by simp
  have h := (hc.continuousAt (x := g)).tendsto
  rw [he] at h
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun h => FiniteProbability.dist_map_map_le (rotatePoint h) (rotatePoint g) μ.1.1) h

/-- A zero-mean law is determined by its simplex support. -/
theorem zeroMean_eq_of_support_eq {μ ν : zeroMeanLaws (SphereAmbient n)}
    (h : μ.1.1.weights.support = ν.1.1.weights.support) : μ = ν := by
  have hd : 0 < Module.finrank ℝ (SphereAmbient n) := by simp [SphereAmbient]
  have hr := isRegularSphereSimplex_of_mem_zeroMeanLaws hd μ.2
  apply Subtype.ext
  apply Subtype.ext
  apply FiniteProbability.ext
  ext x
  by_cases hx : x ∈ μ.1.1.weights.support
  · rw [weights_of_regular_support hd hr _ (by rfl) hx,
      weights_of_regular_support hd hr _ h.symm.le hx,
      show sphereMean μ.1.1 = 0 from μ.2, show sphereMean ν.1.1 = 0 from ν.2]
  · exact (Finsupp.notMem_support_iff.mp hx).trans (Finsupp.notMem_support_iff.mp (h ▸ hx)).symm

@[simp] theorem support_rotateLaw (g : Rotation n) (μ : zeroMeanLaws (SphereAmbient n)) :
    (rotateLaw g μ).1.1.weights.support = μ.1.1.weights.support.image (rotatePoint g) :=
  FiniteProbability.support_map _ _

/-- An enumeration of the support of a zero-mean law at the critical radius. -/
def lawLabel (μ : zeroMeanLaws (SphereAmbient n)) : Vertices n ≃ μ.1.1.weights.support := by
  have hr := isRegularSphereSimplex_of_mem_zeroMeanLaws (by simp [SphereAmbient]) μ.2
  have hc : μ.1.1.weights.support.card = n + 2 := by simpa [SphereAmbient, Nat.add_assoc] using hr.1
  exact (finCongr hc.symm).trans (Finset.equivFin _).symm

theorem image_lawLabel (μ : zeroMeanLaws (SphereAmbient n)) :
    Finset.univ.image (fun i : Vertices n => (lawLabel μ i : AngSphere (SphereAmbient n))) =
      μ.1.1.weights.support := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i,h⟩ => h ▸ (lawLabel μ i).2,
    fun hx => ⟨(lawLabel μ).symm ⟨x,hx⟩, by simp⟩⟩

/-- Label any regular simplex by enumerating the support of its uniform law. -/
def frameOfLaw (μ : zeroMeanLaws (SphereAmbient n)) : RegularFrame n :=
  ⟨fun i => lawLabel μ i, fun i j h => (lawLabel μ).injective (Subtype.ext h),
    (image_lawLabel μ).symm ▸
      isRegularSphereSimplex_of_mem_zeroMeanLaws (by simp [SphereAmbient]) μ.2⟩

@[simp] theorem image_frameOfLaw (μ : zeroMeanLaws (SphereAmbient n)) :
    Finset.univ.image (frameOfLaw μ).vertex = μ.1.1.weights.support :=
  image_lawLabel μ

/-- Every full regular simplex is the rotation of the reference simplex. -/
theorem rotateLaw_reference_surjective (n : ℕ) :
    Function.Surjective (fun g : Rotation n => rotateLaw g (referenceUniformLaw n)) := by
  intro μ
  let b := reference n
  let c := frameOfLaw μ
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Vertices n), (frameMatrix b c σ).det = 1 := by
    rcases det_frameMatrix_eq b c 1 with h | h
    · exact ⟨1,h⟩
    · let τ : Equiv.Perm (Vertices n) := Equiv.swap 0 1
      have ht : (frameMatrix b b τ).det = -1 := by
        rw [det_frameMatrix, det_frameMap_perm, Equiv.Perm.sign_swap (by
          intro he
          have := congrArg Fin.val he
          simp at this : (0 : Fin (n+2)) ≠ 1)]
        norm_num
      refine ⟨τ, ?_⟩
      have hh := frameMatrix_mul b b c 1 τ
      rw [one_mul] at hh
      rw [← hh, Matrix.det_mul, h, ht]
      norm_num
  let g : Rotation n := ⟨frameMatrix b c σ, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨frameMatrix_mem_orthogonal b c σ,hσ⟩⟩
  refine ⟨g, zeroMean_eq_of_support_eq ?_⟩
  have h (i : Vertices n) : rotatePoint g (b.vertex i) = c.vertex (σ i) := by
    apply AngSphere.ext
    rw [coe_rotatePoint]
    change Matrix.toEuclideanLin (frameMatrix b c σ) (b.ambient i) = c.ambient (σ i)
    rw [toEuclideanLin_frameMatrix, frameMap_vertex]
  rw [support_rotateLaw]
  change (regularUniformLawOfFace _ _ _ _).1.1.weights.support.image _ = _
  rw [support_regularUniformLawOfFace, ← image_frameOfLaw μ]
  change (Finset.univ.image b.vertex).image (rotatePoint g) = Finset.univ.image c.vertex
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, h]
  exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩, fun ⟨i,hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

theorem mem_simplexRotationGroup_iff (g : Rotation n) :
    g ∈ simplexRotationGroup n ↔ rotateLaw g (referenceUniformLaw n) = referenceUniformLaw n := by
  let b := reference n
  have hu : (referenceUniformLaw n).1.1.weights.support = Finset.univ.image b.vertex :=
    support_regularUniformLawOfFace _ _ _ _
  constructor
  · rintro ⟨σ,rfl⟩
    apply zeroMean_eq_of_support_eq
    rw [support_rotateLaw, hu, Finset.image_image]
    have hh (i : Vertices n) :
        rotatePoint (alternatingRotation n σ) (b.vertex i) = b.vertex (σ.1 i) := by
      apply AngSphere.ext
      rw [coe_rotatePoint]
      change Matrix.toEuclideanLin (frameMatrix b b σ) (b.ambient i) = b.ambient (σ.1 i)
      rw [toEuclideanLin_frameMatrix, frameMap_vertex]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hh]
    exact ⟨fun ⟨i,hi⟩ => ⟨σ.1 i,hi⟩, fun ⟨i,hi⟩ => ⟨σ.1.symm i, by simpa using hi⟩⟩
  · intro h
    have hs := congrArg (fun μ : zeroMeanLaws (SphereAmbient n) => μ.1.1.weights.support) h
    rw [support_rotateLaw, hu] at hs
    have he (i : Vertices n) : ∃ j, b.vertex j = rotatePoint g (b.vertex i) := by
      have hh : rotatePoint g (b.vertex i) ∈ (Finset.univ.image b.vertex).image (rotatePoint g) :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hs] at hh
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hh
      exact ⟨j,hj⟩
    let f (i : Vertices n) := (he i).choose
    have hf (i : Vertices n) : b.vertex (f i) = rotatePoint g (b.vertex i) := (he i).choose_spec
    have hfi : Function.Injective f := by
      intro i j hij
      apply b.injective_vertex
      apply (AngSphere.isometry_map (rotationIsometry g)).injective
      change rotatePoint g (b.vertex i) = rotatePoint g (b.vertex j)
      rw [← hf i, ← hf j, hij]
    let σ : Equiv.Perm (Vertices n) := Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩
    have hM : frameMatrix b b σ = g.1 := by
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_frameMatrix]
      apply frameMap_ext b
      intro i
      rw [frameMap_vertex]
      exact congrArg (fun x : AngSphere (SphereAmbient n) => (x : SphereAmbient n)) (hf i)
    have hd := congrArg Matrix.det hM
    rw [det_frameMatrix, det_frameMap_perm, (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2] at hd
    have hs' : Equiv.Perm.sign σ = 1 := by
      apply Units.ext
      change ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1
      exact_mod_cast hd
    exact ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hs'⟩, Subtype.ext hM⟩

theorem rotationOrbit_eq_iff (g h : Rotation n) :
    rotateLaw g (referenceUniformLaw n) = rotateLaw h (referenceUniformLaw n) ↔
      g⁻¹ * h ∈ simplexRotationGroup n := by
  rw [mem_simplexRotationGroup_iff]
  constructor
  · intro he
    rw [rotateLaw_mul, ← he, ← rotateLaw_mul, inv_mul_cancel, rotateLaw_one]
  · intro he
    have hh := congrArg (rotateLaw g) he
    rw [← rotateLaw_mul, mul_inv_cancel_left] at hh
    exact hh.symm

theorem compactSpace_rotation (n : ℕ) : CompactSpace (Rotation n) := by
  apply isCompact_iff_compactSpace.mp
  let F := Fin (n+1)
  let s : Set (Matrix F F ℝ) := {A | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1}
  have hs : IsCompact s :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  have hclosed : IsClosed {A : Matrix F F ℝ | A ∈ Matrix.specialOrthogonalGroup F ℝ} := by
    simp only [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
      Set.ofPred_and]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine hs.of_isClosed_subset hclosed ?_
  intro A hA i j
  have hh := congrArg (fun M : Matrix F F ℝ => M i i)
    ((Matrix.mem_orthogonalGroup_iff F ℝ).mp ((Matrix.mem_specialOrthogonalGroup_iff.mp hA).1))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at hh
  have hle := Finset.single_le_sum (f := fun k => A i k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hh] at hle
  exact ⟨by nlinarith, by nlinarith⟩

/-- (SO(n+1)/A_{n+2}), with the alternating group embedded by its action on the reference
simplex. -/
abbrev SimplexRotationQuotient (n : ℕ) := Rotation n ⧸ simplexRotationGroup n

/-- The rotation quotient parameterizes the uniform laws on inscribed regular simplices. -/
def simplexModuliHomeomorph (n : ℕ) :
    SimplexRotationQuotient n ≃ₜ zeroMeanLaws (SphereAmbient n) := by
  letI := compactSpace_rotation n
  let f : SimplexRotationQuotient n → zeroMeanLaws (SphereAmbient n) :=
    Quotient.lift (fun g : Rotation n => rotateLaw g (referenceUniformLaw n))
      (fun g h hh => (rotationOrbit_eq_iff g h).mpr (QuotientGroup.leftRel_apply.mp hh))
  have hb : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro g h hh
      exact QuotientGroup.eq.mpr ((rotationOrbit_eq_iff g h).mp hh)
    · intro μ
      obtain ⟨g,hg⟩ := rotateLaw_reference_surjective n μ
      exact ⟨(g : SimplexRotationQuotient n),hg⟩
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (continuous_rotateLaw_fixed (referenceUniformLaw n))
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

end TopComb.CriticalSphere.RegularFrame
