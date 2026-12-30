module

public import TopComb.Rips.Plateau.Basic
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# The Hausdorff metric on inscribed regular simplices

In Section 1 of arXiv:2612.10355 (S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the
Vietoris–Rips Coindex of Spheres*) a point of `F_m` is the vertex set of a regular `(m+1)`-simplex
inscribed in `S^m`, and the topology of `F_m` is given by the Hausdorff distance between vertex
sets. In this library `F_m` is the space `SimplexSpace m` of the uniform measures on these vertex
sets, with the Wasserstein metric. The two spaces are homeomorphic, and the homeomorphism is odd.

* `VertexSetSpace m` is the set of these vertex sets in Mathlib's space `NonemptyCompacts` of the
  sphere with its geodesic metric; the metric is the Hausdorff distance (`dist_vertexSetSpace`). The
  involution is `P ↦ -P` (`coe_neg_one_smul_vertexSetSpace`).
* `simplexSpaceHomeomorph m : SimplexSpace m ≃ₜ VertexSetSpace m` maps a measure to its support, and
  `simplexSpaceHomeomorph_smul` states that it is equivariant.
* `rotationQuotientHomeomorph m : SO(m+1)/A_{m+2} ≃ₜ VertexSetSpace m` is the identification of
  Section 2.2 of the paper, by rotations of one reference simplex.
* `euclideanVertexSetHomeomorph m` is the homeomorphism of `VertexSetSpace m` with the space of the
  same sets with the Hausdorff distance of `ℝ^{m+1}`. So the geodesic and the Euclidean distance on
  the sphere give the same topology on `F_m`.

The support of a rotated simplex is a continuous function of the rotation, since the set of values
of a finite family is a 1-Lipschitz function of the family
(`NonemptyCompacts.lipschitzWith_ofRange`). The rotation group is compact and maps onto
`SimplexSpace m`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace Metric Set TopComb.Discontinuity TopComb.AlexandrovSpaces
open TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame

namespace TopComb

/-! ### The set of values of a finite family -/

/-- The set of values of a finite nonempty family, as a nonempty compact set. -/
def NonemptyCompacts.ofRange {ι X : Type*} [Finite ι] [Nonempty ι] [TopologicalSpace X]
    (x : ι → X) : NonemptyCompacts X :=
  ⟨⟨range x, (finite_range x).isCompact⟩, range_nonempty x⟩

@[simp] theorem NonemptyCompacts.coe_ofRange {ι X : Type*} [Finite ι] [Nonempty ι]
    [TopologicalSpace X] (x : ι → X) :
    (NonemptyCompacts.ofRange x : Set X) = range x := rfl

/-- The Hausdorff distance between the sets of values of two families is at most the largest
distance between corresponding points. -/
theorem NonemptyCompacts.lipschitzWith_ofRange {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace X] : LipschitzWith 1 (NonemptyCompacts.ofRange : (ι → X) → NonemptyCompacts X) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨y i, mem_range_self i, dist_le_pi_dist x y i⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨x i, mem_range_self i, (dist_comm _ _).trans_le (dist_le_pi_dist x y i)⟩

namespace Rips.Plateau

/-! ### The support map -/

section Support

variable {m : ℕ} {Y : Type*} [MetricSpace Y] {φ : AngSphere (SphereAmbient m) → Y}

/-- The image of the vertex set of a simplex under a map `φ` of the sphere to a metric space. -/
def vertexImage (φ : AngSphere (SphereAmbient m) → Y) (P : SimplexSpace m) : NonemptyCompacts Y :=
  ⟨⟨φ '' P.1.1.weights.support, (P.1.1.weights.support.finite_toSet.image φ).isCompact⟩,
    (Finset.coe_nonempty.mpr P.1.1.support_nonempty).image φ⟩

@[simp] theorem coe_vertexImage (P : SimplexSpace m) :
    (vertexImage φ P : Set Y) = φ '' P.1.1.weights.support := rfl

theorem injective_vertexImage (hi : Function.Injective φ) :
    Function.Injective (vertexImage (m := m) φ) := fun _ _ h =>
  zeroMean_eq_of_support_eq (Finset.coe_injective (hi.image_injective (congrArg SetLike.coe h)))

theorem continuous_vertexImage (hφ : Continuous φ) : Continuous (vertexImage (m := m) φ) := by
  classical
  have := compactSpace_rotation m
  let q (g : Rotation m) : SimplexSpace m := rotateLaw g (referenceUniformLaw m)
  have hq : Topology.IsQuotientMap q :=
    .of_surjective_continuous (rotateLaw_reference_surjective m) (continuous_rotateLaw_fixed _)
  rw [hq.continuous_iff]
  let s := (referenceUniformLaw m).1.1.weights.support
  have : Nonempty s := (referenceUniformLaw m).1.1.support_nonempty.to_subtype
  have h : vertexImage φ ∘ q =
      fun g => NonemptyCompacts.ofRange fun x : s => φ (rotatePoint g x) := by
    refine funext fun g => TopologicalSpace.NonemptyCompacts.ext ?_
    rw [Function.comp_apply, coe_vertexImage, NonemptyCompacts.coe_ofRange, support_rotateLaw,
      Finset.coe_image, image_image, image_eq_range]
    rfl
  rw [h]
  exact NonemptyCompacts.lipschitzWith_ofRange.continuous.comp
    (continuous_pi fun x => hφ.comp (continuous_rotatePoint_fixed x.1))

/-- The homeomorphism from `F_m` to a set of nonempty compact sets whose elements are the images of
the vertex sets of the inscribed regular simplices under a continuous injective map. -/
def vertexImageHomeomorph (hφ : Continuous φ) (hi : Function.Injective φ)
    (S : Set (NonemptyCompacts Y))
    (hS : ∀ K, K ∈ S ↔ ∃ s : Finset (AngSphere (SphereAmbient m)),
      IsRegularSphereSimplex s ∧ (K : Set Y) = φ '' s) : SimplexSpace m ≃ₜ S :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun P => ⟨vertexImage φ P, (hS _).mpr ⟨_, isRegularSphereSimplex_support P, rfl⟩⟩)
      ⟨fun _ _ h => injective_vertexImage hi (congrArg Subtype.val h), fun K => by
        obtain ⟨s, hs, hK⟩ := (hS K.1).mp K.2
        refine ⟨(simplexSpaceEquiv m).symm ⟨s, hs⟩,
          Subtype.ext (TopologicalSpace.NonemptyCompacts.ext ?_)⟩
        rw [coe_vertexImage, ← coe_simplexSpaceEquiv, Equiv.apply_symm_apply, hK]⟩)
    ((continuous_vertexImage hφ).subtype_mk _)

end Support

/-! ### The geodesic metric -/

/-- The space `F_m` of Section 1 of arXiv:2612.10355: the vertex sets of the regular
`(m+1)`-simplices inscribed in `S^m`, in the space of nonempty compact subsets of `S^m` with the
Hausdorff distance of the geodesic metric. The Euclidean metric gives the same topology, see
`euclideanVertexSetHomeomorph`. -/
def VertexSetSpace (m : ℕ) : Set (NonemptyCompacts (AngSphere (SphereAmbient m))) :=
  {K | ∃ s : Finset (AngSphere (SphereAmbient m)), IsRegularSphereSimplex s ∧
    (K : Set (AngSphere (SphereAmbient m))) = s}

variable {m : ℕ}

theorem mem_vertexSetSpace_iff {K : NonemptyCompacts (AngSphere (SphereAmbient m))} :
    K ∈ VertexSetSpace m ↔ ∃ s : Finset (AngSphere (SphereAmbient m)),
      IsRegularSphereSimplex s ∧ (K : Set (AngSphere (SphereAmbient m))) = s := Iff.rfl

/-- The metric of `VertexSetSpace m` is the Hausdorff distance. -/
theorem dist_vertexSetSpace (K L : VertexSetSpace m) :
    dist K L = hausdorffDist (K.1 : Set (AngSphere (SphereAmbient m))) L.1 := rfl

/-- **The space of uniform measures of inscribed regular simplices is homeomorphic to the space of
their vertex sets with the Hausdorff distance.** The map is the support. -/
def simplexSpaceHomeomorph (m : ℕ) : SimplexSpace m ≃ₜ VertexSetSpace m :=
  vertexImageHomeomorph continuous_id Function.injective_id _ fun K => by
    simp only [image_id, mem_vertexSetSpace_iff]

@[simp] theorem coe_simplexSpaceHomeomorph (P : SimplexSpace m) :
    ((simplexSpaceHomeomorph m P).1 : Set (AngSphere (SphereAmbient m))) =
      P.1.1.weights.support := image_id _

/-- The antipodal action on the space of vertex sets, `g • K = {g • x : x ∈ K}`. -/
instance : MulAction ℤˣ (VertexSetSpace m) where
  smul g K := ⟨K.1.map (g • ·) (continuous_const_smul g), by
    classical
    obtain ⟨P, rfl⟩ := (simplexSpaceHomeomorph m).surjective K
    refine ⟨_, isRegularSphereSimplex_support (g • P), ?_⟩
    rw [TopologicalSpace.NonemptyCompacts.coe_map, coe_simplexSpaceHomeomorph,
      support_smul_zeroMeanLaws, Finset.coe_image]⟩
  one_smul K := Subtype.ext <| TopologicalSpace.NonemptyCompacts.ext <|
    (TopologicalSpace.NonemptyCompacts.coe_map _ _).trans (by simp only [one_smul, image_id'])
  mul_smul g h K := Subtype.ext <| TopologicalSpace.NonemptyCompacts.ext <| by
    change (fun x => (g * h) • x) '' (K.1 : Set (AngSphere (SphereAmbient m))) =
      (g • ·) '' ((h • ·) '' (K.1 : Set (AngSphere (SphereAmbient m))))
    simp only [image_image, mul_smul]

theorem coe_smul_vertexSetSpace (g : ℤˣ) (K : VertexSetSpace m) :
    ((g • K : VertexSetSpace m).1 : Set (AngSphere (SphereAmbient m))) = (g • ·) '' K.1 := rfl

/-- The involution on the space of vertex sets is `P ↦ -P`. -/
theorem coe_neg_one_smul_vertexSetSpace (K : VertexSetSpace m) :
    (((-1 : ℤˣ) • K : VertexSetSpace m).1 : Set (AngSphere (SphereAmbient m))) =
      (fun x => -x) '' K.1 := by
  rw [coe_smul_vertexSetSpace]
  exact image_congr fun x _ => neg_one_units_smul x

/-- The homeomorphism `simplexSpaceHomeomorph` is odd. -/
theorem simplexSpaceHomeomorph_smul (g : ℤˣ) (P : SimplexSpace m) :
    simplexSpaceHomeomorph m (g • P) = g • simplexSpaceHomeomorph m P := by
  classical
  refine Subtype.ext (TopologicalSpace.NonemptyCompacts.ext ?_)
  rw [coe_smul_vertexSetSpace, coe_simplexSpaceHomeomorph, coe_simplexSpaceHomeomorph,
    support_smul_zeroMeanLaws, Finset.coe_image]

/-- The identification `SO(m+1)/A_{m+2} ≃ₜ F_m` for the Hausdorff distance between vertex sets. -/
def rotationQuotientHomeomorph (m : ℕ) : SimplexRotationQuotient m ≃ₜ VertexSetSpace m :=
  (simplexModuliHomeomorph m).trans (simplexSpaceHomeomorph m)

/-- The class of a rotation is mapped to the rotated vertex set of the reference simplex. -/
theorem coe_rotationQuotientHomeomorph_mk (g : Rotation m) :
    ((rotationQuotientHomeomorph m (g : SimplexRotationQuotient m)).1 :
        Set (AngSphere (SphereAmbient m))) =
      rotatePoint g '' (referenceUniformLaw m).1.1.weights.support := by
  classical
  refine (coe_simplexSpaceHomeomorph (rotateLaw g (referenceUniformLaw m))).trans ?_
  rw [support_rotateLaw, Finset.coe_image]

/-! ### The Euclidean metric -/

/-- The vertex sets of the regular `(m+1)`-simplices inscribed in `S^m`, in the space of nonempty
compact subsets of `ℝ^{m+1}` with the Hausdorff distance of the Euclidean metric. -/
def EuclideanVertexSetSpace (m : ℕ) : Set (NonemptyCompacts (SphereAmbient m)) :=
  {K | ∃ s : Finset (AngSphere (SphereAmbient m)), IsRegularSphereSimplex s ∧
    (K : Set (SphereAmbient m)) =
      (fun x : AngSphere (SphereAmbient m) => (x : SphereAmbient m)) '' s}

/-- The Hausdorff distances of the geodesic and of the Euclidean metric give the same topology on
the space of inscribed regular simplices: the identity on vertex sets is a homeomorphism. -/
def euclideanVertexSetHomeomorph (m : ℕ) : VertexSetSpace m ≃ₜ EuclideanVertexSetSpace m :=
  (simplexSpaceHomeomorph m).symm.trans <|
    vertexImageHomeomorph (continuous_subtype_val.comp AngSphere.homeomorph.continuous)
      (fun _ _ h => AngSphere.ext h) _ fun _ => Iff.rfl

theorem coe_euclideanVertexSetHomeomorph (K : VertexSetSpace m) :
    ((euclideanVertexSetHomeomorph m K).1 : Set (SphereAmbient m)) =
      (fun x : AngSphere (SphereAmbient m) => (x : SphereAmbient m)) ''
        (K.1 : Set (AngSphere (SphereAmbient m))) := by
  obtain ⟨P, rfl⟩ := (simplexSpaceHomeomorph m).surjective K
  rw [euclideanVertexSetHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    coe_simplexSpaceHomeomorph]
  rfl

end Rips.Plateau

end TopComb
