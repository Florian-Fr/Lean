module

public import TopComb.EquivariantHopf.RepresentationSpheres.SphereDegrees
public import TopComb.TransformationGroups.CircleDegrees.ComplexDegree

/-!
# Degrees of maps between unit spheres of two inner product spaces

Let `V` and `W` be real inner product spaces of the same finite dimension. The degree of a map
`S(V) → S(W)` is defined after a choice of orientations, hence up to sign. This file defines it
through a linear isometry `W ≃ V`, for all dimensions: it is `1` for the empty spheres, and for
maps between two-point spheres it is `0`, `1` or `-1`.

* `TopComb.unitSphereDegree`: the degree, for a chosen linear isometry;
* `TopComb.natAbs_unitSphereDegree`: its absolute value does not depend on the isometry;
* `TopComb.natAbs_coneDegree_eq`: comparison with the degree on the cohomology of the cone;
* `TopComb.natAbs_degree_eq`: for spheres of positive dimension, comparison with the degree of maps
  of oriented manifolds, for all orientations;
* `TopComb.natAbs_complexSphereDegree`: for unit spheres of complex inner product spaces, comparison
  with the degree for the orientations given by the complex structures.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti

namespace TopComb

open HomotopySphere ConeCohomology

section Definition

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A linear isometry between real inner product spaces of the same finite dimension. -/
def realIsometryOfFinrankEq (h : finrank ℝ V = finrank ℝ W) : V ≃ₗᵢ[ℝ] W :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr.trans (stdOrthonormalBasis ℝ W).repr.symm

/-- The degree of a map `S(V) → S(W)` for the orientations which correspond under a linear
isometry `J : W ≃ V`. -/
def isometryDegree (J : W ≃ₗᵢ[ℝ] V) (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) : ℤ :=
  ((RadialMap.ofIsometry J).comp (RadialMap.ofSphereMap f)).degree

/-- **The degree of a map `S(V) → S(W)`** between the unit spheres of real inner product spaces of
the same finite dimension. It is defined through a chosen linear isometry `W ≃ V`, and other choices
change at most its sign. It is `1` if the spheres are empty, and `0`, by convention, if the
dimensions are different. -/
def unitSphereDegree (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) : ℤ :=
  if h : finrank ℝ W = finrank ℝ V then isometryDegree (realIsometryOfFinrankEq h) f else 0

/-- Linear isometries have degree `1` or `-1`. -/
theorem isUnit_degree_ofIsometry (u : V ≃ₗᵢ[ℝ] V) : IsUnit (RadialMap.ofIsometry u).degree := by
  refine IsUnit.of_mul_eq_one (RadialMap.ofIsometry u.symm).degree ?_
  rw [← RadialMap.degree_comp, ← RadialMap.degree_id (E := V)]
  exact congrArg RadialMap.degree (RadialMap.ext fun x => u.apply_symm_apply x)

omit [FiniteDimensional ℝ W] in
/-- The absolute value of the degree does not depend on the linear isometry. -/
theorem natAbs_isometryDegree_eq (J J' : W ≃ₗᵢ[ℝ] V)
    (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) :
    (isometryDegree J f).natAbs = (isometryDegree J' f).natAbs := by
  have h : (RadialMap.ofIsometry J).comp (RadialMap.ofSphereMap f) =
      (RadialMap.ofIsometry (J'.symm.trans J)).comp
        ((RadialMap.ofIsometry J').comp (RadialMap.ofSphereMap f)) :=
    RadialMap.ext fun x => congrArg J (J'.symm_apply_apply _).symm
  rw [isometryDegree, h, RadialMap.degree_comp, Int.natAbs_mul,
    Int.natAbs_of_isUnit (isUnit_degree_ofIsometry _), one_mul]
  rfl

/-- The absolute value of the degree is given by every linear isometry. -/
theorem natAbs_unitSphereDegree (J : W ≃ₗᵢ[ℝ] V) (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) :
    (unitSphereDegree f).natAbs = (isometryDegree J f).natAbs := by
  rw [unitSphereDegree, dite_eq_left J.toLinearEquiv.finrank_eq]
  exact natAbs_isometryDegree_eq _ _ f

/-- The degree of a map of empty spheres is `1`. -/
theorem unitSphereDegree_of_finrank_eq_zero (hV : finrank ℝ V = 0) (hW : finrank ℝ W = 0)
    (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) : unitSphereDegree f = 1 := by
  have := finrank_zero_iff.1 hV
  rw [unitSphereDegree, dite_eq_left (hW.trans hV.symm)]
  exact RadialMap.degree_of_subsingleton _

end Definition

section ConeDegree

variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Homotopy equivalences of a unit sphere have degree `1` or `-1`. -/
theorem isUnit_sphereDegree [Nontrivial E]
    (e : ContinuousMap.HomotopyEquiv (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    IsUnit e.toFun.sphereDegree := by
  refine IsUnit.of_mul_eq_one e.invFun.sphereDegree ?_
  rw [← ContinuousMap.sphereDegree_comp, ContinuousMap.Homotopic.sphereDegree_eq e.right_inv,
    ContinuousMap.sphereDegree_id]

/-- For self-maps, the degree on the cohomology of the cone agrees up to sign with the homological
degree, for unit spheres of all dimensions. -/
theorem natAbs_degree_sphereMap (F : RadialMap E E) :
    (ConeCohomology.degree (finrank ℝ E) F.sphereMap).natAbs = F.degree.natAbs := by
  by_cases h1 : finrank ℝ E = 1
  swap
  · rw [RadialMap.coneDegree_sphereMap h1]
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hi : HasIndex (sphere (0 : E) 1) (0 + 1) := RadialMap.hasIndex_sphere h1
  obtain ⟨a⟩ := nonempty_equiv_int hi
  rw [h1, RadialMap.degree_eq_sphereDegree, ← coneDegree_self hi a]
  rcases homotopic_const_or_homotopyEquiv hi hi F.sphereMap with ⟨y, h⟩ | ⟨e, h⟩
  · rw [coneDegree_homotopic a a h, ContinuousMap.Homotopic.sphereDegree_eq h,
      ContinuousMap.sphereDegree_const, coneDegree_const]
  · rw [coneDegree_homotopic a a h, ContinuousMap.Homotopic.sphereDegree_eq h,
      Int.natAbs_of_isUnit (isUnit_sphereDegree e), Int.natAbs_of_isUnit (isUnit_coneDegree a a e)]

/-- **Comparison with the degree on the cohomology of the cone**, for all orientations. -/
theorem natAbs_coneDegree_eq (h : finrank ℝ W = finrank ℝ V) {n : ℕ} (hn : finrank ℝ V = n)
    (a : ConeOrientation (sphere (0 : V) 1) n) (b : ConeOrientation (sphere (0 : W) 1) n)
    (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) :
    (coneDegree a b f).natAbs = (unitSphereDegree f).natAbs := by
  subst hn
  let J := realIsometryOfFinrankEq h
  let j : sphere (0 : W) 1 ≃ₜ sphere (0 : V) 1 :=
    { toFun := (RadialMap.ofIsometry J).sphereMap
      invFun := (RadialMap.ofIsometry J.symm).sphereMap
      left_inv := fun x => Subtype.ext (J.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (J.apply_symm_apply x)
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  have h1 : ((RadialMap.ofIsometry J).comp (RadialMap.ofSphereMap f)).sphereMap =
      j.toHomotopyEquiv.toFun.comp f :=
    ContinuousMap.ext fun x => Subtype.ext (congrArg J (RadialMap.ofSphereMap_coe f x))
  rw [natAbs_unitSphereDegree J, isometryDegree, ← natAbs_degree_sphereMap, h1,
    ← coneDegree_self (RadialMap.hasIndex_sphere rfl) a, coneDegree_comp a b a, Int.natAbs_mul,
    Int.natAbs_of_isUnit (isUnit_coneDegree b a j.toHomotopyEquiv), one_mul]

end ConeDegree

section Manifold

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m : ℕ}

/-- **Comparison with the degree of maps of oriented manifolds**, for spheres of positive dimension
and all orientations. -/
theorem natAbs_degree_eq [Fact (finrank ℝ V = m + 1 + 1)] [Fact (finrank ℝ W = m + 1 + 1)]
    (o : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (o' : HomologicalOrientation (sphere (0 : W) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) :
    (o.degree o' finrank_euclideanSpace_fin f).natAbs = (unitSphereDegree f).natAbs := by
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  have hW : finrank ℝ W = m + 1 + 1 := Fact.out
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : ConnectedSpace (sphere (0 : W) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have hp {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (g : C(sphere (0 : X) 1, sphere (0 : Y) 1)) :
      IsProperMap g := g.continuous.isProperMap
  let J := realIsometryOfFinrankEq (hW.trans hV.symm)
  let j := (RadialMap.ofIsometry J).sphereMap
  let j' := (RadialMap.ofIsometry J.symm).sphereMap
  have hj : j.comp j' = .id _ := ContinuousMap.ext fun x => Subtype.ext (J.apply_symm_apply x)
  obtain ⟨o₀, ho⟩ := RadialMap.exists_orientation (V := V) (m := m)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have hu : IsUnit (o'.degree o₀ hE j) := by
    refine IsUnit.of_mul_eq_one (o₀.degree o' hE j') ?_
    rw [← o₀.degree_comp o' o₀ hE hE hE (hp j) (hp j'), hj, HomologicalOrientation.degree_id]
  have hi : IsUnit (o₀.degree o hE (.id _)) := by
    refine IsUnit.of_mul_eq_one (o.degree o₀ hE (.id _)) ?_
    rw [← o.degree_comp o₀ o hE hE hE (hp _) (hp _), ContinuousMap.id_comp,
      HomologicalOrientation.degree_id]
  have h1 : ((RadialMap.ofIsometry J).comp (RadialMap.ofSphereMap f)).sphereMap =
      (j.comp f).comp (.id _) :=
    ContinuousMap.ext fun x => Subtype.ext (congrArg J (RadialMap.ofSphereMap_coe f x))
  rw [natAbs_unitSphereDegree J, isometryDegree, RadialMap.degree_eq_sphereDegree, ho, h1,
    o₀.degree_comp o o₀ hE hE hE (hp _) (hp _), o.degree_comp o' o₀ hE hE hE (hp _) (hp _),
    Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_of_isUnit hu, Int.natAbs_of_isUnit hi, one_mul,
    mul_one]

end Manifold

section Complex

attribute [local instance] InnerProductSpace.complexToReal

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Comparison with the degree for the canonical orientations** of complex vector spaces. -/
theorem natAbs_complexSphereDegree (h : finrank ℂ W = finrank ℂ V)
    (f : C(sphere (0 : V) 1, sphere (0 : W) 1)) :
    (complexSphereDegree f).natAbs = (unitSphereDegree f).natAbs := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  let J := isometryOfFinrankEq h
  have h1 := RadialMap.complexDegree_eq J.symm (.refl ℝ V) (realIsometry J)
    (fun v => J.apply_symm_apply v) (RadialMap.ofSphereMap f)
  rw [natAbs_unitSphereDegree (realIsometry J), complexSphereDegree, h1]
  rfl

end Complex

end TopComb
