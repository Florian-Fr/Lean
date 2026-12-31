module

public import TopComb.Hedetniemi.Cylinder.Obstruction
public import TopComb.Hedetniemi.Cylinder.OrthogonalPlanes
public import TopComb.Hedetniemi.Endgame.CylinderTopology
public import TopComb.Hedetniemi.Endgame.NullFamilyDetector
public import TopComb.Hedetniemi.KU.Geometry
public import TopComb.Hedetniemi.Interfaces

/-!
# The second factor for all parameters

Let `n + 1 = J + k`, `M = J + K`, and let `L` be a family of planes in `ℝᴶ` over the unit sphere of
`ℝ^{K+a}`. The double mapping cylinder `PlaneCylinder L p (φ_r) k` is a compact Hausdorff space with
a free involution. It contains an antipodal `n`-sphere, its product with the space `P_r` of
nullhomotopies maps to the antipodal `n`-sphere, and it does not map to the antipodal
`(M-1)`-sphere if `NullFamilyObstruction r a` holds (`exists_cylinder`).
-/

@[expose] public section

noncomputable section
open Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height TopComb.Hedetniemi.NullFamily TopComb.Hedetniemi.Endgame
attribute [local instance] TopComb.Hedetniemi.Endgame.nullUnitsAction
  TopComb.Hedetniemi.Endgame.nullUnitsContinuous

namespace TopComb.Hedetniemi

lemma iterateCircle_circleSquare_circlePt (r : ℕ) :
    iterateCircle circleSquare r circlePt = circlePt := by
  induction r with
  | zero => rfl
  | succ r ih => exact (congrArg _ circleSquare_fixed).trans ih

section Action

variable {U E : Type} [NormedAddCommGroup U] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : PlaneFamily (UnitSphere U) E) (p : FixedCircle) (b : C(FixedCircle, FixedCircle)) (k : ℕ)

lemma negSphere_involutive (V : Type) [NormedAddCommGroup V] :
    Function.Involutive (negSphere V) := fun x => neg_neg x

omit [NormedSpace ℝ E] in
lemma negPair_involutive : Function.Involutive (negPair U E) :=
  fun x => Prod.ext (neg_neg x.1) (neg_neg x.2)

lemma negSphere_ne {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : UnitSphere V) :
    negSphere V x ≠ x := by
  intro h
  have h1 : -x.val = x.val := congrArg Subtype.val h
  have h2 : (2 : ℝ) • x.val = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact unitSphere_val_ne_zero x ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The action of the group `ℤˣ` of order two on the cylinder of a family of planes, by the
involution given by the antipodal maps. -/
@[instance_reducible] def planeCylinderAction : MulAction ℤˣ (PlaneCylinder L p b k) :=
  cylinderUnitsAction _ _ (negSphere _) (negPair U E) (joinMap_neg L b k) (pointMap_neg L p k)
    (negSphere_involutive _) negPair_involutive

attribute [local instance] planeCylinderAction

lemma planeCylinder_neg (y : PlaneCylinder L p b k) : (-1 : ℤˣ) • y = involution L p b k y :=
  cylinderUnits_neg _ _ _ _ _ _ _ _ y

lemma planeCylinder_continuousConstSMul : ContinuousConstSMul ℤˣ (PlaneCylinder L p b k) :=
  cylinderUnits_cont _ _ _ _ _ _ _ _

lemma planeCylinder_free [NormedSpace ℝ U] : IsCancelSMul ℤˣ (PlaneCylinder L p b k) :=
  cylinderUnits_free _ _ _ _ _ _ _ _ negSphere_ne
    fun d h => negSphere_ne d.1 (congrArg Prod.fst h)

variable {L p b k} {n : ℕ}

/-- The cylinder contains an antipodal sphere of dimension `n`, if `E × ℝᵏ` has dimension
`n + 1`. -/
lemma planeCylinder_coindexGE [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ (E × Height.W k) = n + 1) :
    Z2.CoindexGE (PlaneCylinder L p b k) n :=
  cylinderCoindexGE _ _ _ _ _ _ _ _ ⟨(sphereModel hn).symm, (sphereModel hn).symm.continuous⟩
    fun x => sphereModel_symm_odd hn x

/-- The product of the space of nullhomotopies with the cylinder maps to the antipodal sphere of
dimension `n`, if `E × ℝᵏ` has dimension `n + 1`. -/
lemma planeCylinder_product_indexLE [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ (E × Height.W k) = n + 1) :
    Z2.IndexLE (NullSpace p b k × PlaneCylinder L p b k) n := by
  let e : C(UnitSphere (E × Height.W k), TopComb.Examples.Sphere n) :=
    ⟨sphereModel hn, (sphereModel hn).continuous⟩
  have : CompactSpace (UnitSphere (E × Height.W k)) := isCompact_iff_compactSpace.1
    (isCompact_sphere _ _)
  have : CompactSpace (UnitSphere U) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace (UnitSphere E) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let h : C(((UnitSphere U × UnitSphere E) × I) × NullSpace p b k, UnitSphere (E × Height.W k)) :=
    (nullHomotopy L p b k).comp ⟨fun q => (q.1.2, (q.1.1.1, q.2, q.1.1.2)), by fun_prop⟩
  refine cylinderProductIndexLE _ _ _ _ _ _ _ _ (e.comp ContinuousMap.fst) (e.comp h) ?_ ?_ ?_ ?_
  · intro d H
    exact congrArg e (Subtype.ext (nullHomotopy_zero L d.1 H d.2))
  · intro d H
    exact congrArg e (Subtype.ext (nullHomotopy_one L d.1 H d.2))
  · intro x H
    exact sphereModel_odd hn x
  · intro d t H
    refine (congrArg e ?_).trans (sphereModel_odd hn _)
    rw [nullUnits_neg]
    exact nullHomotopy_neg L t d.1 H d.2

end Action

section Obstruction

variable {J s M k : ℕ} {p : FixedCircle} {b : C(FixedCircle, FixedCircle)}
  {L : PlaneFamily (UnitSphere (Height.W s)) (Height.W J)}

attribute [local instance] planeCylinderAction

/-- If the cylinder of a family of planes in `ℝᴶ` over the unit sphere of `ℝˢ` has index at most
`m`, then there is an equivariant map from the unit sphere of `ℝ^{J+s}` to the space of
nullhomotopies in sign dimension `m + 1`. -/
lemma exists_nullFamily_of_indexLE (hb : b p = p) {m : ℕ}
    (h : Z2.IndexLE (PlaneCylinder L p b k) m) :
    ∃ f : C(UnitSphere (Height.W (J + s)), NullSpace p b (m + 1)),
      ∀ z, f (-z) = Height.flip (f z) := by
  obtain ⟨g⟩ := exists_sphereMap h
  refine exists_nullFamily_of_map (g := g.toContinuousMap) (fun y => ?_) hb
  rw [← planeCylinder_neg]
  exact (g.map_smul' (-1) y).trans (TauCeti.Sphere.neg_one_smul _)

end Obstruction

/-- **Proposition 12 of *Counterexamples to the topological Hedetniemi conjecture*.** Let
`M > n ≥ 1` and `k ≤ n + 1`, let `J = n + 1 - k` and `K = M - J`, and suppose that there is an even
number `L` with `K + a ≤ L ≤ J`. If there are no equivariant maps from antipodal spheres to the
spaces of nullhomotopies as in `NullFamilyObstruction r a` (Lemma 11), then there is a compact
Hausdorff space `Y₀` with a free involution that contains an antipodal `n`-sphere, such that
`P_r × Y₀` has an equivariant map to the antipodal `n`-sphere and `Y₀` has no equivariant map to the
antipodal `(M-1)`-sphere. -/
theorem exists_cylinder {M n k r a : ℕ} (hn : n < M) (hk : k ≤ n + 1)
    (hL : ∃ L, Even L ∧ M - (n + 1 - k) + a ≤ L ∧ L ≤ n + 1 - k)
    (ho : NullFamilyObstruction r a) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : MulAction ℤˣ Y) (_ : ContinuousConstSMul ℤˣ Y) (_ : IsCancelSMul ℤˣ Y),
      Z2.CoindexGE Y n ∧ Z2.IndexLE (Pj circlePt circleSquare k r × Y) n ∧
        ¬Z2.IndexLE Y (M - 1) := by
  obtain ⟨L, hL, hs, hJ⟩ := hL
  obtain ⟨F⟩ := exists_planeFamily hL hs hJ
  have hd : Module.finrank ℝ (Height.W (n + 1 - k) × Height.W k) = n + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_fin,
      Fintype.card_fin]
    omega
  let φ := iterateCircle circleSquare r
  have : CompactSpace (UnitSphere (Height.W (n + 1 - k) × Height.W k)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  refine ⟨PlaneCylinder F circlePt φ k, inferInstance, inferInstance, cylinder_t2 _ _,
    planeCylinderAction F circlePt φ k, planeCylinder_continuousConstSMul _ _ _ _,
    planeCylinder_free _ _ _ _, planeCylinder_coindexGE hd, planeCylinder_product_indexLE hd,
    fun h => ?_⟩
  have hf := exists_nullFamily_of_indexLE (iterateCircle_circleSquare_circlePt r) h
  rw [show n + 1 - k + (M - (n + 1 - k) + a) = M - 1 + 1 + a by omega] at hf
  exact ho (M - 1 + 1) hf

end TopComb.Hedetniemi
