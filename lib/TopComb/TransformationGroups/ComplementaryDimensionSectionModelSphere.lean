module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import TopComb.TransformationGroups.ComplementaryDimensionSectionModel
public import TopComb.TransformationGroups.ComplementaryDimensionSectionSphere

/-!
# The model over an acyclic manifold

Let `X` be a compact acyclic `(m + 1)`-manifold with boundary, `φ : X → [0, ∞)` continuous with
`φ⁻¹(0) = ∂X`, and `M = {(w, x) ∈ ℝᵈ⁺¹ × X | ‖w‖ = φ(x)}` the model of Theorem V.2.1 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 230, for an
orthogonal representation `ρ` that is transitive on `Sᵈ`.

For a unit vector `u` the points `(φ(x) u, x)` form a closed subset of `M` homeomorphic to `X`. Its
complement is homotopy equivalent to `X - ∂X` by the projection, with inverse
`x ↦ (-φ(x) u, x)`, and `X - ∂X` is homotopy equivalent to `X` by a collar of `∂X`. So the set and
its complement are acyclic, and `M` is an integral cohomology sphere.

## Main results

* `TopComb.ComplementaryModel.offRay`, `TopComb.ComplementaryModel.offRayEquiv`: the points
  `(w, x)` with `w ≠ ‖w‖ u`, and their projection to `X - ∂X`.
* `TopComb.IsManifoldWithBoundaryOfDim.exists_boundaryFunction`: the function `φ`.
* `TopComb.ComplementaryModel.isComplementaryAction`: the model is an action with fixed point set of
  complementary dimension.
* `TopComb.exists_isComplementaryAction`: existence in Theorem V.2.1.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace MulAction Module TauCeti CategoryTheory Limits unitInterval
open scoped Manifold

namespace TopComb

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector `(1 - t) w - t r u`, on the segment from `w` to `-r u`. -/
theorem segment_ne_norm_smul {u w : E} (hu : ‖u‖ = 1) (hw : w ≠ ‖w‖ • u) {r t : ℝ} (hr : 0 < r)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {s : ℝ} (hs : 0 ≤ s) : (1 - t) • w - (t * r) • u ≠ s • u := by
  intro h
  have h₁ : (1 - t) • w = (s + t * r) • u := by rw [add_smul, ← h, sub_add_cancel]
  rcases ht₁.eq_or_lt with rfl | ht
  · rw [sub_self, zero_smul] at h₁
    have h₂ := (smul_eq_zero.1 h₁.symm).resolve_right (norm_ne_zero_iff.1 (by rw [hu]; simp))
    linarith
  · have h₂ : (0 : ℝ) < 1 - t := by linarith
    have h₃ : w = ((s + t * r) / (1 - t)) • u := by
      rw [div_eq_inv_mul, mul_smul, ← h₁, smul_smul, inv_mul_cancel₀ h₂.ne', one_smul]
    have h₄ : ‖w‖ = (s + t * r) / (1 - t) := by
      rw [h₃, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    exact hw (by rw [h₄]; exact h₃)

/-- A scaled vector is on the ray of `u` only if the vector is. -/
theorem normScale_ne_norm_smul {u w : E} {r : ℝ} (hr : 0 < r) (hw : ∀ s : ℝ, 0 ≤ s → w ≠ s • u) :
    normScale r w ≠ ‖normScale r w‖ • u := by
  intro h
  have hw₀ : w ≠ 0 := fun h₀ => hw 0 le_rfl (by rw [h₀, zero_smul])
  rw [norm_normScale hr.le fun h₀ => absurd h₀ hw₀] at h
  have h₁ := congrArg (normScale ‖w‖) h
  rw [normScale_normScale hr.le fun h₀ => absurd h₀ hr.ne', normScale_norm, normScale,
    smul_smul] at h₁
  exact hw _ (by positivity) h₁

end Ray

namespace ComplementaryModel

variable {G : Type*} [Group G] {k : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {X : Type*}
  {φ : X → ℝ} [TopologicalSpace X]

variable (ρ φ) in
/-- The points `(w, x)` of the model such that `w` is not a nonnegative multiple of `u`. -/
def offRay (u : EuclideanSpace ℝ (Fin k)) : Set (ComplementaryModel ρ φ) :=
  {p | p.vec ≠ ‖p.vec‖ • u}

theorem isOpen_offRay (u : EuclideanSpace ℝ (Fin k)) : IsOpen (offRay ρ φ u) :=
  isOpen_ne_fun continuous_vec (continuous_vec.norm.smul continuous_const)

omit [TopologicalSpace X] in
theorem mem_offRay {u : EuclideanSpace ℝ (Fin k)} {p : ComplementaryModel ρ φ} :
    p ∈ offRay ρ φ u ↔ p.vec ≠ ‖p.vec‖ • u := Iff.rfl

omit [TopologicalSpace X] in
theorem mk_mem_offRay {u w : EuclideanSpace ℝ (Fin k)} {x : X} (h : ‖w‖ = φ x)
    (hw : w ≠ ‖w‖ • u) : (mk w x h : ComplementaryModel ρ φ) ∈ offRay ρ φ u := by
  rw [mem_offRay, vec_mk]
  exact hw

omit [TopologicalSpace X] in
theorem vec_ne_zero_of_mem_offRay {u : EuclideanSpace ℝ (Fin k)} {p : ComplementaryModel ρ φ}
    (hp : p ∈ offRay ρ φ u) : p.vec ≠ 0 := fun h => hp (by rw [h, norm_zero, zero_smul])

variable (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x) {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1)

omit [TopologicalSpace X] in
theorem pos_of_mem_offRay {p : ComplementaryModel ρ φ} (hp : p ∈ offRay ρ φ u) :
    0 < φ p.base := by
  rw [← norm_vec p]
  exact norm_pos_iff.2 (vec_ne_zero_of_mem_offRay hp)

include hφ in
theorem continuous_neg_smul (u : EuclideanSpace ℝ (Fin k)) : Continuous fun x => -(φ x • u) := by
  fun_prop

include hu in
theorem neg_smul_ne {r : ℝ} (hr : 0 < r) : (-(r • u)) ≠ ‖-(r • u)‖ • u := by
  rw [norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  intro h
  have h₁ : (2 * r) • u = 0 := by
    rw [two_mul, add_smul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  have h₂ := (smul_eq_zero.1 h₁).resolve_right (norm_ne_zero_iff.1 (by rw [hu]; simp))
  linarith

omit [TopologicalSpace X] in
include hφ₀ hu in
theorem norm_neg_smul_eq (x : X) : ‖-(φ x • u)‖ = φ x := by
  rw [norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg (hφ₀ x)]

section Projection

variable {B : Set X} (hB : ∀ x, φ x = 0 ↔ x ∈ B)

omit [TopologicalSpace X] in
include hφ₀ hB in
theorem pos_of_notMem (x : (Bᶜ : Set X)) : 0 < φ x :=
  lt_of_le_of_ne (hφ₀ x) fun h => x.2 ((hB _).1 h.symm)

variable (ρ u) in
/-- The projection of the points off the ray of `u` to the complement of the zero set of `φ`. -/
def offRayProj : C(offRay ρ φ u, (Bᶜ : Set X)) :=
  ⟨fun p => ⟨p.1.base, fun h => (pos_of_mem_offRay p.2).ne' ((hB _).2 h)⟩,
    (continuous_base.comp continuous_subtype_val).subtype_mk _⟩

variable (ρ) in
/-- The section `x ↦ (-φ(x) u, x)` of the projection. -/
def offRaySection : C((Bᶜ : Set X), offRay ρ φ u) :=
  ⟨fun x => ⟨mk (-(φ x • u)) x (norm_neg_smul_eq hφ₀ hu x),
      mk_mem_offRay _ (neg_smul_ne hu (pos_of_notMem hφ₀ hB x))⟩,
    have h₁ : Continuous fun x : (Bᶜ : Set X) => -(φ x • u) :=
      (continuous_neg_smul hφ u).comp continuous_subtype_val
    (continuous_mk h₁ continuous_subtype_val
      fun x => norm_neg_smul_eq hφ₀ hu x).subtype_mk _⟩

theorem vec_offRaySection (x : (Bᶜ : Set X)) :
    (offRaySection ρ hφ hφ₀ hu hB x).1.vec = -(φ x • u) := vec_mk _ _ _

theorem base_offRaySection (x : (Bᶜ : Set X)) :
    (offRaySection ρ hφ hφ₀ hu hB x).1.base = x := base_mk _ _ _

include hφ hφ₀ hu hB in
/-- The points off the ray of `u` deform to the section `x ↦ (-φ(x) u, x)`. -/
theorem homotopic_offRaySection : (ContinuousMap.id (offRay ρ φ u)).Homotopic
    ((offRaySection ρ hφ hφ₀ hu hB).comp (offRayProj ρ u hB)) := by
  let w : I × offRay ρ φ u → EuclideanSpace ℝ (Fin k) := fun q =>
    (1 - (q.1 : ℝ)) • q.2.1.vec - ((q.1 : ℝ) * φ q.2.1.base) • u
  have hv : ∀ q, ∀ s : ℝ, 0 ≤ s → w q ≠ s • u := fun q s hs =>
    segment_ne_norm_smul hu q.2.2 (pos_of_mem_offRay q.2.2) q.1.2.1 q.1.2.2 hs
  have hv₀ : ∀ q, w q ≠ 0 := fun q h => hv q 0 le_rfl (by rw [h, zero_smul])
  have hn : ∀ q, ‖normScale (φ q.2.1.base) (w q)‖ = φ q.2.1.base := fun q =>
    norm_normScale (hφ₀ _) fun h => absurd h (hv₀ q)
  have hb : Continuous fun q : I × offRay ρ φ u => q.2.1.base := by fun_prop
  have hw : Continuous w := by
    have := hφ.comp hb
    fun_prop
  have h₀ : ∀ p : offRay ρ φ u, normScale (φ p.1.base) (w (0, p)) = p.1.vec := fun p => by
    have h₁ : w (0, p) = p.1.vec := by
      simp only [w, Set.Icc.coe_zero, sub_zero, one_smul, zero_mul, zero_smul]
    rw [h₁, ← norm_vec p.1, normScale_norm]
  have h₁ : ∀ p : offRay ρ φ u,
      normScale (φ p.1.base) (w (1, p)) = -(φ p.1.base • u) := fun p => by
    have h₂ : w (1, p) = -(φ p.1.base • u) := by
      simp only [w, Set.Icc.coe_one, sub_self, zero_smul, one_mul, zero_sub]
    rw [h₂]
    nth_rw 1 [← norm_neg_smul_eq hφ₀ hu p.1.base]
    exact normScale_norm _
  exact ⟨{
    toFun := fun q => ⟨mk (normScale (φ q.2.1.base) (w q)) q.2.1.base (hn q),
      mk_mem_offRay _ (normScale_ne_norm_smul (pos_of_mem_offRay q.2.2) (hv q))⟩
    continuous_toFun := (continuous_mk (continuous_normScale (hφ.comp hb) hw (fun _ => hφ₀ _)
      fun q h => absurd h (hv₀ q)) hb hn).subtype_mk _
    map_zero_left := fun p => Subtype.ext (ext ((vec_mk _ _ _).trans (h₀ p)) (base_mk _ _ _))
    map_one_left := fun p => Subtype.ext (ext
      (((vec_mk _ _ _).trans (h₁ p)).trans
        (vec_offRaySection hφ hφ₀ hu hB (offRayProj ρ u hB p)).symm)
      ((base_mk _ _ _).trans (base_offRaySection hφ hφ₀ hu hB (offRayProj ρ u hB p)).symm)) }⟩

variable (ρ) in
/-- **The projection of the points off the ray of `u`** to `X - φ⁻¹(0)` is a homotopy equivalence,
with inverse `x ↦ (-φ(x) u, x)`. -/
def offRayEquiv : ContinuousMap.HomotopyEquiv (offRay ρ φ u) (Bᶜ : Set X) where
  toFun := offRayProj ρ u hB
  invFun := offRaySection ρ hφ hφ₀ hu hB
  left_inv := (homotopic_offRaySection hφ hφ₀ hu hB).symm
  right_inv := by
    rw [show (offRayProj ρ u hB).comp (offRaySection ρ hφ hφ₀ hu hB) = ContinuousMap.id _ from
      ContinuousMap.ext fun x => Subtype.ext (base_offRaySection (ρ := ρ) hφ hφ₀ hu hB x)]

end Projection

include hφ hφ₀ hu in
/-- The points on the ray of `u` form a closed set homeomorphic to `X`. -/
theorem nonempty_homeomorph_compl_offRay : Nonempty (X ≃ₜ ((offRay ρ φ u)ᶜ : Set _)) := by
  have h₁ : ∀ x, ‖φ x • u‖ = φ x := fun x => by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hφ₀ x)]
  refine ⟨{
    toFun := fun x => ⟨mk (φ x • u) x (h₁ x), fun h => h (by rw [vec_mk, h₁])⟩
    invFun := fun p => p.1.base
    left_inv := fun _ => rfl
    right_inv := fun p => Subtype.ext (ext ?_ rfl)
    continuous_toFun := (continuous_mk (hφ.smul continuous_const) continuous_id h₁).subtype_mk _
    continuous_invFun := continuous_base.comp continuous_subtype_val }⟩
  have h₂ : p.1.vec = ‖p.1.vec‖ • u := not_not.1 p.2
  rw [vec_mk, ← norm_vec p.1]
  exact h₂.symm

end ComplementaryModel

/-- **A function vanishing exactly on the boundary** of a compact acyclic manifold. -/
theorem IsManifoldWithBoundaryOfDim.exists_boundaryFunction {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {m : ℕ} (h : IsManifoldWithBoundaryOfDim X m)
    (hX : Cech.IsAcyclic X) : ∃ φ : X → ℝ, Continuous φ ∧ (∀ x, 0 ≤ φ x) ∧
      ∀ x, φ x = 0 ↔ x ∈ manifoldBoundary X m := by
  have := h.secondCountableTopology
  have := metrizableSpace_of_t3_secondCountable X
  let := metrizableSpaceMetric X
  have hB := isClosed_manifoldBoundary h
  exact ⟨fun x => Metric.infDist x (manifoldBoundary X m), Metric.continuous_infDist_pt _,
    fun _ => Metric.infDist_nonneg,
    fun x => (hB.mem_iff_infDist_zero (h.nonempty_manifoldBoundary hX)).symm⟩

/-- The boundary of a compact manifold is collared, for `manifoldBoundary`. -/
theorem IsManifoldWithBoundaryOfDim.exists_isCollar {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {m : ℕ} (h : IsManifoldWithBoundaryOfDim X m) :
    ∃ c : manifoldBoundary X m × Ico (0 : ℝ) 1 → X,
      IsCollar (Subtype.val : manifoldBoundary X m → X) c := by
  let := h.chartedSpace
  rw [manifoldBoundary_eq_boundary]
  exact isCollared_iff.1 (isCollared_subtypeVal_boundary_of_compactSpace (M := X) (n := m))

namespace ComplementaryModel

variable {G : Type*} [Group G] {k : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {X : Type}
  {φ : X → ℝ} [TopologicalSpace X] [T2Space X] [CompactSpace X] {m : ℕ}
  (hφ : Continuous φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hX : IsManifoldWithBoundaryOfDim X m)
  (hB : ∀ x, φ x = 0 ↔ x ∈ manifoldBoundary X m)
include hφ hφ₀ hX hB

variable (ρ) in
/-- The points off the ray of a unit vector `u` are homotopy equivalent to `X`. -/
theorem nonempty_offRay_homotopyEquiv {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) :
    Nonempty (ContinuousMap.HomotopyEquiv (offRay ρ φ u) X) := by
  have : CompactSpace (manifoldBoundary X m) :=
    isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary hX).isCompact
  obtain ⟨c, hc⟩ := hX.exists_isCollar
  exact ⟨(offRayEquiv ρ hφ hφ₀ hu hB).trans (collarPushEquiv hc)⟩

/-- **The model over an acyclic manifold is an integral cohomology sphere.** -/
theorem isIntCohomologySphere [NeZero k] (hXa : Cech.IsAcyclic X) :
    Cech.IsIntCohomologySphere (ComplementaryModel ρ φ) (k + m) := by
  have := hX.secondCountableTopology
  have := compactSpace (ρ := ρ) hφ
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
  obtain ⟨e⟩ := nonempty_offRay_homotopyEquiv ρ hφ hφ₀ hX hB hu
  obtain ⟨e'⟩ := nonempty_homeomorph_compl_offRay (ρ := ρ) hφ hφ₀ hu
  have := hX.pathConnectedSpace hXa
  have h₁ : PathConnectedSpace (offRay ρ φ (EuclideanSpace.single 0 1)) :=
    e.symm.pathConnectedSpace
  have h₂ : ∀ q, 0 < q →
      IsZero (intSingularHomology q (offRay ρ φ (EuclideanSpace.single 0 1))) := fun q hq =>
    isZero_intSingularHomology_of_homotopyEquiv e.symm (hX.isZero_intSingularHomology hXa hq)
  rw [← compl_compl (offRay ρ φ (EuclideanSpace.single 0 1))] at h₁ h₂
  exact Cech.isIntCohomologySphere_of_isAcyclic_of_compl (by have := NeZero.ne k; omega)
    (isLocallyEuclideanAt hφ hφ₀ (hasBoundaryCharts_of_isManifoldWithBoundaryOfDim hX hB))
    (isOpen_offRay _).isClosed_compl (hXa.of_homeomorph e') h₂

omit [T2Space X] [CompactSpace X] hφ hφ₀ in
/-- The fixed point set of the model is locally Euclidean of dimension `m`. -/
theorem isLocallyEuclideanAt_fixedPoints
    (hρt : ∀ u v : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v)
    (p : fixedPoints G (ComplementaryModel ρ φ)) : IsLocallyEuclideanAt p m := by
  let e : manifoldBoundary X m ≃ₜ fixedPoints G (ComplementaryModel ρ φ) :=
    (Homeomorph.setCongr (t := {x | φ x = 0}) (Set.ext fun x => (hB x).symm)).trans
      (show {x // φ x = 0} ≃ₜ _ from fixedPointsHomeomorph hρt)
  have h₁ : ∀ x : manifoldBoundary X m, IsLocallyEuclideanAt x m := by
    let := hX.chartedSpace
    rw [manifoldBoundary_eq_boundary]
    intro x
    have := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin m)) x
    rwa [finrank_euclideanSpace_fin] at this
  have h₂ := (h₁ (e.symm p)).map e.isOpenEmbedding
  rwa [e.apply_symm_apply] at h₂

end ComplementaryModel

section Existence

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d m : ℕ}
  {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X]

/-- **The model is an action with fixed point set of complementary dimension** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.2.1, p. 230), for a representation `ρ`
that is transitive on the unit sphere and a compact acyclic manifold `X` with boundary `φ⁻¹(0)`. -/
theorem ComplementaryModel.isComplementaryAction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous ρ)
    (hρt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ g, orthogonalOp ρ g u = v)
    (hX : IsManifoldWithBoundaryOfDim X m) (hXa : Cech.IsAcyclic X) {φ : X → ℝ} (hφ : Continuous φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hB : ∀ x, φ x = 0 ↔ x ∈ manifoldBoundary X m) :
    IsComplementaryAction ρ m (ComplementaryModel ρ φ) := by
  have hc := hasBoundaryCharts_of_isManifoldWithBoundaryOfDim hX hB
  have hn : d + 1 + m = m + d + 1 := by omega
  refine ⟨fun p => hn ▸ isLocallyEuclideanAt hφ hφ₀ hc p, isLocallySmooth hφ hφ₀ hc hG hρ,
    hn ▸ isIntCohomologySphere hφ hφ₀ hX hB hXa, fun p hp => exists_orbit_homeomorph hρt hρ hp, ?_⟩
  obtain ⟨x, hx⟩ := hX.nonempty_manifoldBoundary hXa
  exact ⟨fixedPointsHomeomorph hρt ⟨x, (hB x).2 hx⟩, Subtype.property _,
    isLocallyEuclideanAt_fixedPoints hX hB hρt _⟩

/-- **Existence in Theorem V.2.1** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.2.1, p. 230). Let `ρ` be an orthogonal action of the compact Lie group `G` that is
transitive on `Sᵈ`, and let `X` be a compact acyclic `(m + 1)`-manifold with boundary. Then there is
an action of `G` on a compact `(m + d + 1)`-manifold `M` that is an integral cohomology sphere, with
nonfixed orbits equivalent to `Sᵈ`, fixed point set of dimension `m` and orbit space homeomorphic
to `X`. -/
theorem exists_isComplementaryAction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hρ : Continuous ρ)
    (hρt : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ∃ g, orthogonalOp ρ g u = v)
    (hX : IsManifoldWithBoundaryOfDim X m) (hXa : Cech.IsAcyclic X) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : MulAction G M), T2Space M ∧
      SecondCountableTopology M ∧ CompactSpace M ∧ ContinuousSMul G M ∧
      IsComplementaryAction ρ m M ∧ Nonempty (orbitRel.Quotient G M ≃ₜ X) := by
  obtain ⟨φ, hφ, hφ₀, hB⟩ := hX.exists_boundaryFunction hXa
  have := hX.secondCountableTopology
  obtain ⟨e, -⟩ := ComplementaryModel.exists_quotientHomeomorph (ρ := ρ) hρt hφ hφ₀
  exact ⟨ComplementaryModel ρ φ, inferInstance, inferInstance, inferInstance, inferInstance,
    ComplementaryModel.compactSpace hφ, ComplementaryModel.continuousSMul hρ,
    ComplementaryModel.isComplementaryAction hG hρ hρt hX hXa hφ hφ₀ hB, ⟨e⟩⟩

end Existence

end TopComb
