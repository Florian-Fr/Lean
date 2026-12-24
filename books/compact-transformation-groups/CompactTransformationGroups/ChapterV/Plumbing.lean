module

public import TopComb.TransformationGroups.PlumbingChainDisk
public import TopComb.TransformationGroups.UnitaryOverDiskChernTheorem

/-!
# Theorem V.8.1 (plumbing according to a chain) and the homology spheres of Example V.5.2

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.8.1 (p. 271), for the tree `A_k` with `k ≥ 1` vertices in a line, and of the part of
Example V.5.2 (pp. 251–252) on the linear action of `U(n)` on `S^{4n-1}` and on homology spheres.

Encodings for Theorem V.8.1.
* `O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ`, acting on `ℝⁿ⁺¹ = ℝ × ℝⁿ` through the second factor;
  its fixed points on `Sⁿ` are `±x₀ = (±1, 0)`.
* The tangent disk bundle `E(τ_n)` of `Sⁿ` is `TopComb.TangentDisk n`, the space of pairs
  `(u, v)`, `u ∈ Sⁿ`, `v ∈ ℝⁿ⁺¹`, `|v| ≤ 1`, `v ⊥ u`, with the diagonal action.
* The trivializations `Dⁿ × Dⁿ → E(τ_n)` over invariant disks about `x₀` and `-x₀` are
  `TopComb.TangentDisk.chart` and its composition with `TopComb.TangentDisk.reflect`, the map
  induced by the reflection `(a, x) ↦ (-a, x)` of `Sⁿ`. The disks are `{±a ≥ 4/5}`; the disk about
  `x₀` is parametrized by `x ↦ (√(1 - |3x/5|²), 3x/5)`, and the fibre over it by parallel transport
  along the great circles through `x₀`. Both maps are equivariant.
* The plumbing `P^{2n}(A_k)` is `TopComb.Plumbing n k`, the quotient of `k` disjoint copies of
  `E(τ_n)` by the identification of `(x, y) ∈ Dⁿ × Dⁿ` over the disk about `-x₀` in the copy `i`
  with `(y, x) ∈ Dⁿ × Dⁿ` over the disk about `x₀` in the copy `i + 1`.
* Its boundary `∂P^{2n}(A_k)` is `TopComb.PlumbingBoundary n k`: the points of the plumbing all of
  whose representatives in the copies of `E(τ_n)` are unit tangent vectors. It is glued from `k`
  copies of the unit tangent sphere bundle, without the parts over the interiors of the disks used
  for the plumbing (`plumbing_boundary`).
* `Σ_k^{2n-1}` is `TopComb.SigmaSpace n k`, over `D²` it is `TopComb.sigmaSpaceOver hn k`
  (`CompactTransformationGroups/ChapterV/LensClassification.lean`), and "equivalent `O(n)`-spaces"
  are equivariantly homeomorphic. `H₁(X; ℤ)` is integral singular homology `TopComb.SingularH₁ X`.

* The construction of Section V.8, pp. 267–269: `plumbing_chain`, `plumbing_boundary`.
* Theorem V.8.1: `theorem_V_8_1`; over `D²`: `theorem_V_8_1_disk`. The case `k = 1` is also
  `theorem_V_8_1_one` (`CompactTransformationGroups/ChapterV/PlumbingOne.lean`), by
  `plumbing_boundary_one`.

Encodings for Example V.5.2 (see also `CompactTransformationGroups/ChapterV/PlumbingOne.lean`).
* `n = m + 2`, `U(n)` is `Matrix.unitaryGroup (Fin 2 ⊕ Fin m) ℂ`, `U(n - 1)` and `U(n - 2)` are the
  subgroups `TopComb.unitaryStabOne m` and `TopComb.unitaryStabTwo m` fixing the first, and the
  first two, basis vectors. A `U(n)`-space `W` over `D³` with orbit type `U(n)/U(n - 1)` over `S²`
  and `U(n)/U(n - 2)` over the interior is a `TopComb.SpaceOver (TopComb.diskOrbitType m) W`; its
  singular bundle `σ` is `s.singularPart TopComb.diskThreeCollar`, and `c₁(σ)` is read as the
  clutching degree `TopComb.clutchingDegree`.
* `S^{4n-1}` is `TopComb.UnitarySphere m`, the pairs `(u, v) ∈ ℂⁿ × ℂⁿ` with `|u|² + |v|² = 1` as
  `n × 2` matrices with columns `u`, `v`, and `U(n)` acts by `g (u, v) = (g u, g v)`.
* The reflection of `D³` is `f(x₀, x₁, x₂) = (x₀, x₁, -x₂)` (`TopComb.reflectDiskThree`), and
  `f^* W` is `TopComb.SpaceOver.reflect s`, the same `U(n)`-space with its orbit map followed by
  `f`.
* Homology spheres are integral Čech cohomology spheres `TopComb.Cech.IsIntCohomologySphere W r`:
  `Ȟⁱ(W; ℤ) ≅ Ȟⁱ(Sʳ; ℤ)` for all `i`. `Ȟⁱ(X; ℤ)` is `TopComb.Cech.IntCohomology X i`.
* `T` is the torus `TopComb.unitaryTorus m` of the matrices `diag(1, z₂, …, z_n)`.

* The linear action: `example_V_5_2_linear`. The reflection: `example_V_5_2_reflection`.
* `W^T` and `H²(W^T; ℤ) ≈ ℤ_k`: `example_V_5_2_fixed_torus`.
* The homology spheres: `example_V_5_2_homology_spheres`.
-/

@[expose] public section

noncomputable section

open Metric MulAction Matrix TopComb

open scoped RealInnerProductSpace

namespace CompactTransformationGroups

/-- **The plumbing according to the chain `A_k`** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 267–269). `P^{2n}(A_k)` is a compact Hausdorff `O(n)`-space with the quotient topology
of `k` disjoint copies of `E(τ_n)`; two points of the copies give the same point exactly when they
are equal or, in one of the two orders, are `(x, y)` over the disk about `-x₀` in the copy `i` and
`(y, x)` over the disk about `x₀` in the copy `i + 1`. The trivialization `φ : Dⁿ × Dⁿ → E(τ_n)`
over the disk about `x₀` is equivariant, injective, has the image `{a ≥ 4/5}`, preserves the norm in
the fibres and is given by the stated formula. -/
theorem plumbing_chain (n k : ℕ) :
    CompactSpace (Plumbing n k) ∧ T2Space (Plumbing n k) ∧
    Topology.IsQuotientMap (Plumbing.mk : Fin k × TangentDisk n → Plumbing n k) ∧
    (∀ p q : Fin k × TangentDisk n, Plumbing.mk p = Plumbing.mk q ↔
      p = q ∨ PlumbingGlue p q ∨ PlumbingGlue q p) ∧
    (∀ p q : Fin k × TangentDisk n, PlumbingGlue p q ↔ (p.1 : ℕ) + 1 = q.1 ∧
      ∃ x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        p.2 = (TangentDisk.chart (x, y)).reflect ∧ q.2 = TangentDisk.chart (y, x)) ∧
    (∀ (A : orthogonalGroup (Fin n) ℝ) (p : Fin k × TangentDisk n),
      A • Plumbing.mk p = Plumbing.mk (p.1, A • p.2)) ∧
    ((∀ (A : orthogonalGroup (Fin n) ℝ) (x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        TangentDisk.chart (TangentDisk.ballSmul A x, TangentDisk.ballSmul A y) =
          A • TangentDisk.chart (x, y)) ∧
      Continuous (TangentDisk.chart (n := n)) ∧ Function.Injective (TangentDisk.chart (n := n)) ∧
      Set.range (TangentDisk.chart (n := n)) = {p | 4 / 5 ≤ p.val.1.1} ∧
      (∀ x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (TangentDisk.chart (x, y)).val.2.1 ^ 2 + ‖(TangentDisk.chart (x, y)).val.2.2‖ ^ 2 =
          ‖y.1‖ ^ 2) ∧
      ∀ x y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (TangentDisk.chart (x, y)).val =
          ((√(1 - ‖(3 / 5 : ℝ) • x.1‖ ^ 2), (3 / 5 : ℝ) • x.1),
            (-⟪(3 / 5 : ℝ) • x.1, y.1⟫, y.1 - (⟪(3 / 5 : ℝ) • x.1, y.1⟫ /
              (1 + √(1 - ‖(3 / 5 : ℝ) • x.1‖ ^ 2))) • (3 / 5 : ℝ) • x.1))) := by
  refine ⟨inferInstance, inferInstance, Plumbing.isQuotientMap_mk, fun _ _ => Plumbing.mk_eq_iff,
    fun _ _ => Iff.rfl, fun _ _ => rfl, fun A x y => TangentDisk.chart_smul (x, y) A,
    TangentDisk.continuous_chart, TangentDisk.chart_injective,
    Set.ext fun _ => TangentDisk.mem_range_chart_iff, fun x y => ?_, fun _ _ => rfl⟩
  have h : (TangentDisk.chart (x, y)).height ≠ -1 := by
    linarith [TangentDisk.four_fifths_le_height_chart (x, y)]
  rw [← TangentDisk.norm_coord h, TangentDisk.coord_chart]

/-- **The boundary of the plumbing** (Bredon, *Introduction to Compact Transformation Groups*,
p. 269). `∂P^{2n}(A_k)` is the invariant set of the points of `P^{2n}(A_k)` all of whose
representatives are unit tangent vectors. The point of `(u, v)`, `u = (a, x)`, in the copy
`i = 0, …, k - 1` lies in it exactly when `|v| = 1` and `u` does not lie in the interior
`{a < -4/5}` of the disk about `-x₀` (if `i + 1 < k`) or in the interior `{a > 4/5}` of the disk
about `x₀` (if `i ≥ 1`). -/
theorem plumbing_boundary (n k : ℕ) :
    (∀ z : Plumbing n k, z ∈ plumbingBoundary n k ↔ ∀ p : Fin k × TangentDisk n,
      Plumbing.mk p = z → p.2.val.2.1 ^ 2 + ‖p.2.val.2.2‖ ^ 2 = 1) ∧
    (∀ p : Fin k × TangentDisk n, Plumbing.mk p ∈ plumbingBoundary n k ↔
      p.2.val.2.1 ^ 2 + ‖p.2.val.2.2‖ ^ 2 = 1 ∧ ((p.1 : ℕ) + 1 < k → -(4 / 5) ≤ p.2.val.1.1) ∧
        (0 < (p.1 : ℕ) → p.2.val.1.1 ≤ 4 / 5)) ∧
    Topology.IsEmbedding (PlumbingBoundary.val : PlumbingBoundary n k → Plumbing n k) ∧
    Set.range (PlumbingBoundary.val : PlumbingBoundary n k → Plumbing n k) =
      plumbingBoundary n k ∧
    ∀ (A : orthogonalGroup (Fin n) ℝ) (z : PlumbingBoundary n k), (A • z).val = A • z.val :=
  ⟨fun _ => Iff.rfl, fun _ => Plumbing.mk_mem_plumbingBoundary_iff,
    Topology.IsEmbedding.subtypeVal, Subtype.range_coe, fun _ _ => rfl⟩

/-- **The boundary of the plumbing for `k = 1`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 269). `P^{2n}(A_1)` is `E(τ_n)`, and its boundary is the unit tangent sphere bundle of
`Sⁿ` with the action of `O(n)`. -/
theorem plumbing_boundary_one (n : ℕ) :
    ∃ e : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (UnitTangentSphere n)
      (PlumbingBoundary n 1), ∀ p : UnitTangentSphere n,
        ∃ q : TangentDisk n, q.val = p.val ∧ (e p).val = Plumbing.mk (0, q) :=
  ⟨plumbingBoundaryOneEquiv n, fun p => ⟨p.toDisk, rfl, rfl⟩⟩

/-- **Theorem V.8.1** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.8.1
(p. 271)). For `k ≥ 1` the `O(n)`-space `∂P^{2n}(A_k)`, the boundary of the equivariant plumbing of
`k` copies of the tangent disk bundle of `Sⁿ` according to the tree `A_k`, is equivalent to the
`O(n)`-space `Σ_{k+1}^{2n-1}` of Chapter I, Section 7. -/
theorem theorem_V_8_1 (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (PlumbingBoundary n k)
      (SigmaSpace n ((k + 1 : ℕ) : ℤ))) :=
  nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace n hk

/-- **Theorem V.8.1 over `D²`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.8.1 and its proof (pp. 271–272)). For `n ≥ 2` and `k ≥ 1`, `∂P^{2n}(A_k)` is an
`O(n)`-space over `D²` with orbit type `O(n)/O(n - 1)` over the circle and `O(n)/O(n - 2)` over the
interior; for every identification of its orbit space with `D²` it is equivalent to `Σ_{k+1}^{2n-1}`
over `D²`; and the first homology group of the fixed set of `O(n - 2)` is cyclic of order `k + 1`.
-/
theorem theorem_V_8_1_disk {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Nonempty (SpaceOver (diskOrbitStructure n) (PlumbingBoundary n k)) ∧
    (∀ s : SpaceOver (diskOrbitStructure n) (PlumbingBoundary n k),
      (sigmaSpaceOver hn ((k + 1 : ℕ) : ℤ)).Equivalent s) ∧
    Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) (PlumbingBoundary n k)) ≃+
      ZMod (k + 1)) :=
  ⟨nonempty_plumbingBoundary_spaceOver hn hk, sigmaSpaceOver_equivalent_plumbingBoundary hn hk,
    nonempty_addEquiv_singularH₁_plumbingBoundary hn hk⟩

/-! ### Example V.5.2 -/

/-- **Example V.5.2, the linear action** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 251)). `S^{4n-1}`, the unit sphere of the space `ℂⁿ × ℂⁿ` of real dimension `4n`,
with the diagonal action of `U(n)`, `n = m + 2`, is a `U(n)`-space over `D³` by the orbit map
`(u, v) ↦ (2 Re ⟨u, v⟩, -2 Im ⟨u, v⟩, |u|² - |v|²)`, with orbit type `U(n)/U(n - 1)` over `S²` and
`U(n)/U(n - 2)` over the interior. Its class `c₁(σ)` is `1`. -/
theorem example_V_5_2_linear (m : ℕ) :
    (∀ (g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (A : UnitarySphere m), (g • A).val = g.1 * A.val) ∧
    (∃ e : UnitarySphere m ≃ₜ sphere (0 : EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) 1,
      ∀ A i j, (e A : EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) (i, j) = A.val i j) ∧
    Module.finrank ℝ (EuclideanSpace ℂ ((Fin 2 ⊕ Fin m) × Fin 2)) = 4 * (m + 2) ∧
    (∀ A : UnitarySphere m,
      ((unitarySphereSpaceOver m).proj A : EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 ![2 * (∑ i, star (A.val i 0) * A.val i 1).re,
          -2 * (∑ i, star (A.val i 0) * A.val i 1).im,
          ∑ i, ‖A.val i 0‖ ^ 2 - ∑ i, ‖A.val i 1‖ ^ 2]) ∧
    (∀ A : UnitarySphere m, orbitTypeOf (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) A =
      diskOrbitType m ((unitarySphereSpaceOver m).proj A)) ∧
    clutchingDegree ((unitarySphereSpaceOver m).singularPart diskThreeCollar)
      (diskOrbitType_onI_zero m) = 1 := by
  refine ⟨fun _ _ => rfl, ⟨UnitarySphere.homeomorphSphere, fun _ _ _ => rfl⟩,
    UnitarySphere.finrank_pairs, fun A => ?_, UnitarySphere.orbitTypeOf_eq,
    clutchingDegree_unitarySphere⟩
  have h (j : Fin 2) : ((A.valᴴ * A.val) j j).re = ∑ i, ‖A.val i j‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [unitarySphereSpaceOver_proj, UnitarySphere.coe_base, DiagonalSphere.bloch, h, h]
  rfl

section Spaces

variable {m : ℕ} {W : Type} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W]

/-- **Example V.5.2, the reflection** (Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 252)). For the reflection `f` of `D³`, the space `f^* W` has the class
`-c₁(σ)`. -/
theorem example_V_5_2_reflection (s : SpaceOver (diskOrbitType m) W) :
    (∀ x : DiskThree, (reflectDiskThree x : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![x.1 0, x.1 1, -x.1 2]) ∧
    (∀ w, s.reflect.proj w = reflectDiskThree (s.proj w)) ∧
    clutchingDegree (s.reflect.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) =
      -clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) :=
  ⟨reflectDiskThree_apply, fun _ => rfl, clutchingDegree_reflect s⟩

/-- **Example V.5.2, the fixed set of the torus** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 252)). Let `T` be the torus of the matrices `diag(1, z₂, …, z_n)`. Then
`W^T` consists of the points with isotropy group `U(n - 1)`, these lie over `S²`, and
`Ȟ²(W^T; ℤ) ≅ ℤ/k`, `k = |c₁(σ)|`. -/
theorem example_V_5_2_fixed_torus (s : SpaceOver (diskOrbitType m) W) :
    (∀ g : unitaryGroup (Fin 2 ⊕ Fin m) ℂ, g ∈ unitaryTorus m ↔
      ∃ t : Fin (m + 1) → Circle, g.1 = Matrix.diagonal fun i =>
        ((Sum.elim ![1, t 0] (fun j => t j.succ) i : Circle) : ℂ)) ∧
    (∀ w : W, w ∈ fixedPoints (unitaryTorus m) W ↔
      stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) w = unitaryStabOne m ∧
        ‖(s.proj w : EuclideanSpace ℝ (Fin 3))‖ = 1) ∧
    Nonempty (Cech.IntCohomology (fixedPoints (unitaryTorus m) W) 2 ≃+
      ZMod (clutchingDegree (s.singularPart diskThreeCollar)
        (diskOrbitType_onI_zero m)).natAbs) := by
  refine ⟨fun g => ⟨?_, ?_⟩, mem_fixedPoints_unitaryTorus_iff s,
    nonempty_cohomologyTwoEquiv_fixedPoints s⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, h⟩
    exact ⟨t, Subtype.ext h.symm⟩

/-- **Example V.5.2, the homology spheres** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.5.2 (p. 252)). Let `W` be a Hausdorff `U(n)`-space over `D³`, `n = m + 2`, with
orbit type `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)` over the interior. Then `W` is an integral
Čech cohomology `(4n - 1)`-sphere if and only if `c₁(σ) = ±1`. If `W` is an integral Čech
cohomology sphere of any dimension, then `W` is equivalent over `D³` to `S^{4n-1}` with the linear
action or to its image under the reflection of `D³`; so up to equivalence of `U(n)`-spaces the
linear action is the only one of this kind on a homology sphere. -/
theorem example_V_5_2_homology_spheres (s : SpaceOver (diskOrbitType m) W) :
    (Cech.IsIntCohomologySphere W (4 * (m + 2) - 1) ↔
      clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) = 1 ∨
        clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) = -1) ∧
    (∀ r, Cech.IsIntCohomologySphere W r →
      s.Equivalent (unitarySphereSpaceOver m) ∨
        s.Equivalent (unitarySphereSpaceOver m).reflect) ∧
    ∀ r, Cech.IsIntCohomologySphere W r →
      Nonempty (EquivariantHomeomorph (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W (UnitarySphere m)) :=
  ⟨(unitaryOverDisk_isIntCohomologySphere_iff s).trans Int.natAbs_eq_iff,
    fun _ h => unitaryOverDisk_equivalent_or_reflect s h,
    fun _ h => nonempty_equivariantHomeomorph_unitarySphere s h⟩

end Spaces

end CompactTransformationGroups
