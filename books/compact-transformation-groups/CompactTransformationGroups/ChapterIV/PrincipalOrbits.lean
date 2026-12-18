module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.OrthogonalOrbitTypes
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Principal orbits: Exercise II.2 and Section IV.3

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): Exercise II.2 (p. 112) and results of Section IV.3 (pp. 179–181).

Encodings. A compact Lie group is a compact group with a smooth structure `LieGroup I ∞ G`
modelled on a finite-dimensional real space `E`. An orthogonal action on `ℝⁿ` is a continuous
homomorphism `ρ : G →* O(n)`, acting through `orthogonalMulAction ρ`; the orbit types occurring in
a `G`-space `X` are the values of `TopComb.orbitTypeOf G : X → OrbitType G`.

In Section IV.3, `M` is a topological `n`-manifold: a Hausdorff, second countable space with
charts to `ℝⁿ` (`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`), on which `G` acts continuously
and locally smoothly (`TopComb.IsLocallySmooth`), with `M/G` connected. The points of type `G/H`
form `TopComb.pointsOfType G H`. A principal isotropy group is `TopComb.IsPrincipalIsotropy`;
principal, exceptional and singular orbits are `TopComb.IsPrincipalOrbit`,
`TopComb.IsExceptionalOrbit` and `TopComb.IsSingularOrbit`, the last two defined by the
finiteness of `G_x/H` for a principal isotropy group `H ⊆ G_x` (Bredon's "dim `K/H` > 0" for a
compact Lie group `K = G_x` is the infiniteness of `K/H`). A linear slice at `x` is a slice `S`
with a homeomorphism `e : S ≃ ℝᵐ` carrying the action of `K = G_x` on `S` to a continuous
orthogonal representation `ρ` of `K`, as in `TopComb.IsLinearSlice`; Bredon's tube
`G ×_K V` is the saturation `G(S)` of the slice, and points `v ∈ V = ℝᵐ` correspond to the
points `e⁻¹(v)` of `S`.
-/

@[expose] public section

open Set MulAction TopComb Pointwise

open scoped ContDiff

namespace CompactTransformationGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

include I in
/-- **Exercise II.2** (p. 112). An orthogonal action of a compact Lie group on `ℝⁿ` has only a
finite number of orbit types. -/
theorem exercise_II_2 {n : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    letI := orthogonalMulAction ρ
    (range (orbitTypeOf G : EuclideanSpace ℝ (Fin n) → OrbitType G)).Finite :=
  finite_range_orbitTypeOf_orthogonalMulAction ρ (isFiniteDimRealLieGroup_of_lieGroup I G) hρ

section Manifold


include I in
/-- **Theorem IV.3.1** (p. 179). Let the compact Lie group `G` act locally smoothly on the
`n`-manifold `M` with `M/G` connected. There is a maximum orbit type `G/H` (`H` is conjugate to a
subgroup of each isotropy group). The union `M_(H)` of the orbits of type `G/H` is open and dense
in `M`, and its image in `M/G` is connected. -/
theorem theorem_IV_3_1 {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)] :
    ∃ H : Subgroup G, IsPrincipalIsotropy G M H ∧ IsOpen (pointsOfType G H : Set M) ∧
      Dense (pointsOfType G H : Set M) ∧
      IsConnected (Quotient.mk (orbitRel G M) '' pointsOfType G H) := by
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  exact exists_isPrincipalIsotropy_of_isLocallySmooth (isFiniteDimRealLieGroup_of_lieGroup I G) hM

include I in
/-- **Theorem IV.3.2 (i)** (p. 181). Let the compact Lie group `G` act locally smoothly on the
`n`-manifold `M` with `M/G` connected, let `x ∈ M`, `K = G_x`, and let `V = ℝᵐ` be a linear
slice at `x`. Let `v ∈ V`. Then `K(v)` is principal, exceptional or singular for `K` on `V`
according as `G(v)` is principal, exceptional or singular for `G` on `M`. -/
theorem theorem_IV_3_2_i {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)]
    {x : M} {S : Set M} {m : ℕ} (hS : IsSlice G x S)
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : M) = (k : G) • (e.symm v : M)) :
    letI := orthogonalMulAction ρ
    ∀ v : EuclideanSpace ℝ (Fin m),
      (IsPrincipalOrbit (stabilizer G x) v ↔ IsPrincipalOrbit G (e.symm v : M)) ∧
      (IsExceptionalOrbit (stabilizer G x) v ↔ IsExceptionalOrbit G (e.symm v : M)) ∧
      (IsSingularOrbit (stabilizer G x) v ↔ IsSingularOrbit G (e.symm v : M)) := by
  let _ := orthogonalMulAction ρ
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  exact fun v => ⟨isPrincipalOrbit_coe_symm_iff ρ e hG hM hS hρ he v,
    isExceptionalOrbit_coe_symm_iff ρ e hG hM hS hρ he v,
    isSingularOrbit_coe_symm_iff ρ e hG hM hS hρ he v⟩

include I in
/-- **Theorem IV.3.2 (ii)** (p. 181). In the setting of `theorem_IV_3_2_i`, if `H ⊆ K` is a
principal isotropy group for `K` on `V`, then `H` is principal for `G` on `M`, and `G(x)` is
nonsingular iff `K/H` is finite. In this case `H` is normal in `K` and is precisely the
noneffective part of `K` on `V`. -/
theorem theorem_IV_3_2_ii {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)]
    {x : M} {S : Set M} {m : ℕ} (hS : IsSlice G x S)
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : M) = (k : G) • (e.symm v : M)) :
    letI := orthogonalMulAction ρ
    ∀ H : Subgroup (stabilizer G x),
      IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H →
        IsPrincipalIsotropy G M (H.map (stabilizer G x).subtype) ∧
        (¬IsSingularOrbit G x ↔ H.FiniteIndex) ∧
        (H.FiniteIndex → H.Normal ∧
          ∀ k : stabilizer G x, k ∈ H ↔ ∀ v : EuclideanSpace ℝ (Fin m), k • v = v) :=
  isPrincipalIsotropy_slice ρ e (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hρ he

include I in
/-- **Theorem IV.3.2 (iii)** (p. 181). In the setting of `theorem_IV_3_2_i`, `G(x)` is principal
iff `K = G_x` acts trivially on `V`. -/
theorem theorem_IV_3_2_iii {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    [ConnectedSpace (orbitRel.Quotient G M)]
    {x : M} {S : Set M} {m : ℕ} (hS : IsSlice G x S)
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : M) = (k : G) • (e.symm v : M)) :
    letI := orthogonalMulAction ρ
    IsPrincipalOrbit G x ↔
      ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)), k • v = v :=
  isPrincipalOrbit_iff_forall_smul_eq ρ e (isFiniteDimRealLieGroup_of_lieGroup I G) hM hS hρ he

include I in
/-- **Theorem IV.3.2 (iv)** (p. 181). In the setting of `theorem_IV_3_2_i`, the points of type
`G/K` of the tube `G(S) ≅ G ×_K V`, `K = G_x`, are the translates of the points of `S`
corresponding to the fixed points `V^K`: `(G ×_K V)_(K) = G ×_K V^K`. -/
theorem theorem_IV_3_2_iv {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] {x : M} {S : Set M} {m : ℕ} (hS : IsSlice G x S)
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : M) = (k : G) • (e.symm v : M)) :
    letI := orthogonalMulAction ρ
    (univ : Set G) • S ∩ pointsOfType G (stabilizer G x) =
      (univ : Set G) • ((fun v => (e.symm v : M)) ''
        {v : EuclideanSpace ℝ (Fin m) | ∀ k : stabilizer G x, k • v = v}) :=
  have := (isFiniteDimRealLieGroup_of_lieGroup I G).isTopologicalGroup
  univ_smul_inter_pointsOfType_stabilizer ρ e hS he

include I in
/-- **Theorem IV.3.2 (v)** (p. 181). In the setting of `theorem_IV_3_2_i`, if `H ⊆ K` is a
principal isotropy group for `K` on `V`, then the points of type `G/H` of the tube
`G(S) ≅ G ×_K V` are the translates of the points of `S` corresponding to `V_(H)`:
`(G ×_K V)_(H) = G ×_K V_(H)`. -/
theorem theorem_IV_3_2_v {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] {x : M} {S : Set M} {m : ℕ} (hS : IsSlice G x S)
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (he : ∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : M) = (k : G) • (e.symm v : M)) :
    letI := orthogonalMulAction ρ
    ∀ H : Subgroup (stabilizer G x),
      IsPrincipalIsotropy (stabilizer G x) (EuclideanSpace ℝ (Fin m)) H →
        (univ : Set G) • S ∩ pointsOfType G (H.map (stabilizer G x).subtype) =
          (univ : Set G) • ((fun v => (e.symm v : M)) ''
            (pointsOfType (stabilizer G x) H : Set (EuclideanSpace ℝ (Fin m)))) :=
  have := (isFiniteDimRealLieGroup_of_lieGroup I G).isTopologicalGroup
  univ_smul_inter_pointsOfType_map_subtype ρ e hS hρ he

include I in
/-- **Exercise IV.1** (p. 222), for effective actions. The principal isotropy group of an
effective locally smooth action of a compact abelian Lie group on an `n`-manifold `M` with `M/G`
connected is trivial. -/
theorem exercise_IV_1 {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousSMul G M] (hab : ∀ a b : G, a * b = b * a) [FaithfulSMul G M]
    (hM : IsLocallySmooth G M) [ConnectedSpace (orbitRel.Quotient G M)] :
    IsPrincipalIsotropy G M ⊥ ∧ ∀ H : Subgroup G, IsPrincipalIsotropy G M H → H = ⊥ := by
  have : Nonempty M := let ⟨q⟩ := (inferInstance : Nonempty (orbitRel.Quotient G M)); ⟨q.out⟩
  exact ⟨isPrincipalIsotropy_bot_of_commute (isFiniteDimRealLieGroup_of_lieGroup I G) hM hab,
    fun H hH => hH.eq_bot_of_commute hab⟩

end Manifold

end CompactTransformationGroups
