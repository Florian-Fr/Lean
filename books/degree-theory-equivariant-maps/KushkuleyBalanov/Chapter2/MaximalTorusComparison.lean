module

public import KushkuleyBalanov.Chapter2.TorusComparison
public import TopComb.EquivariantHomotopy.HomotopyRepLie.SphericalSpaces
public import TopComb.TransformationGroups.ComparisonLocallyConnected.AntipodalDegree
public import TopComb.TransformationGroups.FiniteSubgroupModulus
public import TopComb.TransformationGroups.LieRank
public import TopComb.TransformationGroups.SphereHomogeneous
public import TopComb.TransformationGroups.ToralFixedSets
import Mathlib.Topology.Separation.Connected

/-!
# Chapter 2, §2.2. Comparison of degrees for compact Lie groups

Corollary 2.9 (p. 39) concerns equivariant maps of a manifold with an action of a compact Lie group
`G` to a sphere, for infinite groups the equality of the degrees. It is proved here if some torus of
`G` lies in no isotropy group outside the set `N` of the prescribed homotopy, for instance if these
groups have smaller rank than `G`. The group need not be connected, the action need not be
effective, and no condition on the fixed sets in the sphere is required. The statement is an
application of Corollary 2.3 to the torus. For actions without a prescribed homotopy see also
`KushkuleyBalanov.corollary_3_5_of_no_maximalRank`.

For an isotropy group which contains a maximal torus the degrees of two equivariant maps can differ:
see `KushkuleyBalanov.exists_degree_ne_of_transitive`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TopComb
open TauCeti.Lie (IsTorus IsMaximalTorus)
open TauCeti (HomologicalOrientation)

namespace KushkuleyBalanov

section Comparison

open unitInterval

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- If a compact Lie group acts on a Hausdorff space with finitely many orbit types on an invariant
set, then a closed commutative subgroup has only finitely many isotropy groups on this set. -/
theorem finite_stabilizers_subgroup {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] {A : Set X} (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hfin : (orbitTypeOf G '' A).Finite) {T : Subgroup G} (hT : IsClosed (T : Set G))
    [IsMulCommutative T] : (stabilizer T '' A).Finite := by
  let B : SubMulAction G X := ⟨A, fun g x hx => hA g x hx⟩
  have hB : (range (orbitTypeOf G : B → OrbitType G)).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, x.2, by rw [orbitTypeOf, orbitTypeOf, SubMulAction.stabilizer_of_subMul]⟩
  have h := finite_orbitTypes_subgroup hG hB hT
  refine Set.Finite.of_finite_image (f := OrbitType.mk) (h.subset ?_) ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨x, hx⟩, congrArg OrbitType.mk ?_⟩
    ext t
    exact Subtype.ext_iff
  · intro H _ K _ h
    obtain ⟨t, rfl⟩ := orbitType_mk_eq_mk_iff.mp h
    ext s
    simp [Subgroup.mem_map, mul_comm' t]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G M] [ContinuousSMul G M]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
  (hfin : (orbitTypeOf G '' Nᶜ).Finite)

include hG hφ hψ hH h₀ h₁ hfin

/-- **Corollary 2.9** (p. 39) for a compact Lie group `G` with a torus `T` which is contained in no
isotropy group outside `N`. Two equivariant maps from `M` to the sphere which are equivariantly
homotopic on `N` have the same degree. -/
theorem corollary_2_9_torus {T : Subgroup G} (hT : IsTorus T)
    (ht : ∀ x ∉ N, ¬ T ≤ stabilizer G x) : o.degree oS hE φ = o.degree oS hE ψ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hc := hT.isMulCommutative
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed)
  have hst := finite_stabilizers_subgroup hG (A := Nᶜ)
    (fun g x hx h => hx (by simpa using hN g⁻¹ _ h)) hfin hT.isClosed
  let j : (Fin k → Circle) →* G := T.subtype.comp e.symm.toMulEquiv.toMonoidHom
  have hj : Continuous j := continuous_subtype_val.comp e.symm.continuous
  let _ : MulAction (Fin k → Circle) M := MulAction.compHom M j
  let _ : MulAction (Fin k → Circle) (sphere (0 : V) 1) := MulAction.compHom _ j
  have : ContinuousSMul (Fin k → Circle) M :=
    ⟨(hj.comp continuous_fst).smul continuous_snd⟩
  have : ContinuousConstSMul (Fin k → Circle) (sphere (0 : V) 1) :=
    ⟨fun g => continuous_const_smul (j g)⟩
  refine corollary_2_3 o hE oS φ ψ (fun g => hφ (j g)) (fun g => hψ (j g))
    (fun g => hN (j g)) H (fun g => hH (j g)) h₀ h₁ (fun x hx => ?_) ?_
  · by_contra hn
    refine ht x hn fun t h => ?_
    have h1 : j (e ⟨t, h⟩) • x = x := hx (e ⟨t, h⟩)
    have h2 : j (e ⟨t, h⟩) = t := congrArg Subtype.val (e.symm_apply_apply ⟨t, h⟩)
    rwa [h2] at h1
  · refine (hst.image fun L => L.comap e.symm.toMulEquiv.toMonoidHom).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- **Corollary 2.9** (p. 39) for a compact Lie group `G` such that no isotropy group outside `N`
contains a maximal torus of `G`. -/
theorem corollary_2_9_maximalTorus
    (ht : ∀ x ∉ N, ∀ T : Subgroup G, IsMaximalTorus T → ¬ T ≤ stabilizer G x) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨T, hT, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG (K := ⊤) isClosed_univ
    TauCeti.Lie.isTorus_bot bot_le
  have hT' := isMaximalTorusOf_top_iff.1 hT
  exact corollary_2_9_torus o hE oS hG φ ψ hφ hψ hN H hH h₀ h₁ hfin hT'.isTorus
    fun x hx => ht x hx T hT'

/-- **Corollary 2.9** (p. 39) for a compact Lie group `G` such that the isotropy groups outside `N`
have smaller rank than `G`. -/
theorem corollary_2_9_lieRank
    (hr : ∀ x ∉ N, lieRank (stabilizer G x) < lieRank (⊤ : Subgroup G)) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  refine corollary_2_9_maximalTorus o hE oS hG φ ψ hφ hψ hN H hH h₀ h₁ hfin fun x hx T hT hle => ?_
  have hc : IsClosed (stabilizer G x : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const :
      Continuous fun g : G => g • x)
  exact (hr x hx).ne (isMaximalTorusOf_of_isMaximalTorus hG hc hT hle).2

end Comparison

section Transitive

open Matrix

/-- The action of the orthogonal group on the unit sphere of the Euclidean space. -/
@[reducible] def orthogonalSphereAction (n : ℕ) :
    MulAction (orthogonalGroup (Fin n) ℝ) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) where
  smul A x := ⟨A • (x : EuclideanSpace ℝ (Fin n)), by
    rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_smul, mem_sphere_zero_iff_norm.mp x.2]⟩
  one_smul x := Subtype.ext (one_smul _ (x : EuclideanSpace ℝ (Fin n)))
  mul_smul A B x := Subtype.ext (mul_smul A B (x : EuclideanSpace ℝ (Fin n)))

attribute [local instance] orthogonalSphereAction

/-- **Maps which commute with a transitive action** (compare Corollary 2.9, p. 39). The orthogonal
group `O(3)` is an infinite compact Lie group, so that the lcm of the orders of its finite subgroups
is `0` in the convention of p. 38, and it acts transitively on `S²`; all orbits are principal. The
identity and the antipodal map are equivariant and have the degrees `1` and `-1`. The isotropy
groups contain maximal tori of `O(3)`. -/
theorem exists_degree_ne_of_transitive :
    TopologicalGroup.IsFiniteDimRealLieGroup (orthogonalGroup (Fin 3) ℝ) ∧
    ContinuousSMul (orthogonalGroup (Fin 3) ℝ) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    IsPretransitive (orthogonalGroup (Fin 3) ℝ) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    finiteSubgroupModulus (orthogonalGroup (Fin 3) ℝ) = 0 ∧
    ∃ (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (EuclideanSpace ℝ (Fin (1 + 1))) (1 + 1))
      (φ ψ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ (g : orthogonalGroup (Fin 3) ℝ) x, φ (g • x) = g • φ x) ∧
      (∀ (g : orthogonalGroup (Fin 3) ℝ) x, ψ (g • x) = g • ψ x) ∧
      o.degree o finrank_euclideanSpace_fin φ = 1 ∧
      o.degree o finrank_euclideanSpace_fin ψ = -1 := by
  have hG := isFiniteDimRealLieGroup_orthogonalGroup 3
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 1 + 1 + 1) := ⟨by simp⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := 1)
  have : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SphereDegree.nontrivial_sphere
  have ht : IsPretransitive (orthogonalGroup (Fin 3) ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨A, hA⟩ := (orbit_single_zero_eq_sphere 2).ge x.2
    obtain ⟨B, hB⟩ := (orbit_single_zero_eq_sphere 2).ge y.2
    refine ⟨B * A⁻¹, Subtype.ext ?_⟩
    change (B * A⁻¹) • (x : EuclideanSpace ℝ (Fin 3)) = y
    rw [mul_smul, ← hB, ← show A • sphereBasePoint 2 = (x : EuclideanSpace ℝ (Fin 3)) from hA,
      inv_smul_smul]
  have hi : Infinite (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := PreconnectedSpace.infinite
  have : Infinite (orthogonalGroup (Fin 3) ℝ) :=
    Infinite.of_surjective _ (MulAction.surjective_smul (orthogonalGroup (Fin 3) ℝ)
      (Classical.arbitrary (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
  have := continuousSMul_orthogonalGroup_euclideanSpace 3
  obtain ⟨o⟩ := SphereDegree.nonempty_orientation_sphere
    (V := EuclideanSpace ℝ (Fin 3)) (n := 1 + 1)
    le_rfl
  refine ⟨hG, ⟨?_⟩, ht, finiteSubgroupModulus_eq_zero_iff.mpr (exists_large_finite_subgroup hG), o,
    .id _, ⟨fun x => -x, continuous_neg⟩, fun _ _ => rfl, fun g x => Subtype.ext ?_,
    o.degree_id _, ?_⟩
  · exact ((continuous_fst.smul (continuous_subtype_val.comp continuous_snd) :
      Continuous fun p : orthogonalGroup (Fin 3) ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        p.1 • (p.2 : EuclideanSpace ℝ (Fin 3)))).subtype_mk _
  · exact (smul_neg g (x : EuclideanSpace ℝ (Fin 3))).symm
  · exact (LocallyConnectedComparison.degree_antipode (m := 1) o).trans (by norm_num)

end Transitive

end KushkuleyBalanov
