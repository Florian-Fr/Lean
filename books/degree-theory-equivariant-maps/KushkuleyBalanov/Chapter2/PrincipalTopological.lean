module

public import KushkuleyBalanov.Chapter2.Principal
public import TopComb.TransformationGroups.FiniteManifold
public import TopComb.TransformationGroups.FiniteSubgroupModulus

/-!
# Chapter 2. Principal orbits for topological actions

For a finite action by homeomorphisms, Newman's theorem and the dimension
estimate for closed sets of empty interior supply the dimension bound in
Corollaries 2.5 and 2.6. This deals with actions without linear slices as well
as the locally smooth case. A principal subgroup always exists and equals
the action kernel.
-/

@[expose] public section

open Set TopologicalSpace Module Metric MulAction TauCeti TopComb

namespace KushkuleyBalanov

private theorem actionKernel_subgroup_eq_bot {G M : Type*} [Group G] [MulAction G M]
    [FaithfulSMul G M] (K : Subgroup G) : actionKernel K M = ⊥ := by
  refine bot_unique fun k hk => Subgroup.mem_bot.mpr (Subtype.ext ?_)
  refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun x => ?_
  exact (mem_actionKernel_iff.mp hk x).trans (one_smul G x).symm

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M]
  (hE : finrank ℝ E = m + 1)
  (φ ψ : C(M, sphere (0 : V) 1))
  (o : HomologicalOrientation M E (m + 1))
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

include hE

section Finite

variable [Finite G]

/-- The estimate `dim M_{m−1} < dim M` used on p. 37, for topological actions.
The nonprincipal set consists of the points with stabilizer larger than the kernel. -/
theorem dim_nonprincipal :
    HasCoveringDimLE {x : M | stabilizer G x ≠ actionKernel G M} m := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  exact hasCoveringDimLE_ne_actionKernel_topological hE

section Equivariant

variable [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  (hs : ∀ x : M, stabilizer G x ≤ actionKernel G (sphere (0 : V) 1))

include hφ hψ hs

/-- **Corollary 2.5** (p. 37) for finite topological actions. The modulus
is the order of the effective quotient of the source action. -/
theorem corollary_2_5_topological_kernel :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD ((actionKernel G M).index : ℤ)] :=
  corollary_2_5_of_dim hE φ ψ o oS hφ hψ hs (dim_nonprincipal hE)

/-- **Corollary 2.5** (p. 37), with the modulus expressed using any
principal stabilizer `H`. The hypothesis on the sphere says that each
stabilizer occurring in the source fixes the whole sphere. -/
theorem corollary_2_5_topological {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (H.index : ℤ)] := by
  rw [hH.eq_actionKernel_topological (E := E)]
  exact corollary_2_5_topological_kernel hE φ ψ o oS hφ hψ hs

end Equivariant

variable (hi : ∀ (g : G) x, φ (g • x) = φ x)

include hi

/-- **Corollary 2.6** (p. 37) for finite topological actions. A map constant
on orbits has degree divisible by the order of the effective quotient. -/
theorem corollary_2_6_topological_kernel :
    ((actionKernel G M).index : ℤ) ∣ o.degree oS hE φ :=
  corollary_2_6_of_dim hE φ o oS hi (dim_nonprincipal hE)

/-- **Corollary 2.6** (p. 37), with the divisor given by the size of a
principal orbit. -/
theorem corollary_2_6_topological {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) :
    (H.index : ℤ) ∣ o.degree oS hE φ := by
  rw [hH.eq_actionKernel_topological (E := E)]
  exact corollary_2_6_topological_kernel hE φ o oS hi

end Finite

section Faithful

variable [FaithfulSMul G M]

section Equivariant

variable [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  (ht : ∀ x : M, ∀ g ∈ stabilizer G x, IsOfFinOrder g → ∀ y : sphere (0 : V) 1, g • y = y)

include hφ hψ ht

/-- Simultaneous Corollary 2.5 for a faithful action of a possibly infinite
group. Only elements of finite order in the stabilizers need to fix the sphere. -/
theorem corollary_2_5_finiteSubgroupModulus :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (finiteSubgroupModulus G : ℤ)] := by
  rw [Int.modEq_iff_dvd, finiteSubgroupModulus_dvd_iff]
  intro K hK
  have h := corollary_2_5_topological_kernel (G := K) hE φ ψ o oS
    (fun g => hφ g) (fun g => hψ g) fun x g hg =>
      mem_actionKernel_iff.mpr (ht x g hg (K.subtype.isOfFinOrder (isOfFinOrder_of_finite g)))
  rw [actionKernel_subgroup_eq_bot, Subgroup.index_bot] at h
  exact Int.modEq_iff_dvd.mp h

/-- Unbounded finite subgroup orders give equality, in particular for
infinite compact Lie groups. -/
theorem corollary_2_5_eq_of_unbounded
    (hun : ∀ n : ℕ, ∃ H : Subgroup G, Finite H ∧ n < Nat.card H) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  have h := corollary_2_5_finiteSubgroupModulus hE φ ψ o oS hφ hψ ht
  rwa [finiteSubgroupModulus_eq_zero_iff.mpr hun, Nat.cast_zero, Int.modEq_zero_iff] at h

end Equivariant

variable (hi : ∀ (g : G) x, φ (g • x) = φ x)

include hi

/-- Simultaneous Corollary 2.6. The degree of an invariant map is divisible
by the least common multiple of all finite subgroup orders. -/
theorem corollary_2_6_finiteSubgroupModulus :
    (finiteSubgroupModulus G : ℤ) ∣ o.degree oS hE φ := by
  rw [finiteSubgroupModulus_dvd_iff]
  intro K hK
  have h := corollary_2_6_topological_kernel (G := K) hE φ o oS (fun g => hi g)
  rwa [actionKernel_subgroup_eq_bot, Subgroup.index_bot] at h

/-- Invariant maps have degree zero if finite subgroups have unbounded
orders and the source action is faithful. -/
theorem corollary_2_6_eq_zero_of_unbounded
    (hun : ∀ n : ℕ, ∃ H : Subgroup G, Finite H ∧ n < Nat.card H) :
    o.degree oS hE φ = 0 := by
  have h := corollary_2_6_finiteSubgroupModulus hE φ o oS hi
  rwa [finiteSubgroupModulus_eq_zero_iff.mpr hun, Nat.cast_zero, zero_dvd_iff] at h

end Faithful

end KushkuleyBalanov
