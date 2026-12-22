module

public import KushkuleyBalanov.Chapter1.Extendability
public import KushkuleyBalanov.Chapter1.Sphere
public import KushkuleyBalanov.Chapter2.Topological
public import TopComb.TransformationGroups.FinitePrincipal

/-!
# Chapter 2. Congruences modulo the size of a principal orbit

Kushkuley and Balanov, Corollaries 2.5 and 2.6 (p. 37). For a finite group
we first descend the comparison theorem to the effective quotient. The
connectivity of the sphere supplies the homotopy on the nonprincipal set
when every source stabilizer acts trivially on the sphere and the nonprincipal
set has dimension less than that of the manifold. For locally smooth actions
the required dimension estimate follows from Bredon IV.3.8.
-/

@[expose] public section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval TopComb

namespace KushkuleyBalanov

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  {G : Type*} [Group G] [Finite G] [MulAction G M] [ContinuousConstSMul G M]
  (hE : finrank ℝ E = m + 1)
  (φ ψ : C(M, sphere (0 : V) 1))
  (o : HomologicalOrientation M E (m + 1))
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

section Equivariant

variable [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)

include hE hφ hψ

/-- Theorem 2.1 for the quotient by the kernel. Only this kernel must fix
the target if a homotopy on the larger stabilizers is already prescribed. -/
theorem theorem_2_1_mod_actionKernel
    (hk : actionKernel G M ≤ actionKernel G (sphere (0 : V) 1))
    {N : Set M} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (hp : ∀ x ∉ N, stabilizer G x = actionKernel G M)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
    (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD ((actionKernel G M).index : ℤ)] := by
  let Q := G ⧸ actionKernel G M
  let _ : MulAction Q M := quotientActionKernelMulAction G M
  let _ : MulAction Q (sphere (0 : V) 1) := MulAction.compHom _
    (QuotientGroup.lift _ (MulAction.toPermHom G (sphere (0 : V) 1)) hk)
  have : ContinuousConstSMul Q M := ⟨fun q => QuotientGroup.induction_on q fun g =>
    continuous_const_smul g⟩
  have : ContinuousConstSMul Q (sphere (0 : V) 1) := ⟨fun q =>
    QuotientGroup.induction_on q fun g => continuous_const_smul g⟩
  have hi (q : Q) : ∀ x ∈ N, q • x ∈ N := QuotientGroup.induction_on q hN
  refine theorem_2_1_topological (G := Q) hE φ ψ
    (fun q => QuotientGroup.induction_on q hφ) (fun q => QuotientGroup.induction_on q hψ)
    hi ?_ H (fun q => QuotientGroup.induction_on q hH) h₀ h₁ o oS
  intro x hx q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    intro hg
    exact (QuotientGroup.eq_one_iff g).mpr (hp x hx ▸ (show g ∈ stabilizer G x from hg))

variable (hs : ∀ x : M, stabilizer G x ≤ actionKernel G (sphere (0 : V) 1))

include hs

/-- **Corollary 2.5** for topological actions, with the dimension estimate on
the locus of stabilizers larger than the kernel supplied explicitly. -/
theorem corollary_2_5_of_dim (h : HasCoveringDimLE {x : M | stabilizer G x ≠ actionKernel G M} m) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD ((actionKernel G M).index : ℤ)] := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  let N : SubMulAction G M := ⟨{x : M | stabilizer G x ≠ actionKernel G M},
    fun g _ hx => stabilizer_smul_ne_actionKernel g hx⟩
  have : MetrizableSpace N := (IsEmbedding.subtypeVal : IsEmbedding ((↑) : N → M)).metrizableSpace
  have hV : m + 1 < finrank ℝ V := by
    rw [Fact.out (p := finrank ℝ V = m + 1 + 1)]
    exact Nat.lt_succ_self _
  have he : ExtendsMapsAndHomotopies G (∅ : Set N) (sphere (0 : V) 1) := by
    apply corollary_1_6_finite
    intro x _
    let L := stabilizer G x
    let e := fixedSubMulActionHomeomorphOfTrivial (Y := sphere (0 : V) 1) L fun g hg =>
      mem_actionKernel_iff.mp (hs x.val (congrArg Subtype.val (mem_stabilizer_iff.mp hg)))
    have henr := (isEuclideanNeighborhoodRetract_sphere V (by omega)).of_homeomorph e.symm
    have := henr.nonempty
    have he : IsEmbedding ((↑) : fixedSubMulAction L N → N) := IsEmbedding.subtypeVal
    exact ⟨m, he.hasCoveringDimLE h,
      e.symm.compactSpace, isENR_iff.mpr henr,
      (IsConnBelow.homeomorph_iff e _).mpr (isConnBelow_sphere_of_finrank hV)⟩
  let j : C(N, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨K, hK, h0, h1, -⟩ := he.homotopy Subset.rfl isClosed_empty
    (fun _ _ hx => False.elim hx) (φ.comp j) (ψ.comp j)
    (fun g x => hφ g x) (fun g x => hψ g x)
    ⟨fun p => False.elim p.1.2, continuous_of_discreteTopology⟩
    (fun _ x => False.elim x.2) (fun x => False.elim x.2) (fun x => False.elim x.2)
  obtain ⟨x⟩ : Nonempty M := inferInstance
  exact theorem_2_1_mod_actionKernel hE φ ψ o oS hφ hψ
    (fun _ hg => hs x (mem_actionKernel_iff.mp hg x)) (N := N.carrier)
    (fun g _ hx => stabilizer_smul_ne_actionKernel g hx) (fun _ hx => not_not.mp hx)
    K hK h0 h1

/-- **Corollary 2.5** (p. 37) for locally smooth finite group actions.
The source need not be effective. On the sphere, every stabilizer of a
source point acts trivially. -/
theorem corollary_2_5 [TopologicalSpace G] [DiscreteTopology G]
    (hM : IsLocallySmooth G M) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (H.index : ℤ)] := by
  have : ContinuousSMul G M :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : SecondCountableTopology M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).2
  rw [hH.eq_actionKernel hM]
  exact corollary_2_5_of_dim hE φ ψ o oS hφ hψ hs
    (hasCoveringDimLE_ne_actionKernel hM fun x =>
      hE ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x)

end Equivariant

variable (hi : ∀ (g : G) x, φ (g • x) = φ x)

include hE hi

/-- **Corollary 2.6**, topological actions with a dimension estimate on
the nonprincipal locus. The map is constant on orbits. -/
theorem corollary_2_6_of_dim (h : HasCoveringDimLE {x : M | stabilizer G x ≠ actionKernel G M} m) :
    ((actionKernel G M).index : ℤ) ∣ o.degree oS hE φ := by
  let _ : MulAction G (sphere (0 : V) 1) :=
    { smul := fun _ y => y
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul G (sphere (0 : V) 1) := ⟨fun _ => continuous_id⟩
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let y := φ x
  let c := ContinuousMap.const M y
  have hc : o.degree oS hE c = 0 := by
    have hr : 1 < Module.rank ℝ V := by
      rw [← Module.finrank_eq_rank, Fact.out (p := finrank ℝ V = m + 1 + 1)]
      exact_mod_cast (by omega : 1 < m + 1 + 1)
    have : PreconnectedSpace (sphere (0 : V) 1) :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr 0 1)
    by_contra hn
    obtain ⟨z, hz⟩ := o.surjective_of_degree_ne_zero oS hE (by simp) c.continuous.isProperMap hn
      ⟨-y.val, by simp⟩
    have h2 : (2 : ℝ) • y.val = 0 := by
      rw [two_smul, ← eq_neg_iff_add_eq_zero]
      exact congrArg Subtype.val hz
    have hy : y.val = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    exact (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp y.property]; exact one_pos)) hy
  have hm := corollary_2_5_of_dim hE φ c o oS hi (fun _ _ => rfl)
    (fun _ _ _ => mem_actionKernel_iff.mpr fun _ => rfl) h
  rw [hc] at hm
  exact Int.modEq_zero_iff_dvd.mp hm

/-- **Corollary 2.6** (p. 37) for locally smooth finite group actions.
The degree of any map constant on orbits is divisible by the cardinality
of a principal orbit. No action on the target needs to be specified. -/
theorem corollary_2_6 [TopologicalSpace G] [DiscreteTopology G]
    (hM : IsLocallySmooth G M) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H) :
    (H.index : ℤ) ∣ o.degree oS hE φ := by
  have : ContinuousSMul G M :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : SecondCountableTopology M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).2
  rw [hH.eq_actionKernel hM]
  exact corollary_2_6_of_dim hE φ o oS hi
    (hasCoveringDimLE_ne_actionKernel hM fun x =>
      hE ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x)

end KushkuleyBalanov
