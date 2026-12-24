module

public import TopComb.LieGroups.Finiteness.QuotientLieGroup
public import TopComb.TransformationGroups.OneOrbitTypeSphereStationary

/-!
# Singular compact components for actions that need not be effective

Let `G` be a compact Lie group acting locally smoothly on a manifold `M`, and let `N` be the kernel
of the action.

* `TopComb.isLocallySmooth_quotientActionKernel`: the effective action of `G/N` is locally smooth.
* `TopComb.isPrincipalOrbit_quotientActionKernel_iff`,
  `TopComb.isSingularOrbit_quotientActionKernel`: the principal and the singular orbits of `G` and
  `G/N` are the same.
* `TopComb.forall_smul_eq_of_isSingularOrbit_of_kernel`: a point on a singular orbit in a compact
  component of the union of the nonprincipal orbits of an acyclic manifold is a stationary point.

This gives the statement on stationary points of Theorem IV.7.3 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), p. 202, for all actions.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function

open scoped Pointwise

namespace TopComb

universe u

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- **The effective quotient of a locally smooth action is locally smooth**: a linear slice for `G`
at `x` is a linear slice for `G/N`, `N` the kernel of the action, with the representation of `G_x`
descended to `(G/N)_x`. -/
theorem isLocallySmooth_quotientActionKernel (hX : IsLocallySmooth G X) :
    letI := quotientActionKernelMulAction G X
    IsLocallySmooth (G ⧸ actionKernel G X) X := by
  let _ := quotientActionKernelMulAction G X
  have := continuousSMul_quotientActionKernel (G := G) (X := X)
  have hN : IsClosed (actionKernel G X : Set G) := isClosed_actionKernel
  let φ : G →* G ⧸ actionKernel G X := QuotientGroup.mk' _
  have hφ : Surjective φ := QuotientGroup.mk'_surjective _
  have hφX : ∀ (n : G) (x : X), φ n • x = n • x := fun _ _ => rfl
  intro x
  obtain ⟨S, hS, m, ρ, e, hρc, he⟩ := hX x
  have hstab : ∀ n : G, φ n ∈ stabilizer (G ⧸ actionKernel G X) x ↔ n ∈ stabilizer G x :=
    fun n => Iff.rfl
  have hsat : (univ : Set (G ⧸ actionKernel G X)) • S = (univ : Set G) • S := by
    ext y
    simp only [mem_univ_smul_iff]
    exact ⟨fun ⟨γ, hγ⟩ => by
      obtain ⟨n, rfl⟩ := hφ γ
      exact ⟨n, hγ⟩, fun ⟨n, hn⟩ => ⟨φ n, hn⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := (isSlice_iff hS.1).1 hS
  have hS' : IsSlice (G ⧸ actionKernel G X) x S := by
    refine (isSlice_iff hS.1).2 ⟨hsat ▸ h1, hsat ▸ h2, fun γ hγ s hs => ?_,
      fun γ s hs hγs => ?_⟩
    · obtain ⟨n, rfl⟩ := hφ γ
      exact h3 n hγ s hs
    · obtain ⟨n, rfl⟩ := hφ γ
      exact h4 n s hs hγs
  -- the representation of `(G/N)_x`
  let ψ : stabilizer G x →* stabilizer (G ⧸ actionKernel G X) x :=
    { toFun := fun n => ⟨φ (n : G), n.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : G) b) }
  have hψ : Surjective ψ := fun γ => by
    obtain ⟨n, hn⟩ := hφ γ
    exact ⟨⟨n, (hstab n).1 (hn ▸ γ.2)⟩, Subtype.ext hn⟩
  have hk : ψ.ker ≤ ρ.ker := fun n hn => by
    have hn' : φ n = 1 := congrArg Subtype.val hn
    have hop : orthogonalOp ρ n = orthogonalOp ρ 1 := by
      rw [orthogonalOp_one]
      ext1 v
      have := he n v
      rw [← hφX, hn', one_smul] at this
      exact e.symm.injective (Subtype.ext this)
    have hmat : ((ρ n : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
        ((ρ 1 : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) :=
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective hop
    exact Subtype.ext (hmat.trans (by rw [map_one]))
  let ρΓ := ψ.liftOfRightInverse (surjInv hψ) (rightInverse_surjInv hψ) ⟨ρ, hk⟩
  have hρΓ' : ρΓ.comp ψ = ρ := MonoidHom.liftOfRightInverse_comp _ _ _ _
  have : CompactSpace (stabilizer G x) :=
    isCompact_iff_compactSpace.1 (isClosed_stabilizer_of_continuousSMul x).isCompact
  have hψc : Continuous ψ :=
    (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  have hρΓc : Continuous ρΓ := by
    refine (hψc.isClosedMap.isQuotientMap hψc hψ).continuous_iff.2 ?_
    change Continuous (ρΓ.comp ψ)
    rw [hρΓ']
    exact hρc
  refine ⟨S, hS', m, ρΓ, e, hρΓc, fun γ v => ?_⟩
  obtain ⟨n, rfl⟩ := hψ γ
  have hρΓ : orthogonalOp ρΓ (ψ n) = orthogonalOp ρ n := by
    rw [orthogonalOp, orthogonalOp, MonoidHom.liftOfRightInverse_comp_apply]
  rw [hρΓ, he n v]
  rfl

section Orbits

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X]

/-- Conjugates of isotropy groups of `G/N` and of `G` contain isotropy groups at the same time. -/
theorem map_conj_stabilizer_quotientActionKernel_le_iff (g : G) (y z : X) :
    letI := quotientActionKernelMulAction G X
    (stabilizer (G ⧸ actionKernel G X) y).map
        (MulAut.conj (g : G ⧸ actionKernel G X)).toMonoidHom ≤
          stabilizer (G ⧸ actionKernel G X) z ↔
      (stabilizer G y).map (MulAut.conj g).toMonoidHom ≤ stabilizer G z := by
  let _ := quotientActionKernelMulAction G X
  constructor
  · rintro h _ ⟨k, hk, rfl⟩
    exact h ⟨(k : G ⧸ actionKernel G X), hk, rfl⟩
  · rintro h _ ⟨q, hk, rfl⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    exact h ⟨k, hk, rfl⟩

/-- **Principal orbits of the effective quotient**: the principal orbits of `G` and `G/N`, `N` the
kernel of the action, are the same. -/
theorem isPrincipalOrbit_quotientActionKernel_iff (y : X) :
    letI := quotientActionKernelMulAction G X
    IsPrincipalOrbit (G ⧸ actionKernel G X) y ↔ IsPrincipalOrbit G y := by
  let _ := quotientActionKernelMulAction G X
  refine ⟨fun h => ⟨⟨y, rfl⟩, fun z => ?_⟩, fun h => ⟨⟨y, rfl⟩, fun z => ?_⟩⟩
  · obtain ⟨q, hq⟩ := h.2 z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, (map_conj_stabilizer_quotientActionKernel_le_iff g y z).1 hq⟩
  · obtain ⟨g, hg⟩ := h.2 z
    exact ⟨g, (map_conj_stabilizer_quotientActionKernel_le_iff g y z).2 hg⟩

/-- **Singular orbits of the effective quotient**: singular orbits of `G` are singular orbits of
`G/N`, `N` the kernel of the action. -/
theorem isSingularOrbit_quotientActionKernel {x : X} (h : IsSingularOrbit G x) :
    letI := quotientActionKernelMulAction G X
    IsSingularOrbit (G ⧸ actionKernel G X) x := by
  let _ := quotientActionKernelMulAction G X
  obtain ⟨H, hH, hHx, hinf⟩ := h
  obtain ⟨y, rfl⟩ := hH.1
  refine ⟨stabilizer (G ⧸ actionKernel G X) y, (isPrincipalOrbit_quotientActionKernel_iff y).2 hH,
    fun q hq => ?_, fun hfin => hinf ⟨?_⟩⟩
  · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    exact hHx (show k ∈ stabilizer G y from hq)
  · have h1 := hfin.index_ne_zero
    change (stabilizer _ y).relIndex (stabilizer _ x) ≠ 0 at h1
    have h2 : (stabilizer (G ⧸ actionKernel G X) y).comap (QuotientGroup.mk' _) =
      stabilizer G y := rfl
    have h3 : (stabilizer G x).map (QuotientGroup.mk' _) = stabilizer (G ⧸ actionKernel G X) x :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)
        (stabilizer (G ⧸ actionKernel G X) x)
    change (stabilizer G y).relIndex (stabilizer G x) ≠ 0
    rwa [← h2, Subgroup.relIndex_comap, h3]

end Orbits

/-- **Singular orbits in compact components are stationary points** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem IV.7.3 (p. 202)). Let a compact Lie group `G` act locally
smoothly, but not necessarily effectively, on an `n`-manifold `M` that is mod `p` acyclic for every
prime `p`, let the principal orbits have dimension `d < n - 1`, and let `x` be a point on a singular
orbit in a compact component of the union of the nonprincipal orbits. Then `x` is a stationary
point. -/
theorem forall_smul_eq_of_isSingularOrbit_of_kernel {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
    [ContinuousSMul G M] (hM : IsLocallySmooth G M) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hacyc : ∀ p, p.Prime → Cech.IsModCohomologyDisk p M ∅ 0) {x₀ : M}
    (hC : IsCompact (connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)) {H₀ : Subgroup G}
    (hH₀ : IsPrincipalIsotropy G M H₀) {d : ℕ} (hd : coveringDim (G ⧸ H₀) = d) (hdn : d + 1 < n)
    {x : M} (hx : x ∈ connectedComponentIn {x : M | ¬IsPrincipalOrbit G x} x₀)
    (hs : IsSingularOrbit G x) (g : G) : g • x = x := by
  have := hG.isTopologicalGroup
  let _ := quotientActionKernelMulAction G M
  have := continuousSMul_quotientActionKernel (G := G) (X := M)
  have := faithfulSMul_quotientActionKernel (G := G) (X := M)
  have hΓ := isFiniteDimRealLieGroup_quotient hG (isClosed_actionKernel (G := G) (X := M))
  have := hΓ.isTopologicalGroup
  have hset : {x : M | ¬IsPrincipalOrbit (G ⧸ actionKernel G M) x} =
      {x : M | ¬IsPrincipalOrbit G x} := by
    ext y
    exact not_congr (isPrincipalOrbit_quotientActionKernel_iff y)
  obtain ⟨y, rfl⟩ := hH₀.1
  have horb : orbit (G ⧸ actionKernel G M) y = orbit G y := by
    ext z
    refine ⟨?_, fun ⟨k, hk⟩ => ⟨(k : G ⧸ actionKernel G M), hk⟩⟩
    rintro ⟨q, hq⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨k, hq⟩
  rw [← hset] at hC hx
  exact forall_smul_eq_of_isSingularOrbit hΓ (isLocallySmooth_quotientActionKernel hM) (n := n)
    hacyc hC ((isPrincipalOrbit_quotientActionKernel_iff y).2 hH₀) (d := d)
    (by rw [← coveringDim_orbit, horb, coveringDim_orbit, hd]) hdn hx
    (isSingularOrbit_quotientActionKernel hs) (g : G ⧸ actionKernel G M)

end TopComb
