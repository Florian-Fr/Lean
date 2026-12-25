module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TopComb.TransformationGroups.SemifreeDisks.FreePart
public import TopComb.TransformationGroups.SemifreeDisks.StripHomotopy
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.UniversalTwistedMilnor

/-!
# Expanding a linear ball equivariantly

Let the circle act smoothly and semifreely on a boundaryless manifold `N` of dimension at least `7`,
and let `ψ` be a smooth invariant function whose sublevel set `ψ ≤ 1` is a linear ball. If the
sublevel set `ψ ≤ b` is compact and contractible with simply connected boundary, and `ψ` has no
critical points on this boundary and on the fixed point set in the strip `ψ⁻¹[1, b]`, then an
equivariant diffeomorphism of `N` carries the linear ball onto the sublevel set `ψ ≤ b`
(`exists_equivariant_diffeomorph_of_linearBall`). This is the main step of the proof of Theorem
VI.9.1 of Bredon's *Introduction to Compact Transformation Groups*.
-/

@[expose] public section

noncomputable section

open Set Filter Function Bundle Manifold MulAction Topology Module
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology

namespace TopComb.SemifreeDisks

/-- A free action of the circle on a locally compact Hausdorff space with countable basis has an
equivariant map to the Milnor join. -/
theorem exists_map_milnorJoin {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MulAction Circle X] [ContinuousSMul Circle X]
    (hfree : ∀ (g : Circle) (x : X), g • x = x → g = 1) :
    ∃ l : C(X, MilnorJoin Circle), ∀ (g : Circle) x, l (g • x) = g • l x := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel Circle X)) :=
    isOpenQuotientMap_quotientMk (Γ := Circle) (T := X)
  have : SecondCountableTopology (orbitRel.Quotient Circle X) :=
    hq.secondCountableTopology
  have : T2Space (orbitRel.Quotient Circle X) := t2Space_orbitRel_quotient
  have : LocallyCompactSpace (orbitRel.Quotient Circle X) := hq.locallyCompactSpace
  exact MilnorJoin.exists_map (hasEquivariantCharts_of_lieGroup (𝓡 1) hfree)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] [ContinuousSMul Circle V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N] [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [SMulCommClass Circle ℝ V]
  [ContinuousSMul Circle V] [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space N]
  [IsManifold J ∞ N] [SigmaCompactSpace N] [ContMDiffSMul (𝓡 1) J ∞ Circle N] in
/-- The boundary of a linear ball consists of regular points. -/
theorem LinearBall.not_isCriticalPointAt [InnerProductSpace ℝ V] {χ : OpenPartialHomeomorph N V}
    {ψ : N → ℝ} {r : ℝ} (h : LinearBall χ ψ r) (hχ : ContMDiffOn 𝓘(ℝ, V) J ∞ χ.symm χ.target)
    (hψ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ) {x : N} (hx : ψ x = 1) : ¬ IsCriticalPointAt J ψ x := by
  intro hc
  obtain ⟨h1, h2⟩ := h.norm_eq_one hx
  have hv : χ x ∈ χ.target := χ.map_source h1
  have hs : MDifferentiableAt 𝓘(ℝ, V) J χ.symm (χ x) :=
    ((hχ _ hv).contMDiffAt (χ.open_target.mem_nhds hv)).mdifferentiableAt (by simp)
  have hψx : HasMFDerivAt J 𝓘(ℝ, ℝ) ψ (χ.symm (χ x)) 0 := by
    rw [χ.left_inv h1]
    have := (hψ.mdifferentiable (by simp) x).hasMFDerivAt
    rwa [show mfderiv J 𝓘(ℝ, ℝ) ψ x = 0 from hc] at this
  have h3 : HasFDerivAt (fun v ↦ ψ (χ.symm v)) (0 : V →L[ℝ] ℝ) (χ x) := by
    have := (hψx.comp (χ x) hs.hasMFDerivAt).hasFDerivAt
    refine this.congr_fderiv ?_
    ext u
    rfl
  have h4 : HasFDerivAt (fun v : V ↦ ‖v‖ ^ 2) (0 : V →L[ℝ] ℝ) (χ x) := by
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_norm.tendsto (χ x)).eventually_lt_const (h2 ▸ h.one_lt)]
      with v hv
    exact (h.value_symm hv).symm
  have h5 := h4.unique (hasStrictFDerivAt_norm_sq (χ x)).hasFDerivAt
  have h6 := congrArg (fun A : V →L[ℝ] ℝ ↦ A (χ x)) h5
  simp [h2] at h6

/-- **Expanding a linear ball equivariantly.** Let the circle act smoothly and semifreely on the
manifold `N` of dimension at least `7`. Let `ψ` be a smooth invariant function whose sublevel set
`ψ ≤ 1` is the unit ball of a nontrivial orthogonal representation `V`, and let `b > 1`. If the
sublevel set `ψ ≤ b` is compact and contractible, its boundary `ψ⁻¹(b)` is simply connected, and `ψ`
has no critical points on `ψ⁻¹(b)` and on the fixed points of the strip `ψ⁻¹[1, b]`, then an
equivariant diffeomorphism of `N` carries `ψ ≤ 1` onto `ψ ≤ b`. -/
theorem exists_equivariant_diffeomorph_of_linearBall (h7 : 7 ≤ finrank ℝ E)
    (hsemi : ∀ x : N, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (hV : 3 ≤ finrank ℝ V)
    (hVt : ∃ (g : Circle) (v : V), g • v ≠ v)
    {ψ : N → ℝ} (hψ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ) (hψG : ∀ (g : Circle) x, ψ (g • x) = ψ x)
    {χ : OpenPartialHomeomorph N V} (hχs : ContMDiffOn 𝓘(ℝ, V) J ∞ χ.symm χ.target)
    {r : ℝ} (hχ : LinearBall χ ψ r) {b : ℝ} (hb : 1 < b) (hKc : IsCompact {x : N | ψ x ≤ b})
    (hK : ContractibleSpace {x : N // ψ x ≤ b}) (hL : SimplyConnectedSpace {x : N // ψ x = b})
    (hreg : ∀ x, ψ x = b → ¬ IsCriticalPointAt J ψ x)
    (hfix : ∀ x, ψ x ∈ Icc 1 b → (∀ g : Circle, g • x = x) → ¬ IsCriticalPointAt J ψ x) :
    ∃ Φ : N ≃ₘ^∞⟮J, J⟯ N, (∀ (g : Circle) x, Φ (g • x) = g • Φ x) ∧
      ∀ x, ψ (Φ x) ≤ b ↔ ψ x ≤ 1 := by
  have hcont : ContinuousSMul Circle N :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have : SecondCountableTopology H := J.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hψc : Continuous ψ := hψ.continuous
  have h3 : 2 < Module.rank ℝ V := by
    rw [← finrank_eq_rank]
    exact_mod_cast hV
  have hX : IsCompact (ψ ⁻¹' Icc 1 b) :=
    hKc.of_isClosed_subset (isClosed_Icc.preimage hψc) fun x hx ↦ hx.2
  let X : SubMulAction Circle N := valueSub ψ hψG (Icc 1 b)
  have hXψ (x : N) : x ∈ X ↔ ψ x ∈ Icc 1 b := Iff.rfl
  have : LocallyCompactSpace X := (isClosed_Icc.preimage hψc).locallyCompactSpace
  let ψX : X → ℝ := fun x ↦ ψ x
  have hψX (g : Circle) (x : X) : ψX (g • x) = ψX x := hψG g x
  let La : SubMulAction Circle X := valueSub ψX hψX {1}
  let Lb : SubMulAction Circle X := valueSub ψX hψX {b}
  -- The strip and its levels are simply connected.
  have hXs : SimplyConnectedSpace X :=
    simplyConnectedSpace_strip hχ hψc hb hK (· ∈ X) hXψ h3
  have hLas : SimplyConnectedSpace La := by
    obtain ⟨e, -⟩ := hχ.exists_homeomorph (fun x : X ↦ (x : N)) .subtypeVal
      (Metric.sphere (0 : V) 1) (fun v hv ↦ (mem_sphere_zero_iff_norm.1 hv).trans_lt hχ.one_lt)
      {x : X | ψ x = 1} (fun x hx ↦ ⟨(hχ.norm_eq_one hx).1,
        mem_sphere_zero_iff_norm.2 (hχ.norm_eq_one hx).2⟩) fun v hv ↦ by
          have h1 := hχ.value_symm ((mem_sphere_zero_iff_norm.1 hv).trans_lt hχ.one_lt)
          rw [mem_sphere_zero_iff_norm.1 hv, one_pow] at h1
          exact ⟨⟨χ.symm v, by rw [hXψ, h1]; exact ⟨le_rfl, hb.le⟩⟩, h1, rfl⟩
    have := TauCeti.simplyConnectedSpace_sphere h3 (0 : V) zero_le_one
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hLbs : SimplyConnectedSpace Lb := by
    let e : Lb ≃ₜ {x : N // ψ x = b} :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, (hXψ _).2 ⟨hb.le.trans_eq x.2.symm, x.2.le⟩⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hquot (Y : Type) [TopologicalSpace Y] [T2Space Y] [MulAction Circle Y]
      [ContinuousSMul Circle Y] [SimplyConnectedSpace Y] :
      SimplyConnectedSpace (orbitRel.Quotient Circle Y) := by
    obtain ⟨x⟩ : Nonempty Y := inferInstance
    exact simplyConnectedSpace_orbitRel_quotient BorelCech.isFiniteDimRealLieGroup_circle
      ⟨x, isConnected_orbit_circle _⟩
  have := hquot X
  have := hquot La
  have := hquot Lb
  -- The normal representation of the fixed point set.
  let W : Submodule ℝ V := (fixedSubspace V)ᗮ
  have hW0 : W ≠ ⊥ := fun h ↦ by
    obtain ⟨g, v, hgv⟩ := hVt
    have h1 : normalPart v = 0 := (Submodule.mem_bot ℝ).1 (h ▸ normalPart_mem v)
    exact hgv (normalPart_eq_zero_iff.1 h1 g)
  have hr : 0 < r := one_pos.trans hχ.one_lt
  have hfree : ∀ v ∈ W, v ≠ 0 → ∀ g : Circle, g • v = v → g = 1 := by
    intro v hv hv0 g hg
    let w : V := ‖v‖⁻¹ • v
    have hw : ‖w‖ < r := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
      exact hχ.one_lt
    rcases hsemi (χ.symm w) with h | h
    · exfalso
      have h1 : w ∈ fixedSubspace V := fun c ↦ by
        have h2 := h c
        rw [hχ.smul_symm hiso c hw] at h2
        exact χ.symm.injOn (hχ.mem_target (by rwa [hiso])) (hχ.mem_target hw) h2
      have h2 : ‖v‖ • w = v := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_smul]
      have h3 : v ∈ fixedSubspace V := h2 ▸ (fixedSubspace V).smul_mem _ h1
      exact hv0 (inner_self_eq_zero.1 (hv v h3))
    · refine h g ?_
      rw [hχ.smul_symm hiso g hw, smul_comm, hg]
  obtain ⟨ε, hε, ⟨T⟩⟩ := nonempty_stripTube hiso hψ hψG hX hfix hχ X hXψ
  have := simplyConnectedSpace_orbit_ball W (smul_mem_orthogonal hiso) hiso hε
  have := simplyConnectedSpace_orbit_punctured W (smul_mem_orthogonal hiso) hiso hW0 hfree hε
  -- The classifying map of the free part.
  have : LocallyCompactSpace (freeSub X) := (isOpen_freeSub X).locallyCompactSpace
  have : SecondCountableTopology X := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (freeSub X) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨l, hl⟩ := exists_map_milnorJoin (X := freeSub X) fun g x hgx ↦ by
    obtain ⟨c, hc⟩ := x.2
    refine (hsemi x.1.1).resolve_left (fun h ↦ hc (Subtype.ext (h c))) g ?_
    exact congrArg (fun y : freeSub X ↦ (y.1.1 : N)) hgx
  let La' : SubMulAction Circle (freeSub X) := valueSub (fun x ↦ ψX x) (fun g x ↦ hψX g x) {1}
  refine exists_equivariant_diffeomorph_of_orbit_strip h7 hsemi hψ hψG hb hX ?_ hfix X hXψ La Lb
    (fun x ↦ Iff.rfl) (fun x ↦ Iff.rfl) T.simplyConnectedSpace_orbit_strip
    (T.simplyConnectedSpace_orbit_level ⟨le_rfl, hb.le⟩ La fun x ↦ Iff.rfl)
    (T.simplyConnectedSpace_orbit_level ⟨hb.le, le_rfl⟩ Lb fun x ↦ Iff.rfl)
    La' (fun x ↦ Iff.rfl)
    (T.relHomologyVanishes_orbit_strip hb.le La' (fun x ↦ Iff.rfl) l hl
      (relHomologyVanishes_strip hχ hψc hb hK (· ∈ X) hXψ))
  rintro x (hx | hx)
  · exact hχ.not_isCriticalPointAt hχs hψ hx
  · exact hreg x hx

end TopComb.SemifreeDisks
