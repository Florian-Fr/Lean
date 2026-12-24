module

public import TopComb.TransformationGroups.ComplementaryDimensionSectionNull
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.LashofLog
public import TopComb.TransformationGroups.LieRank
public import TopComb.TransformationGroups.OrbitFundamentalGroup
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.TransformationGroups.TwistedJoinMetric
public import TopComb.TransformationGroups.UniversalTwistedMilnor

/-!
# Principal bundles with connected group over acyclic spaces

Let `K` be a compact connected Lie group and `X` a metrizable path connected space of the homotopy
type of a CW complex with `Hₙ(X; ℤ) = 0` for `n > 0`. Then every principal `K`-bundle `P → X` with
`P` Hausdorff has a section. This is used for Theorem V.2.1(d) of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), p. 230.

The classifying space `EK/K` of Milnor's construction is simply connected, as `K` is connected
(Corollary II.6.3 of the book). So the classifying map `X → EK/K` of `P` is null-homotopic. By the
covering homotopy theorem (Theorem II.7.3) the `K`-map `P → EK` is equivariantly homotopic to a map
into one orbit `K e₀ ≅ K`. This gives a `K`-map `θ : P → K`, and `x ↦ θ(x)⁻¹ x` is constant on the
orbits.

## Main results

* `TopComb.HasEquivariantCharts.exists_section_of_equivariantMap`: a principal bundle with a `K`-map
  `P → K` has a section.
* `TopComb.HasEquivariantCharts.exists_section_of_isZero_intSingularHomology`: the section of a
  principal bundle with connected group over an acyclic space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti

namespace TopComb

namespace MilnorJoin

/-- **`K` acts freely on `EK`.** -/
theorem stabilizer_eq_bot {K : Type*} [Group K] (e : MilnorJoin K) : stabilizer K e = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun k hk => ?_
  obtain ⟨n, hn⟩ := e.exists_pos
  have hn' : 0 < (k • e).weight n := hn
  have h : (k • e).label n hn' = e.label n hn := by
    congr 1
  rw [label_smul, smul_eq_mul] at h
  exact mul_eq_right.1 h

end MilnorJoin

namespace HasEquivariantCharts

variable {K P X : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [TopologicalSpace P] [MulAction K P] [TopologicalSpace X] {p : P → X}

/-- **Sections from equivariant maps to the group.** A principal `K`-bundle `P → X` with an
equivariant map `θ : P → K` has the section `p(x) ↦ θ(x)⁻¹ x`. -/
theorem exists_section_of_equivariantMap (h : HasEquivariantCharts K p) (θ : C(P, K))
    (hθ : ∀ (k : K) x, θ (k • x) = k * θ x) : ∃ s : C(X, P), ∀ x, p (s x) = x := by
  have := h.continuousSMul
  let σ : C(P, P) := ⟨fun x => (θ x)⁻¹ • x, θ.continuous.inv.smul continuous_id⟩
  have hσ : ∀ x y, p x = p y → σ x = σ y := fun x y hxy => by
    obtain ⟨k, rfl⟩ := h.exists_smul_eq hxy
    change (θ x)⁻¹ • x = (θ (k • x))⁻¹ • k • x
    rw [hθ, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨h.isQuotientMap_proj.lift σ hσ, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := h.surjective x
  have := ContinuousMap.congr_fun (h.isQuotientMap_proj.lift_comp σ hσ) z
  rw [ContinuousMap.comp_apply] at this
  exact (congrArg p this).trans (h.proj_smul _ z)

end HasEquivariantCharts

section Classifying

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
  {P X : Type} [TopologicalSpace P] [T2Space P] [MulAction K P] [TopologicalSpace X]
  [TopologicalSpace.MetrizableSpace X] {p : P → X}

/-- **Principal bundles over acyclic spaces have sections.** Let `K` be a compact connected Lie
group and `X` a path connected metrizable space of the homotopy type of a CW complex with
`Hₙ(X; ℤ) = 0` for `n > 0`. Then every principal `K`-bundle `P → X` with `P` Hausdorff has a
section. -/
theorem HasEquivariantCharts.exists_section_of_isZero_intSingularHomology
    (h : HasEquivariantCharts K p) (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    [ConnectedSpace K] [CWType X] [PathConnectedSpace X]
    (hX : ∀ n, 0 < n → IsZero (intSingularHomology n X)) : ∃ s : C(X, P), ∀ x, p (s x) = x := by
  have := hK.isTopologicalGroup
  have := h.continuousSMul
  have := metrizableSpace_of_isFiniteDimRealLieGroup hK
  have : TopologicalSpace.MetrizableSpace (MilnorJoin K) := MilnorJoin.metrizableSpace K
  have : ContractibleSpace (MilnorJoin K) := Lashof.contractible K
  have hZ : SimplyConnectedSpace (orbitRel.Quotient K (MilnorJoin K)) :=
    simplyConnectedSpace_orbitRel_quotient hK ⟨Lashof.origin K, isConnected_range
      (continuous_id.smul continuous_const)⟩
  obtain ⟨f, hf⟩ := MilnorJoin.exists_map h
  let e := h.orbitHomeomorph
  let f' : C(orbitRel.Quotient K P, orbitRel.Quotient K (MilnorJoin K)) :=
    ⟨orbitSpaceMap f hf, continuous_orbitSpaceMap f.continuous hf⟩
  obtain ⟨z, ⟨H⟩⟩ := nullhomotopic_of_isZero_singularHomology
    (f'.comp (e.symm : C(X, orbitRel.Quotient K P))) hX
  obtain ⟨e₀, rfl⟩ := Quotient.exists_rep z
  have hs : ∀ q : orbitRel.Quotient K (MilnorJoin K), orbitStructure K q = OrbitType.mk ⊥ := by
    intro q
    induction q using Quotient.inductionOn with | h y =>
    rw [orbitStructure_mk, orbitTypeOf, MilnorJoin.stabilizer_eq_bot]
  have hsP : ∀ q : orbitRel.Quotient K P, orbitStructure K q = OrbitType.mk ⊥ := by
    intro q
    induction q using Quotient.inductionOn with | h y =>
    have hy : stabilizer K y = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun k hk =>
      h.eq_one_of_smul_eq (mem_stabilizer_iff.1 hk)
    rw [orbitStructure_mk, orbitTypeOf, hy]
  let F' : C(orbitRel.Quotient K P × unitInterval, orbitRel.Quotient K (MilnorJoin K)) :=
    ⟨fun q => H (q.2, e q.1), by fun_prop⟩
  obtain ⟨F, hFs, hFq, -⟩ := exists_covering_homotopy hK
    (HereditarilyParacompact.of_homeomorph .of_metrizableSpace e.symm) ⟨f, hf⟩ F'
    (fun q t => (hs _).trans (hsP q).symm) fun q => by
      change H (0, e q) = _
      rw [H.apply_zero]
      exact congrArg f' (e.symm_apply_apply q)
  have hinj : Function.Injective fun k : K => k • e₀ := fun k k' hkk => by
    have : k'⁻¹ * k ∈ stabilizer K e₀ := by
      rw [mem_stabilizer_iff, mul_smul]
      exact inv_smul_eq_iff.2 hkk
    rw [MilnorJoin.stabilizer_eq_bot, Subgroup.mem_bot] at this
    exact (inv_mul_eq_one.1 this).symm
  have hemb : IsClosedEmbedding fun k : K => k • e₀ :=
    (continuous_id.smul continuous_const).isClosedEmbedding hinj
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_isEmbedding hemb.isEmbedding
    (u := fun x : P => F (x, 1)) (by fun_prop) fun x => by
      have h₁ := hFq x 1
      have h₂ : F' (Quotient.mk _ x, 1) = Quotient.mk (orbitRel K (MilnorJoin K)) e₀ :=
        H.apply_one _
      exact orbitRel_apply.1 (Quotient.exact (h₁.trans h₂))
  refine h.exists_section_of_equivariantMap θ fun k x => hinj ?_
  change θ (k • x) • e₀ = (k * θ x) • e₀
  rw [mul_smul]
  exact (hθ _).trans ((hFs k x 1).trans (congrArg (k • ·) (hθ x).symm))

end Classifying

end TopComb
