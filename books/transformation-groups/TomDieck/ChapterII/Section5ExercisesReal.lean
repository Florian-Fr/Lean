module

public import TopComb.EquivariantHopf.RealSpheres.HomotopyTypes

/-!
# Chapter II, Section 5: Exercise (5.19), 1, for real representations

T. tom Dieck, *Transformation Groups*, p. 139. Let `G` be a finite abelian group and let `V` be a
real orthogonal representation of `G`, that is, a finite-dimensional real inner product space with
a homomorphism `ρ` from `G` to the group of linear isometries. The unit sphere `S V` with its action
is `TopComb.HomotopyRep.RepSphere ρ`.

For a subgroup `H` the direct summand `V(H)` is `TopComb.RealRep.kernelPart ρ H`, the sum of the
irreducible submodules with kernel `H`. The space `V` is the orthogonal sum of the `V(H)`, and
`V(H) = 0` if `G / H` is not cyclic. The unit sphere of `V(H)` is `TopComb.RealRep.PartSphere ρ H`.

The exercise for complex representations is `exercise_II_5_19_1` in `Sections35More.lean`.
-/

@[expose] public section

noncomputable section

open Module TopComb TopComb.HomotopyRep TopComb.RealRep
open scoped InnerProductSpace

namespace TomDieck

variable {G : Type} [CommGroup G] [Finite G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- **The summands `V(H)`** (p. 139): they are orthogonal to each other and invariant, they span
`V`, and `V(H) = 0` if `G / H` is not cyclic. -/
theorem summands_II_5_19 (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    (∀ H K, H ≠ K → ∀ v ∈ kernelPart ρ H, ∀ w ∈ kernelPart ρ K, ⟪v, w⟫_ℝ = 0) ∧
      (∀ H g, ∀ v ∈ kernelPart ρ H, ρ g v ∈ kernelPart ρ H) ∧ ⨆ H, kernelPart ρ H = ⊤ ∧
      ∀ H : Subgroup G, ¬IsCyclic (G ⧸ H) → kernelPart ρ H = ⊥ := by
  obtain ⟨J, _, χ, e, C⟩ := exists_isCoordinates ρ
  refine ⟨fun H K h v hv w hw ↦ C.inner_eq_zero (Set.disjoint_singleton.2 h) hv hw,
    fun H ↦ map_mem_kernelSum ρ {H}, ?_, fun H ↦ kernelPart_eq_bot ρ⟩
  rw [eq_top_iff, ← C.kernelSum_univ]
  exact sSup_le fun U hU ↦ (le_sSup ⟨hU.1, Set.mem_singleton _⟩ :
    U ≤ kernelPart ρ (kernelOn ρ U)).trans (le_iSup (kernelPart ρ) (kernelOn ρ U))

/-- **Exercise II(5.19), 1** (p. 139), the "only if" part, for real representations and all
subgroups `H`. -/
theorem exercise_II_5_19_1_real_only_if
    (h : ∃ f : C(RepSphere ρ, RepSphere τ), MilnorJoin.IsEquivariantHomotopyEquiv G f)
    (H : Subgroup G) :
    ∃ f : C(PartSphere ρ H, PartSphere τ H), MilnorJoin.IsEquivariantHomotopyEquiv G f :=
  exists_isEquivariantHomotopyEquiv_iff.2
    (gHomotopyEquivalent_partSphere (exists_isEquivariantHomotopyEquiv_iff.1 h) H)

/-- **Exercise II(5.19), 1** (p. 139), for real representations. Let `G` be a finite abelian group.
The unit spheres `S V` and `S W` are `G`-homotopy equivalent if and only if for each `H` such that
`G / H` is cyclic, the spheres `S V(H)` and `S W(H)` are `G`-homotopy equivalent. -/
theorem exercise_II_5_19_1_real :
    (∃ f : C(RepSphere ρ, RepSphere τ), MilnorJoin.IsEquivariantHomotopyEquiv G f) ↔
      ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
        ∃ f : C(PartSphere ρ H, PartSphere τ H), MilnorJoin.IsEquivariantHomotopyEquiv G f := by
  simp only [exists_isEquivariantHomotopyEquiv_iff]
  exact gHomotopyEquivalent_iff

end TomDieck
