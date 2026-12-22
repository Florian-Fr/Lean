module

public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.TransformationGroups.FiniteOrbitSlice
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.PartitionTrivialization

/-!
# Chapter 1, §1.1.1. Actions and orbit bundles

We use `MulAction G X` and `ContinuousSMul G X` for a continuous action,
`MulAction.stabilizer G x` for the isotropy group and `TopComb.orbitTypeOf G x`
for its conjugacy class.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb

namespace KushkuleyBalanov

section Actions

variable (G X : Type*) [Group G] [MulAction G X]

/-- A free action has trivial isotropy at every point (p. 13). -/
def IsFreeAction : Prop := ∀ x : X, stabilizer G x = ⊥

/-- In a semifree action every point is fixed by the whole group or has trivial isotropy. -/
def IsSemifreeAction : Prop := ∀ x : X, stabilizer G x = ⊤ ∨ stabilizer G x = ⊥

/-- Effectiveness means that only the identity acts trivially. -/
def IsEffectiveAction : Prop := ∀ g : G, (∀ x : X, g • x = x) → g = 1

variable {G}

/-- The fixed point set `X^H` (p. 14). -/
def fixedSet (H : Subgroup G) : Set X := {x | H ≤ stabilizer G x}

/-- The stratum `X_H` where the isotropy group is exactly `H`. -/
def isotropyStratum (H : Subgroup G) : Set X := {x | stabilizer G x = H}

/-- The subset `X_{>H}` where the isotropy group strictly contains `H`. -/
def higherIsotropy (H : Subgroup G) : Set X := {x | H < stabilizer G x}

/-- The stratum `X_(H)` where the isotropy group is conjugate to `H`. -/
def orbitStratum (H : Subgroup G) : Set X := {x | orbitTypeOf G x = OrbitType.mk H}

/-- The Weyl group `W(H) = N(H)/H` (p. 14). -/
abbrev WeylGroup (H : Subgroup G) := NormalizerQuotient H

theorem fixedSet_eq_fixedPoints (H : Subgroup G) :
    fixedSet X H = fixedPoints H X := by
  ext x
  exact ⟨fun hx g => hx g.property, fun hx g hg => hx ⟨g, hg⟩⟩

theorem isotropyStratum_eq_diff (H : Subgroup G) :
    isotropyStratum X H = fixedSet X H \ higherIsotropy X H := by
  ext x
  change stabilizer G x = H ↔ H ≤ stabilizer G x ∧ ¬ H < stabilizer G x
  exact ⟨fun h => h ▸ ⟨le_rfl, lt_irrefl _⟩, fun h => (h.1.eq_of_not_lt h.2).symm⟩

variable {X}

theorem isFreeAction_iff :
    IsFreeAction G X ↔ ∀ (g : G) (x : X), g • x = x → g = 1 := by
  constructor
  · intro h g x hg
    have hm : g ∈ stabilizer G x := hg
    rwa [h x, Subgroup.mem_bot] at hm
  · intro h x
    exact bot_unique fun g hg => h g x hg

end Actions

section Slices

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {H : Subgroup G}

/-- **Lemma 1.1** (p. 15) for a compact group action with slices. The orbit map is
locally trivial with fiber `G/H`, by homeomorphisms over the base respecting the action. -/
theorem lemma_1_1_of_slices (h : ∀ x : X, x ∈ orbitStratum X H)
    (hs : ∀ x : X, ∃ S : Set X, IsSlice G x S) (q : orbitRel.Quotient G X) :
    ∃ e : BundleChart (G ⧸ H) (Quotient.mk (orbitRel G X)), q ∈ e.base ∧
      ∀ (g : G) (u : G ⧸ H) (b : e.base), e (g • u, b) = g • e (u, b) := by
  have ht (x : X) : IsOrbitOfType (orbit G x) H := by
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (Eq.symm (h x))
    exact ⟨x, rfl, g, hg.symm⟩
  obtain ⟨U, φ, ho, hq, hp, he⟩ := exists_localTrivialization_of_isSlice ht hs q
  exact ⟨⟨U, ho, φ, hp⟩, hq, fun g u b => he g (u, b)⟩

/-- **Lemma 1.1** for any compact group with finite orbits, in particular finite groups.
Every point has an open slice in this case. -/
theorem lemma_1_1_finite_orbits (h : ∀ x : X, x ∈ orbitStratum X H)
    (hf : ∀ x : X, (orbit G x).Finite) (q : orbitRel.Quotient G X) :
    ∃ e : BundleChart (G ⧸ H) (Quotient.mk (orbitRel G X)), q ∈ e.base ∧
      ∀ (g : G) (u : G ⧸ H) (b : e.base), e (g • u, b) = g • e (u, b) := by
  refine lemma_1_1_of_slices h (fun x => ?_) q
  obtain ⟨S, -, hs⟩ := exists_isSlice_of_finite_orbit (hf x)
  exact ⟨S, hs⟩

end Slices

/-- **Lemma 1.2** (p. 15). A bundle trivial over each member of a partition of its
base into open sets has a global trivialization. -/
theorem lemma_1_2 {F X B ι : Type*} [TopologicalSpace F] [TopologicalSpace X]
    [TopologicalSpace B] {p : X → B} (hp : Continuous p) (U : ι → Set B)
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (ht : ∀ i, ∃ e : F × U i ≃ₜ p ⁻¹' U i, ∀ z, p (e z) = z.2) :
    ∃ e : F × B ≃ₜ X, ∀ z, p (e z) = z.2 := by
  choose e he using ht
  let c : ι → BundleChart F p := fun i => ⟨U i, ho i, e i, he i⟩
  obtain ⟨φ, hφ, -⟩ := BundleChart.exists_homeomorph_of_partition hp c hc hd
  exact ⟨φ, hφ⟩

end KushkuleyBalanov
