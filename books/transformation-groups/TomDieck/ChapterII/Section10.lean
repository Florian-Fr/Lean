module

public import TopComb.EquivariantHomotopy.ContinuousDimensions
public import TopComb.EquivariantHomotopy.FixedHomotopy
public import TopComb.EquivariantHomotopy.SphereIsotropy

/-!
# Chapter II, Section 10. Homotopy representations

Definitions (10.1), (10.3) and properties of linear spheres. An index n
records the homotopy type Sⁿ⁻¹, with n = 0 for the empty set. The convention
on p. 171 instead assigns the signed dimension n − 1. Comparisons between
these indices give the same equalities in either convention.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb MulAction TauCeti

section Definitions

variable {G : Type*} [Group G] [TopologicalSpace G]
  (X : Type*) [TopologicalSpace X] [MulAction G X] (d : Subgroup G → ℕ)

/-- **Definition II(10.1)** (p. 168), generalized homotopy representations. -/
abbrev definition_II_10_1_generalized := HomotopyRep.Generalized X d

/-- **Definition II(10.1)** (p. 168), including strict decrease above
stabilizers and closure of the stabilizers under intersection. -/
abbrev definition_II_10_1 := HomotopyRep.Ordinary X d

/-- **Definition II(10.1)** (p. 168), the finite case. -/
def definition_II_10_1_finite : Prop :=
  HomotopyRep.Ordinary X d ∧ HomotopyRep.FiniteComplex G X

/-- **II §10, p. 171.** Conditions (i)–(iv) in the convention used from (10.12) on. -/
abbrev definition_II_10_1_geometric := HomotopyRep.Geometric X d

/-- **Definition II(10.3)** (p. 168). Values of the dimension function at
closed subgroups. -/
abbrev definition_II_10_3 := HomotopyRep.HasDimensions X d

/-- **II(10.3)**. The fixed-space dimensions are constant on conjugacy classes. -/
theorem definition_II_10_3_conjugate [ContinuousConstSMul G X]
    (hd : definition_II_10_3 X d) (H : Subgroup G) (g : G) (hc : IsClosed (H : Set G))
    (hk : IsClosed ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) :
    d H = d (H.map (MulAut.conj g).toMonoidHom) :=
  hd.conjugate H g hc hk

/-- **II(10.3)**. The dimension function is invariant under equivariant homotopy
equivalence. -/
theorem definition_II_10_3_homotopy {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    {d' : Subgroup G → ℕ}
    (hx : definition_II_10_3 X d) (hy : definition_II_10_3 Y d')
    (f : GMap G X Y) (g : GMap G Y X)
    (hX : IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id X))
    (hY : IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Y)) (H : Subgroup G)
    (hc : IsClosed (H : Set G)) : d H = d' H :=
  hx.homotopy_invariant hy f g hX hY H hc

end Definitions

/-- **Display II(10.9)** (p. 170), the linear case. The dimension function on
RO(G) is an additive homomorphism to integer functions of closed subgroups. -/
def display_II_10_9_linear (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] :
    contRepRing ℝ G →+ ({H : Subgroup G // IsClosed (H : Set G)} → ℤ) :=
  ContinuousDimensions.dim G

theorem display_II_10_9_linear_of {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (V : ContFDRep ℝ G)
    (H : {H : Subgroup G // IsClosed (H : Set G)}) :
    display_II_10_9_linear G (SplitK0.of V) H = ContinuousDimensions.rank V H.val :=
  ContinuousDimensions.dim_of V H

section Linear

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MulAction G V] (h : IsLinearIsometricAction G V)
  (ha : ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v)

include ha in
/-- **Exercise II(10.28).3** (p. 176), condition (vi) for a finite group. -/
theorem exercise_II_10_28_3_vi [Finite G] (x y : h.sphere) :
    ∃ z : h.sphere, stabilizer G z = stabilizer G x ⊓ stabilizer G y :=
  LinearSphere.intersection h ha (Set.toFinite _) x y

variable [FiniteDimensional ℝ V]

/-- **Example II(10.2)** (p. 168), conditions (ii)–(iv). -/
theorem example_II_10_2 [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G V]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (Set.range (orbitTypeOf G : h.sphere → OrbitType G)).Finite ∧
    ∀ H : Subgroup G, HomotopySphere.HasIndex (fixedPoints H h.sphere) (LinearSphere.dim h ha H) ∧
      HomotopySphere.HasExpectedDimension (fixedPoints H h.sphere) (LinearSphere.dim h ha H) :=
  ⟨finite_range_orbitTypeOf_sphere hG h ha, LinearSphere.spheres h ha⟩

/-- **Exercise II(10.28).3** (p. 176), condition (v). -/
theorem exercise_II_10_28_3_v (x : h.sphere) {K : Subgroup G} (hle : stabilizer G x < K) :
    LinearSphere.dim h ha K < LinearSphere.dim h ha (stabilizer G x) :=
  LinearSphere.strict h ha x hle

/-- **Proposition II(10.12)** (p. 171), linear case. The fixed spaces coincide. -/
theorem proposition_II_10_12_linear {H K : Subgroup G} (hle : H ≤ K)
    (he : LinearSphere.dim h ha H = LinearSphere.dim h ha K) :
    fixedPoints H h.sphere = fixedPoints K h.sphere :=
  LinearSphere.fixed_eq h ha hle he

/-- **Proposition II(10.13)** (pp. 171–172), linear case. -/
theorem proposition_II_10_13_linear [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G V] {H K L : Subgroup G} (hK : H ≤ K) (hL : H ≤ L)
    (hk : LinearSphere.dim h ha K = LinearSphere.dim h ha H)
    (hl : LinearSphere.dim h ha L = LinearSphere.dim h ha H) :
    LinearSphere.dim h ha (K ⊔ L).topologicalClosure = LinearSphere.dim h ha H :=
  LinearSphere.generated h ha hK hL hk hl

/-- **Proposition II(10.14)** (p. 172), greatest overgroup for a linear sphere. -/
theorem proposition_II_10_14_linear (H : Subgroup G) :
    IsGreatest {K : Subgroup G | H ≤ K ∧ LinearSphere.dim h ha K = LinearSphere.dim h ha H}
      (LinearSphere.hull h ha H) :=
  LinearSphere.greatest h ha H

omit [FiniteDimensional ℝ V] in
/-- **Proposition II(10.14)**, realization for a nonempty fixed sphere with
finitely many stabilizers, in particular for finite G. -/
theorem proposition_II_10_14_isotropy (H : Subgroup G)
    (hf : (Set.range (fun v : V => stabilizer G v)).Finite)
    (hn : Nontrivial (fixedSubspace h ha H)) :
    ∃ x : h.sphere, stabilizer G x = LinearSphere.hull h ha H :=
  LinearSphere.hull_stabilizer h ha hf H hn

end Linear

end TomDieck
