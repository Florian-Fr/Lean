module

public import TopComb.EquivariantHomotopy.HomotopySpheres
public import TopComb.GCW.Basic
public import TopComb.TransformationGroups.OrbitStructure

/-!
# Homotopy representations and fixed sphere dimensions

Tom Dieck, *Transformation Groups*, II(10.1), (10.3), pp. 168–169. The
generalized version requires (i)–(iii). The version used from p. 171 on
adds the covering dimension condition (iv). The original version also
requires (v) and (vi) on isotropy groups.
-/

@[expose] public section

namespace TopComb.HomotopyRep

open MulAction HomotopySphere ContinuousMap

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- An index function on subgroups, tested on the closed subgroups. -/
def HasDimensions (X : Type*) [TopologicalSpace X] [MulAction G X]
    (d : Subgroup G → ℕ) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → HasIndex (fixedPoints H X) (d H)

/-- The signed dimension convention from p. 171, with value −1 on empty fixed sets. -/
def sphereDim (d : Subgroup G → ℕ) (H : Subgroup G) : ℤ := (d H : ℤ) - 1

/-- The conditions of II(10.1)(i)–(iii). The dimension bound is on cells. -/
structure Generalized (X : Type*) [TopologicalSpace X] [MulAction G X]
    (d : Subgroup G → ℕ) : Prop where
  continuous : ContinuousSMul G X
  bounded : ∃ (K : GCWComplex G (Set.univ : Set X)) (n : ℕ), K.skeleton n = Set.univ
  orbitTypes : (Set.range (orbitTypeOf G : X → OrbitType G)).Finite
  spheres : HasDimensions X d

/-- The convention of p. 171. The function d keeps the indexing of p. 168. -/
structure Geometric (X : Type*) [TopologicalSpace X] [MulAction G X]
    (d : Subgroup G → ℕ) : Prop extends Generalized X d where
  dimension : ∀ H : Subgroup G, IsClosed (H : Set G) →
    HasExpectedDimension (fixedPoints H X) (d H)

/-- All six conditions of II(10.1). -/
structure Ordinary (X : Type*) [TopologicalSpace X] [MulAction G X]
    (d : Subgroup G → ℕ) : Prop extends Geometric X d where
  strict : ∀ (x : X) (K : Subgroup G), IsClosed (K : Set G) →
    stabilizer G x < K → d K < d (stabilizer G x)
  intersection : ∀ x y : X, ∃ z : X,
    stabilizer G z = stabilizer G x ⊓ stabilizer G y

/-- Finiteness of the complex means that there are finitely many equivariant cells. -/
def FiniteComplex (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : Prop :=
  ∃ K : GCWComplex G (Set.univ : Set X), Finite (Σ n, K.cell n)

variable {d d' : Subgroup G → ℕ}

/-- Uniqueness on closed subgroups follows from sharpness of sphere connectivity. -/
theorem HasDimensions.unique (h : HasDimensions X d) (h' : HasDimensions X d')
    (H : Subgroup G) (hc : IsClosed (H : Set G)) : d H = d' H :=
  (h H hc).unique (h' H hc)

/-- Fixed-space homotopy equivalences preserve dimensions. -/
theorem HasDimensions.congr (h : HasDimensions X d) (h' : HasDimensions Y d')
    (H : Subgroup G) (hc : IsClosed (H : Set G))
    (e : HomotopyEquiv (fixedPoints H X) (fixedPoints H Y)) : d H = d' H :=
  (h H hc).congr (h' H hc) e

/-- The signed dimension function detects empty fixed sets. -/
theorem HasDimensions.empty_iff (h : HasDimensions X d)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    sphereDim d H = -1 ↔ IsEmpty (fixedPoints H X) := by
  rw [← (h H hc).zero_iff, sphereDim]
  omega

/-- Conjugation by a group element identifies the two fixed spaces. -/
noncomputable def conjugateFixed [ContinuousConstSMul G X] (H : Subgroup G) (g : G) :
    fixedPoints H X ≃ₜ fixedPoints (H.map (MulAut.conj g).toMonoidHom) X :=
  (Homeomorph.smul g).subtype fun x => by
    change _ ↔ g • x ∈ _
    constructor
    · rintro hx ⟨_, h, hh, rfl⟩
      change (g * h * g⁻¹) • (g • x) = g • x
      rw [mul_smul, inv_smul_smul, mul_smul, show h • x = x from hx ⟨h, hh⟩]
    · intro hx h
      have e : (g * (h : G) * g⁻¹) • (g • x) = g • x :=
        hx ⟨_, h, h.property, rfl⟩
      rw [mul_smul, inv_smul_smul, mul_smul] at e
      exact (MulAction.injective g) e

/-- Dimensions are constant on conjugacy classes of closed subgroups. -/
theorem HasDimensions.conjugate [ContinuousConstSMul G X] (h : HasDimensions X d)
    (H : Subgroup G) (g : G) (hc : IsClosed (H : Set G))
    (hc' : IsClosed ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) :
    d H = d (H.map (MulAut.conj g).toMonoidHom) :=
  (h H hc).congr (h _ hc') (conjugateFixed H g).toHomotopyEquiv

end TopComb.HomotopyRep
