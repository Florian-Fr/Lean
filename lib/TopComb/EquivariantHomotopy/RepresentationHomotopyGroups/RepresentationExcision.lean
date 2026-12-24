module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.EquivariantExcision
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.ExactSequence
public import TopComb.EquivariantHomotopy.Suspension.Multiples
public import TopComb.AdditiveInvariant.GComplex.Cells

/-!
# Excision for the homotopy groups indexed by representations

Let `G` be a finite group and let the `G`-complex `X` be the union of the subcomplexes `X₁` and
`X₂`. The inclusion induces maps `π^G_{(n+1)+V}(X₂, X₁ ∩ X₂) → π^G_{(n+1)+V}(X, X₁)` of the relative
homotopy sets of `TopComb.RelRepHomotopyGroup`. Assume that the pairs `(X₁^H, X₁^H ∩ X₂^H)` and
`(X₂^H, X₁^H ∩ X₂^H)` have trivial homotopy groups in the dimensions `0 < i < p_H` and
`0 < i < q_H`, for all subgroups `H` of `G`. The map is surjective if
`n + dim V^H + 2 < p_H + q_H` for all `H`, and bijective if `n + dim V^H + 3 < p_H + q_H` for all
`H`. This is the equivariant form of the excision theorem of Blakers and Massey; see T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (2.11), Exercise 8 (p. 111).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint

universe u v w

namespace TopComb

section Subcomplexes

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C : Set X} {K : GCWComplex G C} {E F : Set X}

/-- The intersection of two subcomplexes is a subcomplex of each of them. -/
theorem RelGCWComplex.IsSubcomplex.inter_left_isSubcomplex (hE : K.IsSubcomplex E ∅)
    (hF : K.IsSubcomplex F ∅) : hE.toRelGCWComplex.IsSubcomplex (E ∩ F) ∅ := by
  have h := hE.inter hF
  obtain ⟨e, he⟩ := hE.exists_cellsEquiv
  refine .of_openCell inter_subset_left h.isClosed (inter_empty _) h.smul_mem fun p hp ↦ ?_
  rw [(he p).2.2] at hp ⊢
  exact h.openCell_subset hp

/-- For subcomplexes `E` and `F` of a `G`-complex the pair `(E, E ∩ F)` is a relative
`G`-complex. -/
def RelGCWComplex.IsSubcomplex.relInter (hE : K.IsSubcomplex E ∅) (hF : K.IsSubcomplex F ∅) :
    RelGCWComplex G E (E ∩ F) := (hE.inter_left_isSubcomplex hF).rel

end Subcomplexes

/-- The fixed space of `ℝⁿ ⊕ V` has dimension `n + dim V^H`. -/
theorem finrank_repFixed_trivialRep_prod {G : Type v} [Group G] {V : Type w}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) (H : Subgroup G) :
    finrank ℝ (repFixed (TrivialRep G n × V) H) = n + finrank ℝ (repFixed V H) := by
  let e : repFixed (TrivialRep G n × V) H ≃ₗ[ℝ] TrivialRep G n × repFixed V H :=
    { toFun := fun v ↦ (v.1.1, ⟨v.1.2, fun g hg ↦ congrArg Prod.snd (v.2 g hg)⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨(z.1, z.2.1), fun g hg ↦ Prod.ext rfl (z.2.2 g hg)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, finrank_prod]
  exact congrArg (· + _) (finrank_fin_fun ℝ)

namespace RelRepHomotopyGroup

variable {G : Type v} [Group G] (V : Type w) [TopologicalSpace V] [MulAction G V] (n : ℕ)
  {X : Type u} [TopologicalSpace X] [MulAction G X] {X₁ X₂ : SubMulAction G X} {a₀ : X}

/-- **The excision map** `π^G_{(n+1)+V}(X₂, X₁ ∩ X₂) → π^G_{(n+1)+V}(X, X₁)`, which is induced by
the inclusion. -/
def excision (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂) :
    RelRepHomotopyGroup V n (A := interIn X₁ X₂) (a₀ := ⟨⟨a₀, h₂⟩, h₁⟩)
        (fun g ↦ Subtype.ext (Subtype.ext (ha₀ g))) →
      RelRepHomotopyGroup V n (A := X₁) (a₀ := ⟨a₀, h₁⟩) fun g ↦ Subtype.ext (ha₀ g) :=
  map V n _ _ (excisionInclusion h₁ h₂) fun _ h ↦ h

/-- For `n ≥ 1` the excision map is a homomorphism. -/
theorem excision_mul [T2Space V] [LocallyCompactSpace V] (ha₀ : ∀ g : G, g • a₀ = a₀)
    (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂) (c d) : excision V (n + 1) ha₀ h₁ h₂ (c * d) =
      excision V (n + 1) ha₀ h₁ h₂ c * excision V (n + 1) ha₀ h₁ h₂ d :=
  (mapHom V n _ _ (excisionInclusion h₁ h₂) fun _ h ↦ h).map_mul c d

end RelRepHomotopyGroup

namespace RelRepHomotopyGroup

variable {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] [ContinuousConstSMul G V] (n : ℕ)
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {X₁ X₂ : SubMulAction G X} {a₀ : X} {p q : Subgroup G → ℕ}
  (K₁ : RelGCWComplex G (X₁ : Set X) (X₁ ∩ X₂)) (K₂ : RelGCWComplex G (X₂ : Set X) (X₁ ∩ X₂))
include K₁ K₂

/-- **Excision for the homotopy groups indexed by representations, surjectivity.** Let
`X = X₁ ∪ X₂` and let `(X₁, X₁ ∩ X₂)`, `(X₂, X₁ ∩ X₂)` be relative `G`-complexes, `G` finite, with
`π_i(X₁^H, X₁^H ∩ X₂^H) = 0` for `0 < i < p_H` and `π_i(X₂^H, X₁^H ∩ X₂^H) = 0` for `0 < i < q_H`.
Then `π^G_{(n+1)+V}(X₂, X₁ ∩ X₂) → π^G_{(n+1)+V}(X, X₁)` is surjective if
`n + dim V^H + 2 < p_H + q_H` for all subgroups `H`. -/
theorem surjective_excision (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ H : Subgroup G, n + finrank ℝ (repFixed V H) + 2 < p H + q H) :
    Function.Surjective (excision V n ha₀ h₁ h₂) :=
  surjective_coneClasses_excision (TrivialRep G n × V) K₁ K₂ hcov ha₀ h₁ h₂ hp hq fun H ↦ by
    rw [finrank_repFixed_trivialRep_prod]
    exact hV H

/-- **Excision for the homotopy groups indexed by representations, bijectivity.** In the situation
of `TopComb.RelRepHomotopyGroup.surjective_excision` the map
`π^G_{(n+1)+V}(X₂, X₁ ∩ X₂) → π^G_{(n+1)+V}(X, X₁)` is bijective if `n + dim V^H + 3 < p_H + q_H`
for all subgroups `H`. -/
theorem bijective_excision (hcov : (X₁ : Set X) ∪ X₂ = univ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) (h₁ : a₀ ∈ X₁) (h₂ : a₀ ∈ X₂)
    (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
    (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
    (hV : ∀ H : Subgroup G, n + finrank ℝ (repFixed V H) + 3 < p H + q H) :
    Function.Bijective (excision V n ha₀ h₁ h₂) :=
  bijective_coneClasses_excision (TrivialRep G n × V) K₁ K₂ hcov ha₀ h₁ h₂ hp hq fun H ↦ by
    rw [finrank_repFixed_trivialRep_prod]
    exact hV H

end RelRepHomotopyGroup

end TopComb
