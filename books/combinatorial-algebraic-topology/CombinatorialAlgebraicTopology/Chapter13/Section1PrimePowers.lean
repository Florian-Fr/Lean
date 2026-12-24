module

public import CombinatorialAlgebraicTopology.Chapter13.Section1GraphProperties
public import TopComb.Evasive.PrimePower

/-!
# Chapter 13, Section 1: the Evasiveness Conjecture for prime powers

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.1.1, pp. 228–229: the statement of
Conjecture 13.4, Theorem 13.5 (R. Oliver) on fixed point sets of group actions on acyclic
complexes, and the proof of the Evasiveness Conjecture for graphs whose number of vertices is a
prime power.

A simplicial complex `Δ` with the finite set of vertices `V` is an `AbstractSimplicialComplex V`,
and `Δ.Realization` is its geometric realization. A group acts by simplicial maps if
`Δ.IsSimplicialAction Γ`; the fixed point set `Δ_Γ` is `MulAction.fixedPoints Γ Δ.Realization`.
It is the set of all fixed points in the realization and in general not the realization of a
subcomplex of `Δ`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb TopComb.Smith

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace CombinatorialAlgebraicTopology

/-! ### The conjecture -/

/-- The statement of **Conjecture 13.4** (p. 228) for graphs with `n` vertices: every monotone graph
property that some graph, but not every graph, has is evasive. -/
def EvasivenessStatement (n : ℕ) : Prop :=
  ∀ 𝒢 : Set (SimpleGraph (Fin n)), IsMonotoneGraphProperty 𝒢 → 𝒢 ≠ ∅ → 𝒢 ≠ Set.univ →
    IsEvasiveGraphProperty 𝒢

/-- The statement of **Conjecture 13.4** (p. 228), the Evasiveness Conjecture or Karp Conjecture:
every nontrivial monotone graph property for graphs on `n` vertices is evasive. This is only a
definition of the statement; it is not asserted here. -/
def conjecture_13_4 : Prop := ∀ n : ℕ, EvasivenessStatement n

/-- **Conjecture 13.4** (p. 228) for `n ≤ 1`: there is only one graph, and so there are no
nontrivial graph properties. -/
theorem conjecture_13_4_le_one {n : ℕ} (hn : n ≤ 1) (𝒢 : Set (SimpleGraph (Fin n))) :
    𝒢 = ∅ ∨ 𝒢 = Set.univ := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  exact 𝒢.eq_empty_or_nonempty.imp_right fun ⟨G, hG⟩ =>
    Set.eq_univ_of_forall fun G' => Subsingleton.elim G G' ▸ hG

/-! ### Theorem 13.5 -/

section Fixed

variable {V Γ : Type} [Finite V] (Δ : AbstractSimplicialComplex V) [Group Γ] [Finite Γ]
  [MulAction Γ V] [Δ.IsSimplicialAction Γ] {p : ℕ} [Fact p.Prime]

/-- **Theorem 13.5** (p. 228; R. Oliver). Let `Γ` be a finite group with a normal `p`-subgroup `H`
such that `Γ/H` is cyclic, and let `Γ` act on a finite `ℤ_p`-acyclic simplicial complex `Δ`. Then
`χ(Δ_Γ) = 1`. -/
theorem theorem_13_5 (H : Subgroup Γ) [H.Normal] (hH : IsPGroup p H) [IsCyclic (Γ ⧸ H)]
    (hΔ : IsSingularModAcyclic p Δ.Realization) :
    TauCeti.eulerChar (MulAction.fixedPoints Γ Δ.Realization) = 1 :=
  eulerChar_fixedPoints_realization_eq_one Δ H hH hΔ

/-- **Theorem 13.5** (p. 228), consequence: `Γ` has a fixed point in the realization of `Δ`. -/
theorem theorem_13_5_nonempty (H : Subgroup Γ) [H.Normal] (hH : IsPGroup p H) [IsCyclic (Γ ⧸ H)]
    (hΔ : IsSingularModAcyclic p Δ.Realization) :
    (MulAction.fixedPoints Γ Δ.Realization).Nonempty :=
  nonempty_fixedPoints_realization Δ H hH hΔ

/-- **Theorem 13.5** (p. 228) in terms of simplices: the simplices of `Δ` that `Γ` maps to
themselves, counted with the sign `(-1)^(m-1)` for a simplex that is the union of `m` orbits of
vertices, have the sum `1`. -/
theorem theorem_13_5_simplices (H : Subgroup Γ) [H.Normal] (hH : IsPGroup p H) [IsCyclic (Γ ⧸ H)]
    (hΔ : IsSingularModAcyclic p Δ.Realization) :
    ∑ᶠ σ ∈ {σ | σ ∈ Δ ∧ ∀ g : Γ, ∀ v ∈ σ, g • v ∈ σ},
      (-1 : ℤ) ^ (((Quotient.mk (MulAction.orbitRel Γ V)) '' (σ : Set V)).ncard + 1) = 1 :=
  finsum_invariantFaces_eq_one Δ H hH hΔ

omit [Finite Γ] in
/-- The meaning of `χ(Δ_Γ)` in **Theorem 13.5** (p. 228) for every simplicial action: it is the
signed number of the simplices that `Γ` maps to themselves, where a simplex that is the union of `m`
orbits of vertices has the sign `(-1)^(m-1)`. -/
theorem theorem_13_5_euler :
    TauCeti.eulerChar (MulAction.fixedPoints Γ Δ.Realization) =
      ∑ᶠ σ ∈ {σ | σ ∈ Δ ∧ ∀ g : Γ, ∀ v ∈ σ, g • v ∈ σ},
        (-1 : ℤ) ^ (((Quotient.mk (MulAction.orbitRel Γ V)) '' (σ : Set V)).ncard + 1) :=
  eulerChar_fixedPoints_realization Δ Γ

omit [Finite Γ] in
/-- The text on p. 229: if `Γ` acts transitively on the vertices of `Δ`, then the barycentre of the
simplex on all vertices is the only possible fixed point. -/
theorem theorem_13_5_barycentre [MulAction.IsPretransitive Γ V] {x : Δ.Realization}
    (hx : x ∈ MulAction.fixedPoints Γ Δ.Realization) (v : V) : x.1 v = (Nat.card V : ℝ)⁻¹ :=
  apply_eq_inv_card_of_mem_fixedPoints Δ hx v

/-- **Theorem 13.5** (p. 228) for finite `Γ`-CW complexes. -/
theorem theorem_13_5_cw [TopologicalSpace Γ] [DiscreteTopology Γ] (X : FiniteGComplex.{0} Γ)
    (H : Subgroup Γ) [H.Normal] (hH : IsPGroup p H) [IsCyclic (Γ ⧸ H)]
    (hX : IsSingularModAcyclic p X.space) :
    ∃ _ : TauCeti.FiniteCWType (MulAction.fixedPoints Γ X.space),
      TauCeti.eulerChar (MulAction.fixedPoints Γ X.space) = 1 :=
  X.finiteCWType_and_eulerChar_eq_one H hH hX

end Fixed

/-! ### The proof for prime powers -/

section Affine

variable (F : Type*) [Field F]

/-- The proof for prime powers, p. 228: the group `Γ` of the affine maps `x ↦ a x + b` with
`a ≠ 0`. -/
theorem section_13_1_1_affine {σ : Equiv.Perm F} :
    σ ∈ affinePerms F ↔ ∃ a : F, a ≠ 0 ∧ ∃ b : F, ∀ x, σ x = a * x + b :=
  mem_affinePerms

/-- The proof for prime powers, p. 228: the homomorphism `c : Γ → GF(n)*` maps `x ↦ a x + b`
to `a`. -/
theorem section_13_1_1_slope (a : F) (ha : a ≠ 0) (b : F) :
    (affinePermsSlope F (affinePerm a ha b) : F) = a :=
  affinePermsSlope_affinePerm a ha b

/-- The proof for prime powers, p. 228: the group `H` of the parallel translations is the kernel of
`c`; it has `p^t` elements and is a `p`-group. -/
theorem section_13_1_1_translations {p t : ℕ} (hF : Nat.card F = p ^ t) :
    (∀ σ : affinePerms F, σ ∈ (affinePermsSlope F).ker ↔ ∃ b : F, ∀ x, σ.1 x = x + b) ∧
      Nat.card (affinePermsSlope F).ker = p ^ t ∧ IsPGroup p (affinePermsSlope F).ker :=
  ⟨fun _ => mem_ker_affinePermsSlope, natCard_ker_affinePermsSlope.trans hF,
    isPGroup_ker_affinePermsSlope hF⟩

/-- The proof for prime powers, pp. 228–229: `Γ/H` is isomorphic to `GF(n)*` by the isomorphism that
`c` induces, and cyclic. -/
theorem section_13_1_1_quotient [Finite F] :
    (∃ e : affinePerms F ⧸ (affinePermsSlope F).ker ≃* Fˣ,
      ∀ σ : affinePerms F, e σ = affinePermsSlope F σ) ∧
      IsCyclic (affinePerms F ⧸ (affinePermsSlope F).ker) :=
  ⟨⟨affinePermsQuotientEquiv F, fun _ => rfl⟩, inferInstance⟩

/-- The proof for prime powers, p. 229: `Γ` acts doubly transitively on the points, and transitively
on the potential edges, which are the vertices of `Δ(𝒢)`. -/
theorem section_13_1_1_transitive :
    (∀ x y x' y' : F, x ≠ y → x' ≠ y' → ∃ g : affinePerms F, g • x = x' ∧ g • y = y') ∧
      MulAction.IsPretransitive (affinePerms F) (PotentialEdge F) :=
  ⟨fun _ _ _ _ h h' => MulAction.is_two_pretransitive_iff.1 inferInstance h h',
    isPretransitive_potentialEdge⟩

end Affine

/-- The proof for prime powers, p. 229: a collapsible complex is `ℤ_p`-acyclic. -/
theorem section_13_1_1_acyclic {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : Collapsible K) (p : ℕ) [Fact p.Prime] :
    IsSingularModAcyclic p K.vertexComplex.Realization :=
  isSingularModAcyclic_of_collapsible hK

/-- The proof for prime powers, p. 229: let a finite group `Γ` with a normal `p`-subgroup `H` and a
cyclic quotient `Γ/H` act on the `n` vertices, such that it acts transitively on the potential
edges. If `Δ(𝒢)` is collapsible, then it is the full simplex. -/
theorem section_13_1_1_full {n : ℕ} {𝒢 : Set (SimpleGraph (Fin n))} (h : IsMonotoneGraphProperty 𝒢)
    {Γ : Type} [Group Γ] [Finite Γ] [MulAction Γ (Fin n)]
    [MulAction.IsPretransitive Γ (PotentialEdge (Fin n))] {p : ℕ} [Fact p.Prime] (H : Subgroup Γ)
    [H.Normal] (hH : IsPGroup p H) [IsCyclic (Γ ⧸ H)] (hK : Collapsible (monotoneComplex 𝒢 h))
    (S : Finset (PotentialEdge (Fin n))) (hS : S.Nonempty) : S ∈ monotoneComplex 𝒢 h := by
  classical
  have := Fintype.ofFinite (PotentialEdge (Fin n))
  have : IsInvariant (monotoneComplex 𝒢 h) Γ := h.1.isInvariant_graphPropertyComplex h.isLowerSet
  exact ((monotoneComplex 𝒢 h).isRelLowerSet_faces
    (univ_mem_of_collapsible_of_isPretransitive hK H hH)).2 (Finset.subset_univ S) hS

/-- **The Evasiveness Conjecture for prime powers** (p. 228, proof on pp. 228–229): if `n = p^t` is
a power of a prime, then every nontrivial monotone graph property for graphs on `n` vertices is
evasive. -/
theorem conjecture_13_4_prime_power {p t : ℕ} (hp : p.Prime) : EvasivenessStatement (p ^ t) :=
  fun _ h h0 h1 => isEvasiveGraphProperty_of_card_eq_prime_pow hp (Nat.card_fin _) h.1 h.isLowerSet
    (Set.nonempty_iff_ne_empty.2 h0) h1

/-- **The Evasiveness Conjecture for prime powers** (p. 228) as an equivalence: if `n ≥ 2` is a
power of a prime, a monotone graph property is evasive if and only if it is nontrivial. -/
theorem conjecture_13_4_prime_power_iff {n : ℕ} (hn : IsPrimePow n)
    {𝒢 : Set (SimpleGraph (Fin n))} (h : IsMonotoneGraphProperty 𝒢) :
    IsEvasiveGraphProperty 𝒢 ↔ 𝒢 ≠ ∅ ∧ 𝒢 ≠ Set.univ := by
  have := Fin.nontrivial_iff_two_le.2 hn.two_le
  obtain ⟨p, t, hp, -, hpt⟩ := hn
  exact isEvasiveGraphProperty_iff_of_card_eq_prime_pow hp.nat_prime
    ((Nat.card_fin n).trans hpt.symm) h.1 h.isLowerSet

/-- The case `n = 2` (p. 228): the property of having no edges is the only nontrivial monotone graph
property for graphs with two vertices. -/
theorem conjecture_13_4_two {𝒢 : Set (SimpleGraph (Fin 2))} (h : IsMonotoneGraphProperty 𝒢)
    (h0 : 𝒢 ≠ ∅) (h1 : 𝒢 ≠ Set.univ) : 𝒢 = {⊥} := by
  have key : ∀ G : SimpleGraph (Fin 2), G ≠ ⊥ → G = ⊤ := fun G hG => by
    obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 hG
    ext x y
    rw [SimpleGraph.top_adj]
    refine ⟨fun hxy => G.ne_of_adj hxy, fun hxy => ?_⟩
    have hab' := G.ne_of_adj hab
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : x = a ∧ y = b ∨ x = b ∧ y = a := by omega
    exacts [hab, hab.symm]
  obtain ⟨G, hG⟩ := Set.nonempty_iff_ne_empty.2 h0
  refine Set.eq_singleton_iff_unique_mem.2 ⟨h.isLowerSet bot_le hG, fun G' hG' => ?_⟩
  by_contra hne
  exact h1 (Set.eq_univ_of_forall fun G'' => h.isLowerSet le_top (key G' hne ▸ hG'))

end CombinatorialAlgebraicTopology
