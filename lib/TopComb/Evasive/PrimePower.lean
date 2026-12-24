module

public import TopComb.Evasive.EdgeAction
public import TopComb.Evasive.FixedPoints
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.IntegralDomain

/-!
# Monotone graph properties on a prime power number of vertices

D. N. Kozlov, *Combinatorial Algebraic Topology*, pp. 228–229; J. Kahn, M. Saks, D. Sturtevant,
*A topological approach to evasiveness*, Combinatorica 4 (1984).

Let the number of vertices be a power `p^t` of a prime. Then every monotone graph property that some
graph, but not every graph, has is evasive. For the proof the vertices are the elements of a finite
field `F`. The group of the affine maps `x ↦ a x + b` acts doubly transitively on `F`, the
translations are a normal `p`-subgroup, and the quotient is isomorphic to the cyclic group `Fˣ`. If
the property were not evasive, its complex would be collapsible, and by the fixed point theorem for
such groups (`TopComb.exists_invariant_mem_of_collapsible`) it would have a simplex that is
invariant under all affine maps. This has to be the set of all potential edges, so that
every graph would have the property.

* `affinePerms F`: the group of the affine maps of a field `F`, as a group of permutations;
  `affinePermsSlope`: the homomorphism `(x ↦ a x + b) ↦ a`, whose kernel is the group of the
  translations; `affinePermsQuotientEquiv`: the quotient is `Fˣ`;
* `isEvasiveGraphProperty_of_isPretransitive`: the theorem for families of graphs that are invariant
  under a suitable group;
* `isEvasiveGraphProperty_of_card_eq_prime_pow`: the theorem for a prime power number of vertices.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Smith

namespace TopComb

/-! ### The affine maps of a field -/

section Affine

variable (F : Type*) [Field F]

/-- **The group of the affine maps** `x ↦ a x + b`, `a ≠ 0`, of a field `F`, as a group of
permutations of `F`. -/
def affinePerms : Subgroup (Equiv.Perm F) where
  carrier := {σ | ∃ a : F, a ≠ 0 ∧ ∃ b : F, ∀ x, σ x = a * x + b}
  one_mem' := ⟨1, one_ne_zero, 0, fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a, ha, b, h⟩ ⟨a', ha', b', h'⟩
    exact ⟨a * a', mul_ne_zero ha ha', a * b' + b, fun x => by
      rw [Equiv.Perm.mul_apply, h', h]; ring⟩
  inv_mem' := by
    rintro σ ⟨a, ha, b, h⟩
    refine ⟨a⁻¹, inv_ne_zero ha, -(a⁻¹ * b), fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, h]
    field_simp
    ring

variable {F}

theorem mem_affinePerms {σ : Equiv.Perm F} :
    σ ∈ affinePerms F ↔ ∃ a : F, a ≠ 0 ∧ ∃ b : F, ∀ x, σ x = a * x + b := Iff.rfl

/-- The permutation `x ↦ a x + b`. -/
def affinePerm (a : F) (ha : a ≠ 0) (b : F) : affinePerms F :=
  ⟨(Equiv.mulLeft₀ a ha).trans (Equiv.addRight b), a, ha, b, fun _ => rfl⟩

theorem affinePerm_smul (a : F) (ha : a ≠ 0) (b x : F) : affinePerm a ha b • x = a * x + b := rfl

variable (F) in
/-- **The slope of an affine map**: the homomorphism `(x ↦ a x + b) ↦ a` to the multiplicative group
of the field. -/
def affinePermsSlope : affinePerms F →* Fˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => σ.1 1 - σ.1 0
      map_one' := by simp
      map_mul' := by
        rintro ⟨σ, a, ha, b, h⟩ ⟨τ, a', ha', b', h'⟩
        change σ (τ 1) - σ (τ 0) = (σ 1 - σ 0) * (τ 1 - τ 0)
        simp only [h, h']
        ring }

theorem coe_affinePermsSlope (σ : affinePerms F) :
    (affinePermsSlope F σ : F) = σ.1 1 - σ.1 0 := rfl

theorem affinePermsSlope_affinePerm (a : F) (ha : a ≠ 0) (b : F) :
    (affinePermsSlope F (affinePerm a ha b) : F) = a := by
  change (a * 1 + b) - (a * 0 + b) = a
  ring

theorem affinePermsSlope_surjective : Function.Surjective (affinePermsSlope F) :=
  fun a => ⟨affinePerm a a.ne_zero 0, Units.ext (affinePermsSlope_affinePerm _ _ _)⟩

variable (F) in
/-- The quotient of the affine group by the translations is the multiplicative group of the
field. -/
noncomputable def affinePermsQuotientEquiv :
    affinePerms F ⧸ (affinePermsSlope F).ker ≃* Fˣ :=
  QuotientGroup.quotientKerEquivOfSurjective _ affinePermsSlope_surjective

/-- **The kernel of the slope** is the group of the translations `x ↦ x + b`. -/
theorem mem_ker_affinePermsSlope {σ : affinePerms F} :
    σ ∈ (affinePermsSlope F).ker ↔ ∃ b : F, ∀ x, σ.1 x = x + b := by
  obtain ⟨σ, a, ha, b, h⟩ := σ
  rw [MonoidHom.mem_ker, Units.ext_iff, coe_affinePermsSlope]
  constructor
  · intro h1
    have ha1 : a = 1 := by simpa [h] using h1
    exact ⟨b, fun x => by rw [h, ha1, one_mul]⟩
  · rintro ⟨c, hc⟩
    simp [hc]

/-- There are as many translations as elements of the field. -/
theorem natCard_ker_affinePermsSlope : Nat.card (affinePermsSlope F).ker = Nat.card F := by
  refine Nat.card_congr (Equiv.ofBijective (fun σ => σ.1.1 0) ⟨fun σ τ h => ?_, fun b => ?_⟩)
  · obtain ⟨b, hb⟩ := mem_ker_affinePermsSlope.1 σ.2
    obtain ⟨c, hc⟩ := mem_ker_affinePermsSlope.1 τ.2
    have h0 : σ.1.1 0 = τ.1.1 0 := h
    rw [hb, hc, zero_add, zero_add] at h0
    exact Subtype.ext (Subtype.ext (Equiv.ext fun x => by rw [hb, hc, h0]))
  · refine ⟨⟨affinePerm 1 one_ne_zero b, mem_ker_affinePermsSlope.2 ⟨b, fun x => ?_⟩⟩, ?_⟩
    · exact congrArg (· + b) (one_mul x)
    · change 1 * 0 + b = b
      ring

/-- The affine maps act doubly transitively. -/
instance isMultiplyPretransitive_affinePerms :
    MulAction.IsMultiplyPretransitive (affinePerms F) F 2 := by
  refine MulAction.is_two_pretransitive_iff.2 fun {a b c d} hab hcd => ?_
  have h : a - b ≠ 0 := sub_ne_zero.2 hab
  refine ⟨affinePerm ((c - d) / (a - b)) (div_ne_zero (sub_ne_zero.2 hcd) h)
    (c - (c - d) / (a - b) * a), ?_, ?_⟩
  · rw [affinePerm_smul]
    ring
  · rw [affinePerm_smul]
    field_simp
    ring

/-- The translations of a field with `p^t` elements are a `p`-group. -/
theorem isPGroup_ker_affinePermsSlope {p t : ℕ} (hF : Nat.card F = p ^ t) :
    IsPGroup p (affinePermsSlope F).ker :=
  IsPGroup.of_card (natCard_ker_affinePermsSlope.trans hF)

/-- The quotient of the affine group of a finite field by the translations is cyclic. -/
instance isCyclic_affinePerms_quotient [Finite F] :
    IsCyclic (affinePerms F ⧸ (affinePermsSlope F).ker) :=
  isCyclic_of_injective (affinePermsQuotientEquiv F).toMonoidHom
    (affinePermsQuotientEquiv F).injective

end Affine

/-! ### Evasiveness -/

/-- **Evasiveness of invariant families of graphs.** Let `G` be a finite group with a normal
`p`-subgroup `H` such that `G/H` is cyclic, and let `G` act on the finite set `V` of vertices such
that any potential edge can be mapped to any other one. If a family `𝒢` of graphs on `V` is closed
under the removal of edges, invariant under `G`, not empty and not the family of all graphs, then it
is evasive. -/
theorem isEvasiveGraphProperty_of_isPretransitive {V : Type} [Finite V] {G : Type} [Group G]
    [Finite G] [MulAction G V] [MulAction.IsPretransitive G (PotentialEdge V)] {p : ℕ}
    [Fact p.Prime] (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)]
    {𝒢 : Set (SimpleGraph V)} (h : IsLowerSet 𝒢)
    (hinv : ∀ g : G, ∀ Γ ∈ 𝒢, Γ.map (MulAction.toPerm g : Equiv.Perm V).toEmbedding ∈ 𝒢)
    (hne : 𝒢.Nonempty) (huniv : 𝒢 ≠ Set.univ) : IsEvasiveGraphProperty 𝒢 := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- there is only one graph
    obtain ⟨Γ, hΓ⟩ := hne
    exact (huniv (Set.eq_univ_of_forall fun Γ' => Subsingleton.elim Γ Γ' ▸ hΓ)).elim
  · by_contra hev
    have := Fintype.ofFinite (PotentialEdge V)
    have hK := (not_isEvasiveGraphProperty_iff_isNonevasive h hne).1 hev
    have := isInvariant_graphPropertyComplex (G := G) h hinv
    have htop := (hK.univ_mem_of_isPretransitive H hH).2
    refine huniv (Set.eq_univ_of_forall fun Γ => h ?_ htop)
    rw [← graphOfEdges_edgeOracle Γ, Finset.coe_univ]
    exact graphOfEdges_mono (Set.subset_univ _)

/-- **The evasiveness conjecture for prime powers** (Kozlov, p. 228; Kahn, Saks and Sturtevant). Let
the number of the vertices be a power of a prime. Then every graph property that is closed under the
removal of edges is evasive, if some graph and not every graph has the property. -/
theorem isEvasiveGraphProperty_of_card_eq_prime_pow {V : Type*} {p t : ℕ} (hp : p.Prime)
    (hV : Nat.card V = p ^ t) {𝒢 : Set (SimpleGraph V)} (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty) (huniv : 𝒢 ≠ Set.univ) : IsEvasiveGraphProperty 𝒢 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite V := Nat.finite_of_card_ne_zero (hV ▸ pow_ne_zero _ hp.ne_zero)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : Subsingleton V := (Nat.card_eq_one_iff_unique.1 (hV.trans (pow_zero p))).1
    obtain ⟨Γ, hΓ⟩ := hne
    exact (huniv (Set.eq_univ_of_forall fun Γ' => Subsingleton.elim Γ Γ' ▸ hΓ)).elim
  · have hF : Nat.card (GaloisField p t) = p ^ t := GaloisField.card p t ht.ne'
    have : Finite (GaloisField p t) := Nat.finite_of_card_ne_zero (hF ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨e⟩ := Finite.card_eq.1 (hV.trans hF.symm)
    have h𝒢' := h𝒢.transferProperty (e := e)
    exact isEvasiveGraphProperty_transferProperty_iff.1
      (isEvasiveGraphProperty_of_isPretransitive (G := affinePerms (GaloisField p t))
        (affinePermsSlope (GaloisField p t)).ker (isPGroup_ker_affinePermsSlope hF)
        (isLowerSet_transferProperty h) (fun g => isGraphProperty_iff_perm.1 h𝒢' _)
        (transferProperty_nonempty_iff.2 hne) (mt transferProperty_eq_univ_iff.1 huniv))

/-- **Evasive properties on a prime power number of vertices**: if this number is at least two, a
graph property that is closed under the removal of edges is evasive if and only if some graph and
not every graph has it. -/
theorem isEvasiveGraphProperty_iff_of_card_eq_prime_pow {V : Type*} [Nontrivial V] {p t : ℕ}
    (hp : p.Prime) (hV : Nat.card V = p ^ t) {𝒢 : Set (SimpleGraph V)} (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) : IsEvasiveGraphProperty 𝒢 ↔ 𝒢 ≠ ∅ ∧ 𝒢 ≠ Set.univ := by
  have : Finite V := Nat.finite_of_card_ne_zero (hV ▸ pow_ne_zero _ hp.ne_zero)
  refine ⟨fun hev => ⟨fun h0 => ?_, fun h1 => ?_⟩, fun ⟨h0, h1⟩ => ?_⟩
  · exact not_isEvasiveGraphProperty_of_trivial (Or.inl h0) hev
  · exact not_isEvasiveGraphProperty_of_trivial (Or.inr h1) hev
  · exact isEvasiveGraphProperty_of_card_eq_prime_pow hp hV h𝒢 h (Set.nonempty_iff_ne_empty.2 h0) h1

end TopComb
