module

public import TopComb.CompactLie.StructureSimple

/-!
# The structure theorem for compact connected Lie groups

Every compact connected Lie group `G` is `(T₀ × G₁ × ⋯ × G_k) / K`, where `T₀` is the identity
component of the centre of `G`, the `Gᵢ` are the simple normal subgroups of `G` (simple in the
sense of `TopComb.CompactLieStructure.IsConnectedSimple`: nonabelian, with no nontrivial proper
connected normal subgroups), and `K` is a finite central subgroup: the kernel of the
multiplication homomorphism `T₀ × G₁ × ⋯ × G_k → G`. This is Bredon, *Introduction to Compact
Transformation Groups*, Theorem 0.6.9 (p. 30).

## Main results

* `TopComb.CompactLieStructure.exists_structure`: the theorem, with the factors indexed by
  `Fin k`.
* `TopComb.CompactLieStructure.lieAlgebra_eq_center_sup_simpleIdeals`: the Lie algebra is the sum
  of its centre and its simple ideals, the sum being direct.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.CompactLieStructure

attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hm : Type*} [TopologicalSpace Hm] (I : ModelWithCorners ℝ E Hm)

/-- **The Lie algebra of a compact Lie group** is the sum of its centre and its finitely many
simple ideals, and the centre and the simple ideals are independent. -/
theorem lieAlgebra_eq_center_sup_simpleIdeals {G : Type*} [TopologicalSpace G]
    [ChartedSpace Hm G] [Group G] [LieGroup I ∞ G] [CompactSpace G] :
    LieAlgebra.center ℝ (LeftInvariantDerivation I G) ⊔
        sSup (simpleIdeals ℝ (LeftInvariantDerivation I G)) = ⊤ ∧
      (simpleIdeals ℝ (LeftInvariantDerivation I G)).Finite ∧
      Disjoint (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
        (sSup (simpleIdeals ℝ (LeftInvariantDerivation I G))) ∧
      sSupIndep (simpleIdeals ℝ (LeftInvariantDerivation I G)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
  exact ⟨center_sup_sSup_simpleIdeals hinv hsymm.isRefl hΦ, finite_simpleIdeals hinv hsymm hΦ,
    disjoint_center_sSup_simpleIdeals hinv hΦ, sSupIndep_simpleIdeals hinv hsymm hΦ⟩

/-- **The structure theorem** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem 0.6.9, p. 30). A compact connected Lie group `G` has closed subgroups `T₀`, the identity
component of the centre, and `G₁, …, G_k`, such that the `Gᵢ` are distinct and are exactly the
normal subgroups of `G` that are simple (nonabelian, with no nontrivial proper connected normal
subgroups), and multiplication `φ : T₀ × G₁ × ⋯ × G_k → G` is a surjective continuous
homomorphism with finite central kernel `K` inducing an isomorphism of topological groups
`(T₀ × G₁ × ⋯ × G_k) / K ≅ G`. -/
theorem exists_structure {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G] :
    ∃ (k : ℕ) (T₀ : Subgroup G) (S : Fin k → Subgroup G) (φ : T₀ × (∀ i, S i) →* G),
      (T₀ : Set G) = connectedComponentIn (Subgroup.center G : Set G) 1 ∧
      IsClosed (T₀ : Set G) ∧
      (∀ i, IsClosed (S i : Set G) ∧ IsConnected (S i : Set G)) ∧
      Function.Injective S ∧
      {N : Subgroup G | N.Normal ∧ IsConnectedSimple N} = Set.range S ∧
      (∀ t : T₀, φ (t, 1) = t) ∧ (∀ i (g : S i), φ (1, Pi.mulSingle i g) = g) ∧
      Continuous φ ∧ Function.Surjective φ ∧
      (φ.ker : Set (T₀ × ∀ i, S i)).Finite ∧ φ.ker ≤ Subgroup.center (T₀ × ∀ i, S i) ∧
      ∃ e : ((T₀ × ∀ i, S i) ⧸ φ.ker) ≃ₜ* G, ∀ x, e (QuotientGroup.mk x) = φ x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
  have hfin := finite_simpleIdeals hinv hsymm hΦ
  have := hfin.fintype
  set s := simpleIdeals ℝ (LeftInvariantDerivation I G)
  let eqv := Fintype.equivFin s
  let J : Fin (Fintype.card s) → LieIdeal ℝ (LeftInvariantDerivation I G) :=
    fun i ↦ (eqv.symm i : LieIdeal ℝ (LeftInvariantDerivation I G))
  have hJ : ∀ i, J i ∈ s := fun i ↦ (eqv.symm i).2
  have hJinj : Function.Injective J := fun i j h ↦ eqv.symm.injective (Subtype.ext h)
  have hJsurj : ∀ L ∈ s, ∃ i, J i = L := fun L hL ↦ ⟨eqv ⟨L, hL⟩, by simp [J]⟩
  let S : Fin (Fintype.card s) → Subgroup G := fun i ↦ simpleFactor (I := I) (J i)
  let T₀ : Subgroup G := centralTorus
  have hT : T₀ ≤ Subgroup.center G := centralTorus_le_center
  have hS : Pairwise fun i j ↦ ∀ a ∈ S i, ∀ b ∈ S j, Commute a b := fun i j hij a ha b hb ↦
    commute_of_mem_simpleFactor (hJ j) (fun h ↦ hij (hJinj h)) ha hb
  have hTc : IsClosed (T₀ : Set G) := isClosed_centralTorus
  have hSc : ∀ i, IsClosed (S i : Set G) := fun i ↦ isClosed_simpleFactor _
  have hsurj : Function.Surjective (productHom T₀ S hT hS) := by
    refine surjective_productHom (I := I) hTc hSc fun L hTL hSL ↦ ?_
    refine eq_top_of_le L hTL fun L' hL' ↦ ?_
    obtain ⟨i, rfl⟩ := hJsurj L' hL'
    exact hSL i
  refine ⟨Fintype.card s, T₀, S, productHom T₀ S hT hS, coe_identityComponent _, hTc,
    fun i ↦ ⟨hSc i, isConnected_simpleFactor _⟩, ?_, ?_, productHom_fst, productHom_mulSingle,
    continuous_productHom, hsurj, finite_ker_productHom hsurj fun i ↦
      finite_simpleFactor_inter_center (hJ i), ker_productHom_le_center hsurj,
    productQuotientEquiv hTc hSc hsurj, productQuotientEquiv_mk hTc hSc hsurj⟩
  · intro i j h
    exact hJinj (simpleFactor_injOn (hJ i) (hJ j) h)
  · ext N
    constructor
    · rintro ⟨hN, hNs⟩
      obtain ⟨L, hL, rfl⟩ := exists_eq_simpleFactor (I := I) hN hNs
      obtain ⟨i, rfl⟩ := hJsurj L hL
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨simpleFactor_normal _, isConnectedSimple_simpleFactor (hJ i)⟩

end TopComb.CompactLieStructure
