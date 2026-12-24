module

public import TopComb.CompactLie.StructureAlgebra
public import TopComb.CompactLie.StructureCharacter
public import TopComb.CompactLie.StructureProduct

/-!
# The factors in the structure theorem for compact connected Lie groups

Let `G` be a compact connected Lie group with Lie algebra `𝔤 = 𝔷 ⊕ 𝔤₁ ⊕ ⋯ ⊕ 𝔤ₖ`, the sum of
its centre and of its simple ideals. For a simple ideal `J` let `G_J` be the identity component of
the intersection of the closure of the commutator subgroup with the subgroup of elements whose
adjoint action fixes all other simple ideals. Then `G_J` is a closed connected normal subgroup
with Lie algebra `J`, distinct factors commute, and each factor meets the centre in a finite set.
The identity component `T₀` of the centre has Lie algebra `𝔷`. This is the construction in the
proof of Bredon, *Introduction to Compact Transformation Groups*, Theorem 0.6.9 (p. 30).

## Main results

* `TopComb.CompactLieStructure.simpleFactor`, `lieSubalgebraOfSubgroup_simpleFactor`.
* `TopComb.CompactLieStructure.commute_of_mem_simpleFactor`.
* `TopComb.CompactLieStructure.lieSubalgebraOfSubgroup_centralTorus`.
* `TopComb.CompactLieStructure.eq_top_of_le`: the Lie algebras of `T₀` and of the `G_J` generate.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.CompactLieStructure

attribute [local instance] finiteDimensional_lieAlgebra
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

include I in
/-- **An invariant inner product.** The Lie algebra of a compact Lie group carries a symmetric,
anisotropic, `ad`-invariant bilinear form. -/
theorem exists_invariant_form [CompactSpace G] :
    ∃ Φ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G),
      Φ.lieInvariant (LeftInvariantDerivation I G) ∧ Φ.IsSymm ∧ IsAnisotropic Φ := by
  obtain ⟨Φ, hsymm, hpos, hinv⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  refine ⟨Φ, lieInvariant_of_isInvariantForm hinv, hsymm, fun x hx ↦ ?_⟩
  by_contra h
  exact (hpos x h).ne' hx

/-- **The Lie algebra of the closure of the commutator subgroup** contains every bracket. -/
theorem lie_mem_closure_commutator [IsTopologicalGroup G] (X Y : LeftInvariantDerivation I G) :
    ⁅X, Y⁆ ∈ lieSubalgebraOfSubgroup (I := I) (commutator G).topologicalClosure :=
  lie_mem_of_commutator_le (Subgroup.isClosed_topologicalClosure _)
    (Subgroup.le_topologicalClosure _) X Y

/-- A simple ideal lies in the Lie algebra of the closure of the commutator subgroup. -/
theorem le_lieSubalgebraOfSubgroup_closure_commutator [IsTopologicalGroup G]
    {J : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ : J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G)) {Y : LeftInvariantDerivation I G}
    (hY : Y ∈ J) : Y ∈ lieSubalgebraOfSubgroup (I := I) (commutator G).topologicalClosure := by
  rw [← lie_self_eq hJ] at hY
  have hY' : Y ∈ LieSubmodule.toSubmodule (⁅J, J⁆ : LieIdeal ℝ (LeftInvariantDerivation I G)) :=
    hY
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hY'
  refine Submodule.span_le.2 ?_ hY'
  rintro _ ⟨x, -, y, -, rfl⟩
  exact lie_mem_closure_commutator x y

/-- **The factor attached to a simple ideal** `J`: the identity component of the intersection of
the closure of the commutator subgroup with the `Ad`-fixer of the other simple ideals. -/
def simpleFactor [IsTopologicalGroup G] (J : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    Subgroup G :=
  identityComponent ((commutator G).topologicalClosure ⊓
    adFix (I := I) (⋃ J' ∈ simpleIdeals ℝ (LeftInvariantDerivation I G) \ {J},
      (J' : Set (LeftInvariantDerivation I G))))

variable [IsTopologicalGroup G]

theorem isClosed_simpleFactor (J : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    IsClosed (simpleFactor J : Set G) :=
  isClosed_identityComponent ((Subgroup.isClosed_topologicalClosure _).inter (isClosed_adFix _))

omit [T2Space G] in
theorem isConnected_simpleFactor (J : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    IsConnected (simpleFactor J : Set G) :=
  isConnected_identityComponent _

/-- The factors are normal subgroups. -/
theorem simpleFactor_normal [CompactSpace G] [ConnectedSpace G]
    (J : LieIdeal ℝ (LeftInvariantDerivation I G)) : (simpleFactor J).Normal := by
  have : (commutator G).Normal := Subgroup.commutator_normal ⊤ ⊤
  have := Subgroup.is_normal_topologicalClosure (commutator G)
  have : (adFix (I := I) (⋃ J' ∈ simpleIdeals ℝ (LeftInvariantDerivation I G) \ {J},
      (J' : Set (LeftInvariantDerivation I G)))).Normal := by
    refine adFix_normal fun h X hX ↦ ?_
    simp only [Set.mem_iUnion] at hX ⊢
    obtain ⟨J', hJ', hX⟩ := hX
    exact ⟨J', hJ', Ad_mem_of_mem J' h hX⟩
  exact identityComponent_normal (Subgroup.normal_inf_normal _ _)

/-- **The Lie algebra of the factor** attached to a simple ideal `J` is `J`. -/
theorem lieSubalgebraOfSubgroup_simpleFactor [CompactSpace G] [ConnectedSpace G]
    {J : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ : J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G)) :
    lieSubalgebraOfSubgroup (I := I) (simpleFactor J) =
      (J : LieSubalgebra ℝ (LeftInvariantDerivation I G)) := by
  obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
  have hN := Subgroup.isClosed_topologicalClosure (commutator G)
  rw [simpleFactor, lieSubalgebraOfSubgroup_identityComponent (hN.inter (isClosed_adFix _)),
    lieSubalgebraOfSubgroup_inf hN (isClosed_adFix _)]
  ext Y
  rw [LieSubalgebra.mem_inf, mem_lieSubalgebraOfSubgroup_adFix, LieIdeal.mem_toLieSubalgebra]
  have hfix : (∀ X ∈ ⋃ J' ∈ simpleIdeals ℝ (LeftInvariantDerivation I G) \ {J},
      (J' : Set (LeftInvariantDerivation I G)), ⁅Y, X⁆ = 0) ↔
      Y ∈ LieAlgebra.center ℝ (LeftInvariantDerivation I G) ⊔ J := by
    rw [← mem_center_sup_iff hinv hsymm hΦ hJ]
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro h J' hJ' hne y hy
      exact h y ⟨J', ⟨hJ', hne⟩, hy⟩
    · rintro h X ⟨J', ⟨hJ', hne⟩, hX⟩
      exact h J' hJ' hne X hX
  rw [hfix]
  constructor
  · rintro ⟨hYN, hYJ⟩
    obtain ⟨z, hz, y, hy, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 hYJ
    have hzN : z ∈ lieSubalgebraOfSubgroup (I := I) (commutator G).topologicalClosure := by
      have := sub_mem hYN (le_lieSubalgebraOfSubgroup_closure_commutator hJ hy)
      simpa using this
    rw [eq_zero_of_mem_center_of_mem_closure_commutator hz hzN, zero_add]
    exact hy
  · intro hY
    exact ⟨le_lieSubalgebraOfSubgroup_closure_commutator hJ hY,
      LieSubmodule.mem_sup_right hY⟩

/-- **Distinct factors commute.** -/
theorem commute_of_mem_simpleFactor [CompactSpace G] [ConnectedSpace G]
    {J J' : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ' : J' ∈ simpleIdeals ℝ (LeftInvariantDerivation I G)) (hne : J ≠ J') {a b : G}
    (ha : a ∈ simpleFactor J) (hb : b ∈ simpleFactor J') : Commute a b := by
  have haF : a ∈ adFix (I := I) (⋃ J'' ∈ simpleIdeals ℝ (LeftInvariantDerivation I G) \ {J},
      (J'' : Set (LeftInvariantDerivation I G))) :=
    (Subgroup.mem_inf.1 (identityComponent_le _ ha)).2
  let C : Subgroup G := Subgroup.centralizer {a}
  have hC : IsClosed (C : Set G) := Set.isClosed_centralizer _
  have hle : simpleFactor J' ≤ C := by
    refine le_of_lieSubalgebraOfSubgroup_le (I := I) (isClosed_simpleFactor J')
      (isConnected_simpleFactor J').isPreconnected hC ?_
    rw [lieSubalgebraOfSubgroup_simpleFactor hJ']
    intro X hX
    apply mem_lieSubalgebraOfSubgroup_of_forall
    intro t
    have hAd : Ad (I := I) a X = X := by
      refine (mem_adFix.1 haF) X ?_
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨J', ⟨hJ', Ne.symm hne⟩, hX⟩
    have hconj := conj_lieExp (I := I) a (t • X)
    rw [map_smul, hAd] at hconj
    rw [Subgroup.mem_centralizer_singleton_iff]
    symm
    calc a * lieExp (I := I) (t • X) = a * lieExp (I := I) (t • X) * a⁻¹ * a := by group
      _ = lieExp (I := I) (t • X) * a := by rw [hconj]
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hle hb)).symm

/-- **The factors meet the centre in finite sets.** -/
theorem finite_simpleFactor_inter_center [CompactSpace G] [ConnectedSpace G]
    {J : LieIdeal ℝ (LeftInvariantDerivation I G)}
    (hJ : J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G)) :
    ((simpleFactor J : Set G) ∩ Subgroup.center G).Finite := by
  obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
  have hZ : IsClosed (Subgroup.center G : Set G) := TopComb.SemisimpleCover.isClosed_center
  have hK : IsClosed ((simpleFactor J ⊓ Subgroup.center G : Subgroup G) : Set G) :=
    (isClosed_simpleFactor J).inter hZ
  have := finite_of_lieSubalgebraOfSubgroup_eq_bot (I := I) hK ?_
  · simpa using this
  rw [lieSubalgebraOfSubgroup_inf (isClosed_simpleFactor J) hZ,
    lieSubalgebraOfSubgroup_simpleFactor hJ, lieSubalgebraOfSubgroup_center, eq_bot_iff]
  intro Y hY
  rw [LieSubalgebra.mem_inf, LieIdeal.mem_toLieSubalgebra, LieIdeal.mem_toLieSubalgebra] at hY
  rw [LieSubalgebra.mem_bot]
  have hd := disjoint_center_sSup_simpleIdeals hinv hΦ
  exact (Submodule.disjoint_def.1 (LieSubmodule.disjoint_toSubmodule.2 hd)) Y hY.2
    (le_sSup hJ hY.1)

/-- **The identity component `T₀` of the centre.** -/
def centralTorus : Subgroup G := identityComponent (Subgroup.center G)

omit [T2Space G] in
theorem centralTorus_le_center : centralTorus (G := G) ≤ Subgroup.center G :=
  identityComponent_le _

theorem isClosed_centralTorus : IsClosed (centralTorus (G := G) : Set G) :=
  isClosed_identityComponent TopComb.SemisimpleCover.isClosed_center

omit [T2Space G] in
theorem isConnected_centralTorus : IsConnected (centralTorus (G := G) : Set G) :=
  isConnected_identityComponent _

include I in
/-- **The Lie algebra of `T₀`** is the centre `𝔷` of the Lie algebra. -/
theorem lieSubalgebraOfSubgroup_centralTorus [CompactSpace G] [ConnectedSpace G] :
    lieSubalgebraOfSubgroup (I := I) (centralTorus (G := G)) =
      (LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)) := by
  rw [centralTorus, lieSubalgebraOfSubgroup_identityComponent
    TopComb.SemisimpleCover.isClosed_center, lieSubalgebraOfSubgroup_center]

/-- **The Lie algebras of `T₀` and of the factors generate** the Lie algebra of `G`. -/
theorem eq_top_of_le [CompactSpace G] [ConnectedSpace G]
    (L : LieSubalgebra ℝ (LeftInvariantDerivation I G))
    (hT : lieSubalgebraOfSubgroup (I := I) (centralTorus (G := G)) ≤ L)
    (hS : ∀ J ∈ simpleIdeals ℝ (LeftInvariantDerivation I G),
      lieSubalgebraOfSubgroup (I := I) (simpleFactor J) ≤ L) : L = ⊤ := by
  obtain ⟨Φ, hinv, hsymm, hΦ⟩ := exists_invariant_form (I := I) (G := G)
  rw [eq_top_iff]
  intro Y _
  have hY : Y ∈ (LieAlgebra.center ℝ (LeftInvariantDerivation I G) ⊔
      sSup (simpleIdeals ℝ (LeftInvariantDerivation I G)) :
        LieIdeal ℝ (LeftInvariantDerivation I G)) := by
    rw [center_sup_sSup_simpleIdeals hinv hsymm.isRefl hΦ]
    exact LieSubmodule.mem_top Y
  have hY' : Y ∈ LieSubmodule.toSubmodule (LieAlgebra.center ℝ (LeftInvariantDerivation I G) ⊔
      sSup (simpleIdeals ℝ (LeftInvariantDerivation I G)) :
        LieIdeal ℝ (LeftInvariantDerivation I G)) :=
    hY
  rw [LieSubmodule.sup_toSubmodule, LieSubmodule.sSup_toSubmodule] at hY'
  rw [lieSubalgebraOfSubgroup_centralTorus] at hT
  refine (sup_le ?_ (sSup_le ?_) : _ ≤ L.toSubmodule) hY'
  · intro X hX
    exact hT hX
  · rintro _ ⟨J, hJ, rfl⟩ X hX
    have := hS J hJ
    rw [lieSubalgebraOfSubgroup_simpleFactor hJ] at this
    exact this hX

end TopComb.CompactLieStructure
