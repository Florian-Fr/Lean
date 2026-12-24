module

public import TomDieck.ChapterI.Section6Join
public import TopComb.TransformationGroups.FamilyJoin.Absorption

/-!
# Chapter I, Section 6: the classifying space of a family

T. tom Dieck, *Transformation Groups*, I.(6.6), (6.13)–(6.15), (6.17), pp. 47–50, the remark on
`E(𝔉)(𝔉)` and Exercise 5 of (6.18), p. 50. The space `E(𝔉)` is
`TopComb.FamilyClassifyingSpace 𝔉`, and `X * Y` is `TopComb.MilnorJoinPair X Y`, the join of a
family with two members in the Milnor topology.
-/

@[expose] public section

open Set Topology Function MulAction TopComb

namespace TomDieck

universe u v w

section Maps

variable {G : Type*} [Group G] {X Z : Type*} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Z] [MulAction G Z]

/-- **Display I.(6.15)** (p. 49). Two `G`-maps `f, g : Z → X * X * ⋯`, with the coordinates
`(t₀ f₀, t₁ f₁, …)` and `(u₀ g₀, u₁ g₁, …)`, are `G`-homotopic to `G`-maps with the coordinates
`(t₀ f₀, 0, t₁ f₁, 0, …)` and `(0, u₀ g₀, 0, u₁ g₁, …)`. -/
theorem display_I_6_15 (f g : EquivariantMap G Z (MilnorJoin X)) :
    ∃ f' g' : EquivariantMap G Z (MilnorJoin X),
      EquivariantHomotopic f f' ∧ EquivariantHomotopic g g' ∧
      (∀ z n, (f' z).weight (2 * n) = (f z).weight n ∧ (f' z).weight (2 * n + 1) = 0 ∧
        ∀ h h', (f' z).label (2 * n) h = (f z).label n h') ∧
      ∀ z n, (g' z).weight (2 * n + 1) = (g z).weight n ∧ (g' z).weight (2 * n) = 0 ∧
        ∀ h h', (g' z).label (2 * n + 1) h = (g z).label n h' := by
  have he : Injective fun n : ℕ => 2 * n := fun i j h => by
    simp only at h
    omega
  have ho : Injective fun n : ℕ => 2 * n + 1 := fun i j h => by
    simp only at h
    omega
  refine ⟨(MilnorJoin.reindex G X _ he).comp f, (MilnorJoin.reindex G X _ ho).comp g,
    equivariantHomotopic_reindex _ he f, equivariantHomotopic_reindex _ ho g,
    fun z n => ⟨MilnorJoin.reindex_weight (G := G) _ he _ n,
      MilnorJoin.reindex_weight_of_notMem (G := G) _ he _ ?_,
      MilnorJoin.reindex_label (G := G) _ he _ n⟩,
    fun z n => ⟨MilnorJoin.reindex_weight (G := G) _ ho _ n,
      MilnorJoin.reindex_weight_of_notMem (G := G) _ ho _ ?_,
      MilnorJoin.reindex_label (G := G) _ ho _ n⟩⟩
  · rintro ⟨m, hm⟩
    simp only at hm
    omega
  · rintro ⟨m, hm⟩
    simp only at hm
    omega

/-- **Proposition I.(6.14)** (p. 49). Let `X` be a `G`-space and `E = X * X * ⋯` the join of a
countable number of copies of `X`. Then any two `G`-maps `Z → E` are `G`-homotopic. -/
theorem proposition_I_6_14 (f g : EquivariantMap G Z (MilnorJoin X)) :
    EquivariantHomotopic f g :=
  equivariantHomotopic_of_milnorJoin f g

end Maps

variable {G : Type v} [Group G] [TopologicalSpace G] {𝔉 : Set (Subgroup G)}

/-- **Lemma I.(6.13)** (p. 49). An `𝔉`-numerable `G`-space `Z` admits a `G`-map `Z → E(𝔉)`. -/
theorem lemma_I_6_13 {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
    (hZ : IsFamilyNumerable 𝔉 Z) : Nonempty (EquivariantMap G Z (FamilyClassifyingSpace 𝔉)) :=
  ⟨hZ.classifyingMap⟩

/-- **Theorem I.(6.6)** (p. 47). Let `𝔉` be a family of closed subgroups of `G` which contains the
intersection of any two of its members. The space `E(𝔉)` is an `𝔉`-numerable Hausdorff `G`-space,
and each `𝔉`-numerable `G`-space `X` admits, up to `G`-homotopy, a unique `G`-map `X → E(𝔉)`.
Moreover `E(𝔉)(𝔉) = E(𝔉)` (p. 50): the isotropy groups of `E(𝔉)` belong to `𝔉`. -/
theorem theorem_I_6_6 [IsTopologicalGroup G] (h𝔉 : IsIsotropyFamily 𝔉)
    (hinter : ∀ H ∈ 𝔉, ∀ K ∈ 𝔉, H ⊓ K ∈ 𝔉) :
    (T2Space (FamilyClassifyingSpace 𝔉) ∧ ContinuousSMul G (FamilyClassifyingSpace 𝔉) ∧
      IsFamilyNumerable 𝔉 (FamilyClassifyingSpace 𝔉)) ∧
    (∀ (X : Type u) [TopologicalSpace X] [MulAction G X], IsFamilyNumerable 𝔉 X →
      ∃ f : EquivariantMap G X (FamilyClassifyingSpace 𝔉),
        ∀ f' : EquivariantMap G X (FamilyClassifyingSpace 𝔉), EquivariantHomotopic f' f) ∧
    familyPart (FamilyClassifyingSpace 𝔉) 𝔉 = univ :=
  ⟨⟨t2Space_familyClassifyingSpace h𝔉.1, inferInstance, lemma_I_6_11 𝔉⟩,
    fun _ _ _ hX => ⟨hX.classifyingMap, fun _ => proposition_I_6_14 _ _⟩,
    eq_univ_of_forall fun x => stabilizer_mem (fun H : 𝔉 => H.2) h𝔉.2 hinter x⟩

/-- The uniqueness statement after I.(6.6) (p. 47), for a set `𝔉` of closed subgroups. An
`𝔉`-numerable Hausdorff `G`-space `E` such that each `𝔉`-numerable Hausdorff `G`-space admits, up
to `G`-homotopy, a unique `G`-map to `E` is `G`-homotopy equivalent to `E(𝔉)`. -/
theorem theorem_I_6_6_uniqueness [IsTopologicalGroup G] (h𝔉 : ∀ H ∈ 𝔉, IsClosed (H : Set G))
    {E : Type v} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [T2Space E]
    (hE : IsFamilyNumerable 𝔉 E)
    (hu : ∀ (X : Type v) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X],
      IsFamilyNumerable 𝔉 X →
        ∃ f : EquivariantMap G X E, ∀ f' : EquivariantMap G X E, EquivariantHomotopic f' f) :
    Nonempty (EquivariantHomotopyEquiv G E (FamilyClassifyingSpace 𝔉)) :=
  have := t2Space_familyClassifyingSpace h𝔉
  ⟨familyClassifyingEquiv hE (hu _ (lemma_I_6_11 𝔉)).choose fun f g =>
    let h := (hu E hE).choose_spec
    (h f).trans (h g).symm⟩

/-- **Proposition I.(6.17)** (p. 50). For an `𝔉`-numerable `G`-space `X` the join `X * E(𝔉)` is
`G`-homotopy equivalent to `E(𝔉)`. -/
theorem proposition_I_6_17 {X : Type u} [TopologicalSpace X] [MulAction G X]
    (hX : IsFamilyNumerable 𝔉 X) :
    Nonempty (EquivariantHomotopyEquiv G (MilnorJoinPair X (FamilyClassifyingSpace 𝔉))
      (FamilyClassifyingSpace 𝔉)) :=
  ⟨joinClassifyingEquiv hX⟩

/-- **Exercise I.(6.18), 5** (p. 50). For `H ∈ 𝔉` the space `E(𝔉)^H` is contractible. -/
theorem exercise_I_6_18_5 {H : Subgroup G} (hH : H ∈ 𝔉) :
    ContractibleSpace (fixedPoints H (FamilyClassifyingSpace 𝔉)) :=
  contractibleSpace_fixedPoints hH

end TomDieck
