module

public import TomDieck.ChapterI.Section6
public import TopComb.TransformationGroups.FamilyJoin.Coordinates

/-!
# Chapter I, Section 6: the join with the Milnor topology and the space `E(𝔉)`

T. tom Dieck, *Transformation Groups*, I.(6.7), (6.8), (6.10), (6.11), pp. 47–48, and Exercise 3 of
(6.18), p. 50. The join `*_{j ∈ J} X_j` of a family of spaces is `TopComb.IndexedMilnorJoin X`,
with the coordinates `t_j` (`weight j`, a real number in `[0, 1]`) and `p_j` (`label j`, defined
where `t_j > 0`). The space `E(𝔉) = L * L * L * ⋯` of (6.10), `L` the topological sum of the
`G/H`, `H ∈ 𝔉`, is `TopComb.FamilyClassifyingSpace 𝔉`; the countable join `L * L * ⋯` is
`TopComb.MilnorJoin L`, with the coordinates numbered `0, 1, 2, …`.
-/

@[expose] public section

open Set Topology Function MulAction TopComb

namespace TomDieck

universe u v w

section Join

variable {J : Type*} {X : J → Type*}

/-- The points of the join (p. 47). If no `X_j` is empty, the points of `*_j X_j` are represented
by the tuples `(t_j x_j | j ∈ J)` with `t_j ≥ 0`, `Σ t_j = 1` and only finitely many `t_j ≠ 0`, and
`(t_j x_j)`, `(u_j y_j)` are the same point if and only if (i) `t_j = u_j` for all `j` and (ii)
`x_j = y_j` for all `j` with `t_j ≠ 0`. -/
theorem definition_I_6_7_join :
    ((∀ j, Nonempty (X j)) → ∀ z : IndexedMilnorJoin X, ∃ t h0 hf h1, ∃ x : ∀ j, X j,
      IndexedMilnorJoin.ofTuple t h0 hf h1 x = z) ∧
    ∀ (t u : J → ℝ) (h0 : ∀ j, 0 ≤ t j) (hf : (support t).Finite) (h1 : HasSum t 1)
      (h0' : ∀ j, 0 ≤ u j) (hf' : (support u).Finite) (h1' : HasSum u 1) (x y : ∀ j, X j),
      IndexedMilnorJoin.ofTuple t h0 hf h1 x = IndexedMilnorJoin.ofTuple u h0' hf' h1' y ↔
        (∀ j, t j = u j) ∧ ∀ j, t j ≠ 0 → x j = y j :=
  ⟨fun _ => IndexedMilnorJoin.ofTuple_surjective, fun _ _ _ _ _ _ _ _ _ _ =>
    IndexedMilnorJoin.ofTuple_eq_ofTuple_iff⟩

variable [∀ j, TopologicalSpace (X j)]

/-- **Display I.(6.7)** (pp. 47–48). The coordinates `t_j : *_j X_j → [0, 1]` are continuous and
form a point-finite partition of unity, and the sets `V_j = t_j⁻¹ ]0, 1]` form an open cover. -/
theorem display_I_6_7 :
    (∀ (j : J) (x : IndexedMilnorJoin X), x.weight j ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, Continuous fun x : IndexedMilnorJoin X => x.weight j) ∧
      (∀ x : IndexedMilnorJoin X, {j | x.weight j ≠ 0}.Finite ∧ HasSum x.weight 1) ∧
      (∀ j, IsOpen {x : IndexedMilnorJoin X | 0 < x.weight j}) ∧
      ∀ x : IndexedMilnorJoin X, ∃ j, 0 < x.weight j :=
  ⟨fun j x => ⟨x.nonneg j, x.weight_le_one j⟩, IndexedMilnorJoin.continuous_weight,
    fun x => ⟨x.finite, x.sum⟩, IndexedMilnorJoin.isOpen_pos, fun x => x.exists_pos⟩

variable (X) in
/-- **Display I.(6.8)** (pp. 47–48). The topology of the join is the coarsest one (the greatest
element, in Mathlib's order of topologies) which makes the maps `t_j` and
`p_j : t_j⁻¹ ]0, 1] → X_j`, `(t_i x_i) ↦ x_j`, continuous. -/
theorem display_I_6_8 :
    IsGreatest {τ : TopologicalSpace (IndexedMilnorJoin X) |
      (∀ j, Continuous[τ, _] fun x : IndexedMilnorJoin X => x.weight j) ∧
      ∀ j, @Continuous _ _ (@instTopologicalSpaceSubtype _ _ τ) _
        fun x : {x : IndexedMilnorJoin X // 0 < x.weight j} => x.val.label j x.2}
      IndexedMilnorJoin.milnorTopology :=
  IndexedMilnorJoin.isGreatest_topology X

/-- The characterization of the topology after I.(6.8) (p. 48): `f : Y → *_j X_j` is continuous if
and only if the maps `t_j f : Y → [0, 1]` and `p_j f : f⁻¹ t_j⁻¹ ]0, 1] → X_j` are continuous. -/
theorem display_I_6_8_continuous_iff {Y : Type*} [TopologicalSpace Y]
    {f : Y → IndexedMilnorJoin X} :
    Continuous f ↔ (∀ j, Continuous fun y => (f y).weight j) ∧
      ∀ j, Continuous fun y : {y : Y // 0 < (f y).weight j} => (f y.val).label j y.2 :=
  IndexedMilnorJoin.continuous_iff

/-- The action after I.(6.8) (p. 48): if the `X_j` are `G`-spaces, then `g (t_j x_j) = (t_j g x_j)`
is a continuous action on the join. -/
theorem display_I_6_8_action {G : Type*} [Group G] [TopologicalSpace G] [∀ j, MulAction G (X j)]
    [∀ j, ContinuousSMul G (X j)] :
    ContinuousSMul G (IndexedMilnorJoin X) ∧
      ∀ (g : G) (t : J → ℝ) (h0 : ∀ j, 0 ≤ t j) (hf : (support t).Finite) (h1 : HasSum t 1)
        (x : ∀ j, X j), g • IndexedMilnorJoin.ofTuple t h0 hf h1 x =
          IndexedMilnorJoin.ofTuple t h0 hf h1 fun j => g • x j :=
  ⟨inferInstance, IndexedMilnorJoin.ofTuple_smul⟩

end Join

section Classifying

variable {G : Type v} [Group G] [TopologicalSpace G] {𝔉 : Set (Subgroup G)}

/-- **Definition I.(6.10)** (p. 48). `E(𝔉) = L * L * L * ⋯` is the join of a countable number of
copies of the topological sum `L = ⨆_{H ∈ 𝔉} G/H`. -/
theorem definition_I_6_10 :
    Nonempty (EquivariantHomeomorph G (IndexedMilnorJoin fun _ : ℕ => Σ H : 𝔉, G ⧸ H.1)
      (FamilyClassifyingSpace 𝔉)) :=
  ⟨IndexedMilnorJoin.natEquivariantHomeomorph _ G⟩

/-- The choice of homogeneous spaces in I.(6.10) (p. 48). If `(G/H_α | α ∈ A)` is a family of
homogeneous spaces with `H_α ∈ 𝔉` such that each `G/H`, `H ∈ 𝔉`, is isomorphic to a space `G/H_α`,
then the join `L * L * ⋯` for `L = ⨆_α G/H_α` is `G`-homotopy equivalent to `E(𝔉)`. -/
theorem definition_I_6_10_choice {A : Type w} {H : A → Subgroup G} (hH : ∀ a, H a ∈ 𝔉)
    (hA : ∀ K ∈ 𝔉, ∃ a, Nonempty (EquivariantHomeomorph G (G ⧸ K) (G ⧸ H a))) :
    Nonempty (EquivariantHomotopyEquiv G (MilnorJoin (Σ a, G ⧸ H a))
      (FamilyClassifyingSpace 𝔉)) :=
  ⟨orbitJoinEquiv hH fun K hK =>
    let ⟨a, ⟨e⟩⟩ := hA K hK
    ⟨a, ⟨e.toEquivariantMap⟩⟩⟩

/-- **Exercise I.(6.18), 3** (p. 50), used for (6.11). The sets `V_{j,α} = p_j⁻¹(G/H_α)` in the
join `L * L * ⋯`, `L = ⨆_α G/H_α`, form a numerable open covering: there is a locally finite
partition of unity by `G`-functions `ρ_{j,α}` with `ρ_{j,α}⁻¹ ]0, 1] ⊆ V_{j,α}`. -/
theorem exercise_I_6_18_3 {A : Type w} (H : A → Subgroup G) :
    (∀ j a, IsOpen (labelSet H j a)) ∧
      ∃ ρ : PartitionOfUnity (ℕ × A) (MilnorJoin (Σ a, G ⧸ H a)),
        (∀ j a, support (ρ (j, a)) ⊆ labelSet H j a) ∧
        ∀ i (g : G) x, ρ i (g • x) = ρ i x :=
  ⟨isOpen_labelSet H, exists_numeration_orbitJoin H⟩

/-- **Lemma I.(6.11)** (p. 48). `E(𝔉)` is an `𝔉`-numerable `G`-space. -/
theorem lemma_I_6_11 (𝔉 : Set (Subgroup G)) : IsFamilyNumerable 𝔉 (FamilyClassifyingSpace 𝔉) :=
  isFamilyNumerable_familyClassifyingSpace 𝔉

end Classifying

end TomDieck
