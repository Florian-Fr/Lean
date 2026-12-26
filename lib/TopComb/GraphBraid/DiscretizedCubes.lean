module

public import TopComb.GraphBraid.ConfigurationAspherical
public import TopComb.GraphConfiguration.TwoPoints

/-!
# The cube complex of the discretized configuration space

Let `Γ` be a finite graph without loops and multiple edges. The discretized configuration space of
`n` ordered points is the union of the products of `n` pairwise disjoint closed cells of `Γ`. These
products are the cells of a cubical complex, whose vertices are the `n`-tuples of different vertices
of `Γ`. All links of this complex are flag complexes. Hence the discretized configuration space is
aspherical for every `n`, also if it is not homotopy equivalent to the configuration space.

The cells are described by their vertex sets: `TopComb.Multigraph.DiscreteCell Γ n` is the poset of
the `n`-tuples of pairwise disjoint sets, each of which consists of a vertex or of the two vertices
of an edge.

## Main definitions

* `TopComb.Multigraph.discreteComplex`: **the cube complex** of the discretized configuration space.
* `TopComb.Multigraph.discreteCellEquiv`: its poset of cells.

## Main results

* `TopComb.Multigraph.hasFlagLinks_discreteComplex`: **the links are flag complexes.**
* `TopComb.Multigraph.nonempty_homotopyEquiv_discreteComplex`: the discretized configuration space
  is homotopy equivalent to the realization of the cube complex.
* `TopComb.Multigraph.subsingleton_homotopyGroup_discretized`: **the discretized configuration
  spaces are aspherical.**
* `TopComb.Multigraph.discretized_eq_one_of_isOfFinOrder`: their fundamental groups are
  torsion-free.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, thesis, University of California,
  Berkeley, 2000.
* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023.
-/

@[expose] public section

noncomputable section

open Set Topology TopComb.CubeComplexes TopComb.InverseBundle
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap Topology.Homotopy

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

/-! ### The cells -/

variable (Γ) in
/-- The vertex sets of the closed cells of a graph. -/
def cellSets : Set (Set V) :=
  {s | (∃ v, s = {v}) ∨ ∃ e, s = {Γ.ends e false, Γ.ends e true}}

theorem singleton_mem_cellSets (v : V) : {v} ∈ Γ.cellSets := Or.inl ⟨v, rfl⟩

theorem nonempty_of_mem_cellSets {s : Set V} (hs : s ∈ Γ.cellSets) : s.Nonempty := by
  rcases hs with ⟨v, rfl⟩ | ⟨e, rfl⟩
  exacts [singleton_nonempty v, insert_nonempty _ _]

theorem exists_eq_pair {s : Set V} (hs : s ∈ Γ.cellSets) : ∃ u w, s = {u, w} := by
  rcases hs with ⟨v, rfl⟩ | ⟨e, rfl⟩
  exacts [⟨v, v, (pair_eq_singleton v).symm⟩, ⟨_, _, rfl⟩]

/-- A cell with two different vertices has no other vertices. -/
theorem eq_pair_of_mem {s : Set V} (hs : s ∈ Γ.cellSets) {u w : V} (hu : u ∈ s) (hw : w ∈ s)
    (h : u ≠ w) : s = {u, w} := by
  obtain ⟨a, b, rfl⟩ := exists_eq_pair hs
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  exacts [absurd rfl h, rfl, pair_comm _ _, absurd rfl h]

/-- The nonempty subsets of cells are cells. -/
theorem mem_cellSets_of_subset {s t : Set V} (hs : s ∈ Γ.cellSets) (hts : t ⊆ s)
    (ht : t.Nonempty) : t ∈ Γ.cellSets := by
  obtain ⟨a, b, h⟩ := exists_eq_pair hs
  rcases subset_pair_iff_eq.1 (h ▸ hts) with h1 | h1 | h1 | h1
  · exact absurd h1 ht.ne_empty
  · exact h1 ▸ singleton_mem_cellSets _
  · exact h1 ▸ singleton_mem_cellSets _
  · rwa [h1, ← h]

variable (Γ n) in
/-- **The cells of the discretized configuration space**: the tuples of pairwise disjoint closed
cells of the graph, given by their vertex sets. The order is the inclusion. -/
abbrev DiscreteCell : Type u :=
  {S : Fin n → Set V // (∀ i, S i ∈ Γ.cellSets) ∧ ∀ i j, i ≠ j → Disjoint (S i) (S j)}

namespace DiscreteCell

/-- The vertices of the cube complex: the tuples of different vertices of the graph. -/
abbrev Vertex (V : Type u) (n : ℕ) : Type u := {x : Fin n → V // Function.Injective x}

/-- The vertices of a cell. -/
def cube (S : Γ.DiscreteCell n) : Set (Vertex V n) := {x | ∀ i, x.1 i ∈ S.1 i}

theorem injective_of_mem (S : Γ.DiscreteCell n) {x : Fin n → V} (hx : ∀ i, x i ∈ S.1 i) :
    Function.Injective x := fun i j h => by
  by_contra hij
  exact disjoint_left.1 (S.2.2 i j hij) (hx i) (h ▸ hx j)

/-- The cell that consists of one vertex. -/
def single (Γ : Multigraph V E) (x : Vertex V n) : Γ.DiscreteCell n :=
  ⟨fun i => {x.1 i}, fun _ => singleton_mem_cellSets _, fun _ _ h =>
    disjoint_singleton.2 (x.2.ne h)⟩

theorem cube_single (x : Vertex V n) : (single Γ x).cube = {x} := by
  ext y
  exact ⟨fun h => Subtype.ext (funext h), fun h i => congrFun (congrArg Subtype.val h) i⟩

theorem cube_subset_iff {S T : Γ.DiscreteCell n} : S.cube ⊆ T.cube ↔ S ≤ T := by
  classical
  refine ⟨fun h i v hv => ?_, fun h x hx i => h i (hx i)⟩
  choose x hx using fun i => nonempty_of_mem_cellSets (S.2.1 i)
  have h1 : ∀ j, Function.update x i v j ∈ S.1 j := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hx j
  have h2 := h (show (⟨_, S.injective_of_mem h1⟩ : Vertex V n) ∈ S.cube from h1) i
  change Function.update x i v i ∈ T.1 i at h2
  rwa [Function.update_self] at h2

theorem cube_injective : Function.Injective (cube : Γ.DiscreteCell n → Set (Vertex V n)) :=
  fun _ _ h => le_antisymm (cube_subset_iff.1 h.le) (cube_subset_iff.1 h.ge)

theorem cube_nonempty (S : Γ.DiscreteCell n) : S.cube.Nonempty := by
  choose x hx using fun i => nonempty_of_mem_cellSets (S.2.1 i)
  exact ⟨⟨x, S.injective_of_mem hx⟩, hx⟩

/-! ### The parametrization of the cubes -/

/-- **The cubes are parametrized by the subsets of a finite set**, and their faces are the
intervals. -/
theorem exists_param (S : Γ.DiscreteCell n) :
    ∃ (m : ℕ) (φ : Finset (Fin m) → Vertex V n), Function.Injective φ ∧ S.cube = range φ ∧
      ∀ D ⊆ S.cube, D ∈ range (cube : Γ.DiscreteCell n → _) ↔ ∃ A B, A ⊆ B ∧ D = φ '' Icc A B := by
  classical
  choose u w huw using fun i => exists_eq_pair (S.2.1 i)
  let m := Nat.card {i // u i ≠ w i}
  let num : {i // u i ≠ w i} ≃ Fin m := Finite.equivFin _
  let f : Finset (Fin m) → Fin n → V := fun A i => if ∃ h : u i ≠ w i, num ⟨i, h⟩ ∈ A then w i
    else u i
  have hf : ∀ A i, f A i ∈ S.1 i := fun A i => by
    rw [huw i]
    dsimp only [f]
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  let φ : Finset (Fin m) → Vertex V n := fun A => ⟨f A, S.injective_of_mem (hf A)⟩
  have hφ : ∀ A i (h : u i ≠ w i), (num ⟨i, h⟩ ∈ A → f A i = w i) ∧
      (num ⟨i, h⟩ ∉ A → f A i = u i) := fun A i h =>
    ⟨fun h' => ite_eq_left ⟨h, h'⟩, fun h' => ite_eq_right fun ⟨_, h''⟩ => h' h''⟩
  -- the vertices of a face form an interval
  have key : ∀ T : Γ.DiscreteCell n, T ≤ S → ∀ A B : Finset (Fin m),
      (∀ i (h : u i ≠ w i), (num ⟨i, h⟩ ∈ A ↔ u i ∉ T.1 i) ∧ (num ⟨i, h⟩ ∈ B ↔ w i ∈ T.1 i)) →
      ∀ C, φ C ∈ T.cube ↔ C ∈ Icc A B := by
    intro T hT A B hAB C
    constructor
    · intro h
      constructor
      · intro k hk
        by_contra hkC
        have h1 := h (num.symm k).1
        change f C _ ∈ _ at h1
        rw [(hφ C _ (num.symm k).2).2 (by simpa using hkC)] at h1
        exact ((hAB _ (num.symm k).2).1.1 (by simpa using hk)) h1
      · intro k hk
        have h1 := h (num.symm k).1
        change f C _ ∈ _ at h1
        rw [(hφ C _ (num.symm k).2).1 (by simpa using hk)] at h1
        simpa using (hAB _ (num.symm k).2).2.2 h1
    · rintro ⟨hAC, hCB⟩ i
      change f C i ∈ _
      by_cases h : u i = w i
      · obtain ⟨v, hv⟩ := nonempty_of_mem_cellSets (T.2.1 i)
        have h1 : ∀ v ∈ S.1 i, v = u i := fun v hv => by
          rw [huw i, ← h, pair_eq_singleton] at hv
          exact hv
        rwa [h1 _ (hf C i), ← h1 v (hT i hv)]
      · by_cases hC : num ⟨i, h⟩ ∈ C
        · rw [(hφ C i h).1 hC]
          exact (hAB i h).2.1 (hCB hC)
        · rw [(hφ C i h).2 hC]
          exact not_not.1 fun h1 => hC (hAC ((hAB i h).1.2 h1))
  have hsurj : S.cube ⊆ range φ := by
    intro x hx
    refine ⟨Finset.univ.filter fun k => x.1 (num.symm k).1 = w (num.symm k).1,
      Subtype.ext (funext fun i => ?_)⟩
    change f _ i = x.1 i
    have h1 : x.1 i = u i ∨ x.1 i = w i := by
      have := hx i
      rwa [huw i] at this
    by_cases h : u i = w i
    · have h2 : ∀ A, f A i = u i := fun A => ite_eq_right fun ⟨h', _⟩ => h' h
      rw [h2]
      rcases h1 with h1 | h1
      exacts [h1.symm, h.trans h1.symm]
    · by_cases h2 : x.1 i = w i
      · rw [(hφ _ i h).1 (by simpa using h2), h2]
      · rw [(hφ _ i h).2 (by simpa using h2), h1.resolve_right h2]
  have himage : ∀ T : Γ.DiscreteCell n, T ≤ S → ∀ A B : Finset (Fin m),
      (∀ i (h : u i ≠ w i), (num ⟨i, h⟩ ∈ A ↔ u i ∉ T.1 i) ∧ (num ⟨i, h⟩ ∈ B ↔ w i ∈ T.1 i)) →
      T.cube = φ '' Icc A B := by
    intro T hT A B hAB
    ext x
    constructor
    · intro hx
      obtain ⟨C, rfl⟩ := hsurj (cube_subset_iff.2 hT hx)
      exact ⟨C, (key T hT A B hAB C).1 hx, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      exact (key T hT A B hAB C).2 hC
  refine ⟨m, φ, fun A B h => ?_, hsurj.antisymm (range_subset_iff.2 fun A => hf A),
    fun D hD => ⟨?_, ?_⟩⟩
  · ext k
    have h1 : f A (num.symm k).1 = f B (num.symm k).1 := congrFun (congrArg Subtype.val h) _
    have hA := hφ A _ (num.symm k).2
    have hB := hφ B _ (num.symm k).2
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply] at hA hB
    have h2 := (num.symm k).2
    by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B
    · simp [hkA, hkB]
    · exact absurd ((hB.2 hkB).symm.trans (h1.symm.trans (hA.1 hkA))) h2
    · exact absurd ((hA.2 hkA).symm.trans (h1.trans (hB.1 hkB))) h2
    · simp [hkA, hkB]
  · rintro ⟨T, rfl⟩
    have hT := cube_subset_iff.1 hD
    refine ⟨Finset.univ.filter fun k => u (num.symm k).1 ∉ T.1 (num.symm k).1,
      Finset.univ.filter fun k => w (num.symm k).1 ∈ T.1 (num.symm k).1, fun k hk => ?_,
      himage T hT _ _ fun i h => by simp⟩
    rw [Finset.mem_filter_univ] at hk ⊢
    obtain ⟨v, hv⟩ := nonempty_of_mem_cellSets (T.2.1 (num.symm k).1)
    have h1 := hT _ hv
    change v ∈ S.1 _ at h1
    rw [huw] at h1
    rcases h1 with rfl | rfl
    exacts [absurd hv hk, hv]
  · rintro ⟨A, B, hAB, rfl⟩
    let T : Fin n → Set V := fun i => {v ∈ S.1 i | ∀ h : u i ≠ w i,
      (v = u i → num ⟨i, h⟩ ∉ A) ∧ (v = w i → num ⟨i, h⟩ ∈ B)}
    have hTS : ∀ i, T i ⊆ S.1 i := fun i => sep_subset _ _
    have hu : ∀ i, u i ∈ S.1 i := fun i => by rw [huw i]; exact Or.inl rfl
    have hw : ∀ i, w i ∈ S.1 i := fun i => by rw [huw i]; exact Or.inr rfl
    have hTn : ∀ i, (T i).Nonempty := fun i => by
      by_cases h : u i = w i
      · exact ⟨u i, hu i, fun h' => absurd h h'⟩
      · by_cases h1 : num ⟨i, h⟩ ∈ A
        · exact ⟨w i, hw i, fun _ => ⟨fun h2 => absurd h2.symm h, fun _ => hAB h1⟩⟩
        · exact ⟨u i, hu i, fun _ => ⟨fun _ => h1, fun h2 => absurd h2 h⟩⟩
    let T' : Γ.DiscreteCell n := ⟨T, fun i => mem_cellSets_of_subset (S.2.1 i) (hTS i) (hTn i),
      fun i j hij => (S.2.2 i j hij).mono (hTS i) (hTS j)⟩
    refine ⟨T', himage T' hTS A B fun i h => ⟨⟨fun h1 h2 => (h2.2 h).1 rfl h1, fun h1 => ?_⟩,
      ⟨fun h1 => ⟨hw i, fun _ => ⟨fun h2 => absurd h2.symm h, fun _ => h1⟩⟩,
        fun h1 => (h1.2 h).2 rfl⟩⟩⟩
    by_contra h2
    exact h1 ⟨hu i, fun _ => ⟨fun _ => h2, fun h3 => absurd h3 h⟩⟩

end DiscreteCell

open DiscreteCell

variable (Γ n) in
/-- **The cube complex of the discretized configuration space** of `n` ordered points on a graph. -/
def discreteComplex : CubicalComplex (Vertex V n) where
  cubes := range (cube : Γ.DiscreteCell n → _)
  singleton_mem x := ⟨single Γ x, cube_single x⟩
  exists_param := by
    rintro _ ⟨S, rfl⟩
    exact S.exists_param
  inter_mem := by
    rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ ⟨x, hS, hT⟩
    exact ⟨⟨fun i => S.1 i ∩ T.1 i, fun i => mem_cellSets_of_subset (S.2.1 i) inter_subset_left
      ⟨x.1 i, hS i, hT i⟩, fun i j hij => (S.2.2 i j hij).mono inter_subset_left
        inter_subset_left⟩, ext fun y => ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
          fun h i => ⟨h.1 i, h.2 i⟩⟩⟩

variable (Γ n) in
/-- The poset of cells of the cube complex. -/
def discreteCellEquiv : Γ.DiscreteCell n ≃o (Γ.discreteComplex n).Cell where
  toEquiv := Equiv.ofBijective (fun S => ⟨S.cube, S, rfl⟩)
    ⟨fun _ _ h => cube_injective (congrArg Subtype.val h), by
      rintro ⟨_, S, rfl⟩; exact ⟨S, rfl⟩⟩
  map_rel_iff' := cube_subset_iff

/-- **The cube complex of the discretized configuration space has flag links** (Abrams). -/
theorem hasFlagLinks_discreteComplex (Γ : Multigraph V E) (n : ℕ) :
    (Γ.discreteComplex n).HasFlagLinks := by
  intro x N _ _ hN
  have hN' : ∀ y ∈ insert x N, ∀ z ∈ insert x N, ∃ S : Γ.DiscreteCell n, x ∈ S.cube ∧ y ∈ S.cube ∧
      z ∈ S.cube := by
    have h1 : ∀ y ∈ N, ∀ z ∈ N, ∃ S : Γ.DiscreteCell n, x ∈ S.cube ∧ y ∈ S.cube ∧ z ∈ S.cube :=
      fun y hy z hz => by
        obtain ⟨_, ⟨S, rfl⟩, h⟩ := hN y hy z hz
        exact ⟨S, h⟩
    rintro y (rfl | hy) z (rfl | hz)
    · have : z ∈ (single Γ z).cube := by rw [cube_single]; rfl
      exact ⟨_, this, this, this⟩
    · obtain ⟨S, h2, h3, h4⟩ := h1 z hz z hz
      exact ⟨S, h2, h2, h4⟩
    · obtain ⟨S, h2, h3, h4⟩ := h1 y hy y hy
      exact ⟨S, h2, h3, h2⟩
    · exact h1 y hy z hz
  let a : Fin n → Set V := fun i => (fun y : Vertex V n => y.1 i) '' insert x N
  have ha : ∀ i, a i ∈ Γ.cellSets := fun i => by
    by_cases h : ∃ y ∈ insert x N, y.1 i ≠ x.1 i
    · obtain ⟨y, hy, hyx⟩ := h
      obtain ⟨S, hSx, hSy, -⟩ := hN' y hy y hy
      refine mem_cellSets_of_subset (S.2.1 i) ?_ ⟨_, y, hy, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨T, hTx, hTy, hTz⟩ := hN' y hy z hz
      have h1 : S.1 i = T.1 i := (eq_pair_of_mem (S.2.1 i) (hSy i) (hSx i) hyx).trans
        (eq_pair_of_mem (T.2.1 i) (hTy i) (hTx i) hyx).symm
      rw [h1]
      exact hTz i
    · push Not at h
      rw [show a i = {x.1 i} from Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
        (singleton_subset_iff.2 ⟨x, mem_insert _ _, rfl⟩)]
      exact singleton_mem_cellSets _
  refine ⟨_, ⟨⟨a, ha, fun i j hij => disjoint_left.2 ?_⟩, rfl⟩,
    fun i => ⟨x, mem_insert _ _, rfl⟩, fun y hy i => ⟨y, mem_insert_of_mem _ hy, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
  change z.1 j = y.1 i at h
  obtain ⟨S, -, hSy, hSz⟩ := hN' y hy z hz
  exact disjoint_left.1 (S.2.2 i j hij) (hSy i) (h ▸ hSz j)

/-! ### The discretized configuration space -/

/-- The support of a point of the realization is a cell. -/
theorem support_bary_mem (hΓ : Γ.IsSimple) (x : Γ.Realization) :
    {v | bary x v ≠ 0} ∈ Γ.cellSets := by
  rcases eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
  · refine Or.inl ⟨v, ext fun w => ⟨fun h => ?_, ?_⟩⟩
    · by_contra h'
      exact h (bary_vertex_of_ne (Ne.symm h'))
    · rintro rfl
      exact ne_of_eq_of_ne (bary_eq_one_iff.2 rfl) one_ne_zero
  · have ht' := Ioo_subset_Icc_self ht
    refine Or.inr ⟨e, ext fun w => ⟨fun h => ends_eq_of_bary_ne_zero ht' h, ?_⟩⟩
    rintro (rfl | rfl)
    · exact ne_of_eq_of_ne (bary_char_false (hΓ.ne e) ht') (sub_pos.2 ht.2).ne'
    · exact ne_of_eq_of_ne (bary_char_true (hΓ.ne e) ht') ht.1.ne'

/-- Every cell is the support of a point of the realization. -/
theorem exists_support_bary (hΓ : Γ.IsSimple) {s : Set V} (hs : s ∈ Γ.cellSets) :
    ∃ x : Γ.Realization, {v | bary x v ≠ 0} = s := by
  rcases hs with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨.vertex v, ext fun w => ⟨fun h => ?_, ?_⟩⟩
    · by_contra h'
      exact h (bary_vertex_of_ne (Ne.symm h'))
    · rintro rfl
      exact ne_of_eq_of_ne (bary_eq_one_iff.2 rfl) one_ne_zero
  · have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨Γ.char e (1 / 2), ext fun w => ⟨fun h => ends_eq_of_bary_ne_zero ht h, ?_⟩⟩
    rintro (rfl | rfl)
    · exact ne_of_eq_of_ne (bary_char_false (hΓ.ne e) ht) (by norm_num)
    · exact ne_of_eq_of_ne (bary_char_true (hΓ.ne e) ht) (by norm_num)

variable [Finite V] [Finite E]

/-- **The discretized configuration space is the realization of a cube complex.** Let `Γ` be a
finite graph without loops and multiple edges. The union of the products of `n` pairwise disjoint
closed cells of `Γ` is homotopy equivalent to the cube complex with these products as cells. -/
theorem nonempty_homotopyEquiv_discreteComplex (hΓ : Γ.IsSimple) (n : ℕ) :
    Nonempty (Γ.discretizedConfiguration (fun _ => 1) n ≃ₕ (Γ.discreteComplex n).Realization) := by
  classical
  let _ := Fintype.ofFinite V
  let D := Γ.discretizedConfiguration (fun _ => 1) n
  let β : D → Fin n → V → ℝ := fun x i => bary (x.1.point i)
  have hβc : Continuous β := continuous_pi fun i => continuous_bary.comp
    ((OrderedConfiguration.continuous_point i).comp continuous_subtype_val)
  have hβ : IsEmbedding β :=
    (IsEmbedding.piMap fun _ => (continuous_bary.isClosedEmbedding
      (injective_bary hΓ)).isEmbedding).comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  let U : Γ.DiscreteCell n → Set D := fun S => {x | ∀ i, ∀ v ∈ S.1 i, β x i v ≠ 0}
  have hU : ∀ S, IsOpen (U S) := fun S => by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun v =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_ne_fun ((continuous_apply v).comp ((continuous_apply i).comp hβc)) continuous_const
  let r : D → Γ.DiscreteCell n := fun x => ⟨fun i => {v | β x i v ≠ 0},
    fun i => support_bary_mem hΓ _, fun i j hij => disjoint_left.2 fun v hi hj =>
      (disjoint_closedCell_one_iff.1 (x.2 i j hij) v).elim hi hj⟩
  have hr : ∀ x, x ∈ U (r x) := fun x i v hv => hv
  have hc : ∀ S, ContractibleSpace (U S) := fun S => by
    choose c hcS using fun i => exists_support_bary hΓ (S.2.1 i)
    have hcS' : ∀ i v, bary (c i) v ≠ 0 ↔ v ∈ S.1 i := fun i v => Set.ext_iff.1 (hcS i) v
    let c' : D := ⟨⟨c, fun i j h => by
      by_contra hij
      obtain ⟨v, hv⟩ := nonempty_of_mem_cellSets (S.2.1 i)
      exact disjoint_left.1 (S.2.2 i j hij) hv ((hcS' j v).1 (h ▸ (hcS' i v).2 hv))⟩,
      fun i j hij => disjoint_closedCell_one_iff.2 fun v => by
        by_contra! h
        exact disjoint_left.1 (S.2.2 i j hij) ((hcS' i v).1 h.1) ((hcS' j v).1 h.2)⟩
    have hstar : StarConvex ℝ (β c') (β '' U S) := by
      rintro _ ⟨x, hx, rfl⟩ a b ha hb hab
      have hsupp : ∀ i v, β x i v = 0 → (a • β c' + b • β x) i v = 0 := fun i v h => by
        have h1 : bary (c i) v = 0 := by
          by_contra h2
          exact hx i v ((hcS' i v).1 h2) h
        change a * bary (c i) v + b * β x i v = 0
        rw [h1, h, mul_zero, mul_zero, add_zero]
      have h1 : ∀ i, ∃ z, bary z = (a • β c' + b • β x) i := fun i => by
        refine mem_range_bary hΓ (x.1.point i) ⟨fun v => ?_, ?_⟩ (hsupp i)
        · exact add_nonneg (mul_nonneg ha (bary_nonneg _ _)) (mul_nonneg hb (bary_nonneg _ _))
        · change ∑ v, (a * bary (c i) v + b * bary (x.1.point i) v) = 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            (bary_mem_simplexPoints hΓ _).2, (bary_mem_simplexPoints hΓ _).2, mul_one, mul_one, hab]
      choose z hz using h1
      have h2 : ∀ i j, i ≠ j → ∀ v, bary (z i) v = 0 ∨ bary (z j) v = 0 := fun i j hij v => by
        rw [hz, hz]
        exact (disjoint_closedCell_one_iff.1 (x.2 i j hij) v).imp (hsupp i v) (hsupp j v)
      let z' : D := ⟨⟨z, fun i j h => by
        by_contra hij
        obtain ⟨v, hv⟩ := nonempty_of_mem_cellSets (support_bary_mem hΓ (z i))
        exact (h2 i j hij v).elim hv (h ▸ hv)⟩,
        fun i j hij => disjoint_closedCell_one_iff.2 (h2 i j hij)⟩
      refine ⟨z', fun i v hv => ?_, funext hz⟩
      change bary (z i) v ≠ 0
      rw [hz]
      have h3 : 0 < bary (c i) v := (bary_nonneg _ _).lt_of_ne' ((hcS' i v).2 hv)
      have h4 : 0 < β x i v := (bary_nonneg _ _).lt_of_ne' (hx i v hv)
      change a * bary (c i) v + b * β x i v ≠ 0
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab
        rw [hab, zero_mul, zero_add, one_mul]
        exact h4.ne'
      · exact (add_pos_of_pos_of_nonneg (mul_pos ha' h3) (mul_nonneg hb h4.le)).ne'
    have := hstar.contractibleSpace ⟨β c', c', fun i v hv => (hcS' i v).2 hv, rfl⟩
    exact (hβ.homeomorphImage (U S)).contractibleSpace
  exact (StratifyingPoset.nonempty_homotopyEquiv_orderComplex hU
    (fun S T h x hx i v hv => hx i v ((show ∀ i, S.1 i ⊆ T.1 i from h) i hv))
    (fun S T x hS hT => ⟨r x, hS, hT, hr x⟩) (eq_univ_of_forall fun x => mem_iUnion.2 ⟨r x, hr x⟩)
    hc).map fun e =>
      e.trans (Nerve.orderComplexHomeomorphOfOrderIso (Γ.discreteCellEquiv n)).toHomotopyEquiv

/-- **The discretized configuration spaces of graphs are aspherical** (Abrams): for a finite graph
without loops and multiple edges the higher homotopy groups of the union of the products of `n`
pairwise disjoint closed cells are trivial, at every point. The number `n` is arbitrary, no
subdivision of the edges is needed. -/
theorem subsingleton_homotopyGroup_discretized (hΓ : Γ.IsSimple) (n k : ℕ)
    (x : Γ.discretizedConfiguration (fun _ => 1) n) :
    Subsingleton (π_ (k + 2) (Γ.discretizedConfiguration (fun _ => 1) n) x) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_discreteComplex hΓ n
  exact subsingleton_homotopyGroup_of_homotopyEquiv e
    (fun y => (hasFlagLinks_discreteComplex Γ n).subsingleton_homotopyGroup y k) x

/-- The fundamental groups of the discretized configuration spaces of graphs are torsion-free. -/
theorem discretized_eq_one_of_isOfFinOrder (hΓ : Γ.IsSimple) (n : ℕ)
    {x : Γ.discretizedConfiguration (fun _ => 1) n}
    {g : FundamentalGroup (Γ.discretizedConfiguration (fun _ => 1) n) x} (hg : IsOfFinOrder g) :
    g = 1 := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_discreteComplex hΓ n
  exact eq_one_of_isOfFinOrder_of_homotopyEquiv e
    (fun _ _ h => (hasFlagLinks_discreteComplex Γ n).eq_one_of_isOfFinOrder h) hg

end TopComb.Multigraph
