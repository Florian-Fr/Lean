module

public import TopComb.CubeComplexes.InconsistentPairs
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner

/-!
# The cube complex of a median graph

A *cubical complex* on a set `V` of vertices is a family of finite subsets of `V`, the vertex sets
of its cubes. Every cube is parametrized by the subsets of a finite set `ι`, so that its faces
correspond to the intervals `[A, B]` of subsets; cubes are closed under taking faces and nonempty
intersections (`CubicalComplex`). Edges are the cubes with two vertices; they form the graph
`CubicalComplex.graph`, the `1`-skeleton.

The cubes of a median graph `G` are the images of injective maps from a cube graph to `G` that
preserve adjacency.

* `TopComb.CubeComplexes.IsMedianGraph.isGeodConvex_range`: every such cube is convex.
* `TopComb.CubeComplexes.IsMedianGraph.exists_eq_image_Icc`: the nonempty convex subsets of a cube
  are its faces.
* `TopComb.CubeComplexes.IsMedianGraph.cubicalComplex`: **the cube complex of a median graph**, with
  `IsMedianGraph.graph_cubicalComplex`: its `1`-skeleton is `G`.
* `TopComb.CubeComplexes.IsMedianGraph.hasFlagLinks`: **the links of the cube complex of a median
  graph are flag complexes**: if any two of finitely many neighbours of `x` lie in a cube with `x`,
  then all of them do.

## References

* V. Chepoi, *Graphs of some CAT(0) complexes*, Adv. in Appl. Math. 24 (2000).
* M. Roller, *Poc sets, median algebras and group actions*, Habilitationsschrift, Regensburg, 1998.
-/

@[expose] public section

open Set Function

namespace TopComb.CubeComplexes

variable {V : Type*} {G : SimpleGraph V} {ι : Type*} [DecidableEq ι]

/-! ### Cubical complexes -/

/-- A cubical complex on a set of vertices, given by the vertex sets of its cubes. -/
structure CubicalComplex (V : Type*) where
  /-- The vertex sets of the cubes. -/
  cubes : Set (Set V)
  /-- Vertices are cubes. -/
  singleton_mem : ∀ v, {v} ∈ cubes
  /-- A cube is parametrized by the subsets of a finite set, such that its faces are the intervals.
  -/ exists_param : ∀ C ∈ cubes, ∃ (n : ℕ) (φ : Finset (Fin n) → V), Injective φ ∧ C = range φ ∧
    ∀ D ⊆ C, D ∈ cubes ↔ ∃ A B, A ⊆ B ∧ D = φ '' Icc A B
  /-- Two cubes meet in a cube, if they meet. -/
  inter_mem : ∀ C ∈ cubes, ∀ D ∈ cubes, (C ∩ D).Nonempty → C ∩ D ∈ cubes

namespace CubicalComplex

variable (K : CubicalComplex V)

/-- The `1`-skeleton of a cubical complex. -/
def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ {x, y} ∈ K.cubes
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {K} in
theorem graph_adj {x y : V} : K.graph.Adj x y ↔ x ≠ y ∧ {x, y} ∈ K.cubes := Iff.rfl

/-- The links of `K` are flag complexes: finitely many neighbours of a vertex `x`, any two of which
lie in a common cube with `x`, all lie in a common cube with `x`. -/
def HasFlagLinks : Prop :=
  ∀ (x : V) (N : Set V), N.Finite → (∀ y ∈ N, K.graph.Adj x y) →
    (∀ y ∈ N, ∀ z ∈ N, ∃ C ∈ K.cubes, x ∈ C ∧ y ∈ C ∧ z ∈ C) → ∃ C ∈ K.cubes, x ∈ C ∧ N ⊆ C

/-- The link of a vertex `x`: its vertices are the neighbours of `x`, and its simplices are the sets
of neighbours that lie in a cube with `x`. -/
def link (x : V) : PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ (∀ y ∈ σ, K.graph.Adj x y) ∧ ∃ C ∈ K.cubes, x ∈ C ∧ (σ : Set V) ⊆ C}
  isRelLowerSet_faces := by
    rintro σ ⟨h₁, h₂, C, hC, hx, h₃⟩
    exact ⟨h₁, fun τ hτ hne => ⟨hne, fun y hy => h₂ y (hτ hy), C, hC, hx,
      (Finset.coe_subset.2 hτ).trans h₃⟩⟩

variable {K} in
theorem mem_link {x : V} {σ : Finset V} : σ ∈ K.link x ↔ σ.Nonempty ∧ (∀ y ∈ σ, K.graph.Adj x y) ∧
    ∃ C ∈ K.cubes, x ∈ C ∧ (σ : Set V) ⊆ C := Iff.rfl

/-- The condition `HasFlagLinks` says that all links are flag complexes. -/
theorem hasFlagLinks_iff : K.HasFlagLinks ↔ ∀ x, (K.link x).IsFlag := by
  classical
  simp only [PreAbstractSimplicialComplex.isFlag_iff]
  constructor
  · intro h x σ hσ hτ
    have hadj (y : V) (hy : y ∈ σ) : K.graph.Adj x y :=
      (mem_link.1 (hτ (Finset.singleton_nonempty y) (by simpa using hy) (by simp))).2.1 y
        (Finset.mem_singleton_self y)
    refine mem_link.2 ⟨hσ, hadj, h x σ σ.finite_toSet hadj fun y hy z hz => ?_⟩
    obtain ⟨-, -, C, hC, hx, hC'⟩ := mem_link.1 (hτ (τ := {y, z}) (by simp)
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hy, hz⟩)
      Finset.card_le_two)
    exact ⟨C, hC, hx, hC' (by simp), hC' (by simp)⟩
  · intro h x N hN hadj hpair
    rcases N.eq_empty_or_nonempty with rfl | hne
    · exact ⟨{x}, K.singleton_mem x, rfl, empty_subset _⟩
    have := h x (σ := hN.toFinset) (by simpa using hne) fun τ hτ hsub hcard => ?_
    · simpa using (mem_link.1 this).2.2
    have hsub' (y : V) (hy : y ∈ τ) : y ∈ N := hN.mem_toFinset.1 (hsub hy)
    refine mem_link.2 ⟨hτ, fun y hy => hadj y (hsub' y hy), ?_⟩
    obtain ⟨y, z, rfl⟩ : ∃ y z, τ = {y, z} := by
      have := hτ.card_pos
      obtain h₁ | h₁ : τ.card = 1 ∨ τ.card = 2 := by omega
      · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h₁; exact ⟨y, y, by simp⟩
      · obtain ⟨y, z, -, rfl⟩ := Finset.card_eq_two.1 h₁; exact ⟨y, z, rfl⟩
    obtain ⟨C, hC, hx, hy, hz⟩ := hpair y (hsub' y (by simp)) z (hsub' z (by simp))
    exact ⟨C, hC, hx, by simp [insert_subset_iff, hy, hz]⟩

variable {K} in
theorem nonempty_of_mem {C : Set V} (hC : C ∈ K.cubes) : C.Nonempty := by
  obtain ⟨n, φ, -, rfl, -⟩ := K.exists_param C hC
  exact range_nonempty φ

variable {K} in
theorem finite_of_mem {C : Set V} (hC : C ∈ K.cubes) : C.Finite := by
  obtain ⟨n, φ, -, rfl, -⟩ := K.exists_param C hC
  exact finite_range φ

end CubicalComplex

/-! ### Cubes in graphs -/

/-- An injective map from the subsets of `ι` to the vertices of a graph that maps subsets that
differ in one element to adjacent vertices. -/
structure IsCubeMap (G : SimpleGraph V) (φ : Finset ι → V) : Prop where
  /-- The map is injective. -/
  injective : Injective φ
  /-- Subsets that differ in one element go to adjacent vertices. -/
  adj : ∀ A i, i ∉ A → G.Adj (φ (insert i A)) (φ A)

/-- The vertex sets of the cubes in a graph. -/
def cubesOf (G : SimpleGraph V) : Set (Set V) :=
  {C | ∃ (n : ℕ) (φ : Finset (Fin n) → V), IsCubeMap G φ ∧ C = range φ}

/-- Any finite set can be used to parametrize a cube. -/
theorem IsCubeMap.range_mem [Finite ι] {φ : Finset ι → V} (hφ : IsCubeMap G φ) :
    range φ ∈ cubesOf G := by
  have := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun A => φ (A.map e.toEmbedding), ⟨?_, fun A i hi => ?_⟩, ?_⟩
  · exact hφ.injective.comp (Finset.map_injective _)
  · simp only [Finset.map_insert]
    exact hφ.adj _ _ (by simpa using hi)
  · ext x
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨A.map e.symm.toEmbedding, congrArg φ (by ext; simp)⟩
    · rintro ⟨A, rfl⟩; exact ⟨_, rfl⟩

/-- A graph isomorphism maps cubes to cubes. -/
theorem image_mem_cubesOf {V' : Type*} {G' : SimpleGraph V'} (e : G ≃g G') {C : Set V}
    (hC : C ∈ cubesOf G) : e '' C ∈ cubesOf G' := by
  obtain ⟨n, φ, hφ, rfl⟩ := hC
  exact ⟨n, e ∘ φ, ⟨e.injective.comp hφ.injective, fun A i hi => e.map_rel_iff.2 (hφ.adj A i hi)⟩,
    (range_comp _ _).symm⟩

/-- The faces of a cube are cubes. -/
theorem IsCubeMap.image_Icc_mem [Finite ι] {φ : Finset ι → V} (hφ : IsCubeMap G φ)
    {A B : Finset ι} (hAB : A ⊆ B) : φ '' Icc A B ∈ cubesOf G := by
  let ψ (X : Finset {i // i ∈ B \ A}) : V := φ (A ∪ X.map (Embedding.subtype _))
  have hψ : IsCubeMap G ψ := by
    constructor
    · intro X Y hXY
      have h := hφ.injective hXY
      ext ⟨i, hi⟩
      have h' := Finset.ext_iff.1 h i
      have hiA := (Finset.mem_sdiff.1 hi).2
      simpa [hiA, hi, Finset.mem_sdiff.1 hi] using h'
    · intro X i hi
      have : A ∪ (insert i X).map (Embedding.subtype _) =
          insert i.1 (A ∪ X.map (Embedding.subtype _)) := by
        ext j; simp
      change G.Adj (φ _) (φ _)
      rw [this]
      refine hφ.adj _ _ ?_
      have := (Finset.mem_sdiff.1 i.2).2
      simp [this, hi]
  convert hψ.range_mem using 1
  ext x
  constructor
  · rintro ⟨X, ⟨h₁, h₂⟩, rfl⟩
    refine ⟨X.subtype _, congrArg φ ?_⟩
    ext i
    have h₃ := @h₁ i
    have h₄ := @h₂ i
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_subtype, Embedding.subtype_apply,
      Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, Finset.mem_sdiff]
    tauto
  · rintro ⟨X, rfl⟩
    refine ⟨_, ⟨Finset.subset_union_left, Finset.union_subset hAB ?_⟩, rfl⟩
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact (Finset.mem_sdiff.1 j.2).1

theorem singleton_mem_cubesOf (v : V) : {v} ∈ cubesOf G :=
  ⟨0, fun _ => v, ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩, (range_const).symm⟩

theorem pair_mem_cubesOf {u v : V} (huv : G.Adj u v) : {u, v} ∈ cubesOf G := by
  have h : IsCubeMap G (fun A : Finset Unit => if () ∈ A then u else v) := by
    constructor
    · intro A B hAB
      have := huv.ne
      ext ⟨⟩
      by_cases hA : () ∈ A <;> by_cases hB : () ∈ B <;> simp_all
    · rintro A ⟨⟩ hi; simpa [hi] using huv
  convert h.range_mem using 1
  ext x
  constructor
  · rintro (rfl | rfl)
    · exact ⟨{()}, by simp⟩
    · exact ⟨∅, by simp⟩
  · rintro ⟨A, rfl⟩
    by_cases hA : () ∈ A <;> simp [hA]

namespace IsMedianGraph

variable (h : IsMedianGraph G)

include h

omit [DecidableEq ι] in
/-- A vertex that lies in all halfspaces that contain `x` and `y` lies on a shortest path. -/
theorem mem_geodInterval_of_forall {x y z : V}
    (hz : ∀ H, IsHalfspace G H → x ∈ H → y ∈ H → z ∈ H) : z ∈ geodInterval G x y := by
  have : h.median x y z = z := by
    refine h.eq_of_forall_mem_iff fun H hH => ?_
    rw [h.median_mem_iff hH]
    have h₁ := hz H hH
    have h₂ := hz Hᶜ hH.compl
    simp only [mem_compl_iff] at h₂
    tauto
  rw [← this]
  exact (h.median_mem x y z).1

/-- **Coordinates of a cube.** For every direction `i` of a cube there is a halfspace that contains
the vertex `φ A` if and only if `i ∈ A`. All other halfspaces contain all or none of the vertices of
the cube. -/
theorem exists_coordinates {φ : Finset ι → V} (hφ : IsCubeMap G φ) :
    ∃ H : ι → Set V, (∀ i, IsHalfspace G (H i)) ∧ (∀ i A, φ A ∈ H i ↔ i ∈ A) ∧
      ∀ K, IsHalfspace G K → (∀ A, φ A ∈ K) ∨ (∀ A, φ A ∉ K) ∨ ∃ i, K = H i ∨ K = (H i)ᶜ := by
  let H (i : ι) : Set V := side G (φ {i}) (φ ∅)
  have hadj (i : ι) : G.Adj (φ {i}) (φ ∅) := hφ.adj ∅ i (Finset.notMem_empty i)
  have hside (i : ι) (A : Finset ι) (hi : i ∉ A) : side G (φ (insert i A)) (φ A) = H i := by
    induction A using Finset.induction_on with
    | empty => rfl
    | insert j A hj ih =>
      rw [Finset.mem_insert, not_or] at hi
      refine Eq.trans ?_ (ih hi.2)
      have hij : i ∉ insert j A := by simp [hi]
      have hji : j ∉ insert i A := by simp [Ne.symm hi.1, hj]
      refine (h.parallel_iff_side_eq (hφ.adj _ _ hij) (hφ.adj _ _ hi.2)).1
        (Relation.ReflTransGen.single ⟨hφ.adj _ _ hij, hφ.adj _ _ hi.2, ?_, hφ.adj _ _ hj, ?_, ?_⟩)
      · rw [Finset.insert_comm]; exact hφ.adj _ _ hji
      · exact fun he => hi.2 ((hφ.injective he).subset (Finset.mem_insert_self _ _))
      · exact fun he => hij ((hφ.injective he).superset (Finset.mem_insert_self _ _))
  have hmem (i : ι) (A : Finset ι) : φ A ∈ H i ↔ i ∈ A := by
    by_cases hi : i ∈ A
    · have := left_mem_side (hφ.adj (A.erase i) i (Finset.notMem_erase i A))
      rw [hside i _ (Finset.notMem_erase i A), Finset.insert_erase hi] at this
      exact iff_of_true this hi
    · have := right_notMem_side (G := G) (φ (insert i A)) (φ A)
      rw [hside i A hi] at this
      exact iff_of_false this hi
  refine ⟨H, fun i => h.isHalfspace_side (hadj i), hmem, fun K hK => ?_⟩
  by_cases hex : ∃ i, K = H i ∨ K = (H i)ᶜ
  · exact Or.inr (Or.inr hex)
  · push Not at hex
    have key (A : Finset ι) : φ A ∈ K ↔ φ ∅ ∈ K := by
      induction A using Finset.induction_on with
      | empty => rfl
      | insert i A hi ih =>
        rw [← ih]
        by_contra hne
        by_cases h₁ : φ (insert i A) ∈ K
        · have h₂ : φ A ∉ K := by tauto
          exact (hex i).1 ((h.eq_side hK (hφ.adj A i hi) h₁ h₂).trans (hside i A hi))
        · have h₂ : φ A ∈ K := by tauto
          refine (hex i).2 ?_
          rw [← hside i A hi, h.compl_side (hφ.adj A i hi)]
          exact h.eq_side hK (hφ.adj A i hi).symm h₂ h₁
    by_cases h₀ : φ ∅ ∈ K
    · exact Or.inl fun A => (key A).2 h₀
    · exact Or.inr (Or.inl fun A hA => h₀ ((key A).1 hA))

/-- **Cubes in median graphs are convex.** -/
theorem isGeodConvex_range [Finite ι] {φ : Finset ι → V} (hφ : IsCubeMap G φ) :
    IsGeodConvex G (range φ) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨H, hH, hmem, hall⟩ := h.exists_coordinates hφ
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ z hz
  refine ⟨Finset.univ.filter fun i => z ∈ H i, h.eq_of_forall_mem_iff fun K hK => ?_⟩
  rcases hall K hK with h₁ | h₁ | ⟨i, rfl | rfl⟩
  · exact iff_of_true (h₁ _) (hK.1 (h₁ A) (h₁ B) hz)
  · exact iff_of_false (h₁ _) (hK.2 (h₁ A) (h₁ B) hz)
  · simp [hmem]
  · simp [hmem]

/-- Intervals in a cube are intervals of subsets. -/
theorem mem_geodInterval_of_cube {φ : Finset ι → V} (hφ : IsCubeMap G φ) {A B C : Finset ι}
    (h₁ : A ∩ B ⊆ C) (h₂ : C ⊆ A ∪ B) : φ C ∈ geodInterval G (φ A) (φ B) := by
  obtain ⟨H, hH, hmem, hall⟩ := h.exists_coordinates hφ
  refine h.mem_geodInterval_of_forall fun K hK hA hB => ?_
  rcases hall K hK with h₃ | h₃ | ⟨i, rfl | rfl⟩
  · exact h₃ C
  · exact absurd hA (h₃ A)
  · rw [hmem] at *; exact h₁ (Finset.mem_inter.2 ⟨hA, hB⟩)
  · simp only [mem_compl_iff, hmem] at *
    exact fun hi => (Finset.mem_union.1 (h₂ hi)).elim hA hB

/-- **The nonempty convex subsets of a cube are its faces.** -/
theorem exists_eq_image_Icc [Finite ι] {φ : Finset ι → V} (hφ : IsCubeMap G φ) {D : Set V}
    (hD : IsGeodConvex G D) (hne : D.Nonempty) (hsub : D ⊆ range φ) :
    ∃ A B, A ⊆ B ∧ D = φ '' Icc A B := by
  have := Fintype.ofFinite ι
  have hex : ∃ A, φ A ∈ D := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨A, rfl⟩ := hsub hx
    exact ⟨A, hx⟩
  have hfin : {A | φ A ∈ D}.Finite := toFinite _
  obtain ⟨A, hA, hmin⟩ := hfin.exists_minimalFor Finset.card _ hex
  obtain ⟨B, hB, hmax⟩ := hfin.exists_maximalFor Finset.card _ hex
  have hmid {X Y Z : Finset ι} (hX : φ X ∈ D) (hY : φ Y ∈ D) (h₁ : X ∩ Y ⊆ Z) (h₂ : Z ⊆ X ∪ Y) :
      φ Z ∈ D := hD hX hY (h.mem_geodInterval_of_cube hφ h₁ h₂)
  have hle {X : Finset ι} (hX : φ X ∈ D) : A ⊆ X := by
    have h₁ : φ (A ∩ X) ∈ D := hmid hA hX subset_rfl
      (Finset.inter_subset_left.trans Finset.subset_union_left)
    have h₂ := hmin h₁ (Finset.card_le_card Finset.inter_subset_left)
    rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left h₂]
    exact Finset.inter_subset_right
  have hge {X : Finset ι} (hX : φ X ∈ D) : X ⊆ B := by
    have h₁ : φ (B ∪ X) ∈ D := hmid hB hX
      (Finset.inter_subset_left.trans Finset.subset_union_left) subset_rfl
    have h₂ := hmax h₁ (Finset.card_le_card Finset.subset_union_left)
    rw [Finset.eq_of_subset_of_card_le Finset.subset_union_left h₂]
    exact Finset.subset_union_right
  refine ⟨A, B, hle hB, Subset.antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨X, rfl⟩ := hsub hx
    exact ⟨X, ⟨hle hx, hge hx⟩, rfl⟩
  · rintro _ ⟨X, ⟨h₁, h₂⟩, rfl⟩
    exact hmid hA hB (Finset.inter_subset_left.trans h₁) (h₂.trans Finset.subset_union_right)

omit [DecidableEq ι] in
theorem isGeodConvex_of_mem_cubesOf {C : Set V} (hC : C ∈ cubesOf G) : IsGeodConvex G C := by
  obtain ⟨n, φ, hφ, rfl⟩ := hC
  exact h.isGeodConvex_range hφ

omit [DecidableEq ι] in
/-- A nonempty convex subset of a cube is a cube. -/
theorem mem_cubesOf_of_subset {C D : Set V} (hC : C ∈ cubesOf G) (hD : IsGeodConvex G D)
    (hne : D.Nonempty) (hDC : D ⊆ C) : D ∈ cubesOf G := by
  obtain ⟨n, φ, hφ, rfl⟩ := hC
  obtain ⟨A, B, hAB, rfl⟩ := h.exists_eq_image_Icc hφ hD hne hDC
  exact hφ.image_Icc_mem hAB

omit h [DecidableEq ι] in
theorem nonempty_of_mem_cubesOf {C : Set V} (hC : C ∈ cubesOf G) : C.Nonempty := by
  obtain ⟨n, φ, -, rfl⟩ := hC
  exact range_nonempty φ

omit h [DecidableEq ι] in
/-- **The cube complex of a median graph.** Its cubes are the vertex sets of the cube graphs
contained in the graph. -/
def cubicalComplex (h : IsMedianGraph G) : CubicalComplex V where
  cubes := cubesOf G
  singleton_mem := singleton_mem_cubesOf
  exists_param C hC := by
    obtain ⟨n, φ, hφ, rfl⟩ := id hC
    refine ⟨n, φ, hφ.injective, rfl, fun D hD => ⟨fun hD' => ?_, ?_⟩⟩
    · exact h.exists_eq_image_Icc hφ (h.isGeodConvex_of_mem_cubesOf hD')
        (nonempty_of_mem_cubesOf hD') hD
    · rintro ⟨A, B, hAB, rfl⟩; exact hφ.image_Icc_mem hAB
  inter_mem C hC D hD hne := h.mem_cubesOf_of_subset hC
    ((h.isGeodConvex_of_mem_cubesOf hC).inter (h.isGeodConvex_of_mem_cubesOf hD)) hne
    inter_subset_left

omit [DecidableEq ι] in
theorem adj_of_pair_mem_cubesOf {u v : V} (hne : u ≠ v) (huv : {u, v} ∈ cubesOf G) :
    G.Adj u v := by
  obtain ⟨w, hw, hd⟩ := exists_adj_dist_add_one h.connected hne
  have hw' : w ∈ ({u, v} : Set V) := by
    refine h.isGeodConvex_of_mem_cubesOf huv (mem_insert u _) (mem_insert_of_mem _ rfl) ?_
    rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 hw, hd]
  rcases hw' with rfl | hw'
  · exact hw
  · exact absurd hw' hw.ne

omit [DecidableEq ι] in
/-- The `1`-skeleton of the cube complex of a median graph is the graph. -/
theorem graph_cubicalComplex : h.cubicalComplex.graph = G := by
  ext u v
  exact ⟨fun huv => h.adj_of_pair_mem_cubesOf huv.1 huv.2,
    fun huv => ⟨huv.ne, pair_mem_cubesOf huv⟩⟩

omit [DecidableEq ι] in
/-- **The links of the cube complex of a median graph are flag complexes.** -/
theorem hasFlagLinks : h.cubicalComplex.HasFlagLinks := by
  classical
  intro x N hN hadj hpair
  simp only [h.graph_cubicalComplex] at hadj
  -- take `x` as the root; its neighbours are the ideals with one element
  let e := rootedIso x h
  have hx : e x = ⊥ := rootedIso_root h
  have hone (y : V) (hy : y ∈ N) : ∃ p, (e y).elems = {p} := by
    have h₁ : (idealGraph _).Adj (e x) (e y) := e.map_rel_iff.2 (hadj y hy)
    rw [hx, idealGraph_adj, ConsistentIdeal.elems_bot] at h₁
    rcases h₁ with h₁ | h₁
    · obtain ⟨p, -, hp⟩ := Finset.covBy_iff_exists_insert.1 h₁
      exact ⟨p, by rw [← hp]; rfl⟩
    · exact absurd h₁.lt (Finset.not_ssubset_empty _)
  have hinj {y z : V} (hyz : (e y).elems = (e z).elems) : y = z :=
    e.injective (ConsistentIdeal.ext hyz)
  rcases N.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨{x}, singleton_mem_cubesOf x, rfl, empty_subset _⟩
  have : Nonempty (RootedHalfspace G x) := ⟨(hone y₀ hy₀).choose⟩
  choose! p hp using hone
  have hcons (y : V) (hy : y ∈ N) (z : V) (hz : z ∈ N) :
      ¬ PosetWithInconsistentPairs.Inconsistent (p y) (p z) := by
    rcases eq_or_ne y z with rfl | hyz
    · exact PosetWithInconsistentPairs.inconsistent_irrefl _
    -- the cube with `x, y, z` contains a vertex opposite to `x`
    obtain ⟨C, hC, hxC, hyC, hzC⟩ := hpair y hy z hz
    obtain ⟨n, φ, hφ, rfl⟩ := hC
    obtain ⟨A, hA⟩ := hxC
    obtain ⟨B, hB⟩ := hyC
    obtain ⟨D, hD⟩ := hzC
    obtain ⟨H, hH, hmem, hall⟩ := h.exists_coordinates hφ
    let w := φ (((B ∪ D) \ A) ∪ (A ∩ (B ∩ D)))
    have hw (T : Finset (Fin n)) (hT : T = B ∨ T = D) (K : Set V) (hK : IsHalfspace G K)
        (hx' : x ∉ K) (hTK : φ T ∈ K) : w ∈ K := by
      rw [← hA] at hx'
      rcases hall K hK with h₃ | h₃ | ⟨i, rfl | rfl⟩
      · exact h₃ _
      · exact absurd hTK (h₃ T)
      · rw [hmem] at *
        rcases hT with rfl | rfl <;> simp [hTK, hx']
      · rw [mem_compl_iff, hmem] at *
        rw [not_not] at hx'
        rcases hT with rfl | rfl <;> simp [hTK, hx']
    have h₁ : y ∈ (p y).1 := by
      have : p y ∈ (e y).elems := by rw [hp y hy]; exact Finset.mem_singleton_self _
      exact (mem_rootedIdeal h).1 this
    have h₂ : z ∈ (p z).1 := by
      have : p z ∈ (e z).elems := by rw [hp z hz]; exact Finset.mem_singleton_self _
      exact (mem_rootedIdeal h).1 this
    exact fun hd => Set.disjoint_left.1 (RootedHalfspace.inconsistent_def.1 hd)
      (hw B (Or.inl rfl) _ (p y).2.1 (p y).2.2.2 (hB ▸ h₁))
      (hw D (Or.inr rfl) _ (p z).2.1 (p z).2.2.2 (hD ▸ h₂))
  have hmin (y : V) (hy : y ∈ N) (q) (hq : q ≤ p y) : q = p y := by
    have := (e y).mem_of_le hq (by rw [hp y hy]; exact Finset.mem_singleton_self _)
    rwa [hp y hy, Finset.mem_singleton] at this
  -- the sets of neighbours are the vertices of a cube
  have := hN.to_subtype
  let ψ (A : Finset N) : ConsistentIdeal (RootedHalfspace G x) :=
    ⟨A.image fun y : N => p y, by
      intro q r hqr hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr
      rw [hmin y y.2 q hqr]; exact hr, by
      intro q hq r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
      exact hcons y y.2 z z.2⟩
  have hpinj : Injective fun y : N => p y := fun y z hyz => Subtype.ext (hinj (by
    rw [hp y y.2, hp z z.2]; exact congrArg _ hyz))
  have hψ : IsCubeMap (idealGraph (RootedHalfspace G x)) ψ := by
    refine ⟨fun A B hAB => Finset.image_injective hpinj (congrArg ConsistentIdeal.elems hAB),
      fun A i hi => Or.inr ?_⟩
    change A.image _ ⋖ (insert i A).image _
    rw [Finset.image_insert]
    exact Finset.covBy_insert (fun hi' => hi (by
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hi'
      rwa [← hpinj hij]))
  refine ⟨e.symm '' range ψ, image_mem_cubesOf e.symm hψ.range_mem, ?_, fun y hy => ?_⟩
  · refine ⟨_, ⟨∅, rfl⟩, ?_⟩
    refine Eq.trans (congrArg e.symm ?_) (e.symm_apply_apply x)
    rw [hx]
    exact ConsistentIdeal.ext (by simp [ψ])
  · refine ⟨_, ⟨{⟨y, hy⟩}, rfl⟩, ?_⟩
    exact Eq.trans (congrArg e.symm (ConsistentIdeal.ext (by simp [ψ, hp y hy])))
      (e.symm_apply_apply y)

end IsMedianGraph

end TopComb.CubeComplexes
