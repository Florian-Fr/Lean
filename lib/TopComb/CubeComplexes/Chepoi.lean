module

public import TopComb.CubeComplexes.Contractible
public import TopComb.CubeComplexes.SquaresOfCubes
public import TopComb.CubeComplexes.WordGroup
public import TopComb.Simplicial.EdgePathCocycle
public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Chepoi's theorem

**Median graphs are exactly the `1`-skeleta of simply connected cubical complexes with flag links.**

* `TopComb.CubeComplexes.CubicalComplex.isSimplyConnected_squareComplex`: if the realization of a
  cubical complex is simply connected, then any two edge paths with the same ends are homotopic
  through squares.
* `TopComb.CubeComplexes.CubicalComplex.isMedianGraph_graph`: **the `1`-skeleton of a simply
  connected cubical complex with flag links is a median graph.**
* `TopComb.CubeComplexes.CubicalComplex.cubes_eq_cubesOf`: such a complex is the cube complex of its
  `1`-skeleton.
* `TopComb.CubeComplexes.CubicalComplex.contractibleSpace_realization`: such a complex is
  contractible.
* `TopComb.CubeComplexes.isMedianGraph_iff_exists_cubicalComplex`: the characterization.

By Gromov's theorem, the simply connected cubical complexes with flag links are the cubical
complexes whose `ℓ²`-metric is a CAT(0) metric (in finite dimensions). The metric does not occur in
this file.

## References

* V. Chepoi, *Graphs of some CAT(0) complexes*, Adv. in Appl. Math. 24 (2000).
* M. Gromov, *Hyperbolic groups*, in: Essays in group theory, Springer, 1987.
-/

@[expose] public section

open Set Function AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.CubeComplexes

namespace CubicalComplex

variable {V : Type*} (K : CubicalComplex V)

open SquareComplex (WordGroup)

/-! ### The class of the edge paths in a cube between two vertices -/

open Classical in
/-- The homotopy class of the edge paths from `x` to `y` in a cube that contains both vertices. -/
noncomputable def cubeClass (x y : V) : K.squareComplex.WordGroup :=
  if h : ∃ w, ∃ C ∈ K.cubes, x ∈ C ∧ y ∈ C ∧ K.IsPathIn C x w y then
    WordGroup.ofWord _ h.choose else 1

variable {K} in
theorem cubeClass_eq {C : Set V} (hC : C ∈ K.cubes) {x y : V} (hx : x ∈ C) (hy : y ∈ C)
    {w : List K.graph.Dart} (hw : K.IsPathIn C x w y) :
    K.cubeClass x y = WordGroup.ofWord _ w := by
  have hex : ∃ w, ∃ C ∈ K.cubes, x ∈ C ∧ y ∈ C ∧ K.IsPathIn C x w y := ⟨w, C, hC, hx, hy, hw⟩
  rw [cubeClass, dite_eq_left hex]
  obtain ⟨D, hD, hx', hy', hw'⟩ := hex.choose_spec
  -- compare both with a path in the intersection of the two cubes
  obtain ⟨u, hu⟩ := exists_isPathIn (K.inter_mem C hC D hD ⟨x, hx, hx'⟩) ⟨hy, hy'⟩ ⟨hx, hx'⟩
  have h₁ : WordGroup.ofWord K.squareComplex w * WordGroup.ofWord _ u = 1 :=
    WordGroup.ofWord_eq_ofWord.2 (pathHomotopic_nil_of_mem_cube hC hx
      (hw.append (hu.mono inter_subset_left)))
  have h₂ : WordGroup.ofWord K.squareComplex hex.choose * WordGroup.ofWord _ u = 1 :=
    WordGroup.ofWord_eq_ofWord.2 (pathHomotopic_nil_of_mem_cube hD hx'
      (hw'.append (hu.mono inter_subset_right)))
  exact mul_right_cancel (h₂.trans h₁.symm)

variable {K} in
theorem cubeClass_mul {C : Set V} (hC : C ∈ K.cubes) {x y z : V} (hx : x ∈ C) (hy : y ∈ C)
    (hz : z ∈ C) : K.cubeClass x y * K.cubeClass y z = K.cubeClass x z := by
  obtain ⟨u, hu⟩ := exists_isPathIn hC hx hy
  obtain ⟨v, hv⟩ := exists_isPathIn hC hy hz
  rw [cubeClass_eq hC hx hy hu, cubeClass_eq hC hy hz hv, cubeClass_eq hC hx hz (hu.append hv),
    WordGroup.ofWord_mul]

theorem cubeClass_dart (e : K.graph.Dart) :
    K.cubeClass e.fst e.snd = WordGroup.ofWord _ [e] := by
  refine cubeClass_eq (graph_adj.1 e.adj).2 (mem_insert _ _) (mem_insert_of_mem _ rfl) ⟨?_, ?_⟩
  · exact SquareComplex.IsPath.cons (S := K.squareComplex) (e := e) .nil
  · intro e' he'
    rw [List.mem_singleton.1 he']
    exact ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩

/-! ### Edge paths in the barycentric subdivision -/

/-- A vertex of a cube. -/
noncomputable def base (C : K.Cell) : V := (nonempty_of_mem C.2).some

variable {K} in
theorem base_mem (C : K.Cell) : K.base C ∈ C.1 := (nonempty_of_mem C.2).some_mem

/-- A vertex as a cell. -/
def vertexCell (x : V) : K.Cell := ⟨{x}, K.singleton_mem x⟩

theorem base_vertexCell (x : V) : K.base (K.vertexCell x) = x := base_mem (K.vertexCell x)

variable {K} in
/-- The cubes in a simplex of the order complex lie in a cube of the simplex. -/
theorem exists_forall_subset {σ : Finset K.Cell} (hσ : σ ∈ orderComplex K.Cell) :
    ∃ C : K.Cell, ∀ D ∈ σ, D.1 ⊆ C.1 := by
  rw [mem_orderComplex_iff'] at hσ
  obtain ⟨C, hC⟩ := σ.exists_maximal hσ.1
  refine ⟨C, fun D hD => ?_⟩
  rcases hσ.2 D hD C hC.1 with h | h
  · exact h
  · exact hC.2 hD h

/-- The classes of the edge paths between the chosen vertices of cubes form a cocycle. -/
theorem isEdgeCocycle_cubeClass :
    IsEdgeCocycle (orderComplex K.Cell) fun C D => K.cubeClass (K.base C) (K.base D) := by
  intro A B C h
  obtain ⟨σ, hσ, hA, hB, hC⟩ := (isTriangle_iff _).1 h
  obtain ⟨D, hD⟩ := exists_forall_subset hσ
  exact cubeClass_mul D.2 (hD A hA (base_mem A)) (hD B hB (base_mem B)) (hD C hC (base_mem C))

variable {K} in
theorem isEdge_of_le {C D : K.Cell} (h : C ≤ D) : (orderComplex K.Cell).IsEdge C D := by
  classical
  refine (isEdge_iff _).2
    ⟨{C, D}, mem_orderComplex_iff'.2 ⟨by simp, fun A hA B hB => ?_⟩, by simp, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  exacts [Or.inl le_rfl, Or.inl h, Or.inr h, Or.inl le_rfl]

variable {K} in
/-- Every edge path of the cubical complex comes from an edge path of the barycentric
subdivision. -/
theorem exists_edgePath {x y : V} {w : List K.graph.Dart} (hw : K.squareComplex.IsPath x w y) :
    ∃ p : (orderComplex K.Cell).EdgePath (K.vertexCell x) (K.vertexCell y),
      edgeCocycleProd (fun C D => K.cubeClass (K.base C) (K.base D)) p = WordGroup.ofWord _ w := by
  induction hw with
  | nil => exact ⟨.nil, rfl⟩
  | @cons w e _ ih =>
    obtain ⟨p, hp⟩ := ih
    let E : K.Cell := ⟨{e.fst, e.snd}, (graph_adj.1 e.adj).2⟩
    have h₁ : K.vertexCell e.fst ≤ E := singleton_subset_iff.2 (mem_insert _ _)
    have h₂ : K.vertexCell e.snd ≤ E := singleton_subset_iff.2 (mem_insert_of_mem _ rfl)
    let q : (orderComplex K.Cell).EdgePath (K.vertexCell e.fst) (K.vertexCell e.snd) :=
      .cons (isEdge_of_le h₁) (.cons (isEdge_of_le h₂).symm .nil)
    have hq : edgeCocycleProd (fun C D => K.cubeClass (K.base C) (K.base D)) q =
        WordGroup.ofWord _ [e] := by
      rw [← cubeClass_dart, edgeCocycleProd_cons, edgeCocycleProd_cons, edgeCocycleProd_nil,
        mul_one, base_vertexCell, base_vertexCell]
      exact cubeClass_mul E.2 (mem_insert _ _) (base_mem E) (mem_insert_of_mem _ rfl)
    exact ⟨p.append q, (edgeCocycleProd_append _ p q).trans 
      (congrArg₂ (· * ·) hp hq)⟩

variable {K} in
theorem exists_isPath_of_edgePath {C D : K.Cell} (p : (orderComplex K.Cell).EdgePath C D) :
    ∃ w, K.squareComplex.IsPath (K.base C) w (K.base D) := by
  induction p with
  | nil => exact ⟨[], .nil⟩
  | cons h p ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨σ, hσ, hA, hB⟩ := (isEdge_iff _).1 h
    obtain ⟨F, hF⟩ := exists_forall_subset hσ
    obtain ⟨u, hu⟩ := exists_isPathIn F.2 (hF _ hA (base_mem _)) (hF _ hB (base_mem _))
    exact ⟨w ++ u, SquareComplex.isPath_append_iff.2 ⟨_, hu.1, hw⟩⟩

/-- **From topology to edge paths.** If the realization of a cubical complex is simply connected,
then any two vertices are joined by an edge path, and edge paths with the same ends are homotopic.
-/
theorem isSimplyConnected_squareComplex [SimplyConnectedSpace K.Realization] :
    K.squareComplex.IsSimplyConnected := by
  have hne : Nonempty K.Realization := inferInstance
  refine ⟨?_, fun x y => ?_, fun {x y w w'} hw hw' => ?_⟩
  · obtain ⟨z⟩ := hne
    obtain ⟨C, -⟩ := (mem_orderComplex_iff'.1 (support_mem _ z)).1
    exact ⟨K.base C⟩
  · obtain ⟨p⟩ := (orderComplex K.Cell).nonempty_edgePath_of_pathConnectedSpace_realization
      (K.vertexCell x) (K.vertexCell y)
    obtain ⟨w, hw⟩ := exists_isPath_of_edgePath p
    rw [base_vertexCell, base_vertexCell] at hw
    exact ⟨w, hw⟩
  · obtain ⟨p, hp⟩ := exists_edgePath hw
    obtain ⟨p', hp'⟩ := exists_edgePath hw'
    have h₁ : EdgePathClass.mk p = EdgePathClass.mk p' :=
      ((orderComplex K.Cell).edgePathClassEquivHomotopicQuotient _ _).injective
        (Subsingleton.elim _ _)
    have h₂ := K.isEdgeCocycle_cubeClass.edgeCocycleProd_homotopic (EdgePathClass.exact h₁)
    exact WordGroup.ofWord_eq_ofWord.1 (hp.symm.trans (h₂.trans hp'))

/-! ### Chepoi's theorem -/

variable {K}

/-- **Chepoi's theorem.** The `1`-skeleton of a simply connected cubical complex with flag links is
a median graph. -/
theorem isMedianGraph_graph [SimplyConnectedSpace K.Realization] (hK : K.HasFlagLinks) :
    IsMedianGraph K.graph := by
  rw [← skeleton_squareComplex]
  exact SquareComplex.isMedianGraph_skeleton (isNonpositivelyCurved hK)
    K.isSimplyConnected_squareComplex

/-- Cubes of `K` are cubes in the `1`-skeleton of `K`. -/
theorem cubes_subset_cubesOf : K.cubes ⊆ cubesOf K.graph := by
  intro C hC
  obtain ⟨n, φ, hφ, rfl, hface⟩ := K.exists_param C hC
  refine ⟨n, φ, ⟨hφ, fun A i hi => SimpleGraph.Adj.symm ?_⟩, rfl⟩
  refine (adj_iff_of_param hφ hface _ _).2 ⟨i, ?_⟩
  ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]

/-- **A simply connected cubical complex with flag links is determined by its `1`-skeleton**: its
cubes are the cubes in the graph. -/
theorem cubes_eq_cubesOf [SimplyConnectedSpace K.Realization] (hK : K.HasFlagLinks) :
    K.cubes = cubesOf K.graph := by
  refine cubes_subset_cubesOf.antisymm ?_
  have h := isMedianGraph_graph hK
  rintro _ ⟨n, φ, hφ, rfl⟩
  have hadj (i : Fin n) : K.graph.Adj (φ ∅) (φ {i}) := (hφ.adj ∅ i (Finset.notMem_empty i)).symm
  -- any two edges at `φ ∅` lie in a square of `K`
  have hsq (i j : Fin n) : ∃ C ∈ K.cubes, φ ∅ ∈ C ∧ φ {i} ∈ C ∧ φ {j} ∈ C := by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨_, (hadj i).2, mem_insert _ _, mem_insert_of_mem _ rfl, mem_insert_of_mem _ rfl⟩
    have h₁ : K.graph.Adj (φ {i}) (φ {j, i}) := (hφ.adj {i} j (by simpa using hij.symm)).symm
    have h₂ : K.graph.Adj (φ {j}) (φ {j, i}) := by
      rw [Finset.pair_comm]; exact (hφ.adj {j} i (by simpa using hij)).symm
    have hne : φ {j, i} ≠ φ ∅ := hφ.injective.ne (by simp)
    have hd₁ := SimpleGraph.dist_eq_one_iff_adj.2 (hadj i)
    have hd₂ := SimpleGraph.dist_eq_one_iff_adj.2 (hadj j)
    have hd := h.dist_eq_two (hadj i).symm h₁ hne.symm
    have hc := K.isSimplyConnected_squareComplex
    obtain ⟨e, e', hflip, hx⟩ := SquareComplex.exists_flip_of_dist (isNonpositivelyCurved hK) hc
      (x := φ ∅) (f := (⟨(_, _), h₁⟩ : K.graph.Dart)) (f' := (⟨(_, _), h₂⟩ : K.graph.Dart))
      (fun he => hij (Finset.singleton_injective (hφ.injective (congrArg (fun d => d.fst) he)))) rfl
      (by rw [skeleton_squareComplex]; exact (congrArg (· + 1) hd₁).trans hd.symm)
      (by rw [skeleton_squareComplex]; exact (congrArg (· + 1) hd₂).trans hd.symm)
    obtain ⟨h₃, h₄, h₅, -, -, -, C, hC, a₁, a₂, a₃, -⟩ := hflip
    have h₆ : e.fst = φ ∅ := by
      rw [skeleton_squareComplex] at hx
      have h₇ : K.graph.dist (φ ∅) e.fst + 1 = K.graph.dist (φ ∅) (φ {i}) := hx
      exact (h.connected.dist_eq_zero_iff.1 (by omega)).symm
    exact ⟨C, hC, h₆ ▸ a₁, (show e.snd = φ {i} from h₃) ▸ a₂, (show e'.snd = φ {j} from h₄) ▸ a₃⟩
  obtain ⟨D, hD, h₀, hN⟩ := hK (φ ∅) (range fun i => φ {i}) (finite_range _)
    (by rintro _ ⟨i, rfl⟩; exact hadj i) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hsq i j)
  have hDconv := h.isGeodConvex_of_mem_cubesOf (cubes_subset_cubesOf hD)
  -- so the whole cube lies in a cube of `K`
  have hsub : range φ ⊆ D := by
    obtain ⟨A, B, hAB, hAB'⟩ := h.exists_eq_image_Icc hφ
      ((h.isGeodConvex_range hφ).inter hDconv) ⟨φ ∅, ⟨_, rfl⟩, h₀⟩ inter_subset_left
    have hA : A ⊆ ∅ := by
      obtain ⟨X, hX, hX'⟩ : φ ∅ ∈ φ '' Icc A B := hAB' ▸ ⟨⟨_, rfl⟩, h₀⟩
      exact hφ.injective hX' ▸ hX.1
    have hB (i : Fin n) : i ∈ B := by
      obtain ⟨X, hX, hX'⟩ : φ {i} ∈ φ '' Icc A B := hAB' ▸ ⟨⟨_, rfl⟩, hN ⟨i, rfl⟩⟩
      exact hX.2 (hφ.injective hX' ▸ Finset.mem_singleton_self i)
    rintro _ ⟨X, rfl⟩
    have : φ X ∈ range φ ∩ D := hAB' ▸ ⟨X, ⟨hA.trans (Finset.empty_subset X), fun i _ => hB i⟩, rfl⟩
    exact this.2
  obtain ⟨m, ψ, hψ, rfl, hface⟩ := K.exists_param D hD
  refine (hface _ hsub).2 (h.exists_eq_image_Icc (φ := ψ) ⟨hψ, fun A i hi => ?_⟩
    (h.isGeodConvex_range hφ) (range_nonempty φ) hsub)
  refine SimpleGraph.Adj.symm ((adj_iff_of_param hψ hface _ _).2 ⟨i, ?_⟩)
  ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]

/-- Cubical complexes with the same cubes are equal. -/
theorem ext_cubes {K L : CubicalComplex V} (h : K.cubes = L.cubes) : K = L := by
  cases K; cases L; congr

/-- A simply connected cubical complex with flag links is the cube complex of a median graph. -/
theorem eq_cubicalComplex [SimplyConnectedSpace K.Realization] (hK : K.HasFlagLinks) :
    K = (isMedianGraph_graph hK).cubicalComplex := ext_cubes (cubes_eq_cubesOf hK)

/-- **Simply connected cubical complexes with flag links are contractible.** -/
theorem contractibleSpace_realization [SimplyConnectedSpace K.Realization] (hK : K.HasFlagLinks) :
    ContractibleSpace K.Realization := by
  have := (isMedianGraph_graph hK).contractibleSpace_realization
  rwa [← eq_cubicalComplex hK] at this

end CubicalComplex

/-- **Chepoi's theorem.** A graph is a median graph if and only if it is the `1`-skeleton of a
simply connected cubical complex with flag links. The complex is unique by
`CubicalComplex.eq_cubicalComplex`. -/
theorem isMedianGraph_iff_exists_cubicalComplex {V : Type*} {G : SimpleGraph V} :
    IsMedianGraph G ↔ ∃ K : CubicalComplex V, K.graph = G ∧ K.HasFlagLinks ∧
      SimplyConnectedSpace K.Realization := by
  constructor
  · intro h
    have := h.contractibleSpace_realization
    exact ⟨h.cubicalComplex, h.graph_cubicalComplex, h.hasFlagLinks, inferInstance⟩
  · rintro ⟨K, rfl, hK, _⟩
    exact CubicalComplex.isMedianGraph_graph hK

end TopComb.CubeComplexes
