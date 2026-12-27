module

public import TopComb.Polytopes.CubeFaceLattice
public import TopComb.Shelling.ShellingCertificates

/-!
# Lecture 8: points, graphs, polygons, simplices and cubes

G. M. Ziegler, *Lectures on Polytopes*, Example 8.2, p. 234.

The definition `TopComb.CellShelling.IsShelling` does not ask for a pure complex, so purity is
stated separately where it matters. The three complexes of polygons in Example 8.2(ii) are given by
the sets of vertices of their faces, ordered by inclusion.
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytopes TopComb.Polytope

namespace LecturesOnPolytopes

/-! ### Points and graphs -/

/-- **Example 8.2(i)** (p. 234), complexes of dimension zero. If the maximal cells are points, then
every order of them is a shelling. -/
theorem example_8_2_i_points {P : Type*} [PartialOrder P] [OrderBot P] {K : Set P} {l : List P}
    (hnd : l.Nodup) (hmem : ∀ a, a ∈ l ↔ Maximal (· ∈ K) a) (hl : ∀ a ∈ l, ⊥ ⋖ a) :
    IsShelling K l :=
  isShelling_of_covBy_bot hnd hmem hl

/-- **Example 8.2(i)** (p. 234), graphs. A finite graph with at least one edge is connected if and
only if its complex of vertices and edges is shellable and pure, that is, all maximal faces are
edges. -/
theorem example_8_2_i_graphs {W : Type*} [DecidableEq W] [Finite W] {G : SimpleGraph W}
    (hG : ∃ v w, G.Adj v w) :
    (IsShellable (graphFaces G) ∧ ∀ a, Maximal (· ∈ graphFaces G) a → a.card = 2) ↔ G.Connected :=
  isShellable_and_pure_iff_connected hG

/-- **Example 8.2(i)** (p. 234), the shelling orders of a graph without isolated vertices. An order
of the edges is a shelling if and only if the edges of every initial part form a connected graph. -/
theorem example_8_2_i_orders {W : Type*} [DecidableEq W] [Nonempty W] {G : SimpleGraph W}
    (hG : ∀ v, ∃ w, G.Adj v w) {l : List (Finset W)} :
    IsShelling (graphFaces G) l ↔ l.Nodup ∧ (∀ a, a ∈ l ↔ ∃ v w, G.Adj v w ∧ a = {v, w}) ∧
      ∀ u w, l = u ++ w → ∀ x y, (∃ a ∈ u, x ∈ a) → (∃ b ∈ u, y ∈ b) →
        (edgeListGraph u).Reachable x y :=
  isShelling_graphFaces_iff_prefix hG

/-! ### Three complexes of polygons -/

/-- The faces of a complex of polygons with the vertices `0, …, n - 1`, as sets of vertices: the
empty set, the vertices, the edges and the polygons. A polygon is given by the list of its vertices
in cyclic order. -/
def polygonFaces {n : ℕ} (C : List (List (Fin n))) : Finset (Finset (Fin n)) :=
  {∅} ∪ Finset.univ.image (fun v => {v}) ∪
    (C.flatMap fun p => (p.zip (p.rotate 1)).map fun e => {e.1, e.2}).toFinset ∪
    (C.map List.toFinset).toFinset

/-- The poset of the faces of a complex of polygons. -/
abbrev PolygonComplex {n : ℕ} (C : List (List (Fin n))) : Type := {σ // σ ∈ polygonFaces C}

instance {n : ℕ} (C : List (List (Fin n))) : OrderBot (PolygonComplex C) where
  bot := ⟨∅, by simp [polygonFaces]⟩
  bot_le _ := Finset.empty_subset _

/-- The first complex of Example 8.2(ii): two triangles `0 1 2` and `1 2 3` with a common edge, and
a third triangle `0 4 5` that shares only a vertex with one of them. -/
def firstPolygons : List (List (Fin 6)) := [[0, 1, 2], [1, 2, 3], [0, 4, 5]]

/-- The second complex of Example 8.2(ii): a ring of six polygons around a quadrilateral. -/
def secondPolygons : List (List (Fin 9)) :=
  [[0, 1, 2], [0, 2, 7, 6], [2, 1, 3], [1, 4, 3], [3, 4, 5, 8], [8, 5, 7]]

/-- The third complex of Example 8.2(ii): four triangles and a parallelogram. -/
def thirdPolygons : List (List (Fin 8)) :=
  [[0, 1, 2], [1, 2, 3], [1, 4, 5, 3], [0, 2, 6], [3, 5, 7]]

/-- The numbered polygons of the first complex. -/
def firstOrder : List (PolygonComplex firstPolygons) :=
  [⟨{0, 1, 2}, by decide⟩,
    ⟨{1, 2, 3}, by decide⟩]

/-- The numbered polygons of the second complex. -/
def secondOrder : List (PolygonComplex secondPolygons) :=
  [⟨{0, 1, 2}, by decide⟩,
    ⟨{0, 2, 6, 7}, by decide⟩,
    ⟨{1, 2, 3}, by decide⟩,
    ⟨{1, 3, 4}, by decide⟩,
    ⟨{3, 4, 5, 8}, by decide⟩]

/-- The numbered polygons of the third complex. -/
def thirdOrder : List (PolygonComplex thirdPolygons) :=
  [⟨{0, 1, 2}, by decide⟩,
    ⟨{1, 2, 3}, by decide⟩,
    ⟨{1, 3, 4, 5}, by decide⟩,
    ⟨{0, 2, 6}, by decide⟩,
    ⟨{3, 5, 7}, by decide⟩]

/-- The value of a function given by a finite table. -/
private def lookup {P : Type} [DecidableEq P] (t : List (P × List P)) (a : P) : List P :=
  ((t.find? fun x => x.1 = a).map Prod.snd).getD []

private theorem first_isShelling :
    IsShelling {c | ∃ b ∈ firstOrder, c ≤ b} firstOrder := by
  refine isShelling_of_polygons (lookup
    [(⟨{0, 1, 2}, by decide⟩,
        [⟨{0, 1}, by decide⟩,
          ⟨{1, 2}, by decide⟩,
          ⟨{0, 2}, by decide⟩]),
      (⟨{1, 2, 3}, by decide⟩,
        [⟨{1, 2}, by decide⟩,
          ⟨{2, 3}, by decide⟩,
          ⟨{1, 3}, by decide⟩])])
    (fun a => if a.1 = {0, 1, 2} then 0 else 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

private theorem second_isShelling :
    IsShelling {c | ∃ b ∈ secondOrder, c ≤ b} secondOrder := by
  refine isShelling_of_polygons (lookup
    [(⟨{0, 1, 2}, by decide⟩,
        [⟨{0, 1}, by decide⟩,
          ⟨{1, 2}, by decide⟩,
          ⟨{0, 2}, by decide⟩]),
      (⟨{0, 2, 6, 7}, by decide⟩,
        [⟨{0, 2}, by decide⟩,
          ⟨{2, 7}, by decide⟩,
          ⟨{6, 7}, by decide⟩,
          ⟨{0, 6}, by decide⟩]),
      (⟨{1, 2, 3}, by decide⟩,
        [⟨{1, 2}, by decide⟩,
          ⟨{1, 3}, by decide⟩,
          ⟨{2, 3}, by decide⟩]),
      (⟨{1, 3, 4}, by decide⟩,
        [⟨{1, 3}, by decide⟩,
          ⟨{1, 4}, by decide⟩,
          ⟨{3, 4}, by decide⟩]),
      (⟨{3, 4, 5, 8}, by decide⟩,
        [⟨{3, 4}, by decide⟩,
          ⟨{4, 5}, by decide⟩,
          ⟨{5, 8}, by decide⟩,
          ⟨{3, 8}, by decide⟩])])
    (fun a => if a.1 = {0, 1, 2} then 0 else 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

private instance (a b : PolygonComplex firstPolygons) :
    Decidable (∀ z, z < a → (∀ c, z < c → ¬c < a) → ¬z ≤ b) :=
  have (z : PolygonComplex firstPolygons) : Decidable (∀ c, z < c → ¬c < a) := inferInstance
  inferInstance

/-- **Example 8.2(ii)** (p. 234), the first complex. The first two triangles are a shelling of the
complex that they generate, but the whole complex is not shellable. -/
theorem example_8_2_ii_first :
    IsShelling {c | ∃ b ∈ firstOrder, c ≤ b} firstOrder ∧
      ¬IsShellable (univ : Set (PolygonComplex firstPolygons)) := by
  have h : ∀ a b : PolygonComplex firstPolygons, (∀ y, a ≤ y → y ≤ a) → (∀ y, b ≤ y → y ≤ b) →
      ((0 ∈ a.1 ∧ 4 ∈ a.1) ↔ ¬(0 ∈ b.1 ∧ 4 ∈ b.1)) → ∀ z, z < a → (∀ c, z < c → ¬c < a) →
        ¬z ≤ b := by
    decide +kernel
  refine ⟨first_isShelling, not_isShellable_of_split (p := fun a => 0 ∈ a.1 ∧ 4 ∈ a.1)
    ⟨⟨{0, 4, 5}, by decide⟩, ⟨mem_univ _, fun y _ => ?_⟩, by decide⟩
    ⟨⟨{0, 1, 2}, by decide⟩, ⟨mem_univ _, fun y _ => ?_⟩, by decide⟩
    fun a b ha hb hab z hz => h a b (fun y => ha.2 (mem_univ y)) (fun y => hb.2 (mem_univ y)) hab z
      hz.lt fun c h1 h2 => hz.2 h1 h2⟩
  all_goals
    revert y
    decide +kernel

/-- **Example 8.2(ii)** (p. 234), the second complex. The first five polygons are a shelling of the
complex that they generate, but the whole complex is not shellable. -/
theorem example_8_2_ii_second :
    IsShelling {c | ∃ b ∈ secondOrder, c ≤ b} secondOrder ∧
      ¬IsShellable (univ : Set (PolygonComplex secondPolygons)) := by
  refine ⟨second_isShelling, ?_⟩
  have hρ : IsEulerianRank fun a : PolygonComplex secondPolygons => min a.1.card 3 := by
    intro y z hyz
    change signedCard _ {w | y ≤ w ∧ w ≤ z} = 0
    rw [signedCard_eq_sum]
    revert y z
    decide +kernel
  refine not_isShellable_of_signedCard hρ (r := 3) (by decide +kernel) ?_
    ⟨⊥, fun _ => bot_le⟩
  have h : (univ : Set (PolygonComplex secondPolygons)) = {w | True} := rfl
  rw [h, signedCard_eq_sum]
  decide +kernel

/-- **Example 8.2(ii)** (p. 234), the third complex. The five polygons are a shelling. -/
theorem example_8_2_ii_third :
    IsShelling (univ : Set (PolygonComplex thirdPolygons)) thirdOrder := by
  refine isShelling_of_polygons (lookup
    [(⟨{0, 1, 2}, by decide⟩,
        [⟨{0, 1}, by decide⟩,
          ⟨{1, 2}, by decide⟩,
          ⟨{0, 2}, by decide⟩]),
      (⟨{1, 2, 3}, by decide⟩,
        [⟨{1, 2}, by decide⟩,
          ⟨{2, 3}, by decide⟩,
          ⟨{1, 3}, by decide⟩]),
      (⟨{1, 3, 4, 5}, by decide⟩,
        [⟨{1, 3}, by decide⟩,
          ⟨{1, 4}, by decide⟩,
          ⟨{4, 5}, by decide⟩,
          ⟨{3, 5}, by decide⟩]),
      (⟨{0, 2, 6}, by decide⟩,
        [⟨{0, 2}, by decide⟩,
          ⟨{2, 6}, by decide⟩,
          ⟨{0, 6}, by decide⟩]),
      (⟨{3, 5, 7}, by decide⟩,
        [⟨{3, 5}, by decide⟩,
          ⟨{5, 7}, by decide⟩,
          ⟨{3, 7}, by decide⟩])])
    (fun a => if a.1 = {0, 1, 2} then 0 else 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

/-! ### Simplices and cubes -/

/-- **Example 8.2(iii)** (p. 234). Every order of the facets of a simplex is a shelling of its
boundary complex. -/
theorem example_8_2_iii {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsSimplex P) {l : List (FaceLattice P)}
    (hnd : l.Nodup) (hmem : ∀ F, F ∈ l ↔ F ⋖ ⊤) : IsShelling (Iio ⊤) l :=
  hP.isShelling_boundary hnd hmem

/-- **Example 8.2(iv)** (p. 234). Every order of the facets of the cube `[-1, 1]ⁿ` in which the
first facet `F` and the last facet `F'` satisfy `F' = -F` is a shelling of the boundary complex. -/
theorem example_8_2_iv {n : ℕ} {F F' : FaceLattice (cube n)} {m : List (FaceLattice (cube n))}
    (hopp : ∀ x, x ∈ F'.1 ↔ -x ∈ F.1) (hnd : (F :: m ++ [F']).Nodup)
    (hmem : ∀ A, A ∈ F :: m ++ [F'] ↔ A ⋖ ⊤) : IsShelling (Iio ⊤) (F :: m ++ [F']) :=
  isShelling_boundary_cube hopp hnd hmem

/-- **Example 8.2(iv)** (p. 234), the facets of the cube are the `2 n` sets given by `x j = ±1`. -/
theorem example_8_2_iv_facets {n : ℕ} (hn : 1 ≤ n) {A : FaceLattice (cube n)} :
    A ⋖ ⊤ ↔ ∃ (j : Fin n) (s : SignType), s ≠ 0 ∧ A.1 = {x ∈ cube n | x j = s} :=
  covBy_top_cube_iff hn

end LecturesOnPolytopes
