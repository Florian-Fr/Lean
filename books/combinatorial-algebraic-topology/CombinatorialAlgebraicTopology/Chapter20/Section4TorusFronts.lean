module

public import TopComb.HomPlus.TorusFrontExample
public import TopComb.HomPlus.TorusFrontPath
public import TopComb.HomPlus.TorusFrontSymmetry

/-!
# Chapter 20, Section 4: torus fronts

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 20.4.2 and 20.4.3, pp. 360–363.

**Coordinates.** The coordinates of the proof of Proposition 20.17 are used for all items: `m` is
the number of northbound edges and `n` is the number of eastbound edges. The grid paths connect
`(-x, x)` with `(n - x, m + x)`, the group `ℤ × ℤ` acts by the translations by `(-1, 1)` and
`(n, m)`, and the horizontal legs consist of the `n` eastbound edges. The end point of the paths in
the text before Definition 20.15 is `(m - x, n + x)`.

**Encoding.** The vertices of a path are numbered from `0` to `m + n`, and the edge `i` leads from
the vertex `i` to the vertex `i + 1`. Since both ends of a path become the same vertex of the front,
the edges and vertices of a front are numbered by `ZMod (m + n)`. A torus front is given by the set
of its northbound edges (`torusFront_northbound`), and a flip by one of its members, in which all
corners of the flip are northwestern, and by the set of these corners (`flip_of_front`).
-/

@[expose] public section

open Finset
open TopComb.TorusFront

namespace CombinatorialAlgebraicTopology

variable {m n g : ℕ}

/-! ### Torus fronts -/

/-- **Definition 20.15** (p. 360), torus fronts: the orbits of the group `ℤ × ℤ` on the set of all
grid paths (`GridPath m n`) with `m` northbound and `n` eastbound edges. -/
def definition_20_15 (m n : ℕ) : Type := Front m n

/-- The grid paths of the text before **Definition 20.15** (p. 360): the steps are `(0, 1)` and
`(1, 0)`, and the path connects `(-x, x)` with `(n - x, m + x)`, for some integer `x`. -/
theorem gridPath (p : GridPath m n) :
    (∃ x : ℤ, p.pt 0 = (-x, x) ∧ p.pt (Fin.last _) = (n - x, m + x)) ∧
      ∀ i : Fin (m + n), p.pt i.succ = p.pt i.castSucc + (0, 1) ∨
        p.pt i.succ = p.pt i.castSucc + (1, 0) :=
  ⟨p.ends, p.step⟩

/-- **Definition 20.15** (p. 360): two grid paths represent the same torus front if and only if a
translation by an integral combination of `(-1, 1)` and `(n, m)` maps one path to the other. -/
theorem definition_20_15_orbits (p q : GridPath m n) : p.front = q.front ↔
    ∃ u : ℤ × ℤ, ∀ i, q.pt i = p.pt i + (u.1 • (-1, 1) + u.2 • ((n : ℤ), (m : ℤ))) :=
  Quotient.eq.trans (exists_congr fun _ => funext_iff)

/-- The text after **Definition 20.15** (p. 360): every torus front has a unique representative that
starts from the point `(0, 0)`. -/
theorem definition_20_15_representative [NeZero (m + n)] (T : definition_20_15 m n) :
    ∃! p : GridPath m n, p.pt 0 = 0 ∧ p.front = T :=
  Front.existsUnique_representative T

/-- A torus front is given by the set of its northbound edges, and each set of `m` residue classes
modulo `m + n` occurs. -/
theorem torusFront_northbound [NeZero (m + n)] :
    ∃ e : definition_20_15 m n ≃ {S : Finset (ZMod (m + n)) // #S = m},
      ∀ (p : GridPath m n) (i : Fin (m + n)), ((i.val : ℕ) : ZMod (m + n)) ∈ (e p.front).1 ↔
        p.pt i.succ = p.pt i.castSucc + (0, 1) :=
  ⟨Front.northEquiv m n, fun p i => p.natCast_mem_north i⟩

/-! ### Flips -/

/-- Sharp corners (pp. 360–361): the vertex `i` is a northwestern sharp corner if the edge `i - 1`
is northbound and the edge `i` is eastbound, and a southeastern sharp corner if the edge `i - 1` is
eastbound and the edge `i` is northbound. -/
theorem sharp_corners {N : ℕ} (S : Finset (ZMod N)) (i : ZMod N) :
    (IsNW S i ↔ i - 1 ∈ S ∧ i ∉ S) ∧ (IsSE S i ↔ i - 1 ∉ S ∧ i ∈ S) := ⟨Iff.rfl, Iff.rfl⟩

/-- Elementary flips (p. 361), with the discussion of the vertex `(0, 0)` on p. 362: if the
northwestern sharp corners `(a, b)` in the set `K` are replaced by `(a + 1, b - 1)`, the result is a
grid path, and its northbound edges are those of the front `flipAt p.north K`. If the vertex `0`
belongs to `K`, both end points of the path are moved. -/
theorem elementary_flips [NeZero (m + n)] (p : GridPath m n) {K : Finset (ZMod (m + n))}
    (hK : ∀ i ∈ K, IsNW p.north i) : ∃ q : GridPath m n, q.north = flipAt p.north K ∧
      ∀ j : Fin (m + n + 1), q.pt j =
        if ((j.val : ℕ) : ZMod (m + n)) ∈ K then p.pt j + (1, -1) else p.pt j :=
  p.exists_flip hK

/-- Flips (p. 361): a flip is given by a front `S` and by a set `C` of northwestern or southeastern
sharp corners of `S` no two of which are neighbours. There is exactly one element of `Flip m n`
with the set of corners `C` and the member `S`. -/
theorem flip_of_front [NeZero (m + n)] {S : Finset (ZMod (m + n))} (hS : #S = m)
    (C : Finset (ZMod (m + n))) (hC : ∀ i ∈ C, IsNW S i ∨ IsSE S i) (hC' : ∀ i ∈ C, i + 1 ∉ C) :
    ∃! F : Flip m n, F.corners = C ∧ S ∈ F.members :=
  existsUnique_flip hS C hC hC'

/-- The members of a flip (p. 361): the fronts that arise if one of the two positions is chosen for
each of the corners. -/
theorem members_of_flip (F : Flip m n) (S : Finset (ZMod (m + n))) :
    S ∈ F.members ↔ ∃ K ⊆ F.corners, flipAt F.north K = S := Flip.mem_members

/-! ### The complex of torus fronts -/

/-- **Definition 20.16** (p. 361), the cubical complex `TF_{m,n,g}`: the set of all flips whose
members have horizontal legs of length at least `g`. The order is the inclusion of cells. -/
def definition_20_16 (m n g : ℕ) : Set (Flip m n) := {F | ∀ S ∈ F.members, HasLegs g S}

theorem definition_20_16_eq (m n g : ℕ) : definition_20_16 m n g = frontComplex m n g := rfl

/-- **Definition 20.16** (p. 361), the vertices: these are the fronts whose horizontal legs have
length at least `g`, and all cells of dimension `0` are of this form. -/
theorem definition_20_16_vertices :
    (∀ {S : Finset (ZMod (m + n))} (h : #S = m),
      vertex S h ∈ definition_20_16 m n g ↔ HasLegs g S) ∧
      ∀ F : Flip m n, F.dim = 0 ↔ F = vertex F.north F.card_north :=
  ⟨vertex_mem_frontComplex_iff, fun _ => dim_eq_zero_iff⟩

/-- **Definition 20.16** (p. 361), the cells: the set of cells is closed under faces; the faces of
the flip `F` form the face poset of a cube whose dimension is the number of the corners of `F`; and
the vertices of this cube are the members of `F`. Here a face of the cube is given by a nonempty set
of positions for each corner. -/
theorem definition_20_16_cubes [NeZero (m + n)] :
    IsLowerSet (definition_20_16 m n g) ∧
      (∀ F : Flip m n, Nonempty ({G : Flip m n // G ≤ F} ≃o
        {c : F.corners → Finset Bool // ∀ i, (c i).Nonempty})) ∧
      ∀ (F : Flip m n) {S : Finset (ZMod (m + n))} (h : #S = m), vertex S h ≤ F ↔ S ∈ F.members :=
  ⟨isLowerSet_frontComplex, fun F => ⟨Flip.facesIso F⟩, fun _ _ h => vertex_le_iff h⟩

/-- The text after **Definition 20.16** (p. 361): for `g = 1` there are no conditions. -/
theorem definition_20_16_one [NeZero (m + n)] : definition_20_16 m n 1 = Set.univ :=
  frontComplex_one

/-- The text after **Definition 20.16** (p. 361): the horizontal legs of length `1` are included, so
that for `g > 1` a front with horizontal legs of length at least `g` does not contain two
consecutive northbound edges. In general the condition says that the edge `e + j` is not northbound
if `e` is northbound and `0 < j < g`. -/
theorem horizontal_legs {N : ℕ} [NeZero N] {S : Finset (ZMod N)} :
    (HasLegs g S ↔ ∀ e ∈ S, ∀ j : ℕ, 0 < j → j < g → e + j ∉ S) ∧
      (1 < g → HasLegs g S → ∀ e ∈ S, e + 1 ∉ S) :=
  ⟨hasLegs_iff, fun hg h e he => by simpa using hasLegs_iff.1 h e he 1 one_pos hg⟩

/-! ### The comparison with selections of points on a circle -/

/-- **Proposition 20.17** (p. 361): the cubical complexes `Φ_{m,N,g}` and `TF_{m,N-m,g}` are
isomorphic, for `N ≥ 3`, `g ≥ 1`, and `m ≥ 2` or `g ≤ N`. The isomorphism preserves the dimension.
Here `CircularCell m N g` is the complex `Φ_{m,N,g}` of Definition 20.13, p. 358. -/
theorem proposition_20_17 {N : ℕ} (hN : 3 ≤ N) (hm : m ≤ N) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ N) :
    ∃ e : CircularCell m N g ≃o definition_20_16 m (N - m) g, ∀ c, (e c).1.dim = c.dim := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  refine ⟨(circularIso hN hg h).symm, fun c => ?_⟩
  obtain ⟨F, rfl⟩ := (circularIso hN hg h).surjective c
  exact (congrArg (fun F : frontComplex m n g => F.1.dim)
    ((circularIso hN hg h).symm_apply_apply F)).trans (dim_circularIso hN hg h F).symm

/-- The proof of **Proposition 20.17** (p. 361): the selection of `m` points of the circular
`(m + n)`-set corresponds to the front whose northbound edges have these numbers, and a corner
`i + 1` of a flip corresponds to the pair `{i, i + 1}`. -/
theorem proposition_20_17_explicit (hN : 3 ≤ m + n) (hg : 1 ≤ g) (h : 2 ≤ m ∨ g ≤ m + n) :
    ∃ e : definition_20_16 m n g ≃o CircularCell m (m + n) g, ∀ F,
      (e F).sets = F.1.north.image fun i => if i + 1 ∈ F.1.corners then {i, i + 1} else {i} :=
  ⟨circularIso hN hg h, fun F => circularIso_sets hN hg h F⟩

/-- The hypothesis `m ≥ 2` or `g ≤ N` in **Proposition 20.17**: for `m = 1` and `g > N` the complex
`TF_{1,N-1,g}` is empty, whereas `Φ_{1,N,g}` has the single points as vertices. -/
theorem proposition_20_17_one {N : ℕ} (hN : 1 ≤ N) (hg : N < g) :
    IsEmpty (definition_20_16 1 (N - 1) g) ∧ Nonempty (CircularCell 1 N g) :=
  ⟨isEmpty_frontComplex_one (by omega), nonempty_circularCell_one N g⟩

/-- The text after **Proposition 20.17** (p. 362): `TF_{m,n,1}` is isomorphic to `TF_{n,m,1}`, and
`Φ_{m,N,1}` is isomorphic to `Φ_{N-m,N,1}`. -/
theorem symmetry_one (m n : ℕ) [NeZero (m + n)] [NeZero (n + m)] :
    Nonempty (definition_20_16 m n 1 ≃o definition_20_16 n m 1) ∧
      ∀ {k N : ℕ}, 3 ≤ N → k ≤ N → Nonempty (CircularCell k N 1 ≃o CircularCell (N - k) N 1) :=
  ⟨⟨reflectIso m n⟩, nonempty_circularCell_one_iso⟩

/-- The first sentence on p. 360: `Φ_{m,gm,g}` is a disjoint union of `g` points, for `m ≥ 2`. -/
theorem equidistant_selections (hm : 2 ≤ m) (h : 3 ≤ m * g) :
    Nat.card (CircularCell m (m * g) g) = g ∧ ∀ c : CircularCell m (m * g) g, c.dim = 0 :=
  card_circularCell_of_mul_eq hm h

/-! ### The example `m = n = 3` -/

/-- The example on p. 362 with Figure 20.6: the complex `TF_{3,3,1}` consists of two cubes, of six
squares and of their faces, and each of the squares contains a vertex that does not belong to any
other maximal cell. -/
theorem example_3_3_1 : ∃ (Q : Fin 2 → Flip 3 3) (R : ZMod 6 → Flip 3 3) (v : ZMod 6 → Flip 3 3),
    (∀ i, (Q i).dim = 3) ∧ (∀ j, (R j).dim = 2) ∧ (∀ j, (v j).dim = 0) ∧
      Function.Injective Q ∧ Function.Injective R ∧
      (∀ F ∈ definition_20_16 3 3 1, (∃ i, F ≤ Q i) ∨ ∃ j, F ≤ R j) ∧
      (∀ j, v j ≤ R j ∧ (∀ i, ¬ v j ≤ Q i) ∧ ∀ k, v j ≤ R k → k = j) :=
  ⟨Example.cube, Example.square, Example.squareVertex, Example.dim_cube, Example.dim_square,
    Example.dim_squareVertex, fun i j h => Example.not_le.1 i j h.le,
    fun i j h => Example.not_le.2.2.2 i j h.le, fun F _ => Example.exists_le_cube_or_square F,
    Example.squareVertex_le⟩

end CombinatorialAlgebraicTopology
