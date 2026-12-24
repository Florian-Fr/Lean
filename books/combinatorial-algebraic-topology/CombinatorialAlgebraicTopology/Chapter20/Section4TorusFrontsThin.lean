module

public import CombinatorialAlgebraicTopology.Chapter20.Section4TorusFronts
public import TopComb.HomPlus.TorusFrontCohomology
public import TopComb.HomPlus.TorusFrontGrinding

/-!
# Chapter 20, Section 4: grinding and thin torus fronts

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 20.4.3–20.4.5, pp. 362–366.

The coordinates are those of the file `Section4TorusFronts`: there are `m` northbound and `n`
eastbound edges, and the line `L` passes through `(0, 0)` and `(n, m)`. The condition `n > m (g -
1)` is written as `m * g < m + n`.

The space of a cubical complex of flips is the polyhedron of the order complex of its cells, that
is, of its barycentric subdivision. Collapses of cubical complexes remove all cells between `τ` and
`σ` for a pair `τ < σ` such that all cells above `τ` lie in `σ` (`CellCollapsesTo`).
-/

@[expose] public section

open Finset CategoryTheory
open TopComb TopComb.TorusFront TopComb.Nerve
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

variable {m n g : ℕ} [NeZero (m + n)] {S : Finset (ZMod (m + n))}

/-- The space of the cubical complex given by a set `C` of flips: the polyhedron of the barycentric
subdivision. -/
abbrev FlipSpace (C : Set (Flip m n)) : Type :=
  Poly (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex C)

/-! ### Millstones, width and extreme corners -/

/-- The millstones (p. 363): the lines `M_nw(T)` and `M_se(T)` are parallel to the line `L` and
tangential to the front: all vertices lie on or between them, and each of them contains a vertex. -/
theorem millstones (hS : #S = m) :
    nwMillstone S = levelLine m n (top m n (height S)) ∧
      seMillstone S = levelLine m n (bot m n (height S)) ∧
      (∀ i, ∃ c : ℝ, vertexPoint (height S) i ∈ levelLine m n c ∧ bot m n (height S) ≤ c ∧
        c ≤ top m n (height S)) ∧
      (∃ i, vertexPoint (height S) i ∈ nwMillstone S) ∧
      ∃ i, vertexPoint (height S) i ∈ seMillstone S :=
  ⟨rfl, rfl, millstones_tangential hS⟩

/-- The width of a torus front (p. 363) is the distance between the millstones, measured along the
line `x = -y`. -/
theorem width_eq_dist {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ nwMillstone S)
    (hq : q ∈ seMillstone S) (hp' : p 0 = -p 1) (hq' : q 0 = -q 1) : dist p q = frontWidth S :=
  dist_millstones hp hq hp' hq'

/-- The smallest width (p. 363): the width is at least `√2 / 2`, and the minimum is achieved only
for `m = n`, by the fronts in which northbound and eastbound edges alternate at every step. -/
theorem smallest_width (hS : #S = m) (hm : 0 < m) (hn : 0 < n) : √2 / 2 ≤ frontWidth S ∧
    (frontWidth S = √2 / 2 ↔ m = n ∧ ∀ i, i ∈ S ↔ i + 1 ∉ S) :=
  ⟨sqrt_two_div_two_le_frontWidth hS hm hn, frontWidth_eq_sqrt_two_div_two_iff hS hm hn⟩

/-- Extreme corners (p. 363): these are the vertices on the millstones, and they are always sharp
corners. -/
theorem extreme_corners (hS : #S = m) (hm : 0 < m) (hn : 0 < n) :
    (∀ i : ℤ, (i : ZMod (m + n)) ∈ nwExtreme S ↔ level m n (height S) i = top m n (height S)) ∧
      (∀ i : ℤ, (i : ZMod (m + n)) ∈ seExtreme S ↔
        level m n (height S) i = bot m n (height S)) ∧
      (∀ z ∈ nwExtreme S, IsNW S z) ∧ ∀ z ∈ seExtreme S, IsSE S z :=
  ⟨(isHeight_height S).mem_nwExtreme hS, (isHeight_height S).mem_seExtreme hS,
    fun _ => isNW_of_mem_nwExtreme hm hn hS, fun _ => isSE_of_mem_seExtreme hm hn hS⟩

/-- Flips of extreme corners (p. 363): the new sharp corner is extreme, on the opposite side, if and
only if the width is at most `√2`. The first part is the flip of a northwestern extreme corner. In
the second part the corner `z` is a southeastern extreme corner of `flipAt S {z}`, and the front
after its flip is `S`. -/
theorem extreme_corner_flip (hS : #S = m) (hm : 0 < m) (hn : 0 < n) {z : ZMod (m + n)} :
    (z ∈ nwExtreme S → (z ∈ seExtreme (flipAt S {z}) ↔ frontWidth S ≤ √2)) ∧
      (IsNW S z → z ∈ seExtreme (flipAt S {z}) →
        (z ∈ nwExtreme S ↔ frontWidth (flipAt S {z}) ≤ √2)) :=
  ⟨mem_seExtreme_flipAt_iff hm hn hS, mem_nwExtreme_iff_flipAt hS⟩

/-- The flips of the extreme corners on one side are mutually noninterfering (p. 363); for fronts of
width greater than `√2` the flips of extreme corners on different sides do not interfere either. -/
theorem extreme_corners_noninterfering (hS : #S = m) (hm : 0 < m) (hn : 0 < n) :
    (∀ z ∈ nwExtreme S, z + 1 ∉ nwExtreme S) ∧ (∀ z ∈ seExtreme S, z + 1 ∉ seExtreme S) ∧
      (√2 < frontWidth S → (∀ z ∈ nwExtreme S, z + 1 ∉ seExtreme S) ∧
        ∀ z ∈ seExtreme S, z + 1 ∉ nwExtreme S) :=
  ⟨fun _ => add_one_notMem_nwExtreme hm hn hS, fun _ => add_one_notMem_seExtreme hm hn hS,
    fun hw => ⟨fun _ h h' => (not_adjacent_extreme hS hw).1 ⟨h, h'⟩,
      fun _ h h' => (not_adjacent_extreme hS hw).2 ⟨h, h'⟩⟩⟩

/-- An example for the statement on extreme corners on different sides (pp. 363–364): for `m = 2`
and `n = 1` there is a front of width `2 √2 / 3 > √2 / 2` with neighbouring extreme corners on
different sides. -/
theorem extreme_corners_adjacent : ∃ S : Finset (ZMod (2 + 1)), #S = 2 ∧
    frontWidth (m := 2) (n := 1) S = 2 * √2 / 3 ∧ √2 / 2 < frontWidth (m := 2) (n := 1) S ∧
      ∃ z, z ∈ nwExtreme (m := 2) (n := 1) S ∧ z + 1 ∈ seExtreme (m := 2) (n := 1) S :=
  exists_adjacent_extreme

/-- Flips of extreme corners of a front of width greater than `√2` (p. 364). The elementary flips of
the northwestern extreme corners in `K` and of the southeastern extreme corners in `J` do not
increase the width. If `K` or `J` consists of all extreme corners on the respective side, the width
decreases. If all horizontal legs have length at least `g` and `n > m (g - 1)`, then all horizontal
legs of the new front have length at least `g`. The new front is given by its height function. -/
theorem grinding_step (hS : #S = m) (hm : 0 < m) (hn : 0 < n) (hw : √2 < frontWidth S)
    {K J : Finset (ZMod (m + n))} (hK : K ⊆ nwExtreme S) (hJ : J ⊆ seExtreme S) :
    ∃ S' : Finset (ZMod (m + n)), #S' = m ∧
      IsHeight S' (fun i => height S i + ((if (i : ZMod (m + n)) ∈ J then 1 else 0) -
        if (i : ZMod (m + n)) ∈ K then 1 else 0)) ∧
      frontWidth S' ≤ frontWidth S ∧
      (K = nwExtreme S ∨ J = seExtreme S → frontWidth S' < frontWidth S) ∧
      (m * g < m + n → HasLegs g S → HasLegs g S') :=
  exists_flip_extreme hm hn hS hw (isHeight_height S) hK hJ

/-! ### Thin fronts -/

/-- **Definition 20.18** (p. 364): a torus front `T` is thin if `w(T) ≤ √2`, and very thin if
`w(T) < √2`. -/
theorem definition_20_18 (S : Finset (ZMod (m + n))) :
    (IsThinFront S ↔ frontWidth S ≤ √2) ∧ (IsVeryThin S ↔ frontWidth S < √2) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The extension of the width to flips (p. 365): the width of a flip is the maximum of the widths
of its members, and a flip is thin if its width is at most `√2`. The width is monotone. -/
theorem definition_20_18_flips (F : Flip m n) :
    (∀ S ∈ F.members, frontWidth S ≤ F.width) ∧ (∃ S ∈ F.members, frontWidth S = F.width) ∧
      (F.IsThin ↔ F.width ≤ √2) ∧ ∀ G : Flip m n, F ≤ G → F.width ≤ G.width := by
  refine ⟨fun S hS => le_sup' _ hS, ?_, Iff.rfl, fun G h => Flip.width_mono h⟩
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup' F.members_nonempty (frontWidth (m := m) (n := n))
  exact ⟨S, hS, h.symm⟩

/-- The text on p. 364: for `n > m (g - 1)` each horizontal leg of a thin front has length at least
`g`. -/
theorem thin_front_legs (hS : #S = m) (hg : m * g < m + n) (h : IsThinFront S) : HasLegs g S :=
  hasLegs_of_isThinFront hS hg h

/-- The very thin fronts (pp. 364–365): there are exactly `(m + n) / gcd(m, n)` of them, and their
width depends only on `m` and `n`. It is `√2 (m + n - gcd(m, n)) / (m + n)`. -/
theorem very_thin_fronts (hm : 0 < m) (hn : 0 < n) :
    {S : Finset (ZMod (m + n)) | #S = m ∧ IsVeryThin S}.ncard = (m + n) / m.gcd n ∧
      ∀ S : Finset (ZMod (m + n)), #S = m → IsVeryThin S →
        frontWidth S = √2 * (((m + n : ℕ) - m.gcd n : ℤ) / (m + n : ℕ)) :=
  ⟨ncard_isVeryThin hm hn, fun _ => frontWidth_of_isVeryThin hm hn⟩

/-! ### The collapse onto the thin flips -/

/-- The subcomplex `Thin_{m,n,g}` of `TF_{m,n,g}` (p. 365): all thin flips. -/
theorem thin_subcomplex :
    thinComplex m n g = {F | F ∈ definition_20_16 m n g ∧ F.IsThin} ∧
      IsLowerSet (thinComplex m n g) :=
  ⟨rfl, isLowerSet_thinComplex⟩

/-- **Theorem 20.19** (p. 365): for all `m, n ≥ 1` and all `g` there is a sequence of collapses
leading from the cubical complex `TF_{m,n,g}` to its subcomplex consisting of all thin flips. -/
theorem theorem_20_19 (hm : 0 < m) (hn : 0 < n) (g : ℕ) :
    CellCollapsesTo (definition_20_16 m n g) (thinComplex m n g) :=
  cellCollapsesTo_thinComplex hm hn g

/-- **Theorem 20.19** (p. 365), spaces: the barycentric subdivision of `TF_{m,n,g}` collapses to
that of the subcomplex of the thin flips, and the inclusion is a homotopy equivalence. -/
theorem theorem_20_19_homotopyEquiv (hm : 0 < m) (hn : 0 < n) (g : ℕ) :
    ∃ (h : CollapsesTo
        (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex (definition_20_16 m n g))
        (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex (thinComplex m n g)))
      (e : FlipSpace (thinComplex m n g) ≃ₕ FlipSpace (definition_20_16 m n g)),
      e.toFun = polyInclusion h.le :=
  ⟨collapsesTo_thinComplex hm hn g, exists_homotopyEquiv_thinComplex hm hn g⟩

/-! ### The garland -/

/-- **Proposition 20.20** (p. 366): for `n > m (g - 1)` the complex `Thin_{m,n,g}` consists of
`(m + n) / gcd(m, n)` cubes `Q i` of dimension `gcd(m, n)`, numbered by the residue classes modulo
`(m + n) / gcd(m, n)`, which are connected by their diagonally opposite end vertices to form one
cycle: `v i` and `v (i + 1)` are the vertices of `Q i` with all corners in the southeastern and in
the northwestern position, and a common face of two different cubes `Q i` and `Q j` is an end
vertex, where `j = i + 1` or `i = j + 1`. The number of the cubes is at least `2`. -/
theorem proposition_20_20 (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    2 ≤ (m + n) / m.gcd n ∧ ∃ Q v : ZMod ((m + n) / m.gcd n) → Flip m n,
      Function.Injective Q ∧ Function.Injective v ∧
      (∀ F, F ∈ thinComplex m n g ↔ ∃ i, F ≤ Q i) ∧
      (∀ i, (Q i).dim = m.gcd n) ∧ (∀ i, (v i).dim = 0) ∧
      (∀ i, (v i).north = flipAt (Q i).north (Q i).corners ∧ (v (i + 1)).north = (Q i).north) ∧
      (∀ i, v i ≤ Q i ∧ v (i + 1) ≤ Q i) ∧
      ∀ i j F, i ≠ j → F ≤ Q i → F ≤ Q j →
        (F = v (i + 1) ∧ j = i + 1) ∨ (F = v i ∧ i = j + 1) :=
  ⟨two_le_div hm hn, exists_garland hm hn hg⟩

/-- The proof of **Proposition 20.20** (p. 366): the number of the maximal cells, and each maximal
cell contains exactly two torus fronts of width less than `√2`, in which all corners are in the
southeastern or all corners are in the northwestern position. -/
theorem proposition_20_20_maximal (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    {F | Maximal (· ∈ thinComplex m n g) F}.ncard = (m + n) / m.gcd n ∧
      ∀ F, Maximal (· ∈ thinComplex m n g) F → ∀ S ∈ F.members,
        IsVeryThin S ↔ S = flipAt F.north F.corners ∨ S = F.north := by
  refine ⟨ncard_maximal_thinComplex hm hn hg, fun F hF S hS => ?_⟩
  obtain ⟨k, hk⟩ := (mem_thinComplex_iff hm hn hg).1 hF.1
  obtain rfl := hF.eq_of_le ((mem_thinComplex_iff hm hn hg).2 ⟨k, le_rfl⟩) hk
  exact isVeryThin_iff_of_mem_members hS

/-- **Proposition 20.20** (p. 366), the homotopy type: for `n > m (g - 1)` the space of
`Thin_{m,n,g}` is homotopy equivalent to the circle, and so is the space of `TF_{m,n,g}`. -/
theorem proposition_20_20_circle (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    Nonempty (FlipSpace (thinComplex m n g) ≃ₕ Circle) ∧
      Nonempty (FlipSpace (definition_20_16 m n g) ≃ₕ Circle) :=
  ⟨nonempty_homotopyEquiv_thinComplex hm hn hg, nonempty_homotopyEquiv_frontComplex hm hn hg⟩

/-- The remark after **Proposition 20.20** (p. 366): for `n > m (g - 1)` the complex `TF_{m,n,g}`
can be collapsed onto a cycle. The collapse is a collapse of barycentric subdivisions, and the cycle
is the image of the cycle graph on `2 (m + n) / gcd(m, n)` vertices, which are the cubes of the
garland and their end vertices in alternating order. -/
theorem collapse_onto_cycle (hm : 0 < m) (hn : 0 < n) (hg : m * g < m + n) :
    ∃ f : Fin (2 * ((m + n) / m.gcd n)) → Flip m n, Function.Injective f ∧
      CollapsesTo
        (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex (definition_20_16 m n g))
        ((Circular.nervePre (2 * ((m + n) / m.gcd n)) 1).map f) := by
  refine ⟨fun i => garlandCell hm hn i.val, fun i j h => ?_, ?_⟩
  · rw [garlandCell_eq_iff, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h
    exact Fin.ext h
  · rw [map_nervePre_eq_fullSub_garlandSet]
    exact frontComplex_collapsesTo_garlandSet hm hn hg

/-! ### The cohomology -/

/-- Subsection 20.4.5 (p. 366), with coefficients in any module `M` over a commutative ring: for
`n > m (g - 1)` the cohomology of `Thin_{m,n,g}` and of `TF_{m,n,g}` is `M` in the degrees `0` and
`1`, and `0` in the other degrees. The book uses `M = ℤ₂`. -/
theorem cohomology_thin {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hm : 0 < m) (hn : 0 < n)
    (hg : m * g < m + n) : ∀ C ∈ ({thinComplex m n g, definition_20_16 m n g} : Set _),
    Nonempty (Postnikov.H (FlipSpace C) M 0 ≃ₗ[R] M) ∧
      Nonempty (Postnikov.H (FlipSpace C) M 1 ≃ₗ[R] M) ∧
      ∀ q, 2 ≤ q → Limits.IsZero (Postnikov.H (FlipSpace C) M q) := by
  rintro C (rfl | rfl)
  exacts [cohomology_thinComplex M hm hn hg, cohomology_frontComplex M hm hn hg]

omit [NeZero (m + n)] in
/-- Subsection 20.4.5 (p. 366), for the complexes `Φ_{m,N,g}`: for `1 ≤ m`, `g ≥ 1`, `N ≥ 3` and
`N > m g` the space of `Φ_{m,N,g}` is homotopy equivalent to the circle. Its cohomology is `M` in
the degrees `0` and `1`, and `0` in the other degrees. The book uses `g = 3`. -/
theorem cohomology_selections {R : Type} [CommRing R] (M : ModuleCat.{0} R) {N : ℕ} (hN : 3 ≤ N)
    (hm : 0 < m) (hg : 1 ≤ g) (h : m * g < N) :
    let X := Realization (orderComplex (CircularCell m N g))
    Nonempty (X ≃ₕ Circle) ∧
      Nonempty (Postnikov.H X M 0 ≃ₗ[R] M) ∧ Nonempty (Postnikov.H X M 1 ≃ₗ[R] M) ∧
      ∀ q, 2 ≤ q → Limits.IsZero (Postnikov.H X M q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_mul_of_pos_right m hg).trans h.le)
  have hn : 0 < n := by
    have := Nat.le_mul_of_pos_right m hg
    omega
  exact ⟨nonempty_homotopyEquiv_circularCell hN hm hn hg h, cohomology_circularCell M hN hm hn hg h⟩

end CombinatorialAlgebraicTopology
