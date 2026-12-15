module

public import TopComb.Embedding.ProjectiveComplexes

@[expose] public section

/-!
# Combinatorial data for a map from the Kühnel–Banchoff complex to `ℂP²`

The nine vertices of `cp2Nine` fall into three blocks `{0,1,2}, {3,4,5}, {6,7,8}`, permuted
cyclically by the automorphism `v ↦ v + 3`. The vertices `0, 3, 6` are called special. This file
records the finite data of the map built in `TopComb.Embedding.KuehnelBanchoff.Map` and checks
by `decide` the finitely many facts about faces that its construction uses:

* the solid torus `Y₀₃` is the union of the points with `x₀ = x₃ ≥ x₆` whose support together
  with `{0, 3}` is a face, and of the points supported in one of the tetrahedra `tets`;
* the torus `C ⊆ Y₀₃` is the union of the fourteen triangles `tri i`, six of them through the
  barycentre of `{0, 3, 6}` (written with all three special vertices) and eight without special
  vertices;
* the integer vectors `la` and `lA` lift the first angle coordinate of the map on `Y₀₃`; the
  inequalities `sep_b2_b1int`, `sep_b1int` and `torus_certificate` separate the images of
  points with disjoint supports.
-/

namespace TopComb.Embedding.KuehnelBanchoff

open Finset

/-- The special vertices `0, 3, 6`, one in each block. -/
def specials : Finset (Fin 9) := {0, 3, 6}

/-- The support of `x ∘ (· + 3)`: the image of a vertex set under `v ↦ v - 3`. -/
def back (s : Finset (Fin 9)) : Finset (Fin 9) := s.map (Equiv.subRight (3 : Fin 9)).toEmbedding

/-- The three tetrahedra whose union is the second half of the solid torus `Y₀₃`. -/
def tets : Finset (Finset (Fin 9)) := {{1, 2, 7, 8}, {1, 4, 7, 8}, {2, 5, 7, 8}}

/-- A vertex set lies in one of the three tetrahedra `tets`. -/
def InTet (s : Finset (Fin 9)) : Prop := ∃ t ∈ tets, s ⊆ t

instance (s : Finset (Fin 9)) : Decidable (InTet s) :=
  inferInstanceAs (Decidable (∃ t ∈ tets, s ⊆ t))

/-- The support condition for a point of `Y₀₃`. -/
def InY (s : Finset (Fin 9)) : Prop := facetFace cp2NineFacets (s ∪ {0, 3}) ∨ InTet s

instance (s : Finset (Fin 9)) : Decidable (InY s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The fourteen triangles of the torus `C`. The first six are the triangles spanned by the
barycentre of `{0, 3, 6}` and an edge of the hexagon `link {0, 3, 6}`; they are listed with all
five vertices of their support. -/
def tri : Fin 14 → Finset (Fin 9) :=
  ![{0, 1, 3, 5, 6}, {0, 1, 3, 6, 8}, {0, 2, 3, 4, 6}, {0, 2, 3, 6, 7}, {0, 3, 4, 6, 8},
    {0, 3, 5, 6, 7}, {1, 4, 5}, {2, 4, 5}, {1, 2, 7}, {1, 2, 8}, {1, 4, 7}, {2, 5, 8},
    {4, 7, 8}, {5, 7, 8}]

/-- The index of `back (tri i)`. -/
def rotIdx : Fin 14 → Fin 14 := ![3, 5, 1, 4, 0, 2, 8, 9, 12, 13, 10, 11, 6, 7]

/-- A vertex set lies in one of the triangles of `C`. -/
def InTri (s : Finset (Fin 9)) : Prop := ∃ i, s ⊆ tri i

instance (s : Finset (Fin 9)) : Decidable (InTri s) :=
  inferInstanceAs (Decidable (∃ i, s ⊆ tri i))

/-- The lift of the angle on the part of `Y₀₃` with `x₀ = x₃`. -/
def la : Fin 9 → ℤ := ![0, 2, -2, 0, 1, -1, 0, -3, 3]

/-- The lift of the angle on the tetrahedra `tets`. -/
def lA : Fin 9 → ℤ := ![0, 2, 5, 0, 1, 6, 0, 4, 3]

/-- The lift used on the triangle `tri i`: `lA` on the triangles in the tetrahedra, `la` on the
others. -/
def lift (i : Fin 14) : Fin 9 → ℤ := if 8 ≤ i.val then lA else la

/-- The supports of points of the tetrahedra that are not in `C`. -/
def b1int : Finset (Finset (Fin 9)) :=
  {{1, 2, 7, 8}, {1, 4, 7, 8}, {1, 4, 8}, {1, 7, 8}, {2, 5, 7}, {2, 5, 7, 8}, {2, 7, 8}}

/-- The four directions of the separating functionals in `torus_certificate`. -/
def dirs : Finset (ℤ × ℤ) := {(-1, 0), (0, -1), (1, 1), (-1, -1)}

/-- The six vertices that are not special. -/
def plain : Finset (Fin 9) := {1, 2, 4, 5, 7, 8}

set_option maxRecDepth 100000 in
/-- The rotation `v ↦ v - 3` maps facets into faces. -/
theorem back_facet : ∀ f ∈ cp2NineFacets, facetFace cp2NineFacets (back f) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Points of the tetrahedra whose support spans a face with `{0, 3}` lie in one of the two
caps `{1, 4, 8}` and `{2, 5, 7}`. -/
theorem caps : ∀ t ∈ tets, ∀ s ∈ t.powerset, facetFace cp2NineFacets (s ∪ {0, 3}) →
    s ⊆ {1, 4, 8} ∨ s ⊆ {2, 5, 7} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The triangles of `C` lie in `Y₀₃`: the last six in the tetrahedra, the others span a face
with `{0, 3}`. -/
theorem tri_inY : ∀ i : Fin 14, (8 ≤ i.val → InTet (tri i)) ∧
    (i.val < 8 → facetFace cp2NineFacets (tri i ∪ {0, 3})) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `rotIdx` indexes the rotated triangles. -/
theorem tri_rotIdx : ∀ i : Fin 14, tri (rotIdx i) = back (tri i) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The first six triangles contain the special vertices, the last eight none. -/
theorem tri_specials : ∀ i : Fin 14, (i.val < 6 → specials ⊆ tri i) ∧
    (6 ≤ i.val → Disjoint (tri i) specials) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Two of the three rotated copies of `Y₀₃` meet, on points without special vertices, only
in `C`. -/
theorem overlap_plain : ∀ s ∈ plain.powerset, InY s → InY (back s) → InTri s := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every face without special vertices lies in one of the three rotated copies of `Y₀₃`. -/
theorem cover_plain : ∀ s ∈ plain.powerset, facetFace cp2NineFacets s →
    InY s ∨ InY (back s) ∨ InY (back (back s)) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- A face containing the three special vertices lies in one of the first six triangles. -/
theorem specials_face : ∀ s ∈ plain.powerset, facetFace cp2NineFacets (s ∪ specials) →
    ∃ i : Fin 14, i.val < 6 ∧ s ∪ specials ⊆ tri i := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- A point of `Y₀₃` without special vertices whose support spans a face with `6` lies in `C`. -/
theorem six_plain : ∀ s ∈ plain.powerset, InY s → facetFace cp2NineFacets (s ∪ {6}) →
    InTri s := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The supports of the points of `Y₀₃` without special vertices outside `C`. -/
theorem b1int_of_plain : ∀ s ∈ plain.powerset, s.Nonempty → InY s → ¬ InTri s → s ∈ b1int := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The supports in `b1int` lie in the tetrahedra. -/
theorem b1int_inTet : ∀ t ∈ b1int, InTet t := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The two lifts differ by a multiple of `7` on the caps. -/
theorem caps_lift : (∀ v ∈ ({1, 4, 8} : Finset (Fin 9)), lA v = la v) ∧
    (∀ v ∈ ({2, 5, 7} : Finset (Fin 9)), lA v = la v + 7) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The cocycle condition: on each triangle of `C`, the sum of the three rotated lifts is a
constant multiple of `7`. -/
theorem cocycle : ∀ i : Fin 14, ∃ m ∈ Icc (-3 : ℤ) 3, ∀ v ∈ tri i,
    lift i v + lift (rotIdx i) (v - 3) + lift (rotIdx (rotIdx i)) (v - 6) = 7 * m := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Separation of the angles of a point with `x₀ > 0` and a point of `b1int`. -/
theorem sep_b2_b1int : ∀ t ∈ b1int, ∀ f ∈ cp2NineFacets, {0, 3} ⊆ f →
    ∃ m ∈ Icc (-2 : ℤ) 1, ∀ v ∈ f \ t, ∀ w ∈ t, 7 * m < la v - lA w ∧ la v - lA w < 7 * m + 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Separation of the angles of two points of `b1int` with disjoint supports. -/
theorem sep_b1int : ∀ t ∈ b1int, ∀ t' ∈ b1int, Disjoint t t' →
    ∃ m ∈ Icc (-1 : ℤ) 0, ∀ v ∈ t, ∀ w ∈ t', 7 * m < lA v - lA w ∧ lA v - lA w < 7 * m + 7 := by
  decide +kernel

/-! ### The certificate for the torus

The separation of points of `C` is checked by a Boolean function on lists, evaluated by the
kernel, and then read back as a statement about finite sets (`torus_certificate`). -/

/-- The triangles of `C` as lists. -/
def triL : Fin 14 → List (Fin 9) :=
  ![[0, 1, 3, 5, 6], [0, 1, 3, 6, 8], [0, 2, 3, 4, 6], [0, 2, 3, 6, 7], [0, 3, 4, 6, 8],
    [0, 3, 5, 6, 7], [1, 4, 5], [2, 4, 5], [1, 2, 7], [1, 2, 8], [1, 4, 7], [2, 5, 8],
    [4, 7, 8], [5, 7, 8]]

theorem mem_triL : ∀ i : Fin 14, ∀ v : Fin 9, v ∈ triL i ↔ v ∈ tri i := by
  decide +kernel

/-- The two differences of lifts at a pair of vertices, shifted by `7 p`. -/
def diffs (i j : Fin 14) (p₁ p₂ : ℤ) (v w : Fin 9) : ℤ × ℤ :=
  (lift i v - lift j w - 7 * p₁, lift (rotIdx i) (v - 3) - lift (rotIdx j) (w - 3) - 7 * p₂)

/-- The certificate condition for one pair of vertex lists. -/
def certOK (i j : Fin 14) (S T : List (Fin 9)) (p₁ p₂ : ℤ) (l : ℤ × ℤ) : Bool :=
  S.all fun v => T.all fun w =>
    decide (|(diffs i j p₁ p₂ v w).1| ≤ 6) && decide (|(diffs i j p₁ p₂ v w).2| ≤ 6) &&
      decide (l.1 * (diffs i j p₁ p₂ v w).1 + l.2 * (diffs i j p₁ p₂ v w).2 < 0)

/-- Search for a certificate. -/
def certSearch (i j : Fin 14) (S T : List (Fin 9)) : Bool :=
  [-1, 0, 1].any fun p₁ => [-1, 0, 1].any fun p₂ =>
    [(-1, 0), (0, -1), (1, 1), (-1, -1)].any fun l => certOK i j S T p₁ p₂ l

/-- The special vertices as a list. -/
def specialsL : List (Fin 9) := [0, 3, 6]

/-- The common vertices of two triangles. -/
def interL (i j : Fin 14) : List (Fin 9) := (triL i).filter (· ∈ triL j)

/-- A part `J` of the common vertices that contains all of their special vertices if it
contains one. -/
def specialClosed (I J : List (Fin 9)) : Bool :=
  !(J.any (· ∈ specialsL)) || I.all fun v => !(v ∈ specialsL) || v ∈ J

/-- The check for one pair of triangles. -/
def torusCheckPair (i j : Fin 14) : Bool :=
  (interL i j).sublists.all fun J => !(specialClosed (interL i j) J) ||
    certSearch i j ((triL i).filter fun v => !(v ∈ triL j && !(v ∈ J)))
      ((triL j).filter fun w => !(w ∈ J))

/-- The check for all pairs of triangles. -/
def torusCheck : Bool :=
  (List.finRange 14).all fun i => (List.finRange 14).all fun j => torusCheckPair i j

set_option maxRecDepth 100000 in
theorem torusCheck_eq_true : torusCheck = true := by
  decide +kernel

/-- Separation on the torus `C`. For points `x` on `tri i` and `y` on `tri j` with disjoint
supports, let `J` be the support of `x` in `tri j`. Over pairs of vertices of
`tri i \ (tri j \ J)` and `tri j \ J`, the differences of the two angle lifts lie within `6` of
`(7 p₁, 7 p₂)`, and the functional `l` is negative on them after subtracting `(7 p₁, 7 p₂)`. -/
theorem torus_certificate (i j : Fin 14) (J : Finset (Fin 9)) (hJ : J ⊆ tri i ∩ tri j)
    (hsp : (J ∩ specials).Nonempty → tri i ∩ tri j ∩ specials ⊆ J) :
    ∃ p₁ p₂ : ℤ, ∃ l : ℤ × ℤ, ∀ v ∈ tri i \ (tri j \ J), ∀ w ∈ tri j \ J,
      |(diffs i j p₁ p₂ v w).1| ≤ 6 ∧ |(diffs i j p₁ p₂ v w).2| ≤ 6 ∧
      l.1 * (diffs i j p₁ p₂ v w).1 + l.2 * (diffs i j p₁ p₂ v w).2 < 0 := by
  have hpair : torusCheckPair i j = true := by
    have h := torusCheck_eq_true
    simp only [torusCheck, List.all_eq_true, List.mem_finRange, true_implies] at h
    exact h i j
  set J' := (interL i j).filter (· ∈ J) with hJ'def
  have hmemJ' : ∀ v, v ∈ J' ↔ v ∈ J := by
    intro v
    simp only [hJ'def, List.mem_filter, interL, mem_triL, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hv
      have := hJ hv
      rw [Finset.mem_inter] at this
      exact ⟨⟨this.1, this.2⟩, hv⟩
  have hsub : J' ∈ (interL i j).sublists := List.mem_sublists.2 List.filter_sublist
  have hc := (List.all_eq_true.1 hpair) J' hsub
  have hsc : specialClosed (interL i j) J' = true := by
    simp only [specialClosed, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false,
      List.all_eq_true, decide_eq_true_eq]
    by_cases hne : (J ∩ specials).Nonempty
    · right
      intro v hv
      have hv' : v ∈ tri i ∧ v ∈ tri j := by
        simpa [interL, List.mem_filter, mem_triL] using hv
      by_cases hs : v ∈ specialsL
      · right
        rw [hmemJ']
        exact hsp hne (Finset.mem_inter.2 ⟨Finset.mem_inter.2 hv', by
          simpa [specialsL, specials] using hs⟩)
      · simp [hs]
    · left
      intro v hv hs
      exact hne ⟨v, Finset.mem_inter.2 ⟨(hmemJ' v).1 hv, by simpa [specialsL, specials] using hs⟩⟩
  rw [hsc, Bool.not_true, Bool.false_or] at hc
  simp only [certSearch, List.any_eq_true] at hc
  obtain ⟨p₁, -, p₂, -, l, -, hok⟩ := hc
  refine ⟨p₁, p₂, l, fun v hv w hw => ?_⟩
  simp only [certOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  refine and_assoc.1 (hok v ?_ w ?_)
  · simp only [List.mem_filter, mem_triL, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq, hmemJ']
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hv
    refine ⟨hv.1, ?_⟩
    by_cases hj : v ∈ tri j
    · exact Or.inr (by_contra fun h => hv.2 ⟨hj, h⟩)
    · exact Or.inl hj
  · simp only [List.mem_filter, mem_triL, Bool.not_eq_true', decide_eq_false_iff_not, hmemJ']
    rw [Finset.mem_sdiff] at hw
    exact hw

end TopComb.Embedding.KuehnelBanchoff
