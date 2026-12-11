module

public import TopComb.Unknot.Transport
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

@[expose] public section

/-!
# Zeeman's Lemma 23: the induction over the stages

Zeeman, *Seminar on combinatorial topology*, Ch. IV, Lemma 23.

Lemma 23 collapses the ball `X ⊆ F × ℝ` sunnily to a point in `m` stages. Before stage `i`, the
current polyhedron is `g |C|`, where:
* `C = v * K` is a geometric cone on a pure complex `K` whose top simplices have `c = m - i + 1`
  vertices (`TopComb.IsConeComplex`);
* `g` is a PL embedding of `|C|` (affine on the simplices of a subdivision of `C`);
* the double points of `g |C|`, pulled back to `|C|`, are covered by finitely many affine
  subspaces of dimension `≤ c - 2` missing the apex (`TopComb.LCover`). This is Zeeman's
  conditions (1) and (2): `v ∉ L`, generators meet `L` finitely, `dim L ≤ n - 1`.

One stage (`TopComb.Lemma23StageStmt`) produces a sunny chain to the next such configuration, with
`c` lowered by one: the simplicial cone `v * K′` with `L ⊆ C₀`, the hanging blisters,
`C ↘ C₀ ∪ Z` by CYL, and the blisters onto their tops in Sublemma order, all transported through
`g` (`TopComb.Unknot.Lemma23Stage`). At `c = 0` the cone is the apex, a point.

## Main results

* `TopComb.exists_sunnyChain_point`: given the stage statement, the configuration collapses
  sunnily to a point (**Lemma 23**).
* `TopComb.collapses_column_of_coneEmbedding`: **Lemmas 23 and 20 together**: the column
  `conv e × [lo, top]` collapses onto `g |C|`.

The stage statement is an interface, proved in `TopComb.Unknot.Lemma23Stage` from the blisters.
-/

noncomputable section

open Set Geometry

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

open Classical in
/-- **`C` is the cone `v * K` on a pure complex whose top simplices have `c` vertices.** Every face
lies in a top simplex `insert v d` with `#d = c`, `v ∉ d`, and the cone on every face avoiding `v`
is a face. For `c = 0` the cone is the point `{v}`. -/
structure IsConeComplex (C : SimplicialComplex ℝ E) (v : E) (c : ℕ) : Prop where
  finite : C.faces.Finite
  apex : {v} ∈ C.faces
  cone : ∀ s ∈ C.faces, v ∉ s → insert v s ∈ C.faces
  pure : ∀ s ∈ C.faces, ∃ d : Finset E, v ∉ d ∧ d.card = c ∧ insert v d ∈ C.faces ∧
    s ⊆ insert v d

/-- The cone on the empty complex is the apex. -/
theorem IsConeComplex.space_eq_singleton {C : SimplicialComplex ℝ E} {v : E}
    (h : IsConeComplex C v 0) : C.space = {v} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨d, -, hd, -, hsd⟩ := h.pure s hs
    rw [Finset.card_eq_zero.1 hd, insert_empty_eq] at hsd
    have : (s : Set E) ⊆ {v} := by exact_mod_cast hsd
    exact (convexHull_mono this).trans (by simp) hxs
  · intro hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact SimplicialComplex.mem_space_iff.2 ⟨{x}, h.apex, by simp⟩

/-- **The double-point cover** (Zeeman's conditions (1), (2)): the points of `|C|` mapped by `g`
to the closure of the double points of `g |C|` lie in finitely many affine subspaces of
dimension `≤ c - 2`, none containing the apex. For `c ≤ 1` there are no such points. -/
def LCover (g : E → F × ℝ) (C : SimplicialComplex ℝ E) (v : E) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (A : Fin n → AffineSubspace ℝ E),
    (∀ k, Module.finrank ℝ (A k).direction + 2 ≤ c) ∧ (∀ k, v ∉ A k) ∧
      {x ∈ C.space | g x ∈ closure (doublePts (g '' C.space))} ⊆ ⋃ k, (A k : Set E)

/-- **A stage configuration** over `Q`: a cone with top simplices of `c + 1` vertices, embedded
in `F × ℝ` by a PL map, with finite vertical fibres, projecting into `Q`, with its double points
covered as in `LCover`. -/
structure ConeEmbedding (Q : Set F) (C : SimplicialComplex ℝ E) (v : E) (c : ℕ)
    (g : E → F × ℝ) : Prop where
  cone : IsConeComplex C v c
  pl : ∃ J : SimplicialComplex ℝ E, J.IsSubdivision C ∧ J.faces.Finite ∧ IsPLEmbedding J g
  fibres : ∀ y : F, {q ∈ g '' C.space | q.1 = y}.Finite
  proj : ∀ q ∈ g '' C.space, q.1 ∈ Q
  lcover : LCover g C v c

/-- **One stage of Zeeman's Lemma 23** (interface). A stage configuration with top simplices of
`c + 1` vertices has a sunny chain to a stage configuration with top simplices of `c` vertices. -/
def Lemma23StageStmt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : Set F) : Prop :=
  ∀ (c : ℕ) (C : SimplicialComplex ℝ E) (v : E) (g : E → F × ℝ), ConeEmbedding Q C v (c + 1) g →
    ∃ (C' : SimplicialComplex ℝ E) (v' : E) (g' : E → F × ℝ), ConeEmbedding Q C' v' c g' ∧
      SunnyChain Q (g '' C.space) (g' '' C'.space)

/-- The image of a stage configuration is a finite union of non-vertical simplices. -/
theorem ConeEmbedding.isNonverticalPoly [FiniteDimensional ℝ E] {Q : Set F}
    {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} {g : E → F × ℝ} (h : ConeEmbedding Q C v c g) :
    IsNonverticalPoly Q (g '' C.space) := by
  classical
  obtain ⟨J, hJC, hJfin, hg⟩ := h.pl
  have := isNonverticalPoly_image hg hJfin (by rw [hJC.space_eq]; exact h.fibres)
    (by rw [hJC.space_eq]; exact h.proj) (P := J.toPreAbstractSimplicialComplex) le_rfl
  rwa [← space_subComplex J _ le_rfl, show subComplex J J.toPreAbstractSimplicialComplex le_rfl = J
    from rfl, hJC.space_eq] at this

/-- **Zeeman's Lemma 23** (from the stage statement): a stage configuration collapses sunnily to
a point. -/
theorem exists_sunnyChain_point {Q : Set F} (hstage : Lemma23StageStmt E Q) :
    ∀ (c : ℕ) (C : SimplicialComplex ℝ E) (v : E) (g : E → F × ℝ), ConeEmbedding Q C v c g →
      ∃ pt : F × ℝ, SunnyChain Q (g '' C.space) {pt} := by
  intro c
  induction c with
  | zero =>
    intro C v g h
    exact ⟨g v, by rw [h.cone.space_eq_singleton, image_singleton]; exact Relation.ReflTransGen.refl⟩
  | succ c ih =>
    intro C v g h
    obtain ⟨C', v', g', h', hchain⟩ := hstage c C v g h
    obtain ⟨pt, hpt⟩ := ih C' v' g' h'
    exact ⟨pt, hchain.trans hpt⟩

/-- **Lemmas 23 and 20** (column form, from the stage statement). Let `Q = conv e` be a simplex.
If `X = g |C|` is a stage configuration over `Q` lying strictly above `lo` and at most at `top`,
then the column `Q × [lo, top]` collapses onto `X`. -/
theorem collapses_column_of_coneEmbedding [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {n : ℕ} {e : Fin (n + 1) → F} (he : AffineIndependent ℝ e)
    (hstage : Lemma23StageStmt E (convexHull ℝ (range e))) {lo top : ℝ}
    {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} {g : E → F × ℝ}
    (h : ConeEmbedding (convexHull ℝ (range e)) C v c g)
    (hlo : ∀ q ∈ g '' C.space, lo < q.2) (htop : ∀ q ∈ g '' C.space, q.2 ≤ top) :
    Collapses {q | q.1 ∈ convexHull ℝ (range e) ∧ lo ≤ q.2 ∧ q.2 ≤ top} (g '' C.space) := by
  obtain ⟨pt, hpt⟩ := exists_sunnyChain_point hstage c C v g h
  exact collapses_column_of_sunnyChain he hlo htop h.isNonverticalPoly hpt

end TopComb
