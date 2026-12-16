module

public import TopComb.Convex.Unfolding
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Face walks and walk unfoldings (Definitions 2.5, 2.6, Lemma 2.2)

A convex polyhedron is the convex hull of finitely many points of `ℝ³` (PaperLib's
`Convex.IsPolytope`). Its (polygonal) faces are its exposed subsets (`Convex.IsFace`) of affine
dimension 2 (`Convex.affineDim`), its edges the exposed subsets of affine dimension 1. Two faces
are adjacent if they are different and share an edge; a face walk is a sequence of faces in which
consecutive faces are adjacent, a face path a face walk without repeated faces
(Definition 2.5).

A walk unfolding of a face walk `F 0, …, F n` (Definition 2.6) consists of an isometric
embedding `f i : F i → ℝ²` for each term of the walk such that, for consecutive terms, `f i` and
`f (i + 1)` glue to a homeomorphism of `F i ∪ F (i + 1)` onto its image
(`TopComb.HingeEmbedding`). Lemma 2.2: an isometric embedding of one term extends to exactly one
walk unfolding (`lemma_2_2`). The step from one face to the next is
`TopComb.existsUnique_hingeEmbedding`.
-/

open Module Set TopComb

namespace GeodesicComplexity

/-- A (polygonal) **face** of a convex polyhedron `X` (`Convex.IsPolytope X`): an exposed subset
of `X` whose affine span is a plane. -/
def IsPolygonFace (X F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Convex.IsFace X F ∧ Convex.affineDim F = 2

/-- An **edge** of `X`: an exposed subset of `X` whose affine span is a line. -/
def IsPolyhedronEdge (X e : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Convex.IsFace X e ∧ Convex.affineDim e = 1

/-- **Definition 2.5.** Two faces are joined in the graph of faces of `X` if they are different
and share an edge. -/
def FacesAdjacent (X F F' : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  F ≠ F' ∧ ∃ e, IsPolyhedronEdge X e ∧ e ⊆ F ∩ F'

/-- **Definition 2.5.** A **face walk** `F 0, …, F n` of `X`: a walk in the graph of faces. -/
def IsFaceWalk (X : Set (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (F : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ i, IsPolygonFace X (F i)) ∧ ∀ i j : Fin (n + 1), (j : ℕ) = i + 1 → FacesAdjacent X (F i) (F j)

/-- **Definition 2.5.** A **face path**: a face walk without repeated faces. -/
def IsFacePath (X : Set (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (F : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsFaceWalk X F ∧ Function.Injective F

/-- **Definition 2.6.** A **walk unfolding** of `F 0, …, F n`: an isometric embedding `f i` of
each term `F i` (into `ℝ²` for faces of a polyhedron) such that `f i` and `f (i + 1)` glue to a
homeomorphism of `F i ∪ F (i + 1)` onto its image. For a face path this is a path unfolding. -/
def IsWalkUnfolding {E P : Type*} [MetricSpace E] [MetricSpace P] {n : ℕ}
    (F : Fin (n + 1) → Set E) (f : ∀ i, F i → P) : Prop :=
  (∀ i, Isometry (f i)) ∧
    ∀ i j : Fin (n + 1), (j : ℕ) = i + 1 → HingeEmbedding (F i) (F j) (f i) (f j)

/-- The hypothesis of `existsUnique_walkUnfolding`: each term of the sequence can be unfolded
uniquely along each neighbouring term. -/
def UnfoldsUniquely {E P : Type*} [MetricSpace E] [MetricSpace P] {n : ℕ}
    (F : Fin (n + 1) → Set E) : Prop :=
  ∀ i j : Fin (n + 1), ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) → ∀ h : F i → P, Isometry h →
    ∃! h' : F j → P, Isometry h' ∧ HingeEmbedding (F i) (F j) h h'

section Abstract

variable {E P : Type*} [MetricSpace E] [MetricSpace P]

private theorem UnfoldsUniquely.castSucc {n : ℕ} {F : Fin (n + 2) → Set E}
    (hF : UnfoldsUniquely (P := P) F) : UnfoldsUniquely (P := P) fun j => F (Fin.castSucc j) :=
  fun i j hij h hh => hF i.castSucc j.castSucc (by simpa using hij) h hh

private theorem UnfoldsUniquely.succ {n : ℕ} {F : Fin (n + 2) → Set E}
    (hF : UnfoldsUniquely (P := P) F) : UnfoldsUniquely (P := P) fun j => F (Fin.succ j) :=
  fun i j hij h hh => hF i.succ j.succ (by simpa using hij) h hh

/-- Extending unique unfoldings at the end of a sequence. -/
private theorem existsUnique_walkUnfolding_castSucc {n : ℕ}
    (ih : ∀ F : Fin (n + 1) → Set E, UnfoldsUniquely (P := P) F → ∀ (i : Fin (n + 1))
      (g : F i → P), Isometry g → ∃! f : ∀ j, F j → P, IsWalkUnfolding F f ∧ f i = g)
    (F : Fin (n + 2) → Set E) (hF : UnfoldsUniquely (P := P) F) (i : Fin (n + 1))
    (g : F i.castSucc → P) (hg : Isometry g) :
    ∃! f : ∀ j, F j → P, IsWalkUnfolding F f ∧ f i.castSucc = g := by
  obtain ⟨f', ⟨hf'u, hf'i⟩, hf'uniq⟩ := ih (fun j : Fin (n + 1) => F j.castSucc) hF.castSucc i g hg
  have hlast : ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = ((Fin.last n).castSucc : Fin (n + 2)) + 1 :=
    by simp
  obtain ⟨hl, ⟨hlI, hlH⟩, hluniq⟩ :=
    hF (Fin.last n).castSucc (Fin.last (n + 1)) (Or.inl hlast) (f' (Fin.last n)) (hf'u.1 _)
  refine ⟨Fin.snoc (α := fun j => F j → P) f' hl, ⟨⟨fun j => ?_, fun j k hjk => ?_⟩, ?_⟩, ?_⟩
  · induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hlI
    | cast j => rw [Fin.snoc_castSucc]; exact hf'u.1 j
  · induction k using Fin.lastCases with
    | last =>
      obtain rfl : j = (Fin.last n).castSucc := Fin.ext (by simp at hjk ⊢; omega)
      rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact hlH
    | cast k =>
      induction j using Fin.lastCases with
      | last => simp at hjk; omega
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hf'u.2 j k (by simpa using hjk)
  · rw [Fin.snoc_castSucc, hf'i]
  · rintro f'' ⟨hf''u, hf''i⟩
    have h1 : (fun j : Fin (n + 1) => f'' j.castSucc) = f' :=
      hf'uniq _ ⟨⟨fun j => hf''u.1 _, fun j k hjk => hf''u.2 _ _ (by simpa using hjk)⟩, hf''i⟩
    have h2 : f'' (Fin.last (n + 1)) = hl := by
      refine hluniq _ ⟨hf''u.1 _, ?_⟩
      have := hf''u.2 (Fin.last n).castSucc (Fin.last (n + 1)) hlast
      rwa [show f'' (Fin.last n).castSucc = f' (Fin.last n) from congrFun h1 _] at this
    funext j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, h2]
    | cast j => rw [Fin.snoc_castSucc, ← h1]

/-- Extending unique unfoldings at the beginning of a sequence. -/
private theorem existsUnique_walkUnfolding_succ {n : ℕ}
    (ih : ∀ F : Fin (n + 1) → Set E, UnfoldsUniquely (P := P) F → ∀ (i : Fin (n + 1))
      (g : F i → P), Isometry g → ∃! f : ∀ j, F j → P, IsWalkUnfolding F f ∧ f i = g)
    (F : Fin (n + 2) → Set E) (hF : UnfoldsUniquely (P := P) F) (i : Fin (n + 1))
    (g : F i.succ → P) (hg : Isometry g) :
    ∃! f : ∀ j, F j → P, IsWalkUnfolding F f ∧ f i.succ = g := by
  obtain ⟨f', ⟨hf'u, hf'i⟩, hf'uniq⟩ := ih (fun j : Fin (n + 1) => F j.succ) hF.succ i g hg
  have hzero : (((0 : Fin (n + 1)).succ : Fin (n + 2)) : ℕ) = ((0 : Fin (n + 2)) : ℕ) + 1 := by
    simp
  obtain ⟨h0, ⟨h0I, h0H⟩, h0uniq⟩ :=
    hF (0 : Fin (n + 1)).succ 0 (Or.inr hzero) (f' 0) (hf'u.1 _)
  refine ⟨Fin.cons (α := fun j => F j → P) h0 f', ⟨⟨fun j => ?_, fun j k hjk => ?_⟩, ?_⟩, ?_⟩
  · induction j using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact h0I
    | succ j => rw [Fin.cons_succ]; exact hf'u.1 j
  · induction j using Fin.cases with
    | zero =>
      obtain rfl : k = (0 : Fin (n + 1)).succ := Fin.ext (by simp at hjk ⊢; omega)
      rw [Fin.cons_zero, Fin.cons_succ]
      exact h0H.symm
    | succ j =>
      induction k using Fin.cases with
      | zero => simp at hjk
      | succ k =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hf'u.2 j k (by simpa using hjk)
  · rw [Fin.cons_succ, hf'i]
  · rintro f'' ⟨hf''u, hf''i⟩
    have h1 : (fun j : Fin (n + 1) => f'' j.succ) = f' :=
      hf'uniq _ ⟨⟨fun j => hf''u.1 _, fun j k hjk => hf''u.2 _ _ (by simpa using hjk)⟩, hf''i⟩
    have h2 : f'' 0 = h0 := by
      refine h0uniq _ ⟨hf''u.1 _, ?_⟩
      have := (hf''u.2 0 (0 : Fin (n + 1)).succ hzero).symm
      rwa [show f'' (0 : Fin (n + 1)).succ = f' 0 from congrFun h1 _] at this
    funext j
    induction j using Fin.cases with
    | zero => rw [Fin.cons_zero, h2]
    | succ j => rw [Fin.cons_succ, ← h1]

/-- If each term of a finite sequence of sets unfolds uniquely along its neighbours, an isometric
embedding of one term extends to exactly one walk unfolding. -/
theorem existsUnique_walkUnfolding : ∀ (n : ℕ) (F : Fin (n + 1) → Set E),
    UnfoldsUniquely (P := P) F → ∀ (i : Fin (n + 1)) (g : F i → P), Isometry g →
      ∃! f : ∀ j, F j → P, IsWalkUnfolding F f ∧ f i = g
  | 0, F, _, i, g, hg => by
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    refine ⟨Fin.cases (motive := fun j => F j → P) g (fun k => k.elim0),
      ⟨⟨fun j => ?_, fun j k hjk => ?_⟩, rfl⟩, ?_⟩
    · obtain rfl : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
      exact hg
    · have := k.isLt
      have := j.isLt
      omega
    · rintro f ⟨-, hf⟩
      funext j
      obtain rfl : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
      exact hf
  | n + 1, F, hF, i, g, hg => by
    induction i using Fin.lastCases with
    | last =>
      exact existsUnique_walkUnfolding_succ (existsUnique_walkUnfolding n) F hF (Fin.last n) g hg
    | cast i => exact existsUnique_walkUnfolding_castSucc (existsUnique_walkUnfolding n) F hF i g hg

end Abstract

/-- An edge of a convex polyhedron has two different points. -/
private theorem IsPolyhedronEdge.nontrivial {X e : Set (EuclideanSpace ℝ (Fin 3))}
    (he : IsPolyhedronEdge X e) : e.Nontrivial := by
  by_contra h
  rw [not_nontrivial_iff] at h
  have := he.2
  rw [Convex.affineDim_def, vectorSpan_of_subsingleton ℝ h, finrank_bot] at this
  exact zero_ne_one this

/-- Adjacent faces of a convex polyhedron unfold uniquely along each other. -/
theorem FacesAdjacent.existsUnique {X F F' : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : Convex.IsPolytope X) (hF : IsPolygonFace X F) (hF' : IsPolygonFace X F')
    (hFF' : FacesAdjacent X F F') (h : F → EuclideanSpace ℝ (Fin 2)) (hh : Isometry h) :
    ∃! h' : F' → EuclideanSpace ℝ (Fin 2), Isometry h' ∧ HingeEmbedding F F' h h' := by
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨hne, e, he, heF⟩ := hFF'
  have h2 : ∀ {G : Set (EuclideanSpace ℝ (Fin 3))}, IsPolygonFace (convexHull ℝ (S : Set _)) G →
      finrank ℝ (affineSpan ℝ G).direction = 2 := fun hG => by
    rw [direction_affineSpan]
    exact hG.2
  exact existsUnique_hingeEmbedding (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _) hF.1 hF'.1 (h2 hF)
    (h2 hF') hne (he.nontrivial.mono heF) h hh

private theorem FacesAdjacent.symm {X F F' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : FacesAdjacent X F F') : FacesAdjacent X F' F :=
  ⟨h.1.symm, h.2.imp fun _ he => ⟨he.1, he.2.trans (inter_comm _ _).subset⟩⟩

/-- **Lemma 2.2.** Given a face walk `F 0, …, F n` on a convex polyhedron and an isometric
embedding `g : F i → ℝ²`, there is a unique walk unfolding `f` with `f i = g`. -/
theorem lemma_2_2 {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : Convex.IsPolytope X) {n : ℕ}
    {F : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3))} (hF : IsFaceWalk X F) (i : Fin (n + 1))
    (g : F i → EuclideanSpace ℝ (Fin 2)) (hg : Isometry g) :
    ∃! f : ∀ j, F j → EuclideanSpace ℝ (Fin 2), IsWalkUnfolding F f ∧ f i = g := by
  refine existsUnique_walkUnfolding n F (fun j k hjk h hh => ?_) i g hg
  rcases hjk with hjk | hjk
  · exact (hF.2 j k hjk).existsUnique hX (hF.1 j) (hF.1 k) h hh
  · exact (hF.2 k j hjk).symm.existsUnique hX (hF.1 j) (hF.1 k) h hh

end GeodesicComplexity
