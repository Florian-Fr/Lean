module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section

/-! # Section 7 of arXiv:1502.02975: the setting of Ramos's Lemma 6.2

Section 7 of the paper discusses Lemma 6.2 of Ramos's paper on equipartitions of mass
distributions by hyperplanes, restated as Lemma 7.6, and gives a counterexample (Example 7.7,
formalized in `GHRTopology.RamosExample`). This file contains the objects of the statement:

* `ballLe p q`, the set `(B^p)^q_≤` of `q`-tuples `(x_1, …, x_q)` of vectors of `ℝ^p` with
  `‖x_1‖ ≤ ⋯ ≤ ‖x_q‖ ≤ 1`; the sets `cSet p q m n = C_{m,n}`, the lid `C_{q,q+1}` (`lid`) with its
  top and bottom halves (`topLid`, `botLid`), and the transpositions `beta m n = β_{mn}`;
* `Triangulation E n X`, a finite family of affine `n`-simplices of some `ℝ^d` that intersect
  in common faces, every `(n-1)`-face lying in at most two of them, with a map from their union
  onto `X` that is continuous and injective on it; the closed and open faces of a simplex are
  `face` and `openFace` (nonnegative, resp. positive, barycentric coordinates on a set of
  vertices);
* Definition 7.4: piecewise linear (`IsPL`), non-degenerate (`IsNondegenerate`) and NDPL
  (`IsNDPL`) maps;
* Definition 7.5: maps symmetric for the zeros in the boundary (`IsSymmetricBoundaryZeros`);
* antipodality of the last component with respect to the `q`-th ball (`IsAntipodalLast`), the
  instance of Ramos's antipodality (Definition 7.2) that Lemma 7.6 uses;
* Lemma 7.6 as a proposition, `Lemma_7_6 p q`.

Indices start at `0` in Lean: the vectors are `x 0, …, x (q-1)`, the paper's `x_1, …, x_q`, and
the components of `r : (B^p)^q_≤ → ℝ^{pq}` are `r x 0, …, r x (pq-1)`, the last one being `r''`.
Maps are functions on the whole space `(ℝ^p)^q`; only their values on `(B^p)^q_≤` enter.

The file also proves that `face` is the convex hull of the chosen vertices
(`face_eq_convexHull`).
-/

namespace GHRTopology

open Set Finset

/-! ## The domain `(B^p)^q_≤` and its boundary pieces -/

/-- Points of `(ℝ^p)^q`: `q`-tuples of vectors of Euclidean `p`-space. -/
abbrev Pt (p q : ℕ) := Fin q → EuclideanSpace ℝ (Fin p)

/-- `(B^p)^q_≤ = {(x_1, …, x_q) ∈ (ℝ^p)^q : ‖x_1‖ ≤ ‖x_2‖ ≤ ⋯ ≤ ‖x_q‖ ≤ 1}` (Section 7 of
arXiv:1502.02975). -/
def ballLe (p q : ℕ) : Set (Pt p q) :=
  {x | Monotone (fun i => ‖x i‖) ∧ ∀ i, ‖x i‖ ≤ 1}

/-- The index of the last of `q` vectors (the paper's `x_q`), or of the last of `p`
coordinates. -/
def lastIdx (q : ℕ) [NeZero q] : Fin q :=
  ⟨q - 1, Nat.sub_one_lt (NeZero.ne q)⟩

/-- `C_{m,n} = {x ∈ (B^p)^q_≤ : ‖x_m‖ = ‖x_n‖}` (Section 7 of arXiv:1502.02975; the paper uses it
for `m < n`). -/
def cSet (p q : ℕ) (m n : Fin q) : Set (Pt p q) :=
  {x | x ∈ ballLe p q ∧ ‖x m‖ = ‖x n‖}

/-- The lid `C_{q,q+1} = {x ∈ (B^p)^q_≤ : ‖x_q‖ = 1}` of `(B^p)^q_≤`. -/
def lid (p q : ℕ) [NeZero q] : Set (Pt p q) :=
  {x | x ∈ ballLe p q ∧ ‖x (lastIdx q)‖ = 1}

/-- The top lid `C_{q,q+1} ∩ {x_q ≥ 0}`: the last coordinate of `x_q` is nonnegative (for
`p = 1`, `x_q = 1`). It is homeomorphic to `(B^p)^{q-1}_≤ × B^{p-1}`. -/
def topLid (p q : ℕ) [NeZero p] [NeZero q] : Set (Pt p q) :=
  {x | x ∈ lid p q ∧ 0 ≤ x (lastIdx q) (lastIdx p)}

/-- The bottom lid `C_{q,q+1} ∩ {x_q ≤ 0}`. -/
def botLid (p q : ℕ) [NeZero p] [NeZero q] : Set (Pt p q) :=
  {x | x ∈ lid p q ∧ x (lastIdx q) (lastIdx p) ≤ 0}

/-- `β_{mn}`, exchanging the vectors `x_m` and `x_n`. -/
def beta {p q : ℕ} (m n : Fin q) (x : Pt p q) : Pt p q :=
  x ∘ Equiv.swap m n

/-- `β_{mn}` maps `C_{m,n}` to itself. -/
theorem beta_mapsTo {p q : ℕ} (m n : Fin q) : MapsTo (beta m n) (cSet p q m n) (cSet p q m n) := by
  rintro x ⟨⟨hmono, hle⟩, hmn⟩
  have hnorm : (fun i => ‖beta m n x i‖) = fun i => ‖x i‖ := by
    funext i
    simp only [beta, Function.comp_apply]
    rcases eq_or_ne i m with rfl | him
    · simp [hmn]
    rcases eq_or_ne i n with rfl | hin
    · simp [hmn]
    · rw [Equiv.swap_apply_of_ne_of_ne him hin]
  refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
  · rw [hnorm]; exact hmono
  · exact (congrFun hnorm i).trans_le (hle i)
  · simp only [beta, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hmn]

/-! ## Simplices, faces and triangulations -/

section Faces

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The closed face of the simplex with vertices `v` spanned by the vertices in `S`: the points
`∑ w k • v k` with `w ≥ 0`, `∑ w k = 1` and `w k = 0` for `k ∉ S`. -/
def face (v : Fin (n + 1) → E) (S : Finset (Fin (n + 1))) : Set E :=
  {x | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k ∉ S, w k = 0) ∧ ∑ k, w k = 1 ∧
    ∑ k, w k • v k = x}

/-- The relative interior of `face v S`: the points `∑ w k • v k` with `w k > 0` for `k ∈ S`,
`w k = 0` for `k ∉ S` and `∑ w k = 1`. -/
def openFace (v : Fin (n + 1) → E) (S : Finset (Fin (n + 1))) : Set E :=
  {x | ∃ w : Fin (n + 1) → ℝ, (∀ k ∈ S, 0 < w k) ∧ (∀ k ∉ S, w k = 0) ∧ ∑ k, w k = 1 ∧
    ∑ k, w k • v k = x}

theorem openFace_subset_face (v : Fin (n + 1) → E) (S : Finset (Fin (n + 1))) :
    openFace v S ⊆ face v S := by
  rintro x ⟨w, hpos, hzero, hsum, rfl⟩
  refine ⟨w, fun k => ?_, hzero, hsum, rfl⟩
  by_cases hk : k ∈ S
  · exact (hpos k hk).le
  · exact (hzero k hk).ge

/-- A face is the convex hull of its vertices. -/
theorem face_eq_convexHull (v : Fin (n + 1) → E) (S : Finset (Fin (n + 1))) :
    face v S = convexHull ℝ (v '' S) := by
  apply Set.Subset.antisymm
  · rintro x ⟨w, hw0, hwS, hw1, rfl⟩
    have hsum : ∑ k, w k • v k = ∑ k ∈ S, w k • v k := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro k _ hk
      simp [hwS k hk]
    have hw1' : ∑ k ∈ S, w k = 1 := by
      rw [← hw1, ← Finset.sum_subset (Finset.subset_univ S)]
      intro k _ hk
      exact hwS k hk
    rw [hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) hw1'
      (fun k hk => subset_convexHull ℝ _ ⟨k, hk, rfl⟩)
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨Pi.single k 1, fun j => ?_, fun j hj => ?_, by simp, by simp⟩
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
      · have : j ≠ k := fun h => hj (h ▸ hk)
        simp [this]
    · rintro x ⟨w, hw0, hwS, hw1, rfl⟩ y ⟨w', hw0', hwS', hw1', rfl⟩ a b ha hb hab
      refine ⟨fun k => a * w k + b * w' k, fun k => ?_, fun k hk => ?_, ?_, ?_⟩
      · have := hw0 k; have := hw0' k; positivity
      · simp [hwS k hk, hwS' k hk]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hw1']
        linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

end Faces

/-- A triangulation of a set `X` of a topological space `E` by a finite family of `n`-simplices:
affinely independent `(n+1)`-tuples `vert i` of points of some `ℝ^d` (`d = dim`), any two of
which intersect in the convex hull of their common vertices, every `(n-1)`-face of a simplex lying
in at most two simplices of the family, together with a map `toFun : ℝ^d → E` that is continuous
and injective on the union `carrier` of the simplices and maps it onto `X`. (As `carrier` is
compact, `toFun` restricts to a homeomorphism of `carrier` onto `X` when `E` is Hausdorff.) -/
structure Triangulation (E : Type*) [TopologicalSpace E] (n : ℕ) (X : Set E) where
  /-- The index type of the simplices. -/
  ι : Type
  [finite : Finite ι]
  /-- The dimension of the space `ℝ^d` containing the simplices. -/
  dim : ℕ
  /-- The vertices of the simplices. -/
  vert : ι → Fin (n + 1) → Fin dim → ℝ
  affineIndependent : ∀ i, AffineIndependent ℝ (vert i)
  convexHull_inter : ∀ i j, convexHull ℝ (range (vert i)) ∩ convexHull ℝ (range (vert j)) =
    convexHull ℝ (range (vert i) ∩ range (vert j))
  ncard_facet_le : ∀ i k, {j | range (vert i) \ {vert i k} ⊆ range (vert j)}.ncard ≤ 2
  /-- The map identifying the union of the simplices with `X`. -/
  toFun : (Fin dim → ℝ) → E
  continuousOn : ContinuousOn toFun (⋃ i, convexHull ℝ (range (vert i)))
  injOn : InjOn toFun (⋃ i, convexHull ℝ (range (vert i)))
  image_eq : toFun '' (⋃ i, convexHull ℝ (range (vert i))) = X

/-! ## Definition 7.4: NDPL maps -/

section NDPL

variable {E : Type*} [TopologicalSpace E] {n : ℕ} {X : Set E} {N : ℕ}

/-- Definition 7.4 of arXiv:1502.02975 (after Ramos), piecewise linear: `r` is affine on every
simplex of the triangulation `T` (in the coordinates of the simplices: `r ∘ T.toFun` agrees with
an affine map on each simplex). -/
def IsPL (T : Triangulation E n X) (r : E → Fin N → ℝ) : Prop :=
  ∀ i, ∃ f : (Fin T.dim → ℝ) →ᵃ[ℝ] (Fin N → ℝ),
    EqOn (r ∘ T.toFun) f (convexHull ℝ (range (T.vert i)))

/-- Definition 7.4 of arXiv:1502.02975 (after Ramos), non-degenerate: for every `m`-simplex `σ`
of `T` (a face of a simplex of the family with `m + 1` vertices) and any `m` components of `r`,
these components have at most one common zero on `σ`, and every common zero lies in the relative
interior of `σ` (in the coordinates of the simplices). -/
def IsNondegenerate (T : Triangulation E n X) (r : E → Fin N → ℝ) : Prop :=
  ∀ i (S : Finset (Fin (n + 1))) (C : Finset (Fin N)), C.card + 1 = S.card →
    (∀ x ∈ face (T.vert i) S, ∀ y ∈ face (T.vert i) S, (∀ c ∈ C, r (T.toFun x) c = 0) →
      (∀ c ∈ C, r (T.toFun y) c = 0) → x = y) ∧
    (∀ x ∈ face (T.vert i) S, (∀ c ∈ C, r (T.toFun x) c = 0) → x ∈ openFace (T.vert i) S)

/-- Definition 7.4 of arXiv:1502.02975 (after Ramos): `r` is NDPL with respect to `T`. -/
def IsNDPL (T : Triangulation E n X) (r : E → Fin N → ℝ) : Prop :=
  IsPL T r ∧ IsNondegenerate T r

end NDPL

/-! ## Definition 7.5, antipodality, and Lemma 7.6 -/

section Lemma76

variable {p q : ℕ}

/-- The index of the last component `r''` of a map `r : (B^p)^q_≤ → ℝ^{pq}`. -/
def lastComp (p q : ℕ) [NeZero p] [NeZero q] : Fin (p * q) :=
  ⟨p * q - 1, Nat.sub_one_lt (Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne q))⟩

/-- `r'(x) = 0`: the first `pq - 1` components of `r` vanish at `x`. -/
def RPrimeZero [NeZero p] [NeZero q] (r : Pt p q → Fin (p * q) → ℝ) (x : Pt p q) : Prop :=
  ∀ c, c ≠ lastComp p q → r x c = 0

/-- Definition 7.5 of arXiv:1502.02975 (after Ramos), symmetric for the zeros in the boundary:
for `m < n` and `x ∈ C_{m,n}`, `r'(x) = 0` implies `r'(β_{mn} x) = 0` and
`r''(x) = r''(β_{mn} x)`. -/
def IsSymmetricBoundaryZeros [NeZero p] [NeZero q] (r : Pt p q → Fin (p * q) → ℝ) : Prop :=
  ∀ m n : Fin q, m < n → ∀ x ∈ cSet p q m n, RPrimeZero r x →
    RPrimeZero r (beta m n x) ∧ r x (lastComp p q) = r (beta m n x) (lastComp p q)

/-- `r` is antipodal in the last component with respect to the `q`-th ball with antipodality
`a`: `r''(x_1, …, -x_q) = (-1)^a r''(x_1, …, x_q)` whenever `x_q` lies in the boundary sphere
`‖x_q‖ = 1` (the instance of Ramos's Definition 7.2 used in Lemma 7.6). -/
def IsAntipodalLast [NeZero p] [NeZero q] (r : Pt p q → Fin (p * q) → ℝ) (a : ZMod 2) : Prop :=
  ∀ x ∈ ballLe p q, ‖x (lastIdx q)‖ = 1 →
    r (Function.update x (lastIdx q) (-x (lastIdx q))) (lastComp p q) =
      (-1) ^ a.val * r x (lastComp p q)

/-- **Lemma 7.6 of arXiv:1502.02975** (Lemma 6.2 of Ramos), as a proposition: for every NDPL map
`r = (r', r'') : (B^p)^q_≤ → ℝ^{pq}` (with respect to a triangulation of `(B^p)^q_≤`) that is
symmetric for the zeros in the boundary and antipodal in its last component with respect to the
`q`-th ball with antipodality `a`, the parity of the number of zeros of `r` in `(B^p)^q_≤` is
`a` times the parity of the number of zeros of `r'` in the top lid. The two zero sets are assumed
finite, so that their numbers of elements are defined. Example 7.7 shows `¬ Lemma_7_6 1 3`
(`GHRTopology.example_7_7`). -/
def Lemma_7_6 (p q : ℕ) [NeZero p] [NeZero q] : Prop :=
  ∀ (T : Triangulation (Pt p q) (p * q) (ballLe p q)) (r : Pt p q → Fin (p * q) → ℝ)
    (a : ZMod 2), IsNDPL T r → IsSymmetricBoundaryZeros r → IsAntipodalLast r a →
    {x | x ∈ ballLe p q ∧ r x = 0}.Finite → {x | x ∈ topLid p q ∧ RPrimeZero r x}.Finite →
    ({x | x ∈ ballLe p q ∧ r x = 0}.ncard : ZMod 2) =
      a * ({x | x ∈ topLid p q ∧ RPrimeZero r x}.ncard : ZMod 2)

end Lemma76

end GHRTopology
