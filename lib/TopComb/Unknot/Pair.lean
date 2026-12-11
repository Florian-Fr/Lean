module

public import TopComb.PLMfd.BallBoundary

@[expose] public section

/-!
# Ball pairs, sphere pairs, standard pairs, and the statements `Pₙ`, `Sₙ`

This file is the vocabulary of Zeeman's unknotting induction: pairs of compact polyhedra, PL
homeomorphisms of pairs, the standard pairs, local flatness, and the statements `Pₙ` and `Sₙ` of
Zeeman's induction, as `Prop`s. It is built on the vocabulary of the PL library (`TopComb.PLEquiv`,
`TopComb.IsPLBallE`, `TopComb.IsPLSphere`, `TopComb.plBoundary`).

## Main definitions

* `TopComb.PLEquiv.MapsPair e A B`: the PL homeomorphism `e : X ≅ Y` carries `A` onto `B`
  (`x ∈ A ↔ e x ∈ B` for `x ∈ X`).
* `TopComb.IsBallPair q n B D`, `TopComb.IsProperBallPair q n B D`, `TopComb.IsSpherePair q n S T`:
  `(q, n)` ball pairs (`D ⊆ B`), proper ones (`D ∩ ∂B = ∂D`), and sphere pairs.
* The models: `TopComb.crossBall q` (the cross-polytope `{∑ |xᵢ| ≤ 1}` in `ℝ^q`), its boundary
  `TopComb.crossSphere q`, and the coordinate subspace `TopComb.coordSub q n` (`xᵢ = 0` for `i ≥ n`).
* `TopComb.IsStdBallPair q n B D`: `(B, D)` is PL homeomorphic, as a pair, to
  `(crossBall q, crossBall q ∩ coordSub q n)`.
* `TopComb.IsStdSpherePair q n S T`: `(S, T)` is PL homeomorphic, as a pair, to the boundary of the
  standard `(q+1, n+1)` ball pair.
* `TopComb.IsLocallyFlatPair q n M L` (B1): every point of `L` has a neighbourhood `U` in `M` such
  that `(U, U ∩ L)` is a standard `(q, n)` ball pair.
* `TopComb.UnknotBallStmt n` (`Pₙ`) and `TopComb.UnknotSphereStmt n` (`Sₙ`): proper ball pairs,
  respectively sphere pairs, of dimension `n` and codimension `≥ 3` are standard.
* `TopComb.BallComplementStmt` (RS Cor. 3.13): the closure of the complement of a PL `q`-ball in a
  PL `q`-sphere is a PL `q`-ball with the same boundary. Interface statement, proved in
  `TopComb.Unknot.BallComplement`.

## The model

The standard pairs are modelled on the cross-polytope (the unit ball of the `ℓ¹` norm) rather than
on the cube `[-1,1]^q` of the sup norm. Both are PL balls, and the pairs
`(crossBall q, crossBall q ∩ coordSub q n)` and `([-1,1]^q, [-1,1]^n × 0)` are PL homeomorphic.
The cross-polytope is chosen because every decomposition the proofs need is a geometric cone:
* the ball is the cone from `0` on the sphere, and the sub-ball is the subcone on the subsphere;
* the hemisphere `crossSphere (q+1) ∩ {x₀ ≥ 0}` is the cone from the vertex `e₀` on the equator
  `{x₀ = 0}`, which is the model sphere one dimension down.

So the Alexander trick for pairs (A3), cone pairs (A4) and the gluing of standard pairs (A5) all
reduce to `PLEquiv.exists_coneExtension_pair`. The consumers' cube forms are derived in
`TopComb.Unknot.CubeForms`.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Ch. 1–4, 7.
-/

noncomputable section

open Set Topology

namespace TopComb

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### PL homeomorphisms of pairs -/

namespace PLEquiv

variable {X : Set E} {Y : Set F} {Z : Set G}

/-- The PL homeomorphism `e : X ≅ Y` **carries `A` onto `B`**: a point `x ∈ X` lies in `A` if and
only if `e x` lies in `B`. Only `A ∩ X` and `B ∩ Y` matter. -/
def MapsPair (e : PLEquiv X Y) (A : Set E) (B : Set F) : Prop :=
  ∀ x : X, (e.toHomeomorph x : F) ∈ B ↔ (x : E) ∈ A

theorem mapsPair_refl (A : Set E) : (PLEquiv.refl X).MapsPair A A := fun _ => Iff.rfl

theorem MapsPair.symm {e : PLEquiv X Y} {A : Set E} {B : Set F} (h : e.MapsPair A B) :
    e.symm.MapsPair B A := fun y => by
  have := h (e.toHomeomorph.symm y)
  simp only [Homeomorph.apply_symm_apply] at this
  exact this.symm

theorem MapsPair.trans {e : PLEquiv X Y} {e' : PLEquiv Y Z} {A : Set E} {B : Set F} {C : Set G}
    (h : e.MapsPair A B) (h' : e'.MapsPair B C) : (e.trans e').MapsPair A C := fun x =>
  (h' (e.toHomeomorph x)).trans (h x)

/-- A pair map carries the trace `A ∩ X` onto the trace `B ∩ Y`. -/
theorem MapsPair.image_eq {e : PLEquiv X Y} {A : Set E} {B : Set F} (h : e.MapsPair A B) :
    (fun x : X => (e.toHomeomorph x : F)) '' {x | (x : E) ∈ A} = B ∩ Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(h x).2 hx, (e.toHomeomorph x).2⟩
  · rintro ⟨hyB, hyY⟩
    refine ⟨e.toHomeomorph.symm ⟨y, hyY⟩, (h _).1 ?_, ?_⟩ <;> simp [hyB]

end PLEquiv

/-- `(X, A)` and `(Y, B)` are **PL homeomorphic as pairs**. -/
def PairPLHomeomorphic (X A : Set E) (Y B : Set F) : Prop :=
  ∃ e : PLEquiv X Y, e.MapsPair A B

theorem PairPLHomeomorphic.refl (X A : Set E) : PairPLHomeomorphic X A X A :=
  ⟨PLEquiv.refl X, PLEquiv.mapsPair_refl A⟩

theorem PairPLHomeomorphic.symm {X A : Set E} {Y B : Set F} (h : PairPLHomeomorphic X A Y B) :
    PairPLHomeomorphic Y B X A :=
  let ⟨e, he⟩ := h
  ⟨e.symm, he.symm⟩

theorem PairPLHomeomorphic.trans {X A : Set E} {Y B : Set F} {Z C : Set G}
    (h : PairPLHomeomorphic X A Y B) (h' : PairPLHomeomorphic Y B Z C) :
    PairPLHomeomorphic X A Z C :=
  let ⟨e, he⟩ := h
  let ⟨e', he'⟩ := h'
  ⟨e.trans e', he.trans he'⟩

/-! ### Ball pairs and sphere pairs -/

/-- A **`(q, n)` ball pair** `(B, D)`: a PL `q`-ball `B` containing a PL `n`-ball `D`. -/
def IsBallPair (q n : ℕ) (B D : Set E) : Prop :=
  IsPLBallE q B ∧ IsPLBallE n D ∧ D ⊆ B

/-- A **proper** `(q, n)` ball pair: `D` meets the boundary of `B` exactly in its own boundary. -/
def IsProperBallPair (q n : ℕ) (B D : Set E) : Prop :=
  IsBallPair q n B D ∧ D ∩ plBoundary q B = plBoundary n D

/-- A **`(q, n)` sphere pair** `(S, T)`: a PL `q`-sphere `S` containing a PL `n`-sphere `T`. -/
def IsSpherePair (q n : ℕ) (S T : Set E) : Prop :=
  IsPLSphere q S ∧ IsPLSphere n T ∧ T ⊆ S

/-! ### The models -/

/-- The **cross-polytope** `{x ∈ ℝ^q | ∑ |xᵢ| ≤ 1}`, the unit ball of the `ℓ¹` norm: the model of
the standard PL `q`-ball. -/
def crossBall (q : ℕ) : Set (Fin q → ℝ) :=
  {x | ∑ i, |x i| ≤ 1}

/-- The boundary `{x ∈ ℝ^q | ∑ |xᵢ| = 1}` of the cross-polytope: for `q = m + 1`, the model of the
standard PL `m`-sphere. -/
def crossSphere (q : ℕ) : Set (Fin q → ℝ) :=
  {x | ∑ i, |x i| = 1}

/-- The **coordinate subspace** `ℝ^n × 0 ⊆ ℝ^q`: the points whose coordinates of index `≥ n`
vanish. -/
def coordSub (q n : ℕ) : Set (Fin q → ℝ) :=
  {x | ∀ i : Fin q, n ≤ (i : ℕ) → x i = 0}

/-- A **standard `(q, n)` ball pair**: PL homeomorphic as a pair to
`(crossBall q, crossBall q ∩ coordSub q n)`, the model of `(I^q, I^n × 0)`. -/
def IsStdBallPair (q n : ℕ) (B D : Set E) : Prop :=
  n ≤ q ∧ D ⊆ B ∧ PairPLHomeomorphic (crossBall q) (coordSub q n) B D

/-- A **standard `(q, n)` sphere pair**: PL homeomorphic as a pair to the boundary of the standard
`(q + 1, n + 1)` ball pair, `(crossSphere (q+1), crossSphere (q+1) ∩ coordSub (q+1) (n+1))`. -/
def IsStdSpherePair (q n : ℕ) (S T : Set E) : Prop :=
  n ≤ q ∧ T ⊆ S ∧ PairPLHomeomorphic (crossSphere (q + 1)) (coordSub (q + 1) (n + 1)) S T

/-! ### Local flatness (B1) -/

/-- **Local flatness** (B1, polyhedral form): every point `x ∈ L` has a neighbourhood `U` in `M`
such that `(U, U ∩ L)` is a standard `(q, n)` ball pair. For a point of `∂L` the point lies on the
boundary of `U`; for a point of the interior, in the interior. -/
def IsLocallyFlatPair (q n : ℕ) (M L : Set E) : Prop :=
  ∀ x ∈ L, ∃ U ⊆ M, U ∈ 𝓝[M] x ∧ IsStdBallPair q n U (U ∩ L)

/-! ### The statements of Zeeman's induction -/

/-- **`Pₙ`** (Zeeman, Seminar Ch. IV, Theorem 9 for balls): every proper
`(q, n)` ball pair of codimension `q − n ≥ 3` is standard. Proved for every `n`
(`TopComb.MW.unknotBallStmt_all'`). -/
def UnknotBallStmt (n : ℕ) : Prop :=
  ∀ q : ℕ, n + 3 ≤ q → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B D : Set E), IsProperBallPair q n B D → IsStdBallPair q n B D

/-- **`Sₙ`** (Zeeman, Seminar Ch. IV, Theorem 9 for spheres): every `(q, n)` sphere pair of
codimension `q − n ≥ 3` is standard. Proved from `P_{≤ n}`, local flatness and `BallComplementStmt`
in `TopComb.Unknot.Standard` (E1). -/
def UnknotSphereStmt (n : ℕ) : Prop :=
  ∀ q : ℕ, n + 3 ≤ q → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S T : Set E), IsSpherePair q n S T → IsStdSpherePair q n S T

/-- **Local flatness of sphere pairs** (B3 for spheres; Zeeman, Seminar Ch. IV): every `(q, n)`
sphere pair of codimension `q − n ≥ 3` is locally flat. Interface statement for E1, proved from
`P_{n−1}` and `S_{n−1}` through the link pairs (B2) in `TopComb.Unknot.LocalFlat`. -/
def LocallyFlatSphereStmt (n : ℕ) : Prop :=
  ∀ q : ℕ, n + 3 ≤ q → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S T : Set E), IsSpherePair q n S T → IsLocallyFlatPair q n S T

/-- **Complement of a ball in a sphere** (RS Cor. 3.13; Newman, Alexander): if `B` is a PL
`q`-ball in a PL `q`-sphere `S`, then `C = cl(S − B)` is a PL `q`-ball, `∂C = ∂B`, and
`C ∩ B = ∂B`. Interface statement for E1 (`Sₙ` from `Pₙ`). True for every `q ≥ 0`:
for `q = 0`, `S` is two points, `B` one of them, and both boundaries are empty. -/
def BallComplementStmt : Prop :=
  ∀ (q : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S B : Set E), IsPLSphere q S → IsPLBallE q B → B ⊆ S →
      IsPLBallE q (closure (S \ B)) ∧ plBoundary q (closure (S \ B)) = plBoundary q B ∧
        closure (S \ B) ∩ B = plBoundary q B

end TopComb
