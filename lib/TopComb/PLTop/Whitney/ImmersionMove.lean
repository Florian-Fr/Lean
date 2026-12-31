module

public import TopComb.PLTop.Whitney.GlobalMove
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The Whitney moves of a smooth immersion (interface)

2107.09816, Theorem 1.7(b), track S3, item F: a self-transverse immersion `f : M → ℝ^{2p}` of a
compact `p`-manifold, `p ≥ 3`, whose double points are paired by Whitney arcs with opposite signs,
can be replaced by a continuous injection.

## Interface

The notions of the other tracks, spelled out in Mathlib terms so that they can be matched at
merge:
* `WhitneyInterface.IsSelfTransverseImmersion f` mirrors `StrongWhitney.IsSelfTransverseImmersion`
  (track M1): `f` is smooth, its derivatives are injective, it has finitely many double points,
  all transverse, and no triple points.
* `WhitneyInterface.IsWhitneyPaired f` mirrors the pairing of track M3: the double points come
  in pairs `{(x₁, y₁), (x₂, y₂)}` joined by smooth embedded arcs `α : x₁ ⇝ x₂`, `β : y₁ ⇝ y₂`,
  pairwise disjoint and meeting the double points only at their ends, with continuous frames of
  `TM` along the arcs for which the signs of `det [df(frame_α), df(frame_β)]` at the two double
  points are opposite.
* `WhitneyInterface.WhitneyChartFormStmt p` (**open**): a self-transverse immersion with a
  Whitney pairing has Whitney pairs in chart form (`WhitneyChartPair.IsFor`,
  `PLTop/Whitney/GlobalMove.lean`): chart cubes around the arcs in which the arcs are straight
  segments, with pairwise disjoint cubes, and cones over the Whitney circles that meet the image
  only in the circles and are pairwise disjoint. This is the step "move the four points into chart
  cubes along the arcs" (a tubular chart around each arc, which carries the arc-relative signs to
  signs in the chart) together with the choice of the apices (a dimension count, `p + 2 < 2p`).

`exists_continuous_injective_of_isWhitneyPaired` is proved from `WhitneyMoveCellsIn (p + p)`
(the PL move for cells) and `WhitneyChartFormStmt p`, by `exists_injective_of_whitneyChartPairs`.
-/

noncomputable section

open Set Manifold
open scoped ContDiff

namespace TopComb

namespace WhitneyInterface

variable {p d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin p)) M]

/-- A self-transverse immersion `f : M → ℝ^d` (mirror of `StrongWhitney.IsSelfTransverseImmersion`
of track M1): smooth, with injective derivatives, finitely many double points, all transverse,
and no triple points. -/
structure IsSelfTransverseImmersion (f : M → EuclideanSpace ℝ (Fin d)) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ f
  injective_mfderiv : ∀ x, Function.Injective (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) f x)
  finite_doublePoints : {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite
  transverse : ∀ x y, x ≠ y → f x = f y → ∀ v : EuclideanSpace ℝ (Fin d), ∃ a b,
    v = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) f x a +
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) f y b
  no_triplePoints : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → f x = f y → f y = f z → False

/-- The data of one Whitney pair: double points `(x₁, y₁)`, `(x₂, y₂)`, arcs `α : x₁ ⇝ x₂` and
`β : y₁ ⇝ y₂` on `[0, 1]`, and frames along them, written in the model space. -/
structure WhitneyArcPair (p : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) M] where
  x₁ : M
  y₁ : M
  x₂ : M
  y₂ : M
  α : ℝ → M
  β : ℝ → M
  frameα : Fin p → ℝ → EuclideanSpace ℝ (Fin p)
  frameβ : Fin p → ℝ → EuclideanSpace ℝ (Fin p)

/-- The sign of `det [df_x(a), df_y(b)]` for frames `a` at `x` and `b` at `y`. -/
def arcSign (f : M → EuclideanSpace ℝ (Fin (p + p))) (x y : M)
    (a b : Fin p → EuclideanSpace ℝ (Fin p)) : SignType :=
  SignType.sign (Matrix.det (Matrix.of fun (i k : Fin (p + p)) =>
    EuclideanSpace.equiv (Fin (p + p)) ℝ (Fin.append
      (fun j => mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) f x
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) x).symm (a j)))
      (fun j => mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) f y
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) y).symm (b j))) k) i))

section Arcs

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ M]

/-- A smooth embedded arc on `[0, 1]` from `x` to `y` with a continuous frame of `TM` along it. -/
structure IsFramedArc (γ : ℝ → M) (x y : M) (fr : Fin p → ℝ → EuclideanSpace ℝ (Fin p)) :
    Prop where
  start : γ 0 = x
  stop : γ 1 = y
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  immersion : ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) γ (Icc 0 1) s ≠ 0
  frame_continuous : ∀ j, ContinuousOn (fun s => (⟨γ s,
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) (γ s)).symm (fr j s)⟩ :
      TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) M)) (Icc 0 1)
  frame_basis : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun j => fr j s

/-- **Whitney pairing** of the double points of `f` (mirror of `IsWhitneyPaired` of track M3):
the double points are exactly the pairs `{x₁, y₁}`, `{x₂, y₂}` of finitely many Whitney pairs;
the arcs `α : x₁ ⇝ x₂`, `β : y₁ ⇝ y₂` are smooth embedded framed arcs, pairwise disjoint, without
double points in their interiors; the signs relative to the frames are opposite. -/
def IsWhitneyPaired (f : M → EuclideanSpace ℝ (Fin (p + p))) : Prop :=
  ∃ (n : ℕ) (W : Fin n → WhitneyArcPair p M),
    (∀ x y, (x ≠ y ∧ f x = f y) ↔ ∃ i, ({x, y} : Set M) = {(W i).x₁, (W i).y₁} ∨
      ({x, y} : Set M) = {(W i).x₂, (W i).y₂}) ∧
    (∀ i, IsFramedArc (W i).α (W i).x₁ (W i).x₂ (W i).frameα) ∧
    (∀ i, IsFramedArc (W i).β (W i).y₁ (W i).y₂ (W i).frameβ) ∧
    (∀ i, Disjoint ((W i).α '' Icc 0 1) ((W i).β '' Icc 0 1)) ∧
    (∀ i j, i ≠ j → Disjoint ((W i).α '' Icc 0 1 ∪ (W i).β '' Icc 0 1)
      ((W j).α '' Icc 0 1 ∪ (W j).β '' Icc 0 1)) ∧
    (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z, f z = f ((W i).α s) → z = (W i).α s) ∧
    (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z, f z = f ((W i).β s) → z = (W i).β s) ∧
    (∀ i, arcSign f (W i).x₁ (W i).y₁ (fun j => (W i).frameα j 0) (fun j => (W i).frameβ j 0) =
      -arcSign f (W i).x₂ (W i).y₂ (fun j => (W i).frameα j 1) (fun j => (W i).frameβ j 1))

end Arcs

/-- **Whitney pairs in chart form** (open interface): for a compact boundaryless smooth
`p`-manifold `M`, a self-transverse immersion `f : M → ℝ^{2p}` with a Whitney pairing has finitely
many Whitney pairs in chart form, with pairwise disjoint cubes and cones, covering its double
points. -/
def WhitneyChartFormStmt.{u} (p : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin p)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ M] [CompactSpace M] [T2Space M]
    (f : M → EuclideanSpace ℝ (Fin (p + p))), IsSelfTransverseImmersion (p := p) f →
    IsWhitneyPaired (p := p) f →
    ∃ (n : ℕ) (P : Fin n → WhitneyChartPair p (p + p) M),
      (∀ i, (P i).IsFor (EuclideanSpace.equiv (Fin (p + p)) ℝ ∘ f)) ∧
      (∀ i j, i ≠ j → Disjoint (P i).cubes (P j).cubes) ∧
      (∀ i j, i ≠ j → Disjoint ((P i).cone (EuclideanSpace.equiv (Fin (p + p)) ℝ ∘ f))
        ((P j).cone (EuclideanSpace.equiv (Fin (p + p)) ℝ ∘ f))) ∧
      (∀ x y, x ≠ y → f x = f y → ∃ i, (P i).IsPairOf x y)

/-- **The Whitney moves of a smooth immersion** (from the interfaces). Let `M` be a compact
boundaryless smooth `p`-manifold, `p ≥ 3`, and `f : M → ℝ^{2p}` a self-transverse immersion whose
double points are paired by Whitney arcs with opposite signs. Assuming the PL Whitney move for
cells `WhitneyMoveCellsIn (p + p)` and the chart form `WhitneyChartFormStmt p`, some continuous
injection `M → ℝ^{2p}` exists. -/
theorem exists_continuous_injective_of_isWhitneyPaired.{u} (hW : WhitneyMoveCellsIn (p + p))
    (hC : WhitneyChartFormStmt.{u} p) (hp : 3 ≤ p) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ M]
    [CompactSpace M] [T2Space M] {f : M → EuclideanSpace ℝ (Fin (p + p))}
    (hf : IsSelfTransverseImmersion (p := p) f) (hwp : IsWhitneyPaired (p := p) f) :
    ∃ g : M → EuclideanSpace ℝ (Fin (p + p)), Continuous g ∧ Function.Injective g := by
  obtain ⟨n, P, hP, hcubes, hcones, hdp⟩ := hC M f hf hwp
  set e := EuclideanSpace.equiv (Fin (p + p)) ℝ
  have hfc : Continuous (e ∘ f) := e.continuous.comp hf.contMDiff.continuous
  obtain ⟨g, hg, hginj, -⟩ := exists_injective_of_whitneyChartPairs hW rfl hp P hfc hP hcubes
    hcones fun x y hxy h => hdp x y hxy (e.injective h)
  exact ⟨e.symm ∘ g, e.symm.continuous.comp hg, e.symm.injective.comp hginj⟩

end WhitneyInterface

end TopComb
