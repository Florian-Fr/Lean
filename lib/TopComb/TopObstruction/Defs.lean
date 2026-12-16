module

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Top-dimensional obstruction theory: conventions

The definitions of the obstruction theory for maps from an `(m + 1)`-dimensional simplicial
complex to `V ∖ 0`, where `V` is a real vector space of dimension `m + 1` with a fixed basis `b`.
Faces are read as ordered tuples of vertices, and cochains as integer functions on such tuples,
so no orientation of faces has to be chosen.

* `hcoord b P`, `vcoord b w`: homogeneous coordinates `(1, P)` of a point and `(0, w)` of a
  direction, in the coordinates of `b`;
* `hdet b Y`: the orientation of `m + 2` points `Y i`, the determinant of their homogeneous
  coordinates; it equals `det_b (Y 1 - Y 0, …, Y (m + 1) - Y 0)`;
* `rdet b w Q`: the determinant of the homogeneous coordinates of a direction `w` and `m + 1`
  points `Q i`;
* `bary b z`: barycentric coordinates of the standard simplex in `V` centred at `0`, whose
  vertices are `-(1/(m+2)) ∑ bᵢ` and the points `bᵢ - (1/(m+2)) ∑ bⱼ`; `simplexInt b` is its
  interior;
* `chart b x z`: the affine chart of the ordered face `x` of a complex on the vertex set `U`,
  sending the standard simplex onto the face, its `i`-th vertex to `x i`;
* `obs b Φ x`: the obstruction cochain, the Brouwer degree of `Φ ∘ chart b x` on `simplexInt b`
  at `0`;
* `RayHits w Q`: the open ray `ℝ_{>0} w` meets the relative interior of the simplex `Q`;
* `ray b y w`: the ray cochain of the vertex values `y`, `-[ℝ_{>0} w meets y ∘ z] · sign rdet`;
* `cobdry e`: the simplicial coboundary `(δ e) x = ∑ⱼ (-1)ʲ e (x ∘ succAbove j)`;
* `linMap y`: the linear map `p ↦ ∑ᵤ p u • y u` on `U → ℝ`, simplexwise linear with vertex
  values `y`.

With these conventions the facet identity reads `obs b (linMap y) x = cobdry (ray b y w) x` for
generic `y` and `w ≠ 0`, with no sign depending on the dimension; `hdet_three_points` and
`rdet_facet_example` below check the two determinant identities behind it on a triangle.
-/

noncomputable section

open Finset TauCeti

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

/-- Homogeneous coordinates `(1, P)` of a point `P`, in the coordinates of `b`. -/
def hcoord (b : Module.Basis (Fin (m + 1)) ℝ V) (P : V) : Fin (m + 2) → ℝ :=
  Matrix.vecCons 1 fun i => b.repr P i

/-- Homogeneous coordinates `(0, w)` of a direction `w`, in the coordinates of `b`. -/
def vcoord (b : Module.Basis (Fin (m + 1)) ℝ V) (w : V) : Fin (m + 2) → ℝ :=
  Matrix.vecCons 0 fun i => b.repr w i

/-- The orientation of `m + 2` points: the determinant of their homogeneous coordinates. -/
def hdet (b : Module.Basis (Fin (m + 1)) ℝ V) (Y : Fin (m + 2) → V) : ℝ :=
  Matrix.det (Matrix.of fun i => hcoord b (Y i))

/-- The determinant of the homogeneous coordinates of a direction `w` followed by `m + 1`
points `Q i`. -/
def rdet (b : Module.Basis (Fin (m + 1)) ℝ V) (w : V) (Q : Fin (m + 1) → V) : ℝ :=
  Matrix.det (Matrix.of (Matrix.vecCons (vcoord b w) fun i => hcoord b (Q i)))

/-- Barycentric coordinates of the standard simplex centred at `0`. -/
def bary (b : Module.Basis (Fin (m + 1)) ℝ V) (z : V) : Fin (m + 2) → ℝ :=
  Matrix.vecCons (1 / (m + 2) - ∑ i, b.repr z i) fun i => 1 / (m + 2) + b.repr z i

/-- The interior of the standard simplex. -/
def simplexInt (b : Module.Basis (Fin (m + 1)) ℝ V) : Set V :=
  {z | ∀ i, 0 < bary b z i}

variable {U : Type*} [DecidableEq U]

/-- The affine chart of the ordered face `x`: the point of the face with barycentric
coordinates `bary b z`. -/
def chart (b : Module.Basis (Fin (m + 1)) ℝ V) (x : Fin (m + 2) → U) (z : V) : U → ℝ :=
  fun u => ∑ i, if x i = u then bary b z i else 0

/-- The obstruction cochain of `Φ` on the ordered `(m + 1)`-face `x`. -/
def obs [FiniteDimensional ℝ V] (b : Module.Basis (Fin (m + 1)) ℝ V) (Φ : (U → ℝ) → V)
    (x : Fin (m + 2) → U) : ℤ :=
  brouwerDegree (fun z => Φ (chart b x z)) (simplexInt b) 0

/-- The open ray `ℝ_{>0} w` meets the relative interior of the simplex with vertices `Q`. -/
def RayHits (w : V) (Q : Fin (m + 1) → V) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ μ : Fin (m + 1) → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
    ∑ i, μ i • Q i = t • w

/-- `0` lies in the interior of the simplex with vertices `Y`. -/
def Inside (Y : Fin (m + 2) → V) : Prop :=
  ∃ α : Fin (m + 2) → ℝ, (∀ i, 0 < α i) ∧ ∑ i, α i = 1 ∧ ∑ i, α i • Y i = 0

/-- The ray cochain of the vertex values `y` and the direction `w` on ordered `m`-faces. -/
def ray (b : Module.Basis (Fin (m + 1)) ℝ V) (y : U → V) (w : V) (z : Fin (m + 1) → U) : ℤ := by
  classical
  exact if RayHits w (fun i => y (z i)) then -(SignType.sign (rdet b w fun i => y (z i)) : ℤ)
    else 0

/-- The simplicial coboundary on ordered faces. -/
def cobdry {k : ℕ} (e : (Fin (k + 1) → U) → ℤ) (x : Fin (k + 2) → U) : ℤ :=
  ∑ j : Fin (k + 2), (-1) ^ (j : ℕ) * e (x ∘ j.succAbove)

/-- The linear map on `U → ℝ` with values `y u` at the vertices. -/
def linMap [Fintype U] (y : U → V) (p : U → ℝ) : V :=
  ∑ u, p u • y u

/-! ## Two determinant identities on a triangle -/

/-- The standard triangle `(0, e₀, e₁)` is positively oriented. -/
theorem hdet_three_points :
    hdet (Pi.basisFun ℝ (Fin 2)) ![0, Pi.single 0 1, Pi.single 1 1] = 1 := by
  have h : (Matrix.of fun i => hcoord (Pi.basisFun ℝ (Fin 2))
      (![0, Pi.single 0 1, Pi.single 1 1] i)) = !![1, 0, 0; 1, 1, 0; 1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hcoord]
  rw [hdet, h, Matrix.det_fin_three]
  norm_num

/-- The facet identity's determinant step on a triangle: for `w = ∑ βᵢ Yᵢ` with `∑ βᵢ = 0`,
the ray determinant of the facet opposite to `Y 1` is `(-1)¹ β₁ hdet Y`. Here
`Y = (0, e₀, e₁)`, `w = e₀ + e₁ = -2·Y 0 + Y 1 + Y 2`, so `β₁ = 1`. -/
theorem rdet_facet_example :
    rdet (Pi.basisFun ℝ (Fin 2)) (Pi.single 0 1 + Pi.single 1 1) ![0, Pi.single 1 1] =
      (-1) ^ 1 * 1 * hdet (Pi.basisFun ℝ (Fin 2)) ![0, Pi.single 0 1, Pi.single 1 1] := by
  rw [hdet_three_points]
  have h : (Matrix.of (Matrix.vecCons
      (vcoord (Pi.basisFun ℝ (Fin 2)) (Pi.single 0 1 + Pi.single 1 1))
      fun i => hcoord (Pi.basisFun ℝ (Fin 2)) (![0, Pi.single 1 1] i))) =
      !![0, 1, 1; 1, 0, 0; 1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hcoord, vcoord]
  rw [rdet, h, Matrix.det_fin_three]
  norm_num

end TopComb.TopObstruction
