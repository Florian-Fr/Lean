module

public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.Topology.PL.Map

@[expose] public section

/-!
# The `r = 2` local theorems: vocabulary, interfaces, inputs

This file fixes the statements of the `r = 2` local disjunction and local realization theorems in
the cube model of the globalization, with the pairing (P-fix) in which the component `F₀` is the
fixed one.

## Contents

* **Vocabulary** (`TopComb.MW.R2.Cube`, `CubeBd`, `OffDiag2`, `IsProperMap`, …): copies of the
  vocabulary of the globalization (`TopComb.MW.Global`) specialized to `r = 2` and written for a
  pair of maps instead of a `Fin 2`-indexed family. The adapters to the `Fin r`-indexed statements
  are in `TopComb.MW.R2.Interface`.
* **The target statements** `TopComb.MW.R2.LocalDisjunction2Stmt` and
  `TopComb.MW.R2.LocalRealization2Stmt`, in which the component `F₀` is the fixed one.
* **`AgreeAlong`**: "`G` is a homotopy from `A` to `B` in `Z` whose restriction to the boundary
  sphere is the given boundary homotopy `β`". This is the "agree along" relation of [Sk17 §3],
  in unbundled form.
* **Inputs**, as explicit `Prop`s, proved by theorems of other packages (they are library
  statements, not citations of the literature):
  * `TopComb.MW.R2.ZeemanU1Stmt` (`TopComb.MW.R2.Unknot`): unknotting of a proper PL ball pair in
    codimension `≥ 3`, cube model, returning a homeomorphism of the cube that preserves the
    boundary;
  * `TopComb.MW.R2.FrInjProdStmt`, `TopComb.MW.R2.FrOntoProdStmt` (`TopComb.MW.R2.Freudenthal`):
    Freudenthal injectivity and surjectivity of `Σ^p : π_q(S^{c−1}) → π_{p+q}(S^{p+c−1})`, in
    the relative "product" form in which the local theorems use them.

## The product form of Freudenthal

For `h : [-1,1]^q → ℝ^c` the *product map* is `prod h (x, s) = (−x, h s)` on
`[-1,1]^p × [-1,1]^q`. If `h ≠ 0` on `∂[-1,1]^q`, then `prod h ≠ 0` on the boundary sphere of the
product cube, and its class there is the `p`-fold suspension of the class of `h|∂`
(`TopComb.Homotopy.Freudenthal.Radial`). So:

* injectivity of `Σ^p` (for `q + 3 ≤ 2c`) says: if `prod h|∂` extends over the product cube into
  `ℝ^{p+c} − 0`, then `h|∂` extends over `[-1,1]^q` into `ℝ^c − 0` (`FrInjProdStmt`);
* surjectivity of `Σ^p` (for `q + 3 ≤ 2c`) says: every extension `Θ` of `prod h|∂` agrees, along
  the straight-line boundary homotopy, with `prod h₁` for some `h₁` with `h₁ = h` on
  `∂[-1,1]^q` (`FrOntoProdStmt`).

These are the forms in which the local theorems use the Freudenthal suspension theorem
(`sphereSuspensionIter_injective`, `sphereSuspensionIter_surjective`), transferred to the join
model by `equatorSuspension_eq_iterate` and to the product form by the comparison above. That
bridge is in the homotopy library (`TopComb.Homotopy.Freudenthal.Product`, `ProductOnto`).

## References

* [Sk17] A. Skopenkov, arXiv:1704.00143v5, Thms 1.2, 3.1.
* [Sk00] A. Skopenkov, Fund. Math. 165 (2000), Lemmas 2.1 (a), 2.2.
* [We67] C. Weber, Comment. Math. Helv. 42 (1967), Prop 1, Lemme 1.
-/

namespace TopComb.MW

namespace R2

open Set Metric

/-! ### Vocabulary -/

/-- The standard cube `[-1,1]^m` (sup norm), the model of an `m`-ball. -/
abbrev Cube (m : ℕ) : Set (Fin m → ℝ) := closedBall 0 1

/-- The boundary `∂[-1,1]^m` (empty for `m = 0`). -/
abbrev CubeBd (m : ℕ) : Set (Fin m → ℝ) := sphere 0 1

/-- `B × B − δ₂`: pairs of points of `B` that are distinct. -/
def OffDiag2 {d : ℕ} (B : Set (Fin d → ℝ)) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {y | y.1 ∈ B ∧ y.2 ∈ B ∧ y.1 ≠ y.2}

/-- A map `F : [-1,1]^m → [-1,1]^d` is *proper*: continuous, into the cube, and
`F⁻¹(∂[-1,1]^d) = ∂[-1,1]^m` (`IsProperFamily` of the globalization, one component). -/
def IsProperMap {m d : ℕ} (F : (Fin m → ℝ) → Fin d → ℝ) : Prop :=
  ContinuousOn F (Cube m) ∧ MapsTo F (Cube m) (Cube d) ∧
    ∀ u ∈ Cube m, (F u ∈ CubeBd d ↔ u ∈ CubeBd m)

/-- The images of two maps are disjoint (`RFoldFree` for `r = 2`). -/
def Disjoint2 {p q d : ℕ} (F₀ : (Fin p → ℝ) → Fin d → ℝ) (F₁ : (Fin q → ℝ) → Fin d → ℝ) :
    Prop :=
  ∀ x ∈ Cube p, ∀ s ∈ Cube q, F₀ x ≠ F₁ s

/-- The 2-point map `(x, s) ↦ (F₀ x, F₁ s)` on `[-1,1]^p × [-1,1]^q`. -/
def pair {p q d : ℕ} (F₀ : (Fin p → ℝ) → Fin d → ℝ) (F₁ : (Fin q → ℝ) → Fin d → ℝ)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (F₀ z.1, F₁ z.2)

/-- The range `WhitneyRange` of the globalization for `r = 2`: `2d ≥ p + q + max(p, q) + 3`. -/
def WhitneyRange2 (d p q : ℕ) : Prop := p + q + p + 3 ≤ 2 * d ∧ p + q + q + 3 ≤ 2 * d

/-! ### "Agree along" -/

/-- `AgreeAlong Z A B β`: there is a homotopy `G` from `A` to `B` on the closed unit ball of `E`,
with values in `Z`, whose restriction to the unit sphere at time `t` is `β t`. For `β` constant
this is "homotopic rel `∂`". This is the relation "`B` and `A` agree along `β`" of [Sk17 §3], in
unbundled form. -/
def AgreeAlong {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]
    (Z : Set T) (A B : E → T) (β : ℝ → E → T) : Prop :=
  ∃ G : ℝ → E → T,
    ContinuousOn (fun p : ℝ × E => G p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (closedBall 0 1) Z) ∧
    EqOn (G 0) A (closedBall 0 1) ∧ EqOn (G 1) B (closedBall 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, EqOn (G t) (β t) (sphere 0 1)

/-! ### The target statements (P-fix, `r = 2`) -/

/-- **Local disjunction, `r = 2`** ([Sk17 Thm 1.2], [Sk00 Lemma 2.1 (a)]).

`F₀ : [-1,1]^p → [-1,1]^d` is proper, PL and injective (the *fixed* component, injective by the Ball
package); `F₁ : [-1,1]^q → [-1,1]^d` is proper. If the 2-point map on the boundary of the product
cube extends over the product cube into `B × B − δ₂`, then `F₁` can be changed rel `∂[-1,1]^q`,
keeping it proper, so that the images become disjoint. `F₀` is kept. -/
def LocalDisjunction2Stmt (d : ℕ) : Prop :=
  ∀ p q : ℕ, WhitneyRange2 d p q → d ≤ p + q → p + 3 ≤ d →
  ∀ (F₀ : (Fin p → ℝ) → Fin d → ℝ) (F₁ : (Fin q → ℝ) → Fin d → ℝ),
    IsProperMap F₀ → IsProperMap F₁ →
    TauCeti.IsPiecewiseAffineOn F₀ (Cube p) → InjOn F₀ (Cube p) →
    (∃ G : (Fin p → ℝ) × (Fin q → ℝ) → (Fin d → ℝ) × (Fin d → ℝ),
      ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) (OffDiag2 (Cube d)) ∧
      EqOn G (pair F₀ F₁) (sphere 0 1)) →
    ∃ F₁' : (Fin q → ℝ) → Fin d → ℝ,
      IsProperMap F₁' ∧ EqOn F₁' F₁ (CubeBd q) ∧ Disjoint2 F₀ F₁'

/-- **Local realization, `r = 2`** ([Sk17 Thm 3.1], [Sk00 Lemma 2.2]).

`F₀` (fixed; proper, PL, injective) and `F₁` (proper) have disjoint images, and `Ψ` is any map of
the product cube into `B × B − δ₂` that equals the 2-point map on the boundary. Then there is a
homotopy `F_t` of `F₁`, rel `∂[-1,1]^q` and proper at every time, ending at a map disjoint from
`F₀`, such that `Ψ` and the final 2-point map agree along the 2-point maps of `(F₀, F_t)` on the
boundary. -/
def LocalRealization2Stmt (d : ℕ) : Prop :=
  ∀ p q : ℕ, WhitneyRange2 d p q → d ≤ p + q + 1 → p + 3 ≤ d → q + 3 ≤ d →
  ∀ (F₀ : (Fin p → ℝ) → Fin d → ℝ) (F₁ : (Fin q → ℝ) → Fin d → ℝ),
    IsProperMap F₀ → IsProperMap F₁ →
    TauCeti.IsPiecewiseAffineOn F₀ (Cube p) → InjOn F₀ (Cube p) → Disjoint2 F₀ F₁ →
  ∀ Ψ : (Fin p → ℝ) × (Fin q → ℝ) → (Fin d → ℝ) × (Fin d → ℝ),
    ContinuousOn Ψ (closedBall 0 1) → MapsTo Ψ (closedBall 0 1) (OffDiag2 (Cube d)) →
    EqOn Ψ (pair F₀ F₁) (sphere 0 1) →
    ∃ F : ℝ → (Fin q → ℝ) → Fin d → ℝ,
      ContinuousOn (fun z : ℝ × (Fin q → ℝ) => F z.1 z.2) (Icc 0 1 ×ˢ Cube q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperMap (F t) ∧ EqOn (F t) F₁ (CubeBd q)) ∧
      EqOn (F 0) F₁ (Cube q) ∧ Disjoint2 F₀ (F 1) ∧
      AgreeAlong (OffDiag2 (Cube d)) Ψ (pair F₀ (F 1)) (fun t => pair F₀ (F t))

/-! ### Inputs (statements proved by other packages) -/

/-- The splitting `ℝ^p × ℝ^c → ℝ^{p+c}`, `(x, y) ↦ x ++ y`. -/
def append {p c : ℕ} (x : Fin p → ℝ) (y : Fin c → ℝ) : Fin (p + c) → ℝ := Fin.append x y

/-- **Zeeman unknotting, (U1), pointwise form** (unknotting of proper ball pairs together with
its cheap pointwise consequence, with boundary preservation stated).

A proper, injective, PL map `φ : [-1,1]^p → [-1,1]^{p+c}`, `c ≥ 3`, is unknotted: some
homeomorphism `H` of the cube `[-1,1]^{p+c}` (given with its inverse `H'`), preserving the
boundary, carries `φ` to the standard inclusion `x ↦ (x, 0)`. -/
def ZeemanU1Stmt : Prop :=
  ∀ p c : ℕ, 3 ≤ c → ∀ φ : (Fin p → ℝ) → Fin (p + c) → ℝ,
    IsProperMap φ → TauCeti.IsPiecewiseAffineOn φ (Cube p) → InjOn φ (Cube p) →
    ∃ H H' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ,
      ContinuousOn H (Cube (p + c)) ∧ ContinuousOn H' (Cube (p + c)) ∧
      MapsTo H (Cube (p + c)) (Cube (p + c)) ∧ MapsTo H' (Cube (p + c)) (Cube (p + c)) ∧
      LeftInvOn H' H (Cube (p + c)) ∧ LeftInvOn H H' (Cube (p + c)) ∧
      (∀ y ∈ Cube (p + c), H y ∈ CubeBd (p + c) ↔ y ∈ CubeBd (p + c)) ∧
      ∀ x ∈ Cube p, H (φ x) = append x 0

/-- The product map `prod h (x, s) = (−x, h s)` (the map `(−x, h)` after the shear). -/
def prodMap {p q c : ℕ} (h : (Fin q → ℝ) → Fin c → ℝ) (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    (Fin p → ℝ) × (Fin c → ℝ) :=
  (-z.1, h z.2)

/-- **Freudenthal injectivity, product form** (from `sphereSuspensionIter_injective` through
`equatorSuspension_eq_iterate` and the product comparison of `TopComb.Homotopy.Freudenthal.Radial`).

Let `3 ≤ c`, `q + 3 ≤ 2c`, and `h : [-1,1]^q → ℝ^c` continuous with `h ≠ 0` on `∂[-1,1]^q`. If
`prodMap h` extends from the boundary sphere of `[-1,1]^p × [-1,1]^q` over the product cube into
`ℝ^{p+c} − 0`, then `h|∂` extends over `[-1,1]^q` into `ℝ^c − 0`. -/
def FrInjProdStmt : Prop :=
  ∀ p q c : ℕ, 3 ≤ c → q + 3 ≤ 2 * c → ∀ h : (Fin q → ℝ) → Fin c → ℝ,
    ContinuousOn h (Cube q) → (∀ s ∈ CubeBd q, h s ≠ 0) →
    (∃ E : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ),
      ContinuousOn E (closedBall 0 1) ∧ MapsTo E (closedBall 0 1) {0}ᶜ ∧
      EqOn E (prodMap h) (sphere 0 1)) →
    ∃ h' : (Fin q → ℝ) → Fin c → ℝ,
      ContinuousOn h' (Cube q) ∧ MapsTo h' (Cube q) {0}ᶜ ∧ EqOn h' h (CubeBd q)

/-- **Freudenthal surjectivity, product form** (from `sphereSuspensionIter_surjective` through
the same bridge).

Let `3 ≤ c`, `q + 3 ≤ 2c`, and `h : [-1,1]^q → ℝ^c − 0` continuous. Every map `Θ` of the product
cube into `ℝ^{p+c} − 0` that equals `prodMap h` on the boundary agrees with `prodMap h₁`, along
the straight-line boundary homotopy `prodMap ((1−t)h + t h₁)`, for some `h₁ : [-1,1]^q → ℝ^c − 0`
with `h₁ = h` on `∂[-1,1]^q`. -/
def FrOntoProdStmt : Prop :=
  ∀ p q c : ℕ, 3 ≤ c → q + 3 ≤ 2 * c → ∀ h : (Fin q → ℝ) → Fin c → ℝ,
    ContinuousOn h (Cube q) → MapsTo h (Cube q) {0}ᶜ →
    ∀ Θ : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ),
      ContinuousOn Θ (closedBall 0 1) → MapsTo Θ (closedBall 0 1) {0}ᶜ →
      EqOn Θ (prodMap h) (sphere 0 1) →
      ∃ h₁ : (Fin q → ℝ) → Fin c → ℝ,
        ContinuousOn h₁ (Cube q) ∧ MapsTo h₁ (Cube q) {0}ᶜ ∧ EqOn h₁ h (CubeBd q) ∧
        AgreeAlong {0}ᶜ Θ (prodMap h₁)
          (fun t => prodMap (fun s => (1 - t) • h s + t • h₁ s))

end R2

end TopComb.MW
