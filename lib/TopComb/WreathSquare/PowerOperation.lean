module

public import TopComb.WreathSquare.Cohomology
public import TopComb.WreathSquare.Diagonal
public import TopComb.Cohomology.DoubleCover.Norm
public import TopComb.Cohomology.ModTwo.CrossSquare

@[expose] public section

/-!
# The power operation `P : Hʲ(X) → H²ʲ((X × X × S^k)/±)`

For a class `a ∈ Hʲ(X; 𝔽₂)` let `P(a) = WreathSquare.powerOp k a` be the norm, for the double cover
`X × X × S^k → WreathSquare X k`, of the pullback of `a` along the first coordinate. This is the
operation of Steenrod's construction of the squares, on the skeleton `ℝP^k` of `ℝP^∞`.

* `pull_fibre_powerOp`: `P(a)` restricts to `a × a` on every fibre `X × X`;
  `pull_mk_powerOp` is the same statement for the double cover.
* `pull_mapOdd_powerOp`, `pull_map_powerOp`, `pull_mapSphere_powerOp`, `pull_inclusion_powerOp`:
  naturality in `X` and in `k`.
* `powerOp_add`: `P(a + b) = P(a) + P(b) + tr(a × b)`, with the transfer of the double cover.

Source: P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.
-/

noncomputable section

namespace TopComb.WreathSquare

open Height Height.DoubleCover Topology Examples
open TopComb.Postnikov (pull pull_comp)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k l j : ℕ}

/-- The first coordinate `X × X × S^k → X`. -/
def Cover.first : C(Cover X k, X) := (ContinuousMap.fst : C(X × X, X)).comp Cover.toProd

@[simp] theorem Cover.first_apply (x y : X) (s : Sphere k) :
    Cover.first ((x, y, s) : Cover X k) = x := rfl

theorem Cover.first_comp_deck : (Cover.first (X := X) (k := k)).comp
    (deck isQuotientCoveringMap_mk (-1)) = (ContinuousMap.snd : C(X × X, X)).comp Cover.toProd :=
  rfl

/-- **The power operation** `P : Hʲ(X; 𝔽₂) → H²ʲ(WreathSquare X k; 𝔽₂)`: the norm of the pullback
of a class along the first coordinate `X × X × S^k → X`. -/
def powerOp (k : ℕ) {j : ℕ} (a : H X j) : H (WreathSquare X k) (2 * j) :=
  norm isQuotientCoveringMap_mk j (pull Cover.first R j a)

/-- The pullback of `P(a)` to `X × X × S^k` is the pullback of `a × a`. -/
theorem pull_mk_powerOp (a : H X j) : pull mk R (2 * j) (powerOp k a) =
    pull (Cover.toProd (X := X) (k := k)) R (2 * j) (cross (two_mul j).symm a a) := by
  rw [powerOp, pull_norm, ← pull_comp, Cover.first_comp_deck, cross, pull_cup, ← pull_comp,
    ← pull_comp]
  rfl

/-- **The restriction of `P(a)` to a fibre `X × X` is `a × a`.** -/
@[simp] theorem pull_fibre_powerOp (s : Sphere k) (a : H X j) :
    pull (fibre X s) R (2 * j) (powerOp k a) = cross (two_mul j).symm a a := by
  rw [fibre_eq_comp, pull_comp, pull_mk_powerOp, ← pull_comp]
  exact Postnikov.pull_id _

/-- **Naturality** of the power operation, for a map `X → Y` and an odd map `S^k → S^l`. -/
@[simp] theorem pull_mapOdd_powerOp (g : C(X, Y)) (ι : C(Sphere k, Sphere l))
    (hι : ∀ s, ι (-s) = -ι s) (a : H Y j) :
    pull (mapOdd g ι hι) R (2 * j) (powerOp l a) = powerOp k (pull g R j a) := by
  rw [powerOp, powerOp, ← norm_natural isQuotientCoveringMap_mk isQuotientCoveringMap_mk
    (Cover.map g ι) (mapOdd g ι hι) (fun p ↦ (mapOdd_mk g ι hι p.1 p.2.1 p.2.2).symm)
    (Cover.map_neg_one_smul g hι), ← pull_comp, ← pull_comp]
  rfl

@[simp] theorem pull_map_powerOp (g : C(X, Y)) (a : H Y j) :
    pull (map g) R (2 * j) (powerOp k a) = powerOp k (pull g R j a) := pull_mapOdd_powerOp g _ _ a

@[simp] theorem pull_mapSphere_powerOp (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s)
    (a : H X j) : pull (mapSphere X ι hι) R (2 * j) (powerOp l a) = powerOp k a := by
  rw [mapSphere, pull_mapOdd_powerOp, Postnikov.pull_id]

@[simp] theorem pull_inclusion_powerOp (a : H X j) :
    pull (inclusion X k) R (2 * j) (powerOp (k + 1) a) = powerOp k a :=
  pull_mapSphere_powerOp _ equator_neg a

/-- **The power operation on a sum**: `P(a + b) = P(a) + P(b) + tr(a × b)`, with the transfer of the
double cover `X × X × S^k → WreathSquare X k`. -/
theorem powerOp_add (a b : H X j) : powerOp k (a + b) = powerOp k a + powerOp k b +
    transfer isQuotientCoveringMap_mk (2 * j)
      (pull (Cover.toProd (X := X) (k := k)) R (2 * j) (cross (two_mul j).symm a b)) := by
  rw [powerOp, map_add, norm_add, ← pull_comp, Cover.first_comp_deck, cross, pull_cup, ← pull_comp,
    ← pull_comp]
  rfl

@[simp] theorem powerOp_zero : powerOp k (0 : H X j) = 0 := by
  rw [powerOp, map_zero, DoubleCover.norm_zero]

end TopComb.WreathSquare
