module

public import TopComb.ClassifyingSpaces.CircleActions.EulerComplexes

/-!
# Chapter III, Section 4. (4.24)-(4.29) for circle actions on cohomology spheres

The group is `G = S¹` and the coefficients are a field `K`. We use singular cohomology and reduce
modulo the classes that come from a point, respectively from `BG`. The class `t(X)` of the book lies
in `H^{n+1}_G(CX, X)`; here it is a class of degree `n` in `H^*_G(X)/H^*(BG)`. The orientations of
`X` and of `X^G` are nonzero reduced classes `x` of degree `n` and `u` of degree `r`.

The structure `SphereAction K X n r` contains the hypotheses of the book: `X` and `X^G` have the
cohomology of `Sⁿ` and `Sʳ`, and the localization theorem holds for `X^G ⊆ X`. The last condition
follows from the others for `S¹`-complexes of finite dimension and finite orbit type, if `K` has
characteristic zero. If `X^G` is empty, that is `r = -1`, the condition is that a power of
`t ∈ H²_G(X)` is zero, and the Euler class lies in `H^{n+1}(BG)`.
-/

@[expose] public section

noncomputable section

open Set MulAction
open TopComb TopComb.CircleBorel TopComb.CircleEuler TopComb.CircleNumeration

namespace TomDieck

variable {K : Type} [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Circle X] [MulAction Circle Y] [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
  {n r : ℕ}

section Complexes

variable [CharZero K] (L : GCWComplex Circle (univ : Set X)) {d : ℕ}
  (hd : L.skeletonLT d = univ)
  (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite)

include L hd hfin

/-- **The standing hypotheses of (4.24)-(4.29)** (p. 203) hold for an `S¹`-complex `X` of finite
dimension and finite orbit type such that `X` and `X^G` have the cohomology of spheres. -/
theorem sphere_hypotheses_III_4_circle (hX : IsSphere K X n)
    (hF : IsSphere K (fixedSetSubMulAction Circle X) r) : SphereAction K X n r :=
  sphereAction_of_complex L K hd hfin hX hF

/-- **The standing hypotheses for** `r = -1` (p. 203): if an `S¹`-complex of finite dimension and
finite orbit type has no fixed points, then a power of `t ∈ H²_G(X; K)` is zero. -/
theorem sphere_hypotheses_III_4_circle_free (hF : fixedPoints Circle X = ∅) :
    ∃ k, baseClass K X ^ k = 0 :=
  exists_baseClass_pow_eq_zero_of_complex L K hd hfin hF

end Complexes

section Fixed

/-- **Proposition (4.24)** (p. 203) for `G = S¹`: if `X` and `X^G` have the cohomology of spheres of
the same dimension, then the inclusion `X^G ⊆ X` induces an isomorphism of the cohomology groups in
every degree. -/
theorem proposition_III_4_24_circle (h : SphereAction K X n n) (i : ℕ) :
    Function.Bijective (ordinaryPull (K := K) (fixedInclusion X) i) :=
  h.bijective_restriction i

variable (hX : SphereAction K X n r) (hY : SphereAction K Y n r)
  {x : Reduced K X n} (hx : x ≠ 0) {y : Reduced K Y n} (hy : y ≠ 0)
  {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0)
  {v : Reduced K (fixedSetSubMulAction Circle Y) r} (hv : v ≠ 0) (f : EquivariantMap Circle X Y)

/-- **Display (4.25)** (p. 203) for `G = S¹`: `i^* t(X) = e(X, X^G) t(X^G)` with a unique class
`e(X, X^G) ∈ H^{n-r}(BG)`. -/
theorem display_III_4_25_circle :
    reducedBorelPull (fixedInclusion X) n (hX.sphere.thom hX.nonempty x) =
        baseAction (Nat.sub_add_cancel hX.le) (euler hX x hu)
          (hX.fixed.thom hX.nonempty_fixed u) ∧
      ∀ e : BaseGroup K (n - r),
        reducedBorelPull (fixedInclusion X) n (hX.sphere.thom hX.nonempty x) =
          baseAction (Nat.sub_add_cancel hX.le) e (hX.fixed.thom hX.nonempty_fixed u) →
        e = euler hX x hu :=
  ⟨euler_spec hX x hu, fun _ he ↦ eq_euler hX x hu he⟩

include hx in
/-- **Lemma (4.26)** (p. 203) for `G = S¹`: the Euler class `e(X, X^G)` is not zero. In particular
`n - r` is even. -/
theorem lemma_III_4_26_circle : euler hX x hu ≠ 0 ∧ Even (n - r) :=
  ⟨euler_ne_zero hX hx hu, hX.even_sub⟩

/-- **Display (4.28)** (p. 203) for `G = S¹`: `d(f^G) e(Y, Y^G) = d(f) e(X, X^G)`. -/
theorem display_III_4_28_circle :
    hX.fixed.degree hu v (fixedEquivariant f) • euler hY y hv =
      hX.sphere.degree hx y f • euler hX x hu :=
  degree_formula hX hY hx hu hv f

include hY hy hv in
/-- **Display (4.29)** (p. 204) for `G = S¹`: `d(f^G) ≠ 0` if and only if `d(f) ≠ 0`. -/
theorem display_III_4_29_circle :
    hX.fixed.degree hu v (fixedEquivariant f) ≠ 0 ↔ hX.sphere.degree hx y f ≠ 0 :=
  degree_ne_zero_iff hX hY hx hu hv f hy

end Fixed

section Free

variable (hX : IsSphere K X n) (hY : IsSphere K Y n) (htX : ∃ k, baseClass K X ^ k = 0)
  (htY : ∃ k, baseClass K Y ^ k = 0) {x : Reduced K X n} (hx : x ≠ 0) {y : Reduced K Y n}
  (f : EquivariantMap Circle X Y)

/-- **Display (4.25)** (p. 203) for `G = S¹` and `r = -1`: the Euler class in `H^{n+1}(BG)` of the
class of `x ∈ Hⁿ(X)` is `c · w`, where `w ∈ H^{n-1}(BG)` is the unique class whose pullback to
`H^{n-1}_G(X)` is the image of `x` under the connecting map of the Gysin sequence. -/
theorem display_III_4_25_circle_free (x : OrdinaryGroup K X n) :
    ∃! w : BaseGroup K (n - 1),
      basePull K X (n - 1) w = gysinDelta K X n (n - 1) (hX.succ_eq htX) x ∧
      hX.freeEuler htX (Submodule.Quotient.mk x) =
        cupRight (ModuleCat.of K K) (circleChern K) (n - 1) (n + 1) (hX.succ_eq htX).symm w := by
  obtain ⟨w, hw⟩ := (hX.bijective_basePull htX (n - 1) (hX.succ_eq htX)).2
    (gysinDelta K X n (n - 1) (hX.succ_eq htX) x)
  exact ⟨w, ⟨hw, hX.freeEuler_spec htX hw⟩, fun w' hw' ↦
    (hX.bijective_basePull htX (n - 1) (hX.succ_eq htX)).1 (hw'.1.trans hw.symm)⟩

include hx in
/-- **Lemma (4.26)** (p. 203) for `G = S¹` and `r = -1`: the Euler class in `H^{n+1}(BG)` is not
zero, and its pullback to `H^{n+1}_G(X)` is zero. In particular `n` is odd. -/
theorem lemma_III_4_26_circle_free :
    hX.freeEuler htX x ≠ 0 ∧ basePull K X (n + 1) (hX.freeEuler htX x) = 0 ∧ Odd n :=
  ⟨hX.freeEuler_ne_zero htX hx, hX.basePull_freeEuler htX x, hX.odd htX⟩

/-- **Display (4.28)** (p. 203) for `G = S¹` and `r = -1`, with `d(f^G) = 1`:
`e(Y, ∅) = d(f) e(X, ∅)`. -/
theorem display_III_4_28_circle_free (y : Reduced K Y n) :
    hY.freeEuler htY y = hX.degree hx y f • hX.freeEuler htX x :=
  hX.freeEuler_degree htX hY htY hx y f

include hY htY in
/-- **Display (4.29)** (p. 204) for `G = S¹` and `r = -1`: `d(f) ≠ 0`. It suffices that a power of
`t` is zero for the target `Y`. -/
theorem display_III_4_29_circle_free (hy : y ≠ 0) : hX.degree hx y f ≠ 0 :=
  hX.degree_ne_zero hY htY hx hy f

end Free

end TomDieck
