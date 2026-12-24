module

public import TopComb.ClassifyingSpaces.CircleActions.CohomologySpheres

/-!
# Chapter III, Section 4. Thom classes and degrees for circle actions on cohomology spheres

The group is `G = S¹` and the coefficients are a field `K`. We use singular cohomology and reduce
modulo the classes that come from a point, respectively from `BG`. The class `t(X)` of the book lies
in `H^{n+1}_G(CX, X)`; here it is a class of degree `n` in `H^*_G(X)/H^*(BG)`.
-/

@[expose] public section

noncomputable section

open MulAction
open TopComb TopComb.CircleBorel TopComb.CircleEuler

namespace TomDieck

variable {K : Type} [Field K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Circle X] [MulAction Circle Y] [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
  {n r : ℕ}

/-- **The Thom class** `t(X)` (p. 203) of a cohomology sphere with a fixed point: every reduced
class of degree `n` of the fibre has a unique extension to the Borel construction, and for a nonzero class
the extension is a basis of the reduced Borel cohomology as a module over `H^*(BG)`. -/
theorem thom_class_III_4_circle (h : IsSphere K X n) (hX : (fixedPoints Circle X).Nonempty)
    {x : Reduced K X n} (hx : x ≠ 0) :
    (∃! z, reducedFiber K X n z = x) ∧ reducedFiber K X n (h.thom hX x) = x ∧
      ∀ {a c : ℕ} (hac : a + n = c),
        Function.Bijective fun e : BaseGroup K a ↦ baseAction hac e (h.thom hX x) :=
  ⟨⟨h.thom hX x, h.reducedFiber_thom hX x, fun _ hz ↦ h.eq_thom hX hz⟩, h.reducedFiber_thom hX x,
    h.bijective_baseAction hX fun he ↦ hx ((h.thom hX).map_eq_zero_iff.1 he)⟩

/-- **Display (4.27)** (p. 203) for `G = S¹`: `f^* t(Y) = d(f) t(X)` and
`f^* t(Y^G) = d(f^G) t(X^G)`. -/
theorem display_III_4_27_circle (hX : IsSphere K X n) (hY : IsSphere K Y n)
    (hX' : IsSphere K (fixedSetSubMulAction Circle X) r)
    (hY' : IsSphere K (fixedSetSubMulAction Circle Y) r)
    (pX : (fixedPoints Circle X).Nonempty) (pY : (fixedPoints Circle Y).Nonempty)
    (qX : (fixedPoints Circle (fixedSetSubMulAction Circle X)).Nonempty)
    (qY : (fixedPoints Circle (fixedSetSubMulAction Circle Y)).Nonempty)
    {x : Reduced K X n} (hx : x ≠ 0) (y : Reduced K Y n)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0)
    (v : Reduced K (fixedSetSubMulAction Circle Y) r) (f : EquivariantMap Circle X Y) :
    reducedBorelPull f n (hY.thom pY y) = hX.degree hx y f • hX.thom pX x ∧
      reducedBorelPull (fixedEquivariant f) r (hY'.thom qY v) =
        hX'.degree hu v (fixedEquivariant f) • hX'.thom qX u := by
  constructor
  · rw [hX.thom_natural pX, hX.degree_spec hx, map_smul]
  · rw [hX'.thom_natural qX, hX'.degree_spec hu, map_smul]

end TomDieck
