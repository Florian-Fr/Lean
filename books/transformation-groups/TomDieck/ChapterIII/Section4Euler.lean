module

public import TopComb.Cohomology.BorelEulerCone
public import TopComb.Cohomology.BorelEulerCompact

/-!
# Chapter III, Section 4. Euler classes and degrees of cohomology spheres

The group is cyclic of prime order and the coefficients are `𝔽_p`. We use singular cohomology,
reducing modulo constants in degree zero. For nonempty fixed sets we assume both sphere
conditions and the hypotheses of cyclic fixed point localization. When the fixed sphere is
empty the Euler class is given by the transgression into `Hⁿ⁺¹(BG)`. The finite `S`-type
hypothesis in this case follows from compactness of the target and absence of fixed points.
-/

@[expose] public section

noncomputable section

open TopComb AlgebraicTopology TopComb.BorelEuler
open TopComb.BorelCyclicDegrees (H Base ordinaryPull onFixed)
open TopComb.Volovikov.Periodicity (Cg)
open TopComb.CyclicCohomologyRing (Coh)

namespace TomDieck

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Cg p) X] [MulAction (Cg p) Y]
  [ContinuousConstSMul (Cg p) X] [ContinuousConstSMul (Cg p) Y] {n r : ℕ}

section Fixed

variable [T2Space X] [T2Space Y] (hX : SphereAction p X n r) (hY : SphereAction p Y n r)
  {x : Reduced p X n} (hx : x ≠ 0) {y : Reduced p Y n} (hy : y ≠ 0)
  {u : Reduced p (Fixed p X) r} (hu : u ≠ 0) {v : Reduced p (Fixed p Y) r} (hv : v ≠ 0)
  (f : EquivariantMap (Cg p) X Y)

/-- **Proposition (4.24)** (p. 203). For equal dimensions the inclusion of the fixed sphere
induces an isomorphism in every degree. -/
theorem proposition_III_4_24 (h : SphereAction p X n n) (i : ℕ) :
    Function.Bijective (ordinaryPull p (inclusion p X) i) :=
  h.bijective_inclusion i

/-- **Display (4.25)** (p. 203). The Thom lift in reduced Borel cohomology restricts to the
Euler class in degree `n-r` times the chosen orientation of the fixed sphere. -/
theorem display_III_4_25 :
    reducedBorelPull p (inclusion p X) n (hX.thom x) =
      external p (fixed_trivial p X) (Nat.sub_add_cancel hX.le) (euler hX x hu) u :=
  euler_spec hX x hu

/-- **Display (4.25)** on the fiberwise cone pair, modeled by the mapping cylinder of
`X_G → BG` relative to `X_G`. In relative cohomology the Thom classes have degrees `n+1`
and `r+1`. The product is the absolute-relative cup product. -/
theorem display_III_4_25_relative :
    conePull p (inclusion p X) (n + 1) (relativeThom hX x) =
      coneCup p (Fixed p X) (show n - r + (r + 1) = n + 1 by have := hX.le; omega)
        (euler hX x hu) (trivialThom p (fixed_trivial p X) r u) :=
  relativeThom_restrict hX x hu

include hx in
/-- **Lemma (4.26)** (p. 203), for the chosen nonzero orientations. -/
theorem lemma_III_4_26 : euler hX x hu ≠ 0 :=
  euler_ne_zero hX hx hu

omit [ContinuousConstSMul (Cg p) X] [ContinuousConstSMul (Cg p) Y] [T2Space X] [T2Space Y] in
/-- **Display (4.27)** (p. 203). The two degrees are the scalars of the pullbacks in top
reduced ordinary cohomology of the two spheres and of their fixed spheres. -/
theorem display_III_4_27 :
    reducedPull p f n y = degree p hX.sphere hx y f • x ∧
      reducedPull p (onFixed p f) r v = degree p hX.fixed hu v (onFixed p f) • u :=
  ⟨degree_spec p hX.sphere hx y f, degree_spec p hX.fixed hu v (onFixed p f)⟩

/-- **Display (4.27)** on the cone pairs. The ordinary degree gives the scalar for pullback
of the relative Thom class. -/
theorem display_III_4_27_relative :
    conePull p f (n + 1) (relativeThom hY y) = degree p hX.sphere hx y f • relativeThom hX x :=
  relativeThom_degree hX hY hx y f

/-- **Display (4.28)** (p. 203). The two degrees are related by the two Euler classes. -/
theorem display_III_4_28 :
    degree p hX.fixed hu v (onFixed p f) • euler hY y hv =
      degree p hX.sphere hx y f • euler hX x hu :=
  degree_formula hX hY hx hu hv f

include hY hy hv in
/-- **Display (4.29)** (p. 204), including a fixed zero-sphere. -/
theorem display_III_4_29 :
    degree p hX.fixed hu v (onFixed p f) ≠ 0 ↔ degree p hX.sphere hx y f ≠ 0 :=
  degree_ne_zero_iff hX hY hx hy hu hv f

/-- Equal oriented Euler classes give equality of the degrees modulo `p`. -/
theorem display_III_4_29_congruence (he : euler hX x hu = euler hY y hv) :
    degree p hX.fixed hu v (onFixed p f) = degree p hX.sphere hx y f :=
  degree_eq_of_euler_eq hX hY hx hu hv f he

end Fixed

section Empty

variable (hX : IsSphere p X n) (hY : IsSphere p Y n)
  {x : Reduced p X n} (hx : x ≠ 0) {y : Reduced p Y n} (hy : y ≠ 0)
  (f : EquivariantMap (Cg p) X Y)

/-- **Displays (4.25)–(4.26)** when the fixed sphere has dimension `-1`. The transgression
class in `Hⁿ⁺¹(BG)` is nonzero and vanishes upon pullback to the Borel construction. -/
theorem lemma_III_4_26_free {t : Coh p 2} (ht : t ≠ 0)
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} X) (hx : x ≠ 0) :
    freeEuler hX x ≠ 0 ∧ baseClass p X (n + 1) (freeEuler hX x) = 0 :=
  ⟨freeEuler_ne_zero hX hx ht hfin, baseClass_freeEuler hX x⟩

/-- The Euler class obtained from the bottom row of the periodic resolution is represented
by a relative class on the cone pair. -/
theorem display_III_4_25_free :
    ∃ z : Rel p X (n + 1), (conePair p X).singularCohomologyπ
      (TopComb.Volovikov.Periodicity.Fp p) (ZMod p) (TopComb.Volovikov.Periodicity.Fp p)
        (n + 1) z = coneBase p X (n + 1) (freeEuler hX x) :=
  freeEuler_relative hX x

/-- **Display (4.28)** for the empty fixed sphere, with fixed point degree one. -/
theorem display_III_4_28_free :
    freeEuler hY y = degree p hX hx y f • freeEuler hX x :=
  freeEuler_degree_formula hX hY hx y f

include hY hy in
/-- **Display (4.29)**, empty fixed sphere and target of finite `S`-type. -/
theorem display_III_4_29_free {t : Coh p 2} (ht : t ≠ 0)
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} Y) :
    degree p hX hx y f ≠ 0 :=
  degree_ne_zero_free hX hY ht hfin hx hy f

include hY hy in
/-- **Display (4.29)**, empty fixed sphere and compact Hausdorff target. -/
theorem display_III_4_29_compact [T2Space Y] [CompactSpace Y] (h : IsEmpty (Fixed p Y)) :
    degree p hX hx y f ≠ 0 :=
  degree_ne_zero_of_empty_fixed hX hY h hx hy f

end Empty

end TomDieck
