module

public import TopComb.EquivariantHomotopy.HomotopyRep.OrientationBehaviour

/-!
# Chapter II, Section 10. Orientation behaviour

The orientation behaviour (10.4) of a G-space for which `X^H` is a homotopy `(n(H) - 1)`-sphere,
with its properties on p. 169. The group `H^n(CX^H, X^H; ℤ)` is the singular cohomology of the
cone, and the sign of a translation is its determinant, so that no generator is chosen.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb MulAction ConeCohomology HomotopySphere

universe u v

variable {G : Type v} [Group G] {X Y : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {H K : Subgroup G} {n : ℕ}

/-- **Section II.10** (p. 169). For a homotopy `(n - 1)`-sphere `X` the group `H^n(CX, X; ℤ)` is
infinite cyclic, for `n ≥ 0`. -/
theorem display_II_10_4_cyclic {X : Type u} [TopologicalSpace X] (h : HasIndex X n) :
    Nonempty (ConeH X n ≃ₗ[ℤ] ℤ) := nonempty_equiv_int h

/-- **Display II(10.4)** (p. 169). The orientation behaviour `e_{X,H} : WH → {±1}`. -/
def display_II_10_4 (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (H : Subgroup G) (n : ℕ) : NormalizerQuotient H →* ℤˣ :=
  HomotopyRep.orientationBehaviour X H n

/-- **Display II(10.4)**. Translation by `w` multiplies every class, in particular each of the
two generators, by `e_{X,H}(w)`. -/
theorem display_II_10_4_generator (h : HasIndex (fixedPoints H X) n) (w : NormalizerQuotient H)
    (z : ConeH (fixedPoints H X) n) : pull (HomotopyRep.weylTranslate X H w) n z =
      (display_II_10_4 X H n w : ℤ) • z :=
  HomotopyRep.pull_weylTranslate h w z

/-- **Display II(10.4)** for empty fixed sets, the case `n(H) = 0`. -/
theorem display_II_10_4_empty [IsEmpty (fixedPoints H X)] (n : ℕ) : display_II_10_4 X H n = 1 :=
  HomotopyRep.orientationBehaviour_of_isEmpty n

/-- **Section II.10** (p. 169). `e_{X,K} ∘ c_g = e_{X,H}` for `gHg⁻¹ = K`. -/
theorem display_II_10_4_conjugate (g : G) (hK : H.map (MulAut.conj g).toMonoidHom = K) (n : ℕ) :
    (display_II_10_4 X K n).comp (HomotopyRep.weylConj g hK).toMonoidHom = display_II_10_4 X H n :=
  HomotopyRep.orientationBehaviour_weylConj g hK n

/-- **Section II.10** (p. 169). The orientation behaviour depends only on the G-homotopy type. -/
theorem display_II_10_4_homotopy (h : GHomotopyEquivalent G X Y) (H : Subgroup G) (n : ℕ) :
    display_II_10_4 X H n = display_II_10_4 Y H n :=
  HomotopyRep.orientationBehaviour_congr h H n

/-- **Section II.10** (p. 169). The isomorphism `l_g^*` is independent of the choice of `g` with
`gHg⁻¹ = K` exactly if `e_{X,H}` is trivial. -/
theorem display_II_10_4_independent (h : HasIndex (fixedPoints H X) n) (g : G)
    (hK : H.map (MulAut.conj g).toMonoidHom = K) :
    (∀ (g' : G) (hK' : H.map (MulAut.conj g').toMonoidHom = K),
      pull (HomotopyRep.conjTranslate X g' hK' : C(fixedPoints H X, fixedPoints K X)) n =
        pull (HomotopyRep.conjTranslate X g hK : C(fixedPoints H X, fixedPoints K X)) n) ↔
      display_II_10_4 X H n = 1 :=
  HomotopyRep.pull_conjTranslate_independent_iff h g hK

end TomDieck
