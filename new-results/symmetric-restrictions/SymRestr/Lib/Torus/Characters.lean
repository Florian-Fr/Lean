module

public import TopComb.Cohomology.BorelDimension.TorusWeights
public import TopComb.ChernClasses.Projective

/-!
# Equivariant maps to sums of characters of a torus

Let the torus `T = (S¹)ˢ` act on a space `P` with orbit space `B`, classified by an equivariant map
`P → ET`, and let `w₁, …, w_r ∈ ℤˢ`. If there are maps `F_l : P → ℂ` with
`F_l (t x) = t^{w_l} F_l (x)` and without a common zero, the class of `∏_l ∑_j w_{l j} x_j` in
`H^*(BT; K) = K[x₁, …, x_s]` is mapped to zero in `H^*(B; K)`.

* `SymRestr.torusRingEquiv_weight`: the class of the character `t ↦ ∏_j t_j^{w_j}` is the linear
  form `∑_j w_j x_j`;
* `SymRestr.classify_weights_eq_zero`: the vanishing of the product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti TopComb TopComb.TorusWeights

namespace SymRestr

variable {s : ℕ}

theorem coe_char (w : Fin s → ℤ) (t : Fin s → Circle) :
    (char w t : ℂ) = ∏ j, (t j : ℂ) ^ w j := by
  have h : char w t = ∏ j, t j ^ w j := TopComb.Cech.torusChar_apply w t
  rw [h]
  refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun j _ ↦ ?_)
  exact Circle.coe_zpow _ _

variable (K : Type) [Field K]

/-- In `H^*(BT; K) = K[x₁, …, x_s]` the class of a character is the linear form of its weight. -/
theorem torusRingEquiv_weight (w : Fin s → ℤ) :
    torusRingEquiv K s (∑ j, (w j : K) • MvPolynomial.X j) =
      cohomologyOf 2 (characterChern K (char w)) := by
  rw [characterChern_char, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, torusRingEquiv_X, ← map_smul, Int.cast_smul_eq_zsmul]

/-- The product of the classes of characters is the product of their linear forms. -/
theorem torusRingEquiv_prod_weight {r : ℕ} (w : Fin r → Fin s → ℤ) :
    torusRingEquiv K s (∏ l, ∑ j, (w l j : K) • MvPolynomial.X j) =
      cohomologyOf (2 * r) (Volovikov.cupProd (TopCat.of (MilnorJoin.Base (Fin s → Circle))) 2 r
        fun l ↦ characterChern K (char (w l))) := by
  induction r with
  | zero => exact (map_one _).trans cohomologyOf_one.symm
  | succ r ih =>
    rw [Fin.prod_univ_succ, map_mul, torusRingEquiv_weight, ih fun l ↦ w l.succ,
      cohomologyOf_mul (show 2 + 2 * r = 2 * (r + 1) by ring)]
    rfl

section Vanishing

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The invariant open set where a function that transforms by a character does not vanish. -/
def nonvanishing (χ : G →ₜ* Circle) (F : C(X, ℂ)) (hF : ∀ (g : G) x, F (g • x) = χ g * F x) :
    SubMulAction G X where
  carrier := {x | F x ≠ 0}
  smul_mem' g x hx := by
    change F (g • x) ≠ 0
    rw [hF]
    exact mul_ne_zero (Circle.coe_ne_zero _) hx

/-- The class of a character vanishes on the Borel construction of the nonvanishing set of a
function that transforms by this character. -/
theorem basePull_nonvanishing (χ : G →ₜ* Circle) (F : C(X, ℂ))
    (hF : ∀ (g : G) x, F (g • x) = χ g * F x) :
    JoinBorel.basePull K (nonvanishing χ F hF) 2 (characterChern K χ) = 0 := by
  let f : C(nonvanishing χ F hF, Circle) :=
    ⟨fun x ↦ ⟨unitVector (F x), mem_sphere_zero_iff_norm.2 (norm_unitVec x.2)⟩,
      (continuous_unitVec (F.continuous.comp continuous_subtype_val) fun x ↦ x.2).subtype_mk _⟩
  refine JoinBorel.basePull_characterChern_eq_zero K χ f fun g x ↦ Circle.ext ?_
  change unitVector (F (g • x.1)) = χ g * unitVector (F x)
  rw [hF]
  exact unitVec_circle_smul (χ g) (F x)

/-- The map `B → (EG × X)/G` from the orbit space `B` of a `G`-space `X` with an equivariant map
`X → EG`. -/
def toBorel [ContinuousConstSMul G X] {B : Type} [TopologicalSpace B] {p : C(X, B)}
    (hp : IsOrbitSpaceMap G p) (θ : C(X, MilnorJoin G)) (hθ : ∀ (g : G) x, θ (g • x) = g • θ x) :
    C(B, JoinBorel.Space G X) :=
  hp.lift ((⟨Quotient.mk _, continuous_quotient_mk'⟩ :
    C(MilnorJoin G × X, JoinBorel.Space G X)).comp (θ.prodMk (.id X))) fun g x ↦
      Quotient.sound ⟨g, Prod.ext (hθ g x).symm rfl⟩

theorem proj_comp_toBorel [ContinuousConstSMul G X] {B : Type} [TopologicalSpace B] {p : C(X, B)}
    (hp : IsOrbitSpaceMap G p) (θ : C(X, MilnorJoin G)) (hθ : ∀ (g : G) x, θ (g • x) = g • θ x) :
    (JoinBorel.proj G X).comp (toBorel hp θ hθ) = hp.classify θ hθ := by
  refine ContinuousMap.ext fun b ↦ ?_
  obtain ⟨x, rfl⟩ := hp.surjective b
  rw [ContinuousMap.comp_apply, toBorel, hp.lift_apply, hp.classify_apply]
  rfl

end Vanishing

/-- **Vanishing of the product of the weights.** Let the torus act on `X` with orbit map
`p : X → B`, classified by `θ : X → ET`, and let `F_l : X → ℂ` be continuous functions of weights
`w_l` without a common zero. Then the class of `∏_l ∑_j w_{l j} x_j` in the cohomology of `BT`
vanishes on `B`. -/
theorem classify_weights_eq_zero {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction (Fin s → Circle) X] [ContinuousConstSMul (Fin s → Circle) X] {p : C(X, B)}
    (hp : IsOrbitSpaceMap (Fin s → Circle) p) (θ : C(X, MilnorJoin (Fin s → Circle)))
    (hθ : ∀ (g : Fin s → Circle) x, θ (g • x) = g • θ x) {r : ℕ} (w : Fin r → Fin s → ℤ)
    (F : Fin r → C(X, ℂ)) (hF : ∀ l (t : Fin s → Circle) x,
      F l (t • x) = (∏ j, (t j : ℂ) ^ w l j) * F l x)
    (h0 : ∀ x, ∃ l, F l x ≠ 0) :
    cohomologyRingMap (TopCat.ofHom (hp.classify θ hθ))
      (torusRingEquiv K s (∏ l, ∑ j, (w l j : K) • MvPolynomial.X j)) = 0 := by
  have hF' (l : Fin r) (t : Fin s → Circle) (x : X) :
      F l (t • x) = char (w l) t * F l x := by rw [coe_char, hF]
  have h := JoinBorel.cupProd_eq_zero_of_cover (K := K) (G := Fin s → Circle) (X := X)
    (fun l ↦ nonvanishing (char (w l)) (F l) (hF' l))
    (fun l ↦ isOpen_ne_fun (F l).continuous continuous_const) h0
    (fun l ↦ characterChern K (char (w l))) fun l ↦ basePull_nonvanishing K _ _ _
  rw [torusRingEquiv_prod_weight, cohomologyRingMap_of, ← proj_comp_toBorel hp θ hθ]
  refine (congrArg _ ((cohomologyMap_comp (TopCat.ofHom (toBorel hp θ hθ))
    (TopCat.ofHom (JoinBorel.proj _ X)) _ _).trans ?_)).trans (map_zero _)
  exact (congrArg _ h).trans (map_zero _)

end SymRestr
