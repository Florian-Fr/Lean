module

public import TopComb.Cohomology.BorelEulerSphere

/-!
# Euler class of a cohomology sphere relative to its fixed sphere

On a trivial action the external product of a class from the base and a reduced ordinary
class descends to reduced Borel cohomology. Applying a functional to the first factor of
the Künneth decomposition detects the coefficient of a nonzero reduced class, also when
its degree is zero. For a cohomology sphere the coefficient is unique, and the restriction
of an orientation lift to the fixed set has nonzero coefficient. This is the Euler class
of tom Dieck III.(4.25)–(4.26).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum

namespace TopComb.BorelEuler

open BorelCyclicDegrees
open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] {F : Type} [TopologicalSpace F] [MulAction (Cg p) F]
  (hF : ∀ (g : Cg p) (x : F), g • x = x) {a b c : ℕ}

lemma fromFiber_unit : fromFiber p hF 0 (unitClass p F) = (Base p F).singularCohomologyZeroOne :=
  singularCohomologyMap_singularCohomologyZeroOne _

lemma action_unit (h : a + 0 = a) (u : Coh p a) :
    action p F u 0 a h (fromFiber p hF 0 (unitClass p F)) = baseClass p F a u := by
  rw [fromFiber_unit]
  exact (Base p F).singularCup_singularCohomologyZeroOne_right h _

/-- External product with a fixed coefficient, on reduced groups. -/
def external (h : a + b = c) (u : Coh p a) :
    Reduced p F b →ₗ[ZMod p] ReducedBorel p F c :=
  (constants p F b).mapQ (LinearMap.range (baseClass p F c))
    ((action p F u b c h).comp (fromFiber p hF b)) (by
      cases b with
      | zero =>
        subst c
        rw [constants, Submodule.span_le]
        rintro _ rfl
        exact ⟨u, (action_unit p hF (add_zero a) u).symm⟩
      | succ b => rw [constants]; exact bot_le)

lemma external_apply (h : a + b = c) (u : Coh p a) (x : H p (TopCat.of F) b) :
    external p hF h u (reduce p F b x) =
      reduceB p F c (action p F u b c h (fromFiber p hF b x)) := rfl

/-- The external product of base classes with a fixed reduced class. -/
def externalCoeff (h : a + b = c) (x : Reduced p F b) :
    Coh p a →ₗ[ZMod p] ReducedBorel p F c where
  toFun u := external p hF h u x
  map_add' u v := by
    obtain ⟨x, rfl⟩ := (constants p F b).mkQ_surjective x
    rw [external_apply, external_apply, external_apply]
    unfold action
    rw [map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' k u := by
    obtain ⟨x, rfl⟩ := (constants p F b).mkQ_surjective x
    rw [external_apply, external_apply, RingHom.id_apply]
    unfold action
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

lemma externalCoeff_apply (h : a + b = c) (x : Reduced p F b) (u : Coh p a) :
    externalCoeff p hF h x u = external p hF h u x := rfl

lemma external_natural {D : Type} [TopologicalSpace D] [MulAction (Cg p) D]
    (hD : ∀ (g : Cg p) (x : D), g • x = x) (f : EquivariantMap (Cg p) D F)
    (h : a + b = c) (u : Coh p a) (x : Reduced p F b) :
    reducedBorelPull p f c (external p hF h u x) =
      external p hD h u (reducedPull p f b x) := by
  obtain ⟨x, rfl⟩ := (constants p F b).mkQ_surjective x
  rw [external_apply, reducedBorelPull_apply, borelPull_action, borelPull_fromFiber p hD hF,
    reducedPull_apply, external_apply]

/-- Extract a reduced coefficient in a specified fiber degree. -/
def extract (F : Type) [TopologicalSpace F] (b : ℕ) :
    TotalOrdinary p F →ₗ[ZMod p] Reduced p F b :=
  (reduce p F b).comp (DirectSum.component (ZMod p) ℕ (H p (TopCat.of F)) b)

omit [MulAction (Cg p) F] in
lemma extract_incl (b : ℕ) (y : H p (TopCat.of F) b) :
    extract p F b (inclOrdinary p F b y) = reduce p F b y := by
  rw [extract, LinearMap.comp_apply, inclOrdinary, DirectSum.component.lof_self]

omit [MulAction (Cg p) F] in
lemma extract_unit (b : ℕ) : extract p F b (inclOrdinary p F 0 (unitClass p F)) = 0 := by
  cases b with
  | zero =>
    rw [extract_incl, reduce, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, constants]
    exact Submodule.subset_span (Set.mem_singleton _)
  | succ b =>
    rw [extract, LinearMap.comp_apply, inclOrdinary, DirectSum.component.of,
      dite_eq_right (by omega), map_zero]

lemma extract_contract_base (χ : ∀ i, Coh p i →ₗ[ZMod p] ZMod p)
    (b : ℕ) (v : Coh p c) : extract p F b (contract p hF χ c (baseClass p F c v)) = 0 := by
  rw [← action_unit p hF (add_zero c), contract_action, map_smul, extract_unit, smul_zero]

/-- An external product with nonzero reduced fiber class detects every coefficient. -/
theorem injective_externalCoeff (h : a + b = c) {x : Reduced p F b} (hx : x ≠ 0) :
    Function.Injective (externalCoeff p hF h x) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  by_contra hne
  let χ : ∀ i, Coh p i →ₗ[ZMod p] ZMod p := fun i => if hi : i = a then
    hi.symm ▸ (coordinate p hne).symm.toLinearMap else 0
  have hχ : χ a u = 1 := by simp [χ, coordinate_self]
  obtain ⟨w, rfl⟩ := (constants p F b).mkQ_surjective x
  rw [externalCoeff_apply, external_apply, reduceB, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hu
  obtain ⟨v, hv⟩ := hu
  have e := extract_contract_base p hF χ b v
  rw [hv, contract_action, hχ, one_smul, extract_incl] at e
  exact hx e

section Spheres

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Cg p) X] [MulAction (Cg p) Y] [ContinuousConstSMul (Cg p) X]
  [ContinuousConstSMul (Cg p) Y] [T2Space X] [T2Space Y] {n r : ℕ}
  (hX : SphereAction p X n r) (hY : SphereAction p Y n r)

/-- The free module generated by the fixed sphere orientation, in each degree `r + a`. -/
def fixedThomEquiv (hX : SphereAction p X n r) {y : Reduced p (Fixed p X) r} (hy : y ≠ 0)
    {a c : ℕ} (h : a + r = c) :
    Coh p a ≃ₗ[ZMod p] ReducedBorel p (Fixed p X) c :=
  LinearEquiv.ofBijective (externalCoeff p (fixed_trivial p X) h y) (by
    have := hX.finiteFixedBorel c
    have hi := injective_externalCoeff p (fixed_trivial p X) h hy
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((CyclicCohomologyRing.finrank_coh p a).trans
        (hX.rankFixedReducedBorel (show r ≤ c by omega)).symm)).mp hi⟩)

/-- The Euler class of a cohomology sphere relative to its fixed point sphere, with chosen
orientations on the two reduced groups. -/
def euler (hX : SphereAction p X n r) (x : Reduced p X n) {y : Reduced p (Fixed p X) r}
    (hy : y ≠ 0) : Coh p (n - r) :=
  (fixedThomEquiv hX hy (Nat.sub_add_cancel hX.le)).symm
    (reducedBorelPull p (inclusion p X) n (hX.thom x))

include hX in
/-- **tom Dieck III.(4.25)**. Restricting the orientation lift gives the Euler class times
the fixed sphere orientation. -/
theorem euler_spec (x : Reduced p X n) {y : Reduced p (Fixed p X) r} (hy : y ≠ 0) :
    reducedBorelPull p (inclusion p X) n (hX.thom x) =
      external p (fixed_trivial p X) (Nat.sub_add_cancel hX.le) (euler hX x hy) y :=
  ((fixedThomEquiv hX hy (Nat.sub_add_cancel hX.le)).apply_symm_apply _).symm

theorem euler_unique (x : Reduced p X n) {y : Reduced p (Fixed p X) r} (hy : y ≠ 0)
    {u : Coh p (n - r)} (hu : reducedBorelPull p (inclusion p X) n (hX.thom x) =
      external p (fixed_trivial p X) (Nat.sub_add_cancel hX.le) u y) :
    u = euler hX x hy :=
  (fixedThomEquiv hX hy (Nat.sub_add_cancel hX.le)).injective
    (hu.symm.trans (euler_spec hX x hy))

/-- **tom Dieck III.(4.26)**. Neither restriction nor the two orientation isomorphisms
can kill a nonzero class. -/
theorem euler_ne_zero {x : Reduced p X n} (hx : x ≠ 0)
    {y : Reduced p (Fixed p X) r} (hy : y ≠ 0) : euler hX x hy ≠ 0 := by
  intro he
  apply hx
  apply hX.thom.injective
  apply hX.reducedRestriction_bijective.1
  rw [map_zero, map_zero, euler_spec hX x hy, he]
  exact map_zero (externalCoeff p (fixed_trivial p X) (Nat.sub_add_cancel hX.le) y)

omit [ContinuousConstSMul (Cg p) X] [ContinuousConstSMul (Cg p) Y] [T2Space X] [T2Space Y] in
lemma restriction_natural (f : EquivariantMap (Cg p) X Y) (i : ℕ) (z : ReducedBorel p Y i) :
    reducedBorelPull p (onFixed p f) i (reducedBorelPull p (inclusion p Y) i z) =
      reducedBorelPull p (inclusion p X) i (reducedBorelPull p f i z) := by
  rw [← reducedBorelPull_comp, ← reducedBorelPull_comp, inclusion, inclusion, onFixed_square]

variable {x : Reduced p X n} (hx : x ≠ 0) {y : Reduced p Y n} (hy : y ≠ 0)
  {u : Reduced p (Fixed p X) r} (hu : u ≠ 0) {v : Reduced p (Fixed p Y) r} (hv : v ≠ 0)
  (f : EquivariantMap (Cg p) X Y)

/-- **tom Dieck III.(4.28)**. The degree of the fixed point map times the target Euler class
equals the degree of the original map times the source Euler class. -/
theorem degree_formula :
    degree p hX.fixed hu v (onFixed p f) • euler hY y hv =
      degree p hX.sphere hx y f • euler hX x hu := by
  let h := Nat.sub_add_cancel hX.le
  have e := restriction_natural f n (hY.thom y)
  rw [euler_spec hY y hv, external_natural p _ (fixed_trivial p X), thom_natural hX hY,
    degree_spec p hX.fixed hu, degree_spec p hX.sphere hx, map_smul, map_smul, map_smul,
    euler_spec hX x hu] at e
  apply (fixedThomEquiv hX hu h).injective
  rw [map_smul, map_smul]
  exact e

include hy hY hv in
/-- **tom Dieck III.(4.29)** for nonempty fixed spheres, including `r = 0`. -/
theorem degree_ne_zero_iff :
    degree p hX.fixed hu v (onFixed p f) ≠ 0 ↔ degree p hX.sphere hx y f ≠ 0 := by
  have e := degree_formula hX hY hx (y := y) hu hv f
  have h₁ := euler_ne_zero hX hx hu
  have h₂ := euler_ne_zero hY hy hv
  constructor
  · intro hd h
    rw [h, zero_smul] at e
    exact (smul_ne_zero hd h₂) e
  · intro hd h
    rw [h, zero_smul] at e
    exact (smul_ne_zero hd h₁) e.symm

/-- When the two oriented Euler classes coincide, the two degrees agree. -/
theorem degree_eq_of_euler_eq (he : euler hX x hu = euler hY y hv) :
    degree p hX.fixed hu v (onFixed p f) = degree p hX.sphere hx y f := by
  have e := degree_formula hX hY hx (y := y) hu hv f
  rw [← he] at e
  exact smul_left_injective _ (euler_ne_zero hX hx hu) e

end Spheres

/-- At the prime two the Euler and degree comparisons require no normalization. -/
theorem degree_eq_two {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction (Cg 2) X] [MulAction (Cg 2) Y] [ContinuousConstSMul (Cg 2) X]
    [ContinuousConstSMul (Cg 2) Y] [T2Space X] [T2Space Y] {n r : ℕ}
    (hX : SphereAction 2 X n r) (hY : SphereAction 2 Y n r)
    {x : Reduced 2 X n} (hx : x ≠ 0) {y : Reduced 2 Y n} (hy : y ≠ 0)
    {u : Reduced 2 (Fixed 2 X) r} (hu : u ≠ 0) {v : Reduced 2 (Fixed 2 Y) r} (hv : v ≠ 0)
    (f : EquivariantMap (Cg 2) X Y) :
    degree 2 hX.fixed hu v (onFixed 2 f) = degree 2 hX.sphere hx y f := by
  have h := degree_ne_zero_iff hX hY hx hy hu hv f
  exact (show ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b by decide) _ _ h

end TopComb.BorelEuler
