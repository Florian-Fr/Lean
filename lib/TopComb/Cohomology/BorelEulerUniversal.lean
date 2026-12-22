module

public import TopComb.Cohomology.BorelEulerFree

/-!
# The universal class of a cyclic transgression

Normalize the generator of `Hⁿ⁺¹(BG)` by running the periodic resolution backwards on the
contractible space `EG`. Starting with the constant cochain one, lift successively through
the norm and difference operators. The final vertical coboundary descends to `BG`. The class
is independent of the lifts and nonzero. Multiplying it by the scalar transgression yields
the Euler class for an empty fixed sphere. Its pullback to the Borel construction vanishes.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees Volovikov.Periodicity
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

lemma norm_section_universal : normC (sC (p := p)) = one (EG p) := Nop_sC

/-- Reverse the alternating equations, starting with the unit in degree zero. -/
lemma exists_universal_primitive (a : Bool) :
    ∃ w : Cc p (EG p) n, transgresses a n w (one (EG p)) ∧ cyclicOp a (n + 1) (dC w) = 0 := by
  induction n generalizing a with
  | zero =>
    obtain ⟨w, hw⟩ := cyclicOp_exact (isQuotientCoveringMap_proj p) (norm_section_universal p)
      a (one (EG p)) (cyclicOp_one _)
    exact ⟨w, hw, by rw [cyclicOp_dC, hw, dC_one]⟩
  | succ n ih =>
    obtain ⟨y, hy, hd⟩ := ih (!a)
    obtain ⟨w, hw⟩ := cyclicOp_exact (isQuotientCoveringMap_proj p) (norm_section_universal p)
      a (dC y) hd
    exact ⟨w, ⟨y, hw.symm, hy⟩, by rw [cyclicOp_dC, hw, dC_dC]⟩

/-- A cocycle on the classifying space with primitive on the universal space whose
transgression has the specified coefficient. -/
def Universal (u : Coh p (n + 1)) (c : ZMod p) : Prop :=
  ∃ (z : (cochains p (BG p)).cycles (n + 1)) (w : Cc p (EG p) n),
    (cochains p (BG p)).homologyπ (n + 1) z = u ∧
    dC w = pbC (proj p) ((cochains p (BG p)).iCycles (n + 1) z) ∧
    transgresses true n w (c • one (EG p))

theorem exists_universal : ∃ u, Universal p n u 1 := by
  obtain ⟨w, hw, hd⟩ := exists_universal_primitive p n true
  obtain ⟨v, hv⟩ := exists_pbC (isQuotientCoveringMap_proj p) (dC w) hd
  have h : dC v = 0 := injective_pbC (isQuotientCoveringMap_proj p)
    (by rw [pbC_dC, hv, dC_dC, pbC_zero])
  let z := (cochains p (BG p)).moduleCatCyclesMk v (n + 2) (by simp) h
  have hz : (cochains p (BG p)).iCycles (n + 1) z = v :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  exact ⟨_, z, w, rfl, by rw [hz, hv], by rw [one_smul]; exact hw⟩

section Cover

variable {p n} {E B : TopCat.{0}} [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E]
  {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p)) {σ : Cc p E 0}
  (hσ : normC σ = one E)

include hq hσ in
/-- A zero transgression lets the primitive descend after subtracting a coboundary. -/
theorem class_zero_of_transgresses_zero (z : (cochains p B).cycles (n + 1)) (w : Cc p E n)
    (hw : dC w = pbC q ((cochains p B).iCycles (n + 1) z))
    (he : transgresses true n w 0) : (cochains p B).homologyπ (n + 1) z = 0 := by
  obtain ⟨u, hu, hv⟩ := strict_of_extendsAcross hq hσ true n w (transgresses_zero_iff.mp he)
  obtain ⟨v, rfl⟩ := exists_pbC hq u hu
  have e := verticalBoundary_dC hv
  rw [dC_sub, sub_eq_zero, hw, ← pbC_dC] at e
  refine ((cochains p B).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n)
    z).mpr ⟨v, (cochains p B).moduleCat_iCycles_injective _ ?_⟩
  exact (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans (injective_pbC hq e.symm)

end Cover

section Comparison

variable {p n} {c : ZMod p} {u v : Coh p (n + 1)}

theorem Universal.unique (h : Universal p n u c) (h' : Universal p n v c) : u = v := by
  obtain ⟨z, w, rfl, hw, he⟩ := h
  obtain ⟨z', w', rfl, hw', he'⟩ := h'
  have hz := he.sub he'
  rw [sub_self] at hz
  rw [← sub_eq_zero, ← map_sub]
  refine class_zero_of_transgresses_zero (isQuotientCoveringMap_proj p) (norm_section_universal p)
    (z - z') (w - w') ?_ hz
  rw [dC_sub, hw, hw', map_sub]
  exact (pbC_sub ..).symm

theorem Universal.smul (h : Universal p n u c) (b : ZMod p) : Universal p n (b • u) (b * c) := by
  obtain ⟨z, w, rfl, hw, he⟩ := h
  refine ⟨b • z, b • w, ?_, ?_, ?_⟩
  · rw [map_smul]
  · rw [map_smul]
    exact (show dC (b • w) = b • dC w from Linear.comp_smul _ _ _ _ _ _).trans
      ((congrArg (b • ·) hw).trans (map_smul (pullC (proj p) (n + 1)) b _).symm)
  · rw [mul_smul]
    exact he.smul b

lemma transgresses_closed_EG {w : Cc p (EG p) n} (hw : dC w = 0)
    {a : Bool} {z : Cc p (EG p) 0} (he : transgresses a n w z) : z = 0 := by
  induction n generalizing a with
  | zero =>
    rw [transgresses] at he
    have hi (g : Cg p) : pbC (shift (EG p) g) w = w := by
      refine cochain_ext fun σ => ?_
      rw [val_pbC]
      exact val_eq_of_dC_eq_zero w hw _ _
    rw [← he]
    cases a with
    | false =>
      rw [cyclicOp_false, normC]
      simp only [hi, Finset.sum_const, Finset.card_univ]
      change Fintype.card (Multiplicative (ZMod p)) • w = 0
      rw [Fintype.card_multiplicative, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ZMod.natCast_self, zero_smul]
    | true => rw [cyclicOp_true, diff, hi, sub_self]
  | succ n ih =>
    obtain ⟨b, rfl⟩ := exists_dC_eq n w hw
    obtain ⟨y, hy, h⟩ := he
    have hd : dC (y - cyclicOp a n b) = 0 := by rw [dC_sub, hy, cyclicOp_dC, sub_self]
    have hz : transgresses (!a) n (cyclicOp a n b) 0 :=
      transgresses_zero_iff.mpr (extendsAcross_of_zero _ _ _ (cyclicOp_comp a b))
    have e := h.sub hz
    rw [sub_zero] at e
    exact ih hd e

/-- A nonzero terminal coefficient gives a nonzero class on the base, since positive
cohomology of the universal space vanishes. -/
theorem Universal.ne_zero (h : Universal p n u c) (hc : c ≠ 0) : u ≠ 0 := by
  obtain ⟨z, w, rfl, hw, he⟩ := h
  intro hz
  obtain ⟨y, hy⟩ := ((cochains p (BG p)).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ n) z).mp hz
  have hd : dC y = (cochains p (BG p)).iCycles (n + 1) z :=
    (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).symm.trans
      (congrArg ((cochains p (BG p)).iCycles (n + 1)) hy)
  have h₀ : dC (w - pbC (proj p) y) = 0 := by
    erw [dC_sub, hw, ← pbC_dC, hd, sub_self]
  have ht : transgresses true n (pbC (proj p) y) 0 :=
    transgresses_zero_iff.mpr (extendsAcross_of_zero _ _ _
      (cyclicOp_pullback (isQuotientCoveringMap_proj p) true y))
  have e := he.sub ht
  rw [sub_zero] at e
  have h1 := (smul_eq_zero.mp (transgresses_closed_EG h₀ e)).resolve_left hc
  have h2 := congrArg (fun t => val t
    (TopCat.toSSetObj₀Equiv.symm (universalGSpaceBasepoint (Cg p)))) h1
  simp only [val_one, val_zero] at h2
  exact one_ne_zero h2

end Comparison

/-- The canonical generator determined by the alternating resolution and the generator
`1` of the additive group `ℤ/p`. -/
def universalGenerator : Coh p (n + 1) := (exists_universal p n).choose

theorem universalGenerator_spec : Universal p n (universalGenerator p n) 1 :=
  (exists_universal p n).choose_spec

theorem universalGenerator_ne_zero : universalGenerator p n ≠ 0 :=
  (universalGenerator_spec p n).ne_zero one_ne_zero

section Sphere

variable {p n} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Cg p) X] [MulAction (Cg p) Y]
  [ContinuousConstSMul (Cg p) X] [ContinuousConstSMul (Cg p) Y]

/-- Euler class of an oriented cohomology sphere in degree `n + 1`, defined by the
transgression to the bottom row. -/
def freeEuler (h : IsSphere p X n) (x : Reduced p X n) : Coh p (n + 1) :=
  transgression h x • universalGenerator p n

theorem freeEuler_spec (h : IsSphere p X n) (x : Reduced p X n) :
    Universal p n (freeEuler h x) (transgression h x) := by
  have e := (universalGenerator_spec p n).smul (transgression h x)
  rwa [mul_one] at e

/-- The universal cochain and the orientation cochain have the same transgression.
Their difference supplies a primitive on the Borel construction. -/
theorem baseClass_freeEuler (h : IsSphere p X n) (x : Reduced p X n) :
    baseClass p X (n + 1) (freeEuler h x) = 0 := by
  obtain ⟨z, w, hz, hw, he⟩ := freeEuler_spec h x
  obtain ⟨u, _, hu⟩ := transgression_spec h x
  let π : Total p X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd
  have hπ : ∀ g : Cg p, shift (Total p X) g ≫ π = π ≫ shift (TopCat.of X) g := fun _ => rfl
  have hE : ∀ g : Cg p, shift (Total p X) g ≫ projE p X = projE p X ≫ shift (EG p) g :=
    fun _ => rfl
  have eq := (he.pull (projE p X) hE).sub (hu.pull π hπ)
  have e' {A : TopCat.{0}} (f : Total p X ⟶ A) :
      pbC f (transgression h x • one A) = transgression h x • one (Total p X) :=
    (map_smul (pullC f 0) _ _).trans (congrArg (transgression h x • ·) (pbC_one f))
  rw [e', e', sub_self] at eq
  let v := HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap (projB p X)) (n + 1) z
  have hv : (cochains p (Base p X)).iCycles (n + 1) v =
      pbC (projB p X) ((cochains p (BG p)).iCycles (n + 1) z) := by
    unfold v
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl
  have hv' : (cochains p (Base p X)).homologyπ (n + 1) v =
      baseClass p X (n + 1) (freeEuler h x) := by
    rw [← hz]
    unfold v
    change _ = TopCat.singularCohomologyMap (projB p X) (n + 1)
      ((cochains p (BG p)).homologyπ (n + 1) z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  rw [← hv']
  refine class_zero_of_transgresses_zero (isCovering p X) (normC_section p X) v _ ?_ eq
  have hd : dC ((cochains p (TopCat.of X)).iCycles n u) = 0 :=
    (cochains p (TopCat.of X)).moduleCat_d_iCycles_apply _ (n + 1) u
  erw [dC_sub, ← pbC_dC, ← pbC_dC, hw, hd, pbC_zero, sub_zero, hv, pbC_comp, pbC_comp,
    show quotientMap p X ≫ projB p X = projE p X ≫ proj p from
      TopCat.ext fun a => borelBaseProj_mk a.1 a.2]

/-- **tom Dieck III.(4.26)**, empty fixed sphere. The class of degree `n+1` does not vanish. -/
theorem freeEuler_ne_zero (h : IsSphere p X n) {x : Reduced p X n} (hx : x ≠ 0)
    {t : Coh p 2} (ht : t ≠ 0) (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} X) :
    freeEuler h x ≠ 0 :=
  (freeEuler_spec h x).ne_zero
    (transgression_ne_zero_of_vanishing h hx (Nat.le_succ n) (vanishing_of_finiteType h ht hfin))

/-- For the empty fixed sphere, the map of fixed spheres has degree one. -/
theorem freeEuler_degree_formula (hX : IsSphere p X n) (hY : IsSphere p Y n)
    {x : Reduced p X n} (hx : x ≠ 0) (y : Reduced p Y n) (f : EquivariantMap (Cg p) X Y) :
    freeEuler hY y = degree p hX hx y f • freeEuler hX x := by
  unfold freeEuler
  rw [← transgression_natural hX hY f, degree_spec p hX hx y f, transgression_smul, mul_smul]

/-- **tom Dieck III.(4.29)**, `r = -1`. Every equivariant map to a sphere of the same
dimension of finite `S`-type has nonzero degree modulo `p`. -/
theorem degree_ne_zero_free (hX : IsSphere p X n) (hY : IsSphere p Y n)
    {t : Coh p 2} (ht : t ≠ 0) (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} Y)
    {x : Reduced p X n} (hx : x ≠ 0) {y : Reduced p Y n} (hy : y ≠ 0)
    (f : EquivariantMap (Cg p) X Y) : degree p hX hx y f ≠ 0 := by
  intro he
  apply freeEuler_ne_zero hY hy ht hfin
  rw [freeEuler_degree_formula hX hY hx y f, he, zero_smul]

end Sphere

end TopComb.BorelEuler
