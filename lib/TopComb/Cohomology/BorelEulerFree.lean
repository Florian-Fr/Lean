module

public import TopComb.Cohomology.BorelEulerTransgression

/-!
# The Euler class and degree when the fixed sphere is empty

A vanishing transgression permits the top reduced class to extend over the Borel construction.
If this class is an orientation, all ordinary classes then extend. This forces nonzero Borel
cohomology in high degrees by Leray–Hirsch, contradicting finite `S`-type. Naturality of the
transgression gives the degree comparison when the fixed sphere has dimension `-1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees Volovikov.Periodicity
open CyclicCohomologyRing (Coh)

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction (Cg p) X] [MulAction (Cg p) Y] [ContinuousConstSMul (Cg p) X]
  [ContinuousConstSMul (Cg p) Y] {n : ℕ}

lemma lift_ordinary_of_transgression_zero {x : Reduced p X n} (hx : Transgression x 0) :
    ∃ b : H p (Base p X) n, reduce p X n (fiberRestriction p X n b) = x := by
  let π : Total p X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd
  let j : TopCat.of X ⟶ Total p X :=
    TopCat.ofHom ⟨fun x => (universalGSpaceBasepoint (Cg p), x), continuous_const.prodMk continuous_id⟩
  have hπ : ∀ g : Cg p, shift (Total p X) g ≫ π = π ≫ shift (TopCat.of X) g := fun _ => rfl
  obtain ⟨z, rfl, hz⟩ := hx
  rw [zero_smul] at hz
  let w := HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap π) n z
  have hw : (cochains p (Total p X)).iCycles n w =
      pbC π ((cochains p (TopCat.of X)).iCycles n z) := by
    unfold w
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl
  have he : (cochains p (Total p X)).homologyπ n w =
      TopCat.singularCohomologyMap π n ((cochains p (TopCat.of X)).homologyπ n z) := by
    unfold w
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  have hm : (cochains p (Total p X)).homologyπ n w ∈
      LinearMap.range (coverPull (p := p) (quotientMap p X) n) := by
    rw [← stablePage_edge (isCovering p X) (normC_section p X), edgeMap_mem_iff, hw]
    have hh := hz.pull π hπ
    rw [pbC_zero] at hh
    exact transgresses_zero_iff.mp hh
  obtain ⟨b, hb⟩ := hm
  have hq : j ≫ quotientMap p X = TopCat.ofHom (borelFiberIncl (Cg p) X) := rfl
  have hj : j ≫ π = 𝟙 _ := rfl
  have h : fiberRestriction p X n b = (cochains p (TopCat.of X)).homologyπ n z := by
    have e := congrArg (TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p) j n)
      (hb.trans he)
    change TopCat.singularCohomologyMap j n (TopCat.singularCohomologyMap (quotientMap p X) n b) =
      TopCat.singularCohomologyMap j n
        (TopCat.singularCohomologyMap π n ((cochains p (TopCat.of X)).homologyπ n z)) at e
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, hq, hj,
      TopCat.singularCohomologyMap_id] at e
    exact e
  exact ⟨b, congrArg (reduce p X n) h⟩

omit [ContinuousConstSMul (Cg p) X] in
lemma constants_in_range {i : ℕ} (u : H p (TopCat.of X) i) (hu : reduce p X i u = 0) :
    u ∈ LinearMap.range (fiberRestriction p X i) := by
  rw [reduce, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
  cases i with
  | zero =>
    rw [constants, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    refine ⟨c • (Base p X).singularCohomologyZeroOne, ?_⟩
    rw [map_smul]
    exact congrArg (c • ·) (singularCohomologyMap_singularCohomologyZeroOne
      (k := ZMod p) (TopCat.ofHom (borelFiberIncl (Cg p) X)))
  | succ i =>
    rw [constants, Submodule.mem_bot] at hu
    exact ⟨0, (map_zero _).trans hu.symm⟩

omit [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] in
lemma IsSphere.reduce_eq_zero_of_ne (h : IsSphere p X n) {i : ℕ} (hi : i ≠ n)
    (z : H p (TopCat.of X) i) : reduce p X i z = 0 := by
  rcases lt_or_gt_of_ne hi with h' | h'
  · obtain ⟨u, rfl⟩ := (cochains p (TopCat.of X)).moduleCat_homologyπ_surjective i z
    exact (negligible_iff u).mp (h.negligible_below h' _
      ((cochains p (TopCat.of X)).moduleCat_d_iCycles_apply _ (i + 1) u))
  · rw [(h.vanish i h').elim z 0, map_zero]

theorem surjective_of_transgression_zero (h : IsSphere p X n)
    {x : Reduced p X n} (hx : x ≠ 0) (hz : transgression h x = 0) :
    ∀ i, Function.Surjective (fiberRestriction p X i) := by
  have ht := transgression_spec h x
  rw [hz] at ht
  obtain ⟨b, hb⟩ := lift_ordinary_of_transgression_zero ht
  intro i z
  by_cases hi : i = n
  · subst i
    obtain ⟨c, hc⟩ := (h.orientation hx).surjective (reduce p X n z)
    change c • x = reduce p X n z at hc
    have hz' : reduce p X n (z - fiberRestriction p X n (c • b)) = 0 := by
      rw [map_sub, map_smul, map_smul, hb, hc, sub_self]
    obtain ⟨w, hw⟩ := constants_in_range _ hz'
    exact ⟨w + c • b, by rw [map_add, hw, sub_add_cancel]⟩
  · exact constants_in_range z (h.reduce_eq_zero_of_ne hi z)

/-- Nonzero transgression whenever the Borel cohomology vanishes in a degree above the
ordinary dimension. -/
theorem transgression_ne_zero_of_vanishing (h : IsSphere p X n)
    {x : Reduced p X n} (hx : x ≠ 0) {r : ℕ} (hr : n ≤ r)
    (hvan : Subsingleton (H p (Base p X) r)) : transgression h x ≠ 0 := by
  intro he
  have hdim := dimension_borel_of_surjective p X h.finite
    (surjective_of_transgression_zero h hx he) r
  rw [Module.finrank_zero_of_subsingleton, bettiSum_stable p X h.vanish hr, h.betti] at hdim
  omega

/-- The degree bound for a cohomology sphere of finite `S`-type. -/
theorem vanishing_of_finiteType (h : IsSphere p X n) {t : Coh p 2} (ht : t ≠ 0)
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a} X) :
    Subsingleton (H p (Base p X) (n + 1)) := by
  obtain ⟨u, hu, he⟩ := exists_mem_borelCupAction_eq_zero
    (BorelClass.isMultiplicative_powers _) hfin (Fp p)
  have hi := ((high_degree_powers p X h.vanish ht hu (n + 1) _ rfl).1 (Nat.lt_succ_self n)).1
  exact ⟨fun x y => hi ((he _ x).trans (he _ y).symm)⟩

end TopComb.BorelEuler
