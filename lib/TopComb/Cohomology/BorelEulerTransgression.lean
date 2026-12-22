module

public import TopComb.Cohomology.BorelEulerSphere
public import TopComb.Cohomology.BorelInvariantPageCohomology

/-!
# Transgression of an orientation in the periodic cyclic resolution

The fixed-point-free case uses the transgression from the top reduced cohomology of a sphere
to the bottom row. All intervening positive-degree groups vanish. On a cohomology zero-sphere
the same construction takes the difference under the generator, which is constant because
the action on the one-dimensional reduced group is trivial.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees Volovikov.Periodicity

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Reduced class of a cocycle. -/
def reducedClass (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] (i : ℕ) :
    (cochains p (TopCat.of X)).cycles i →ₗ[ZMod p] Reduced p X i :=
  (reduce p X i).comp ((cochains p (TopCat.of X)).homologyπ i).hom

/-- A constant in degree zero, a coboundary in positive degree. -/
def negligible : (i : ℕ) → Cc p (TopCat.of X) i → Prop
  | 0, z => ∃ c : ZMod p, z = c • one (TopCat.of X)
  | i + 1, z => ∃ y : Cc p (TopCat.of X) i, dC y = z

lemma negligible_iff {i : ℕ} (z : (cochains p (TopCat.of X)).cycles i) :
    negligible i ((cochains p (TopCat.of X)).iCycles i z) ↔ reducedClass p X i z = 0 := by
  rw [reducedClass, LinearMap.comp_apply, reduce, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  cases i with
  | zero =>
    rw [constants, Submodule.mem_span_singleton]
    let w := (TopCat.of X).constSingularCocycle (ZMod p) (𝟙 (Fp p))
    have h₀ : unitClass p X = (cochains p (TopCat.of X)).homologyπ 0 w :=
      TopCat.singularCohomologyZeroOne_def _
    have h₁ : (cochains p (TopCat.of X)).iCycles 0 w = one (TopCat.of X) :=
      TopCat.iCycles_constSingularCocycle ..
    constructor
    · rintro ⟨c, hc⟩
      have he : z = c • w := by
        apply (cochains p (TopCat.of X)).moduleCat_iCycles_injective
        rw [map_smul, h₁]
        exact hc
      exact ⟨c, by rw [h₀, he, map_smul]⟩
    · rintro ⟨c, hc⟩
      have he : z = c • w :=
        sub_eq_zero.mp ((cochains p (TopCat.of X)).moduleCat_eq_zero_of_homologyπ_eq_zero
          (by simp) (z - c • w) (by rw [map_sub, map_smul, ← h₀]; exact sub_eq_zero.mpr hc.symm))
      exact ⟨c, by rw [he, map_smul, h₁]; rfl⟩
  | succ i =>
    rw [constants, Submodule.mem_bot]
    exact verticalBoundary_iff z

lemma IsSphere.negligible_below {n i : ℕ} (h : IsSphere p X n) (hi : i < n)
    (u : Cc p (TopCat.of X) i) (hu : dC u = 0) : negligible i u := by
  let z := (cochains p (TopCat.of X)).moduleCatCyclesMk u (i + 1) (by simp) hu
  have he : (cochains p (TopCat.of X)).iCycles i z = u :=
    HomologicalComplex.iCycles_moduleCatCyclesMk ..
  rw [← he, negligible_iff, reducedClass, LinearMap.comp_apply, reduce, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  cases i with
  | zero =>
    rw [constants, Submodule.mem_span_singleton]
    have hx : unitClass p X ≠ 0 := Volovikov.singularCohomologyZeroOne_ne_zero
      (F := ZMod p) (X := TopCat.of X) h.nonempty.some
    exact (finrank_eq_one_iff_of_ne_zero' _ hx).mp (h.1.trans (ite_eq_right (by omega))) _
  | succ i =>
    rw [constants, Submodule.mem_bot]
    exact (h.2.2 _ (by omega) (by omega)).elim _ _

variable [MulAction (Cg p) X] [MulAction (Cg p) Y] [ContinuousConstSMul (Cg p) X]
  [ContinuousConstSMul (Cg p) Y]

/-- Translation by a group element, viewed as an equivariant map. -/
def translate (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]
    [ContinuousConstSMul (Cg p) X] (g : Cg p) : EquivariantMap (Cg p) X X where
  toFun := (g • ·)
  continuous_toFun := continuous_const_smul g
  map_smul' h x := smul_comm g h x

lemma reduced_translate_pow {n : ℕ} (g : Cg p) {x : Reduced p X n}
    {c : ZMod p} (hc : reducedPull p (translate p X g) n x = c • x) (m : ℕ) :
    reducedPull p (translate p X (g ^ m)) n x = c ^ m • x := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    obtain ⟨z, rfl⟩ := (constants p X n).mkQ_surjective x
    rw [reducedPull_apply, ordinaryPull, show underlying p (translate p X 1) = 𝟙 _ from
      TopCat.ext fun y => one_smul (Cg p) y, TopCat.singularCohomologyMap_id]
    rfl
  | succ m ih =>
    have h : reducedPull p (translate p X (g ^ (m + 1))) n x =
        reducedPull p (translate p X g) n (reducedPull p (translate p X (g ^ m)) n x) := by
      obtain ⟨z, rfl⟩ := (constants p X n).mkQ_surjective x
      have he : underlying p (translate p X (g ^ (m + 1))) =
          underlying p (translate p X g) ≫ underlying p (translate p X (g ^ m)) := by
        rw [pow_succ]
        exact TopCat.ext fun y => mul_smul (g ^ m) g y
      rw [reducedPull_apply, reducedPull_apply, reducedPull_apply, ordinaryPull, ordinaryPull,
        ordinaryPull, he, TopCat.singularCohomologyMap_comp]
      rfl
    rw [h, ih, map_smul, hc, smul_smul, pow_succ]

/-- A cyclic group of order `p` acts trivially on a one-dimensional space over `𝔽_p`. -/
theorem IsSphere.translate_eq {n : ℕ} (h : IsSphere p X n) (g : Cg p) (x : Reduced p X n) :
    reducedPull p (translate p X g) n x = x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  let c := degree p h hx x (translate p X g)
  have hc : reducedPull p (translate p X g) n x = c • x := degree_spec p h hx _ _
  have hg : g ^ p = 1 := by
    have he := pow_card_eq_one (x := g)
    rwa [show Fintype.card (Cg p) = p from (Fintype.card_multiplicative _).trans (ZMod.card p)] at he
  have he := reduced_translate_pow g hc p
  rw [hg, ZMod.pow_card] at he
  have he' := reduced_translate_pow g hc 0
  rw [pow_zero, pow_zero, one_smul] at he'
  exact hc.trans (he.symm.trans he')

lemma IsSphere.negligible_difference {n : ℕ} (h : IsSphere p X n)
    (z : (cochains p (TopCat.of X)).cycles n) :
    negligible n (cyclicOp true n ((cochains p (TopCat.of X)).iCycles n z)) := by
  let g := Multiplicative.ofAdd (1 : ZMod p)
  have he := h.translate_eq g (reducedClass p X n z)
  rw [reducedClass, LinearMap.comp_apply, reducedPull_apply] at he
  have hz := (negligible_iff (correctionZ (TopCat.of X) false n z))
  rw [correctionZ_value, reducedClass, LinearMap.comp_apply, correctionZ_class] at hz
  apply hz.mpr
  change reduce p X n (ordinaryPull p (translate p X g) n
    ((cochains p (TopCat.of X)).homologyπ n z) - (cochains p (TopCat.of X)).homologyπ n z) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr he

section Staircase

variable {E D : TopCat.{0}} [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E]
  [MulAction (Cg p) D] [ContinuousConstSMul (Cg p) D]

/-- The transgression equations from row `n` to row zero. Reindexing the vertical degree
avoids transporting a cochain along `0 + n = n`. -/
def transgresses : Bool → (n : ℕ) → Cc p E n → Cc p E 0 → Prop
  | a, 0, x, z => cyclicOp a 0 x = z
  | a, n + 1, x, z => ∃ y : Cc p E n, dC y = cyclicOp a (n + 1) x ∧ transgresses (!a) n y z

lemma transgresses_iff_connects (a : Bool) (n : ℕ) (x : Cc p E (0 + n)) (z : Cc p E 0) :
    transgresses a (0 + n) x z ↔ connects n a 0 x z := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨y, hy, e⟩
      exact ⟨y, hy, (ih _ _).mp e⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨y, hy, (ih _ _).mpr e⟩

lemma transgresses_zero_iff {a : Bool} {n : ℕ} {x : Cc p E n} :
    transgresses a n x 0 ↔ extendsAcross (n + 1) a n x := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [transgresses, extendsAcross]
    exact exists_congr fun _ => and_congr_right fun _ => ih

variable {a : Bool} {n : ℕ} {x x' : Cc p E n} {z z' : Cc p E 0}

lemma transgresses.sub (h : transgresses a n x z) (h' : transgresses a n x' z') :
    transgresses a n (x - x') (z - z') := by
  induction n generalizing a with
  | zero =>
    rw [transgresses, map_sub]
    exact congrArg₂ (· - ·) h h'
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := h
    obtain ⟨w, hw, e'⟩ := h'
    exact ⟨y - w, by rw [dC_sub, hy, hw, map_sub], ih e e'⟩

lemma transgresses.smul (h : transgresses a n x z) (c : ZMod p) :
    transgresses a n (c • x) (c • z) := by
  induction n generalizing a with
  | zero =>
    rw [transgresses, map_smul]
    exact congrArg (c • ·) h
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := h
    refine ⟨c • y, ?_, ih e⟩
    rw [map_smul, ← hy]
    exact Linear.comp_smul _ _ _ _ _ _

lemma cyclicOp_pbC (f : D ⟶ E) (hf : ∀ g : Cg p, shift D g ≫ f = f ≫ shift E g)
    (a : Bool) (x : Cc p E n) : cyclicOp a n (pbC f x) = pbC f (cyclicOp a n x) := by
  cases a
  · rw [cyclicOp_false, cyclicOp_false, normC, normC]
    change _ = pullC f n (∑ g : Cg p, pbC (shift E g) x)
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    change pbC (shift D g) (pbC f x) = pbC f (pbC (shift E g) x)
    rw [pbC_comp, pbC_comp, hf]
  · rw [cyclicOp_true, cyclicOp_true, diff, diff, pbC_sub, pbC_comp, pbC_comp, hf]

lemma transgresses.pull (h : transgresses a n x z) (f : D ⟶ E)
    (hf : ∀ g : Cg p, shift D g ≫ f = f ≫ shift E g) :
    transgresses a n (pbC f x) (pbC f z) := by
  induction n generalizing a with
  | zero =>
    rw [transgresses, cyclicOp_pbC f hf]
    exact congrArg (pbC f) h
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := h
    exact ⟨pbC f y, by rw [← pbC_dC, hy, cyclicOp_pbC f hf], ih e⟩

lemma cyclicOp_one (a : Bool) : cyclicOp a 0 (one (p := p) E) = 0 := by
  cases a
  · rw [cyclicOp_false, normC]
    simp only [pbC_one, Finset.sum_const, Finset.card_univ]
    change Fintype.card (Multiplicative (ZMod p)) • one (p := p) E = 0
    rw [Fintype.card_multiplicative, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul]
  · rw [cyclicOp_true, diff, pbC_one, sub_self]

end Staircase

section Existence

variable {n i : ℕ} {a : Bool} (h : IsSphere p X n)

include h

lemma IsSphere.exists_tail (hi : i ≤ n) (x : Cc p (TopCat.of X) i)
    (hx : negligible i (cyclicOp a i x)) :
    ∃ c : ZMod p, transgresses a i x (c • one (TopCat.of X)) := by
  induction i generalizing a with
  | zero => exact hx
  | succ i ih =>
    obtain ⟨y, hy⟩ := hx
    have hd : dC (cyclicOp (!a) i y) = 0 := by rw [← cyclicOp_dC, hy, cyclicOp_comp]
    obtain ⟨c, hc⟩ := ih (by omega) (a := !a) y (h.negligible_below (by omega) _ hd)
    exact ⟨c, y, hy, hc⟩

lemma IsSphere.tail_eq_zero (hi : i ≤ n) {x : Cc p (TopCat.of X) i}
    {z : Cc p (TopCat.of X) 0} (hx : negligible i x) (hz : transgresses a i x z) : z = 0 := by
  induction i generalizing a with
  | zero =>
    obtain ⟨c, rfl⟩ := hx
    rw [transgresses, map_smul, cyclicOp_one, smul_zero] at hz
    exact hz.symm
  | succ i ih =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨y, hy, e⟩ := hz
    have hd : dC (y - cyclicOp a i w) = 0 := by rw [dC_sub, hy, cyclicOp_dC, sub_self]
    have e' : transgresses (!a) i (cyclicOp a i w) 0 :=
      transgresses_zero_iff.mpr (extendsAcross_of_zero _ _ _ (cyclicOp_comp a w))
    have he := e.sub e'
    rw [sub_zero] at he
    exact ih (by omega) (h.negligible_below (by omega) _ hd) he

end Existence

section Orientation

variable {n : ℕ} {x x' : Reduced p X n} {c d : ZMod p}

/-- The transgression of the reduced class `x` has coefficient `c` in the standard
periodic resolution. -/
def Transgression (x : Reduced p X n) (c : ZMod p) : Prop :=
  ∃ z : (cochains p (TopCat.of X)).cycles n, reducedClass p X n z = x ∧
    transgresses true n ((cochains p (TopCat.of X)).iCycles n z) (c • one (TopCat.of X))

theorem IsSphere.has_transgression (h : IsSphere p X n) (x : Reduced p X n) :
    ∃ c, Transgression x c := by
  obtain ⟨u, rfl⟩ := (constants p X n).mkQ_surjective x
  obtain ⟨z, rfl⟩ := (cochains p (TopCat.of X)).moduleCat_homologyπ_surjective n u
  obtain ⟨c, hc⟩ := h.exists_tail le_rfl _ (h.negligible_difference z)
  exact ⟨c, z, rfl, hc⟩

lemma Transgression.sub (h : Transgression x c) (h' : Transgression x' d) :
    Transgression (x - x') (c - d) := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  refine ⟨u - v, map_sub _ _ _, ?_⟩
  rw [map_sub, sub_smul]
  exact hu.sub hv

lemma Transgression.smul (h : Transgression x c) (k : ZMod p) : Transgression (k • x) (k * c) := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨k • z, map_smul _ _ _, ?_⟩
  rw [map_smul, mul_smul]
  exact hz.smul k

lemma Transgression.pull {y : Reduced p Y n} (h : Transgression y c)
    (f : EquivariantMap (Cg p) X Y) : Transgression (reducedPull p f n y) c := by
  obtain ⟨z, rfl, hz⟩ := h
  let g := underlying p f
  let w := HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap g) n z
  have hw : (cochains p (TopCat.of X)).iCycles n w =
      pbC g ((cochains p (TopCat.of Y)).iCycles n z) := by
    unfold w
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl
  have he : (cochains p (TopCat.of X)).homologyπ n w =
      ordinaryPull p f n ((cochains p (TopCat.of Y)).homologyπ n z) := by
    change (cochains p (TopCat.of X)).homologyπ n
      (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap g) n z) =
        TopCat.singularCohomologyMap g n ((cochains p (TopCat.of Y)).homologyπ n z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  refine ⟨w, ?_, ?_⟩
  · rw [reducedClass, reducedClass, LinearMap.comp_apply, LinearMap.comp_apply, reducedPull_apply]
    exact congrArg (reduce p X n) he
  · have hf : ∀ g' : Cg p, shift (TopCat.of X) g' ≫ g = g ≫ shift (TopCat.of Y) g' :=
      fun g' => TopCat.ext fun u => f.map_smul' g' u
    have hv := hz.pull g hf
    have e : pbC g (c • one (p := p) (TopCat.of Y)) = c • one (TopCat.of X) :=
      (map_smul (pullC g 0) c _).trans (congrArg (c • ·) (pbC_one g))
    rwa [hw, ← e]

theorem transgression_unique (h : IsSphere p X n) (hc : Transgression x c)
    (hd : Transgression x d) : c = d := by
  obtain ⟨w, hw, he⟩ := hc.sub hd
  rw [sub_self] at hw
  have hz := h.tail_eq_zero le_rfl ((negligible_iff w).mpr hw) he
  have h1 : one (p := p) (TopCat.of X) ≠ 0 := by
    intro h0
    have e := congrArg (fun v => val v (TopCat.toSSetObj₀Equiv.symm h.nonempty.some)) h0
    simp only [val_one, val_zero] at e
    exact one_ne_zero e
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right h1)

/-- The scalar coordinate of the transgression into `Hⁿ⁺¹(BG)`. -/
def transgression (h : IsSphere p X n) (x : Reduced p X n) : ZMod p :=
  (h.has_transgression x).choose

theorem transgression_spec (h : IsSphere p X n) (x : Reduced p X n) :
    Transgression x (transgression h x) :=
  (h.has_transgression x).choose_spec

theorem transgression_natural (hX : IsSphere p X n) (hY : IsSphere p Y n)
    (f : EquivariantMap (Cg p) X Y) (y : Reduced p Y n) :
    transgression hX (reducedPull p f n y) = transgression hY y :=
  transgression_unique hX (transgression_spec hX _) ((transgression_spec hY y).pull f)

theorem transgression_smul (h : IsSphere p X n) (x : Reduced p X n) (c : ZMod p) :
    transgression h (c • x) = c * transgression h x :=
  transgression_unique h (transgression_spec h _) ((transgression_spec h x).smul c)

end Orientation

end TopComb.BorelEuler
