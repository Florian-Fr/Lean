module

public import TopComb.Hedetniemi.Gysin.RelativeBorelGysin
public import TopComb.Hedetniemi.Height.ActualConeTransfer
public import TopComb.Index.FadellHusseini.Spheres

/-!
# The Gysin sequence for any number of sign lines

Let `w` be the generator of `H¹(Bℤ/2; 𝔽₂)`. A class of the relative equivariant cohomology of a cone
pair that restricts to zero over the sphere `S^d` with the antipodal action is divisible by
`w^{d+1}` (`sign_cone_gysin`). The Thom class of `d + 1` sign lines is constructed over the
classifying space from a generator of the cohomology of `(ℝ^{d+1}, ℝ^{d+1} ∖ 0)`, which is invariant
since a `2`-group acts trivially on a one-dimensional vector space over `𝔽₂`. The relative
statement follows from the absolute one for the double of a pair.
-/

@[expose] public section

noncomputable section
open CategoryTheory MonoidalCategory Set Topology TauCeti AlgebraicTopology
open TopComb
open TopComb.RelativeDouble
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.Hedetniemi.SignGysin

open TopComb.Hedetniemi.Height
open TopComb.Hedetniemi.RelativeGysin
open TopComb.BorelDimension (Cone coneBase conePairBorel)
open TopComb.CyclicCohomologyRing (Coh sPow)
open TopComb.Volovikov.Periodicity (Fp)

/-- The real vector space `ℝ^{d+1}`, carrying the sign representation. -/
abbrev SignSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- The sign action of the group of order two on `ℝ^{d+1}`. -/
local instance signAction (d : ℕ) : DistribMulAction C2 (SignSpace d) :=
  DistribMulAction.compHom (M := ℤˣ) _ TopComb.FadellHusseini.toUnits

lemma sign_smul {d : ℕ} (g : C2) (v : SignSpace d) :
    g • v = TopComb.FadellHusseini.toUnits g • v := rfl

local instance signContinuous (d : ℕ) : ContinuousConstSMul C2 (SignSpace d) where
  continuous_const_smul g := by
    rcases Int.units_eq_one_or (TopComb.FadellHusseini.toUnits g) with h | h
    · simpa only [sign_smul, h, one_smul] using continuous_id'
    · simpa only [sign_smul, h, Units.neg_smul, one_smul] using continuous_neg

lemma sign_rank (d : ℕ) : Module.finrank ℝ (SignSpace d) = d + 1 := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-- The cup product with coefficients `𝔽₂` is commutative. -/
lemma cup_symm (Y : TopCat.{0}) {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (a : H (Fp 2) Y p)
    (b : H (Fp 2) Y q) : Y.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom q p n h' b a =
      Y.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom p q n h a b := by
  refine (Y.singularCup_gradedComm_tensorUnit (ZMod 2) (μ := (λ_ _).hom)
    (IsCommMonObj.mul_comm _) h a b).trans ?_
  rcases neg_one_pow_eq_or ℤ (p * q) with e | e
  · rw [e, one_smul]
  · rw [e, neg_smul, one_smul]
    exact ZModModule.neg_eq_self _

/-! ### The Thom class -/

/-- The nonzero vectors of the sign representation. -/
def signNonzero (d : ℕ) : SubMulAction C2 (SignSpace d) where
  carrier := {0}ᶜ
  smul_mem' g _ hv := (smul_ne_zero_iff_ne g).2 hv

/-- There is a class in the equivariant cohomology of `(ℝ^{d+1}, ℝ^{d+1} ∖ 0)` that restricts to a
basis of the cohomology of every fiber. -/
lemma exists_signThom (d : ℕ) :
    ∃ (u : (TopPair.ofSubset (X := TopCat.of (SignSpace d)) {0}ᶜ).singularCohomology
        (Fp 2) (ZMod 2) (Fp 2) (d + 1))
      (t : (borelPair (signNonzero d)).singularCohomology (Fp 2) (ZMod 2) (Fp 2) (d + 1)),
      BorelDimension.IsGenerator (k := ZMod 2) u ∧ ∀ e : universalGSpace C2,
        TopPair.singularCohomologyMap (borelPairFiberInclAt (signNonzero d) e) (d + 1) t = u := by
  obtain ⟨u, hu⟩ : ∃ u : (TopPair.ofSubset (X := TopCat.of (SignSpace d)) {0}ᶜ).singularCohomology
      (Fp 2) (ZMod 2) (Fp 2) (d + 1), BorelDimension.IsGenerator (k := ZMod 2) u := by
    have h : ∀ n, n = Module.finrank ℝ (SignSpace d) →
        ∃ u : (TopPair.ofSubset (X := TopCat.of (SignSpace d)) {0}ᶜ).singularCohomology
          (Fp 2) (ZMod 2) (Fp 2) n, BorelDimension.IsGenerator (k := ZMod 2) u := by
      rintro n rfl
      let e := singularCohomologyComplSingletonFinrankEquivSelf (k := ZMod 2) (Fp 2)
        (OpenPartialHomeomorph.refl (SignSpace d)) (mem_univ (0 : SignSpace d))
      refine ⟨e.symm 1, fun p => basis_oneClass_complZero _ ?_ p⟩
      refine eq_top_iff.2 fun v _ => Submodule.mem_span_singleton.2 ⟨e v, ?_⟩
      apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact mul_one _
    exact h _ (sign_rank d).symm
  have hG : IsPGroup 2 C2 := IsPGroup.of_card (n := 1) (by simp [C2])
  obtain ⟨t, ht⟩ := BorelDimension.exists_borelClass (signNonzero d) hu
    (BorelDimension.isInvariantClass_of_isPGroup (signNonzero d) hG hu)
  exact ⟨u, t, hu, ht⟩

/-- The class of `exists_signThom`. -/
def signThom (d : ℕ) :
    (borelPair (signNonzero d)).singularCohomology (Fp 2) (ZMod 2) (Fp 2) (d + 1) :=
  (exists_signThom d).choose_spec.choose

lemma signThom_basis (d : ℕ) (e : universalGSpace C2) : BorelDimension.IsGenerator (k := ZMod 2)
    (TopPair.singularCohomologyMap (borelPairFiberInclAt (signNonzero d) e) (d + 1)
      (signThom d)) := by
  have h := (exists_signThom d).choose_spec.choose_spec
  exact (h.2 e).symm ▸ h.1

lemma origin_mem (d : ℕ) : (0 : SignSpace d) ∈ MulAction.fixedPoints C2 (SignSpace d) :=
  fun g => smul_zero g

/-- The section of `ℝ^{d+1} ×_G EG → BG` given by the origin. -/
def originSection (d : ℕ) : TopCat.of (classifyingSpace C2) ⟶ (borelPair (signNonzero d)).fst :=
  TopCat.ofHom (borelFixedSection (origin_mem d))

/-- The Euler class of `d + 1` sign lines in the cohomology of the classifying space. -/
def signEuler (d : ℕ) : Coh 2 (d + 1) :=
  TopCat.singularCohomologyMap (originSection d) (d + 1)
    ((borelPair (signNonzero d)).singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2) (d + 1) (signThom d))

section Absolute

variable (d : ℕ) (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]

/-- The projection `ℝ^{d+1} × X → ℝ^{d+1}`. -/
def fstMap : EquivariantMap C2 (SignSpace d × X) (SignSpace d) :=
  ⟨ContinuousMap.fst, fun _ _ => rfl⟩

/-- The map of Borel pairs induced by the projection `ℝ^{d+1} × X → ℝ^{d+1}`. -/
def fstPair : borelPair (borelNonzero C2 X (SignSpace d)) ⟶ borelPair (signNonzero d) :=
  liftPair (fstMap d X) fun _ h => h

/-- The Thom class of `d + 1` sign lines over the Borel construction of `X`. -/
def thomOver : (borelPair (borelNonzero C2 X (SignSpace d))).singularCohomology
    (Fp 2) (ZMod 2) (Fp 2) (d + 1) :=
  TopPair.singularCohomologyMap (fstPair d X) (d + 1) (signThom d)

lemma thomOver_bijective (q m : ℕ) (h : q + (d + 1) = m) :
    Function.Bijective ((borelPair (borelNonzero C2 X (SignSpace d))).pullbackCup (Fp 2)
      (TopCat.ofHom (borelMap (borelSndProj C2 (SignSpace d) X))) (d + 1) q m h
        (thomOver d X)) := by
  refine bijective_pullbackCup_of_oneClass _ _ q m h ?_
  refine bijective_pairLerayHirsch_borel (A := ({0}ᶜ : Set (SignSpace d)))
    (borelNonzero C2 X (SignSpace d)) (fun _ _ => Iff.rfl) _ (fun e x p => ?_) m
  have hf : borelPairFiber (A := ({0}ᶜ : Set (SignSpace d))) (borelNonzero C2 X (SignSpace d))
      (fun _ _ => Iff.rfl) e x ≫ fstPair d X = borelPairFiberInclAt (signNonzero d) e := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro v
    exact borelMap_mk (fstMap d X) e (v, x)
  have hc : (fun i => TopPair.singularCohomologyMap (borelPairFiber
      (A := ({0}ᶜ : Set (SignSpace d))) (borelNonzero C2 X (SignSpace d))
      (fun _ _ => Iff.rfl) e x) p (oneClass (thomOver d X) p i)) =
      oneClass (TopPair.singularCohomologyMap (borelPairFiberInclAt (signNonzero d) e) (d + 1)
        (signThom d)) p := by
    funext i
    rw [singularCohomologyMap_oneClass, thomOver, ← TopPair.singularCohomologyMap_comp_apply, hf]
    rfl
  rw [hc]
  exact signThom_basis d e p

/-- The pullback of the Euler class to the Borel construction of `X`. -/
def eulerOver : H (Fp 2) (TopCat.of (borelSpace C2 X)) (d + 1) :=
  pull (Fp 2) (borelProjHom C2 X) (d + 1) (signEuler d)

/-- The zero section followed by the projection to `BG` in the two possible orders. -/
lemma zeroSection_comp_fst :
    TopCat.ofHom (borelMap (borelZeroSection C2 X (SignSpace d))) ≫
        TopPair.Hom.fst (fstPair d X) = borelProjHom C2 X ≫ originSection d := by
  apply TopCat.ext
  intro z
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  change borelMap (fstMap d X) (borelMap (borelZeroSection C2 X (SignSpace d)) (borelMk C2 e x)) =
    borelFixedSection (origin_mem d)
      (borelBaseProj C2 X (borelMk C2 e x))
  rw [borelMap_mk, borelMap_mk, borelBaseProj_mk, borelFixedSection_proj]
  rfl

lemma zeroSection_thomOver :
    pull (Fp 2) (TopCat.ofHom (borelMap (borelZeroSection C2 X (SignSpace d)))) (d + 1)
      ((borelPair (borelNonzero C2 X (SignSpace d))).singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2)
        (d + 1) (thomOver d X)) = eulerOver d X := by
  have h0 := ConcreteCategory.congr_hom
    (TopPair.singularCohomologyπ_naturality (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (fstPair d X) (d + 1)) (signThom d)
  refine (congrArg (pull (Fp 2) (TopCat.ofHom (borelMap (borelZeroSection C2 X (SignSpace d))))
    (d + 1)) h0.symm).trans ?_
  refine (RelativeDouble.pull_pull (Fp 2) _ (TopPair.Hom.fst (fstPair d X)) (d + 1) _).trans ?_
  refine (congrArg (fun f => pull (Fp 2) f (d + 1) ((borelPair (signNonzero d)).singularCohomologyπ
    (Fp 2) (ZMod 2) (Fp 2) (d + 1) (signThom d))) (zeroSection_comp_fst d X)).trans ?_
  exact (RelativeDouble.pull_pull (Fp 2) _ (originSection d) (d + 1) _).symm

/-- The normalization of a nonzero vector. -/
def normSphere (v : {v : SignSpace d // v ≠ 0}) : TopComb.Examples.Sphere d :=
  ⟨‖v.val‖⁻¹ • v.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)⟩

lemma continuous_normSphere : Continuous (normSphere d) :=
  ((continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.mpr v.property).smul
    continuous_subtype_val).subtype_mk _

lemma normSphere_smul (g : C2) (v : {v : SignSpace d // v ≠ 0}) :
    normSphere d ⟨g • v.val, (smul_ne_zero_iff_ne g).2 v.property⟩ = g • normSphere d v := by
  apply Subtype.ext
  rw [TopComb.FadellHusseini.smul_sphere, TauCeti.Sphere.coe_intUnits_smul]
  change ‖g • v.val‖⁻¹ • g • v.val =
    (((TopComb.FadellHusseini.toUnits g : ℤ)) : ℝ) • (‖v.val‖⁻¹ • v.val)
  rw [sign_smul]
  rcases Int.units_eq_one_or (TopComb.FadellHusseini.toUnits g) with h | h
  · simp [h]
  · rw [h, Units.neg_smul, one_smul, norm_neg, smul_neg]
    simp

/-- The projection `S^d × X → X`. -/
def sphereProj : EquivariantMap C2 (TopComb.Examples.Sphere d × X) X :=
  ⟨ContinuousMap.snd, fun _ _ => rfl⟩

/-- The normalization of the first coordinate. -/
def normMap : EquivariantMap C2 (borelNonzero C2 X (SignSpace d))
    (TopComb.Examples.Sphere d × X) where
  toFun p := (normSphere d ⟨p.val.1, p.property⟩, p.val.2)
  continuous_toFun := ((continuous_normSphere d).comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  map_smul' g p := Prod.ext (normSphere_smul d g ⟨p.val.1, p.property⟩) rfl

/-- A class of the equivariant cohomology of `X` that vanishes on `S^d × X` is a multiple of the
Euler class of `d + 1` sign lines. -/
theorem absolute_gysin_kernel (i : ℕ) (a : H (Fp 2) (TopCat.of (borelSpace C2 X)) (d + 1 + i))
    (ha : pull (Fp 2) (TopCat.ofHom (borelMap (sphereProj d X))) (d + 1 + i) a = 0) :
    ∃ c : H (Fp 2) (TopCat.of (borelSpace C2 X)) i,
      (TopCat.of (borelSpace C2 X)).singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom
        (d + 1) i (d + 1 + i) rfl (eulerOver d X) c = a := by
  let P := borelPair (borelNonzero C2 X (SignSpace d))
  let pr : P.fst ⟶ TopCat.of (borelSpace C2 X) :=
    TopCat.ofHom (borelMap (borelSndProj C2 (SignSpace d) X))
  let s : TopCat.of (borelSpace C2 X) ⟶ P.fst :=
    TopCat.ofHom (borelMap (borelZeroSection C2 X (SignSpace d)))
  have hs : s ≫ pr = 𝟙 _ := by
    apply TopCat.ext
    intro z
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    change borelMap (borelSndProj C2 (SignSpace d) X)
      (borelMap (borelZeroSection C2 X (SignSpace d)) (borelMk C2 e x)) = borelMk C2 e x
    rw [borelMap_mk, borelMap_mk]
    rfl
  have hn : P.map ≫ pr = TopCat.ofHom (borelMap (normMap d X)) ≫
      TopCat.ofHom (borelMap (sphereProj d X)) := by
    apply TopCat.ext
    intro z
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    change borelMap (borelSndProj C2 (SignSpace d) X)
      (borelMap (Volovikov.subMulActionIncl (borelNonzero C2 X (SignSpace d))) (borelMk C2 e x)) =
        borelMap (sphereProj d X) (borelMap (normMap d X) (borelMk C2 e x))
    rw [borelMap_mk, borelMap_mk, borelMap_mk, borelMap_mk]
    rfl
  have h0 : TopCat.singularCohomologyMap P.map (d + 1 + i) (pull (Fp 2) pr (d + 1 + i) a) = 0 := by
    refine (RelativeDouble.pull_pull (Fp 2) P.map pr (d + 1 + i) a).trans ?_
    rw [hn]
    refine (RelativeDouble.pull_pull (Fp 2) _ (TopCat.ofHom (borelMap (sphereProj d X))) _
      a).symm.trans ?_
    rw [ha, map_zero]
  have hex := P.singularCohomology_exact_space (Fp 2) (ZMod 2) (Fp 2) (d + 1 + i)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex (pull (Fp 2) pr (d + 1 + i) a) h0
  obtain ⟨c, rfl⟩ := (thomOver_bijective d X i (d + 1 + i) (by omega)).2 y
  refine ⟨c, ?_⟩
  have h1 : pull (Fp 2) s (d + 1 + i) (pull (Fp 2) pr (d + 1 + i) a) = a := by
    refine (RelativeDouble.pull_pull (Fp 2) s pr (d + 1 + i) a).trans ?_
    rw [hs]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := Fp 2) (k := ZMod 2)
      (M := Fp 2) (TopCat.of (borelSpace C2 X)) (d + 1 + i)) a
  have hsc : pull (Fp 2) s i (pull (Fp 2) pr i c) = c := by
    refine (RelativeDouble.pull_pull (Fp 2) s pr i c).trans ?_
    rw [hs]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := Fp 2) (k := ZMod 2)
      (M := Fp 2) (TopCat.of (borelSpace C2 X)) i) c
  rw [← h1]
  refine Eq.trans ?_ (congrArg (pull (Fp 2) s (d + 1 + i)) hy)
  have h2 : (borelPair (borelNonzero C2 X (SignSpace d))).pullbackCup (Fp 2) pr (d + 1) i
      (d + 1 + i) (by omega) (thomOver d X) c = P.singularCup (ZMod 2) (λ_ (Fp 2)).inv
        (λ_ (Fp 2)).hom i (d + 1) (d + 1 + i) (by omega) (pull (Fp 2) pr i c) (thomOver d X) :=
    BorelDimension.pullbackCup_eq pr (by omega) (thomOver d X) c
  have h3 := TopPair.singularCohomologyπ_singularCup (ZMod 2) P (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom
    i (d + 1) (d + 1 + i) (by omega) (pull (Fp 2) pr i c) (thomOver d X)
  have h4 := TopCat.singularCup_naturality s (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom
    i (d + 1) (d + 1 + i) (by omega) (pull (Fp 2) pr i c)
      (P.singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2) (d + 1) (thomOver d X))
  refine Eq.trans ?_ (congrArg (pull (Fp 2) s (d + 1 + i))
    ((congrArg (P.singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2) (d + 1 + i)) h2).trans h3)).symm
  refine Eq.trans ?_ h4
  refine (cup_symm (TopCat.of (borelSpace C2 X)) (by omega) rfl c (eulerOver d X)).trans ?_
  exact (congrArg₂ (fun u v => (TopCat.of (borelSpace C2 X)).singularCup (ZMod 2)
    (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom i (d + 1) (d + 1 + i) (by omega) u v) hsc
      (zeroSection_thomOver d X)).symm

end Absolute

/-! ### The relative statement -/

section Relative

variable (d : ℕ) {X : Type} [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]
  (A : SubMulAction C2 X)

/-- The map of Borel pairs induced by the projection `S^d × (X, A) → (X, A)`. -/
def spherePair :
    borelPair (TopComb.OrbitPairs.prodRight (TopComb.Examples.Sphere d) A) ⟶ borelPair A :=
  liftPair (sphereProj d X) fun _ h => h

/-- The identification of the product of the sphere with the double of `A` and the double of the
product. -/
def sphereSwap : EquivariantMap C2 (TopComb.Examples.Sphere d × Double (A : Set X))
    (Double (TopComb.OrbitPairs.prodRight (TopComb.Examples.Sphere d) A :
      Set (TopComb.Examples.Sphere d × X))) where
  toFun z := ⟨((z.1, z.2.val.1), z.2.val.2), z.2.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_fst.prodMk ?_).prodMk ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  map_smul' _ _ := rfl

lemma embedDouble_restrict_zero {n : ℕ} (z : (borelPair A).singularCohomology (Fp 2) (ZMod 2)
    (Fp 2) n) (hz : TopPair.singularCohomologyMap (spherePair d A) n z = 0) :
    pull (Fp 2) (TopCat.ofHom (borelMap (sphereProj d (Double (A : Set X))))) n
      (embedDouble A n z) = 0 := by
  have h := embedDouble_natural (sphereProj d X)
    (A := TopComb.OrbitPairs.prodRight (TopComb.Examples.Sphere d) A) (B := A) (fun _ h => h) n z
  have h0 : embedDouble (TopComb.OrbitPairs.prodRight (TopComb.Examples.Sphere d) A) n
      (TopPair.singularCohomologyMap (spherePair d A) n z) = 0 :=
    (congrArg (embedDouble (TopComb.OrbitPairs.prodRight (TopComb.Examples.Sphere d) A) n)
      hz).trans (map_zero _)
  have hh := congrArg (pull (Fp 2) (TopCat.ofHom (borelMap (sphereSwap d A))) n)
    (h.symm.trans h0)
  rw [map_zero, RelativeDouble.pull_pull] at hh
  have he : TopCat.ofHom (borelMap (sphereSwap d A)) ≫ TopCat.ofHom (borelMap (doubleMap
      (A := TopComb.OrbitPairs.prodRight (TopComb.Examples.Sphere d) A) (B := A)
        (sphereProj d X) (fun _ h => h))) =
      TopCat.ofHom (borelMap (sphereProj d (Double (A : Set X)))) := by
    apply TopCat.ext
    intro v
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective v
    change borelMap (doubleMap (A := TopComb.OrbitPairs.prodRight (TopComb.Examples.Sphere d) A)
      (B := A) (sphereProj d X) (fun _ h => h)) (borelMap (sphereSwap d A) (borelMk C2 e x)) =
        borelMap (sphereProj d (Double (A : Set X))) (borelMk C2 e x)
    rw [borelMap_mk, borelMap_mk, borelMap_mk]
    rfl
  rwa [he] at hh

omit [ContinuousConstSMul C2 X] in
lemma eulerOver_fold : foldPull A (d + 1) (eulerOver d X) = eulerOver d (Double (A : Set X)) := by
  refine (RelativeDouble.pull_pull (Fp 2) (TopCat.ofHom (borelMap (foldMap A)))
    (borelProjHom C2 X) (d + 1) (signEuler d)).trans ?_
  refine congrArg (fun f => pull (Fp 2) f (d + 1) (signEuler d)) ?_
  exact congrArg TopCat.ofHom (borelBaseProj_comp_borelMap (foldMap A))

/-- A relative equivariant class that vanishes on the product with `S^d` is a multiple of the Euler
class of `d + 1` sign lines. -/
theorem relative_gysin_kernel (i : ℕ)
    (z : (borelPair A).singularCohomology (Fp 2) (ZMod 2) (Fp 2) (d + 1 + i))
    (hz : TopPair.singularCohomologyMap (spherePair d A) (d + 1 + i) z = 0) :
    ∃ y : (borelPair A).singularCohomology (Fp 2) (ZMod 2) (Fp 2) i,
      relativeCup A rfl (eulerOver d X) y = z := by
  let D := Double (A : Set X)
  let DX := TopCat.of (borelSpace C2 D)
  let BX := TopCat.of (borelSpace C2 X)
  let e := eulerOver d X
  let eD := eulerOver d D
  have heD : foldPull A (d + 1) e = eD := eulerOver_fold d A
  obtain ⟨a, ha⟩ := absolute_gysin_kernel d D i (embedDouble A (d + 1 + i) z)
    (embedDouble_restrict_zero d A z hz)
  let c : H (Fp 2) BX i := bottomPull A i a
  have hc : BX.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl
      e c = 0 := by
    have hn := TopCat.singularCup_naturality (TopCat.ofHom (borelMap (bottomMap A))) (ZMod 2)
      (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl eD a
    rw [ha] at hn
    have heb : bottomPull A (d + 1) eD = e := heD ▸ bottom_fold_split A (d + 1) e
    have hx : bottomPull A (d + 1 + i) (embedDouble A (d + 1 + i) z) = 0 :=
      (exact_embedDouble A (d + 1 + i) _).2 ⟨z, rfl⟩
    change BX.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl
      (bottomPull A (d + 1) eD) c =
        bottomPull A (d + 1 + i) (embedDouble A (d + 1 + i) z) at hn
    rwa [heb, hx] at hn
  have hf : DX.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl
      eD (foldPull A i c) = 0 := by
    have hn := TopCat.singularCup_naturality (TopCat.ofHom (borelMap (foldMap A))) (ZMod 2)
      (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl e c
    change DX.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl
      (foldPull A (d + 1) e) (foldPull A i c) = foldPull A (d + 1 + i)
        (BX.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl
          e c) at hn
    rwa [heD, hc, map_zero] at hn
  let a' : H (Fp 2) DX i := a - foldPull A i c
  have hb : bottomPull A i a' = 0 := by
    simp only [a', map_sub, bottom_fold_split, c, sub_self]
  obtain ⟨y, hy⟩ := (exact_embedDouble A i a').1 hb
  refine ⟨y, embedDouble_injective A (d + 1 + i) ?_⟩
  rw [embedDouble_cup, eulerOver_fold, hy]
  change DX.singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom (d + 1) i (d + 1 + i) rfl
    eD (a - foldPull A i c) = _
  rw [map_sub, hf, sub_zero]
  exact ha

end Relative

section Cone

variable (d : ℕ) (X : Type) [TopologicalSpace X] [MulAction C2 X] [ContinuousConstSMul C2 X]

lemma actualCup_eq_relativeCup (i : ℕ) (w : Coh 2 (d + 1)) (y : ActualRel X i) :
    actualCup (d + 1) i w y = relativeCup (coneBase C2 X) rfl (actualBase X (d + 1) w) y :=
  BorelDimension.pullbackCup_eq (k := ZMod 2) (P := conePairBorel C2 X)
    (Z := TopCat.of (classifyingSpace C2)) (borelProjHom C2 (BorelDimension.Cone X))
    (n := i) (p := d + 1) (m := d + 1 + i) rfl y w

lemma actualBase_signEuler :
    actualBase X (d + 1) (signEuler d) = eulerOver d (BorelDimension.Cone X) := rfl

lemma restrictionMap_eq_spherePair :
    restrictionMap (TopComb.Examples.Sphere d) X = spherePair d (coneBase C2 X) := rfl

/-- **Divisibility by the Euler class.** A relative class of the cone pair of `X` that vanishes
after restriction to `S^d` is divisible by `w^{d+1}`, where `w` is the generator of `H¹(Bℤ/2; 𝔽₂)`.
This is the exact sequence in the proof of Lemma 7 of *Counterexamples to the topological
Hedetniemi conjecture* for `b = d + 1`. -/
theorem sign_cone_gysin (s : Coh 2 1) (hs : s ≠ 0) (i : ℕ) (z : ActualRel X (d + 1 + i))
    (hz : restrictionPull (TopComb.Examples.Sphere d) X (d + 1 + i) z = 0) :
    ∃ y : ActualRel X i, actualCup (d + 1) i (sPow 2 s (d + 1)) y = z := by
  obtain ⟨y, hy⟩ := relative_gysin_kernel d (coneBase C2 X) i z hz
  obtain ⟨c, hc⟩ := TopComb.CyclicCohomologyRing.exists_smul_sPow hs (d + 1) (signEuler d)
  refine ⟨c • y, ?_⟩
  rw [actualCup_eq_relativeCup, map_smul, ← hy, ← actualBase_signEuler, ← hc, map_smul]
  exact (map_smul (((conePairBorel C2 X).singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom
    (d + 1) i (d + 1 + i) rfl).flip y) c _).symm

end Cone

end TopComb.Hedetniemi.SignGysin
