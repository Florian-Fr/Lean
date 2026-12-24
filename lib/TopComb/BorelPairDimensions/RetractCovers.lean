module

public import TopComb.Cohomology.BorelEulerTransgression
public import TopComb.Cohomology.BorelCyclicDimension

/-!
# Dimensions of the cohomology of cyclic covers relative to a retract

Let `q : E → B` be a covering with group `ℤ/p`, `p` prime, that has the periodic resolution, and let
`ε : E → E` be an equivariant idempotent map over an idempotent map `ε' : B → B`. Think of the
retraction of `E` onto an invariant retract `E'`. The kernel of `ε^*` in the cohomology of `E` is
the cohomology of the pair `(E, E')`. We bound the dimension of the kernel of `ε'^*` in degree `i`
by the sum of the dimensions of the kernels of `ε^*` in the degrees `≤ i`. If equality holds, then
`q^*` maps the kernel of `ε'^*` onto the kernel of `ε^*` in the degrees `j ≤ i` with `i - j` even.
This is the relative form of `TopComb.BorelCyclicDegrees.dimension_cover`; compare
T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.16) and (4.17).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity

section Classes

variable {p : ℕ} [Fact p.Prime] {Y Z : TopCat.{0}} {i : ℕ}

/-- The cohomology class of a cocycle. -/
def classOfCocycle (x : Cc p Y i) (hx : dC x = 0) : H p Y i :=
  (cochains p Y).homologyπ i ((cochains p Y).moduleCatCyclesMk x (i + 1) (by simp) hx)

omit [Fact p.Prime] in
/-- The cochain underlying the cycle of a cocycle. -/
theorem iCycles_ofCocycle (x : Cc p Y i) (hx : dC x = 0) :
    @Eq (Cc p Y i) ((cochains p Y).iCycles i
      ((cochains p Y).moduleCatCyclesMk x (i + 1) (by simp) hx)) x :=
  HomologicalComplex.iCycles_moduleCatCyclesMk ..

/-- Pullback of the class of a cocycle. -/
theorem coverPull_classOfCocycle (f : Y ⟶ Z) (x : Cc p Z i) (hx : dC x = 0) :
    coverPull f i (classOfCocycle x hx) =
      classOfCocycle (pbC f x) (by rw [← pbC_dC, hx, pbC_zero]) := by
  let c := (cochains p Z).moduleCatCyclesMk x (i + 1) (by simp) hx
  have e : HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap f) i c =
      (cochains p Y).moduleCatCyclesMk (pbC f x) (i + 1) (by simp)
        (by change dC (pbC f x) = 0; rw [← pbC_dC, hx, pbC_zero]) := by
    apply (cochains p Y).moduleCat_iCycles_injective
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    have hc' : (cochains p Z).iCycles i c = x := HomologicalComplex.iCycles_moduleCatCyclesMk ..
    erw [hc', HomologicalComplex.iCycles_moduleCatCyclesMk]
    rfl
  change TopCat.singularCohomologyMap f i ((cochains p Z).homologyπ i c) = _
  rw [classOfCocycle, ← e, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality]

omit [Fact p.Prime] in
/-- The class of the zero cocycle. -/
theorem classOfCocycle_eq_zero {x : Cc p Y i} (hx : dC x = 0) (h : x = 0) :
    classOfCocycle x hx = 0 := by
  have e : (cochains p Y).moduleCatCyclesMk x (i + 1) (by simp) hx = 0 := by
    apply (cochains p Y).moduleCat_iCycles_injective
    exact (HomologicalComplex.iCycles_moduleCatCyclesMk ..).trans (h.trans (map_zero _).symm)
  rw [classOfCocycle, e, map_zero]

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- The classes of a linear family of cocycles. -/
theorem classFamily_eq (f : V →ₗ[ZMod p] Cc p Y i) (hf : ∀ v, dC (f v) = 0) (v : V) :
    classFamily f hf v = classOfCocycle (f v) (hf v) := by
  refine congrArg ((cochains p Y).homologyπ i) ((cochains p Y).moduleCat_iCycles_injective _ ?_)
  exact (cycleFamily_apply f hf v).trans (iCycles_ofCocycle (f v) (hf v)).symm

end Classes

section Retract

variable {p : ℕ} [Fact p.Prime] {Y : TopCat.{0}} {ε : Y ⟶ Y}

/-- The kernel of the map `ε^*` of an idempotent map `ε : Y → Y` in degree `i`, that is the
cohomology of `Y` relative to the image of `ε`. -/
abbrev retractKernel (ε : Y ⟶ Y) (i : ℕ) : Submodule (ZMod p) (H p Y i) :=
  LinearMap.ker (coverPull (p := p) ε i)

/-- The projection `1 - ε^*` on cochains. -/
def retractProj (ε : Y ⟶ Y) (i : ℕ) : Cc p Y i →ₗ[ZMod p] Cc p Y i :=
  LinearMap.id - pullC ε i

/-- The projection of a cochain. -/
theorem retractProj_apply {i : ℕ} (x : Cc p Y i) : retractProj ε i x = x - pbC ε x := rfl

/-- The projection commutes with the coboundary. -/
theorem dC_retractProj {i : ℕ} (x : Cc p Y i) :
    dC (retractProj ε i x) = retractProj ε (i + 1) (dC x) := by
  rw [retractProj_apply, retractProj_apply, dC_sub, pbC_dC]

/-- The projection is the identity on cochains with `ε^* x = 0`. -/
theorem retractProj_of_eq_zero {i : ℕ} {x : Cc p Y i} (hx : pbC ε x = 0) :
    retractProj ε i x = x := by
  rw [retractProj_apply, hx, sub_zero]

/-- The projection has values in the kernel of `ε^*`. -/
theorem pbC_retractProj (hε : ε ≫ ε = ε) {i : ℕ} (x : Cc p Y i) :
    pbC ε (retractProj ε i x) = 0 := by
  rw [retractProj_apply, pbC_sub, pbC_comp, hε, sub_self]

/-- The projection in cohomology. -/
theorem sub_coverPull_mem (hε : ε ≫ ε = ε) {i : ℕ} (x : H p Y i) :
    x - coverPull ε i x ∈ retractKernel (p := p) ε i := by
  have h : coverPull (p := p) ε i (coverPull ε i x) = coverPull ε i x := by
    change TopCat.singularCohomologyMap ε i (TopCat.singularCohomologyMap ε i x) = _
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hε]
    rfl
  exact LinearMap.mem_ker.2 (by rw [map_sub, h, sub_self])

end Retract

section Cover

variable {p : ℕ} [Fact p.Prime] {E B : TopCat.{0}} [MulAction (Cg p) E]
  [ContinuousConstSMul (Cg p) E] {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))
  {σ : Cc p E 0} (hσ : normC σ = one E) {ε : E ⟶ E} (hε : ε ≫ ε = ε)
  (hs : ∀ g : Cg p, shift E g ≫ ε = ε ≫ shift E g) {ε' : B ⟶ B} (hε' : ε' ≫ ε' = ε')
  (hqε : ε ≫ q = q ≫ ε')
  {V : Type} [AddCommGroup V] [Module (ZMod p) V]

include hq hε' hqε in
/-- Classes of cocycles in the kernel of `g - 1` and of `ε^*` come from the kernel of `ε'^*`. -/
theorem exists_retractKernel_coverPull {i : ℕ} (x : Cc p E i) (hx : dC x = 0)
    (ha : cyclicOp true i x = 0) (h₀ : pbC ε x = 0) :
    ∃ w ∈ retractKernel (p := p) ε' i, coverPull q i w = classOfCocycle x hx := by
  obtain ⟨b, rfl⟩ := exists_pbC hq x ha
  have hb : dC b = 0 := injective_pbC hq (by rw [pbC_dC, hx, pbC_zero])
  refine ⟨_, sub_coverPull_mem hε' (classOfCocycle b hb), ?_⟩
  have h : coverPull (p := p) q i (coverPull ε' i (classOfCocycle b hb)) = 0 := by
    rw [coverPull_classOfCocycle, coverPull_classOfCocycle]
    exact classOfCocycle_eq_zero _ (by rw [pbC_comp, ← hqε, ← pbC_comp, h₀])
  rw [map_sub, h, sub_zero, coverPull_classOfCocycle]

include hq hσ hε hs hε' hqε in
/-- **The induction on the degree** for a linear family of cocycles in the kernel of `ε^*` that is
independent modulo boundaries in the kernel of the chosen operator of the periodic resolution. -/
theorem dimension_retract_kernel (i : ℕ)
    (hfin : ∀ j, FiniteDimensional (ZMod p) (retractKernel (p := p) ε j))
    (a : Bool) (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0)
    (ha : ∀ v, cyclicOp a i (f v) = 0) (h₀ : ∀ v, pbC ε (f v) = 0)
    (hind : ∀ v, cyclicBoundary a i (f v) → v = 0) :
    FiniteDimensional (ZMod p) V ∧ (Module.finrank (ZMod p) V ≤
      ∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (retractKernel (p := p) ε j)) ∧
    ((∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (retractKernel (p := p) ε j)) ≤
        Module.finrank (ZMod p) V → ∀ j, j ≤ i → a = decide ((i - j) % 2 = 0) →
          ∀ z ∈ retractKernel (p := p) ε j, ∃ w ∈ retractKernel (p := p) ε' j,
            coverPull q j w = z) := by
  have hmem {i : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V] (f : V →ₗ[ZMod p] Cc p E i)
      (hf : ∀ v, dC (f v) = 0) (h₀ : ∀ v, pbC ε (f v) = 0) (v : V) :
      classFamily f hf v ∈ retractKernel (p := p) ε i := by
    refine LinearMap.mem_ker.2 ?_
    rw [classFamily_eq, coverPull_classOfCocycle]
    exact classOfCocycle_eq_zero _ (h₀ v)
  have hsurj {i : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V] (f : V →ₗ[ZMod p] Cc p E i)
      (hf : ∀ v, dC (f v) = 0) (h₀ : ∀ v, pbC ε (f v) = 0) (ha : ∀ v, cyclicOp true i (f v) = 0)
      (h : Function.Surjective ((classFamily f hf).codRestrict _ (hmem f hf h₀)))
      (z : H p E i) (hz : z ∈ retractKernel (p := p) ε i) :
      ∃ w ∈ retractKernel (p := p) ε' i, coverPull q i w = z := by
    obtain ⟨v, hv⟩ := h ⟨z, hz⟩
    have hv' : classFamily f hf v = z := congrArg Subtype.val hv
    rw [← hv', classFamily_eq]
    exact exists_retractKernel_coverPull hq hε' hqε _ (hf v) (ha v) (h₀ v)
  induction i generalizing a V with
  | zero =>
    let L := (classFamily f hf).codRestrict _ (hmem f hf h₀)
    have hi : Function.Injective L := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => hind v ?_
      have e := (cochains p E).moduleCat_eq_zero_of_homologyπ_eq_zero (n := 0)
        (by simp) (cycleFamily f hf v) (congrArg Subtype.val hv)
      change f v = 0
      rw [← cycleFamily_apply f hf, e, map_zero]
      rfl
    have hdim : FiniteDimensional (ZMod p) V := Module.Finite.of_injective _ hi
    rw [Finset.sum_range_one]
    have he := LinearMap.finrank_le_finrank_of_injective hi
    refine ⟨hdim, he, fun h j hj ha' => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain rfl : a = true := ha'
    exact hsurj f hf h₀ ha
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (he.antisymm h)).mp hi)
  | succ i ih =>
    let L := (classFamily f hf).codRestrict _ (hmem f hf h₀)
    have hL : LinearMap.ker L = LinearMap.ker (classFamily f hf) :=
      LinearMap.ker_codRestrict _ _ _
    obtain ⟨g', hg'⟩ := primitivesFamily f hf
    let g : LinearMap.ker L →ₗ[ZMod p] Cc p E i :=
      (retractProj ε i).comp (g'.comp (LinearEquiv.ofEq _ _ hL).toLinearMap)
    have hg (w : LinearMap.ker L) : dC (g w) = f w := by
      change dC (retractProj ε i _) = _
      rw [dC_retractProj, LinearMap.comp_apply, hg']
      exact retractProj_of_eq_zero (h₀ _)
    have hi := ih (!a) ((cyclicOp a i).comp g)
      (fun w => by rw [LinearMap.comp_apply, ← cyclicOp_dC, hg, ha])
      (fun w => cyclicOp_comp a (g w))
      (fun w => by
        rw [LinearMap.comp_apply, ← BorelEuler.cyclicOp_pbC ε hs]
        change cyclicOp a i (pbC ε (retractProj ε i _)) = 0
        rw [pbC_retractProj hε, map_zero])
      (fun w hw => Subtype.ext (hind w (by rw [← hg]; exact cyclicBoundary_lift hq hσ a (g w) hw)))
    have : Module.Finite (ZMod p) (LinearMap.ker L) := hi.1
    have : Module.Finite (ZMod p) (V ⧸ LinearMap.ker L) :=
      Module.Finite.equiv L.quotKerEquivRange.symm
    have : Module.Finite (ZMod p) V := Module.Finite.of_submodule_quotient (LinearMap.ker L)
    have hr := L.finrank_range_add_finrank_ker
    have hl := L.range.finrank_le
    have hk := hi.2.1
    rw [Finset.sum_range_succ]
    refine ⟨this, by omega, fun h j hj ha' => ?_⟩
    by_cases hj' : j = i + 1
    · subst j
      obtain rfl : a = true := by simpa using ha'
      exact hsurj f hf h₀ ha
        (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (show
          Module.finrank (ZMod p) (LinearMap.range L) =
            Module.finrank (ZMod p) (retractKernel (p := p) ε (i + 1)) by omega)))
    · refine hi.2.2 (by omega) j (by omega) ?_
      rw [ha']
      by_cases h' : (i - j) % 2 = 0
      · simp [h', show (i + 1 - j) % 2 ≠ 0 by omega]
      · simp [h', show (i + 1 - j) % 2 = 0 by omega]

include hq hσ hε hs hε' hqε in
/-- **The dimension of the cohomology of the base relative to a retract** is bounded by that of the
total space, and equality forces the map `q^*` to be surjective in the degrees of the same parity.
-/
theorem dimension_retract_cover (i : ℕ)
    (hfin : ∀ j, FiniteDimensional (ZMod p) (retractKernel (p := p) ε j)) :
    FiniteDimensional (ZMod p) (retractKernel (p := p) ε' i) ∧
      (Module.finrank (ZMod p) (retractKernel (p := p) ε' i) ≤
        ∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (retractKernel (p := p) ε j)) ∧
      ((∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (retractKernel (p := p) ε j)) ≤
        Module.finrank (ZMod p) (retractKernel (p := p) ε' i) → ∀ j, j ≤ i → (i - j) % 2 = 0 →
          ∀ z ∈ retractKernel (p := p) ε j, ∃ w ∈ retractKernel (p := p) ε' j,
            coverPull q j w = z) := by
  let π : (cochains p B).cycles i →ₗ[ZMod p] H p B i := ((cochains p B).homologyπ i).hom
  obtain ⟨s, hs'⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((cochains p B).moduleCat_homologyπ_surjective i))
  let c : H p B i →ₗ[ZMod p] Cc p B i := ((cochains p B).iCycles i).hom.comp s
  have hc (v : H p B i) : dC (c v) = 0 := (cochains p B).moduleCat_d_iCycles_apply i (i + 1) (s v)
  have hcl (v : H p B i) : classOfCocycle (c v) (hc v) = v := by
    refine Eq.trans (congrArg ((cochains p B).homologyπ i) ?_) (LinearMap.congr_fun hs' v)
    exact (cochains p B).moduleCat_iCycles_injective _
      (HomologicalComplex.iCycles_moduleCatCyclesMk ..)
  let f : retractKernel (p := p) ε' i →ₗ[ZMod p] Cc p B i :=
    (retractProj ε' i).comp (c.comp (Submodule.subtype _))
  have hf (v) : dC (f v) = 0 := by
    change dC (retractProj ε' i (c v)) = 0
    rw [dC_retractProj, hc, map_zero]
  have h₀ (v) : pbC ε' (f v) = 0 := pbC_retractProj hε' _
  have H := dimension_retract_kernel hq hσ hε hs hε' hqε i hfin true ((pullC q i).comp f)
    (fun v ↦ by
      change dC (pbC q (f v)) = 0
      rw [← pbC_dC, hf, pbC_zero])
    (fun v ↦ diff_pbC hq (f v))
    (fun v ↦ by
      change pbC ε (pbC q (f v)) = 0
      rw [pbC_comp, hqε, ← pbC_comp, h₀, pbC_zero])
    (fun v hv ↦ ?_)
  · exact ⟨H.1, H.2.1, fun h j hj hj' ↦ H.2.2 h j hj (by simp [hj'])⟩
  have hb : ∃ x : Cc p B i, (∃ (y : (cochains p B).cycles i), (cochains p B).iCycles i y = x ∧
      π y = 0) ∧ x = f v := by
    cases i with
    | zero =>
      have e' : f v = 0 := injective_pbC hq (hv.trans (pbC_zero q).symm)
      exact ⟨0, ⟨0, map_zero _, map_zero _⟩, e'.symm⟩
    | succ i =>
      obtain ⟨y, hy, he⟩ := hv
      obtain ⟨x, rfl⟩ := exists_pbC hq y hy
      have e : dC x = f v := injective_pbC hq ((pbC_dC q x).trans he)
      refine ⟨_, ⟨(cochains p B).toCycles i (i + 1) x, rfl,
        ((cochains p B).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ i) _).mpr
          ⟨x, rfl⟩⟩, ?_⟩
      exact (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans e
  obtain ⟨x, ⟨y, hy, hy'⟩, hx⟩ := hb
  have h₁ : classOfCocycle (f v) (hf v) = 0 := by
    refine Eq.trans (congrArg ((cochains p B).homologyπ i) ?_) hy'
    refine (cochains p B).moduleCat_iCycles_injective _ ?_
    exact (HomologicalComplex.iCycles_moduleCatCyclesMk ..).trans (hx.symm.trans hy.symm)
  have h₂ : classOfCocycle (f v) (hf v) = v.1 := by
    have hd : dC (pbC ε' (c v.1)) = 0 := by rw [← pbC_dC, hc, pbC_zero]
    have h₃ : classOfCocycle (pbC ε' (c v.1)) hd = 0 :=
      (coverPull_classOfCocycle ε' _ (hc v.1)).symm.trans ((congrArg _ (hcl v.1)).trans v.2)
    have h₄ : classOfCocycle (f v) (hf v) =
        classOfCocycle (c v.1) (hc v.1) - classOfCocycle (pbC ε' (c v.1)) hd := by
      refine Eq.trans (congrArg ((cochains p B).homologyπ i) ?_) (map_sub _ _ _)
      refine (cochains p B).moduleCat_iCycles_injective _ ?_
      refine (iCycles_ofCocycle (f v) (hf v)).trans ?_
      refine Eq.trans ?_ (map_sub ((cochains p B).iCycles i).hom _ _).symm
      exact congrArg₂ (fun a b : Cc p B i ↦ a - b) (iCycles_ofCocycle _ (hc v.1)).symm
        (iCycles_ofCocycle _ hd).symm
    rw [h₄, h₃, sub_zero, hcl]
  exact Subtype.ext (h₂.symm.trans h₁)

end Cover

end TopComb.BorelCyclicDegrees
