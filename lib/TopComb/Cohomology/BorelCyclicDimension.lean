module

public import TopComb.Cohomology.BorelSpecializationFixed
public import TopComb.Cohomology.BorelLerayHirsch
public import TopComb.Cohomology.BorelBasics

/-!
# A dimension bound for cyclic Borel cohomology

For the cyclic cover `EG × X → X_G`, alternate the operators `g - 1` and the norm on cochains.
In degree `n` the kernel of the map from cohomology of one operator's kernel to ordinary
cohomology embeds into degree `n - 1` of the other kernel. Rank-nullity and induction bound the
dimension of `Hⁿ_G(X)` by the sum of the first `n + 1` Betti numbers of `X`. This is the outer
inequality in tom Dieck, *Transformation Groups*, III.(4.17), for a cyclic group of prime order.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity

section Linear

variable {k M V W : Type} [Field k] [AddCommGroup M] [AddCommGroup V] [AddCommGroup W]
  [Module k M] [Module k V] [Module k W]

/-- Make a pointwise choice of primitives linear. -/
lemma linear_lift (d : M →ₗ[k] W) (f : V →ₗ[k] W) (h : ∀ v, ∃ x, d x = f v) :
    ∃ g : V →ₗ[k] M, ∀ v, d (g v) = f v := by
  have hs : Function.Surjective d.rangeRestrict := by
    rintro ⟨z, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨s, he⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨s.comp (f.codRestrict (LinearMap.range d) h), fun v => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun he ⟨f v, h v⟩)

end Linear

section Cochains

variable {p : ℕ} [Fact p.Prime] {E B : TopCat.{0}} [MulAction (Cg p) E]
  [ContinuousConstSMul (Cg p) E] {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))
  {σ : Cc p E 0} (hσ : normC σ = one E)

def pullC (q : E ⟶ B) (i : ℕ) : Cc p B i →ₗ[ZMod p] Cc p E i where
  toFun := pbC q
  map_add' := pbC_add q
  map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _

/-- The two alternating operators of the cyclic resolution. -/
def cyclicOp (a : Bool) (i : ℕ) : Cc p E i →ₗ[ZMod p] Cc p E i :=
  if a then (pullC (shift E (Multiplicative.ofAdd (1 : ZMod p))) i) - LinearMap.id
  else ∑ g : Cg p, pullC (shift E g) i

lemma cyclicOp_true {i : ℕ} (x : Cc p E i) : cyclicOp true i x = diff x := rfl

lemma cyclicOp_false {i : ℕ} (x : Cc p E i) : cyclicOp false i x = normC x := by
  simp only [cyclicOp, Bool.false_eq_true, ↓reduceIte, LinearMap.sum_apply]
  rfl

lemma cyclicOp_comp (a : Bool) {i : ℕ} (x : Cc p E i) :
    cyclicOp (!a) i (cyclicOp a i x) = 0 := by
  cases a
  · rw [cyclicOp_false]; exact diff_normC _
  · rw [Bool.not_true, cyclicOp_false]; exact normC_diff _

lemma cyclicOp_dC (a : Bool) {i : ℕ} (x : Cc p E i) :
    cyclicOp a (i + 1) (dC x) = dC (cyclicOp a i x) := by
  cases a
  · rw [cyclicOp_false, cyclicOp_false, dC_normC]
  · exact (dC_diff _).symm

include hq hσ in
lemma cyclicOp_exact (a : Bool) {i : ℕ} (x : Cc p E i) (hx : cyclicOp (!a) i x = 0) :
    ∃ y, cyclicOp a i y = x := by
  cases a
  · obtain ⟨w, rfl⟩ := exists_pbC hq x hx
    exact ⟨cupL 0 i i (zero_add _) σ (pbC q w), by
      rw [cyclicOp_false, normC_cup hq, hσ, cupL_one_left]⟩
  · rw [Bool.not_true, cyclicOp_false] at hx
    exact exists_diff hq x hx

/-- Coboundaries in the kernel of one operator, with degree zero included. -/
def cyclicBoundary (a : Bool) : ∀ i, Cc p E i → Prop
  | 0, x => x = 0
  | i + 1, x => ∃ y : Cc p E i, cyclicOp a i y = 0 ∧ dC y = x

include hq hσ in
lemma cyclicBoundary_lift (a : Bool) {i : ℕ} (x : Cc p E i)
    (hx : cyclicBoundary (!a) i (cyclicOp a i x)) :
    cyclicBoundary a (i + 1) (dC x) := by
  cases i with
  | zero => exact ⟨x, hx, rfl⟩
  | succ i =>
    obtain ⟨y, hy, he⟩ := hx
    obtain ⟨w, rfl⟩ := cyclicOp_exact hq hσ a y hy
    exact ⟨x - dC w, by rw [map_sub, cyclicOp_dC, he, sub_self],
      by rw [dC_sub, dC_dC, sub_zero]⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Lift a linear family of cocycles into the cycle module. -/
def cycleFamily {i : ℕ} (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0) :
    V →ₗ[ZMod p] (cochains p E).cycles i :=
  (linear_lift ((cochains p E).iCycles i).hom f (fun v =>
    ⟨(cochains p E).moduleCatCyclesMk (f v) (i + 1) (by simp) (hf v),
      HomologicalComplex.iCycles_moduleCatCyclesMk ..⟩)).choose

omit [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] in
lemma cycleFamily_apply {i : ℕ} (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0) (v : V) :
    (cochains p E).iCycles i (cycleFamily f hf v) = f v :=
  (linear_lift ((cochains p E).iCycles i).hom f (fun v =>
    ⟨(cochains p E).moduleCatCyclesMk (f v) (i + 1) (by simp) (hf v),
      HomologicalComplex.iCycles_moduleCatCyclesMk ..⟩)).choose_spec v

/-- The cohomology classes of a linear family of cocycles. -/
def classFamily {i : ℕ} (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0) :
    V →ₗ[ZMod p] H p E i :=
  ((cochains p E).homologyπ i).hom.comp (cycleFamily f hf)

omit [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] in
lemma primitivesFamily {i : ℕ} (f : V →ₗ[ZMod p] Cc p E (i + 1)) (hf : ∀ v, dC (f v) = 0) :
    ∃ g : LinearMap.ker (classFamily f hf) →ₗ[ZMod p] Cc p E i, ∀ w, dC (g w) = f w := by
  let d : Cc p E i →ₗ[ZMod p] Cc p E (i + 1) := ((cochains p E).d i (i + 1)).hom
  refine linear_lift d (f.comp (LinearMap.ker (classFamily f hf)).subtype) fun w => ?_
  obtain ⟨x, hx⟩ := ((cochains p E).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ i) (cycleFamily f hf w)).mp w.property
  refine ⟨x, ?_⟩
  have e := congrArg ((cochains p E).iCycles (i + 1)) hx
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, cycleFamily_apply] at e
  exact e

/-- Pullback along the principal cyclic cover. -/
def coverPull (q : E ⟶ B) (i : ℕ) : H p B i →ₗ[ZMod p] H p E i :=
  (TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p) q i).hom

include hq in
lemma surjective_coverPull {i : ℕ} (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0)
    (ha : ∀ v, cyclicOp true i (f v) = 0) (hs : Function.Surjective (classFamily f hf)) :
    Function.Surjective (coverPull (p := p) q i) := by
  intro z
  obtain ⟨v, rfl⟩ := hs z
  obtain ⟨x, hx⟩ := exists_pbC hq (f v) (ha v)
  have hc : dC x = 0 := injective_pbC hq (by rw [pbC_dC, hx, hf, pbC_zero])
  let c := (cochains p B).moduleCatCyclesMk x (i + 1) (by simp) hc
  have e : HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap q) i c =
      cycleFamily f hf v := by
    apply (cochains p E).moduleCat_iCycles_injective
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, cycleFamily_apply]
    have hc' : (cochains p B).iCycles i c = x :=
      HomologicalComplex.iCycles_moduleCatCyclesMk ..
    erw [hc']
    exact hx
  refine ⟨(cochains p B).homologyπ i c, ?_⟩
  change TopCat.singularCohomologyMap q i ((cochains p B).homologyπ i c) =
    (cochains p E).homologyπ i (cycleFamily f hf v)
  rw [← e, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality]

include hq hσ in
/-- Induct on the degree with a linear family of cocycles independent modulo boundaries
in the kernel of the chosen operator. The induction switches operators at every step. -/
theorem dimension_cyclic_kernel (i : ℕ) (hfin : ∀ j, FiniteDimensional (ZMod p) (H p E j))
    (a : Bool) (f : V →ₗ[ZMod p] Cc p E i) (hf : ∀ v, dC (f v) = 0)
    (ha : ∀ v, cyclicOp a i (f v) = 0)
    (hind : ∀ v, cyclicBoundary a i (f v) → v = 0) :
    FiniteDimensional (ZMod p) V ∧ (Module.finrank (ZMod p) V ≤
      ∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (H p E j)) ∧
    ((∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (H p E j)) ≤
        Module.finrank (ZMod p) V → ∀ j, j ≤ i → a = decide ((i - j) % 2 = 0) →
          Function.Surjective (coverPull (p := p) q j)) := by
  induction i generalizing a V with
  | zero =>
    have hi : Function.Injective (classFamily f hf) := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => hind v ?_
      have e := (cochains p E).moduleCat_eq_zero_of_homologyπ_eq_zero (n := 0)
        (by simp) (cycleFamily f hf v) hv
      change f v = 0
      rw [← cycleFamily_apply f hf, e, map_zero]
      rfl
    have hdim : FiniteDimensional (ZMod p) V := Module.Finite.of_injective _ hi
    rw [Finset.sum_range_one]
    have he := LinearMap.finrank_le_finrank_of_injective hi
    refine ⟨hdim, he, fun h j hj ha' => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain rfl : a = true := ha'
    exact surjective_coverPull hq f hf ha
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (he.antisymm h)).mp hi)
  | succ i ih =>
    let L := classFamily f hf
    obtain ⟨g, hg⟩ := primitivesFamily f hf
    have hi := ih (!a) ((cyclicOp a i).comp g)
      (fun w => by rw [LinearMap.comp_apply, ← cyclicOp_dC, hg, ha])
      (fun w => cyclicOp_comp a (g w))
      (fun w hw => Subtype.ext (hind w (by rw [← hg]; exact cyclicBoundary_lift hq hσ a (g w) hw)))
    have : Module.Finite (ZMod p) (LinearMap.ker L) := hi.1
    have : Module.Finite (ZMod p) (V ⧸ LinearMap.ker L) :=
      Module.Finite.equiv L.quotKerEquivRange.symm
    have : Module.Finite (ZMod p) V := Module.Finite.of_submodule_quotient (LinearMap.ker L)
    have hr := L.finrank_range_add_finrank_ker
    have hl := L.range.finrank_le
    have hk : Module.finrank (ZMod p) (LinearMap.ker L) ≤
        ∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (H p E j) := hi.2.1
    rw [Finset.sum_range_succ]
    refine ⟨this, by omega, fun h j hj ha' => ?_⟩
    by_cases hj' : j = i + 1
    · subst j
      obtain rfl : a = true := by simpa using ha'
      exact surjective_coverPull hq f hf ha
        (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (show
          Module.finrank (ZMod p) (LinearMap.range L) = Module.finrank (ZMod p) (H p E (i + 1))
          by omega)))
    · have hker : (∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (H p E j)) ≤
          Module.finrank (ZMod p) (LinearMap.ker L) := by omega
      refine hi.2.2 hker j (by omega) ?_
      rw [ha']
      by_cases h' : (i - j) % 2 = 0
      · simp [h', show (i + 1 - j) % 2 ≠ 0 by omega]
      · simp [h', show (i + 1 - j) % 2 = 0 by omega]

include hq hσ in
/-- The cohomology of the base of a cyclic cover is bounded by that of its total space. -/
theorem dimension_cover (i : ℕ) (hfin : ∀ j, FiniteDimensional (ZMod p) (H p E j)) :
    FiniteDimensional (ZMod p) (H p B i) ∧
      (Module.finrank (ZMod p) (H p B i) ≤
        ∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (H p E j)) ∧
      ((∑ j ∈ Finset.range (i + 1), Module.finrank (ZMod p) (H p E j)) ≤
        Module.finrank (ZMod p) (H p B i) → ∀ j, j ≤ i → true = decide ((i - j) % 2 = 0) →
          Function.Surjective (coverPull (p := p) q j)) := by
  let π : (cochains p B).cycles i →ₗ[ZMod p] H p B i := ((cochains p B).homologyπ i).hom
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((cochains p B).moduleCat_homologyπ_surjective i))
  let f : H p B i →ₗ[ZMod p] Cc p B i := ((cochains p B).iCycles i).hom.comp s
  refine dimension_cyclic_kernel hq hσ i hfin true ((pullC q i).comp f) ?_ ?_ ?_
  · intro v
    have e : dC (f v) = 0 := (cochains p B).moduleCat_d_iCycles_apply i (i + 1) (s v)
    change dC (pbC q (f v)) = 0
    rw [← pbC_dC, e, pbC_zero]
  · exact fun v => diff_pbC hq (f v)
  · intro v hv
    have e : π (s v) = v := LinearMap.congr_fun hs v
    rw [← e]
    change cyclicBoundary true i (pbC q ((cochains p B).iCycles i (s v))) at hv
    cases i with
    | zero =>
      have e' : s v = 0 := (cochains p B).moduleCat_iCycles_injective _ (injective_pbC hq
        (hv.trans (by rw [map_zero]; exact (pbC_zero q).symm)))
      rw [e', map_zero]
    | succ i =>
      obtain ⟨y, hy, he⟩ := hv
      obtain ⟨x, rfl⟩ := exists_pbC hq y hy
      refine ((cochains p B).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ i)
        (s v)).mpr ⟨x, (cochains p B).moduleCat_iCycles_injective _ ?_⟩
      refine (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans ?_
      exact injective_pbC hq ((pbC_dC q x).trans he)

end Cochains

section Borel

open CyclicCohomologyRing (Coh finrank_coh)

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X]
  [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]

/-- Sum of the Betti numbers through degree `n`. -/
def bettiSum (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  ∑ j ∈ Finset.range (n + 1), Module.finrank (ZMod p) (H p (TopCat.of Y) j)

/-- **tom Dieck III.(4.17)**, outer inequality, for cyclic groups of prime order. -/
theorem dimension_borel (hfin : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
    (r : ℕ) : FiniteDimensional (ZMod p) (H p (Base p X) r) ∧
      Module.finrank (ZMod p) (H p (Base p X) r) ≤ bettiSum p X r := by
  let a := (Homeomorph.prodComm (universalGSpace (Cg p)) X).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (universalGSpace (Cg p)))
  let e : ∀ i, H p (TopCat.of X) i ≃ₗ[ZMod p] H p (Total p X) i :=
    fun i => (a.singularCohomologyIso (Fp p) (ZMod p) (Fp p) i).toLinearEquiv
  have h := dimension_cover (isCovering p X) (normC_section p X) r
    (fun j => Module.Finite.equiv (e j))
  refine ⟨h.1, h.2.1.trans_eq ?_⟩
  exact Finset.sum_congr rfl fun i _ => (e i).finrank_eq.symm

lemma bettiSum_stable (Y : Type) [TopologicalSpace Y] {n : ℕ}
    (hY : ∀ i, n < i → Subsingleton (H p (TopCat.of Y) i)) {r : ℕ} (hr : n ≤ r) :
    bettiSum p Y r = bettiSum p Y n := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have : Subsingleton (H p (TopCat.of Y) (r + 1)) := hY _ (by omega)
    unfold bettiSum at *
    rw [Finset.sum_range_succ, Module.finrank_zero_of_subsingleton (M := H p _ (r + 1)),
      add_zero, ih]

omit [ContinuousConstSMul (Cg p) X] in
/-- Each ordinary cohomology group through degree `j` embeds into degree `j` Borel
cohomology for a trivial action, by multiplying with a generator on the base. -/
lemma finite_of_trivial (h : ∀ (g : Cg p) (x : X), g • x = x) {i j : ℕ} (hij : i ≤ j)
    (hj : FiniteDimensional (ZMod p) (H p (Base p X) j)) :
    FiniteDimensional (ZMod p) (H p (TopCat.of X) i) := by
  have : Nontrivial (Coh p (j - i)) := (Module.finrank_pos_iff (R := ZMod p)).mp
    (by rw [finrank_coh]; exact one_pos)
  obtain ⟨u, hu⟩ := exists_ne (0 : Coh p (j - i))
  let χ : ∀ a, Coh p a →ₗ[ZMod p] ZMod p := fun a => if e : a = j - i then
    e.symm ▸ (coordinate p hu).symm.toLinearMap else 0
  let L := (action p X u i j (by omega)).comp (fromFiber p h i)
  refine Module.Finite.of_injective L fun x y e => ?_
  have e' := congrArg (contract p h χ j) e
  have hc : χ (j - i) u = 1 := by simp [χ, coordinate_self]
  unfold L at e'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, contract_action, contract_action, hc,
    one_smul, one_smul] at e'
  exact DirectSum.of_injective (β := H p (TopCat.of X)) i e'

variable [T2Space X] {t : Coh p 2} (ht : t ≠ 0) {n : ℕ}
  (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
  (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
  (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
  (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (subMulActionCompl (fixedSetSubMulAction (Cg p) X)))

local notation "F" => (fixedSetSubMulAction (Cg p) X)

include ht hX hfd htaut hfin

/-- The high-degree Borel dimension equals the total Betti number of the fixed set. -/
theorem stable_dimension {r : ℕ} (hr : n < r) :
    Module.finrank (ZMod p) (H p (Base p X) r) = bettiSum p F n := by
  have hF : ∀ (g : Cg p) (x : F), g • x = x :=
    fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g)
  have hR : Function.Bijective (resF p X r) :=
    (high_degree_fixed p X hX ht htaut hfin r).1 hr
  have : FiniteDimensional (ZMod p) (H p (Base p X) r) := (dimension_borel p X hfd r).1
  have : FiniteDimensional (ZMod p) (H p (Base p F) r) := Module.Finite.of_surjective _ hR.2
  exact (LinearEquiv.ofBijective _ hR).finrank_eq.trans
    ((finrank_borelCohomology_trivial_zmod p hF r
      (fun _ hi => finite_of_trivial p F hF hi (by assumption))).trans
        (bettiSum_stable p F (vanishing_fixed p X hX ht htaut hfin) hr.le))

/-- **tom Dieck III.(4.16)(i)** in singular cohomology. The fixed point space has
finite-dimensional cohomology, with total Betti number at most that of `X`. -/
theorem dimension_fixed :
    (∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of F) i)) ∧ bettiSum p F n ≤ bettiSum p X n := by
  constructor
  · intro i
    have hF : ∀ (g : Cg p) (x : F), g • x = x :=
      fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g)
    have hR : Function.Surjective (resF p X (n + i)) :=
      (high_degree_fixed p X hX ht htaut hfin (n + i)).2 (by omega)
    have := (dimension_borel p X hfd (n + i)).1
    exact finite_of_trivial p F hF (Nat.le_add_left i n) (Module.Finite.of_surjective _ hR)
  · rw [← stable_dimension p X ht hX hfd htaut hfin (Nat.lt_succ_self n)]
    exact (dimension_borel p X hfd (n + 1)).2.trans_eq
      (bettiSum_stable p X hX (Nat.le_succ _))

/-- Equality in the dimension inequality is equivalent to the maximal high-degree
Borel dimension. -/
theorem betti_eq_iff :
    bettiSum p F n = bettiSum p X n ↔
      ∀ r, n < r → Module.finrank (ZMod p) (H p (Base p X) r) = bettiSum p X n := by
  constructor
  · exact fun e _ hr => (stable_dimension p X ht hX hfd htaut hfin hr).trans e
  · intro e
    rw [← stable_dimension p X ht hX hfd htaut hfin (Nat.lt_succ_self n), e _ (Nat.lt_succ_self n)]

omit ht hX hfd htaut hfin in
/-- Restriction to the fiber of `X_G → BG`. -/
def fiberRestriction (i : ℕ) : H p (Base p X) i →ₗ[ZMod p] H p (TopCat.of X) i :=
  (TopCat.singularCohomologyMap (R := Fp p) (M := Fp p) (k := ZMod p)
    (TopCat.ofHom (borelFiberIncl (Cg p) X)) i).hom

omit ht hX hfd htaut hfin [T2Space X] in
lemma surjective_fiberRestriction {j : ℕ}
    (h : Function.Surjective (coverPull (p := p) (quotientMap p X) j)) :
    Function.Surjective (fiberRestriction p X j) := by
  let u : TopCat.of X ⟶ Total p X :=
    TopCat.ofHom ⟨fun x => (universalGSpaceBasepoint (Cg p), x), continuous_const.prodMk continuous_id⟩
  let v : Total p X ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.snd
  have e : u ≫ quotientMap p X = TopCat.ofHom (borelFiberIncl (Cg p) X) := rfl
  have e' : u ≫ v = 𝟙 _ := rfl
  intro x
  obtain ⟨w, hw⟩ := h (TopCat.singularCohomologyMap v j x)
  change TopCat.singularCohomologyMap (quotientMap p X) j w = _ at hw
  refine ⟨w, ?_⟩
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl (Cg p) X)) j w = x
  rw [← e, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hw,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, e',
    TopCat.singularCohomologyMap_id]
  rfl

omit ht htaut hfin [T2Space X] in
/-- Maximal stable Borel dimension forces surjectivity on the fiber. Choose a large
degree of the required parity, then descend through the equalities in rank-nullity. -/
theorem surjective_fiber_of_maximal
    (he : ∀ r, n < r → Module.finrank (ZMod p) (H p (Base p X) r) = bettiSum p X n) (j : ℕ) :
    Function.Surjective (fiberRestriction p X j) := by
  let r := j + 2 * (n + 1)
  have hr : n < r := by unfold r; omega
  let a := (Homeomorph.prodComm (universalGSpace (Cg p)) X).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (universalGSpace (Cg p)))
  let e : ∀ i, H p (TopCat.of X) i ≃ₗ[ZMod p] H p (Total p X) i :=
    fun i => (a.singularCohomologyIso (Fp p) (ZMod p) (Fp p) i).toLinearEquiv
  have h := dimension_cover (isCovering p X) (normC_section p X) r
    (fun i => Module.Finite.equiv (e i))
  apply surjective_fiberRestriction p X
  refine h.2.2 ?_ j (by unfold r; omega) (by simp [r])
  rw [he r hr, ← bettiSum_stable p X hX hr.le]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => (e i).finrank_eq.symm)

omit ht hX htaut hfin [T2Space X] in
/-- Leray–Hirsch gives the maximal dimension in all degrees for a totally nonhomologous
to zero fiber. -/
theorem dimension_borel_of_surjective
    (h : ∀ i, Function.Surjective (fiberRestriction p X i)) (r : ℕ) :
    Module.finrank (ZMod p) (H p (Base p X) r) = bettiSum p X r := by
  choose s hs using fun i => (fiberRestriction p X i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (h i))
  let e : Volovikov.KSource (ZMod p) (BG p) (TopCat.of X) r ≃ₗ[ZMod p] H p (Base p X) r :=
    LinearEquiv.ofBijective _ (bijective_borelLerayHirschTensor (G := Cg p) (X := X)
      (k := ZMod p) s (fun i x => LinearMap.congr_fun (hs i) x) hfd r)
  rw [← e.finrank_eq, LinearEquiv.finrank_eq
    (DirectSum.lequivCongrLeft (ZMod p) (antidiagonalEquivFin r))]
  have : ∀ i : Fin (r + 1), FiniteDimensional (ZMod p)
      (H p (TopCat.of X) ((antidiagonalEquivFin r).symm i).1.2) := fun _ => hfd _
  rw [Module.finrank_directSum, bettiSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_tensorProduct]
  erw [finrank_coh p, one_mul]
  rfl

/-- **tom Dieck III.(4.16)**. The fixed point Betti bound is an equality exactly when
the fiber is totally nonhomologous to zero in the Borel construction. -/
theorem betti_eq_iff_surjective :
    bettiSum p F n = bettiSum p X n ↔ ∀ i, Function.Surjective (fiberRestriction p X i) := by
  rw [betti_eq_iff p X ht hX hfd htaut hfin]
  refine ⟨surjective_fiber_of_maximal p X hX hfd, fun h r hr => ?_⟩
  rw [dimension_borel_of_surjective p X hfd h, bettiSum_stable p X hX hr.le]

/-- Equality forces the cyclic group to act trivially on ordinary cohomology. -/
theorem cohomology_trivial_of_betti_eq (e : bettiSum p F n = bettiSum p X n) (j : ℕ)
    (g : Cg p) :
    TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p)
      (TopCat.ofHom (smulMap (X := X) g)) j = 𝟙 _ :=
  singularCohomologyMap_smulMap_eq_id_of_surjective (Fp p) (ZMod p) (Fp p) j
    ((betti_eq_iff_surjective p X ht hX hfd htaut hfin).mp e j) g

/-- **tom Dieck III.(4.20)**, degreewise freeness. Choose a linear section of restriction in
each degree. Multiplication by these lifts identifies Borel cohomology with the tensor product
of classifying space cohomology and ordinary cohomology. -/
theorem free_of_betti_eq (e : bettiSum p F n = bettiSum p X n) :
    ∃ s : ∀ i, H p (TopCat.of X) i →ₗ[ZMod p] H p (Base p X) i,
      (∀ i x, fiberRestriction p X i (s i x) = x) ∧
        ∀ r, Function.Bijective (borelLerayHirschTensor (Cg p) X (ZMod p) s r) := by
  have h := (betti_eq_iff_surjective p X ht hX hfd htaut hfin).mp e
  choose s hs using fun i => (fiberRestriction p X i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (h i))
  exact ⟨s, fun i x => LinearMap.congr_fun (hs i) x,
    bijective_borelLerayHirschTensor s (fun i x => LinearMap.congr_fun (hs i) x) hfd⟩

open scoped DirectSum

omit ht hX hfd htaut hfin in
/-- Truncate a total direct sum above a cohomological bound. -/
def truncateOrdinary (Y : Type) [TopologicalSpace Y] {n : ℕ}
    (hY : ∀ i, n < i → Subsingleton (H p (TopCat.of Y) i)) :
    (⨁ i : Fin (n + 1), H p (TopCat.of Y) i) ≃ₗ[ZMod p] TotalOrdinary p Y := by
  let f : (⨁ i : Fin (n + 1), H p (TopCat.of Y) i) →ₗ[ZMod p] TotalOrdinary p Y :=
    DirectSum.toModule _ _ _ fun i => inclOrdinary p Y i
  let g : TotalOrdinary p Y →ₗ[ZMod p] (⨁ i : Fin (n + 1), H p (TopCat.of Y) i) :=
    DirectSum.toModule _ _ _ fun i =>
      if h : i < n + 1 then DirectSum.lof (ZMod p) _ (fun j : Fin (n + 1) =>
        H p (TopCat.of Y) j) ⟨i, h⟩ else 0
  have h₁ : g.comp f = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_comp]
    unfold f g
    rw [DirectSum.toModule_lof, inclOrdinary, DirectSum.toModule_lof, dite_eq_left i.isLt]
  have h₂ : f.comp g = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
    by_cases hi : i < n + 1
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_comp]
      unfold f g
      rw [DirectSum.toModule_lof, dite_eq_left hi, DirectSum.toModule_lof]
    · have hx : x = 0 := (hY i (by omega)).elim _ _
      rw [hx, map_zero, map_zero]
  exact LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective (g := g)
    fun x => LinearMap.congr_fun h₁ x, Function.RightInverse.surjective (g := g)
      fun y => LinearMap.congr_fun h₂ y⟩

/-- **tom Dieck III.(4.20)** on underlying total vector spaces. -/
def ordinaryFixedEquiv (ht : t ≠ 0) (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    (hfd : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of X) i))
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X)))
    (e : bettiSum p F n = bettiSum p X n) : TotalOrdinary p X ≃ₗ[ZMod p] TotalOrdinary p F := by
  have hF := vanishing_fixed p X hX ht htaut hfin
  have hf := (dimension_fixed p X ht hX hfd htaut hfin).1
  have : ∀ i : Fin (n + 1), FiniteDimensional (ZMod p) (H p (TopCat.of F) i) := fun _ => hf _
  have : ∀ i : Fin (n + 1), FiniteDimensional (ZMod p) (H p (TopCat.of X) i) := fun _ => hfd _
  refine (truncateOrdinary p X hX).symm.trans
    ((LinearEquiv.ofFinrankEq _ _ ?_).trans (truncateOrdinary p F hF))
  rw [Module.finrank_directSum, Module.finrank_directSum]
  unfold bettiSum at e
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at e
  exact e.symm

end Borel

end TopComb.BorelCyclicDegrees
