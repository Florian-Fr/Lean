module

public import TopComb.TransformationGroups.BrieskornPages.WeightedCone
public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.UnitSpheres
public import TopComb.CechBorel.FixedPointExercises.CollapsedProducts
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The cohomology of the points of nonnegative value of `f + z²` and `f + z³`

Let `P(f)` be the set of the points of nonnegative value of a weighted cone
(`TopComb.WeightedCone.posSet`) and `K` a field. A space `X` has its reduced Čech cohomology
concentrated in degree `m` with dimension `d` (`TopComb.IsConcentrated K X m d`) if
`Ȟʲ(X, x₀; K)` has dimension `d` for `j = m` and vanishes for `j ≠ m`, for some point `x₀`.

* `TopComb.WeightedCone.isConcentrated_addPow_two`: if `P(f)` is concentrated in degree `m` with
  dimension `d`, then so is `P(f + z²)` in degree `m + 1` with dimension `d`: it is the union of
  the contractible parts over `Re z ≥ 0` and `Re z ≤ 0`, whose intersection has the cohomology of
  `P(f)`.
* `TopComb.WeightedCone.isConcentrated_addPow_three`: for `f + z³` the dimension is `2 d`: here
  the plane is the union of three sectors.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace CategoryTheory Module

namespace TopComb

namespace Cech

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {R : Type} [CommRing R]
  (M : ModuleCat.{0} R)

/-- **A contractible space has no cohomology relative to a point.** -/
theorem subsingleton_cohomology_singleton_of_contractibleSpace [ContractibleSpace X] (x₀ : X)
    (j : ℕ) : Subsingleton (cohomology PUnit.{1} X {x₀} M j) := by
  cases j with
  | succ j =>
    have := subsingleton_cohomology_of_contractibleSpace (X := X) M j
    exact (Equiv.ofBijective _ (bijective_restrictMap_singleton M x₀ j)).subsingleton
  | zero =>
    have hinj₀ := injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel
      (empty_subset ({x₀} : Set X)) M
    -- the restriction to `x₀` is injective, since `x₀ → X → x₀` followed by the inclusion is
    -- homotopic to the identity
    obtain ⟨y, hy⟩ := id_nullhomotopic X
    have hc : (ContinuousMap.id X).Homotopic (.const X x₀) :=
      hy.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y x₀))
    obtain ⟨F⟩ := hc
    have e := cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := 0) F (A := ∅) (B := ∅)
      (fun _ _ h => h) (empty_subset _) (empty_subset _)
    have hz : ∀ z : cohomology PUnit.{1} X ∅ M 0,
        (cohomologyRestriction ({x₀} : Set X) M 0).hom z = 0 → z = 0 := fun z hz => by
      have h₁ : (cohomologyMap (G := PUnit.{1}) .rel M 0 (ContinuousMap.id X).continuous
          (fun _ _ => rfl) (empty_subset _)).hom z = z :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (cohomologyMap_eq_id .rel M 0 (ContinuousMap.id X).continuous
            (fun _ _ => rfl) rfl (empty_subset _))) z
      have h₂ := cohomologyMap_apply_comp (M := M) (i := 0) (B := (∅ : Set X))
        (B₁ := (∅ : Set ({x₀} : Set X))) (B' := (∅ : Set X))
        (f := fun _ : X => (⟨x₀, rfl⟩ : ({x₀} : Set X))) (g := Subtype.val)
        (h := ContinuousMap.const X x₀) continuous_const continuous_subtype_val
        (ContinuousMap.const X x₀).continuous (fun _ => rfl) (empty_subset _) (empty_subset _)
        (empty_subset _) z
      rw [← h₁, e, ← h₂]
      exact (congrArg _ hz).trans (map_zero _)
    refine subsingleton_of_forall_eq 0 fun w => hinj₀ ?_
    rw [map_zero]
    exact hz _ ((exact_closedPair₁ ({x₀} : Set X) M 0 isClosed_singleton _).2 ⟨w, rfl⟩)

end Cech

variable (K : Type) [Field K]

/-- **Reduced cohomology in one degree**: `Ȟʲ(X, x₀; K)` has dimension `d` for `j = m` and
vanishes for `j ≠ m`, for some point `x₀`. -/
def IsConcentrated (X : Type) [TopologicalSpace X] (m d : ℕ) : Prop :=
  ∃ x₀ : X, ∀ j, Module.Finite K (Cech.cohomology PUnit.{1} X {x₀} (Smith.fieldCoeff.{0, 0} K) j) ∧
    finrank K (Cech.cohomology PUnit.{1} X {x₀} (Smith.fieldCoeff.{0, 0} K) j) =
      if j = m then d else 0

/-- The same for a subset `A` of a space and a point `y₀` of the space. -/
def IsConcentratedOn {Y : Type} [TopologicalSpace Y] (y₀ : Y) (A : Set Y) (m d : ℕ) : Prop :=
  ∀ j, Module.Finite K (Cech.cohomology PUnit.{1} ↥A (Subtype.val ⁻¹' {y₀})
      (Smith.fieldCoeff.{0, 0} K) j) ∧
    finrank K (Cech.cohomology PUnit.{1} ↥A (Subtype.val ⁻¹' {y₀})
      (Smith.fieldCoeff.{0, 0} K) j) = if j = m then d else 0

variable {K}

section Union

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y} {P Q : Set Y} {m d e : ℕ}

theorem IsConcentratedOn.subsingleton (h : IsConcentratedOn K y₀ P m d) {j : ℕ}
    (hj : j = m → d = 0) : Subsingleton (Cech.cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' {y₀})
      (Smith.fieldCoeff.{0, 0} K) j) := by
  obtain ⟨h₁, h₂⟩ := h j
  refine finrank_zero_iff.1 (h₂.trans ?_)
  split_ifs with h'
  · exact hj h'
  · rfl

theorem isConcentratedOn_of_subsingleton (h : ∀ j, Subsingleton (Cech.cohomology PUnit.{1} ↥P
    (Subtype.val ⁻¹' {y₀}) (Smith.fieldCoeff.{0, 0} K) j)) : IsConcentratedOn K y₀ P m 0 :=
  fun j => ⟨have := h j; inferInstance, by
    have := h j
    rw [finrank_zero_of_subsingleton, ite_self]⟩

/-- **The union of two closed sets `P`, `Q` with `P` without reduced cohomology**: if `P ∩ Q` has
its reduced cohomology in degree `m`, of dimension `d`, and `Q` in degree `m + 1`, of dimension
`e`, then `P ∪ Q` has its reduced cohomology in degree `m + 1`, of dimension `d + e` (the
Mayer–Vietoris sequence). -/
theorem IsConcentratedOn.union [T2Space Y] [ParacompactSpace Y] (hP : IsClosed P)
    (hQ : IsClosed Q) (h₁ : IsConcentratedOn K y₀ P m 0) (h₂ : IsConcentratedOn K y₀ Q (m + 1) e)
    (h₃ : IsConcentratedOn K y₀ (P ∩ Q) m d) : IsConcentratedOn K y₀ (P ∪ Q) (m + 1) (d + e) := by
  have hA : IsClosed ({y₀} : Set Y) := isClosed_singleton
  have sP : ∀ j, Subsingleton (Cech.cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' {y₀})
    (Smith.fieldCoeff.{0, 0} K) j) := fun j => h₁.subsingleton fun _ => rfl
  intro j
  cases j with
  | zero =>
    have sQ := h₂.subsingleton (j := 0) (fun h => absurd h (Nat.succ_ne_zero m).symm)
    have := sP 0
    have : Subsingleton (Cech.cohomology PUnit.{1} ↥(P ∪ Q) (Subtype.val ⁻¹' {y₀})
      (Smith.fieldCoeff.{0, 0} K) 0) :=
      (Cech.injective_unionToProd_zero hA hP hQ (Smith.fieldCoeff.{0, 0} K)).subsingleton
    exact ⟨inferInstance, by
      rw [finrank_zero_of_subsingleton, ite_eq_right (Nat.succ_ne_zero m).symm]⟩
  | succ j =>
    have := sP (j + 1)
    have := sP j
    let δ := (Cech.unionConnecting hA hP hQ (Smith.fieldCoeff.{0, 0} K) j).hom
    let r := Cech.unionToProd {y₀} (Smith.fieldCoeff.{0, 0} K) (j + 1) P Q
    let r' := (LinearMap.snd K _ _).comp r
    have hδr : Function.Exact δ r :=
      Cech.exact_unionConnecting_unionToProd hA hP hQ (Smith.fieldCoeff.{0, 0} K) j
    have hr' : LinearMap.ker r' = LinearMap.range δ := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_range, ← mem_range]
      refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hδr x)
      · exact Prod.ext (Subsingleton.elim _ _) h
      · exact congrArg Prod.snd h
    obtain ⟨f₂, d₂⟩ := h₂ (j + 1)
    obtain ⟨f₃, d₃⟩ := h₃ j
    have hfin : Module.Finite K (Cech.cohomology PUnit.{1} ↥(P ∪ Q) (Subtype.val ⁻¹' {y₀})
        (Smith.fieldCoeff.{0, 0} K) (j + 1)) := Cech.module_finite_of_exact hδr
    refine ⟨hfin, ?_⟩
    by_cases hjm : j = m
    · subst hjm
      have sQ := h₂.subsingleton (j := j) (fun h => absurd h (Nat.succ_ne_self j).symm)
      have s₃ := h₃.subsingleton (j := j + 1) (fun h => absurd h (Nat.succ_ne_self j))
      have hδ : Function.Injective δ := (injective_iff_map_eq_zero δ).2 fun z hz => by
        obtain ⟨w, rfl⟩ := (Cech.exact_prodToInter_unionConnecting hA hP hQ
          (Smith.fieldCoeff.{0, 0} K) j z).1 hz
        rw [Subsingleton.elim w 0, map_zero]
      have hr : Function.Surjective r' := fun y => by
        obtain ⟨x, hx⟩ := (Cech.exact_unionToProd_prodToInter hA hP hQ
          (Smith.fieldCoeff.{0, 0} K) (j + 1) (0, y)).1 (Subsingleton.elim _ _)
        exact ⟨x, congrArg Prod.snd hx⟩
      rw [← LinearMap.finrank_range_add_finrank_ker r', hr', LinearMap.range_eq_top.2 hr,
        finrank_top, LinearMap.finrank_range_of_inj hδ, d₂, d₃, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_left rfl, add_comm]
    · have hjm' : j + 1 ≠ m + 1 := fun h => hjm (Nat.succ.inj h)
      have sQ := h₂.subsingleton (j := j + 1) (fun h => absurd h hjm')
      have s₃ := h₃.subsingleton (j := j) (fun h => absurd h hjm)
      have : Subsingleton (Cech.cohomology PUnit.{1} ↥(P ∪ Q) (Subtype.val ⁻¹' {y₀})
          (Smith.fieldCoeff.{0, 0} K) (j + 1)) := subsingleton_of_forall_eq 0 fun x => by
        obtain ⟨z, rfl⟩ := (hδr x).1 (Subsingleton.elim _ _)
        rw [Subsingleton.elim z 0, map_zero]
      rw [finrank_zero_of_subsingleton, ite_eq_right hjm']

/-- A subset with all of the space. -/
theorem IsConcentratedOn.isConcentrated (h : IsConcentratedOn K y₀ P m d) (hP : P = univ) :
    IsConcentrated K Y m d := by
  subst hP
  refine ⟨y₀, fun j => ?_⟩
  let E : Cech.cohomology PUnit.{1} Y {y₀} (Smith.fieldCoeff.{0, 0} K) j ≃ₗ[K]
      Cech.cohomology PUnit.{1} ↥(univ : Set Y) (Subtype.val ⁻¹' {y₀})
        (Smith.fieldCoeff.{0, 0} K) j := (Cech.cohomologyIsoOfHomeomorph .rel _ j
    (Homeomorph.Set.univ Y) (B := {y₀}) rfl).toLinearEquiv
  obtain ⟨h₁, h₂⟩ := h j
  exact ⟨Module.Finite.equiv E.symm, E.finrank_eq.trans h₂⟩

end Union

/-! ### Sectors for `a = 2` and `a = 3` -/

section Sectors

variable {a : ℕ}

theorem real_mul_mem_closedSector {z : ℂ} (hz : z ∈ closedSector a) {s : ℝ} (hs : 0 ≤ s) :
    (s : ℂ) * z ∈ closedSector a := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [Complex.ofReal_zero, zero_mul, closedSector, mem_ofPred_eq, Complex.arg_zero, abs_zero]
    positivity
  · rw [closedSector, mem_ofPred_eq, Complex.arg_real_mul _ hs]
    exact hz

theorem zero_mem_rotSector (ω : ℂ) : (0 : ℂ) ∈ WeightedCone.rotSector a ω := by
  change ω * 0 ∈ closedSector a
  rw [mul_zero, closedSector, mem_ofPred_eq, Complex.arg_zero, abs_zero]
  positivity

theorem real_mul_mem_rotSector {ω z : ℂ} (hz : z ∈ WeightedCone.rotSector a ω) {s : ℝ}
    (hs : 0 ≤ s) : (s : ℂ) * z ∈ WeightedCone.rotSector a ω := by
  change ω * (s * z) ∈ closedSector a
  rw [mul_left_comm]
  exact real_mul_mem_closedSector hz hs

/-- **The rotated sectors cover the plane.** -/
theorem exists_mem_rotSector (ha : 2 ≤ a) (z : ℂ) :
    ∃ ω : ℂ, ω ^ a = 1 ∧ z ∈ WeightedCone.rotSector a ω := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨1, one_pow a, zero_mem_rotSector 1⟩
  obtain ⟨h₁, h₂⟩ := sectorRoot_spec (ζ := z ^ a) (s := (z ^ a).im) ha id id
  refine ⟨sectorRoot a (z ^ a).im (z ^ a) / z, ?_, ?_⟩
  · rw [div_pow, h₁, div_self (pow_ne_zero a hz)]
  · change _ / z * z ∈ closedSector a
    rwa [div_mul_cancel₀ _ hz]

theorem mem_closedSector_two {z : ℂ} : z ∈ closedSector 2 ↔ 0 ≤ z.re :=
  Complex.abs_arg_le_pi_div_two_iff

theorem half_norm_le_of_mem_closedSector_three {z : ℂ} (hz : z ∈ closedSector 3) :
    ‖z‖ / 2 ≤ z.re := by
  have hz' : |z.arg| ≤ Real.pi / 3 := by exact_mod_cast hz
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) hz'
  rw [Real.cos_pi_div_three, Real.cos_abs] at h
  rw [← Complex.norm_mul_cos_arg z]
  nlinarith [norm_nonneg z]

/-- **Two of the three sectors for `a = 3` meet in points with `z³ ≤ 0`.** -/
theorem pow_three_of_mem_of_mem {ω ω' z : ℂ} (hω : ω ^ 3 = 1) (hω' : ω' ^ 3 = 1) (h : ω ≠ ω')
    (h₁ : z ∈ WeightedCone.rotSector 3 ω) (h₂ : z ∈ WeightedCone.rotSector 3 ω') :
    (z ^ 3).im = 0 ∧ (z ^ 3).re ≤ 0 := by
  have hn : ∀ {w : ℂ}, w ^ 3 = 1 → ‖w‖ = 1 := fun h =>
    Complex.norm_eq_one_of_pow_eq_one h (by norm_num)
  -- the third root of unity
  have hsum : ω ^ 2 + ω * ω' + ω' ^ 2 = 0 := by
    have : (ω - ω') * (ω ^ 2 + ω * ω' + ω' ^ 2) = 0 := by linear_combination hω - hω'
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)
  have hω'' : (-(ω + ω')) ^ 3 = 1 := by
    linear_combination hω / 2 + hω' / 2 - 3 / 2 * (ω + ω') * hsum
  have e₁ := half_norm_le_of_mem_closedSector_three h₁
  have e₂ := half_norm_le_of_mem_closedSector_three h₂
  rw [norm_mul, hn hω, one_mul] at e₁
  rw [norm_mul, hn hω', one_mul] at e₂
  set v := -(ω + ω') * z with hv
  have hvn : ‖v‖ = ‖z‖ := by rw [hv, norm_mul, hn hω'', one_mul]
  have hvr : v.re ≤ -‖v‖ := by
    have : v.re = -((ω * z).re + (ω' * z).re) := by
      rw [← Complex.add_re, ← Complex.neg_re, hv]
      congr 1
      ring
    rw [this, hvn]
    linarith
  have hve : v = -(‖v‖ : ℂ) := by
    have h₃ : v.re = -‖v‖ := le_antisymm hvr (neg_le_of_abs_le (Complex.abs_re_le_norm v))
    refine Complex.ext (by simpa using h₃) ?_
    have h₄ := Complex.sq_norm_sub_sq_re v
    rw [h₃, neg_sq, sub_self] at h₄
    simpa using (pow_eq_zero_iff two_ne_zero).1 h₄.symm
  have hz : z ^ 3 = ((-‖v‖ ^ 3 : ℝ) : ℂ) := by
    have : v ^ 3 = z ^ 3 := by rw [hv, mul_pow, hω'', one_mul]
    rw [← this, hve]
    push_cast
    rw [norm_neg, Complex.norm_real, norm_norm]
    ring
  rw [hz]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact neg_nonpos.2 (by positivity)⟩

end Sectors

namespace WeightedCone

variable {U : Type} [TopologicalSpace U] [MetrizableSpace U] {C : WeightedCone U} {m d : ℕ}

section

variable {a : ℕ} {ha : 1 ≤ a}

/-- The points `(u, 0)`, `u ∈ P(f)`, as points of `P(f + z^a)`. -/
def zeroPoint (u : ↥C.posSet) : ↥(C.addPow a ha).posSet :=
  (zeroIncl (C := C) (ha := ha) (A := univ) (mem_univ _) u).1

/-- The part of `P(f + z^a)` over a closed star-shaped set with `z^a ≤ 0` has the cohomology of
`P(f)`. -/
theorem isConcentratedOn_over {A : Set ℂ} (h₀ : (0 : ℂ) ∈ A)
    (hA : ∀ z ∈ A, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (s : ℂ) * z ∈ A)
    (hneg : ∀ z ∈ A, (z ^ a).im = 0 ∧ (z ^ a).re ≤ 0) {u₀ : ↥C.posSet}
    (h : ∀ j, Module.Finite K (Cech.cohomology PUnit.{1} ↥C.posSet {u₀}
        (Smith.fieldCoeff.{0, 0} K) j) ∧
      finrank K (Cech.cohomology PUnit.{1} ↥C.posSet {u₀} (Smith.fieldCoeff.{0, 0} K) j) =
        if j = m then d else 0) :
    IsConcentratedOn K (zeroPoint (ha := ha) u₀) (C.over a ha A) m d := by
  let _ := metrizableSpaceMetric U
  intro j
  have e : (Subtype.val ⁻¹' {zeroPoint u₀} : Set ↥(C.over a ha A)) = {zeroIncl h₀ u₀} := by
    ext x
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  rw [e]
  let E := (overIso (ha := ha) h₀ hA hneg (Smith.fieldCoeff.{0, 0} K) j u₀).toLinearEquiv
  obtain ⟨h₁, h₂⟩ := h j
  exact ⟨Module.Finite.equiv E.symm, E.finrank_eq.trans h₂⟩

/-- The part over a sector has no reduced cohomology. -/
theorem isConcentratedOn_rotSector (ha₂ : 2 ≤ a) {ω : ℂ} (hω : ω ^ a = 1) (u₀ : ↥C.posSet) :
    IsConcentratedOn K (zeroPoint (ha := ha) u₀) (C.over a ha (rotSector a ω)) m 0 := by
  let _ := metrizableSpaceMetric U
  have := contractibleSpace_over (C := C) (ha := ha) ha₂ hω
  refine isConcentratedOn_of_subsingleton fun j => ?_
  have e : (Subtype.val ⁻¹' {zeroPoint u₀} : Set ↥(C.over a ha (rotSector a ω))) =
      {zeroIncl (zero_mem_rotSector ω) u₀} := by
    ext x
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  rw [e]
  exact Cech.subsingleton_cohomology_singleton_of_contractibleSpace _ _ j

end

/-- **`P(f + z²)` is a suspension of `P(f)` in cohomology**: if the reduced cohomology of `P(f)`
is concentrated in degree `m` with dimension `d`, then that of `P(f + z²)` is concentrated in
degree `m + 1` with dimension `d`. -/
theorem isConcentrated_addPow_two (h : IsConcentrated K ↥C.posSet m d) :
    IsConcentrated K ↥(C.addPow 2 one_le_two).posSet (m + 1) d := by
  let _ := metrizableSpaceMetric U
  obtain ⟨u₀, h⟩ := h
  have h1 : (1 : ℂ) ^ 2 = 1 := one_pow 2
  have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have hc : ∀ ω, IsClosed (C.over 2 one_le_two (rotSector 2 ω)) := fun ω =>
    isClosed_over (isClosed_rotSector one_le_two ω)
  have hz : ∀ z ∈ rotSector 2 1 ∩ rotSector 2 (-1), (z ^ 2).im = 0 ∧ (z ^ 2).re ≤ 0 := by
    rintro z ⟨h₁, h₂⟩
    have h₁' := mem_closedSector_two.1 h₁
    have h₂' := mem_closedSector_two.1 h₂
    rw [one_mul] at h₁'
    rw [neg_one_mul, Complex.neg_re] at h₂'
    have h₀ : z.re = 0 := by linarith
    rw [sq, Complex.mul_im, Complex.mul_re, h₀]
    constructor
    · ring
    · nlinarith [mul_self_nonneg z.im]
  have key := IsConcentratedOn.union (hc 1) (hc (-1))
    (isConcentratedOn_rotSector (K := K) (m := m) le_rfl h1 u₀)
    (isConcentratedOn_rotSector (K := K) (m := m + 1) le_rfl h2 u₀)
    (isConcentratedOn_over (A := rotSector 2 1 ∩ rotSector 2 (-1))
      ⟨zero_mem_rotSector _, zero_mem_rotSector _⟩
      (fun z hz s hs _ => ⟨real_mul_mem_rotSector hz.1 hs, real_mul_mem_rotSector hz.2 hs⟩) hz h)
  refine key.isConcentrated (eq_univ_of_forall fun x => ?_)
  rcases le_total 0 x.1.2.re with h' | h'
  · exact Or.inl (mem_closedSector_two.2 (by rwa [one_mul]))
  · exact Or.inr (mem_closedSector_two.2 (by rw [neg_one_mul, Complex.neg_re]; linarith))

/-- **The cohomology of `P(f + z³)`**: if the reduced cohomology of `P(f)` is concentrated in
degree `m` with dimension `d`, then that of `P(f + z³)` is concentrated in degree `m + 1` with
dimension `2 d`. -/
theorem isConcentrated_addPow_three (h : IsConcentrated K ↥C.posSet m d) :
    IsConcentrated K ↥(C.addPow 3 (by norm_num)).posSet (m + 1) (2 * d) := by
  let _ := metrizableSpaceMetric U
  obtain ⟨u₀, h⟩ := h
  have hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hζd
  have h1 : (1 : ℂ) ^ 3 = 1 := one_pow 3
  have h2 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have h3 : (ζ ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h2, one_pow]
  have n₁ : ζ ≠ ζ ^ 2 := fun h => by
    simpa using hζ.pow_inj (i := 1) (j := 2) (by norm_num) (by norm_num) (by rwa [pow_one])
  have n₂ : (1 : ℂ) ≠ ζ := fun h => by
    simpa using hζ.pow_inj (i := 0) (j := 1) (by norm_num) (by norm_num)
      (by rwa [pow_one, pow_zero])
  have n₃ : (1 : ℂ) ≠ ζ ^ 2 := fun h => by
    simpa using hζ.pow_inj (i := 0) (j := 2) (by norm_num) (by norm_num) (by rwa [pow_zero])
  have ha : 1 ≤ 3 := by norm_num
  have hc : ∀ ω, IsClosed (C.over 3 ha (rotSector 3 ω)) := fun ω =>
    isClosed_over (isClosed_rotSector ha ω)
  -- the union of the second and the third sector
  have k₁ := IsConcentratedOn.union (hc ζ) (hc (ζ ^ 2))
    (isConcentratedOn_rotSector (K := K) (m := m) (by norm_num) h2 u₀)
    (isConcentratedOn_rotSector (K := K) (m := m + 1) (by norm_num) h3 u₀)
    (isConcentratedOn_over (A := rotSector 3 ζ ∩ rotSector 3 (ζ ^ 2))
      ⟨zero_mem_rotSector _, zero_mem_rotSector _⟩
      (fun z hz s hs _ => ⟨real_mul_mem_rotSector hz.1 hs, real_mul_mem_rotSector hz.2 hs⟩)
      (fun z hz => pow_three_of_mem_of_mem h2 h3 n₁ hz.1 hz.2) h)
  -- the union with the first
  have k₂ := IsConcentratedOn.union (hc 1) ((hc ζ).union (hc (ζ ^ 2)))
    (isConcentratedOn_rotSector (K := K) (m := m) (by norm_num) h1 u₀) k₁
    (isConcentratedOn_over (A := rotSector 3 1 ∩ (rotSector 3 ζ ∪ rotSector 3 (ζ ^ 2)))
      ⟨zero_mem_rotSector _, Or.inl (zero_mem_rotSector _)⟩
      (fun z hz s hs _ => ⟨real_mul_mem_rotSector hz.1 hs, hz.2.imp
        (fun h => real_mul_mem_rotSector h hs) fun h => real_mul_mem_rotSector h hs⟩)
      (fun z hz => hz.2.elim (fun h => pow_three_of_mem_of_mem h1 h2 n₂ hz.1 h)
        fun h => pow_three_of_mem_of_mem h1 h3 n₃ hz.1 h) h)
  rw [add_zero, ← two_mul] at k₂
  refine k₂.isConcentrated (eq_univ_of_forall fun x => ?_)
  obtain ⟨ω, hω, hx⟩ := exists_mem_rotSector (a := 3) (by norm_num) x.1.2
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hω
  interval_cases i
  · exact Or.inl (by rwa [pow_zero] at hx)
  · exact Or.inr (Or.inl (by rwa [pow_one] at hx))
  · exact Or.inr (Or.inr hx)

end WeightedCone

end TopComb
