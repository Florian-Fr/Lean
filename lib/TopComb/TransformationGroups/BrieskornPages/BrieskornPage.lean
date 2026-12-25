module

public import TopComb.TransformationGroups.BrieskornPages.BrieskornCoordinates
public import TopComb.TransformationGroups.BrieskornPages.RotatingPhase

/-!
# The pages of a Brieskorn manifold

Let `W_a = {z ∈ ℂ^ι | ∑ zⱼ^{aⱼ} = 0, |z| = 1}` with the coordinate `z_k` as the phase
(`TopComb.Brieskorn.phase`): the page over the angle `τ` is

`S_τ = {z ∈ W_a | z_k = r e^{iτ}, r ≥ 0}`.

Let `P = {v ≠ 0 | ∑_{j ≠ k} vⱼ^{aⱼ} ∈ [0, ∞)} ⊆ ℂ^{ι - k}`. With numbers `λⱼ`,
`λⱼ^{aⱼ} = -e^{-i a_k τ}`, the map `z ↦ (λⱼ zⱼ)_{j ≠ k}` is a homotopy equivalence `S_τ → P`
(`TopComb.Brieskorn.pageEquiv` for the isomorphism in Čech cohomology). It carries the monodromy,
the rotation by the angle `2π`, to `v ↦ (e^{2πi a_k/aⱼ} vⱼ)` (`TopComb.Brieskorn.pageEquiv_rot`).

* `TopComb.Brieskorn.page_three_five`: for the exponents `(3, 5, 2, …, 2)`, `m + 3` coordinates and
  `a_k = 2`, `Ȟᵐ⁺¹(S_τ; ℚ)` has dimension `8`, and the monodromy `h` satisfies `h¹⁵ = 1` and has no
  invariant subspaces except `0` and the whole space;
* `TopComb.Brieskorn.page_three`: for `(3, 2, …, 2)` the dimension is `2` and `h³ = 1`.

These are the data of the open book of `W_a` used for Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.4.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace CategoryTheory Module Real
open scoped unitInterval

namespace TopComb

/-- **A map with a left inverse that is a homotopy inverse** induces an isomorphism in Čech
cohomology. -/
theorem Cech.bijective_cohomologyMap_of_homotopyInverse {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) (f : C(X, Y)) (g : C(Y, X))
    (H : (ContinuousMap.id Y).Homotopy (f.comp g)) (hgf : ∀ x, g (f x) = x) {A : Set X} {B : Set Y}
    (hA : A = ∅) (hB : B = ∅) (hAB : A ⊆ f ⁻¹' B) :
    Function.Bijective (Cech.cohomologyMap .rel M n f.continuous (Cech.punit_equivariant _)
      hAB).hom := by
  subst hA hB
  have e := Cech.cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := n) H (A := ∅) (B := ∅)
    (fun _ _ hx => hx) (empty_subset _) (empty_subset _)
  have hinv : ∀ x, (Cech.cohomologyMap .rel M n g.continuous (Cech.punit_equivariant _)
      (empty_subset (g ⁻¹' ∅))).hom ((Cech.cohomologyMap .rel M n f.continuous
        (Cech.punit_equivariant _) hAB).hom x) = x := fun x =>
    (Cech.cohomologyMap_apply_comp g.continuous f.continuous (f.comp g).continuous
      (fun _ => rfl) hAB (empty_subset _) (empty_subset _) x).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.symm.trans (Cech.cohomologyMap_eq_id
        .rel M n (ContinuousMap.id Y).continuous (fun _ _ => rfl) rfl (empty_subset _)))) x)
  refine ⟨Function.LeftInverse.injective hinv, fun y =>
    ⟨(Cech.cohomologyMap .rel M n g.continuous (Cech.punit_equivariant _)
      (empty_subset (g ⁻¹' ∅))).hom y, ?_⟩⟩
  exact (Cech.cohomologyMap_apply_comp f.continuous g.continuous continuous_id hgf
    (empty_subset _) hAB (empty_subset _) y).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_eq_id .rel M n
      continuous_id (fun _ _ => rfl) rfl (empty_subset _))) y)

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)

/-- **The coordinate `z_k` as the phase** of `W_a`; the circle acts on it by the power
`weight a k`. -/
def phase (ha : ∀ i, 0 < a i) (k : ι) : RotatingPhase (Brieskorn a) where
  g := ⟨fun z => (z : EuclideanSpace ℂ ι) k, by fun_prop⟩
  w := weight a k
  w_ne := weight_ne_zero a ha k
  g_smul c z := circle_smul_coe_apply c z k

variable {a} (ha : ∀ i, 0 < a i) (k : ι)

theorem mem_page_iff {τ : ℝ} {z : Brieskorn a} : z ∈ (phase a ha k).sector {τ} ↔
    ∃ r : ℝ, 0 ≤ r ∧ (z : EuclideanSpace ℂ ι) k = r * Complex.exp (τ * Complex.I) := by
  simp only [RotatingPhase.sector, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
  rfl

/-- The weighted cone of the coordinates `j ≠ k`. -/
abbrev restCone : WeightedCone (EuclideanSpace ℂ {j // j ≠ k}) :=
  WeightedCone.brieskorn (fun j : {j // j ≠ k} => a j.1) fun j => ha j.1

omit [Fintype ι] [DecidableEq ι] in
include ha in
theorem exists_twist (τ : ℝ) (j : ι) :
    ∃ l : ℂ, l ^ a j = -Complex.exp (-(a k * τ : ℝ) * Complex.I) :=
  IsAlgClosed.exists_pow_nat_eq _ (ha j)

/-- **The numbers `λⱼ`** with `λⱼ^{aⱼ} = -e^{-i a_k τ}`. -/
def twist (τ : ℝ) (j : ι) : ℂ := (exists_twist ha k τ j).choose

omit [Fintype ι] [DecidableEq ι] in
theorem twist_pow (τ : ℝ) (j : ι) :
    twist ha k τ j ^ a j = -Complex.exp (-(a k * τ : ℝ) * Complex.I) :=
  (exists_twist ha k τ j).choose_spec

omit [Fintype ι] [DecidableEq ι] in
theorem twist_ne_zero (τ : ℝ) (j : ι) : twist ha k τ j ≠ 0 := fun h => by
  have := twist_pow ha k τ j
  rw [h, zero_pow (ha j).ne', eq_comm, neg_eq_zero] at this
  exact Complex.exp_ne_zero _ this

omit [Fintype ι] [DecidableEq ι] in
theorem exp_mul_twist (τ : ℝ) :
    Complex.exp (τ * Complex.I) ^ a k * Complex.exp (-(a k * τ : ℝ) * Complex.I) = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_one_iff]
  exact ⟨0, by push_cast; ring⟩

/-- The coordinates `λⱼ zⱼ`. -/
def twistProj (τ : ℝ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ {j // j ≠ k} :=
  WithLp.toLp 2 fun j => twist ha k τ j.1 * z j.1

/-- `∑ (λⱼ zⱼ)^{aⱼ} = r^{a_k}` on the page. -/
theorem f_twistProj {τ r : ℝ} {z : Brieskorn a}
    (hz : (z : EuclideanSpace ℂ ι) k = r * Complex.exp (τ * Complex.I)) :
    (restCone ha k).f (twistProj ha k τ z) = ((r ^ a k : ℝ) : ℂ) := by
  have hs := sum_pow_eq_zero z
  rw [sum_split k, hz] at hs
  rw [WeightedCone.brieskorn_f]
  have h₁ : ∀ j : {j // j ≠ k}, twistProj ha k τ z j ^ a j.1 =
      -Complex.exp (-(a k * τ : ℝ) * Complex.I) *
        proj k (z : EuclideanSpace ℂ ι) j ^ a j.1 := fun j => by
    change (twist ha k τ j.1 * (z : EuclideanSpace ℂ ι) j.1) ^ a j.1 = _
    rw [mul_pow, twist_pow, proj_apply]
  rw [Finset.sum_congr rfl fun j _ => h₁ j, ← Finset.mul_sum,
    ← neg_eq_of_add_eq_zero_right hs, neg_mul_neg, mul_pow, mul_left_comm,
    mul_comm (Complex.exp _), exp_mul_twist, mul_one, Complex.ofReal_pow]

/-- **The map `z ↦ (λⱼ zⱼ)_{j ≠ k}`** from the page `S_τ` to `P`. -/
def pageMap (τ : ℝ) : C(↥((phase a ha k).sector {τ}), ↥(restCone ha k).posSet) where
  toFun z := ⟨twistProj ha k τ z.1, by
    obtain ⟨r, hr, e⟩ := (mem_page_iff ha k).1 z.2
    refine ⟨fun h => proj_ne_zero ha k z.1 ?_, ?_⟩
    · ext j
      exact (mul_eq_zero.1 (congrArg (fun v : EuclideanSpace ℂ {j // j ≠ k} => v j) h)).resolve_left
        (twist_ne_zero ha k τ j.1)
    · rw [f_twistProj ha k e, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, pow_nonneg hr _⟩⟩
  continuous_toFun := by
    unfold twistProj
    fun_prop

/-- The point `(λ⁻¹ v, f(v)^{1/a_k} e^{iτ})`, not normalized. -/
def unproj (τ : ℝ) (v : EuclideanSpace ℂ {j // j ≠ k}) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => if h : i = k then
    ((((restCone ha k).f v).re ^ ((a k : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (τ * Complex.I)
    else (twist ha k τ i)⁻¹ * v ⟨i, h⟩

theorem unproj_self (τ : ℝ) (v : EuclideanSpace ℂ {j // j ≠ k}) : unproj ha k τ v k =
    ((((restCone ha k).f v).re ^ ((a k : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (τ * Complex.I) :=
  dite_eq_left rfl

theorem unproj_of_ne (τ : ℝ) (v : EuclideanSpace ℂ {j // j ≠ k}) (j : {j // j ≠ k}) :
    unproj ha k τ v j.1 = (twist ha k τ j.1)⁻¹ * v j :=
  dite_eq_right j.2

theorem continuous_unproj (τ : ℝ) : Continuous (unproj ha k τ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs with h
  · exact (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).comp
      (Complex.continuous_re.comp (restCone ha k).continuous_f))).mul continuous_const
  · fun_prop

theorem unproj_ne_zero (τ : ℝ) {v : EuclideanSpace ℂ {j // j ≠ k}} (hv : v ≠ 0) :
    unproj ha k τ v ≠ 0 := fun h => hv (by
  ext j
  have h₁ := unproj_of_ne ha k τ v j
  rw [h] at h₁
  exact (mul_eq_zero.1 h₁.symm).resolve_left (inv_ne_zero (twist_ne_zero ha k τ j.1)))

theorem sum_unproj (τ : ℝ) {v : EuclideanSpace ℂ {j // j ≠ k}} (hv : v ∈ (restCone ha k).posSet) :
    ∑ i, unproj ha k τ v i ^ a i = 0 := by
  have hre : (((restCone ha k).f v).re : ℂ) = (restCone ha k).f v :=
    Complex.ext rfl (by rw [Complex.ofReal_im, hv.2.1])
  have h₁ : ∀ j : {j // j ≠ k}, proj k (unproj ha k τ v) j ^ a j.1 =
      (-Complex.exp (-(a k * τ : ℝ) * Complex.I))⁻¹ * v j ^ a j.1 := fun j => by
    rw [proj_apply, unproj_of_ne, mul_pow, inv_pow, twist_pow]
  rw [sum_split k, Finset.sum_congr rfl fun j _ => h₁ j, ← Finset.mul_sum, unproj_self, mul_pow,
    ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hv.2.2 (ha k).ne', hre,
    WeightedCone.brieskorn_f, eq_inv_of_mul_eq_one_left (exp_mul_twist (a := a) k τ), inv_neg]
  ring

/-- **The map `P → S_τ`**: `v ↦ (λ⁻¹ v, f(v)^{1/a_k} e^{iτ})`, brought to the unit sphere by
the weighted scaling. -/
def pageInv (τ : ℝ) : C(↥(restCone ha k).posSet, ↥((phase a ha k).sector {τ})) where
  toFun v := ⟨⟨wscale (weight a) (normTime (weight a) (unproj ha k τ v)) (unproj ha k τ v),
      (normTime_spec (weight_ne_zero a ha) (unproj_ne_zero ha k τ v.2.1)).2, by
        rw [sum_pow_wscale, sum_unproj ha k τ v.2, mul_zero]⟩, by
    refine (mem_page_iff ha k).2 ⟨normTime (weight a) (unproj ha k τ v) ^ weight a k *
      ((restCone ha k).f v).re ^ ((a k : ℝ)⁻¹), mul_nonneg (pow_nonneg (normTime_pos
        (weight_ne_zero a ha) (unproj_ne_zero ha k τ v.2.1)).le _)
        (Real.rpow_nonneg v.2.2.2 _), ?_⟩
    change wscale _ _ _ k = _
    rw [wscale_apply, unproj_self]
    push_cast
    ring⟩
  continuous_toFun := by
    have h₁ : Continuous fun v : ↥(restCone ha k).posSet => unproj ha k τ v :=
      (continuous_unproj ha k τ).comp continuous_subtype_val
    have h₂ : Continuous fun v : ↥(restCone ha k).posSet =>
        normTime (weight a) (unproj ha k τ v) := continuous_iff_continuousAt.2 fun v =>
      (continuousAt_normTime (weight_ne_zero a ha) (unproj_ne_zero ha k τ v.2.1)).comp
        (f := fun v : ↥(restCone ha k).posSet => unproj ha k τ v) h₁.continuousAt
    exact (((continuous_wscale _).comp (h₂.prodMk h₁)).subtype_mk _).subtype_mk _

/-- `P → S_τ` is a left inverse of `S_τ → P`. -/
theorem pageInv_pageMap (τ : ℝ) (z : ↥((phase a ha k).sector {τ})) :
    pageInv ha k τ (pageMap ha k τ z) = z := by
  obtain ⟨r, hr, e⟩ := (mem_page_iff ha k).1 z.2
  have h₁ : unproj ha k τ (twistProj ha k τ z.1) = (z.1 : EuclideanSpace ℂ ι) := by
    ext i
    by_cases h : i = k
    · subst h
      rw [unproj_self, f_twistProj ha _ e, Complex.ofReal_re,
        Real.pow_rpow_inv_natCast hr (ha _).ne', e]
    · rw [unproj_of_ne ha k τ _ ⟨i, h⟩]
      exact inv_mul_cancel_left₀ (twist_ne_zero ha k τ i) _
  refine Subtype.ext (Subtype.ext ?_)
  change wscale _ (normTime _ (unproj ha k τ (twistProj ha k τ z.1)))
    (unproj ha k τ (twistProj ha k τ z.1)) = _
  rw [h₁, normTime_of_norm_eq_one (weight_ne_zero a ha) (norm_eq_one z.1), wscale_one]

/-- The weighted scaling preserves `P`. -/
theorem wscale_mem_posSet {t : ℝ} (ht : 0 < t) {v : EuclideanSpace ℂ {j // j ≠ k}}
    (hv : v ∈ (restCone ha k).posSet) :
    wscale (projWeight a k) t v ∈ (restCone ha k).posSet := by
  have h₁ : (restCone ha k).f (wscale (projWeight a k) t v) =
      ((t ^ ∏ j, a j : ℝ) : ℂ) * (restCone ha k).f v := by
    rw [WeightedCone.brieskorn_f, WeightedCone.brieskorn_f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wscale_apply, mul_pow, ← pow_mul, mul_comm (projWeight a k j), Complex.ofReal_pow]
    congr 2
    exact mul_weight a j.1
  refine ⟨fun h => hv.1 ?_, ?_⟩
  · have h₂ := congrArg (wscale (projWeight a k) t⁻¹) h
    rw [wscale_wscale, inv_mul_cancel₀ ht.ne', wscale_one] at h₂
    exact h₂.trans (wscale_zero _ _)
  · rw [h₁, Complex.im_ofReal_mul, Complex.re_ofReal_mul, hv.2.1, mul_zero]
    exact ⟨rfl, mul_nonneg (pow_nonneg ht.le _) hv.2.2⟩

/-- **`P → S_τ → P` is homotopic to the identity.** -/
def pageHomotopy (τ : ℝ) : (ContinuousMap.id _).Homotopy
    ((pageMap ha k τ).comp (pageInv ha k τ)) := by
  let T : ↥(restCone ha k).posSet → ℝ := fun v => normTime (weight a) (unproj ha k τ v)
  have hT : ∀ v, 0 < T v := fun v =>
    normTime_pos (weight_ne_zero a ha) (unproj_ne_zero ha k τ v.2.1)
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun v =>
    (continuousAt_normTime (weight_ne_zero a ha) (unproj_ne_zero ha k τ v.2.1)).comp
      (f := fun v : ↥(restCone ha k).posSet => unproj ha k τ v)
      ((continuous_unproj ha k τ).comp continuous_subtype_val).continuousAt
  have hpos : ∀ (s : I) v, 0 < 1 - (s : ℝ) + s * T v := fun s v => by
    rcases s.2.2.lt_or_eq with h | h
    · nlinarith [mul_nonneg s.2.1 (hT v).le]
    · rw [h]
      linarith [hT v]
  exact
    { toFun := fun p => ⟨wscale (projWeight a k) (1 - (p.1 : ℝ) + p.1 * T p.2) p.2.1,
        wscale_mem_posSet ha k (hpos p.1 p.2) p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ((continuous_wscale _).comp (Continuous.prodMk ?_
          (by fun_prop))) _
        fun_prop
      map_zero_left := fun v => Subtype.ext (by
        change wscale _ (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * T v) v.1 = v.1
        rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, wscale_one])
      map_one_left := fun v => Subtype.ext (by
        change wscale _ (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * T v) v.1 = twistProj ha k τ _
        rw [Set.Icc.coe_one, sub_self, zero_add, one_mul]
        ext j
        change (T v : ℂ) ^ projWeight a k j * v.1 j = twist ha k τ j.1 *
          ((T v : ℂ) ^ weight a j.1 * unproj ha k τ v j.1)
        rw [unproj_of_ne, mul_left_comm (twist ha k τ j.1),
          mul_inv_cancel_left₀ (twist_ne_zero ha k τ j.1)]
        rfl) }

section Cohomology

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

/-- **The map `Ȟⁿ(P; M) → Ȟⁿ(S_τ; M)`** of `z ↦ (λⱼ zⱼ)`. -/
def pagePull (τ : ℝ) : Cech.cohomology PUnit.{1} ↥(restCone ha k).posSet ∅ M n →ₗ[R]
    Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ}) (Subtype.val ⁻¹' ∅) M n :=
  (Cech.cohomologyMap .rel M n (pageMap ha k τ).continuous (Cech.punit_equivariant _)
    (A := Subtype.val ⁻¹' ∅) (B := ∅) (fun _ hx => hx)).hom

theorem bijective_pagePull (τ : ℝ) : Function.Bijective (pagePull ha k M n τ) := by
  have : CompactSpace ↥((phase a ha k).sector {τ}) := isCompact_iff_compactSpace.1
    (RotatingPhase.isClosed_sector isCompact_singleton).isCompact
  exact Cech.bijective_cohomologyMap_of_homotopyInverse M n (pageMap ha k τ) (pageInv ha k τ)
    (pageHomotopy ha k τ) (pageInv_pageMap ha k τ) preimage_empty rfl _

/-- **The Čech cohomology of the page `S_τ` is that of `P`.** -/
def pageEquiv (τ : ℝ) : Cech.cohomology PUnit.{1} ↥(restCone ha k).posSet ∅ M n ≃ₗ[R]
    Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ}) (Subtype.val ⁻¹' ∅) M n :=
  LinearEquiv.ofBijective _ (bijective_pagePull ha k M n τ)

/-- **The numbers `e^{2πi a_k/aⱼ}`** of the monodromy. -/
def monodromyFactor (a : ι → ℕ) (k j : ι) : ℂ := Complex.exp (2 * π * Complex.I / a j) ^ a k

omit [Fintype ι] [DecidableEq ι] in
include ha in
theorem monodromyFactor_pow (j : ι) : monodromyFactor a k j ^ a j = 1 := by
  rw [monodromyFactor, ← pow_mul, mul_comm (a k), pow_mul,
    (Complex.isPrimitiveRoot_exp _ (ha j).ne').pow_eq_one, one_pow]

include ha in
theorem exp_two_pi_div_weight (j : ι) :
    ((Circle.exp (2 * π / weight a k) : Circle) : ℂ) ^ weight a j = monodromyFactor a k j := by
  have h₁ : (a j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ha j).ne'
  have h₂ : (weight a k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (weight_ne_zero a ha k)
  have h₃ : (a j : ℂ) * weight a j = a k * weight a k := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_weight, mul_weight]
  rw [monodromyFactor, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  linear_combination h₃

/-- **The map `v ↦ (e^{2πi a_k/aⱼ} vⱼ)`** of `P`. -/
def restMap : C(↥(restCone ha k).posSet, ↥(restCone ha k).posSet) :=
  WeightedCone.diagMap (a := fun j : {j // j ≠ k} => a j.1) (ha := fun j => ha j.1)
    (fun j => monodromyFactor a k j.1) (fun j => monodromyFactor_pow ha k j.1)

/-- The operator of `v ↦ (e^{2πi a_k/aⱼ} vⱼ)` on `Ȟⁿ(P; M)`. -/
abbrev restEnd : End R (Cech.cohomology PUnit.{1} ↥(restCone ha k).posSet ∅ M n) :=
  WeightedCone.diagEnd (a := fun j : {j // j ≠ k} => a j.1) (ha := fun j => ha j.1) M n
    (fun j => monodromyFactor a k j.1) (fun j => monodromyFactor_pow ha k j.1)

/-- **The monodromy on the page**: the rotation by the angle `2π` corresponds to
`v ↦ (e^{2πi a_k/aⱼ} vⱼ)` on `P`. -/
theorem pageEquiv_rot (τ : ℝ)
    (x : Cech.cohomology PUnit.{1} ↥(restCone ha k).posSet ∅ M n) :
    Cech.subsetMap M n ((phase a ha k).rot (2 * π)) (RotatingPhase.mapsTo_rot_two_pi {τ})
        (pageEquiv ha k M n τ x) =
      pageEquiv ha k M n τ (restEnd ha k M n x) := by
  have h : ∀ z : ↥((phase a ha k).sector {τ}), pageMap ha k τ
      (MapsTo.restrict _ _ _ (RotatingPhase.mapsTo_rot_two_pi (B := phase a ha k) {τ}) z) =
        restMap ha k (pageMap ha k τ z) := fun z => by
    refine Subtype.ext (PiLp.ext fun j => ?_)
    change twist ha k τ j.1 * (((Circle.exp (2 * π / weight a k) • z.1 : Brieskorn a) :
      EuclideanSpace ℂ ι) j.1) = monodromyFactor a k j.1 * (twist ha k τ j.1 *
        (z.1 : EuclideanSpace ℂ ι) j.1)
    rw [circle_smul_coe_apply, exp_two_pi_div_weight ha k, mul_left_comm]
  exact Cech.cohomologyMap_apply_eq_apply (B := ∅) (B₁ := Subtype.val ⁻¹' ∅) (B₂ := ∅)
    (B' := Subtype.val ⁻¹' ∅)
    (((phase a ha k).rot (2 * π)).continuous.restrict (RotatingPhase.mapsTo_rot_two_pi {τ}))
    (pageMap ha k τ).continuous (pageMap ha k τ).continuous
    (restMap ha k).continuous h (fun _ hx => hx) (fun _ hx => hx)
    (empty_subset _) (fun _ hx => hx) x

/-- **The monodromy** `h = R_{2π}^*` on `Ȟⁿ(S_τ; M)`. -/
abbrev monodromy (τ : ℝ) :
    End R (Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ}) (Subtype.val ⁻¹' ∅) M n) :=
  Cech.subsetMap M n ((phase a ha k).rot (2 * π)) (RotatingPhase.mapsTo_rot_two_pi {τ})

/-- Transport of the properties of the monodromy from `P` to the page. -/
theorem monodromy_of_diagEnd {K : Type} [Field K] {M : ModuleCat.{0} K} {n d N : ℕ} (τ : ℝ)
    (h : finrank K (Cech.cohomology PUnit.{1} ↥(restCone ha k).posSet ∅ M n) = d ∧
      restEnd ha k M n ^ N = 1 ∧
      ∀ L : Submodule K (Cech.cohomology PUnit.{1} ↥(restCone ha k).posSet ∅ M n),
        (∀ x ∈ L, restEnd ha k M n x ∈ L) → L = ⊥ ∨ L = ⊤) :
    finrank K (Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ}) (Subtype.val ⁻¹' ∅) M n) =
        d ∧ monodromy ha k M n τ ^ N = 1 ∧
      ∀ L : Submodule K (Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ})
        (Subtype.val ⁻¹' ∅) M n), (∀ x ∈ L, monodromy ha k M n τ x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  set s := restEnd ha k M n
  let e := pageEquiv ha k M n τ
  have hc : ∀ x, monodromy ha k M n τ (e x) = e (s x) := pageEquiv_rot ha k M n τ
  have hp : ∀ i x, (monodromy ha k M n τ ^ i) (e x) = e ((s ^ i) x) := fun i => by
    induction i with
    | zero => exact fun x => rfl
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hc]
  refine ⟨e.finrank_eq.symm.trans h₁, LinearMap.ext fun y => ?_, fun L hL => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [hp, h₂]
    rfl
  · refine (h₃ (L.comap e.toLinearMap) fun x hx => ?_).imp (fun h => ?_) fun h => ?_
    · change e (s x) ∈ L
      rw [← hc]
      exact hL _ hx
    · refine (Submodule.eq_bot_iff L).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      have : x ∈ L.comap e.toLinearMap := hy
      rw [h, Submodule.mem_bot] at this
      rw [this, map_zero]
    · refine (Submodule.eq_top_iff').2 fun y => ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      have : x ∈ L.comap e.toLinearMap := h ▸ Submodule.mem_top
      exact this

omit [Fintype ι] [DecidableEq ι] in
theorem monodromyFactor_of_two {j : ι} (hk : a k = 2) (hj : a j = 2) :
    monodromyFactor a k j = 1 := by
  rw [monodromyFactor, hk, hj]
  exact (Complex.isPrimitiveRoot_exp 2 two_ne_zero).pow_eq_one

omit [Fintype ι] in
theorem card_ne [Fintype ι] {m : ℕ} (h : Fintype.card ι = m + 1) :
    Fintype.card {j // j ≠ k} = m := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, h, Nat.add_sub_cancel]

/-- **The page of the Brieskorn manifold with the exponents `(3, 5, 2, …, 2)`**: let `W_a` have
`m + 3` coordinates, `a_u = 3`, `a_v = 5` and all other exponents `2`, and let the phase be a
coordinate `z_k`, `k ≠ u, v`. Then `Ȟᵐ⁺¹(S_τ; ℚ)` has dimension `8`, and the monodromy `h` satisfies
`h¹⁵ = 1` and has no invariant subspaces except `0` and the whole space. -/
theorem page_three_five {u v : ι} (huv : u ≠ v) (hku : u ≠ k) (hkv : v ≠ k) (hu : a u = 3)
    (hv : a v = 5) (h2 : ∀ j, j ≠ u → j ≠ v → a j = 2) {m : ℕ} (hm : Fintype.card ι = m + 3)
    (τ : ℝ) :
    finrank ℚ (Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ}) (Subtype.val ⁻¹' ∅)
        (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)) = 8 ∧
      monodromy ha k (Smith.fieldCoeff.{0, 0} ℚ) (m + 1) τ ^ 15 = 1 ∧
      ∀ L : Submodule ℚ (Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ})
        (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)),
        (∀ x ∈ L, monodromy ha k _ (m + 1) τ x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  have hk : a k = 2 := h2 k hku.symm hkv.symm
  refine monodromy_of_diagEnd ha k τ (WeightedCone.irreducible_three_five
    (κ := {j // j ≠ k}) (u := ⟨u, hku⟩) (v := ⟨v, hkv⟩) (fun h => huv (congrArg Subtype.val h))
    hu hv (fun j h₁ h₂ => h2 j.1 (fun h => h₁ (Subtype.ext h)) fun h => h₂ (Subtype.ext h))
    (card_ne k hm) (Complex.isPrimitiveRoot_exp 3 (by norm_num))
    (Complex.isPrimitiveRoot_exp 5 (by norm_num)) _ ?_ ?_ fun j h₁ h₂ => ?_)
  · rw [monodromyFactor, hk, hu]
  · rw [monodromyFactor, hk, hv]
  · exact monodromyFactor_of_two k hk (h2 j.1 (fun h => h₁ (Subtype.ext h)) fun h =>
      h₂ (Subtype.ext h))

/-- **The page of the Brieskorn manifold with the exponents `(3, 2, …, 2)`**, `m + 3` coordinates,
with a phase `z_k`, `a_k = 2`: `Ȟᵐ⁺¹(S_τ; ℚ)` has dimension `2`, and the monodromy `h` satisfies
`h³ = 1` and has no invariant subspaces except `0` and the whole space. -/
theorem page_three {u : ι} (hku : u ≠ k) (hu : a u = 3) (h2 : ∀ j, j ≠ u → a j = 2) {m : ℕ}
    (hm : Fintype.card ι = m + 3) (τ : ℝ) :
    finrank ℚ (Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ}) (Subtype.val ⁻¹' ∅)
        (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)) = 2 ∧
      monodromy ha k (Smith.fieldCoeff.{0, 0} ℚ) (m + 1) τ ^ 3 = 1 ∧
      ∀ L : Submodule ℚ (Cech.cohomology PUnit.{1} ↥((phase a ha k).sector {τ})
        (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} ℚ) (m + 1)),
        (∀ x ∈ L, monodromy ha k _ (m + 1) τ x ∈ L) → L = ⊥ ∨ L = ⊤ := by
  have hk : a k = 2 := h2 k hku.symm
  refine monodromy_of_diagEnd ha k τ (WeightedCone.irreducible_three
    (κ := {j // j ≠ k}) (u := ⟨u, hku⟩) hu (fun j h₁ => h2 j.1 fun h => h₁ (Subtype.ext h))
    (card_ne k hm) (Complex.isPrimitiveRoot_exp 3 (by norm_num)) _ ?_ fun j h₁ => ?_)
  · rw [monodromyFactor, hk, hu]
  · exact monodromyFactor_of_two k hk (h2 j.1 fun h => h₁ (Subtype.ext h))

end Cohomology

end Brieskorn

end TopComb
