module

public import TopComb.TransformationGroups.BrieskornPages.ConeCohomology
public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.TransformationGroups.BrieskornVariety

/-!
# The cohomology of the points of nonnegative value of a Brieskorn polynomial

For positive integers `a = (aᵢ)`, `i ∈ κ`, the space `ℂ^κ` with `f(u) = ∑ uᵢ^{aᵢ}` and
`c · u = (c^{1/aᵢ} uᵢ)` is a weighted cone (`TopComb.WeightedCone.brieskorn`). Let `P(a)` be its
set of points `u ≠ 0` with `f(u)` real and nonnegative.

* `TopComb.WeightedCone.isConcentrated_power`: for one variable, `P(a)` consists of `a` open rays,
  so its reduced cohomology is concentrated in degree `0` with dimension `a - 1`.
* `TopComb.WeightedCone.isConcentrated_brieskorn_three`: for `a = (3, 2, …, 2)` with `m + 1`
  entries the reduced cohomology of `P(a)` is concentrated in degree `m` with dimension `2`.
* `TopComb.WeightedCone.isConcentrated_brieskorn_three_five`: for `a = (3, 5, 2, …, 2)` with
  `m + 1` entries it is concentrated in degree `m` with dimension `8`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace CategoryTheory Module
open scoped unitInterval

namespace TopComb

variable {K : Type} [Field K]

theorem IsConcentrated.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {m d : ℕ} (h : IsConcentrated K X m d) (e : Y ≃ₜ X) : IsConcentrated K Y m d := by
  obtain ⟨x₀, h⟩ := h
  refine ⟨e.symm x₀, fun j => ?_⟩
  let E : Cech.cohomology PUnit.{1} X {x₀} (Smith.fieldCoeff.{0, 0} K) j ≃ₗ[K]
      Cech.cohomology PUnit.{1} Y {e.symm x₀} (Smith.fieldCoeff.{0, 0} K) j :=
    (Cech.cohomologyIsoOfHomeomorph .rel _ j e (by
      ext y
      exact e.eq_symm_apply.symm)).toLinearEquiv
  obtain ⟨h₁, h₂⟩ := h j
  exact ⟨Module.Finite.equiv E, E.finrank_eq.symm.trans h₂⟩

/-- Finite dimension from the extended rank. -/
theorem finite_and_finrank_of_rankENat {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}
    (h : rankENat K V = n) : Module.Finite K V ∧ finrank K V = n := by
  have h' : Module.rank K V = n := Cardinal.toENat_eq_natCast.1 h
  exact ⟨Module.rank_lt_aleph0_iff.1 (h' ▸ Cardinal.natCast_lt_aleph0), finrank_eq_of_rank_eq h'⟩

/-- `Ȟʲ` of a contractible space over a field. -/
theorem rankENat_cohomology_of_contractibleSpace (X : Type) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [ContractibleSpace X] (j : ℕ) :
    rankENat K (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} K) j) =
      if j = 0 then 1 else 0 := by
  cases j with
  | succ j =>
    have := Cech.subsingleton_cohomology_of_contractibleSpace (X := X)
      (Smith.fieldCoeff.{0, 0} K) j
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    exact rankENat_eq_zero
  | zero =>
    rw [ite_eq_left rfl, ← rankENat_congr ((Cech.cohomologyIsoOfHomotopyEquiv .rel
      (Smith.fieldCoeff.{0, 0} K) 0 (ContractibleSpace.hequiv X PUnit.{1}).some).toLinearEquiv),
      rankENat_congr ((Cech.pointEquiv (Smith.fieldCoeff.{0, 0} K)).trans ULift.moduleEquiv)]
    exact (congrArg _ (rank_self K)).trans (map_one _)

namespace WeightedCone

/-! ### One variable -/

section Power

/-- **The weighted cone of `z^a`** on `ℂ`. -/
def power (a : ℕ) (ha : 1 ≤ a) : WeightedCone ℂ where
  o := 0
  f z := z ^ a
  scale c z := ((c ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * z
  continuous_f := continuous_pow a
  continuous_scale := (Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const (by positivity)).comp continuous_fst)).mul continuous_snd
  f_scale {c} hc u := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hc (by omega)]
  scale_one u := by rw [Real.one_rpow, Complex.ofReal_one, one_mul]
  scale_zero u := by rw [Real.zero_rpow (by positivity), Complex.ofReal_zero, zero_mul]
  scale_ne {c} hc {u} hu :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hc _).ne') hu

/-- The ray of the points `z` with `ω z > 0`. -/
def ray (a : ℕ) (ha : 1 ≤ a) (ω : ℂ) : Set ↥(power a ha).posSet :=
  {x | (ω * x.1).im = 0 ∧ 0 ≤ (ω * x.1).re}

variable {a : ℕ} {ha : 1 ≤ a}

theorem isClosed_ray (ω : ℂ) : IsClosed (ray a ha ω) := by
  have h : Continuous fun x : ↥(power a ha).posSet => ω * x.1 := by fun_prop
  exact (isClosed_eq (Complex.continuous_im.comp h) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp h))

/-- `ω z = ‖z‖` on the ray of `ω`, `ω^a = 1`. -/
theorem mul_eq_norm_of_mem_ray {ω : ℂ} (hω : ω ^ a = 1) {x : ↥(power a ha).posSet}
    (hx : x ∈ ray a ha ω) : ω * x.1 = (‖x.1‖ : ℂ) := by
  have hn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have h₁ : ω * x.1 = ((ω * x.1).re : ℂ) := Complex.ext rfl hx.1
  have h₂ : (ω * x.1).re = ‖x.1‖ := by
    rw [← one_mul ‖x.1‖, ← hn, ← norm_mul, h₁, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg hx.2]
  rw [h₁, h₂]

theorem real_mul_mem_posSet_power {ω : ℂ} (hω : ω ^ a = 1) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ω⁻¹ ∈ (power a ha).posSet := by
  have hω0 : ω ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hω
    exact zero_ne_one hω
  have e : ((r : ℂ) * ω⁻¹) ^ a = ((r ^ a : ℝ) : ℂ) := by
    rw [mul_pow, inv_pow, hω, inv_one, mul_one, Complex.ofReal_pow]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (inv_ne_zero hω0), ?_, ?_⟩
  · exact (congrArg Complex.im e).trans (Complex.ofReal_im _)
  · refine (pow_nonneg hr.le a).trans_eq ((congrArg Complex.re e).trans (Complex.ofReal_re _)).symm

/-- **A ray is contractible.** -/
theorem contractibleSpace_ray {ω : ℂ} (hω : ω ^ a = 1) : ContractibleSpace ↥(ray a ha ω) := by
  have hω0 : ω ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hω
    exact zero_ne_one hω
  -- the ray is the image of `(0, ∞)`
  let e : ↥(ray a ha ω) ≃ₜ ↥(Ioi (0 : ℝ)) :=
    { toFun := fun x => ⟨‖x.1.1‖, norm_pos_iff.2 x.1.2.1⟩
      invFun := fun r => ⟨⟨r.1 * ω⁻¹, real_mul_mem_posSet_power hω r.2⟩, by
        change (ω * (r.1 * ω⁻¹)).im = 0 ∧ 0 ≤ (ω * (r.1 * ω⁻¹)).re
        rw [mul_left_comm, mul_inv_cancel₀ hω0, mul_one]
        exact ⟨Complex.ofReal_im _, r.2.le.trans_eq (Complex.ofReal_re _).symm⟩⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        change (‖x.1.1‖ : ℂ) * ω⁻¹ = x.1.1
        rw [← mul_eq_norm_of_mem_ray hω x.2, mul_right_comm, mul_inv_cancel₀ hω0, one_mul]))
      right_inv := fun r => Subtype.ext (by
        change ‖(r.1 : ℂ) * ω⁻¹‖ = r.1
        rw [norm_mul, norm_inv, Complex.norm_eq_one_of_pow_eq_one hω (by omega), inv_one, mul_one,
          Complex.norm_real, Real.norm_of_nonneg r.2.le])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : ContractibleSpace ↥(Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace ⟨1, one_pos⟩
  exact e.contractibleSpace

/-- **One variable**: the points `z ≠ 0` with `z^a ≥ 0` form `a` rays, so the reduced cohomology is
concentrated in degree `0` with dimension `a - 1`. -/
theorem isConcentrated_power : IsConcentrated K ↥(power a ha).posSet 0 (a - 1) := by
  classical
  have : NeZero a := ⟨by omega⟩
  have : Fintype ↥(rootsOfUnity a ℂ) := Fintype.ofFinite _
  let F : ↥(rootsOfUnity a ℂ) → Set ↥(power a ha).posSet := fun ω => ray a ha ((ω : ℂˣ) : ℂ)
  have hω : ∀ ω : ↥(rootsOfUnity a ℂ), ((ω : ℂˣ) : ℂ) ^ a = 1 := fun ω => by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ω.2, Units.val_one]
  have hdis : ((Finset.univ : Finset ↥(rootsOfUnity a ℂ)) : Set _).PairwiseDisjoint F := by
    intro ω _ ω' _ hne
    refine disjoint_left.2 fun x h₁ h₂ => hne (Subtype.ext (Units.ext ?_))
    exact mul_right_cancel₀ (show x.1 ≠ 0 from x.2.1)
      ((mul_eq_norm_of_mem_ray (hω ω) h₁).trans (mul_eq_norm_of_mem_ray (hω ω') h₂).symm)
  have hcov : (⋃ ω ∈ (Finset.univ : Finset ↥(rootsOfUnity a ℂ)), F ω) = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hx : x.1 ≠ 0 := x.2.1
    have hpow : x.1 ^ a = ((‖x.1‖ ^ a : ℝ) : ℂ) := by
      have h₁ : x.1 ^ a = ((x.1 ^ a).re : ℂ) := Complex.ext rfl x.2.2.1
      have h₂ : (x.1 ^ a).re = ‖x.1‖ ^ a := by
        rw [← norm_pow]
        conv_rhs => rw [h₁]
        rw [Complex.norm_real]
        exact (Real.norm_of_nonneg (show 0 ≤ (x.1 ^ a).re from x.2.2.2)).symm
      rw [h₁, h₂]
    have h : ((‖x.1‖ : ℂ) / x.1) ^ a = 1 := by
      rw [div_pow, hpow, Complex.ofReal_pow]
      exact div_self (pow_ne_zero a (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)))
    refine mem_iUnion₂.2 ⟨rootsOfUnity.mkOfPowEq _ h, Finset.mem_univ _, ?_⟩
    change (_ * x.1).im = 0 ∧ 0 ≤ (_ * x.1).re
    rw [rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ hx, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, norm_nonneg _⟩
  let x₀ : ↥(power a ha).posSet := ⟨((1 : ℝ) : ℂ) * (1 : ℂ)⁻¹,
    real_mul_mem_posSet_power (one_pow a) one_pos⟩
  have hx₀ : x₀ ∈ F 1 := by
    change (1 * (((1 : ℝ) : ℂ) * (1 : ℂ)⁻¹)).im = 0 ∧ 0 ≤ (1 * (((1 : ℝ) : ℂ) * (1 : ℂ)⁻¹)).re
    norm_num
  refine ⟨x₀, fun j => ?_⟩
  have key := Cech.rankENat_cohomology_eq_sum (K := K) Finset.univ (Smith.fieldCoeff.{0, 0} K) F
    (A := {x₀}) isClosed_singleton (fun ω _ => isClosed_ray _) hdis hcov j
  have hterm : ∀ ω ∈ (Finset.univ : Finset ↥(rootsOfUnity a ℂ)),
      rankENat K (Cech.cohomology PUnit.{1} ↥(F ω) (Subtype.val ⁻¹' {x₀})
        (Smith.fieldCoeff.{0, 0} K) j) = if ω = 1 then 0 else if j = 0 then 1 else 0 := by
    intro ω _
    have := contractibleSpace_ray (ha := ha) (hω ω)
    split_ifs with h₁ h₂
    · subst h₁
      have e : (Subtype.val ⁻¹' {x₀} : Set ↥(F 1)) = {⟨x₀, hx₀⟩} := by
        ext x
        exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
      rw [e]
      have := Cech.subsingleton_cohomology_singleton_of_contractibleSpace
        (Smith.fieldCoeff.{0, 0} K) (⟨x₀, hx₀⟩ : ↥(F 1)) j
      exact rankENat_eq_zero
    all_goals
      have e : (Subtype.val ⁻¹' {x₀} : Set ↥(F ω)) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        refine disjoint_left.1 (hdis (Finset.mem_coe.2 (Finset.mem_univ ω))
          (Finset.mem_coe.2 (Finset.mem_univ 1)) h₁) x.2 ?_
        rw [show x.1 = x₀ from hx]
        exact hx₀
      rw [e]
      refine (rankENat_cohomology_of_contractibleSpace _ j).trans ?_
      simp [h₂]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_eq_nat_card, Complex.card_rootsOfUnity] at key
  refine finite_and_finrank_of_rankENat (key.trans ?_)
  split_ifs <;> simp

end Power

/-! ### Several variables -/

/-- Maps of weighted cones that preserve the point and the function. -/
def posSetHomeomorph {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {C : WeightedCone U}
    {D : WeightedCone V} (e : U ≃ₜ V) (ho : e C.o = D.o) (hf : ∀ u, D.f (e u) = C.f u) :
    ↥C.posSet ≃ₜ ↥D.posSet :=
  e.subtype fun u => by
    change (u ≠ C.o ∧ _) ↔ (e u ≠ D.o ∧ _)
    rw [hf, ← ho, e.injective.ne_iff]

variable {κ : Type} [Fintype κ]

/-- **The weighted cone of `∑ uᵢ^{aᵢ}`** on `ℂ^κ`, with `c · u = (c^{1/aᵢ} uᵢ)`. -/
def brieskorn (a : κ → ℕ) (ha : ∀ i, 1 ≤ a i) : WeightedCone (EuclideanSpace ℂ κ) where
  o := 0
  f u := ∑ i, u i ^ a i
  scale c u := WithLp.toLp 2 fun i => ((c ^ ((a i : ℝ)⁻¹) : ℝ) : ℂ) * u i
  continuous_f := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).pow _
  continuous_scale := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    ((Complex.continuous_ofReal.comp ((Real.continuous_rpow_const
      (inv_nonneg.2 (Nat.cast_nonneg _))).comp continuous_fst)).mul
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))))
  f_scale {c} hc u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((c ^ ((a i : ℝ)⁻¹) : ℝ) : ℂ) * u i) ^ a i = _
    rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hc (by have := ha i; omega)]
  scale_one u := by
    ext i
    change ((((1 : ℝ) ^ ((a i : ℝ)⁻¹) : ℝ)) : ℂ) * u i = u i
    rw [Real.one_rpow, Complex.ofReal_one, one_mul]
  scale_zero u := by
    ext i
    change ((((0 : ℝ) ^ ((a i : ℝ)⁻¹) : ℝ)) : ℂ) * u i = 0
    have : (a i : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := ha i; omega))
    rw [Real.zero_rpow this, Complex.ofReal_zero, zero_mul]
  scale_ne {c} hc {u} hu h := hu (by
    ext i
    have hi : ((c ^ ((a i : ℝ)⁻¹) : ℝ) : ℂ) * u i = 0 :=
      congrArg (fun v : EuclideanSpace ℂ κ => v i) h
    exact (mul_eq_zero.1 hi).resolve_left
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hc _).ne'))

theorem brieskorn_f (a : κ → ℕ) (ha : ∀ i, 1 ≤ a i) (u : EuclideanSpace ℂ κ) :
    (brieskorn a ha).f u = ∑ i, u i ^ a i := rfl

/-- **One coordinate split off**: `ℂ^κ = ℂ^{κ - i₀} × ℂ`. -/
def splitHomeomorph [DecidableEq κ] (i₀ : κ) :
    EuclideanSpace ℂ κ ≃ₜ EuclideanSpace ℂ {j // j ≠ i₀} × ℂ where
  toFun u := (Brieskorn.proj i₀ u, u i₀)
  invFun p := WithLp.toLp 2 fun i => if h : i = i₀ then p.2 else p.1 ⟨i, h⟩
  left_inv u := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp
    · simp [h, Brieskorn.proj_apply]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext j
      simp [j.2, Brieskorn.proj_apply]
    · simp
  continuous_toFun := (Brieskorn.continuous_proj i₀).prodMk
    ((continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    by_cases h : i = i₀
    · simp only [h, ↓reduceDIte]
      exact continuous_snd
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))

/-- **`P(a)` with one coordinate split off**: `f(u) = f'(u') + u_{i₀}^n`, `n = a_{i₀}`. -/
def splitPosSet [DecidableEq κ] (a : κ → ℕ) (ha : ∀ i, 1 ≤ a i) (i₀ : κ) {n : ℕ} (hn : 1 ≤ n)
    (h : a i₀ = n) : ↥(brieskorn a ha).posSet ≃ₜ
      ↥((brieskorn (fun j : {j // j ≠ i₀} => a j.1) fun j => ha j.1).addPow n hn).posSet :=
  posSetHomeomorph (splitHomeomorph i₀) (Prod.ext rfl rfl) fun u => by
    subst h
    exact (add_comm _ _).trans (Brieskorn.sum_split i₀ u).symm

/-- One variable as a power on `ℂ`. -/
def uniquePosSet [Unique κ] (a : κ → ℕ) (ha : ∀ i, 1 ≤ a i) {n : ℕ} (hn : 1 ≤ n)
    (h : a default = n) : ↥(brieskorn a ha).posSet ≃ₜ ↥(power n hn).posSet :=
  posSetHomeomorph
    { toFun := fun u => u default
      invFun := fun z => WithLp.toLp 2 fun _ => z
      left_inv := fun u => by
        ext i
        rw [Unique.eq_default i]
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => continuous_id) } rfl fun u => by
    subst h
    exact (Fintype.sum_unique fun i => u i ^ a i).symm

theorem isConcentrated_brieskorn_unique [Unique κ] {a : κ → ℕ} (ha : ∀ i, 1 ≤ a i) :
    IsConcentrated K ↥(brieskorn a ha).posSet 0 (a default - 1) :=
  isConcentrated_power.of_homeomorph (uniquePosSet a ha (ha default) rfl)

theorem isConcentrated_brieskorn_two [DecidableEq κ] {a : κ → ℕ} (ha : ∀ i, 1 ≤ a i) (i₀ : κ)
    (h : a i₀ = 2) {m d : ℕ} (hc : IsConcentrated K
      ↥(brieskorn (fun j : {j // j ≠ i₀} => a j.1) fun j => ha j.1).posSet m d) :
    IsConcentrated K ↥(brieskorn a ha).posSet (m + 1) d :=
  (isConcentrated_addPow_two hc).of_homeomorph (splitPosSet a ha i₀ one_le_two h)

/-- **The exponents `(3, 2, …, 2)`** with `m + 1` entries: the reduced cohomology of `P(a)` is
concentrated in degree `m` with dimension `2`. -/
theorem isConcentrated_brieskorn_three (m : ℕ) : ∀ {κ : Type} [Fintype κ] {a : κ → ℕ}
    (ha : ∀ i, 1 ≤ a i) {u : κ}, a u = 3 → (∀ j, j ≠ u → a j = 2) → Fintype.card κ = m + 1 →
      IsConcentrated K ↥(brieskorn a ha).posSet m 2 := by
  classical
  induction m with
  | zero =>
    intro κ _ a ha u hu _ hcard
    have : Unique κ := (Fintype.card_eq_one_iff_nonempty_unique.1 hcard).some
    have h := isConcentrated_brieskorn_unique (K := K) ha
    rwa [← Subsingleton.elim u default, hu] at h
  | succ m ih =>
    intro κ _ a ha u hu h₂ hcard
    obtain ⟨i₀, hi₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
    refine isConcentrated_brieskorn_two ha i₀ (h₂ i₀ hi₀) (ih (u := ⟨u, hi₀.symm⟩) _ hu
      (fun j hj => h₂ j.1 fun h => hj (Subtype.ext h)) ?_)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard, Nat.add_sub_cancel]

/-- **The exponents `(3, 5, 2, …, 2)`** with `m + 2` entries: the reduced cohomology of `P(a)` is
concentrated in degree `m + 1` with dimension `8`. -/
theorem isConcentrated_brieskorn_three_five (m : ℕ) : ∀ {κ : Type} [Fintype κ] {a : κ → ℕ}
    (ha : ∀ i, 1 ≤ a i) {u v : κ}, u ≠ v → a u = 3 → a v = 5 →
      (∀ j, j ≠ u → j ≠ v → a j = 2) → Fintype.card κ = m + 2 →
      IsConcentrated K ↥(brieskorn a ha).posSet (m + 1) 8 := by
  classical
  induction m with
  | zero =>
    intro κ _ a ha u v huv hu hv _ hcard
    have hcard' : Fintype.card {j // j ≠ u} = 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    have : Unique {j // j ≠ u} := (Fintype.card_eq_one_iff_nonempty_unique.1 hcard').some
    have h := isConcentrated_brieskorn_unique (K := K) (a := fun j : {j // j ≠ u} => a j.1)
      fun j => ha j.1
    rw [← Subsingleton.elim ⟨v, huv.symm⟩ default] at h
    simp only [hv] at h
    exact (isConcentrated_addPow_three h).of_homeomorph (splitPosSet a ha u (by norm_num) hu)
  | succ m ih =>
    intro κ _ a ha u v huv hu hv h₂ hcard
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ ({u, v} : Finset κ) := by
      by_contra! h
      have := Finset.card_le_card (fun i _ => h i : (Finset.univ : Finset κ) ⊆ {u, v})
      rw [Finset.card_univ, hcard] at this
      have := this.trans Finset.card_le_two
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₀
    refine isConcentrated_brieskorn_two ha i₀ (h₂ i₀ hi₀.1 hi₀.2)
      (ih (u := ⟨u, Ne.symm hi₀.1⟩) (v := ⟨v, Ne.symm hi₀.2⟩) _
        (fun h => huv (congrArg Subtype.val h)) hu hv
        (fun j hj hj' => h₂ j.1 (fun h => hj (Subtype.ext h)) fun h => hj' (Subtype.ext h)) ?_)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    omega

end WeightedCone

end TopComb
