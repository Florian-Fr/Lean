module

public import TopComb.MassPartition.Scheme
public import TopComb.Index.Dihedral.Join

/-!
# The join configuration space and the join test map

The join `X_{d,k} = (S^d)^{*k}` is the unit sphere `jnK z = ∑ᵢ |zᵢ|² = 1` of
`Amb d k = (ℝ^{d+1})^k`; a point `z` is the formal convex combination `λ₁v₁ + ⋯ + λ_kv_k` with
`λᵢ = |zᵢ|²` and `vᵢ = zᵢ/|zᵢ|` (`ptOfK z`). The hyperoctahedral group `W_k` acts on `Amb d k` by
`wkAct` and on the target `JTgt j k = ℝ^k × (ℝ^{(ℤ/2)^k})^j` by permuting the first factor and by
`tgtAct` on the second (`jtAct`). For a map `F : Y_{d,k} → U_k^{⊕j}` the **join map** is

`joinMapK F z = (λᵢ − 1/k)ᵢ ⊕ (λ₁ ⋯ λ_k) · F(v₁, …, v_k)`,

the join test map `ψ_M` of Sections 2.4 and 2.5 of P. V. M. Blagojević, F. Frick, A. Haase,
G. M. Ziegler, *Hyperplane mass partitions via relative equivariant obstruction theory*
(arXiv:1509.02959), when `F` is the product test map `φ_M = testMap μ`. On the join its first
component lies in `W_k = {∑ aᵢ = 0}` and its second in `U_k^{⊕j}` (`joinMapK_mem_joinTgtSub`).

* `continuous_joinMapK`, `joinMapK_wkAct`: continuity (the factor `∏ λᵢ` kills the discontinuity
  of `vᵢ` at `zᵢ = 0`) and equivariance;
* `joinMapK_eq_zero_iff`: on the join, the zeros are the points with all `λᵢ = 1/k` over a zero
  of `F`;
* `walsh_testMap_of_eq`, `walsh_testMap_of_eq_neg`: on the non-free part `x_r = ±x_s` of
  `Y_{d,k}` the Walsh coordinate of `{r, s}` of every block of the test map is `±μ_l(ℝ^d)`, so
  for probability masses `±1`; `walsh_joinMapK_testMap_of_eq`: for the join map it is
  `±∏ λᵢ`;
* `testMap_lineMap_ne_zero`, `joinMapK_lineMap_ne_zero`: the straight-line homotopies between
  the test maps of two collections of probability masses have no zeros on the non-free parts
  (Proposition 2.2 of arXiv:1509.02959);
* `massEquipartPropK_of_forall_exists_zero_join`: if every `W_k`-map from the join to
  `W_k ⊕ U_k^{⊕j}` has a zero, then `Δ(j, k) ≤ d` (Proposition 2.1(ii) for the join);
* `massEquipartPropK_of_not_exists_homotopy`, `massEquipartPropK_of_not_exists_homotopy_join`:
  the relative criteria of Theorem 2.3(i), (ii) of arXiv:1509.02959, with maps into the unit
  sphere encoded as maps without zeros (`forall_exists_zero_iff_not_exists_sphere_join`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Function Finset
open scoped ENNReal

namespace TopComb.Hyperoctahedral

open TopComb.MassPartition TopComb.Products

variable {d k j : ℕ}

/-! ### The join and the target -/

/-- The ambient space `(ℝ^{d+1})^k` of the join `(S^d)^{*k}`. -/
abbrev Amb (d k : ℕ) := Fin k → EuclideanSpace ℝ (Fin (d + 1))

/-- The target `ℝ^k × (ℝ^{(ℤ/2)^k})^j` of the join map. -/
abbrev JTgt (j k : ℕ) := (Fin k → ℝ) × WkTarget j k

/-- The quadratic form `∑ᵢ |zᵢ|²`; the join is `{jnK z = 1}`. -/
def jnK (z : Amb d k) : ℝ := ∑ i, ‖z i‖ ^ 2

/-- The join `X_{d,k} = (S^d)^{*k}`, the unit sphere of `jnK`. -/
def joinSphere (d k : ℕ) : Set (Amb d k) := {z | jnK z = 1}

/-- The radial projection `z ↦ (z₁/|z₁|, …, z_k/|z_k|)` to `Y_{d,k}`. -/
def ptOfK (z : Amb d k) : Fin k → Examples.Sphere d := fun i => Dihedral.normalize (z i)

/-- The **join map** `z ↦ (|zᵢ|² − 1/k)ᵢ ⊕ (∏ᵢ |zᵢ|²) · F(ẑ)`. -/
def joinMapK (F : (Fin k → Examples.Sphere d) → WkTarget j k) (z : Amb d k) : JTgt j k :=
  (fun i => ‖z i‖ ^ 2 - (k : ℝ)⁻¹, (∏ i, ‖z i‖ ^ 2) • F (ptOfK z))

/-- The sum-zero subspace `U_k^{⊕j}` of `(ℝ^{(ℤ/2)^k})^j`. -/
def ukSub (j k : ℕ) : Submodule ℝ (WkTarget j k) where
  carrier := {v | ∀ l, ∑ β, v l β = 0}
  add_mem' := fun ha hb l => by simp [Finset.sum_add_distrib, ha l, hb l]
  zero_mem' := fun l => by simp
  smul_mem' := fun c v hv l => by simp [← Finset.mul_sum, hv l]

/-- The sum-zero subspace `W_k` of `ℝ^k`. -/
def wkSub (k : ℕ) : Submodule ℝ (Fin k → ℝ) where
  carrier := {a | ∑ i, a i = 0}
  add_mem' := fun ha hb => by simp_all [Finset.sum_add_distrib]
  zero_mem' := by simp
  smul_mem' := fun c a ha => by simp_all [← Finset.mul_sum]

/-- The subspace `W_k ⊕ U_k^{⊕j}` of `JTgt j k`. -/
def joinTgtSub (j k : ℕ) : Submodule ℝ (JTgt j k) := (wkSub k).prod (ukSub j k)

/-- `W_k` acting on `ℝ^k` by permuting the coordinates. -/
def permAct (g : Wk k) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun a i := a (g.right.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `W_k` acting on the target of the join map. -/
def jtAct (g : Wk k) : JTgt j k →ₗ[ℝ] JTgt j k := (permAct g).prodMap (tgtAct g)

theorem jtAct_apply (g : Wk k) (v : JTgt j k) :
    jtAct g v = (fun i => v.1 (g.right.symm i), tgtAct g v.2) := rfl

theorem isLinearGroupAct_jtAct : IsLinearGroupAct (jtAct (j := j) (k := k)) where
  one v := by
    rw [jtAct_apply, isLinearGroupAct_tgtAct.one]
    rfl
  mul g h v := by
    simp only [jtAct_apply, isLinearGroupAct_tgtAct.mul]
    rfl

/-- `W_k` acting linearly on `Amb d k`. -/
def ambAct (g : Wk k) : Amb d k →ₗ[ℝ] Amb d k where
  toFun := wkAct g
  map_add' z z' := by
    funext i
    simp only [wkAct, Pi.add_apply, signFlip]
    split_ifs <;> simp [add_comm]
  map_smul' c z := by
    funext i
    simp only [wkAct, Pi.smul_apply, signFlip, RingHom.id_apply]
    split_ifs <;> simp

theorem ambAct_apply (g : Wk k) (z : Amb d k) : ambAct g z = wkAct g z := rfl

theorem norm_signFlip {V : Type*} [SeminormedAddCommGroup V] (b : ZMod 2) (v : V) :
    ‖signFlip b v‖ = ‖v‖ := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem jnK_wkAct (g : Wk k) (z : Amb d k) : jnK (wkAct g z) = jnK z := by
  simp only [jnK, wkAct, norm_signFlip]
  exact Equiv.sum_comp g.right.symm (fun i => ‖z i‖ ^ 2)

theorem jnK_nonneg (z : Amb d k) : 0 ≤ jnK z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_jnK : Continuous (jnK (d := d) (k := k)) := by
  unfold jnK; fun_prop

theorem sq_norm_le_jnK (z : Amb d k) (i : Fin k) : ‖z i‖ ^ 2 ≤ jnK z :=
  Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-! ### Continuity, equivariance, zeros -/

theorem continuousAt_ptOfK {z : Amb d k} (h : ∀ i, z i ≠ 0) : ContinuousAt (ptOfK (d := d)) z :=
  continuousAt_pi.2 fun i =>
    (Dihedral.continuousAt_normalize (h i)).comp (continuous_apply i).continuousAt (x := z)

theorem prod_norm_sq_eq_zero_iff (z : Amb d k) : ∏ i, ‖z i‖ ^ 2 = 0 ↔ ∃ i, z i = 0 := by
  simp [Finset.prod_eq_zero_iff]

/-- The join map of a continuous map is continuous. -/
theorem continuous_joinMapK {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hF : Continuous F) : Continuous (joinMapK F) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine Continuous.prodMk (by fun_prop) (Dihedral.continuous_smul_of_bounded (by fun_prop)
    (fun z => hC _ (Set.mem_univ _)) fun z hz => ?_)
  have h : ∀ i, z i ≠ 0 := fun i h0 => hz ((prod_norm_sq_eq_zero_iff z).2 ⟨i, h0⟩)
  exact hF.continuousAt.comp (continuousAt_ptOfK h)

theorem normalize_signFlip (b : ZMod 2) {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0) :
    Dihedral.normalize (signFlip b v) = signFlip b (Dihedral.normalize v) := by
  rcases zmod2_cases b with rfl | rfl
  · simp
  · simpa using Dihedral.normalize_neg v hv

theorem ptOfK_wkAct (g : Wk k) {z : Amb d k} (h : ∀ i, z i ≠ 0) :
    ptOfK (wkAct g z) = wkAct g (ptOfK z) := by
  funext i
  exact normalize_signFlip _ (h _)

theorem prod_norm_wkAct (g : Wk k) (z : Amb d k) :
    ∏ i, ‖wkAct g z i‖ ^ 2 = ∏ i, ‖z i‖ ^ 2 := by
  simp only [wkAct, norm_signFlip]
  exact Equiv.prod_comp g.right.symm (fun i => ‖z i‖ ^ 2)

/-- **Equivariance of the join map.** -/
theorem joinMapK_wkAct {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hF : ∀ g x, F (wkAct g x) = tgtAct g (F x)) (g : Wk k) (z : Amb d k) :
    joinMapK F (wkAct g z) = jtAct g (joinMapK F z) := by
  rw [jtAct_apply]
  simp only [joinMapK, prod_norm_wkAct, map_smul]
  refine Prod.ext ?_ ?_
  · funext i
    simp [wkAct, norm_signFlip]
  · by_cases h : ∀ i, z i ≠ 0
    · simp only [ptOfK_wkAct g h, hF]
    · push Not at h
      rw [(prod_norm_sq_eq_zero_iff z).2 h, zero_smul, zero_smul]

theorem sum_lam_sub (z : Amb d k) (hk : k ≠ 0) :
    ∑ i, (‖z i‖ ^ 2 - (k : ℝ)⁻¹) = jnK z - 1 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast hk)]
  rfl

/-- On the join, the join map of a map with values in `U_k^{⊕j}` takes values in
`W_k ⊕ U_k^{⊕j}`. -/
theorem joinMapK_mem_joinTgtSub {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hsum : ∀ x l, ∑ β, F x l β = 0) (hk : k ≠ 0) {z : Amb d k} (hz : z ∈ joinSphere d k) :
    joinMapK F z ∈ joinTgtSub j k := by
  refine ⟨?_, fun l => ?_⟩
  · show ∑ i, (‖z i‖ ^ 2 - (k : ℝ)⁻¹) = 0
    rw [sum_lam_sub z hk, show jnK z = 1 from hz, sub_self]
  · simp [joinMapK, ← Finset.mul_sum, hsum]

/-- On the join, the zeros of the join map are the points with all `λᵢ = 1/k` whose radial
projection is a zero of `F`. -/
theorem joinMapK_eq_zero_iff {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    {z : Amb d k} (hk : k ≠ 0) :
    joinMapK F z = 0 ↔ (∀ i, ‖z i‖ ^ 2 = (k : ℝ)⁻¹) ∧ F (ptOfK z) = 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk)
  constructor
  · intro h
    have h1 : ∀ i, ‖z i‖ ^ 2 = (k : ℝ)⁻¹ := fun i =>
      sub_eq_zero.1 (congrFun (congrArg Prod.fst h) i)
    refine ⟨h1, ?_⟩
    have h2 : (∏ i, ‖z i‖ ^ 2) • F (ptOfK z) = 0 := congrArg Prod.snd h
    refine (smul_eq_zero.1 h2).resolve_left ?_
    rw [Finset.prod_congr rfl fun i _ => h1 i]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hkpos.ne'
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [joinMapK, h1 i]
    · simp [joinMapK, h2]

/-- A point of `Y_{d,k}` as the point `(1/k, …, 1/k)`-combination of the join. -/
def joinPt (k : ℕ) (x : Fin k → Examples.Sphere d) : Amb d k :=
  fun i => (√(k : ℝ))⁻¹ • (x i : EuclideanSpace ℝ (Fin (d + 1)))

theorem norm_joinPt (x : Fin k → Examples.Sphere d) (i : Fin k) :
    ‖joinPt k x i‖ = (√(k : ℝ))⁻¹ := by
  simp [joinPt, norm_smul]

theorem ptOfK_joinPt (hk : k ≠ 0) (x : Fin k → Examples.Sphere d) : ptOfK (joinPt k x) = x := by
  have hs : 0 < (√(k : ℝ))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk))
  funext i
  simp only [ptOfK, joinPt]
  rw [Dihedral.normalize_smul hs, Dihedral.normalize_of_norm_eq_one]

theorem sq_norm_joinPt (x : Fin k → Examples.Sphere d) (i : Fin k) :
    ‖joinPt k x i‖ ^ 2 = (k : ℝ)⁻¹ := by
  rw [norm_joinPt, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

theorem joinPt_mem_joinSphere (hk : k ≠ 0) (x : Fin k → Examples.Sphere d) :
    joinPt k x ∈ joinSphere d k := by
  show ∑ i, ‖joinPt k x i‖ ^ 2 = 1
  simp only [sq_norm_joinPt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hk)

/-- The join map has a zero on the join exactly when `F` has a zero. -/
theorem exists_joinMapK_eq_zero_iff {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hk : k ≠ 0) :
    (∃ z ∈ joinSphere d k, joinMapK F z = 0) ↔ ∃ x, F x = 0 := by
  constructor
  · rintro ⟨z, -, hz⟩
    exact ⟨_, ((joinMapK_eq_zero_iff hk).1 hz).2⟩
  · rintro ⟨x, hx⟩
    refine ⟨joinPt k x, joinPt_mem_joinSphere hk x, (joinMapK_eq_zero_iff hk).2
      ⟨sq_norm_joinPt x, by rw [ptOfK_joinPt hk, hx]⟩⟩

/-! ### The non-free parts -/

/-- The non-free part `X_{d,k}^{>1}` of `Amb d k`: some `zᵢ = 0`, or `z_r = ±z_s` for
some `r ≠ s`. On the join these are the points with `λᵢ = 0` for some `i`, or `λ_r = λ_s` and
`v_r = ±v_s`. -/
def joinNonFree (d k : ℕ) : Set (Amb d k) :=
  {z | (∃ i, z i = 0) ∨ ∃ r s, r ≠ s ∧ (z r = z s ∨ z r = -z s)}

theorem sum_walshSign_pair {r s : Fin k} :
    ∑ β : Fin k → ZMod 2, walshSign (∑ i ∈ {r, s}, β i) = 0 := by
  have h := walsh_translate (fun _ : Fin k → ZMod 2 => (1 : ℝ)) r {r, s}
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ite_true, neg_one_mul] at h
  have h' : walsh (fun _ : Fin k → ZMod 2 => (1 : ℝ)) {r, s} = 0 := by linarith
  simpa [walsh] using h'

/-- The Walsh coordinate of a pair for the test map: the signed sum of the orthant masses. -/
theorem walsh_testMap_pair (μ : Fin j → Measure (E d)) (x : Fin k → Examples.Sphere d) (l : Fin j)
    {r s : Fin k} (hrs : r ≠ s) :
    walsh (testMap μ x l) {r, s} = ∑ β, walshSign (β r + β s) *
      (μ l).real (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) := by
  simp only [walsh, testMap, mul_sub, Finset.sum_sub_distrib, Finset.sum_pair hrs]
  rw [← Finset.sum_mul, show ∑ β : Fin k → ZMod 2, walshSign (β r + β s) =
    ∑ β : Fin k → ZMod 2, walshSign (∑ i ∈ {r, s}, β i) by simp [Finset.sum_pair hrs],
    sum_walshSign_pair, zero_mul, sub_zero]

theorem orthant_eq_empty_of_eq {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} {r s : Fin k}
    (h : x r = x s) {β : Fin k → ZMod 2} (hβ : β r ≠ β s) : orthant x β = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  have h1 := hy r
  have h2 := hy s
  rw [h, walshSign_ne _ _ hβ] at h1
  linarith

theorem orthant_eq_empty_of_eq_neg {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} {r s : Fin k}
    (h : x r = -x s) {β : Fin k → ZMod 2} (hβ : β r = β s) : orthant x β = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  have h1 := hy r
  have h2 := hy s
  rw [h, hypValue_neg, hβ] at h1
  linarith

/-- **Proposition 2.2** of arXiv:1509.02959, the Walsh projection: on `x_r = x_s` the Walsh
coordinate of `{r, s}` of every block of the test map of masses is the total mass. -/
theorem walsh_testMap_of_eq {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    {x : Fin k → Examples.Sphere d} {r s : Fin k} (hrs : r ≠ s) (h : x r = x s) (l : Fin j) :
    walsh (testMap μ x l) {r, s} = (μ l).real univ := by
  have := (hμ l).1
  rw [walsh_testMap_pair μ x l hrs, ← (hμ l).sum_measureReal_orthant
    (x := fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) fun i => sphere_ne_zero (x i)]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hβ : β r = β s
  · rw [hβ, ← two_nsmul, show (2 • β s : ZMod 2) = 0 by
      rw [two_nsmul]; exact (by decide : ∀ a : ZMod 2, a + a = 0) _, walshSign_zero, one_mul]
  · rw [orthant_eq_empty_of_eq (x := fun i => (x i : EuclideanSpace ℝ (Fin (d + 1))))
      (by simp [h]) hβ]
    simp

/-- **Proposition 2.2** of arXiv:1509.02959, the Walsh projection: on `x_r = −x_s` the Walsh
coordinate of `{r, s}` of every block of the test map of masses is minus the total mass. -/
theorem walsh_testMap_of_eq_neg {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    {x : Fin k → Examples.Sphere d} {r s : Fin k} (hrs : r ≠ s) (h : x r = -x s) (l : Fin j) :
    walsh (testMap μ x l) {r, s} = -(μ l).real univ := by
  have := (hμ l).1
  rw [walsh_testMap_pair μ x l hrs, ← (hμ l).sum_measureReal_orthant
    (x := fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) fun i => sphere_ne_zero (x i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hβ : β r = β s
  · rw [orthant_eq_empty_of_eq_neg (x := fun i => (x i : EuclideanSpace ℝ (Fin (d + 1))))
      (by simp [h, coe_neg_sphere]) hβ]
    simp
  · have h1 : β r + β s = 1 := (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hβ
    rw [h1, walshSign_one]
    ring

theorem walsh_smul (c : ℝ) (y : (Fin k → ZMod 2) → ℝ) (S : Finset (Fin k)) :
    walsh (c • y) S = c * walsh y S := by
  simp [walsh, Finset.mul_sum, mul_left_comm]

theorem walsh_add (y y' : (Fin k → ZMod 2) → ℝ) (S : Finset (Fin k)) :
    walsh (y + y') S = walsh y S + walsh y' S := by
  simp [walsh, mul_add, Finset.sum_add_distrib]

/-- **Proposition 2.2** of arXiv:1509.02959 for the join map: on `z_r = z_s ≠ 0` the Walsh
coordinate of `{r, s}` of every block of `ψ_M` is `(∏ λᵢ) μ_l(ℝ^d)`, on `z_r = −z_s ≠ 0` it is
`−(∏ λᵢ) μ_l(ℝ^d)`. -/
theorem walsh_joinMapK_testMap_of_eq {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    {z : Amb d k} {r s : Fin k} (hrs : r ≠ s) (hs : z s ≠ 0) (l : Fin j) :
    (z r = z s → walsh ((joinMapK (testMap μ) z).2 l) {r, s} =
      (∏ i, ‖z i‖ ^ 2) * (μ l).real univ) ∧
    (z r = -z s → walsh ((joinMapK (testMap μ) z).2 l) {r, s} =
      -((∏ i, ‖z i‖ ^ 2) * (μ l).real univ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [joinMapK, Pi.smul_apply, walsh_smul]
    rw [walsh_testMap_of_eq hμ hrs (by simp [ptOfK, h]) l]
  · simp only [joinMapK, Pi.smul_apply, walsh_smul]
    rw [walsh_testMap_of_eq_neg hμ hrs (by simp [ptOfK, h, Dihedral.normalize_neg _ hs]) l]
    ring

theorem mem_freeConfig_ptOfK_iff {z : Amb d k} (h : ∀ i, z i ≠ 0)
    (hn : ∀ r s, ‖z r‖ = ‖z s‖) : ptOfK z ∈ freeConfig d k ↔ z ∉ joinNonFree d k := by
  have key1 : ∀ r s, ptOfK z r = ptOfK z s ↔ z r = z s := by
    intro r s
    refine ⟨fun e => ?_, fun e => by simp [ptOfK, e]⟩
    have e' := congrArg Subtype.val e
    simp only [ptOfK] at e'
    rw [Dihedral.eq_norm_smul_normalize (h r), Dihedral.eq_norm_smul_normalize (h s), hn r s, e']
  have key2 : ∀ r s, ptOfK z r = -ptOfK z s ↔ z r = -z s := by
    intro r s
    refine ⟨fun e => ?_, fun e => by simp [ptOfK, e, Dihedral.normalize_neg _ (h s)]⟩
    have e' := congrArg Subtype.val e
    simp only [ptOfK, coe_neg_sphere] at e'
    rw [Dihedral.eq_norm_smul_normalize (h r), Dihedral.eq_norm_smul_normalize (h s), hn r s, e',
      smul_neg]
  simp only [freeConfig, joinNonFree, mem_ofPred_eq, not_or, not_exists, not_and, ne_eq, key1,
    key2]
  constructor
  · intro hf
    exact ⟨h, fun r s hrs => hf r s hrs⟩
  · intro hf r s hrs
    exact hf.2 r s hrs

/-- **Proposition 2.2(i)** of arXiv:1509.02959: if some mass is nonzero, the join test map has no
zeros on the non-free part of the join. -/
theorem joinMapK_testMap_ne_zero {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    (hne : ∃ l, μ l univ ≠ 0) (hk : k ≠ 0) {z : Amb d k} (hz : z ∈ joinNonFree d k) :
    joinMapK (testMap μ) z ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := (joinMapK_eq_zero_iff hk).1 h0
  have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk)
  have hz0 : ∀ i, z i ≠ 0 := fun i e => by
    have := h1 i; rw [e, norm_zero] at this; linarith [this.symm.le.trans_lt' hkpos]
  have hn : ∀ r s, ‖z r‖ = ‖z s‖ := fun r s =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h1])
  exact (mem_freeConfig_ptOfK_iff hz0 hn).1 (mem_freeConfig_of_testMap_eq_zero hμ hne h2) hz

/-- **Proposition 2.2(ii)** of arXiv:1509.02959: for `j ≥ 1` probability masses `μ`, `μ'`, the
straight-line homotopy between the product test maps has no zeros on the non-free part
`Y_{d,k}^{>1}` (the Walsh coordinate of `{r, s}` is `±1` on `x_r = ±x_s`). -/
theorem testMap_lineMap_ne_zero (hj : 0 < j) {μ μ' : Fin j → Measure (E d)}
    (hμ : ∀ l, IsMass (μ l)) (hμ' : ∀ l, IsMass (μ' l)) (h1 : ∀ l, (μ l).real univ = 1)
    (h1' : ∀ l, (μ' l).real univ = 1) {t : ℝ} {x : Fin k → Examples.Sphere d}
    (hx : x ∉ freeConfig d k) : (1 - t) • testMap μ x + t • testMap μ' x ≠ 0 := by
  intro h0
  simp only [freeConfig, mem_ofPred_eq, not_forall, not_and_or, not_not] at hx
  obtain ⟨r, s, hrs, h | h⟩ := hx
  · have := congrArg (fun v : WkTarget j k => walsh (v ⟨0, hj⟩) {r, s}) h0
    simp only [Pi.add_apply, Pi.smul_apply, walsh_add, walsh_smul, Pi.zero_apply] at this
    rw [walsh_testMap_of_eq hμ hrs h, walsh_testMap_of_eq hμ' hrs h, h1, h1',
      show walsh (0 : (Fin k → ZMod 2) → ℝ) {r, s} = 0 by simp [walsh]] at this
    linarith
  · have := congrArg (fun v : WkTarget j k => walsh (v ⟨0, hj⟩) {r, s}) h0
    simp only [Pi.add_apply, Pi.smul_apply, walsh_add, walsh_smul, Pi.zero_apply] at this
    rw [walsh_testMap_of_eq_neg hμ hrs h, walsh_testMap_of_eq_neg hμ' hrs h, h1, h1',
      show walsh (0 : (Fin k → ZMod 2) → ℝ) {r, s} = 0 by simp [walsh]] at this
    linarith

/-- **Proposition 2.2(iii)** of arXiv:1509.02959: for `j ≥ 1` probability masses `μ`, `μ'`, the
straight-line homotopy between the join test maps has no zeros on the non-free part of the
join. -/
theorem joinMapK_lineMap_ne_zero (hj : 0 < j) (hk : k ≠ 0) {μ μ' : Fin j → Measure (E d)}
    (hμ : ∀ l, IsMass (μ l)) (hμ' : ∀ l, IsMass (μ' l)) (h1 : ∀ l, (μ l).real univ = 1)
    (h1' : ∀ l, (μ' l).real univ = 1) {t : ℝ} {z : Amb d k} (hz : z ∈ joinNonFree d k) :
    (1 - t) • joinMapK (testMap μ) z + t • joinMapK (testMap μ') z ≠ 0 := by
  have hW : ((1 - t) • joinMapK (testMap μ) z + t • joinMapK (testMap μ') z) =
      joinMapK (fun x => (1 - t) • testMap μ x + t • testMap μ' x) z := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [joinMapK, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [joinMapK, Prod.snd_add, Prod.smul_snd, smul_add, smul_comm (1 - t),
        smul_comm t]
  rw [hW]
  intro h0
  obtain ⟨h1z, h2⟩ := (joinMapK_eq_zero_iff hk).1 h0
  have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk)
  have hz0 : ∀ i, z i ≠ 0 := fun i e => by
    have := h1z i; rw [e, norm_zero] at this; linarith [this.symm.le.trans_lt' hkpos]
  have hn : ∀ r s, ‖z r‖ = ‖z s‖ := fun r s =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1z, h1z])
  exact testMap_lineMap_ne_zero hj hμ hμ' h1 h1'
    (fun hf => (mem_freeConfig_ptOfK_iff hz0 hn).1 hf hz) h2

/-! ### The criteria -/

/-- The squared norm `∑ aᵢ² + ∑_{l, β} v_{l,β}²` of `JTgt j k`. -/
def jtNormSq (v : JTgt j k) : ℝ := ∑ i, v.1 i ^ 2 + tgtNormSq v.2

/-- A `W_k`-map from the join to `W_k ⊕ U_k^{⊕j}`: continuous on the join, with values in
`joinTgtSub j k` there, and equivariant. -/
structure IsJoinMap (G : Amb d k → JTgt j k) : Prop where
  continuousOn : ContinuousOn G (joinSphere d k)
  mem : ∀ z ∈ joinSphere d k, G z ∈ joinTgtSub j k
  equivariant : ∀ g, ∀ z ∈ joinSphere d k, G (wkAct g z) = jtAct g (G z)

theorem wkAct_mem_joinSphere (g : Wk k) {z : Amb d k} (hz : z ∈ joinSphere d k) :
    wkAct g z ∈ joinSphere d k := by
  show jnK _ = 1; rw [jnK_wkAct]; exact hz

theorem jtNormSq_jtAct (g : Wk k) (v : JTgt j k) : jtNormSq (jtAct g v) = jtNormSq v := by
  simp only [jtNormSq, jtAct_apply, tgtNormSq_tgtAct]
  congr 1
  exact Equiv.sum_comp g.right.symm (fun i => v.1 i ^ 2)

theorem jtNormSq_pos {v : JTgt j k} (hv : v ≠ 0) : 0 < jtNormSq v := by
  by_cases h2 : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
    obtain ⟨i, hi⟩ : ∃ i, v.1 i ≠ 0 := by
      by_contra! h; exact h1 (funext h)
    have : 0 < ∑ i, v.1 i ^ 2 := lt_of_lt_of_le (pow_pos (abs_pos.mpr hi) 2 |>.trans_eq
      (sq_abs _)) (Finset.single_le_sum (f := fun i => v.1 i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
    have h0 : tgtNormSq v.2 = 0 := by simp [h2, tgtNormSq]
    simp only [jtNormSq, h0, add_zero]; exact this
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tgtNormSq_pos h2)

theorem continuous_jtNormSq : Continuous (jtNormSq (j := j) (k := k)) := by
  unfold jtNormSq
  exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2).add
    (continuous_tgtNormSq.comp continuous_snd)

theorem jtNormSq_smul (c : ℝ) (v : JTgt j k) : jtNormSq (c • v) = c ^ 2 * jtNormSq v := by
  simp only [jtNormSq, Prod.smul_fst, Prod.smul_snd, tgtNormSq_smul, Pi.smul_apply, smul_eq_mul,
    mul_pow, mul_add, Finset.mul_sum]

/-- **Maps into the sphere versus maps without zeros**, for the join: every `W_k`-map from the
join to `W_k ⊕ U_k^{⊕j}` has a zero exactly when there is no `W_k`-map from the join into the
unit sphere `S(W_k ⊕ U_k^{⊕j})` (radial projection). -/
theorem forall_exists_zero_iff_not_exists_sphere_join :
    (∀ G : Amb d k → JTgt j k, IsJoinMap G → ∃ z ∈ joinSphere d k, G z = 0) ↔
      ¬ ∃ G : Amb d k → JTgt j k, IsJoinMap G ∧ ∀ z ∈ joinSphere d k, jtNormSq (G z) = 1 := by
  constructor
  · rintro h ⟨G, hG, h1⟩
    obtain ⟨z, hz, h0⟩ := h G hG
    have := h1 z hz
    rw [h0] at this
    simp [jtNormSq, tgtNormSq] at this
  · intro h G hG
    by_contra! h0
    apply h
    have hpos : ∀ z ∈ joinSphere d k, 0 < jtNormSq (G z) := fun z hz => jtNormSq_pos (h0 z hz)
    refine ⟨fun z => (√(jtNormSq (G z)))⁻¹ • G z, ⟨?_, fun z hz => ?_, fun g z hz => ?_⟩,
      fun z hz => ?_⟩
    · refine ContinuousOn.smul (ContinuousOn.inv₀ (f := fun z => √(jtNormSq (G z))) ?_
        fun z hz => ?_) hG.continuousOn
      · exact (continuous_jtNormSq.comp_continuousOn hG.continuousOn).sqrt
      · exact (Real.sqrt_pos.mpr (hpos z hz)).ne'
    · exact (joinTgtSub j k).smul_mem _ (hG.mem z hz)
    · rw [hG.equivariant g z hz, jtNormSq_jtAct, map_smul]
    · rw [jtNormSq_smul, inv_pow, Real.sq_sqrt (hpos z hz).le, inv_mul_cancel₀ (hpos z hz).ne']

theorem isJoinMap_joinMapK {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hF : IsWkMapOn univ F) (hk : k ≠ 0) : IsJoinMap (joinMapK F) :=
  ⟨(continuous_joinMapK (continuousOn_univ.mp hF.continuousOn)).continuousOn,
    fun _ hz => joinMapK_mem_joinTgtSub (fun x => hF.sum_eq_zero x (mem_univ x)) hk hz,
    fun g _ _ => joinMapK_wkAct (fun g x => hF.equivariant g x (mem_univ x)) g _⟩

/-- **Proposition 2.1(ii)** of arXiv:1509.02959 for the join (with "every `W_k`-map has a zero"
in place of "there is no `W_k`-map into the sphere", see
`forall_exists_zero_iff_not_exists_sphere_join`): if every `W_k`-map from the join
`X_{d,k}` to `W_k ⊕ U_k^{⊕j}` has a zero, then `Δ(j, k) ≤ d`. -/
theorem massEquipartPropK_of_forall_exists_zero_join (hd : 1 ≤ d) (hk : k ≠ 0)
    (h : ∀ G : Amb d k → JTgt j k, IsJoinMap G → ∃ z ∈ joinSphere d k, G z = 0) :
    MassEquipartPropK j k d := by
  intro μ hμ
  obtain ⟨z, -, hz⟩ := h _ (isJoinMap_joinMapK (isWkMapOn_testMap hμ) hk)
  exact exists_isEquipartitionK_of_testMap_eq_zero hd hμ ((joinMapK_eq_zero_iff hk).1 hz).2

/-! ### The relative criteria -/

/-- For `j ≥ 1`, it suffices to equipartition probability masses: a mass of positive total mass
is normalized and a null mass is replaced by a probability mass. -/
theorem massEquipartPropK_of_probability (hj : 1 ≤ j)
    (h : ∀ μ : Fin j → Measure (E d), (∀ l, IsMass (μ l)) → (∀ l, (μ l).real univ = 1) →
      ∃ (u : Fin k → E d) (a : Fin k → ℝ), ∀ l, IsEquipartitionK (μ l) u a) :
    MassEquipartPropK j k d := by
  classical
  intro μ hμ
  have hfin := fun l => (hμ l).1
  let ν₀ : Measure (E d) :=
    ProbabilityTheory.cond volume (Metric.ball (0 : E d) (((0 : ℕ) : ℝ) + 1)⁻¹)
  have hν₀ : IsMass ν₀ :=
    isMass_of_absolutelyContinuous ProbabilityTheory.cond_absolutelyContinuous
  let ν : Fin j → Measure (E d) := fun l => if μ l univ = 0 then ν₀ else (μ l univ)⁻¹ • μ l
  have hν : ∀ l, IsMass (ν l) := fun l => by
    by_cases h0 : μ l univ = 0
    · simp only [ν, h0, ite_true]; exact hν₀
    · simp only [ν, h0, ite_false]
      refine ⟨inferInstance, fun u hu a => ?_⟩
      rw [smul_apply, (hμ l).2 u hu a, smul_zero]
  have hν1 : ∀ l, (ν l).real univ = 1 := fun l => by
    by_cases h0 : μ l univ = 0
    · have : IsProbabilityMeasure ν₀ := by simp only [ν₀]; infer_instance
      simp only [ν, h0, ite_true, measureReal_def, measure_univ, ENNReal.toReal_one]
    · simp only [ν, h0, ite_false, measureReal_def, smul_apply, smul_eq_mul]
      rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), ENNReal.toReal_one]
  obtain ⟨u, a, hua⟩ := h ν hν hν1
  refine ⟨u, a, fun l => ⟨(hua ⟨0, hj⟩).1, fun β γ => ?_⟩⟩
  by_cases h0 : μ l univ = 0
  · rw [measure_mono_null (Set.subset_univ _) h0, measure_mono_null (Set.subset_univ _) h0]
  · have hμl : μ l = μ l univ • ν l := by
      simp only [ν, h0, ite_false, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _),
        one_smul]
    rw [hμl, smul_apply, smul_apply, (hua l).2 β γ]

/-- A `W_k`-homotopy on `S ⊆ Y_{d,k}` from `F` to `G` without zeros: continuous on
`[0, 1] × S`, with values in `U_k^{⊕j}`, equivariant at every time, and nowhere zero. -/
structure IsWkHomotopyOn (S : Set (Fin k → Examples.Sphere d))
    (H : ℝ × (Fin k → Examples.Sphere d) → WkTarget j k)
    (F G : (Fin k → Examples.Sphere d) → WkTarget j k) : Prop where
  continuousOn : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ S)
  sum_eq_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ l, ∑ β, H (t, x) l β = 0
  equivariant : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g, ∀ x ∈ S, H (t, wkAct g x) = tgtAct g (H (t, x))
  zero : ∀ x ∈ S, H (0, x) = F x
  one : ∀ x ∈ S, H (1, x) = G x
  ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, H (t, x) ≠ 0

/-- A `W_k`-homotopy on `S ⊆ X_{d,k}` from `F` to `G` without zeros: continuous on
`[0, 1] × S`, with values in `W_k ⊕ U_k^{⊕j}`, equivariant at every time, and nowhere zero. -/
structure IsJoinHomotopyOn (S : Set (Amb d k)) (H : ℝ × Amb d k → JTgt j k)
    (F G : Amb d k → JTgt j k) : Prop where
  continuousOn : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ S)
  mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, H (t, z) ∈ joinTgtSub j k
  equivariant : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g, ∀ z ∈ S, H (t, wkAct g z) = jtAct g (H (t, z))
  zero : ∀ z ∈ S, H (0, z) = F z
  one : ∀ z ∈ S, H (1, z) = G z
  ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, H (t, z) ≠ 0

theorem continuous_testMap {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l)) :
    Continuous (testMap (k := k) μ) :=
  continuousOn_univ.mp (isWkMapOn_testMap hμ).continuousOn

/-- **Theorem 2.3(i)** of arXiv:1509.02959, with maps into the sphere encoded as maps without
zeros (`TopComb.MassPartition.forall_exists_zero_iff_not_exists_sphere`): let `μ₀` be `j ≥ 1`
probability masses on `ℝ^d`, `d ≥ 1`. If there is no `W_k`-map `G : Y_{d,k} → U_k^{⊕j}` without
zeros whose restriction to the non-free part `Y_{d,k}^{>1}` is `W_k`-homotopic, without zeros,
to that of the test map `φ_{μ₀}`, then `Δ(j, k) ≤ d`. -/
theorem massEquipartPropK_of_not_exists_homotopy (hd : 1 ≤ d) (hj : 1 ≤ j)
    {μ₀ : Fin j → Measure (E d)} (hμ₀ : ∀ l, IsMass (μ₀ l)) (h₀ : ∀ l, (μ₀ l).real univ = 1)
    (h : ¬ ∃ (G : (Fin k → Examples.Sphere d) → WkTarget j k)
      (H : ℝ × (Fin k → Examples.Sphere d) → WkTarget j k),
      IsWkMapOn univ G ∧ (∀ x, G x ≠ 0) ∧
        IsWkHomotopyOn (freeConfig d k)ᶜ H (testMap μ₀) G) :
    MassEquipartPropK j k d := by
  refine massEquipartPropK_of_probability hj fun μ hμ h1 => ?_
  by_contra hno
  have hG : ∀ x, testMap (k := k) μ x ≠ 0 := fun x hx =>
    hno (exists_isEquipartitionK_of_testMap_eq_zero hd hμ hx)
  have hc₀ := continuous_testMap (k := k) hμ₀
  have hc := continuous_testMap (k := k) hμ
  have e₀ := isWkMapOn_testMap (k := k) hμ₀
  have e₁ := isWkMapOn_testMap (k := k) hμ
  refine h ⟨testMap μ, fun p => (1 - p.1) • testMap μ₀ p.2 + p.1 • testMap μ p.2, e₁, hG,
    ⟨?_, fun t _ x _ l => ?_, fun t _ g x _ => ?_, fun x _ => ?_, fun x _ => ?_,
      fun t _ x hx => testMap_lineMap_ne_zero hj hμ₀ hμ h₀ h1 hx⟩⟩
  · exact (((continuous_const.sub continuous_fst).smul (hc₀.comp continuous_snd)).add
      (continuous_fst.smul (hc.comp continuous_snd))).continuousOn
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, e₀.sum_eq_zero x (mem_univ x), e₁.sum_eq_zero x (mem_univ x)]
    ring
  · simp only [e₀.equivariant g x (mem_univ x), e₁.equivariant g x (mem_univ x), map_add,
      map_smul]
  · simp
  · simp

/-- **Theorem 2.3(ii)** of arXiv:1509.02959, with maps into the sphere encoded as maps without
zeros (`forall_exists_zero_iff_not_exists_sphere_join`): let `μ₀` be `j ≥ 1` probability masses
on `ℝ^d`, `d ≥ 1`, and `k ≥ 1`. If there is no `W_k`-map `G` from the join `X_{d,k}` to
`W_k ⊕ U_k^{⊕j}` without zeros whose restriction to the non-free part `X_{d,k}^{>1}` is
`W_k`-homotopic, without zeros, to that of the join test map `ψ_{μ₀}`, then `Δ(j, k) ≤ d`. -/
theorem massEquipartPropK_of_not_exists_homotopy_join (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : k ≠ 0)
    {μ₀ : Fin j → Measure (E d)} (hμ₀ : ∀ l, IsMass (μ₀ l)) (h₀ : ∀ l, (μ₀ l).real univ = 1)
    (h : ¬ ∃ (G : Amb d k → JTgt j k) (H : ℝ × Amb d k → JTgt j k),
      IsJoinMap G ∧ (∀ z ∈ joinSphere d k, G z ≠ 0) ∧
        IsJoinHomotopyOn (joinSphere d k ∩ joinNonFree d k) H (joinMapK (testMap μ₀)) G) :
    MassEquipartPropK j k d := by
  refine massEquipartPropK_of_probability hj fun μ hμ h1 => ?_
  by_contra hno
  have hG : ∀ z ∈ joinSphere d k, joinMapK (testMap (k := k) μ) z ≠ 0 := fun z _ hz =>
    hno (exists_isEquipartitionK_of_testMap_eq_zero hd hμ ((joinMapK_eq_zero_iff hk).1 hz).2)
  have hc₀ := continuous_joinMapK (continuous_testMap (k := k) hμ₀)
  have hc := continuous_joinMapK (continuous_testMap (k := k) hμ)
  have e₀ := isJoinMap_joinMapK (isWkMapOn_testMap (k := k) hμ₀) hk
  have e₁ := isJoinMap_joinMapK (isWkMapOn_testMap (k := k) hμ) hk
  refine h ⟨joinMapK (testMap μ), fun p => (1 - p.1) • joinMapK (testMap μ₀) p.2 +
    p.1 • joinMapK (testMap μ) p.2, e₁, hG,
    ⟨?_, fun t _ z hz => ?_, fun t _ g z hz => ?_, fun z _ => ?_, fun z _ => ?_,
      fun t _ z hz => joinMapK_lineMap_ne_zero hj hk hμ₀ hμ h₀ h1 hz.2⟩⟩
  · exact (((continuous_const.sub continuous_fst).smul (hc₀.comp continuous_snd)).add
      (continuous_fst.smul (hc.comp continuous_snd))).continuousOn
  · exact (joinTgtSub j k).add_mem ((joinTgtSub j k).smul_mem _ (e₀.mem z hz.1))
      ((joinTgtSub j k).smul_mem _ (e₁.mem z hz.1))
  · simp only [e₀.equivariant g z hz.1, e₁.equivariant g z hz.1, map_add, map_smul]
  · simp
  · simp

end TopComb.Hyperoctahedral
