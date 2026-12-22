module

public import TopComb.Index.Hyperoctahedral.Join
public import TopComb.Index.Hyperoctahedral.Avoid

@[expose] public section

/-!
# Shielded maps and the straight-line homotopy of join maps

For `W_k`-maps `F : Y_{d,k} → U_k^{⊕j}` (arXiv:1509.02959, Section 2):

* `IsShieldedK F`: on `x_r = x_s` (`r ≠ s`) every Walsh coordinate `walsh (F x l) {r, s}` is
  `≥ 0`; `IsStrictShieldedK`: it is `> 0`. Test maps of probability masses are strictly
  shielded (`walsh_testMap_of_eq`). For an equivariant shielded map the coordinate is `≤ 0` on
  `x_r = −x_s` (`walsh_nonpos_of_eq_neg`).
* `joinHom φ F (t, z) = (1 − t) ψ_φ(z) + t ψ_F(z)`, the straight-line homotopy of the join maps
  on all of `(ℝ^{d+1})^k`: continuous (`continuous_joinHom`) and equivariant
  (`joinHom_wkAct`). For a strictly shielded `φ`, a shielded `F` without zeros and `j ≥ 1`, it
  has no zeros on the non-free part for `t ∈ [0, 1]` (`joinHom_ne_zero_of_mem_joinNonFree`); its
  zeros have `|zᵢ|² = 1/k` for all `i` at every time (`joinHom_eq_zero_iff`).
* The target `YK j k = ℝ^k × U_k^{⊕j}`, of dimension `k + j (2^k − 1)` (`finrank_YK`), with the
  `W_k`-action `yAct` and the projection `projU` onto `U_k^{⊕j}` (subtracting block means);
  `joinHomY` is `joinHom` read in `YK j k`, and `wkGrpAct` packages the actions of `W_k` on
  `(ℝ^{d+1})^k` and `YK j k` for the avoidance theorem `GrpAct.exists_avoid`.
-/

noncomputable section

open Set Module TopComb.MassPartition TopComb.Products

namespace TopComb.Hyperoctahedral

variable {d j k : ℕ}

/-! ### Shielded maps -/

/-- `F` is **shielded**: on `x_r = x_s`, `r ≠ s`, the Walsh coordinates of `{r, s}` are `≥ 0`. -/
def IsShieldedK (F : (Fin k → Examples.Sphere d) → WkTarget j k) : Prop :=
  ∀ x r s, r ≠ s → x r = x s → ∀ l, 0 ≤ walsh (F x l) {r, s}

/-- `F` is **strictly shielded**: on `x_r = x_s`, `r ≠ s`, the Walsh coordinates of `{r, s}` are
`> 0`. -/
def IsStrictShieldedK (F : (Fin k → Examples.Sphere d) → WkTarget j k) : Prop :=
  ∀ x r s, r ≠ s → x r = x s → ∀ l, 0 < walsh (F x l) {r, s}

theorem IsStrictShieldedK.isShieldedK {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (h : IsStrictShieldedK F) : IsShieldedK F :=
  fun x r s hrs e l => (h x r s hrs e l).le

/-- Test maps of probability masses are strictly shielded. -/
theorem isStrictShieldedK_testMap {μ : Fin j → MeasureTheory.Measure (E d)}
    (hμ : ∀ l, IsMass (μ l)) (h1 : ∀ l, (μ l).real univ = 1) :
    IsStrictShieldedK (testMap (k := k) μ) := fun x r s hrs e l => by
  rw [walsh_testMap_of_eq hμ hrs e l, h1]
  exact one_pos

/-- The Walsh coordinate of `{r, s}` after flipping the factor `s`. -/
theorem walsh_tgtAct_flip (s r : Fin k) (v : WkTarget j k) (l : Fin j) :
    walsh (tgtAct (Wk.flip s) v l) {r, s} = -walsh (v l) {r, s} := by
  have : tgtAct (Wk.flip s) v l = fun β => v l (β + Pi.single s 1) :=
    funext fun β => tgtAct_flip s v l β
  rw [this, walsh_translate]
  simp

/-- For an equivariant shielded map, the Walsh coordinate of `{r, s}` is `≤ 0` on
`x_r = −x_s`. -/
theorem walsh_nonpos_of_eq_neg {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hF : IsWkMapOn univ F) (hs : IsShieldedK F) {x : Fin k → Examples.Sphere d} {r s : Fin k}
    (hrs : r ≠ s) (e : x r = -x s) (l : Fin j) : walsh (F x l) {r, s} ≤ 0 := by
  have h := hs (wkAct (Wk.flip s) x) r s hrs (by
    rw [wkAct_flip, Function.update_of_ne hrs, Function.update_self, e]) l
  rw [hF.equivariant _ _ (mem_univ _), walsh_tgtAct_flip] at h
  linarith

/-- For an equivariant strictly shielded map, the Walsh coordinate of `{r, s}` is `< 0` on
`x_r = −x_s`. -/
theorem walsh_neg_of_eq_neg {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hF : IsWkMapOn univ F) (hs : IsStrictShieldedK F) {x : Fin k → Examples.Sphere d}
    {r s : Fin k} (hrs : r ≠ s) (e : x r = -x s) (l : Fin j) : walsh (F x l) {r, s} < 0 := by
  have h := hs (wkAct (Wk.flip s) x) r s hrs (by
    rw [wkAct_flip, Function.update_of_ne hrs, Function.update_self, e]) l
  rw [hF.equivariant _ _ (mem_univ _), walsh_tgtAct_flip] at h
  linarith

/-! ### The straight-line homotopy of join maps -/

/-- `joinHom φ F (t, z) = (1 − t) ψ_φ(z) + t ψ_F(z)`. -/
def joinHom (φ F : (Fin k → Examples.Sphere d) → WkTarget j k) (p : ℝ × Amb d k) : JTgt j k :=
  (1 - p.1) • joinMapK φ p.2 + p.1 • joinMapK F p.2

theorem joinHom_zero (φ F : (Fin k → Examples.Sphere d) → WkTarget j k) (z : Amb d k) :
    joinHom φ F (0, z) = joinMapK φ z := by
  simp [joinHom]

theorem joinHom_one (φ F : (Fin k → Examples.Sphere d) → WkTarget j k) (z : Amb d k) :
    joinHom φ F (1, z) = joinMapK F z := by
  simp [joinHom]

theorem joinHom_eq_joinMapK (φ F : (Fin k → Examples.Sphere d) → WkTarget j k) (t : ℝ)
    (z : Amb d k) : joinHom φ F (t, z) = joinMapK (fun x => (1 - t) • φ x + t • F x) z := by
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [joinHom, joinMapK, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · simp only [joinHom, joinMapK, Prod.snd_add, Prod.smul_snd, smul_add, smul_comm (1 - t),
      smul_comm t]

theorem continuous_joinHom {φ F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hφ : Continuous φ) (hF : Continuous F) : Continuous (joinHom φ F) :=
  ((continuous_const.sub continuous_fst).smul ((continuous_joinMapK hφ).comp continuous_snd)).add
    (continuous_fst.smul ((continuous_joinMapK hF).comp continuous_snd))

theorem joinHom_wkAct {φ F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hφ : IsWkMapOn univ φ) (hF : IsWkMapOn univ F) (g : Wk k) (t : ℝ) (z : Amb d k) :
    joinHom φ F (t, wkAct g z) = jtAct g (joinHom φ F (t, z)) := by
  simp only [joinHom, joinMapK_wkAct (fun g x => hφ.equivariant g x (mem_univ x)),
    joinMapK_wkAct (fun g x => hF.equivariant g x (mem_univ x)), map_add, map_smul]

/-- The first component of the homotopy does not depend on the time. -/
theorem joinHom_fst (φ F : (Fin k → Examples.Sphere d) → WkTarget j k) (t : ℝ) (z : Amb d k)
    (i : Fin k) : (joinHom φ F (t, z)).1 i = ‖z i‖ ^ 2 - (k : ℝ)⁻¹ := by
  rw [joinHom_eq_joinMapK]; rfl

theorem joinHom_eq_zero_iff {φ F : (Fin k → Examples.Sphere d) → WkTarget j k} (hk : k ≠ 0)
    {t : ℝ} {z : Amb d k} :
    joinHom φ F (t, z) = 0 ↔ (∀ i, ‖z i‖ ^ 2 = (k : ℝ)⁻¹) ∧
      (1 - t) • φ (ptOfK z) + t • F (ptOfK z) = 0 := by
  rw [joinHom_eq_joinMapK, joinMapK_eq_zero_iff hk]

/-- On the non-free part the strict shield excludes zeros before time one. At time
one it suffices to exclude a zero of the endpoint at the given configuration. -/
theorem joinHom_ne_zero_of_nonfree_of_endpoint (hj : 0 < j) (hk : k ≠ 0)
    {φ F : (Fin k → Examples.Sphere d) → WkTarget j k} (hφ : IsWkMapOn univ φ)
    (hF : IsWkMapOn univ F) (hφs : IsStrictShieldedK φ) (hFs : IsShieldedK F)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Amb d k}
    (hz : z ∈ joinNonFree d k) (hF0 : joinMapK F z ≠ 0) : joinHom φ F (t, z) ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := (joinHom_eq_zero_iff hk).1 h0
  have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk)
  have hz0 : ∀ i, z i ≠ 0 := fun i e => by
    have := h1 i; rw [e, norm_zero] at this; linarith [this.symm.le.trans_lt' hkpos]
  have hn : ∀ r s, ‖z r‖ = ‖z s‖ := fun r s =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h1])
  have hx := mt (mem_freeConfig_ptOfK_iff hz0 hn).1 (not_not.2 hz)
  simp only [freeConfig, mem_ofPred_eq, not_forall, not_and_or, not_not] at hx
  obtain ⟨r, s, hrs, e | e⟩ := hx
  · rcases ht.2.lt_or_eq with ht1 | ht1
    · have := congrArg (fun v : WkTarget j k => walsh (v ⟨0, hj⟩) {r, s}) h2
      simp only [Pi.add_apply, Pi.smul_apply, walsh_add, walsh_smul, Pi.zero_apply] at this
      have a := hφs _ r s hrs e ⟨0, hj⟩
      have b := hFs _ r s hrs e ⟨0, hj⟩
      have w0 : walsh (0 : (Fin k → ZMod 2) → ℝ) {r, s} = 0 := by simp [walsh]
      rw [w0] at this
      nlinarith [ht.1]
    · subst ht1
      exact hF0 ((joinMapK_eq_zero_iff hk).2 ⟨h1, by simpa using h2⟩)
  · rcases ht.2.lt_or_eq with ht1 | ht1
    · have := congrArg (fun v : WkTarget j k => walsh (v ⟨0, hj⟩) {r, s}) h2
      simp only [Pi.add_apply, Pi.smul_apply, walsh_add, walsh_smul, Pi.zero_apply] at this
      have a := walsh_neg_of_eq_neg hφ hφs hrs e ⟨0, hj⟩
      have b := walsh_nonpos_of_eq_neg hF hFs hrs e ⟨0, hj⟩
      have w0 : walsh (0 : (Fin k → ZMod 2) → ℝ) {r, s} = 0 := by simp [walsh]
      rw [w0] at this
      nlinarith [ht.1]
    · subst ht1
      exact hF0 ((joinMapK_eq_zero_iff hk).2 ⟨h1, by simpa using h2⟩)

/-- **No zeros on the non-free part.** For `j ≥ 1`, a strictly shielded `W_k`-map `φ` and a
shielded `W_k`-map `F` without zeros, the homotopy has no zeros on the non-free part of
`(ℝ^{d+1})^k` for `t ∈ [0, 1]`. -/
theorem joinHom_ne_zero_of_mem_joinNonFree (hj : 0 < j) (hk : k ≠ 0)
    {φ F : (Fin k → Examples.Sphere d) → WkTarget j k} (hφ : IsWkMapOn univ φ)
    (hF : IsWkMapOn univ F) (hφs : IsStrictShieldedK φ) (hFs : IsShieldedK F)
    (hF0 : ∀ x, F x ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Amb d k}
    (hz : z ∈ joinNonFree d k) : joinHom φ F (t, z) ≠ 0 := by
  exact joinHom_ne_zero_of_nonfree_of_endpoint hj hk hφ hF hφs hFs ht hz
    (fun h => hF0 _ ((joinMapK_eq_zero_iff hk).1 h).2)

/-! ### The target `ℝ^k × U_k^{⊕j}` -/

/-- The target `ℝ^k × U_k^{⊕j}` of the join maps on `(ℝ^{d+1})^k`. -/
abbrev YK (j k : ℕ) := (Fin k → ℝ) × ↥(ukSub j k)

theorem mem_ukSub {v : WkTarget j k} : v ∈ ukSub j k ↔ ∀ l, ∑ β, v l β = 0 := Iff.rfl

/-- Subtracting the block means. -/
def meanFree (v : WkTarget j k) : WkTarget j k :=
  fun l β => v l β - (∑ α, v l α) / 2 ^ k

theorem card_bits : (Fintype.card (Fin k → ZMod 2) : ℝ) = 2 ^ k := by
  simp [ZMod.card]

theorem meanFree_mem (v : WkTarget j k) : meanFree v ∈ ukSub j k := fun l => by
  simp only [meanFree, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_bits]
  field_simp
  ring

/-- The equivariant projection onto `U_k^{⊕j}`. -/
def projU : WkTarget j k →ₗ[ℝ] ↥(ukSub j k) where
  toFun v := ⟨meanFree v, meanFree_mem v⟩
  map_add' v w := Subtype.ext <| funext fun l => funext fun β => by
    simp only [meanFree, Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c v := Subtype.ext <| funext fun l => funext fun β => by
    simp only [meanFree, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum]; ring

theorem projU_of_mem {v : WkTarget j k} (hv : v ∈ ukSub j k) : (projU v : WkTarget j k) = v :=
  funext fun l => funext fun β => by
    show v l β - (∑ α, v l α) / 2 ^ k = v l β
    rw [hv l, zero_div, sub_zero]

/-- `W_k` acting on `U_k^{⊕j}`. -/
def tgtActU (g : Wk k) : ↥(ukSub j k) →ₗ[ℝ] ↥(ukSub j k) :=
  (tgtAct g).restrict fun v hv l => by rw [sum_tgtAct]; exact hv l

theorem tgtActU_coe (g : Wk k) (v : ↥(ukSub j k)) :
    (tgtActU g v : WkTarget j k) = tgtAct g v := rfl

theorem projU_tgtAct (g : Wk k) (v : WkTarget j k) : projU (tgtAct g v) = tgtActU g (projU v) :=
  Subtype.ext <| funext fun l => funext fun β => by
    show tgtAct g v l β - (∑ α, tgtAct g v l α) / 2 ^ k = _
    rw [sum_tgtAct]; rfl

/-- `W_k` acting on `YK j k`. -/
def yAct (g : Wk k) : YK j k →L[ℝ] YK j k :=
  LinearMap.toContinuousLinearMap ((permAct g).prodMap (tgtActU g))

theorem yAct_apply (g : Wk k) (v : YK j k) : yAct g v = (permAct g v.1, tgtActU g v.2) := rfl

theorem permAct_one (a : Fin k → ℝ) : permAct 1 a = a := by
  funext i; simp [permAct]

theorem permAct_mul (g h : Wk k) (a : Fin k → ℝ) :
    permAct (g * h) a = permAct g (permAct h a) := rfl

/-- `W_k` acting on `(ℝ^{d+1})^k` and on `YK j k`. -/
def wkGrpAct (d j k : ℕ) : GrpAct (Wk k) (Amb d k) (YK j k) where
  A g := LinearMap.toContinuousLinearMap (ambAct g)
  T g := yAct g
  A_one z := isGroupAct_wkAct.one z
  A_mul g h z := isGroupAct_wkAct.mul g h z
  T_one v := Prod.ext (permAct_one v.1)
    (Subtype.ext (isLinearGroupAct_tgtAct.one (v.2 : WkTarget j k)))
  T_mul g h v := Prod.ext (permAct_mul g h v.1)
    (Subtype.ext (isLinearGroupAct_tgtAct.mul g h (v.2 : WkTarget j k)))

theorem wkGrpAct_A (g : Wk k) (z : Amb d k) : (wkGrpAct d j k).A g z = wkAct g z := rfl

theorem wkGrpAct_T (g : Wk k) (v : YK j k) : (wkGrpAct d j k).T g v = yAct g v := rfl

/-- `joinHom` read in `YK j k`. -/
def joinHomY (φ F : (Fin k → Examples.Sphere d) → WkTarget j k) (p : ℝ × Amb d k) : YK j k :=
  ((joinHom φ F p).1, projU (joinHom φ F p).2)

theorem joinHomY_eq_zero_iff {φ F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hφ : IsWkMapOn univ φ) (hF : IsWkMapOn univ F) (p : ℝ × Amb d k) :
    joinHomY φ F p = 0 ↔ joinHom φ F p = 0 := by
  have hmem : (joinHom φ F p).2 ∈ ukSub j k := fun l => by
    simp [joinHom, joinMapK, Finset.sum_add_distrib, ← Finset.mul_sum,
      hφ.sum_eq_zero _ (mem_univ _), hF.sum_eq_zero _ (mem_univ _)]
  constructor
  · intro h
    refine Prod.ext (by have := congrArg Prod.fst h; exact this) ?_
    rw [← projU_of_mem hmem]
    exact congrArg (fun v : YK j k => (v.2 : WkTarget j k)) h
  · intro h
    simp [joinHomY, h]

theorem continuous_joinHomY {φ F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hφ : Continuous φ) (hF : Continuous F) : Continuous (joinHomY φ F) :=
  have h := continuous_joinHom hφ hF
  continuous_fst.comp h |>.prodMk
    ((LinearMap.continuous_of_finiteDimensional projU).comp (continuous_snd.comp h))

theorem joinHomY_equivariant {φ F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hφ : IsWkMapOn univ φ) (hF : IsWkMapOn univ F) :
    (wkGrpAct d j k).Equivariant (joinHomY φ F) := fun g t z => by
  simp only [joinHomY, wkGrpAct_A, wkGrpAct_T, yAct_apply, joinHom_wkAct hφ hF, jtAct_apply,
    projU_tgtAct]
  rfl

/-! ### Dimensions -/

/-- The block sums `WkTarget j k → ℝ^j`. -/
def ukBlockSum : WkTarget j k →ₗ[ℝ] (Fin j → ℝ) where
  toFun v l := ∑ β, v l β
  map_add' v w := funext fun l => by simp [Finset.sum_add_distrib]
  map_smul' c v := funext fun l => by simp [Finset.mul_sum]

theorem ker_ukBlockSum : LinearMap.ker (ukBlockSum (j := j) (k := k)) = ukSub j k := by
  ext v
  simp only [LinearMap.mem_ker, ukBlockSum, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
    Pi.zero_apply]
  rfl

theorem finrank_ukSub : finrank ℝ ↥(ukSub j k) = j * (2 ^ k - 1) := by
  have hs : Function.Surjective (ukBlockSum (j := j) (k := k)) := fun c =>
    ⟨fun l _ => c l / 2 ^ k, funext fun l => by
      simp only [ukBlockSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_bits]
      field_simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker (ukBlockSum (j := j) (k := k))
  rw [LinearMap.range_eq_top.2 hs, finrank_top, ker_ukBlockSum] at h
  simp only [WkTarget, finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Fintype.card_fun, ZMod.card] at h
  rw [Nat.mul_sub, mul_one, ← h, Nat.add_sub_cancel_left]

theorem finrank_YK : finrank ℝ (YK j k) = k + j * (2 ^ k - 1) := by
  rw [Module.finrank_prod, finrank_ukSub, finrank_fin_fun]

end TopComb.Hyperoctahedral
