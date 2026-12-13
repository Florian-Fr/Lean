module

public import TopComb.MassPartition.Scheme

@[expose] public section

/-!
# Section 3: bounds and reductions for `Δ(j, k)`

Section 3 of arXiv:1502.02975 (and the remarks of Section 1.1 on `k ≤ d`).

* `theorem_3_1`: the lower bound `⌈(2^k − 1) j / k⌉ ≤ Δ(j, k)` of Ramos (from the library's
  `ramosBound_le_massDelta`, which is proved by the argument of Avis and Ramos for absolutely
  continuous measures and transferred to masses);
* `theorem_3_2`: the upper bound `Δ(2^t + r, k) ≤ 2^{t+k−1} + r` of Mani-Levitska, Vrećica and
  Živaljević (the library's `massEquipartPropK_mlvz`);
* `equipartition_le`, `le_delta`: equipartitions of a nonzero mass by `k` hyperplanes in `ℝ^d`
  exist only for `k ≤ d`, and `k ≤ Δ(j, k)` (Section 1.1);
* `reduction_3_1`: the reduction `Δ(j, k) ≤ Δ(2j, k − 1)` (display (3.1));
* `proposition_3_3`, `theorem_3_4`: the topological analogue of Matschke's reduction.

In Proposition 3.3, `U_k^{⊕(j−1)} ⊕ ⨁_{α ∈ B} V_α` is the subspace of `U_k^{⊕j}` whose last block
has vanishing Walsh coordinates at the singletons `{i}` (`lastBlockB`), and `Y_{d−1,k} ⊆ Y_{d,k}`
is the product of the equators `x_i(d+1) = 0` (`equator`), the oriented linear hyperplanes.
-/

noncomputable section

open MeasureTheory Set Function TopComb.MassPartition TopComb.Products

namespace GHRTopology

variable {d k j : ℕ}

/-! ### Theorems 3.1 and 3.2, and `k ≤ d` -/

/-- **Theorem 3.1** of arXiv:1502.02975 (Ramos): `⌈(2^k − 1) j / k⌉ ≤ Δ(j, k)` for `j, k ≥ 1`. -/
theorem theorem_3_1 (_hj : 1 ≤ j) (hk : 1 ≤ k) : ramosBound j k ≤ massDelta j k :=
  ramosBound_le_massDelta j hk

/-- **Theorem 3.2** of arXiv:1502.02975 (Mani-Levitska, Vrećica, Živaljević):
`Δ(2^t + r, k) ≤ 2^{t+k−1} + r` for `k ≥ 1` and `0 ≤ r ≤ 2^t − 1`. -/
theorem theorem_3_2 {t r : ℕ} (_hk : 1 ≤ k) (hr : r ≤ 2 ^ t - 1) :
    massDelta (2 ^ t + r) k ≤ 2 ^ (t + k - 1) + r :=
  Nat.sInf_le (massEquipartPropK_mlvz (by have := Nat.one_le_two_pow (n := t); omega))

/-- Section 1.1 of arXiv:1502.02975: an arrangement of `k` affine hyperplanes in `ℝ^d` can
equipartition a mass of positive total measure (in the paper: a probability measure) only if
`k ≤ d`. -/
theorem equipartition_le {μ : Measure (E d)} (hμ : IsMass μ) (h0 : μ univ ≠ 0)
    {u : Fin k → E d} {a : Fin k → ℝ} (h : IsEquipartitionK μ u a) : k ≤ d :=
  h.le hμ h0

/-- Section 1.2 of arXiv:1502.02975: `k ≤ Δ(j, k)` for `j ≥ 1`. -/
theorem le_delta (hj : 1 ≤ j) : k ≤ massDelta j k :=
  le_massDelta hj

/-- **The reduction (3.1)** of arXiv:1502.02975 (Hadwiger, Ramos): `Δ(j, k) ≤ Δ(2j, k − 1)` for
`k ≥ 2`. -/
theorem reduction_3_1 (hk : 2 ≤ k) : massDelta j k ≤ massDelta (2 * j) (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  simpa using massDelta_succ_le_two_mul j (k := k) (by omega)

/-! ### The subspaces of Proposition 3.3 -/

/-- `U_k^{⊕j}` (with its coordinate sums) as a subspace of `(ℝ^{(ℤ/2)^k})^j`. -/
def sumZero (j k : ℕ) : Submodule ℝ (WkTarget j k) where
  carrier := {v | ∀ l, ∑ β, v l β = 0}
  add_mem' {v w} hv hw l := by simp [Finset.sum_add_distrib, hv l, hw l]
  zero_mem' l := by simp
  smul_mem' c v hv l := by simp [← Finset.mul_sum, hv l]

/-- `⨁_{α ∈ B} V_α` in the last block: the last block of `(ℝ^{(ℤ/2)^k})^{j+1}` has vanishing Walsh
coordinates at the singletons `{i}` (the characters `α ∈ A` with exactly one nonzero entry). -/
def lastBlockB (j k : ℕ) : Submodule ℝ (WkTarget (j + 1) k) where
  carrier := {v | ∀ i, walsh (v (Fin.last j)) {i} = 0}
  add_mem' {v w} hv hw i := by
    simp only [walsh, mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *
    rw [hv i, hw i, add_zero]
  zero_mem' i := by simp [walsh]
  smul_mem' c v hv i := by
    simp only [walsh, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [show ∑ β, walshSign (∑ i' ∈ {i}, β i') * (c * v (Fin.last j) β) =
      c * ∑ β, walshSign (∑ i' ∈ {i}, β i') * v (Fin.last j) β by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring, hv i, mul_zero]

theorem walsh_singleton (y : (Fin k → ZMod 2) → ℝ) (i : Fin k) :
    walsh y {i} = ∑ β, walshSign (β i) * y β := by
  simp [walsh]

theorem walshSign_mul_self (b : ZMod 2) : walshSign b * walshSign b = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [walshSign_zero, walshSign_one]

/-- The Walsh coordinate at a singleton of a translated and permuted block. -/
theorem walsh_tgtAct_singleton (g : Wk k) (v : WkTarget j k) (l : Fin j) (i : Fin k) :
    walsh (tgtAct g v l) {i} =
      walshSign (Multiplicative.toAdd g.left i) * walsh (v l) {g.right.symm i} := by
  rw [walsh_singleton, walsh_singleton, Finset.mul_sum]
  refine Fintype.sum_bijective _ (bijective_label (Multiplicative.toAdd g.left) g.right) _ _
    fun α => ?_
  simp only [tgtAct_apply, comp_apply, Equiv.apply_symm_apply, Pi.add_apply, walshSign_add]
  rw [← mul_assoc, ← mul_assoc, mul_comm (walshSign (Multiplicative.toAdd g.left i)),
    mul_assoc (walshSign (α i)), walshSign_mul_self, mul_one]

theorem tgtAct_mem_sumZero (g : Wk k) {v : WkTarget j k} (hv : v ∈ sumZero j k) :
    tgtAct g v ∈ sumZero j k := fun l => by
  rw [sum_tgtAct]; exact hv l

theorem tgtAct_mem_lastBlockB (g : Wk k) {v : WkTarget (j + 1) k} (hv : v ∈ lastBlockB j k) :
    tgtAct g v ∈ lastBlockB j k := fun i => by
  rw [walsh_tgtAct_singleton]
  have : walsh (v (Fin.last j)) {g.right.symm i} = 0 := hv _
  rw [this, mul_zero]

/-! ### The product of the equators -/

/-- `Y_{d,k}` inside `Y_{d+1,k}`: the product of the equators `x_i(d + 2) = 0`, the oriented linear
hyperplanes. -/
def equator (d k : ℕ) : Set (Fin k → TopComb.Examples.Sphere (d + 1)) :=
  {x | ∀ i, (x i : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) = 0}

theorem isClosed_equator : IsClosed (equator d k) := by
  have : equator d k = ⋂ i, {x | (x i : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) = 0} :=
    by ext x; simp [equator]
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq
    ((PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp (continuous_apply i)))
    continuous_const

theorem signFlip_coe (b : ZMod 2) (v : TopComb.Examples.Sphere d) :
    ((signFlip b v : TopComb.Examples.Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      signFlip b (v : EuclideanSpace ℝ (Fin (d + 1))) := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem wkAct_mem_equator (g : Wk k) : MapsTo (wkAct g) (equator d k) (equator d k) := by
  intro x hx i
  simp only [wkAct, signFlip_coe]
  rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h <;> rw [h]
  · simpa using hx _
  · simpa using hx _

/-- The first `d + 1` coordinates of a point of `ℝ^{d+2}`. -/
def dropLast (v : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun m => v (Fin.castSucc m)

theorem continuous_dropLast : Continuous (dropLast (d := d)) := by
  unfold dropLast; fun_prop

theorem dropLast_neg (v : EuclideanSpace ℝ (Fin (d + 2))) : dropLast (-v) = -dropLast v := by
  ext m; simp [dropLast]

theorem norm_dropLast_of_last_eq_zero {v : EuclideanSpace ℝ (Fin (d + 2))}
    (hv : v (Fin.last (d + 1)) = 0) : ‖dropLast v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp [dropLast, hv]

/-- The point of the equator as a point of `S^d` (a fixed point off the equator). -/
def toEquator (v : TopComb.Examples.Sphere (d + 1)) : TopComb.Examples.Sphere d :=
  if h : (v : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) = 0 then
    ⟨dropLast v, by
      rw [mem_sphere_zero_iff_norm, norm_dropLast_of_last_eq_zero h]
      exact mem_sphere_zero_iff_norm.mp v.2⟩
  else ⟨EuclideanSpace.single 0 1, by simp⟩

theorem coe_toEquator {v : TopComb.Examples.Sphere (d + 1)}
    (h : (v : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) = 0) :
    (toEquator v : EuclideanSpace ℝ (Fin (d + 1))) = dropLast v := by
  simp [toEquator, h]

theorem toEquator_signFlip (b : ZMod 2) {v : TopComb.Examples.Sphere (d + 1)}
    (h : (v : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) = 0) :
    toEquator (signFlip b v) = signFlip b (toEquator v) := by
  have h' : ((signFlip b v : TopComb.Examples.Sphere (d + 1)) :
      EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) = 0 := by
    rw [signFlip_coe]; rcases zmod2_cases b with rfl | rfl <;> simp [h]
  apply Subtype.ext
  rw [coe_toEquator h', signFlip_coe, signFlip_coe, coe_toEquator h]
  rcases zmod2_cases b with rfl | rfl <;> simp [dropLast_neg]

theorem wkAct_toEquator (g : Wk k) {x : Fin k → TopComb.Examples.Sphere (d + 1)}
    (hx : x ∈ equator d k) :
    (fun i => toEquator (wkAct g x i)) = wkAct g fun i => toEquator (x i) := by
  funext i
  simp only [wkAct]
  exact toEquator_signFlip _ (hx _)

theorem continuous_sphere_coord {n : ℕ} (i : Fin k) (m : Fin (n + 1)) :
    Continuous fun x : Fin k → TopComb.Examples.Sphere n =>
      (x i : EuclideanSpace ℝ (Fin (n + 1))) m :=
  (PiLp.continuous_apply 2 _ m).comp (continuous_subtype_val.comp (continuous_apply i))

/-! ### The last row `Φ` -/

/-- The map `Φ` of Proposition 3.3: the last coordinates `x_i(d + 2)` of the `k` points, placed in
the Walsh coordinates at the singletons of the last block: `Φ(x)_α = ∑ᵢ (-1)^{αᵢ} x_i(d + 2)`. -/
def lastRow (x : Fin k → TopComb.Examples.Sphere (d + 1)) : WkTarget (j + 1) k :=
  fun l α => if l = Fin.last j then
    ∑ i, walshSign (α i) * (x i : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) else 0

/-- `∑_α (-1)^{αᵢ} = 0`. -/
theorem sum_walshSign_apply (i : Fin k) : ∑ α : Fin k → ZMod 2, walshSign (α i) = 0 := by
  have h := Fintype.sum_equiv (Equiv.addRight (Pi.single i 1 : Fin k → ZMod 2))
    (fun α => walshSign (α i)) (fun α => -walshSign (α i)) fun α => by
      simp [TopComb.Products.walshSign_add_one]
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- `∑_α (-1)^{αᵢ + α_{i'}}` is `2^k` for `i = i'` and `0` otherwise. -/
theorem sum_walshSign_mul_walshSign (i i' : Fin k) :
    ∑ α : Fin k → ZMod 2, walshSign (α i) * walshSign (α i') = if i = i' then 2 ^ k else 0 := by
  split_ifs with h
  · subst h
    simp [walshSign_mul_self, Finset.card_univ, ZMod.card]
  · have h' := Fintype.sum_equiv (Equiv.addRight (Pi.single i' 1 : Fin k → ZMod 2))
      (fun α => walshSign (α i) * walshSign (α i'))
      (fun α => -(walshSign (α i) * walshSign (α i'))) fun α => by
        simp [TopComb.Products.walshSign_add_one, Pi.single_eq_of_ne h]
    rw [Finset.sum_neg_distrib] at h'
    linarith

theorem walsh_lastRow (x : Fin k → TopComb.Examples.Sphere (d + 1)) (i : Fin k) :
    walsh (lastRow (j := j) x (Fin.last j)) {i} =
      2 ^ k * (x i : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)) := by
  rw [walsh_singleton]
  simp only [lastRow, ↓reduceIte, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_walshSign_mul_walshSign]
  simp

theorem lastRow_isWkMap : IsWkMapOn univ (lastRow (d := d) (k := k) (j := j)) := by
  refine IsWkMapOn.of_generators (fun _ _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · refine (continuous_pi fun l => continuous_pi fun α => ?_).continuousOn
    unfold lastRow
    split_ifs
    · exact continuous_finsetSum _ fun i _ => continuous_const.mul
        ((PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp (continuous_apply i)))
    · exact continuous_const
  · intro x _ l
    unfold lastRow
    split_ifs
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_walshSign_apply, zero_mul, Finset.sum_const_zero]
    · simp
  · intro x _ i l β
    unfold lastRow
    split_ifs
    · refine Finset.sum_congr rfl fun i' _ => ?_
      rcases eq_or_ne i' i with rfl | h
      · simp [TopComb.Products.walshSign_add_one]
      · simp [update_of_ne h, Pi.single_eq_of_ne h]
    · rfl
  · intro x _ σ l β
    unfold lastRow
    split_ifs
    · exact (Equiv.sum_comp σ.symm _).symm.trans (by simp)
    · rfl

/-! ### Proposition 3.3 and Theorem 3.4 -/

/-- "Every `W_k`-map `Y_{d,k} → U_k^{⊕j}` has a zero", the form of "there is no `W_k`-map
`Y_{d,k} → S(U_k^{⊕j})`" used here. -/
def AllWkMapsVanish (d k j : ℕ) : Prop :=
  ∀ F : (Fin k → TopComb.Examples.Sphere d) → WkTarget j k, IsWkMapOn univ F → ∃ x ∈ univ, F x = 0

/-- **Proposition 3.3** of arXiv:1502.02975 (the topological analogue of Matschke's reduction):
if every `W_k`-map `Y_{d+1,k} → U_k^{⊕(j+1)}` has a zero (there is no `W_k`-map into the sphere),
then every `W_k`-map `Y_{d,k} → U_k^{⊕j} ⊕ ⨁_{α ∈ B} V_α` has a zero. Extend the map equivariantly
from the product of equators to `Y_{d+1,k}` and add the last row `Φ`, which vanishes exactly on
the equators. -/
theorem proposition_3_3 (h : AllWkMapsVanish (d + 1) k (j + 1))
    (G : (Fin k → TopComb.Examples.Sphere d) → WkTarget (j + 1) k) (hG : IsWkMapOn univ G)
    (hB : ∀ x, G x ∈ lastBlockB j k) : ∃ x, G x = 0 := by
  have hGc : Continuous G := continuousOn_univ.mp hG.continuousOn
  -- the map on the equators
  let f : (Fin k → TopComb.Examples.Sphere (d + 1)) → WkTarget (j + 1) k :=
    fun x => G fun i => toEquator (x i)
  have hfc : ContinuousOn f (equator d k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (equator d k).domRestrict f = fun x : equator d k => G fun i =>
        ⟨dropLast (x.1 i), by
          rw [mem_sphere_zero_iff_norm, norm_dropLast_of_last_eq_zero (x.2 i)]
          exact mem_sphere_zero_iff_norm.mp (x.1 i).2⟩ := by
      funext x
      exact congrArg G (funext fun i => Subtype.ext (coe_toEquator (x.2 i)))
    rw [this]
    exact hGc.comp (continuous_pi fun i => (continuous_dropLast.comp
      (continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_subtype_val))).subtype_mk _)
  have hfV : ∀ x ∈ equator d k, f x ∈ sumZero (j + 1) k ⊓ lastBlockB j k :=
    fun x _ => ⟨hG.sum_eq_zero _ (mem_univ _), hB _⟩
  have hfeq : ∀ g, ∀ x ∈ equator d k, f (wkAct g x) = tgtAct g (f x) := fun g x hx => by
    simp only [f]
    rw [wkAct_toEquator g hx, hG.equivariant g _ (mem_univ _)]
  obtain ⟨F, hFc, hFV, hFeq, hFA⟩ := exists_equivariant_extension_wk isClosed_equator
    wkAct_mem_equator (V := sumZero (j + 1) k ⊓ lastBlockB j k)
    (fun g v hv => ⟨tgtAct_mem_sumZero g hv.1, tgtAct_mem_lastBlockB g hv.2⟩) hfc hfV hfeq
  -- `F ⊕ Φ` has a zero
  have hΦ := lastRow_isWkMap (d := d) (k := k) (j := j)
  obtain ⟨x, -, hx⟩ := h (fun x => F x + lastRow x)
    ⟨(hFc.add (continuousOn_univ.mp hΦ.continuousOn)).continuousOn, fun x _ l => by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [(hFV x).1 l, hΦ.sum_eq_zero x (mem_univ _) l, add_zero],
    fun g x _ => by rw [hFeq, hΦ.equivariant g x (mem_univ _), map_add]⟩
  -- it lies on the equators, since the Walsh coordinates of the last block at `{i}` vanish
  have hxA : x ∈ equator d k := by
    intro i
    have h1 := congrArg (fun v : WkTarget (j + 1) k => walsh (v (Fin.last j)) {i}) hx
    simp only [Pi.add_apply, Pi.zero_apply] at h1
    have hadd : walsh (F x (Fin.last j) + lastRow x (Fin.last j)) {i} =
        walsh (F x (Fin.last j)) {i} + walsh (lastRow (j := j) x (Fin.last j)) {i} := by
      simp only [walsh, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have h0 : walsh (0 : (Fin k → ZMod 2) → ℝ) {i} = 0 := by simp [walsh]
    rw [hadd, (hFV x).2 i, zero_add, walsh_lastRow, h0] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  refine ⟨fun i => toEquator (x i), ?_⟩
  have hΦ0 : lastRow (j := j) x = 0 := by
    funext l α
    simp only [lastRow, Pi.zero_apply]
    split_ifs
    · simp [hxA _]
    · rfl
  rw [hΦ0, add_zero, hFA x hxA] at hx
  exact hx

/-- One step of Theorem 3.4: a `W_k`-map into `U_k^{⊕j}` padded by a zero block is a map into
`U_k^{⊕j} ⊕ ⨁_{α ∈ B} V_α`. -/
theorem allWkMapsVanish_pred (h : AllWkMapsVanish (d + 1) k (j + 1)) : AllWkMapsVanish d k j := by
  intro G hG
  let G' : (Fin k → TopComb.Examples.Sphere d) → WkTarget (j + 1) k :=
    fun x => Fin.snoc (G x) 0
  have hG' : IsWkMapOn univ G' := by
    refine ⟨?_, fun x _ l => ?_, fun g x _ => ?_⟩
    · refine (continuous_pi fun l => ?_).continuousOn
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [G', Fin.snoc_last]; exact continuous_const
      · simp only [G', Fin.snoc_castSucc]
        exact (continuous_apply l).comp (continuousOn_univ.mp hG.continuousOn)
    · refine Fin.lastCases ?_ (fun l => ?_) l
      · simp [G']
      · simpa [G'] using hG.sum_eq_zero x (mem_univ _) l
    · funext l α
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp [G', tgtAct_apply]
      · simp only [G', tgtAct_apply, Fin.snoc_castSucc]
        rw [hG.equivariant g x (mem_univ _), tgtAct_apply]
  obtain ⟨x, hx⟩ := proposition_3_3 h G' hG' fun x i => by simp [G', walsh]
  refine ⟨x, mem_univ _, funext fun l => ?_⟩
  have := congrFun hx (Fin.castSucc l)
  simpa [G'] using this

/-- The map `x ↦ (∏ᵢ (-1)^{αᵢ} x_i(d + 1))_α`: a `W_k`-map `Y_{d,k} → U_k^{⊕j}` for `k ≥ 1`,
without zeros for `d = 0`. -/
def lastCoordProd (x : Fin k → TopComb.Examples.Sphere d) : WkTarget j k :=
  fun _ α => ∏ i, walshSign (α i) * (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)

theorem lastCoordProd_isWkMap (hk : 1 ≤ k) :
    IsWkMapOn univ (lastCoordProd (d := d) (k := k) (j := j)) := by
  refine IsWkMapOn.of_generators (fun _ _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · exact (continuous_pi fun l => continuous_pi fun α => continuous_finsetProd _ fun i _ =>
      continuous_const.mul (continuous_sphere_coord i _)).continuousOn
  · intro x _ l
    simp only [lastCoordProd]
    rw [← Fintype.prod_sum (fun i (b : ZMod 2) =>
      walshSign b * (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) ?_
    have : ∀ c : ℝ, ∑ b : ZMod 2, walshSign b * c = 0 := fun c => by
      have h2 : ∑ b : ZMod 2, walshSign b * c = walshSign 0 * c + walshSign 1 * c :=
        Fin.sum_univ_two _
      rw [h2, walshSign_zero, walshSign_one]; ring
    exact this _
  · intro x _ i l β
    simp only [lastCoordProd]
    refine Finset.prod_congr rfl fun i' _ => ?_
    rcases eq_or_ne i' i with rfl | h
    · simp [TopComb.Products.walshSign_add_one]
    · simp [update_of_ne h, Pi.single_eq_of_ne h]
  · intro x _ σ l β
    simp only [lastCoordProd]
    exact (Equiv.prod_comp σ.symm _).symm.trans (by simp)

theorem not_allWkMapsVanish_zero (hk : 1 ≤ k) (hj : 1 ≤ j) : ¬ AllWkMapsVanish 0 k j := by
  intro h
  obtain ⟨x, -, hx⟩ := h _ (lastCoordProd_isWkMap hk)
  have := congrFun (congrFun hx ⟨0, hj⟩) 0
  simp only [lastCoordProd, Pi.zero_apply, walshSign_zero, one_mul] at this
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp this
  have hn := mem_sphere_zero_iff_norm.mp (x i).2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hn
  simp only [Fin.last_zero] at hi
  simp [hi] at hn

/-- **Theorem 3.4** of arXiv:1502.02975: if every `W_k`-map `Y_{d,k} → U_k^{⊕j}` has a zero (there
is no `W_k`-map `Y_{d,k} → S(U_k^{⊕j})`), then `Δ(j − m, k) ≤ d − m` for `1 ≤ m ≤ j − 1`. -/
theorem theorem_3_4 {m : ℕ} (h : AllWkMapsVanish d k j) (_hm : 1 ≤ m) (hmj : m ≤ j - 1) :
    massDelta (j - m) k ≤ d - m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- with no hyperplanes the property holds in every dimension
    exact (Nat.sInf_le (s := {d | MassEquipartPropK (j - m) 0 d}) (fun μ _ =>
      ⟨Fin.elim0, Fin.elim0, fun l => ⟨fun i => i.elim0, fun β γ => by
        rw [Subsingleton.elim β γ]⟩⟩ : MassEquipartPropK (j - m) 0 0)).trans (Nat.zero_le _)
  have hj : 1 ≤ j := by omega
  -- `d ≥ j`
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd h (not_allWkMapsVanish_zero hk hj)
    · exact hd
  have hjd : j ≤ d := by
    have := (massEquipartPropK_of_forall_exists_zero hd h).avis_ramos
    have h2 : k ≤ 2 ^ k - 1 := by have := Nat.lt_two_pow_self (n := k); omega
    have h3 : k * j ≤ (2 ^ k - 1) * j := Nat.mul_le_mul_right _ h2
    nlinarith
  -- iterate Proposition 3.3
  have hiter : ∀ n, n ≤ m → AllWkMapsVanish (d - n) k (j - n) := by
    intro n hn
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := ih (by omega)
      rw [show d - n = d - (n + 1) + 1 by omega, show j - n = j - (n + 1) + 1 by omega] at this
      exact allWkMapsVanish_pred this
  exact Nat.sInf_le (massEquipartPropK_of_forall_exists_zero (by omega) (hiter m le_rfl))

end GHRTopology
