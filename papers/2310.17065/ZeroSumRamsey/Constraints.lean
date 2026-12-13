module

public import ZeroSumRamsey.Barycenter
public import TopComb.Spaces.CycleJoin

/-!
# Theorem 1.7 of arXiv:2310.17065 (EGZ with constraints)

`theorem_1_7`: for `p` prime, `a_1, …, a_{2p−1} ∈ ℤ/p` and `d_1, …, d_{p−1} ∈ ℤ/p ∖ {0}` there are
indices `i_1 < ⋯ < i_p` and pairwise distinct `b_1, …, b_p ∈ ℤ/p` with
`{a_{i_1} + b_1, …, a_{i_p} + b_p} = ℤ/p`, such that `b_{k+1} = b_k + d_j` whenever `i_k, i_{k+1}`
are the two columns of the `j`-th pair `{2j − 1, 2j}`.

The proof is the paper's. The rows of the `p × (2p − 1)` chessboard are the parts of the deleted
join `(Δ_{2p−2})^{*p}_Δ = [p]^{*(2p−1)}`; the subcomplex `X` allows, in the columns `2j − 1, 2j`,
the rows `x` and `y` only for `y − x ∈ {0, d_j}`. It is the join of `p − 1` cycles of length `2p`
and of `[p]`, hence `(2p − 3)`-connected (`TopComb.isConnBelow_poly_cycPermPre`). On `X` the map
`x ↦ (f(x) − b, (φ_i(x) − avg φ)_i) ∈ W_p ⊕ W_p`, with `f` the simplicial map `(i, j) ↦ a_j + i`
and `φ_i ≥ 0` vanishing exactly when row `i` meets at most one column, has a zero by Dold's theorem.
The paper uses the distance from the subcomplexes `Y_i = {|A_i| ≤ 1}` in place of `φ_i`; here
`φ_i(x) = (∑_j x_{ij})² − ∑_j x_{ij}²`. At the zero all rows meet at most one column (there are
fewer than `2p` columns), so the zero lies in the chessboard `Δ_{p,2p−1}` and gives the
subsequence; the edges of the cycles give the constraints.

Columns are numbered from `0`, so the paper's pair `{2j − 1, 2j}` is `{2j, 2j + 1}` for
`j = 0, …, p − 2`, and `d` is indexed by `Fin (p - 1)`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

namespace Theorem17

/-! ### Rows meeting at most one column -/

/-- `φ(y) = (∑ y)² − ∑ y²`, which for `y ≥ 0` vanishes iff `y` has at most one nonzero entry. -/
def rowDefect {m : ℕ} (y : Fin m → ℝ) : ℝ := (∑ j, y j) ^ 2 - ∑ j, y j ^ 2

theorem rowDefect_eq {m : ℕ} (y : Fin m → ℝ) :
    rowDefect y = ∑ i, y i * (∑ j, y j - y i) := by
  simp only [rowDefect, mul_sub, sum_sub_distrib, ← sum_mul, sq]

theorem rowDefect_nonneg {m : ℕ} {y : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j) : 0 ≤ rowDefect y := by
  rw [rowDefect_eq]
  exact sum_nonneg fun i _ => mul_nonneg (hy i)
    (sub_nonneg.2 (single_le_sum (fun j _ => hy j) (mem_univ i)))

theorem rowDefect_pos {m : ℕ} {y : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j) {j₁ j₂ : Fin m}
    (h : j₁ ≠ j₂) (h1 : y j₁ ≠ 0) (h2 : y j₂ ≠ 0) : 0 < rowDefect y := by
  classical
  rw [rowDefect_eq]
  have hle : y j₁ + y j₂ ≤ ∑ j, y j := by
    rw [← sum_pair h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hy j
  have hpos : 0 < y j₁ * (∑ j, y j - y j₁) := by
    have : 0 < y j₂ := lt_of_le_of_ne (hy j₂) (Ne.symm h2)
    exact mul_pos (lt_of_le_of_ne (hy j₁) (Ne.symm h1)) (by linarith)
  refine lt_of_lt_of_le hpos (single_le_sum (f := fun i => y i * (∑ j, y j - y i))
    (fun i _ => mul_nonneg (hy i) (sub_nonneg.2 (single_le_sum (fun j _ => hy j) (mem_univ i))))
    (mem_univ j₁))

theorem rowDefect_eq_zero {m : ℕ} {y : Fin m → ℝ}
    (h : ∀ j₁ j₂, y j₁ ≠ 0 → y j₂ ≠ 0 → j₁ = j₂) : rowDefect y = 0 := by
  classical
  by_cases hne : ∃ j, y j ≠ 0
  · obtain ⟨j, hj⟩ := hne
    have h0 : ∀ j', j' ≠ j → y j' = 0 := fun j' hj' => by
      by_contra h'
      exact hj' (h j' j h' hj)
    rw [rowDefect, sum_eq_single j (fun j' _ hj' => h0 j' hj') (by simp),
      sum_eq_single j (fun j' _ hj' => by rw [h0 j' hj']; ring) (by simp), sub_self]
  · push Not at hne
    simp [rowDefect, hne]

/-! ### The cyclic group and the constraints -/

variable {p : ℕ} [hp : Fact p.Prime]

/-- The identification `Fin p ≃ ℤ/p` of the labels. -/
def ε (p : ℕ) [NeZero p] : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv

theorem ε_finRotate [NeZero p] (k : Fin p) : ε p (finRotate p k) = ε p k + 1 := by
  simp [ε]

theorem ε_finRotate_symm [NeZero p] (k : Fin p) : ε p ((finRotate p).symm k) = ε p k - 1 := by
  simp [ε]

theorem ε_finRotate_zpow [NeZero p] (j : ℤ) (k : Fin p) :
    ε p ((finRotate p ^ j) k) = ε p k + j := by
  induction j using Int.induction_on generalizing k with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, ε_finRotate]
    push_cast
    ring
  | pred j ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def, ε_finRotate_symm]
    push_cast
    ring

/-- The constant of the `b`-th column pair, extended by `-1` beyond the last pair. -/
def dExt (d : Fin (p - 1) → ZMod p) (b : ℕ) : ZMod p :=
  if h : b < p - 1 then d ⟨b, h⟩ else -1

theorem dExt_ne_zero {d : Fin (p - 1) → ZMod p} (hd : ∀ j, d j ≠ 0) (b : ℕ) : dExt d b ≠ 0 := by
  unfold dExt
  split_ifs
  · exact hd _
  · exact neg_ne_zero.2 one_ne_zero

/-- The step of the `b`-th cycle: `x ↦ x − d_b` on the labels. -/
def step [NeZero p] (d : Fin (p - 1) → ZMod p) (b : ℕ) : Equiv.Perm (Fin p) :=
  ((ε p).trans (Equiv.subRight (dExt d b))).trans (ε p).symm

theorem ε_step [NeZero p] (d : Fin (p - 1) → ZMod p) (b : ℕ) (k : Fin p) :
    ε p (step d b k) = ε p k - dExt d b := by
  simp [step]

/-- The relabeling `x ↦ −d_b⁻¹ x` turning the `b`-th cycle into the step-one cycle. -/
def relabel [NeZero p] {d : Fin (p - 1) → ZMod p} (hd : ∀ j, d j ≠ 0) (b : ℕ) :
    Equiv.Perm (Fin p) :=
  ((ε p).trans (Equiv.mulLeft₀ (-(dExt d b)⁻¹) (neg_ne_zero.2 (inv_ne_zero (dExt_ne_zero hd b)))))
    |>.trans (ε p).symm

theorem step_comm [NeZero p] (d : Fin (p - 1) → ZMod p) (b : ℕ) :
    step d b * finRotate p = finRotate p * step d b := by
  ext k
  apply congrArg Fin.val
  apply (ε p).injective
  simp only [Equiv.Perm.mul_apply, ε_step, ε_finRotate]
  ring

theorem relabel_step [NeZero p] {d : Fin (p - 1) → ZMod p} (hd : ∀ j, d j ≠ 0) (b : ℕ) :
    relabel hd b * step d b = finRotate p * relabel hd b := by
  ext k
  apply congrArg Fin.val
  apply (ε p).injective
  simp only [Equiv.Perm.mul_apply, ε_finRotate, relabel, step, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.mulLeft₀_apply, Equiv.subRight_apply]
  have := dExt_ne_zero hd b
  field_simp
  ring

end Theorem17

open Theorem17 in
/-- **Theorem 1.7** of arXiv:2310.17065: let `p` be a prime, `a_1, …, a_{2p−1}` a sequence in
`ℤ/p` and `d_1, …, d_{p−1} ∈ ℤ/p ∖ {0}`. Then there are a subsequence `a_{i_1}, …, a_{i_p}`,
`i_1 < ⋯ < i_p` (the order embedding `i`), and pairwise distinct `b_1, …, b_p ∈ ℤ/p` (the
injection `b`) with `{a_{i_1} + b_1, …, a_{i_p} + b_p} = ℤ/p`, such that `b_{k'} = b_k + d_j`
whenever `i_k` and `i_{k'}` are the two columns of the `j`-th pair. Columns and pairs are numbered
from `0`: the `j`-th pair consists of the columns `2j` and `2j + 1`, the paper's columns `2j + 1`
and `2j + 2`; then `i_k` is odd in the paper's numbering and `k' = k + 1`. -/
theorem theorem_1_7 {p : ℕ} [hp : Fact p.Prime] (a : Fin (2 * p - 1) → ZMod p)
    (d : Fin (p - 1) → ZMod p) (hd : ∀ j, d j ≠ 0) :
    ∃ (i : Fin p ↪o Fin (2 * p - 1)) (b : Fin p ↪ ZMod p),
      Set.range (fun k => a (i k) + b k) = Set.univ ∧
      ∀ (j : Fin (p - 1)) (k k' : Fin p), (i k : ℕ) = 2 * j → (i k' : ℕ) = 2 * j + 1 →
        b k' = b k + d j := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 := hp.out.two_le
  have hcp : Fintype.card (ZMod p) = p := ZMod.card p
  let n := 2 * p - 2
  have hcol : 2 * p - 1 ≤ n + 1 := by omega
  have hcol' : 2 * p - 1 = n + 1 := by omega
  let s : ℕ → Equiv.Perm (Fin p) := step d
  have hs : ∀ b, s b * finRotate p = finRotate p * s b := step_comm d
  let _ := cycPermSpaceMulAction (r := p) n hs
  have := continuousConstSMul_cycPermSpace (r := p) n hs
  have hconn : TopologicalSpace.IsNConnected ((p - 1) * 2 - 1) (CycPermSpace p n s) := by
    have h := isConnBelow_poly_cycPermPre (r := p) (by omega) n (relabel_step hd)
    exact isConnBelow_succ_iff_isNConnected.1 (h.mono (by omega))
  -- the point of `ℝ^{ℤ/p × [2p − 1]}` of a point of `X`
  let B : CycPermSpace p n s → ZMod p × Fin (2 * p - 1) → ℝ :=
    fun x v => joinToJ x.1 ((ε p).symm v.1) (Fin.castLE hcol v.2)
  have hz : Continuous fun x : CycPermSpace p n s => joinToJ x.1 :=
    continuous_joinToJ.comp continuous_subtype_val
  have hBc : Continuous B := by
    refine continuous_pi fun v => ?_
    exact (continuous_apply (Fin.castLE hcol v.2)).comp
      ((continuous_apply ((ε p).symm v.1)).comp hz)
  have hBJ : ∀ x : CycPermSpace p n s, joinToJ x.1 ∈ CycleJoinPerm p n s :=
    fun x => joinToJ_mem_CycleJoinPerm x.2
  have hB0 : ∀ x v, 0 ≤ B x v := fun x v => (hBJ x).1.1 _ _
  have hB1 : ∀ x, ∑ v, B x v = 1 := by
    intro x
    rw [← (hBJ x).1.2.1, Fintype.sum_prod_type]
    refine Fintype.sum_equiv (ε p).symm _ _ fun c => ?_
    exact Fintype.sum_equiv (finCongr hcol') _ _ fun j =>
      congrArg (joinToJ x.1 ((ε p).symm c)) (Fin.ext rfl)
  have hBcol : ∀ x c c' j, B x (c, j) ≠ 0 → B x (c', j) ≠ 0 → c = c' := by
    intro x c c' j h1 h2
    by_contra hcc
    have hdis := (hBJ x).1.2.2 ((ε p).symm c) ((ε p).symm c') ((ε p).symm.injective.ne hcc)
    rw [disjoint_supp_iff] at hdis
    exact mul_ne_zero h1 h2 (hdis _)
  -- the test map
  let μ : Fin (2 * p - 1) → ZMod p → ℝ := fun j => Pi.single (a j) 1
  have hμ : ∀ j, μ j ∈ simplex (ZMod p) := fun j => piSingle_mem_simplex _
  let F : CycPermSpace p n s → ZMod p → ℝ := fun x => shiftCombination μ (B x)
  let φ : CycPermSpace p n s → ZMod p → ℝ := fun x c => rowDefect fun j => B x (c, j)
  let g : CycPermSpace p n s → Fin p → Fin 2 → ℝ := fun x k t =>
    if t = 0 then F x (ε p k) - (p : ℝ)⁻¹ else φ x (ε p k) - (p : ℝ)⁻¹ * ∑ c, φ x c
  have hFc : Continuous F := (continuous_shiftCombination μ).comp hBc
  have hφc : ∀ c, Continuous fun x => φ x c := fun c => by
    simp only [φ, rowDefect]
    fun_prop
  have hg : Continuous g := by
    refine continuous_pi fun k => continuous_pi fun t => ?_
    by_cases ht : t = 0
    · simp only [g, ht, ↓reduceIte]
      exact ((continuous_apply _).comp hFc).sub continuous_const
    · simp only [g, ht, ↓reduceIte]
      exact (hφc _).sub (continuous_const.mul (continuous_finsetSum _ fun c _ => hφc c))
  have hgW : ∀ x, g x ∈ W p 2 := by
    intro x
    funext t
    simp only [Finset.sum_apply, Pi.zero_apply]
    have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hF1 : ∑ k : Fin p, F x (ε p k) = 1 :=
      (Fintype.sum_equiv (ε p) _ (F x) fun _ => rfl).trans
        ((sum_shiftCombination hμ (B x)).trans (hB1 x))
    have hφ1 : ∑ k : Fin p, φ x (ε p k) = ∑ c, φ x c :=
      Fintype.sum_equiv (ε p) _ (φ x) fun _ => rfl
    by_cases ht : t = 0
    · simp only [g, ht, ↓reduceIte]
      rw [sum_sub_distrib, hF1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hpne, sub_self]
    · simp only [g, ht, ↓reduceIte]
      rw [sum_sub_distrib, hφ1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hpne, one_mul, sub_self]
  have hge : ∀ (h : Subgroup.zpowers (finRotate p)) (x : CycPermSpace p n s),
      g (h • x) = tupAct (h : Equiv.Perm (Fin p)) (g x) := by
    intro h x
    obtain ⟨j, hj⟩ := h.2
    have hεh : ∀ k, ε p ((h : Equiv.Perm (Fin p)) k) = ε p k + j := fun k => by
      rw [← hj, ε_finRotate_zpow]
    have hεh' : ∀ k, ε p ((h : Equiv.Perm (Fin p)).symm k) = ε p k - j := fun k => by
      have := hεh ((h : Equiv.Perm (Fin p)).symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [this, add_sub_cancel_right]
    have hJ : joinToJ (h • x).1 = tupAct (h : Equiv.Perm (Fin p)) (joinToJ x.1) :=
      joinToJ_eq_tupAct h x.1 (h • x).1
        (AbstractSimplicialComplex.realizationMulAction_smul_val _ h x.1)
    have hB : B (h • x) = rowShift (j : ZMod p) (B x) := by
      funext v
      simp only [B, rowShift, hJ, tupAct_apply]
      congr 1
      apply (ε p).injective
      rw [hεh', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hF' : F (h • x) = shiftFun (j : ZMod p) (F x) := by
      simp only [F, hB, shiftCombination_rowShift]
    have hφ' : ∀ c, φ (h • x) c = φ x (c - j) := fun c => by
      simp only [φ, hB, rowShift]
    have hsumφ : ∑ c, φ (h • x) c = ∑ c, φ x c := by
      simp only [hφ']
      exact Fintype.sum_equiv (Equiv.subRight (j : ZMod p)) _ _ fun _ => rfl
    funext k t
    simp only [g, tupAct_apply]
    rw [hsumφ, hF', hφ', shiftFun, hεh']
  obtain ⟨x, hx⟩ := exists_eq_zero_of_cyclic_map hp.out hg hgW hge hconn
  have hF0 : ∀ c, F x c = (p : ℝ)⁻¹ := fun c => by
    have := congrFun (congrFun hx ((ε p).symm c)) 0
    simpa [g, sub_eq_zero] using this
  have hφ0 : ∀ c, φ x c = (p : ℝ)⁻¹ * ∑ c', φ x c' := fun c => by
    have := congrFun (congrFun hx ((ε p).symm c)) 1
    simpa [g, sub_eq_zero] using this
  have hφnn : ∀ c, 0 ≤ φ x c := fun c => rowDefect_nonneg fun j => hB0 x _
  -- every row meets at most one column: otherwise all rows meet two columns, `2p > 2p − 1`
  have hrow : ∀ c, φ x c = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨c0, hc0⟩ := hne
    have hA : 0 < (p : ℝ)⁻¹ * ∑ c', φ x c' := by
      rw [← hφ0 c0]
      exact lt_of_le_of_ne (hφnn c0) (Ne.symm hc0)
    have htwo : ∀ c, ∃ j₁ j₂, j₁ ≠ j₂ ∧ B x (c, j₁) ≠ 0 ∧ B x (c, j₂) ≠ 0 := by
      intro c
      by_contra h
      push Not at h
      have h0 := rowDefect_eq_zero (y := fun j => B x (c, j)) fun j₁ j₂ h1 h2 => by
        by_contra hj
        exact h2 (h j₁ j₂ hj h1)
      have := hφ0 c
      simp only [φ] at this
      rw [h0] at this
      linarith
    choose j₁ j₂ hj using htwo
    let ψ : ZMod p × Fin 2 → Fin (2 * p - 1) := fun v => if v.2 = 0 then j₁ v.1 else j₂ v.1
    have hψne : ∀ v, B x (v.1, ψ v) ≠ 0 := fun v => by
      simp only [ψ]
      split_ifs
      · exact (hj v.1).2.1
      · exact (hj v.1).2.2
    have hψ : Function.Injective ψ := by
      rintro ⟨c, t⟩ ⟨c', t'⟩ h
      have hc : c = c' := hBcol x c c' (ψ (c, t)) (hψne (c, t)) (by rw [h]; exact hψne (c', t'))
      subst hc
      refine Prod.ext rfl ?_
      have hne := (hj c).1
      by_cases ht : t = 0 <;> by_cases ht' : t' = 0
      · rw [ht, ht']
      · exfalso
        simp only [ψ, ht, ht', ↓reduceIte] at h
        exact hne h
      · exfalso
        simp only [ψ, ht, ht', ↓reduceIte] at h
        exact hne h.symm
      · exact (Fin.eq_one_of_ne_zero t ht).trans (Fin.eq_one_of_ne_zero t' ht').symm
    have := Fintype.card_le_of_injective ψ hψ
    simp only [Fintype.card_prod, hcp, Fintype.card_fin] at this
    omega
  have hBx : B x ∈ chessboardSpace (ZMod p) (Fin (2 * p - 1)) := by
    refine mem_chessboardSpace_of (hB0 x) (hB1 x) (fun v w hv hw h => ?_)
      (fun v w hv hw h => Prod.ext (hBcol x v.1 w.1 v.2 hv (by rw [h]; exact hw)) h)
    by_contra hvw
    have hj : v.2 ≠ w.2 := fun h' => hvw (Prod.ext h h')
    have hpos := rowDefect_pos (y := fun j => B x (v.1, j)) (fun j => hB0 x _) hj hv
      (by rw [h]; exact hw)
    have := hrow v.1
    simp only [φ] at this
    linarith
  obtain ⟨π, hπ⟩ :=
    exists_embedding_of_mem_chessboardSpace hBx (by rw [hcp, Fintype.card_fin]; omega)
  have hFπ : ∀ c, F x c = ∑ i, if a (π i) + i = c then B x (i, π i) else 0 := by
    intro c
    simp only [F, shiftCombination, μ]
    rw [hπ (M := ZMod p → ℝ)]
    simp only [shiftFun_single, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    exact sum_congr rfl fun i _ => by simp only [eq_comm]
  have hpinv : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hp.out.ne_zero)
  have hσs : Function.Surjective fun i => a (π i) + i := by
    intro c
    by_contra hc
    push Not at hc
    have h := hFπ c
    rw [hF0, sum_eq_zero fun i _ => ite_eq_right (hc i)] at h
    exact hpinv h
  have hσ : Function.Bijective fun i => a (π i) + i :=
    ⟨Finite.injective_iff_surjective.2 hσs, hσs⟩
  have hBne : ∀ i, B x (i, π i) ≠ 0 := by
    intro i
    have h := hFπ (a (π i) + i)
    rw [hF0, sum_eq_single i (fun i' _ hi' => ite_eq_right fun h' => hi' (hσ.1 h'))
      (by simp), ite_eq_left rfl] at h
    rw [← h]
    exact hpinv
  -- the constraints from the edges of the cycles
  have hcons : ∀ (j : Fin (p - 1)) (c c' : ZMod p), (π c : ℕ) = 2 * j →
      (π c' : ℕ) = 2 * j + 1 → c' = c + d j := by
    intro j c c' h1 h2
    have hz1 : joinToJ x.1 ((ε p).symm c) (Fin.castLE hcol (π c)) ≠ 0 := hBne c
    have hz2 : joinToJ x.1 ((ε p).symm c') (Fin.castLE hcol (π c')) ≠ 0 := hBne c'
    rcases (hBJ x).2 _ _ _ _ hz1 hz2 (by simp [h1, h2]) (by simp [h1]) with e | e
    · have := (ε p).symm.injective e
      subst this
      omega
    · have hv2 : (Fin.castLE hcol (π c) : ℕ) / 2 = j := by
        simp only [Fin.val_castLE, h1]
        omega
      rw [hv2] at e
      have := congrArg (ε p) e
      rw [Equiv.apply_symm_apply, ε_step, Equiv.apply_symm_apply] at this
      have hD : dExt d j = d j := by simp [dExt]
      rw [hD] at this
      rw [this, sub_add_cancel]
  -- the subsequence and the `b_k`
  let S : Finset (Fin (2 * p - 1)) := univ.map π
  have hS : #S = p := by simp [S, hcp]
  let i := S.orderEmbOfFin hS
  have hiS : ∀ k, ∃ c, π c = i k := fun k => by
    have := S.orderEmbOfFin_mem hS k
    simp only [S, mem_map, mem_univ, true_and] at this
    exact this
  choose bf hbf using hiS
  have hbinj : Function.Injective bf := fun k k' h =>
    i.injective (by rw [← hbf k, ← hbf k', h])
  have hbbij : Function.Bijective bf :=
    (Fintype.bijective_iff_injective_and_card bf).2 ⟨hbinj, by rw [Fintype.card_fin, hcp]⟩
  refine ⟨i, ⟨bf, hbinj⟩, ?_, fun j k k' h1 h2 => ?_⟩
  · refine Set.eq_univ_of_forall fun c => ?_
    obtain ⟨i0, hi0⟩ := hσ.2 c
    obtain ⟨k, hk⟩ := hbbij.2 i0
    refine ⟨k, ?_⟩
    simp only [Function.Embedding.coeFn_mk]
    rw [← hbf k, hk]
    exact hi0
  · simp only [Function.Embedding.coeFn_mk]
    exact hcons j (bf k) (bf k') (by rw [hbf]; exact h1) (by rw [hbf]; exact h2)

end ZeroSumRamsey

end
