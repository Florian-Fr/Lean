module

public import TopComb.CliffordClasses.OddFamilies

/-!
# Excision for the classes of graded bundles with an odd operator

The class of the data `(E, Γ, D, f, p)` of `TopComb.OddFamily` depends only on their restriction to
a neighbourhood of the set `{p ≥ 0}`.

* `OddFamily.toK_eq_of_intertwine`: two data with the same functions `f`, `p` have the same class if
  there are linear maps between the bundles which commute with the gradings and the operators and
  are inverse to each other up to a positive function at the points with `p ≥ 0` and `f = 0`;
* `OddFamily.toK_eq_of_isOpen`: **excision**, for an isomorphism on an open set that contains
  `{p ≥ 0}`.
-/

@[expose] public section

noncomputable section

open Matrix Topology
open scoped Kronecker

namespace TopComb

open KTheory

namespace OddFamily

variable {X ι κ : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [CompactSpace X]

/-- Two data with the same `f` and `p` have the same class if there are linear maps `a`, `b` between
the bundles that commute with the gradings and the operators, such that `b a = w` and `a b = w` for
a function `w ≥ 0` which is positive at the points with `p ≥ 0` and `f = 0`. -/
theorem toK_eq_of_intertwine (F : OddFamily X ι) (F' : OddFamily X κ) (a : C(X, Matrix κ ι ℂ))
    (b : C(X, Matrix ι κ ℂ)) (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, 0 ≤ F.ht x → F.sq x = 0 → 0 < w x)
    (hba : ∀ x, b x * a x = w x • F.pr x) (hab : ∀ x, a x * b x = w x • F'.pr x)
    (ha : ∀ x, a x * F.pr x = a x) (ha' : ∀ x, F'.pr x * a x = a x)
    (hb : ∀ x, F.pr x * b x = b x) (hb' : ∀ x, b x * F'.pr x = b x)
    (hagr : ∀ x, a x * F.gr x = F'.gr x * a x) (hbgr : ∀ x, F.gr x * b x = b x * F'.gr x)
    (haop : ∀ x, a x * F.op x = F'.op x * a x) (hbop : ∀ x, F.op x * b x = b x * F'.op x)
    (hs : ∀ x, F'.sq x = F.sq x) (hh : ∀ x, F'.ht x = F.ht x) : F.toK = F'.toK := by
  let S := F.sum F'.neg hs hh
  let J : S.Extra :=
    { op := fun x ↦ fromBlocks 0 (b x) (a x) 0
      sq := w
      continuous_op := continuous_const.matrix_fromBlocks b.continuous a.continuous continuous_const
      continuous_sq := w.continuous
      pr_mul_op := fun x ↦ by
        change fromBlocks (F.pr x) 0 0 (F'.pr x) * _ = _
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ha',
          hb]
      op_mul_pr := fun x ↦ by
        change _ * fromBlocks (F.pr x) 0 0 (F'.pr x) = _
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ha,
          hb']
      gr_mul_op := fun x ↦ by
        change fromBlocks (F.gr x) 0 0 (-F'.gr x) * _ = -(_ * fromBlocks (F.gr x) 0 0 (-F'.gr x))
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.neg_mul, Matrix.mul_neg, fromBlocks_neg, neg_neg, neg_zero, hagr, hbgr]
      op_mul_op := fun x ↦ by
        change _ = w x • fromBlocks (F.pr x) 0 0 (F'.pr x)
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          hba, hab, fromBlocks_smul, smul_zero]
      anti := fun x ↦ by
        change fromBlocks (F.op x) 0 0 (-F'.op x) * _ + _ * fromBlocks (F.op x) 0 0 (-F'.op x) = 0
        simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          Matrix.neg_mul, Matrix.mul_neg, fromBlocks_add, haop, hbop, add_neg_cancel,
          neg_add_cancel, fromBlocks_zero]
      sq_nonneg := hw }
  have h0 (x) : S.sq x = F.sq x := rfl
  have h1 (x) : S.ht x = F.ht x := rfl
  have h2 (x) : J.sq x = w x := rfl
  have h' (x) : 0 < (⟨F.ht, F.continuous_ht⟩ : C(X, ℝ)) x ^ 2 +
      ((1 : C(X, ℝ)) x ^ 2 * S.sq x + (1 : C(X, ℝ)) x ^ 2 * J.sq x) := by
    change 0 < F.ht x ^ 2 + (1 ^ 2 * F.sq x + 1 ^ 2 * w x)
    linarith [F.pos x, hw x]
  have key : S.toK = 0 := by
    rw [toK_eq_toK_vary J h' fun t _ _ x ↦ ?_]
    · refine toK_eq_zero_of_sq_pos _ fun x hx ↦ ?_
      change 0 < 1 ^ 2 * F.sq x + 1 ^ 2 * w x
      rcases (F.sq_nonneg x).eq_or_lt with h | h
      · linarith [hw' x hx h.symm]
      · linarith [hw x]
    · have e : ((1 - t) * S.ht x + t * F.ht x) ^ 2 + (((1 - t) + t * 1) ^ 2 * S.sq x +
          (t * 1) ^ 2 * J.sq x) = F.ht x ^ 2 + F.sq x + t ^ 2 * w x := by
        rw [h0, h1, h2]
        ring
      exact (add_pos_of_pos_of_nonneg (F.pos x) (mul_nonneg (_root_.sq_nonneg t) (hw x))).trans_eq
        e.symm
  rw [show S.toK = _ from F.toK_sum F'.neg hs hh, toK_neg, ← sub_eq_add_neg, sub_eq_zero] at key
  exact key

omit [DecidableEq ι] in
/-- A cutoff function for the set `{p ≥ 0}` inside an open set. -/
theorem exists_cutoff (F : OddFamily X ι) {N : Set X} (hN : IsOpen N)
    (hp : ∀ x, 0 ≤ F.ht x → x ∈ N) : ∃ χ : C(X, ℝ), (∀ x, 0 ≤ χ x) ∧ (∀ x, 0 ≤ F.ht x → χ x = 1) ∧
      ∀ x ∉ N, ∀ᶠ y in 𝓝 x, χ y = 0 := by
  obtain ⟨ε, hε, h⟩ : ∃ ε > 0, ∀ x ∉ N, F.ht x ≤ -ε := by
    rcases (Nᶜ).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx ↦ (h0.subset hx).elim⟩
    · obtain ⟨x, hx, hx'⟩ := hN.isClosed_compl.isCompact.exists_isMaxOn h0
        F.continuous_ht.continuousOn
      exact ⟨-F.ht x, neg_pos.2 (not_le.1 fun h ↦ hx (hp x h)), fun y hy ↦ by
        rw [neg_neg]
        exact hx' hy⟩
  have hc := F.continuous_ht
  refine ⟨⟨fun x ↦ max 0 (min 1 (1 + 2 * F.ht x / ε)), by fun_prop⟩, fun x ↦ le_max_left _ _,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · change max 0 (min 1 (1 + 2 * F.ht x / ε)) = 1
    rw [min_eq_left (le_add_of_nonneg_right (by positivity)), max_eq_right zero_le_one]
  · have h₁ : F.ht x < -ε / 2 := by linarith [h x hx]
    refine (hc.continuousAt.eventually_lt continuousAt_const h₁).mono fun y hy ↦ ?_
    change max 0 (min 1 (1 + 2 * F.ht y / ε)) = 0
    refine max_eq_left ((min_le_right _ _).trans ?_)
    have : 2 * F.ht y / ε ≤ -1 := by
      rw [div_le_iff₀ hε]
      linarith
    linarith

/-- Cutting off the operator outside of a neighbourhood of `{p ≥ 0}` does not change the class. -/
theorem toK_eq_toK_cutoff (F : OddFamily X ι) {χ : C(X, ℝ)}
    (h₁ : ∀ x, 0 ≤ F.ht x → χ x = 1) :
    ∃ h, F.toK = (vary (Extra.zero F) χ 0 ⟨F.ht, F.continuous_ht⟩ h).toK := by
  have h' (x) : 0 < (⟨F.ht, F.continuous_ht⟩ : C(X, ℝ)) x ^ 2 + (χ x ^ 2 * F.sq x +
      (0 : C(X, ℝ)) x ^ 2 * (Extra.zero F).sq x) := by
    change 0 < F.ht x ^ 2 + (χ x ^ 2 * F.sq x + 0 ^ 2 * 0)
    rcases le_or_gt 0 (F.ht x) with h | h
    · rw [h₁ x h]
      linarith [F.pos x]
    · linarith [sq_pos_of_neg h, mul_nonneg (_root_.sq_nonneg (χ x)) (F.sq_nonneg x)]
  refine ⟨h', toK_eq_toK_vary _ h' fun t ht₀ ht₁ x ↦ ?_⟩
  change 0 < ((1 - t) * F.ht x + t * F.ht x) ^ 2 +
    ((1 - t + t * χ x) ^ 2 * F.sq x + (t * 0) ^ 2 * 0)
  have e : ((1 - t) * F.ht x + t * F.ht x) ^ 2 + ((1 - t + t * χ x) ^ 2 * F.sq x +
      (t * 0) ^ 2 * 0) = F.ht x ^ 2 + (1 - t + t * χ x) ^ 2 * F.sq x := by ring
  rw [e]
  rcases le_or_gt 0 (F.ht x) with h | h
  · rw [h₁ x h, mul_one, sub_add_cancel, one_pow, one_mul]
    exact F.pos x
  · linarith [sq_pos_of_neg h, mul_nonneg (_root_.sq_nonneg (1 - t + t * χ x)) (F.sq_nonneg x)]

/-- **Excision.** Let two data have the same function `p`, and let there be an isomorphism of the
bundles over an open set `N` that contains `{p ≥ 0}`, given by matrices `a`, `b`, which commutes
with the gradings and the operators. Then the classes are equal. -/
theorem toK_eq_of_isOpen (F : OddFamily X ι) (F' : OddFamily X κ) {N : Set X} (hN : IsOpen N)
    (hp : ∀ x, 0 ≤ F.ht x → x ∈ N) (a : X → Matrix κ ι ℂ) (b : X → Matrix ι κ ℂ)
    (hac : ContinuousOn a N) (hbc : ContinuousOn b N) (hba : ∀ x ∈ N, b x * a x = F.pr x)
    (hab : ∀ x ∈ N, a x * b x = F'.pr x) (hgr : ∀ x ∈ N, a x * F.gr x = F'.gr x * a x)
    (hop : ∀ x ∈ N, a x * F.op x = F'.op x * a x) (hs : ∀ x ∈ N, F'.sq x = F.sq x)
    (hh : ∀ x, F'.ht x = F.ht x) : F.toK = F'.toK := by
  obtain ⟨χ, h₀, h₁, h₂⟩ := F.exists_cutoff hN hp
  obtain ⟨h, e⟩ := F.toK_eq_toK_cutoff h₁
  obtain ⟨h', e'⟩ := F'.toK_eq_toK_cutoff fun x hx ↦ h₁ x (hh x ▸ hx)
  have hz {x : X} (hx : x ∉ N) : χ x = 0 := (h₂ x hx).self_of_nhds
  have hcont {m n : Type} (c : X → Matrix m n ℂ) (hc : ContinuousOn c N) :
      Continuous fun x ↦ χ x • c x := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x ∈ N
    · exact χ.continuous.continuousAt.smul (hc.continuousAt (hN.mem_nhds hx))
    · refine (continuousAt_const (y := 0)).congr ((h₂ x hx).mono fun y hy ↦ ?_)
      change 0 = χ y • c y
      rw [hy, zero_smul]
  have hmul {l m n : Type} [Fintype m] {c : X → Matrix l m ℂ} {c' : X → Matrix m n ℂ}
      (hc : ContinuousOn c N) (hc' : ContinuousOn c' N) : ContinuousOn (fun x ↦ c x * c' x) N :=
    (Continuous.matrix_mul continuous_fst continuous_snd).comp_continuousOn (hc.prodMk hc')
  have hpr {x} (hx : x ∈ N) : a x * F.pr x = F'.pr x * a x := by
    rw [← hba x hx, ← hab x hx, Matrix.mul_assoc]
  have hb {x} (hx : x ∈ N) {c : Matrix ι ι ℂ} {c' : Matrix κ κ ℂ} (h : a x * c = c' * a x)
      (hc : F.pr x * c = c) (hc' : c * F.pr x = c) (hc₁ : F'.pr x * c' = c')
      (hc₂ : c' * F'.pr x = c') : c * (F.pr x * b x * F'.pr x) = F.pr x * b x * F'.pr x * c' := by
    have h3 : c * b x = b x * c' := by
      calc c * b x = b x * a x * c * b x := by rw [hba x hx, hc]
        _ = b x * (c' * (a x * b x)) := by
          rw [Matrix.mul_assoc (b x), h]
          simp only [Matrix.mul_assoc]
        _ = b x * c' := by rw [hab x hx, hc₂]
    calc c * (F.pr x * b x * F'.pr x) = c * b x * F'.pr x := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc']
      _ = c * b x := by rw [h3, Matrix.mul_assoc, hc₂]
      _ = F.pr x * (c * b x) := by rw [← Matrix.mul_assoc, hc]
      _ = _ := by rw [h3, Matrix.mul_assoc (F.pr x * b x), hc₁, Matrix.mul_assoc]
  rw [e, e']
  refine toK_eq_of_intertwine _ _
    ⟨fun x ↦ χ x • (F'.pr x * a x * F.pr x), hcont _ (hmul (hmul F'.continuous_pr.continuousOn hac)
      F.continuous_pr.continuousOn)⟩
    ⟨fun x ↦ χ x • (F.pr x * b x * F'.pr x), hcont _ (hmul (hmul F.continuous_pr.continuousOn hbc)
      F'.continuous_pr.continuousOn)⟩ (χ ^ 2) (fun x ↦ _root_.sq_nonneg _)
    (fun x hx _ ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) hh
  · change 0 < χ x ^ 2
    rw [h₁ x hx]
    norm_num
  · change (χ x • (F.pr x * b x * F'.pr x)) * (χ x • (F'.pr x * a x * F.pr x)) = χ x ^ 2 • F.pr x
    by_cases hx : x ∈ N
    · have h4 : F.pr x * b x * F'.pr x * (F'.pr x * a x * F.pr x) = F.pr x := by
        rw [← hpr hx, Matrix.mul_assoc (a x), F.pr_mul_pr, hpr hx, Matrix.mul_assoc,
          ← Matrix.mul_assoc (F'.pr x), F'.pr_mul_pr, ← hpr hx, Matrix.mul_assoc,
          ← Matrix.mul_assoc (b x), hba x hx, F.pr_mul_pr, F.pr_mul_pr]
      rw [Matrix.smul_mul, Matrix.mul_smul, h4, smul_smul, pow_two]
    · rw [hz hx, zero_smul, Matrix.zero_mul, zero_pow two_ne_zero, zero_smul]
  · change (χ x • (F'.pr x * a x * F.pr x)) * (χ x • (F.pr x * b x * F'.pr x)) = χ x ^ 2 • F'.pr x
    by_cases hx : x ∈ N
    · have h4 : F'.pr x * a x * F.pr x * (F.pr x * b x * F'.pr x) = F'.pr x := by
        have h5 : a x * F.pr x * b x = F'.pr x := by
          rw [hpr hx, Matrix.mul_assoc, hab x hx, F'.pr_mul_pr]
        calc _ = F'.pr x * (a x * (F.pr x * F.pr x) * b x) * F'.pr x := by
              simp only [Matrix.mul_assoc]
          _ = F'.pr x := by rw [F.pr_mul_pr, h5, F'.pr_mul_pr, F'.pr_mul_pr]
      rw [Matrix.smul_mul, Matrix.mul_smul, h4, smul_smul, pow_two]
    · rw [hz hx, zero_smul, Matrix.zero_mul, zero_pow two_ne_zero, zero_smul]
  · change (χ x • (F'.pr x * a x * F.pr x)) * F.pr x = χ x • (F'.pr x * a x * F.pr x)
    rw [Matrix.smul_mul, Matrix.mul_assoc _ (F.pr x), F.pr_mul_pr]
  · change F'.pr x * (χ x • (F'.pr x * a x * F.pr x)) = χ x • (F'.pr x * a x * F.pr x)
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F'.pr_mul_pr]
  · change F.pr x * (χ x • (F.pr x * b x * F'.pr x)) = χ x • (F.pr x * b x * F'.pr x)
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.pr_mul_pr]
  · change (χ x • (F.pr x * b x * F'.pr x)) * F'.pr x = χ x • (F.pr x * b x * F'.pr x)
    rw [Matrix.smul_mul, Matrix.mul_assoc _ (F'.pr x), F'.pr_mul_pr]
  · change (χ x • (F'.pr x * a x * F.pr x)) * F.gr x = F'.gr x * (χ x • (F'.pr x * a x * F.pr x))
    by_cases hx : x ∈ N
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ (F.pr x), F.pr_mul_gr,
        Matrix.mul_assoc, hgr x hx, ← Matrix.mul_assoc, F'.pr_mul_gr, Matrix.mul_assoc (F'.pr x),
        hpr hx, ← Matrix.mul_assoc (F'.pr x), F'.pr_mul_pr, ← Matrix.mul_assoc, F'.gr_mul_pr]
    · rw [hz hx, zero_smul, Matrix.zero_mul, Matrix.mul_zero]
  · change F.gr x * (χ x • (F.pr x * b x * F'.pr x)) = χ x • (F.pr x * b x * F'.pr x) * F'.gr x
    by_cases hx : x ∈ N
    · rw [Matrix.smul_mul, Matrix.mul_smul, hb hx (hgr x hx) (F.pr_mul_gr x) (F.gr_mul_pr x)
        (F'.pr_mul_gr x) (F'.gr_mul_pr x)]
    · rw [hz hx, zero_smul, Matrix.zero_mul, Matrix.mul_zero]
  · change (χ x • (F'.pr x * a x * F.pr x)) * (χ x • F.op x + (0 : ℝ) • 0) =
      (χ x • F'.op x + (0 : ℝ) • 0) * (χ x • (F'.pr x * a x * F.pr x))
    rw [zero_smul, zero_smul, add_zero, add_zero]
    by_cases hx : x ∈ N
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc _ (F.pr x), F.pr_mul_op, Matrix.mul_assoc, hop x hx, ← Matrix.mul_assoc,
        F'.pr_mul_op, Matrix.mul_assoc (F'.pr x), hpr hx, ← Matrix.mul_assoc (F'.pr x),
        F'.pr_mul_pr, ← Matrix.mul_assoc, F'.op_mul_pr]
    · simp only [hz hx, zero_smul, Matrix.mul_zero]
  · change (χ x • F.op x + (0 : ℝ) • 0) * (χ x • (F.pr x * b x * F'.pr x)) =
      χ x • (F.pr x * b x * F'.pr x) * (χ x • F'.op x + (0 : ℝ) • 0)
    rw [zero_smul, zero_smul, add_zero, add_zero]
    by_cases hx : x ∈ N
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        hb hx (hop x hx) (F.pr_mul_op x) (F.op_mul_pr x) (F'.pr_mul_op x) (F'.op_mul_pr x)]
    · simp only [hz hx, zero_smul, Matrix.mul_zero]
  · change χ x ^ 2 * F'.sq x + 0 ^ 2 * 0 = χ x ^ 2 * F.sq x + 0 ^ 2 * 0
    by_cases hx : x ∈ N
    · rw [hs x hx]
    · rw [hz hx, zero_pow two_ne_zero, zero_mul, zero_mul, zero_mul]

end OddFamily

end TopComb
