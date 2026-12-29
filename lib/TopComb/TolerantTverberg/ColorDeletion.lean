module

public import TopComb.TolerantTverberg.LargeTolerance
public import TopComb.TolerantTverberg.ToleranceBound

/-!
# Colorful partitions with large tolerance

The vertex set is `κ × Fin r`, with a color class `{a} × Fin r` of `r` vertices for each of the `N`
colors `a ∈ κ`. A rainbow partition is given by a permutation `σ a` for every color: the vertex
`(a, j)` lies in the part with the number `σ a j`. The versions `*_colorClasses` are the same
statements for any vertex set `V` with a map `V → κ` whose fibers have `r` elements.

**Proposition D.1** (each with an asymptotic form):

* `TopComb.TolerantTverberg.exists_perm_colorPoint_eq_of_lt`: deletion of color classes, with equal
  barycentric coefficients, for a prime power `r`;
* `TopComb.TolerantTverberg.exists_perm_forall_class_deletion_of_lt`: deletion of color classes;
* `TopComb.TolerantTverberg.exists_perm_isTolerant_of_lt`: deletion of vertices.

The number `p_r` in (D.2) is `fixProb r`. That it is the probability that a random permutation has a
fixed point is `fixProb_eq`. `TopComb.TolerantTverberg.add_one_le_card_colors`: tolerance `t` for
the deletion of vertices needs at least `t + 1` color classes.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {κ : Type*} [Fintype κ] {r d q t N : ℕ}

/-! ### Deletion of color classes or vertices -/

/-- The avoidance net for the bad labelings of the vertices of `N` color classes, with the constant
that is needed for permutations. -/
theorem exists_net_colorClasses (hr : 2 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q)
    (hκ : Fintype.card κ = N) (hN : (q - 1) * (d + 1) + 1 ≤ r * N)
    {f : (κ × Fin r → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex (κ × Fin r))) :
    Nonempty κ ∧ 0 ≤ √(N * r * ((q - 1) * (d + 1))) *
        Real.log (Real.exp 1 * r * N / ((q - 1) * (d + 1))) ∧
      ∃ F : Finset (κ × Fin r → Fin r), IsAvoidanceNet F (badLabelings r f) ∧
        Real.log (2 * #F) ≤ 2 * (√(N * r * ((q - 1) * (d + 1))) *
          Real.log (Real.exp 1 * r * N / ((q - 1) * (d + 1)))) ^ 2 / Fintype.card κ := by
  have hv : 1 ≤ (q - 1) * (d + 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) (Nat.succ_pos d)
  have hN0 : 0 < N := by
    by_contra! h0
    rw [Nat.le_zero.1 h0, mul_zero] at hN
    omega
  obtain ⟨F, hF, hc⟩ := exists_isAvoidanceNet_log_le hr (Fintype.card_fin r) (n := r * N)
    (by rw [Fintype.card_prod, hκ, Fintype.card_fin, mul_comm]) hv (by omega) (badLabelings r f)
    fun W hW => not_fullyShatters_badLabelings (by omega) hq hrq hf hW
  rw [← cast_sub_one_mul hq.one_lt.le]
  set v := (q - 1) * (d + 1) with hv'
  have hL : Real.exp 1 * ((r * N : ℕ) : ℝ) / v = Real.exp 1 * r * N / v := by
    push_cast
    ring
  rw [hL] at hc
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  refine ⟨Fintype.card_pos_iff.1 (hκ ▸ hN0), mul_nonneg (Real.sqrt_nonneg _) ?_, F, hF,
    hc.trans (le_of_eq ?_)⟩
  · rw [← hL]
    exact zero_le_one.trans (one_le_log_exp_mul_div hv0 (by exact_mod_cast (by omega)))
  · rw [mul_pow, Real.sq_sqrt (by positivity), hκ]
    field_simp

/-- **Proposition D.1 of arXiv:2612.30206, (D.2).** Let `r ≥ 2` and `d ≥ 1`, let `q ≥ r` be a prime
power, `v = (q - 1) (d + 1)`, and let `f` be a continuous map to `ℝ^d` from the simplex on `N` color
classes of `r` vertices, where `r N ≥ v + 1`. If `t < p_r N - √(N r v) log (e r N / v)`, then there
is a rainbow partition such that the images of the faces spanned by its parts have a common point
after the deletion of any `t` color classes. The hypothesis `d ≥ 1` is not needed. -/
theorem exists_perm_forall_class_deletion_of_lt (hr : 2 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q)
    (hκ : Fintype.card κ = N) (hN : (q - 1) * (d + 1) + 1 ≤ r * N)
    (ht : (t : ℝ) < fixProb r * N - √(N * r * ((q - 1) * (d + 1))) *
      Real.log (Real.exp 1 * r * N / ((q - 1) * (d + 1))))
    (f : (κ × Fin r → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex (κ × Fin r))) :
    ∃ σ : κ → Equiv.Perm (Fin r), ∀ I : Finset κ, #I ≤ t →
      (⋂ i, f '' face {x | σ x.1 x.2 = i ∧ x.1 ∉ I}).Nonempty := by
  classical
  obtain ⟨hne, ha, F, hF, hc⟩ := exists_net_colorClasses hr hq hrq hκ hN hf
  obtain ⟨σ, hσ⟩ := exists_perm_forall_le_card F ha hc
  refine ⟨σ, fun I hI => ?_⟩
  by_contra hempty
  have hmem : deleteLabels (fun x : κ × Fin r => σ x.1 x.2) (I ×ˢ univ) ∈ badLabelings r f := by
    simp only [badLabelings, Set.mem_ofPred_eq, deleteLabels_eq_some, mem_product, mem_univ,
      and_true]
    exact Set.not_nonempty_iff_eq_empty.1 hempty
  obtain ⟨g, hg, hgσ⟩ := hF _ hmem
  have h1 := hσ g hg
  have h2 : (#{u | ∃ x, σ u x = g (u, x)} : ℝ) ≤ t := by
    refine Nat.cast_le.2 (le_trans (card_le_card fun u hu => ?_) hI)
    obtain ⟨x, hx⟩ := (mem_filter.1 hu).2
    exact (mem_product.1 (mem_of_avoids hgσ (u := (u, x)) hx)).1
  rw [hκ] at h1
  linarith

/-- **Proposition D.1 of arXiv:2612.30206, (D.3).** Under the hypotheses for (D.2), if
`t < N - r √(N r v) log (e r N / v)`, then there is a rainbow partition with tolerance `t` for the
deletion of vertices. -/
theorem exists_perm_isTolerant_of_lt (hr : 2 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q)
    (hκ : Fintype.card κ = N) (hN : (q - 1) * (d + 1) + 1 ≤ r * N)
    (ht : (t : ℝ) < N - r * √(N * r * ((q - 1) * (d + 1))) *
      Real.log (Real.exp 1 * r * N / ((q - 1) * (d + 1))))
    (f : (κ × Fin r → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex (κ × Fin r))) :
    ∃ σ : κ → Equiv.Perm (Fin r), IsTolerant f (fun x => σ x.1 x.2) t := by
  obtain ⟨hne, ha, F, hF, hc⟩ := exists_net_colorClasses hr hq hrq hκ hN hf
  obtain ⟨σ, hσ⟩ := exists_perm_forall_le_sum_card (by omega) F ha hc
  refine ⟨σ, isTolerant_iff_deleteLabels.2 fun Y hY hmem => ?_⟩
  obtain ⟨g, hg, hgσ⟩ := hF _ hmem
  have h1 := hσ g hg
  have h2 : (#{x : κ × Fin r | σ x.1 x.2 = g x} : ℝ) ≤ t :=
    Nat.cast_le.2 (le_trans (card_le_card fun x hx => mem_of_avoids hgσ (mem_filter.1 hx).2) hY)
  rw [hκ, ← mul_assoc] at h1
  linarith

/-! ### Equal barycentric coefficients -/

omit [Fintype κ] in
/-- The point `∑ₐ wₐ v_{a,i}` depends only on the permutations for the colors with `wₐ ≠ 0`. -/
theorem colorPoint_congr {σ τ : κ → Equiv.Perm (Fin r)} {w : κ → ℝ}
    (h : ∀ a, w a ≠ 0 → σ a = τ a) (i : Fin r) : colorPoint σ w i = colorPoint τ w i := by
  funext x
  by_cases hx : w x.1 = 0
  · simp [colorPoint, hx]
  · rw [colorPoint, colorPoint, h _ hx]

/-- The permutation of the `r` labels that is given by multiplication by an element of a group with
`r` elements. -/
def shiftPerm {G : Type*} [Group G] (e : G ≃ Fin r) (g : G) : Equiv.Perm (Fin r) :=
  (e.symm.trans (Equiv.mulLeft g)).trans e

/-- **The topological input for Proposition D.1 of arXiv:2612.30206, (D.1).** For every set `W` of
`(r - 1) d + 1` colors there are shifts of the labels and coefficients that vanish outside of `W`
such that the points of the `r` parts with these coefficients have the same image. This is
`exists_facet_meets_diagonal` without deletions, that is, (2.1). -/
theorem exists_shift {p : ℕ} (hp : p.Prime) {G : Type*} [CommGroup G] [Fintype G] [Nontrivial G]
    (hG : ∀ g : G, g ^ p = 1) (e : G ≃ Fin r) {W : Finset κ} (hW : #W = (r - 1) * d + 1)
    {f : (κ × Fin r → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex (κ × Fin r))) :
    ∃ s : κ → G, ∃ w ∈ simplex κ, (∀ a ∉ W, w a = 0) ∧
      ∀ i j, f (colorPoint (fun a => shiftPerm e (s a)) w i) =
        f (colorPoint (fun a => shiftPerm e (s a)) w j) := by
  classical
  have hcard : Fintype.card G = r := by simpa using Fintype.card_congr e
  -- the point with label `h` of a point of the join over the colors in `W`
  let P : (W × G → ℝ) → G → κ × Fin r → ℝ := fun x h y =>
    if ha : y.1 ∈ W then x (⟨y.1, ha⟩, h * (e.symm y.2)⁻¹) else 0
  have hPc : ∀ h, Continuous fun x => P x h := fun h => continuous_pi fun y => by
    by_cases ha : y.1 ∈ W
    · simp only [P, ha, ↓reduceDIte]
      exact continuous_apply _
    · simp only [P, ha, ↓reduceDIte]
      exact continuous_const
  have hPs : ∀ h, ∀ x ∈ simplex (W × G), P x h ∈ simplex (κ × Fin r) := by
    refine fun h x hx => ⟨fun y => ?_, ?_⟩
    · by_cases ha : y.1 ∈ W
      · simpa only [P, ha, ↓reduceDIte] using hx.1 _
      · simp only [P, ha, ↓reduceDIte, le_refl]
    · rw [← hx.2, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← sum_subset (subset_univ W) fun a _ ha => sum_eq_zero fun j _ => dite_eq_right ha,
        ← sum_coe_sort W]
      refine sum_congr rfl fun a _ => ?_
      rw [← (((Equiv.inv G).trans (Equiv.mulLeft h)).sum_comp fun g => x (a, g)), ← e.sum_comp]
      refine sum_congr rfl fun g _ => ?_
      refine (dite_eq_left a.2).trans ?_
      simp
  obtain ⟨s, hs⟩ := exists_facet_meets_diagonal hp hG (U := W) (b := d) (t := 0) (by simp)
    (by rw [Fintype.card_coe, hW, hcard, zero_add, one_mul]) (fun x h => f (P x h))
    (continuousOn_pi.2 fun h => hf.comp (hPc h).continuousOn fun x hx => hPs h x hx.1)
    fun g x _ a => by
      refine congrArg f (funext fun y => ?_)
      by_cases ha : y.1 ∈ W
      · simp only [P, ha, ↓reduceDIte, mul_assoc]
      · simp only [P, ha, ↓reduceDIte]
  obtain ⟨x, hx, hxs, hxL⟩ := hs ∅ (by simp)
  refine ⟨fun a => if ha : a ∈ W then s ⟨a, ha⟩ else 1,
    fun a => if ha : a ∈ W then x (⟨a, ha⟩, s ⟨a, ha⟩) else 0, ⟨fun a => ?_, ?_⟩,
    fun a ha => dite_eq_right ha, fun i j => ?_⟩
  · by_cases ha : a ∈ W
    · simpa only [ha, ↓reduceDIte] using hx.1.1 _
    · simp only [ha, ↓reduceDIte, le_refl]
  · rw [← hx.1.2, Fintype.sum_prod_type,
      ← sum_subset (subset_univ W) fun a _ ha => dite_eq_right ha, ← sum_coe_sort W]
    refine sum_congr rfl fun a _ => ?_
    refine (dite_eq_left a.2).trans
      (sum_eq_single_of_mem (f := fun g => x (a, g)) (s a) (mem_univ _) fun g _ hg => ?_).symm
    by_contra hne
    exact hg (hxs a g hne).2
  · have key : ∀ i, colorPoint (fun a => shiftPerm e (if ha : a ∈ W then s ⟨a, ha⟩ else 1))
        (fun a => if ha : a ∈ W then x (⟨a, ha⟩, s ⟨a, ha⟩) else 0) i = P x (e.symm i) := by
      intro i
      funext y
      by_cases ha : y.1 ∈ W
      · simp only [colorPoint, P, ha, ↓reduceDIte, shiftPerm, Equiv.trans_apply,
          Equiv.coe_mulLeft]
        split_ifs with hi
        · rw [← hi, e.symm_apply_apply, mul_inv_cancel_right]
        · by_contra hne
          refine hi ?_
          rw [← (hxs _ _ (Ne.symm hne)).2, inv_mul_cancel_right, e.apply_symm_apply]
      · simp only [colorPoint, P, ha, ↓reduceDIte, ite_self]
    rw [key, key]
    exact hxL _ _

/-- **Proposition D.1 of arXiv:2612.30206, (D.1).** Let `r` be a prime power, `d ≥ 1`,
`m = (r - 1) d`, and let `f` be a continuous map to `ℝ^d` from the simplex on `N ≥ m + 1` color
classes of `r` vertices. If `t < N / r - 2 √(N m) log (e N / m)`, then there is a rainbow partition
such that after the deletion of any `t` color classes there are points of the faces spanned by the
`r` parts with the same image and with equal barycentric coefficients: the vertices of the color `a`
have the coefficient `w a` in all of them. -/
theorem exists_perm_colorPoint_eq_of_lt (hr : IsPrimePow r) (hd : 1 ≤ d) (hκ : Fintype.card κ = N)
    (hN : (r - 1) * d + 1 ≤ N)
    (ht : (t : ℝ) < N / r - 2 * √(N * ((r - 1) * d)) *
      Real.log (Real.exp 1 * N / ((r - 1) * d)))
    (f : (κ × Fin r → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex (κ × Fin r))) :
    ∃ σ : κ → Equiv.Perm (Fin r), ∀ I : Finset κ, #I ≤ t →
      ∃ w ∈ simplex κ, (∀ a ∈ I, w a = 0) ∧
        ∀ i j, f (colorPoint σ w i) = f (colorPoint σ w j) := by
  classical
  obtain ⟨p, hp, G, _, _, _, hG, hcard⟩ := exists_commGroup_card_eq hr
  let e : G ≃ Fin r := Fintype.equivFinOfCardEq hcard
  have hr1 : 1 ≤ r := hr.one_lt.le
  have hm : ((((r - 1) * d : ℕ)) : ℝ) = ((r : ℝ) - 1) * d := by
    push_cast [Nat.cast_sub hr1]
    ring
  -- the bad partial assignments of shifts
  let H : Set (κ → Option G) := {h | ¬ ∃ w ∈ simplex κ, (∀ a, h a = none → w a = 0) ∧
    ∀ i j, f (colorPoint (fun a => shiftPerm e ((h a).getD 1)) w i) =
      f (colorPoint (fun a => shiftPerm e ((h a).getD 1)) w j)}
  have hH : ∀ W : Finset κ, #W = (r - 1) * d + 1 → ¬ FullyShatters H W := by
    intro W hW hsh
    obtain ⟨s, w, hw, hw0, hwf⟩ := exists_shift hp hG e hW hf
    obtain ⟨h, hh, hhs⟩ := hsh fun a => s a
    refine hh ⟨w, hw, fun a ha => hw0 a fun haW => ?_, ?_⟩
    · have := hhs ⟨a, haW⟩
      rw [ha] at this
      exact Option.some_ne_none _ this.symm
    · have h1 : ∀ i, colorPoint (fun a => shiftPerm e ((h a).getD 1)) w i =
          colorPoint (fun a => shiftPerm e (s a)) w i :=
        colorPoint_congr fun a ha => by
          have haW : a ∈ W := by
            by_contra haW
            exact ha (hw0 a haW)
          have := hhs ⟨a, haW⟩
          simp only at this
          rw [this, Option.getD_some]
      intro i j
      rw [h1, h1]
      exact hwf i j
  obtain ⟨χ, hχ⟩ := exists_forall_deleteLabels_notMem hr.one_lt hcard hκ
    (Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) hd) (by omega) H hH (t := t)
    (by rwa [hm])
  refine ⟨fun a => shiftPerm e (χ a), fun I hI => ?_⟩
  obtain ⟨w, hw, hw0, hwf⟩ := not_not.1 (hχ I hI)
  have hwI : ∀ a ∈ I, w a = 0 := fun a ha => hw0 a (by simp [deleteLabels, ha])
  refine ⟨w, hw, hwI, ?_⟩
  have h1 : ∀ i, colorPoint (fun a => shiftPerm e (χ a)) w i =
      colorPoint (fun a => shiftPerm e ((deleteLabels χ I a).getD 1)) w i :=
    colorPoint_congr fun a ha => by
      have : a ∉ I := fun haI => ha (hwI a haI)
      simp [deleteLabels, this]
  intro i j
  rw [h1, h1]
  exact hwf i j

/-! ### The asymptotic forms -/

/-- The bounds (D.2) and (D.3) in the form of `exists_forall_lt_of_le`. -/
theorem sqrt_mul_log_eq {r v n : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    √(n * r * v) * Real.log (Real.exp 1 * r * n / v) =
      √(r * v) * √n * Real.log (Real.exp 1 * n / (v / r)) := by
  rw [show n * r * v = (r * v) * n by ring, Real.sqrt_mul (mul_nonneg hr hv), div_div_eq_mul_div]
  congr 3
  ring

/-- **Proposition D.1 of arXiv:2612.30206, (D.1), asymptotic form.** Let `r` be a prime power and
`d ≥ 1`. For a constant `C` and all `t ≥ 0`, every number of at least `r t + C √(t + 1) log (t + 2)`
color classes suffices for the conclusion of (D.1). -/
theorem exists_forall_exists_perm_colorPoint_eq (hr : IsPrimePow r) (hd : 1 ≤ d) :
    ∃ C : ℝ, ∀ (t : ℕ) (κ : Type*) [Fintype κ],
      r * t + C * (√(t + 1) * Real.log (t + 2)) ≤ Fintype.card κ →
      ∀ f : (κ × Fin r → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (κ × Fin r)) →
        ∃ σ : κ → Equiv.Perm (Fin r), ∀ I : Finset κ, #I ≤ t →
          ∃ w ∈ simplex κ, (∀ a ∈ I, w a = 0) ∧
            ∀ i j, f (colorPoint σ w i) = f (colorPoint σ w j) := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < ((r : ℝ) - 1) * d := mul_pos (by linarith) hd0
  obtain ⟨C, -, h⟩ := exists_forall_lt_of_le (α := 1 / r) (β := 2 * √(((r : ℝ) - 1) * d))
    (by positivity) (by positivity) hm (((r - 1) * d + 1 : ℕ) : ℝ)
  refine ⟨C, fun t κ _ hκ f hf => ?_⟩
  obtain ⟨h2, h3⟩ := h t (Fintype.card κ) (by
    rwa [div_div_eq_mul_div, div_one, mul_comm (t : ℝ)])
  refine exists_perm_colorPoint_eq_of_lt hr hd rfl (by exact_mod_cast h2)
    (h3.trans_le (le_of_eq ?_)) f hf
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- **Proposition D.1 of arXiv:2612.30206, (D.2), asymptotic form.** Let `r ≥ 2`. For a constant `C`
and all `t ≥ 0`, every number of at least `t / p_r + C √(t + 1) log (t + 2)` color classes suffices
for the conclusion of (D.2). -/
theorem exists_forall_exists_perm_class_deletion (hr : 2 ≤ r) (d : ℕ) :
    ∃ C : ℝ, ∀ (t : ℕ) (κ : Type*) [Fintype κ],
      t / fixProb r + C * (√(t + 1) * Real.log (t + 2)) ≤ Fintype.card κ →
      ∀ f : (κ × Fin r → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (κ × Fin r)) →
        ∃ σ : κ → Equiv.Perm (Fin r), ∀ I : Finset κ, #I ≤ t →
          (⋂ i, f '' face {x | σ x.1 x.2 = i ∧ x.1 ∉ I}).Nonempty := by
  obtain ⟨q, hq, hrq⟩ := exists_isPrimePow_ge r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hv0 : 0 < ((q : ℝ) - 1) * (d + 1) := mul_pos (by linarith) (by positivity)
  obtain ⟨C, -, h⟩ := exists_forall_lt_of_le (fixProb_pos (r := r) (by omega))
    (β := √(r * (((q : ℝ) - 1) * (d + 1)))) (by positivity) (div_pos hv0 hr0)
    (((q - 1) * (d + 1) + 1 : ℕ) : ℝ)
  refine ⟨C, fun t κ _ hκ f hf => ?_⟩
  obtain ⟨h2, h3⟩ := h t (Fintype.card κ) hκ
  refine exists_perm_forall_class_deletion_of_lt hr hq hrq rfl ((Nat.cast_le.1 h2).trans
    (Nat.le_mul_of_pos_left _ (by omega))) ?_ f hf
  rwa [sqrt_mul_log_eq hr0.le hv0.le]

/-- **Proposition D.1 of arXiv:2612.30206, (D.3), asymptotic form.** Let `r ≥ 2`. For a constant `C`
and all `t ≥ 0`, every number of at least `t + C √(t + 1) log (t + 2)` color classes suffices for
the conclusion of (D.3). -/
theorem exists_forall_exists_perm_isTolerant (hr : 2 ≤ r) (d : ℕ) :
    ∃ C : ℝ, ∀ (t : ℕ) (κ : Type*) [Fintype κ],
      t + C * (√(t + 1) * Real.log (t + 2)) ≤ Fintype.card κ →
      ∀ f : (κ × Fin r → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (κ × Fin r)) →
        ∃ σ : κ → Equiv.Perm (Fin r), IsTolerant f (fun x => σ x.1 x.2) t := by
  obtain ⟨q, hq, hrq⟩ := exists_isPrimePow_ge r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hv0 : 0 < ((q : ℝ) - 1) * (d + 1) := mul_pos (by linarith) (by positivity)
  obtain ⟨C, -, h⟩ := exists_forall_lt_of_le one_pos
    (β := r * √(r * (((q : ℝ) - 1) * (d + 1)))) (by positivity) (div_pos hv0 hr0)
    (((q - 1) * (d + 1) + 1 : ℕ) : ℝ)
  refine ⟨C, fun t κ _ hκ f hf => ?_⟩
  obtain ⟨h2, h3⟩ := h t (Fintype.card κ) (by rwa [div_one])
  refine exists_perm_isTolerant_of_lt hr hq hrq rfl ((Nat.cast_le.1 h2).trans
    (Nat.le_mul_of_pos_left _ (by omega))) ?_ f hf
  rw [mul_assoc (r : ℝ), sqrt_mul_log_eq hr0.le hv0.le, ← mul_assoc, ← mul_assoc]
  rwa [one_mul] at h3

/-- **Proposition D.1 of arXiv:2612.30206, (D.3), the number of vertices:** color classes with
together at most `r t + C √(t + 1) log (t + 2)` vertices suffice for tolerance `t` with a rainbow
partition. -/
theorem exists_forall_exists_perm_isTolerant_vertices (hr : 2 ≤ r) (d : ℕ) :
    ∃ C : ℝ, ∀ t : ℕ, ∃ N : ℕ,
      ((r * N : ℕ) : ℝ) ≤ r * t + C * (√(t + 1) * Real.log (t + 2)) ∧
      ∀ f : (Fin N × Fin r → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (Fin N × Fin r)) →
        ∃ σ : Fin N → Equiv.Perm (Fin r), IsTolerant f (fun x => σ x.1 x.2) t := by
  obtain ⟨C, hC⟩ := exists_forall_exists_perm_isTolerant hr d
  refine ⟨r * (|C| + 2), fun t => ?_⟩
  set x := √((t : ℝ) + 1) * Real.log (t + 2) with hx
  have hx1 : 1 / 2 ≤ x := half_le_sqrt_mul_log t
  have h0 : 0 ≤ (t : ℝ) + |C| * x := by positivity
  refine ⟨⌈(t : ℝ) + |C| * x⌉₊, ?_, fun f hf => hC t (Fin _) ?_ f hf⟩
  · have h1 := Nat.ceil_lt_add_one h0
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1.le hr0, mul_nonneg hr0 (sub_nonneg.2 hx1)]
  · rw [Fintype.card_fin]
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ x)
    exact le_trans (by linarith) (Nat.le_ceil _)

/-- **The lower bound for the number of color classes:** a rainbow partition with tolerance `t`
needs at least `t + 1` color classes, hence `r (t + 1)` vertices, since every part contains at least
`t + 1` vertices. So the leading coefficient in (D.3) is optimal. -/
theorem add_one_le_card_colors {E : Type*} (hr : 0 < r) {f : (κ × Fin r → ℝ) → E}
    {σ : κ → Equiv.Perm (Fin r)} (h : IsTolerant f (fun x => σ x.1 x.2) t) :
    t + 1 ≤ Fintype.card κ := by
  have h1 := h.mul_le_card
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm r] at h1
  exact Nat.le_of_mul_le_mul_right h1 hr

/-! ### Any vertex set with color classes -/

section ColorClasses

variable {V : Type*} [Fintype V] [DecidableEq κ]

omit [Fintype κ] in
/-- A vertex set that is partitioned into color classes of `r` vertices is a product. -/
theorem exists_equiv_prod (col : V → κ) (hcol : ∀ a, #{v | col v = a} = r) :
    ∃ E : V ≃ κ × Fin r, ∀ v, (E v).1 = col v := by
  let q : ∀ a, {v // col v = a} ≃ Fin r := fun a =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hcol])
  exact ⟨((Equiv.sigmaFiberEquiv col).symm.trans (Equiv.sigmaCongrRight q)).trans
    (Equiv.sigmaEquivProd κ (Fin r)), fun v => rfl⟩

omit [Fintype V] [DecidableEq κ] [Fintype κ] in
/-- A family of permutations gives a rainbow partition: every part contains exactly one vertex of
every color. -/
theorem existsUnique_of_perm {col : V → κ} {E : V ≃ κ × Fin r} (hE : ∀ v, (E v).1 = col v)
    (σ : κ → Equiv.Perm (Fin r)) (i : Fin r) (a : κ) :
    ∃! v, col v = a ∧ σ (E v).1 (E v).2 = i := by
  refine ⟨E.symm (a, (σ a).symm i), ⟨?_, ?_⟩, ?_⟩
  · rw [← hE, E.apply_symm_apply]
  · simp
  · rintro v ⟨rfl, rfl⟩
    rw [Equiv.eq_symm_apply, ← hE, Equiv.symm_apply_apply]

/-- **Proposition D.1 of arXiv:2612.30206, (D.1)** for a vertex set `V` that is partitioned into `N`
color classes of `r` vertices by a map `col : V → κ`. The parts of the rainbow partition are the
sets `{v | c v = i}`. -/
theorem exists_rainbow_equal_coefficients_of_lt (hr : IsPrimePow r) (hd : 1 ≤ d)
    (hκ : Fintype.card κ = N)
    (hN : (r - 1) * d + 1 ≤ N)
    (ht : (t : ℝ) < N / r - 2 * √(N * ((r - 1) * d)) *
      Real.log (Real.exp 1 * N / ((r - 1) * d)))
    (col : V → κ) (hcol : ∀ a, #{v | col v = a} = r)
    (f : (V → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, (∀ i a, ∃! v, col v = a ∧ c v = i) ∧ ∀ I : Finset κ, #I ≤ t →
      ∃ w ∈ simplex κ, (∀ a ∈ I, w a = 0) ∧ ∀ i j,
        f (fun v => if c v = i then w (col v) else 0) =
          f (fun v => if c v = j then w (col v) else 0) := by
  obtain ⟨E, hE⟩ := exists_equiv_prod col hcol
  obtain ⟨σ, hσ⟩ := exists_perm_colorPoint_eq_of_lt hr hd hκ hN ht _
    (ContinuousOn.comp_extend E.symm.toEmbedding hf)
  refine ⟨fun v => σ (E v).1 (E v).2, existsUnique_of_perm hE σ, fun I hI => ?_⟩
  obtain ⟨w, hw, hwI, h⟩ := hσ I hI
  refine ⟨w, hw, hwI, fun i j => ?_⟩
  have := h i j
  simp only [extend_equiv, Equiv.symm_symm] at this
  simpa only [colorPoint, Function.comp_def, hE] using this

/-- **Proposition D.1 of arXiv:2612.30206, (D.2)** for a vertex set `V` that is partitioned into `N`
color classes of `r` vertices by a map `col : V → κ`. -/
theorem exists_rainbow_forall_class_deletion_of_lt (hr : 2 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q)
    (hκ : Fintype.card κ = N) (hN : (q - 1) * (d + 1) + 1 ≤ r * N)
    (ht : (t : ℝ) < fixProb r * N - √(N * r * ((q - 1) * (d + 1))) *
      Real.log (Real.exp 1 * r * N / ((q - 1) * (d + 1))))
    (col : V → κ) (hcol : ∀ a, #{v | col v = a} = r)
    (f : (V → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, (∀ i a, ∃! v, col v = a ∧ c v = i) ∧ ∀ I : Finset κ, #I ≤ t →
      (⋂ i, f '' face {v | c v = i ∧ col v ∉ I}).Nonempty := by
  obtain ⟨E, hE⟩ := exists_equiv_prod col hcol
  obtain ⟨σ, hσ⟩ := exists_perm_forall_class_deletion_of_lt hr hq hrq hκ hN ht _
    (ContinuousOn.comp_extend E.symm.toEmbedding hf)
  refine ⟨fun v => σ (E v).1 (E v).2, existsUnique_of_perm hE σ, fun I hI => ?_⟩
  obtain ⟨y, hy⟩ := hσ I hI
  refine ⟨y, Set.mem_iInter.2 fun i => ?_⟩
  have := Set.mem_iInter.1 hy i
  rw [image_comp_extend_face] at this
  refine Set.image_mono (face_mono ?_) this
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨by simpa using hx, by simpa [← hE] using hx'⟩

/-- **Proposition D.1 of arXiv:2612.30206, (D.3)** for a vertex set `V` that is partitioned into `N`
color classes of `r` vertices by a map `col : V → κ`. -/
theorem exists_rainbow_isTolerant_of_lt (hr : 2 ≤ r) (hq : IsPrimePow q) (hrq : r ≤ q)
    (hκ : Fintype.card κ = N) (hN : (q - 1) * (d + 1) + 1 ≤ r * N)
    (ht : (t : ℝ) < N - r * √(N * r * ((q - 1) * (d + 1))) *
      Real.log (Real.exp 1 * r * N / ((q - 1) * (d + 1))))
    (col : V → κ) (hcol : ∀ a, #{v | col v = a} = r)
    (f : (V → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, (∀ i a, ∃! v, col v = a ∧ c v = i) ∧ IsTolerant f c t := by
  obtain ⟨E, hE⟩ := exists_equiv_prod col hcol
  obtain ⟨σ, hσ⟩ := exists_perm_isTolerant_of_lt hr hq hrq hκ hN ht _
    (ContinuousOn.comp_extend E.symm.toEmbedding hf)
  exact ⟨fun v => σ (E v).1 (E v).2, existsUnique_of_perm hE σ,
    IsTolerant.of_comp_extend E.symm.toEmbedding (by simpa [Function.comp_def] using hσ)⟩

end ColorClasses

end TopComb.TolerantTverberg
