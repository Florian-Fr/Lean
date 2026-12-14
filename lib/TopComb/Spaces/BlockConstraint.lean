module

public import TopComb.Spaces.ConstraintGeneral

@[expose] public section

/-!
# Homogeneous constraints on blocks of vertices

The block maps used in the proof of Theorem 1.2 of arXiv:1809.03268 apply the
superlevel constraint to coordinates restricted to each block. Their zero sets
impose the support bounds of Lemma 4.2. Positive homogeneity permits these
restrictions to have arbitrary total mass.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N m : ℕ}

/-- The support bounds for a block of `L` vertices in Lemma 4.2 of arXiv:1809.03268.
A block with fewer than `r` vertices has empty support in every part. -/
def BlockSupportBounds (r L : ℕ) (s : Fin r → ℕ) : Prop :=
  if L < r then s = 0 else ConstraintGeneral.SupportBounds (L / r - 1) (L % r + 1) s

namespace BlockConstraint

/-- Restriction to a block, with zero coordinates outside it. -/
def restrict (B : Finset (Fin (N + 1))) (z : Fin r → Fin (N + 1) → ℝ) :
    Fin r → Fin (N + 1) → ℝ :=
  fun i v => if v ∈ B then z i v else 0

@[simp] theorem supp_restrict (B : Finset (Fin (N + 1)))
    (z : Fin r → Fin (N + 1) → ℝ) (i : Fin r) :
    supp (restrict B z i) = supp (z i) ∩ B := by
  classical
  ext v
  by_cases hv : v ∈ B <;> simp [restrict, supp, hv]

theorem continuous_restrict (B : Finset (Fin (N + 1))) :
    Continuous (restrict (r := r) B) := by
  refine continuous_pi fun i => continuous_pi fun v => ?_
  by_cases hv : v ∈ B
  · simpa [restrict, hv, Function.comp_def] using (continuous_apply v).comp (continuous_apply i)
  · simp only [restrict, ite_eq_right hv]
    exact continuous_const

theorem restrict_tupAct (B : Finset (Fin (N + 1))) (π : Equiv.Perm (Fin r))
    (z : Fin r → Fin (N + 1) → ℝ) :
    restrict B (tupAct π z) = tupAct π (restrict B z) := rfl

theorem restrict_smul (B : Finset (Fin (N + 1))) (c : ℝ)
    (z : Fin r → Fin (N + 1) → ℝ) :
    restrict B (c • z) = c • restrict B z := by
  funext i v
  by_cases hv : v ∈ B <;> simp [restrict, hv]

theorem card_supp_zhat_eq_sum (z : Fin r → Fin (N + 1) → ℝ) :
    #(supp (Constraint.zhat z)) = ∑ i, (supp (z i)).card := by
  have h := card_eq_sum_card_fiberwise
    (s := supp (Constraint.zhat z)) (f := Prod.fst)
    (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
  change #(supp (Constraint.zhat z)) = ∑ i, Constraint.col (supp (Constraint.zhat z)) i at h
  rw [Constraint.col_supp_zhat] at h
  exact h

/-- The support of a tuple with disjoint rows injects into its vertex block. -/
theorem card_supp_zhat_le {z : Fin r → Fin (N + 1) → ℝ}
    (hd : ∀ i j, i ≠ j → Disjoint (supp (z i)) (supp (z j)))
    (B : Finset (Fin (N + 1))) (hB : ∀ i, supp (z i) ⊆ B) :
    #(supp (Constraint.zhat z)) ≤ #B := by
  classical
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    have hp' : z p.1 p.2 ≠ 0 := (mem_supp (x := Constraint.zhat z)).1 hp
    exact hB p.1 (mem_supp.2 hp')
  · intro p hp q hq heq
    by_contra hne
    have hi : p.1 ≠ q.1 := fun hi => hne (Prod.ext hi heq)
    have hp' : z p.1 p.2 ≠ 0 := (mem_supp (x := Constraint.zhat z)).1 hp
    have hq' : z q.1 q.2 ≠ 0 := (mem_supp (x := Constraint.zhat z)).1 hq
    exact disjoint_left.1 (hd _ _ hi) (mem_supp.2 hp')
      (by rw [heq]; exact mem_supp.2 hq')

/-- Equal row masses force the zero tuple if fewer than `r` coordinates can be nonzero. -/
theorem eq_zero_of_pr_tw_eq_zero {z : Fin r → Fin (N + 1) → ℝ}
    (hz : ∀ i v, 0 ≤ z i v) (hcard : #(supp (Constraint.zhat z)) < r)
    (h0 : pr (tw z) = 0) : z = 0 := by
  classical
  have hempty : ∃ i, (supp (z i)).card = 0 := by
    by_contra h
    push Not at h
    have hsum : r ≤ ∑ i, (supp (z i)).card := by
      calc r = ∑ _i : Fin r, 1 := by simp
        _ ≤ _ := sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (h i)
    rw [← card_supp_zhat_eq_sum] at hsum
    omega
  obtain ⟨i, hi⟩ := hempty
  have hzi : z i = 0 := by
    funext v
    have hs := card_eq_zero.1 hi
    have : v ∉ supp (z i) := hs ▸ notMem_empty v
    exact notMem_supp.1 this
  have ht : tw z i = 0 := by simp [tw, hzi]
  have hall := pr_eq_zero_iff.1 h0
  funext j v
  have htj : ∑ w, z j w = 0 := (hall j i).trans ht
  exact (sum_eq_zero_iff_of_nonneg (fun w _ => hz j w)).1 htj v (mem_univ _)

/-- The scalar constraint for a block of `L` vertices. -/
def sizePhi (L : ℕ) (z : Fin r → Fin (N + 1) → ℝ) : Fin r → ℝ :=
  if L < r then pr (tw z)
  else pr (ConstraintGeneral.psi (L / r - 1) (L % r + 1) z)

theorem continuous_sizePhi (L : ℕ) : Continuous (sizePhi (r := r) (N := N) L) := by
  unfold sizePhi
  split_ifs
  · exact continuous_pr.comp continuous_tw
  · exact continuous_pr.comp (ConstraintGeneral.continuous_psi _ _)

theorem sizePhi_tupAct (L : ℕ) (π : Equiv.Perm (Fin r))
    (z : Fin r → Fin (N + 1) → ℝ) :
    sizePhi L (tupAct π z) = tupAct π (sizePhi L z) := by
  unfold sizePhi
  split_ifs <;> simp only [tw_tupAct, ConstraintGeneral.psi_tupAct, pr_tupAct]

theorem sizePhi_smul {c : ℝ} (hc : 0 ≤ c) (L : ℕ)
    (z : Fin r → Fin (N + 1) → ℝ) : sizePhi L (c • z) = c • sizePhi L z := by
  have htw : tw (c • z) = c • tw z := by
    funext i
    simp [tw, Finset.mul_sum]
  unfold sizePhi
  split_ifs <;> simp only [htw, ConstraintGeneral.psi_smul hc, pr_smul]

theorem sum_sizePhi (L : ℕ) (z : Fin r → Fin (N + 1) → ℝ) :
    ∑ i, sizePhi L z i = 0 := by
  unfold sizePhi
  split_ifs <;> exact sum_pr _

theorem sizePhi_eq_zero_iff {L : ℕ} (hr : 1 ≤ r)
    {z : Fin r → Fin (N + 1) → ℝ}
    (hz : ∀ i v, 0 ≤ z i v)
    (hd : ∀ i j, i ≠ j → Disjoint (supp (z i)) (supp (z j)))
    (hcard : #(supp (Constraint.zhat z)) ≤ L) :
    sizePhi L z = 0 ↔ BlockSupportBounds r L (suppCard z) := by
  classical
  by_cases hL : L < r
  · simp only [sizePhi, BlockSupportBounds, ite_eq_left hL]
    constructor
    · intro h0
      have hz0 := eq_zero_of_pr_tw_eq_zero hz (hcard.trans_lt hL) h0
      subst z
      funext i
      simp only [suppCard_apply, Pi.zero_apply, supp_zero, card_empty]
    · intro hs
      have hz0 : z = 0 := by
        funext i v
        have hi : (supp (z i)).card = 0 := congrFun hs i
        have : v ∉ supp (z i) := card_eq_zero.1 hi ▸ notMem_empty v
        exact notMem_supp.1 this
      rw [hz0]
      funext i
      simp [pr_apply, tw_apply]
  · simp only [sizePhi, BlockSupportBounds, ite_eq_right hL]
    constructor
    · intro h0
      have hu : 1 ≤ L / r := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hmul : r * (L / r - 1 + 1) = r * (L / r) := by
        congr 1
        omega
      have hb : L % r + 1 ≤ r := by
        have := Nat.mod_lt L (by omega : 0 < r)
        omega
      apply ConstraintGeneral.supportBounds_of_pr_psi_eq_zero hb hz hd _ h0
      rw [hmul]
      have hdiv := Nat.div_add_mod L r
      omega
    · intro hgood
      rw [ConstraintGeneral.psi_eq_zero_of_supportBounds hgood]
      funext i
      simp [pr_apply]

/-- The homogeneous block map in the proof of Theorem 1.2 of arXiv:1809.03268. -/
def phi (B : Fin m → Finset (Fin (N + 1)))
    (z : Fin r → Fin (N + 1) → ℝ) : Fin r → Fin m → ℝ :=
  fun i j => sizePhi (B j).card (restrict (B j) z) i

theorem continuous_phi (B : Fin m → Finset (Fin (N + 1))) :
    Continuous (phi (r := r) B) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp ((continuous_sizePhi (B j).card).comp
      (continuous_restrict (B j)))

theorem phi_tupAct (B : Fin m → Finset (Fin (N + 1))) (π : Equiv.Perm (Fin r))
    (z : Fin r → Fin (N + 1) → ℝ) :
    phi B (tupAct π z) = tupAct π (phi B z) := by
  funext i j
  simp only [phi, restrict_tupAct, sizePhi_tupAct, tupAct_apply]

theorem phi_smul {c : ℝ} (hc : 0 ≤ c)
    (B : Fin m → Finset (Fin (N + 1))) (z : Fin r → Fin (N + 1) → ℝ) :
    phi B (c • z) = c • phi B z := by
  funext i j
  simp [phi, restrict_smul, sizePhi_smul hc]

theorem phi_mem_W (B : Fin m → Finset (Fin (N + 1)))
    (z : Fin r → Fin (N + 1) → ℝ) : phi B z ∈ W r m := by
  rw [mem_W_iff_forall]
  exact fun j => sum_sizePhi _ _

/-- The block constraint is an equivariant map on the deleted join, as used in
Theorem 1.2 of arXiv:1809.03268. -/
theorem isSrMap_phi (B : Fin m → Finset (Fin (N + 1))) :
    IsSrMap tupAct tupAct (J r N) (W r m) (phi B) :=
  ⟨(continuous_phi B).continuousOn, fun z _ => phi_mem_W B z,
    fun π z _ => phi_tupAct B π z⟩

/-- The zero set of the homogeneous block map; Theorem 1.2 of arXiv:1809.03268. -/
theorem phi_eq_zero_iff (hr : 1 ≤ r) (B : Fin m → Finset (Fin (N + 1)))
    {z : Fin r → Fin (N + 1) → ℝ} (hz : ∀ i v, 0 ≤ z i v)
    (hd : ∀ i j, i ≠ j → Disjoint (supp (z i)) (supp (z j))) :
    phi B z = 0 ↔ ∀ j, BlockSupportBounds r (B j).card (fun i => (supp (z i) ∩ B j).card) := by
  have hzB (j : Fin m) : ∀ i v, 0 ≤ restrict (B j) z i v := by
    intro i v
    simp only [restrict]
    split_ifs
    · exact hz i v
    · exact le_rfl
  have hdB (j : Fin m) : ∀ i i', i ≠ i' →
      Disjoint (supp (restrict (B j) z i)) (supp (restrict (B j) z i')) := by
    intro i i' hii'
    simpa only [supp_restrict] using
      (hd i i' hii').mono inter_subset_left inter_subset_left
  have hcB (j : Fin m) : #(supp (Constraint.zhat (restrict (B j) z))) ≤ #(B j) :=
    card_supp_zhat_le (hdB j) (B j) (fun i => by
      rw [supp_restrict]
      exact inter_subset_right)
  have heq (j : Fin m) :
      sizePhi #(B j) (restrict (B j) z) = 0 ↔
        BlockSupportBounds r #(B j) (fun i => (supp (z i) ∩ B j).card) := by
    have hs : suppCard (restrict (B j) z) =
        (fun i => (supp (z i) ∩ B j).card) := by
      funext i
      exact congrArg card (supp_restrict (B j) z i)
    rw [← hs]
    exact sizePhi_eq_zero_iff hr (hzB j) (hdB j) (hcB j)
  constructor
  · intro h j
    apply (heq j).1
    funext i
    exact congrFun (congrFun h i) j
  · intro h
    funext i j
    exact congrFun ((heq j).2 (h j)) i

end BlockConstraint

namespace ConstraintGeneral

/-- The sum bound for the two thresholds of Lemma 4.2 of arXiv:1809.03268. -/
theorem SupportBounds.sum_le {a b : ℕ} {s : Fin r → ℕ} (h : SupportBounds a b s) :
    ∑ i, s i ≤ r * a + b := by
  classical
  have hb (i : Fin r) : s i ≤ a + if s i = a + 1 then 1 else 0 := by
    have := h.1 i
    split_ifs <;> omega
  calc
    ∑ i, s i ≤ ∑ i, (a + if s i = a + 1 then 1 else 0) :=
      sum_le_sum fun i _ => hb i
    _ = r * a + #{i | s i = a + 1} := by
      simp [Finset.sum_add_distrib]
    _ ≤ r * a + b := Nat.add_le_add_left h.2 _

/-- Saturation of the total bound forces the lower threshold in every coordinate. -/
theorem SupportBounds.lower_of_sum_eq {a b : ℕ} {s : Fin r → ℕ}
    (h : SupportBounds a b s) (hsum : ∑ i, s i = r * a + b) (i : Fin r) : a ≤ s i := by
  classical
  by_contra hi
  have hb (j : Fin r) : s j ≤ a + if s j = a + 1 then 1 else 0 := by
    have := h.1 j
    split_ifs <;> omega
  have hstrict : s i < a + if s i = a + 1 then 1 else 0 := by
    split_ifs <;> omega
  have hlt := sum_lt_sum (fun j (_ : j ∈ univ) => hb j)
    ⟨i, mem_univ _, hstrict⟩
  have hcalc : ∑ j, (a + if s j = a + 1 then 1 else 0) =
      r * a + #{j | s j = a + 1} := by
    simp [Finset.sum_add_distrib]
  rw [hcalc, hsum] at hlt
  have := h.2
  omega

/-- If every coordinate may have the upper size, saturation forces that size everywhere. -/
theorem SupportBounds.upper_of_sum_eq {a : ℕ} {s : Fin r → ℕ}
    (h : SupportBounds a r s) (hsum : ∑ i, s i = r * a + r) (i : Fin r) : a + 1 ≤ s i := by
  by_contra hi
  have hlt := sum_lt_sum (fun j (_ : j ∈ univ) => h.1 j)
    ⟨i, mem_univ _, by omega⟩
  have hcalc : ∑ _j : Fin r, (a + 1) = r * a + r := by
    simp [Nat.mul_add]
  rw [hcalc, hsum] at hlt
  exact (lt_irrefl _ hlt)

end ConstraintGeneral

namespace BlockSupportBounds

theorem sum_bound_identity {L : ℕ} (hr : 1 ≤ r) (hL : r ≤ L) :
    r * (L / r - 1) + (L % r + 1) = L + 1 - r := by
  have hu : 1 ≤ L / r := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hp : r ≤ r * (L / r) := by
    simpa using Nat.mul_le_mul_left r hu
  have hdiv := Nat.div_add_mod L r
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- The total support in a block leaves at least `r - 1` vertices uncovered;
Lemma 4.2 of arXiv:1809.03268. -/
theorem sum_le {L : ℕ} {s : Fin r → ℕ} (hr : 1 ≤ r) (h : BlockSupportBounds r L s) :
    ∑ i, s i ≤ L + 1 - r := by
  by_cases hL : L < r
  · simp only [BlockSupportBounds, ite_eq_left hL] at h
    simp [h]
  · simp only [BlockSupportBounds, ite_eq_right hL] at h
    rw [← sum_bound_identity hr (by omega)]
    exact h.sum_le

/-- The floor bound in an almost fair splitting follows when the block sum is maximal;
the counting argument in Theorem 1.2 of arXiv:1809.03268. -/
theorem lower_of_sum_eq {L : ℕ} {s : Fin r → ℕ} (hr : 1 ≤ r)
    (h : BlockSupportBounds r L s) (hsum : ∑ i, s i = L + 1 - r) (i : Fin r) :
    (L + 1) / r - 1 ≤ s i := by
  by_cases hL : L < r
  · by_cases hEq : L + 1 = r
    · rw [hEq, Nat.div_self (by omega)]
      exact Nat.zero_le _
    · rw [Nat.div_eq_of_lt (by omega : L + 1 < r)]
      exact Nat.zero_le _
  · simp only [BlockSupportBounds, ite_eq_right hL] at h
    have hu : 1 ≤ L / r := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hm := Nat.mod_lt L (by omega : 0 < r)
    have heq := sum_bound_identity hr (by omega : r ≤ L)
    have hsum' : ∑ j, s j = r * (L / r - 1) + (L % r + 1) := hsum.trans heq.symm
    have hdiv : (L + 1) / r = L / r + (L % r + 1) / r := by
      have hdecomp : L + 1 = (L % r + 1) + r * (L / r) := by
        have := Nat.div_add_mod L r
        omega
      rw [hdecomp, Nat.add_mul_div_left _ _ (by omega)]
      omega
    rw [hdiv]
    by_cases hb : L % r + 1 = r
    · have h' : ConstraintGeneral.SupportBounds (L / r - 1) r s := by
        simpa only [hb] using h
      have hs' : ∑ j, s j = r * (L / r - 1) + r := by
        simpa only [hb] using hsum'
      have := h'.upper_of_sum_eq hs' i
      rw [hb, Nat.div_self (by omega)]
      omega
    · have := h.lower_of_sum_eq hsum' i
      rw [Nat.div_eq_of_lt (by omega : L % r + 1 < r)]
      omega

end BlockSupportBounds


end TopComb

end

