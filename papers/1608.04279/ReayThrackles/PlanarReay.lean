module

public import ReayThrackles.ReayRecurrence
public import ReayThrackles.ThreeRays.Rays

@[expose] public section

/-!
# The planar Reay number

The three-ray configuration proves the planar value recorded in Theorem 2.1(i) of
arXiv:1608.04279 and the numerical consequence of Theorem 2.2. The configuration is the planar
case of the simplex-ray construction in Theorem 1.0.3 of arXiv:0710.4668.
-/

noncomputable section

open Finset TopComb

namespace ReayThrackles

variable {d r k n : ℕ}

private theorem three_color_partition_impossible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hr : 2 ≤ r) (col : ι → Fin 3) (P : ι → Fin r)
    (hcol : ∀ c, #{i | col i = c} = r - 1)
    (hmono : ∀ j c, ¬ ∀ i ∈ (univ.filter fun i => P i = j), col i = c)
    (htwo : ∀ j a b, (univ.filter fun i => P i = j) = {a, b} → col a ≠ col b →
      ∀ l, l ≠ j → 2 ≤ #{i ∈ (univ.filter fun i => P i = l) |
        col i = col a ∨ col i = col b}) : False := by
  classical
  let X (j : Fin r) := univ.filter fun i => P i = j
  have htotal : Fintype.card ι = 3 * (r - 1) := by
    calc
      Fintype.card ι = ∑ c : Fin 3, #{i | col i = c} := by
        symm
        simpa using sum_card_fiberwise_eq_card_filter (univ : Finset ι) univ col
      _ = 3 * (r - 1) := by simp [hcol]
  have hsum : ∑ j, #(X j) = Fintype.card ι := by
    simpa [X] using sum_card_fiberwise_eq_card_filter (univ : Finset ι) univ P
  obtain ⟨j, hj⟩ : ∃ j, #(X j) ≤ 2 := by
    by_contra h
    push Not at h
    have hle : 3 * r ≤ Fintype.card ι := by
      calc
        3 * r = ∑ _ : Fin r, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ j, #(X j) := sum_le_sum fun j _ => by have := h j; omega
        _ = Fintype.card ι := hsum
    omega
  obtain ⟨a, ha, -⟩ : ∃ a ∈ X j, col a ≠ 0 := by
    simpa only [not_forall, exists_prop] using hmono j 0
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ X j, col b ≠ col a := by
    simpa only [not_forall, exists_prop] using hmono j (col a)
  have hab : a ≠ b := fun h => hba (congrArg col h.symm)
  have hX : X j = {a, b} := by
    symm
    apply eq_of_subset_of_card_le (by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption)
    simpa [hab] using hj
  let B := univ.filter fun i => col i = col a ∨ col i = col b
  have hB : #B = 2 * (r - 1) := by
    calc
      #B = ∑ c ∈ ({col a, col b} : Finset (Fin 3)), #{i | col i = c} := by
        symm
        simpa [B] using sum_card_fiberwise_eq_card_filter
          (univ : Finset ι) {col a, col b} col
      _ = 2 * (r - 1) := by simp [hcol, hba.symm, two_mul]
  have hsumB : ∑ l, #(B.filter fun i => P i = l) = #B := by
    simpa using sum_card_fiberwise_eq_card_filter B univ P
  have hle : 2 * r ≤ #B := by
    calc
      2 * r = ∑ _ : Fin r, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ l, #(B.filter fun i => P i = l) := by
        apply sum_le_sum
        intro l _
        have heq : B.filter (fun i => P i = l) =
            (X l).filter (fun i => col i = col a ∨ col i = col b) := by
          ext i
          simp only [B, X, mem_filter, mem_univ, true_and]
          tauto
        rw [heq]
        by_cases hlj : l = j
        · subst l
          simp [hX, filter_insert, filter_singleton, hab]
        · exact htwo j a b hX hba.symm l hlj
      _ = #B := hsumB
  omega

private theorem exists_part_missing_color {ι : Type*} [Fintype ι] [DecidableEq ι]
    (col : ι → Fin 3) (P : ι → Fin r) (c : Fin 3) (hc : #{i | col i = c} < r) :
    ∃ j, ∀ i, P i = j → col i ≠ c := by
  classical
  let J := (univ.filter fun i => col i = c).image P
  have hJ : #J < #(univ : Finset (Fin r)) := by
    simpa using card_image_le.trans_lt hc
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hJ
  refine ⟨j, fun i hi hci => hj ?_⟩
  exact mem_image.mpr ⟨i, by simp [hci], hi⟩

private theorem KGood.hulls_meet {p : Fin n → Fin d → ℝ} {P : Fin n → Fin r}
    (hP : KGood p P 2) (hr : 2 ≤ r) (j l : Fin r) :
    (convexHull ℝ (p '' {i | P i = j}) ∩
      convexHull ℝ (p '' {i | P i = l})).Nonempty := by
  classical
  by_cases hjl : j = l
  · subst l
    obtain ⟨x, hx⟩ := hP.mono (by omega : 1 ≤ 2) hr {j} (by simp)
    have hxj := Set.mem_iInter₂.mp hx j (mem_singleton_self j)
    exact ⟨x, hxj, hxj⟩
  · obtain ⟨x, hx⟩ := hP {j, l} (by simp [hjl])
    exact ⟨x, Set.mem_iInter₂.mp hx j (by simp), Set.mem_iInter₂.mp hx l (by simp)⟩

private def planarRayConfiguration (r : ℕ) (i : Fin 3 × Fin (r - 1)) : Fin 2 → ℝ :=
  simplexRayPoint i.1 ((i.2.val : ℝ) + 1)

private theorem planarRayConfiguration_injective (r : ℕ) :
    Function.Injective (planarRayConfiguration r) := by
  intro a b h
  have heq := (simplexRayPoint_eq_iff
    (by positivity : 0 < (a.2.val : ℝ) + 1)
    (by positivity : 0 < (b.2.val : ℝ) + 1)).mp h
  apply Prod.ext heq.1
  apply Fin.ext
  exact_mod_cast add_right_cancel heq.2

private theorem card_planarRay_color (r : ℕ) (c : Fin 3) :
    #{i : Fin 3 × Fin (r - 1) | i.1 = c} = r - 1 := by
  classical
  calc
    _ = #(univ : Finset (Fin (r - 1))) := by
      apply card_bij (fun i _ => i.2)
      · intro i _
        exact mem_univ _
      · intro i hi j hj hij
        exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij
      · intro i _
        exact ⟨(c, i), by simp, rfl⟩
    _ = r - 1 := by simp

private theorem planarRayConfiguration_bad (hr : 2 ≤ r)
    (P : Fin 3 × Fin (r - 1) → Fin r)
    (hP : ∀ j l, (convexHull ℝ (planarRayConfiguration r ''
      ((univ.filter fun i => P i = j) : Set (Fin 3 × Fin (r - 1)))) ∩
      convexHull ℝ (planarRayConfiguration r ''
        ((univ.filter fun i => P i = l) : Set (Fin 3 × Fin (r - 1))))).Nonempty) :
    False := by
  classical
  let p := planarRayConfiguration r
  let height (i : Fin 3 × Fin (r - 1)) := (i.2.val : ℝ) + 1
  have hpoint (i : Fin 3 × Fin (r - 1)) : p i = simplexRayPoint i.1 (height i) := rfl
  have hheight (i : Fin 3 × Fin (r - 1)) : 0 < height i := by dsimp [height]; positivity
  apply three_color_partition_impossible hr Prod.fst P (card_planarRay_color r)
  · intro j c hmono
    obtain ⟨l, hl⟩ := exists_part_missing_color Prod.fst P c
      (by rw [card_planarRay_color]; omega)
    have hdisj := disjoint_ray_hulls_of_mono_missing Prod.fst p height hpoint hheight
      (univ.filter fun i => P i = j) (univ.filter fun i => P i = l) c hmono
      (fun i hi => hl i (mem_filter.mp hi).2)
    obtain ⟨x, hxj, hxl⟩ := hP j l
    exact Set.disjoint_left.mp hdisj hxj hxl
  · intro j a b hX hab l hlj
    have ha : P a = j := by
      have : a ∈ (univ.filter fun i => P i = j) := by rw [hX]; simp
      exact (mem_filter.mp this).2
    have hb : P b = j := by
      have : b ∈ (univ.filter fun i => P i = j) := by rw [hX]; simp
      exact (mem_filter.mp this).2
    apply two_le_card_two_colors_of_segment_inter Prod.fst p height hpoint hheight
      (planarRayConfiguration_injective r) (univ.filter fun i => P i = l) hab
    · intro h
      exact hlj (((mem_filter.mp h).2).symm.trans ha)
    · intro h
      exact hlj (((mem_filter.mp h).2).symm.trans hb)
    · have hmeet := hP j l
      rw [hX] at hmeet
      simpa only [coe_pair, Set.image_pair, convexHull_pair] using hmeet

/-- The three-ray configuration of Theorem 1.0.3 of arXiv:0710.4668, with `3(r - 1)` points,
has no pairwise-intersecting partition. -/
theorem not_reayProp_planar (hr : 2 ≤ r) : ¬ ReayProp 2 r 2 (3 * (r - 1)) := by
  classical
  intro h
  let ι := Fin 3 × Fin (r - 1)
  let e : Fin (3 * (r - 1)) ≃ ι :=
    (Fintype.equivFinOfCardEq (by simp [ι])).symm
  obtain ⟨P, hP⟩ := h (planarRayConfiguration r ∘ e)
  let Q : ι → Fin r := P ∘ e.symm
  apply planarRayConfiguration_bad hr Q
  intro j l
  have himage (j : Fin r) : (planarRayConfiguration r ∘ e) '' {i | P i = j} =
      planarRayConfiguration r '' ((univ.filter fun i => Q i = j) : Set ι) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨e i, ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, by simpa [Q] using hi⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨e.symm i, ?_, by simp⟩
      exact (mem_filter.mp hi).2
  simpa only [himage] using hP.hulls_meet hr j l

/-- The planar value in Theorem 2.1(i) of arXiv:1608.04279, obtained from Tverberg's theorem
and the three-ray construction of Theorem 1.0.3 of arXiv:0710.4668. -/
theorem theorem_2_1_planar (hr : 2 ≤ r) : T 2 r 2 = 3 * r - 2 := by
  have hr1 : 1 ≤ r := by omega
  have hlow : 3 * (r - 1) < T 2 r 2 :=
    lt_of_not_ge fun h => not_reayProp_planar hr ((reayProp_iff hr1).2 h)
  have hupp := T_le_tverberg (d := 2) (k := 2) hr1
  omega

/-- Iterating the dimension recurrence of Theorem 2.2 of arXiv:1608.04279 from the plane. -/
theorem T_ge_planar_add (hd : 2 ≤ d) (hk : 2 ≤ k) (hkr : k ≤ r) :
    T 2 r k + (k - 1) * (d - 2) ≤ T d r k := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have hstep := theorem_2_2 (d := d) hk hkr
    have heq : (d + 1 - 2) = (d - 2) + 1 := by omega
    rw [heq, Nat.mul_add, Nat.mul_one]
    omega

/-- The numerical consequence of Theorem 2.2 of arXiv:1608.04279. -/
theorem theorem_2_2_particular (hd : 2 ≤ d) (hk : 2 ≤ k) (hkr : k ≤ r) :
    3 * r - 2 + (k - 1) * (d - 2) ≤ T d r k := by
  have hr : 2 ≤ r := hk.trans hkr
  have hmono := T_mono_k (d := 2) (by omega : 1 ≤ r) hk hkr
  rw [theorem_2_1_planar hr] at hmono
  exact (Nat.add_le_add_right hmono _).trans (T_ge_planar_add hd hk hkr)

end ReayThrackles
