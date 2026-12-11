module

public import TopComb.Unknot.CrossShell

@[expose] public section

/-!
# PL transport between the horizontal sections of a cross-polytope

An increasing scalar map on cumulative absolute coordinates induces a
sign-preserving PL transport on each horizontal section. Its inverse uses
the opposite change of radius.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.MarkedFace

open UKCollar

def moveMass (c a x : ℝ) : ℝ := max (c*x) (min (x/c) (x+a))

theorem moveMass_zero (c a : ℝ) : moveMass c a 0 = 0 := by simp [moveMass]

theorem moveMass_mono {c : ℝ} (hc : 0<c) (a : ℝ) : Monotone (moveMass c a) := fun _ _ h =>
  max_le_max (mul_le_mul_of_nonneg_left h hc.le)
    (min_le_min (div_le_div_of_nonneg_right h hc.le) (by linarith))

theorem moveMass_inverse {c x : ℝ} (hc : 0<c) (hc1 : c≤1) (hx : 0≤x) (a : ℝ) :
    moveMass c (-a) (moveMass c a x) = x := by
  have hlo : c*x ≤ x := by nlinarith [mul_nonneg (sub_nonneg.2 hc1) hx]
  have hhi : x≤x/c := (le_div_iff₀ hc).2 (by linarith)
  unfold moveMass
  rcases le_total (x+a) (c*x) with h | h
  · rw [min_eq_right (h.trans (hlo.trans hhi)),max_eq_left h]
    rw [mul_div_cancel_left₀ _ hc.ne',min_eq_left (by linarith),max_eq_right]
    nlinarith [mul_le_mul_of_nonneg_left hlo hc.le]
  · rcases le_total (x/c) (x+a) with h' | h'
    · rw [min_eq_left h',max_eq_right (hlo.trans hhi),mul_div_cancel₀ _ hc.ne']
      exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
    · rw [min_eq_right h',max_eq_right h,add_neg_cancel_right]
      rw [min_eq_right ((le_div_iff₀ hc).2 (by linarith)),max_eq_right]
      exact (by nlinarith [(le_div_iff₀ hc).1 h'])

theorem moveMass_of_bounds {c a x : ℝ} (h₁ : c*x ≤ x+a) (h₂ : x+a ≤ x/c) :
    moveMass c a x = x+a := by simp [moveMass,min_eq_right h₂,max_eq_right h₁]

variable {n : ℕ}

/-- The signed coordinate increments of the moved cumulative masses. -/
def moveSection (c a : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  moveMass c a (cum x i + max (x i) 0) - moveMass c a (cum x i + max (-x i) 0)

private theorem section_pos {x : Fin n → ℝ} {i : Fin n} (hx : 0≤x i) (c a : ℝ) :
    moveSection c a x i = moveMass c a (cum x (i+1)) - moveMass c a (cum x i) := by
  simp [moveSection,cum_succ_fin,abs_of_nonneg hx,max_eq_left hx,max_eq_right (neg_nonpos.2 hx)]

private theorem section_neg {x : Fin n → ℝ} {i : Fin n} (hx : x i≤0) (c a : ℝ) :
    moveSection c a x i = moveMass c a (cum x i) - moveMass c a (cum x (i+1)) := by
  simp [moveSection,cum_succ_fin,abs_of_nonpos hx,max_eq_right hx,max_eq_left (neg_nonneg.2 hx)]

theorem cum_moveSection {c : ℝ} (hc : 0<c) (a : ℝ) (x : Fin n → ℝ) (k : ℕ) :
    cum (moveSection c a x) k = moveMass c a (cum x k) := by
  apply cum_eq_comp (moveMass_zero c a)
  intro i
  have h := moveMass_mono hc a (cum_mono x (Nat.le_succ (i : ℕ)))
  rcases le_total 0 (x i) with h'|h'
  · rw [section_pos h',abs_of_nonneg (sub_nonneg.2 h)]
  · rw [section_neg h',abs_of_nonpos (sub_nonpos.2 h)]; ring

theorem l1Norm_moveSection {c : ℝ} (hc : 0<c) (a : ℝ) (x : Fin n → ℝ) :
    l1Norm (moveSection c a x) = moveMass c a (l1Norm x) := by
  rw [← cum_q, cum_moveSection hc,cum_q]

theorem moveSection_inverse {c : ℝ} (hc : 0<c) (hc1 : c≤1) (a : ℝ) (x : Fin n → ℝ) :
    moveSection c (-a) (moveSection c a x) = x := by
  funext i
  have h := moveMass_mono hc a (cum_mono x (Nat.le_succ (i : ℕ)))
  rcases le_total 0 (x i) with hi|hi
  · have h' : 0 ≤ moveSection c a x i := (section_pos hi c a).symm ▸ sub_nonneg.2 h
    rw [section_pos h',cum_moveSection hc,cum_moveSection hc,moveMass_inverse hc hc1 (cum_nonneg _ _),
      moveMass_inverse hc hc1 (cum_nonneg _ _),cum_succ_fin,abs_of_nonneg hi]
    ring
  · have h' : moveSection c a x i ≤ 0 := (section_neg hi c a).symm ▸ sub_nonpos.2 h
    rw [section_neg h',cum_moveSection hc,cum_moveSection hc,moveMass_inverse hc hc1 (cum_nonneg _ _),
      moveMass_inverse hc hc1 (cum_nonneg _ _),cum_succ_fin,abs_of_nonpos hi]
    ring

theorem moveSection_of_linear {c a k : ℝ} {x : Fin n → ℝ}
    (h : ∀ u ∈ Icc 0 (l1Norm x), moveMass c a u = k*u) :
    moveSection c a x = k • x := by
  funext i
  have h' (n : ℕ) := h (cum x n) ⟨cum_nonneg x _,cum_le_l1Norm x _⟩
  change moveSection c a x i = k * x i
  rcases le_total 0 (x i) with h₀|h₀
  · rw [section_pos h₀,h',h',cum_succ_fin,abs_of_nonneg h₀]; ring
  · rw [section_neg h₀,h',h',cum_succ_fin,abs_of_nonpos h₀]; ring

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem isPLOn_moveSection {Z : Set G} {a : G → ℝ} {x : G → Fin n → ℝ}
    (ha : TauCeti.IsPLOn a Z) (hx : TauCeti.IsPLOn x Z) (c : ℝ) :
    TauCeti.IsPLOn (fun z => moveSection c (a z) (x z)) Z := by
  have hxi (i : Fin n) : TauCeti.IsPLOn (fun z => x z i) Z :=
    (isPLOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toContinuousAffineMap univ).comp hx (mapsTo_univ _ _)
  have hcum (k : ℕ) : TauCeti.IsPLOn (fun z => cum (x z) k) Z := by
    induction k with
    | zero => simpa only [cum_zero] using isPLOn_const' (0:ℝ) Z
    | succ k ih =>
      by_cases hk : k < n
      · simpa only [cum_succ,hk,↓reduceDIte,Function.comp_apply] using isPLOn_add ih
          ((isPLOn_abs univ).comp (hxi ⟨k,hk⟩) (mapsTo_univ _ _))
      · simpa only [cum_succ,hk,↓reduceDIte,add_zero] using ih
  have hm {v : G → ℝ} (hv : TauCeti.IsPLOn v Z) : TauCeti.IsPLOn (fun z => moveMass c (a z) (v z)) Z := by
    refine (isPLOn_max (isPLOn_const_mul hv c) (isPLOn_min (isPLOn_const_mul hv c⁻¹) (isPLOn_add hv ha))).congr ?_
    intro z _
    simp [moveMass,div_eq_inv_mul]
  apply isPLOn_pi
  intro i
  refine (isPLOn_add (hm (isPLOn_add (hcum i) (isPLOn_max (hxi i) (isPLOn_const' 0 Z))))
    (isPLOn_neg (hm (isPLOn_add (hcum i) (isPLOn_max (isPLOn_neg (hxi i)) (isPLOn_const' 0 Z)))))).congr ?_
  intro z _
  simp [moveSection,sub_eq_add_neg]

end TopComb.MW.LML.MarkedFace
