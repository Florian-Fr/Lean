module

public import TopComb.MW.Main.LMLMarkedFaceMass

@[expose] public section

/-! # Compression of one hemisphere relative to a southern cap -/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.MarkedFace

open UKCollar

/-- On the upper hemisphere this moves the equator to height `1 - c`.
Below height `-δ` it is the identity. -/
def shiftHeight (c δ t : ℝ) : ℝ :=
  max t (min ((1-c) + (1+(1-c)/δ)*t) ((1-c)+c*t))

private theorem shiftHeight_strict {c δ : ℝ} (hc : 0<c) (hc1 : c≤1) (hδ : 0<δ) :
    StrictMono (shiftHeight c δ) := by
  intro s t h
  have hsl : 0<1+(1-c)/δ := by positivity
  exact max_lt_max h (min_lt_min (by gcongr) (by gcongr))

private theorem shiftHeight_fixed {c δ t : ℝ} (hc1 : c≤1) (hδ : 0<δ) (ht : t≤ -δ) :
    shiftHeight c δ t = t := by
  have h := mul_le_mul_of_nonneg_left ht (div_nonneg (sub_nonneg.2 hc1) hδ.le)
  have hm : ((1-c)/δ)*δ = 1-c := div_mul_cancel₀ _ hδ.ne'
  unfold shiftHeight
  exact max_eq_left ((min_le_left _ _).trans (by nlinarith))

private theorem shiftHeight_upper {c δ t : ℝ} (hc1 : c≤1) (hδ : 0<δ) (ht : 0≤t) (ht' : t≤1) :
    shiftHeight c δ t = 1-c+c*t := by
  have hs : 0 ≤ 1+(1-c)/δ-c := by linarith [div_nonneg (sub_nonneg.2 hc1) hδ.le]
  unfold shiftHeight
  rw [min_eq_right (by nlinarith [mul_nonneg hs ht]), max_eq_right]
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 ht')]

private theorem shiftHeight_radius {c δ t : ℝ} (hc : 0<c) (hc' : c≤1/2) (hδ : 0<δ)
    (hδ' : δ≤1/2) (ht : t ∈ Icc (-1:ℝ) 1) :
    moveMass c (|t|-|shiftHeight c δ t|) (1-|t|) = 1-|shiftHeight c δ t| := by
  have hc1 : c≤1 := by linarith
  have ht1 : |t| ≤ 1 := abs_le.2 ht
  have ht0 : 0≤1-|t| := by linarith
  have hbounds : c*(1-|t|) ≤ 1-|shiftHeight c δ t| ∧ 1-|shiftHeight c δ t| ≤ (1-|t|)/c := by
    rcases le_total t (-δ) with h | h
    · rw [shiftHeight_fixed hc1 hδ h]
      have hh := mul_nonneg (sub_nonneg.2 hc1) ht0
      exact ⟨by nlinarith,(le_div_iff₀ hc).2 (by nlinarith)⟩
    rcases le_total 0 t with h' | h'
    · rw [shiftHeight_upper hc1 hδ h' ht.2,abs_of_nonneg h',abs_of_nonneg (by
        have := mul_nonneg hc.le h'; linarith : 0≤1-c+c*t)]
      have hh := mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 ht.2)
      have hm : c*(1-t) ≤ 1-t := by nlinarith
      exact ⟨by linarith,(by calc
        1-(1-c+c*t) = c*(1-t) := by ring
        _ ≤ 1-t := hm
        _ ≤ (1-t)/c := (le_div_iff₀ hc).2 (by nlinarith))⟩
    have m := (shiftHeight_strict hc hc1 hδ).monotone
    have hlo := m h
    have hhi := m h'
    rw [shiftHeight_fixed hc1 hδ le_rfl] at hlo
    rw [shiftHeight_upper hc1 hδ (le_refl 0) zero_le_one] at hhi
    have habs : |shiftHeight c δ t| ≤ 1-c := abs_le.2 ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos h']
    have hh := mul_nonpos_of_nonneg_of_nonpos hc.le h'
    have hhh := mul_nonneg hc.le (abs_nonneg (shiftHeight c δ t))
    exact ⟨by nlinarith,(le_div_iff₀ hc).2 (by nlinarith)⟩
  rw [moveMass_of_bounds (by linarith [hbounds.1]) (by linarith [hbounds.2])]
  ring

private theorem shiftHeight_continuous (c δ : ℝ) : Continuous (shiftHeight c δ) := by
  unfold shiftHeight
  fun_prop

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem isPLOn_shiftHeight {Z : Set G} {t : G → ℝ} (ht : TauCeti.IsPLOn t Z) (c δ : ℝ) :
    TauCeti.IsPLOn (fun z => shiftHeight c δ (t z)) Z :=
  isPLOn_max ht (isPLOn_min (isPLOn_add (isPLOn_const' _ _) (isPLOn_const_mul ht _))
    (isPLOn_add (isPLOn_const' _ _) (isPLOn_const_mul ht _)))

/-- A sphere with a specified horizontal direction. -/
def suspendedCross (n : ℕ) : Set ((Fin n → ℝ) × ℝ) := {p | l1Norm p.1 + |p.2| = 1}

variable {n : ℕ}

def slide (c δ : ℝ) (p : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (moveSection c (|p.2|-|shiftHeight c δ p.2|) p.1,shiftHeight c δ p.2)

private theorem height_mem {p : (Fin n → ℝ) × ℝ} (hp : p ∈ suspendedCross n) : p.2 ∈ Icc (-1:ℝ) 1 :=
  abs_le.1 (by change l1Norm p.1 + |p.2| = 1 at hp; linarith [l1Norm_nonneg p.1])

theorem slide_bijOn {c δ : ℝ} (hc : 0<c) (hc' : c≤1/2) (hδ : 0<δ) (hδ' : δ≤1/2) :
    BijOn (slide c δ) (suspendedCross n) (suspendedCross n) := by
  have hc1 : c ≤ 1 := by linarith
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have ht := height_mem hp
    change l1Norm p.1 + |p.2| = 1 at hp
    change l1Norm (moveSection _ _ _) + |shiftHeight c δ p.2| = 1
    rw [l1Norm_moveSection hc,show l1Norm p.1 = 1-|p.2| by linarith,shiftHeight_radius hc hc' hδ hδ' ht]
    ring
  · rintro ⟨x,t⟩ _ ⟨y,s⟩ _ eq
    have ht : t=s := (shiftHeight_strict hc hc1 hδ).injective (congrArg Prod.snd eq)
    subst s
    have hxy := congrArg (fun p : (Fin n → ℝ) × ℝ => moveSection c (-(|t|-|shiftHeight c δ t|)) p.1) eq
    simpa only [slide,moveSection_inverse hc hc1] using congrArg (fun z => (z,t)) hxy
  · rintro ⟨y,t'⟩ hy
    have ht' := height_mem hy
    obtain ⟨t,ht,htEq⟩ : ∃ t ∈ Icc (-1:ℝ) 1, shiftHeight c δ t = t' := by
      apply intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) (shiftHeight_continuous c δ).continuousOn
      rw [shiftHeight_fixed hc1 hδ (by linarith : -1 ≤ -δ),shiftHeight_upper hc1 hδ zero_le_one le_rfl]
      simpa using ht'
    change l1Norm y + |t'| = 1 at hy
    let a := |t|-|t'|
    have hrad : moveMass c a (1-|t|) = 1-|t'| := by
      simpa only [htEq,a] using shiftHeight_radius hc hc' hδ hδ' ht
    have hInv := moveMass_inverse hc hc1 (by linarith [abs_le.2 ht] : 0≤1-|t|) a
    rw [hrad] at hInv
    refine ⟨(moveSection c (-a) y,t),?_,?_⟩
    · change l1Norm (moveSection _ _ y) + |t| = 1
      rw [l1Norm_moveSection hc,show l1Norm y = 1-|t'| by linarith,hInv]; ring
    · change (moveSection c (|t|-|shiftHeight c δ t|) (moveSection c (-a) y),shiftHeight c δ t) = (y,t')
      rw [htEq,show |t|-|t'| = -(-a) by simp [a],moveSection_inverse hc hc1]

theorem slide_upper {c δ : ℝ} (hc : 0<c) (hc' : c≤1/2) (hδ : 0<δ) {p : (Fin n → ℝ) × ℝ}
    (hp : p ∈ suspendedCross n) (ht : 0≤p.2) :
    slide c δ p = (c • p.1,1-c+c*p.2) := by
  have hc1 : c≤1 := by linarith
  have h := height_mem hp
  have eq := shiftHeight_upper hc1 hδ ht h.2
  change l1Norm p.1 + |p.2| = 1 at hp
  have hn : 0≤1-c+c*p.2 := by linarith [mul_nonneg hc.le ht]
  simp only [slide,eq,abs_of_nonneg ht,abs_of_nonneg hn,Prod.mk.injEq,and_true]
  apply moveSection_of_linear
  intro u hu
  have hmul := mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hu.2)
  rw [abs_of_nonneg ht] at hp
  unfold moveMass
  exact max_eq_left ((min_le_right _ _).trans (by nlinarith [congrArg (fun v : ℝ => c*v) hp]))

theorem slide_fixed {c δ : ℝ} (hc : 0<c) (hc1 : c≤1) (hδ : 0<δ) {p : (Fin n → ℝ) × ℝ}
    (ht : p.2≤ -δ) : slide c δ p = p := by
  rw [slide,shiftHeight_fixed hc1 hδ ht,sub_self]
  have e : moveSection c 0 p.1 = (1:ℝ) • p.1 := by
    apply moveSection_of_linear
    intro u hu
    have hh := mul_nonneg (sub_nonneg.2 hc1) hu.1
    rw [moveMass_of_bounds (by nlinarith) ((le_div_iff₀ hc).2 (by nlinarith))]; ring
  rw [e,one_smul]

theorem isPLOn_slide (c δ : ℝ) : TauCeti.IsPLOn (@slide n c δ) univ := by
  have ht := isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap univ
  have hx := isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap univ
  have hT := isPLOn_shiftHeight ht c δ
  have ha := isPLOn_add ((isPLOn_abs univ).comp ht (mapsTo_univ _ _))
    (isPLOn_neg ((isPLOn_abs univ).comp hT (mapsTo_univ _ _)))
  refine ((isPLOn_moveSection ha hx c).prodMk hT).congr ?_
  intro z _
  simp [slide,sub_eq_add_neg]

end TopComb.MW.LML.MarkedFace
