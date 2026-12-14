module

public import TopComb.MassPartition.MomentCurve.ReferenceKCount

/-!
# The reference map is locally injective at its zeros

Let `y` be a zero of the reference map `refMapK a b` in the slice `sliceK ℓ`, so that its
polynomials `binVal yᵢ` have the zero structure `GrayZeros` of arXiv:1509.02959, Lemma 4.2. Near
`y` (on `binNbhd a b y`: the polynomials keep their signs at the midpoints of the gaps of the
dyadic subdivisions of the intervals) and in the slice:

* `GrayZeros.exists_rootMap`: every polynomial `binVal xᵢ` has exactly one root in the window
  around each dyadic root of `binVal yᵢ`, the points `0, …, ℓ − 1` for `i = 0`, and no other
  root (intermediate values and the degree bound `d`);
* `GrayZeros.measureReal_signRegion_cutPts`: the roots of `x` in `I_l` cut `I_l` into `2^k`
  gaps, and the sign region of the column `c` of the sign matrix of `y` is the gap `c`
  (`measureReal_signRegion_of_gaps`);
* `refMapK_locInj`: hence the value of the reference map at `x` determines the cut points, the
  roots of the polynomials, and `x`: the reference map is injective on `U ∩ sliceK ℓ` for a
  neighbourhood `U` of `y`. This is the injectivity part of the local homeomorphism at the zeros
  of the reference map used in the proof of arXiv:1509.02959, Theorem 1.4.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory Topology
open TopComb.Products TopComb.GrayCode TopComb.Hyperoctahedral

namespace TopComb.MassPartition

variable {d j k : ℕ}

/-! ### Sign regions between cut points -/

/-- **Sign regions between cut points.** If `s = ρ₀ ≤ ρ₁ ≤ … ≤ ρ_{2^k} = t` and every gap
`(ρ_c, ρ_{c+1})` lies in the region of the sign pattern `B_c`, for pairwise distinct `B_c`, then
the region of `B_c` has length `ρ_{c+1} − ρ_c`. -/
theorem measureReal_signRegion_of_gaps {P : Fin k → ℝ[X]} {s t : ℝ} (ρ : ℕ → ℝ)
    (hmono : ∀ c < 2 ^ k, ρ c ≤ ρ (c + 1)) (h0 : ρ 0 = s) (hN : ρ (2 ^ k) = t)
    {B : Fin (2 ^ k) → Fin k → ZMod 2} (hB : Function.Injective B)
    (hsub : ∀ c : Fin (2 ^ k), Set.Ioo (ρ c) (ρ (c + 1)) ⊆ signRegion P s t (B c))
    (c : Fin (2 ^ k)) : volume.real (signRegion P s t (B c)) = ρ (c + 1) - ρ c := by
  classical
  have hbij : Function.Bijective B :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hB, by simp [ZMod.card]⟩
  have hlow : ∀ c : Fin (2 ^ k), ρ (c + 1) - ρ c ≤ volume.real (signRegion P s t (B c)) := by
    intro c
    rw [← Real.volume_real_Ioo_of_le (hmono c c.isLt)]
    exact measureReal_mono (hsub c) (volume_signRegion_ne_top P s t _)
  have htel : ∑ c : Fin (2 ^ k), (ρ (c + 1) - ρ c) = t - s := by
    rw [Fin.sum_univ_eq_sum_range (fun c => ρ (c + 1) - ρ c), Finset.sum_range_sub, hN, h0]
  have hst : s ≤ t := by
    rw [← sub_nonneg, ← htel]
    exact Finset.sum_nonneg fun c _ => sub_nonneg.mpr (hmono c c.isLt)
  have hsum : ∑ c : Fin (2 ^ k), volume.real (signRegion P s t (B c)) ≤ t - s := by
    rw [hbij.sum_comp (fun β => volume.real (signRegion P s t β)),
      ← measureReal_iUnion_fintype (fun β γ h => disjoint_signRegion P s t h)
        (measurableSet_signRegion P s t) fun γ => volume_signRegion_ne_top P s t γ,
      ← Real.volume_real_Ioo_of_le hst]
    exact measureReal_mono (Set.iUnion_subset fun γ => signRegion_subset P s t γ)
      measure_Ioo_lt_top.ne
  by_contra hne
  have := Finset.sum_lt_sum (fun c _ => hlow c)
    ⟨c, mem_univ _, lt_of_le_of_ne (hlow c) (Ne.symm hne)⟩
  linarith

/-! ### Windows around the dyadic points -/

section Windows

variable {s t : ℝ}

theorem dyadicMid_lt_dyadicMid_iff (hst : s < t) {c c' : ℕ} :
    dyadicMid s t k c < dyadicMid s t k c' ↔ c < c' := by
  have hL : 0 < (t - s) / 2 ^ (k + 1) := by have := sub_pos.mpr hst; positivity
  simp only [dyadicMid, mul_div_assoc, add_lt_add_iff_left]
  rw [mul_lt_mul_iff_left₀ hL]
  constructor
  · intro h
    have : (c : ℝ) < c' := by linarith
    exact_mod_cast this
  · intro h
    have : (c : ℝ) < c' := by exact_mod_cast h
    linarith

/-- The window `(m_{c−1}, m_c)` around the dyadic point `c` of `[s, t]`, between the midpoints of
the gaps `c − 1` and `c`. -/
def dyadicWindow (s t : ℝ) (k c : ℕ) : Set ℝ :=
  Set.Ioo (dyadicMid s t k (c - 1)) (dyadicMid s t k c)

theorem dyadicWindow_subset (hst : s < t) {c : ℕ} (h0 : 0 < c) (hc : c < 2 ^ k) :
    dyadicWindow s t k c ⊆ Set.Ioo s t := fun _ hz =>
  ⟨(dyadicMid_mem_Ioo (k := k) hst (show c - 1 < 2 ^ k by omega)).1.trans hz.1,
    hz.2.trans (dyadicMid_mem_Ioo hst hc).2⟩

theorem eq_of_mem_dyadicWindow (hst : s < t) {c c' : ℕ} (h0 : 0 < c) (h0' : 0 < c') {z : ℝ}
    (hz : z ∈ dyadicWindow s t k c) (hz' : z ∈ dyadicWindow s t k c') : c = c' := by
  have h1 := (dyadicMid_lt_dyadicMid_iff hst).mp (hz.1.trans hz'.2)
  have h2 := (dyadicMid_lt_dyadicMid_iff hst).mp (hz'.1.trans hz.2)
  omega

end Windows

/-- A polynomial with values of opposite signs at `s ≤ t` has a root in `(s, t)`. -/
theorem exists_eval_eq_zero_of_mul_neg {P : ℝ[X]} {s t : ℝ} (hst : s ≤ t)
    (h : P.eval s * P.eval t < 0) : ∃ z ∈ Set.Ioo s t, P.eval z = 0 := by
  by_contra hno
  push Not at hno
  refine (eval_mul_pos_of_forall_ne hst fun z hz h0 => ?_).not_gt h
  obtain rfl | h1 := eq_or_lt_of_le hz.1
  · simp [h0] at h
  obtain rfl | h2 := eq_or_lt_of_le hz.2
  · simp [h0] at h
  exact hno z ⟨h1, h2⟩ h0

/-! ### Roots near a zero of the reference map -/

/-- The polynomials `binVal xᵢ` of a tuple of hyperplanes. -/
abbrev binPolys (x : Fin k → Examples.Sphere d) : Fin k → ℝ[X] :=
  fun i => binVal (x i : EuclideanSpace ℝ (Fin (d + 1)))

/-- The tuples whose polynomials have the signs of those of `y` at the midpoints of the gaps of
the dyadic subdivisions of the intervals `[a_l, b_l]` into `2^k` pieces. -/
def binNbhd (a b : Fin j → ℝ) (y : Fin k → Examples.Sphere d) :
    Set (Fin k → Examples.Sphere d) :=
  {x | ∀ i l (c : Fin (2 ^ k)), 0 < (binPolys x i).eval (dyadicMid (a l) (b l) k c) *
    (binPolys y i).eval (dyadicMid (a l) (b l) k c)}

theorem isOpen_binNbhd (a b : Fin j → ℝ) (y : Fin k → Examples.Sphere d) :
    IsOpen (binNbhd a b y) := by
  simp only [binNbhd, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
    isOpen_iInter_of_finite fun c => isOpen_lt continuous_const ?_
  exact ((continuous_eval_binVal _).comp
    (continuous_subtype_val.comp (continuous_apply i))).mul continuous_const

theorem natPtSet_le_of_lt {a : Fin j → ℝ} {ℓ : ℕ} (ha : ∀ l, (ℓ : ℝ) < a l) :
    ∀ z ∈ natPtSet ℓ, ∀ l, z ≤ a l := by
  intro z hz l
  obtain ⟨n, hn, rfl⟩ := mem_natPtSet.mp hz
  have : (n : ℝ) < ℓ := by exact_mod_cast hn
  linarith [ha l]

/-- On the slice, the polynomial of `x₀` vanishes at `0, 1, …, ℓ − 1`. -/
theorem eval_natPtSet_of_mem_sliceK {ℓ : Fin d} {x : Fin (k + 1) → Examples.Sphere d}
    (hx : x ∈ sliceK ℓ) : ∀ z ∈ natPtSet ℓ, (binPolys x 0).eval z = 0 := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := mem_natPtSet.mp hz
  exact (forall_eval_binVal_eq_zero_iff _ (by have := ℓ.isLt; omega)).mpr
    (fun m hm => hx m (Fin.lt_def.mpr hm)) n hn

namespace GrayZeros

variable {a b : Fin j → ℝ} {Q : Finset ℝ} {r₀ : Fin k} {x y : Fin k → Examples.Sphere d}

theorem mem_binNbhd_self (hG : GrayZeros (binPolys y) a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) : y ∈ binNbhd a b y :=
  fun i l c => mul_self_pos.mpr (hG.eval_dyadicMid_ne_zero hI hQa l c.isLt i)

/-- Near `y`, the polynomial `binVal xᵢ` has a root in the window around every dyadic root of
`binVal yᵢ`. -/
theorem exists_root_mem_dyadicWindow (hG : GrayZeros (binPolys y) a b Q r₀ d)
    (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hx : x ∈ binNbhd a b y) {i : Fin k}
    {l : Fin j} {c : ℕ} (h0 : 0 < c) (hc : c < 2 ^ k)
    (hy : (binPolys y i).eval (dyadicPt (a l) (b l) k c) = 0) :
    ∃ w ∈ dyadicWindow (a l) (b l) k c, (binPolys x i).eval w = 0 := by
  have hst := hI.lt l
  have hc' : c - 1 < 2 ^ k := by omega
  have hc1 : (⟨c - 1, hc'⟩ : Fin (2 ^ k)).1 + 1 < 2 ^ k := by simp; omega
  have hiff := hG.signMatrix_succ_eq_iff hI hQa l ⟨c - 1, hc'⟩ hc1 i
  have hne : signMatrix (binPolys y) a b l ⟨c - 1, hc'⟩ i ≠
      signMatrix (binPolys y) a b l ⟨c - 1 + 1, hc1⟩ i := fun h =>
    hiff.mp h (by simpa [show c - 1 + 1 = c by omega] using hy)
  simp only [signMatrix, signVec] at hne
  rw [show c - 1 + 1 = c by omega] at hne
  set m₁ := dyadicMid (a l) (b l) k (c - 1)
  set m₂ := dyadicMid (a l) (b l) k c
  have hy₁ := hG.eval_dyadicMid_ne_zero hI hQa l hc' i
  have hy₂ := hG.eval_dyadicMid_ne_zero hI hQa l hc i
  have hyneg := (signBit_ne_iff_mul_neg hy₁ hy₂).mp hne
  have hx₁ := hx i l ⟨c - 1, hc'⟩
  have hx₂ := hx i l ⟨c, hc⟩
  simp only at hx₁ hx₂
  have hprod := mul_pos hx₁ hx₂
  have e : (binPolys x i).eval m₁ * (binPolys y i).eval m₁ *
      ((binPolys x i).eval m₂ * (binPolys y i).eval m₂) =
      (binPolys x i).eval m₁ * (binPolys x i).eval m₂ *
        ((binPolys y i).eval m₁ * (binPolys y i).eval m₂) := by ring
  rw [e] at hprod
  have hxneg := neg_of_mul_pos_left hprod hyneg.le
  have hle : m₁ ≤ m₂ := ((dyadicMid_lt_dyadicMid_iff hst).mpr (by omega)).le
  exact exists_eval_eq_zero_of_mul_neg hle hxneg

/-- **The roots near `y`.** Near `y`, on the tuples whose polynomial `binVal x_{r₀}` vanishes on
`Q`, the roots of `binVal xᵢ` correspond to those of `binVal yᵢ`: a root `z ∈ Q` stays, and a
dyadic root moves inside its window. In particular `binVal xᵢ` has `d` distinct roots. -/
theorem exists_rootMap (hG : GrayZeros (binPolys y) a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hx : x ∈ binNbhd a b y)
    (hxQ : ∀ z ∈ Q, (binPolys x r₀).eval z = 0) (i : Fin k) :
    ∃ w : ℝ → ℝ, (∀ z, (binPolys y i).eval z = 0 →
        (binPolys x i).eval (w z) = 0 ∧ (z ∈ Q → w z = z) ∧
        ∀ l c, 0 < c → c < 2 ^ k → z = dyadicPt (a l) (b l) k c →
          w z ∈ dyadicWindow (a l) (b l) k c) ∧
      (∀ v, (binPolys x i).eval v = 0 → ∃ z, (binPolys y i).eval z = 0 ∧ v = w z) ∧
      (binPolys x i).roots.toFinset.card = d := by
  classical
  have hspec : ∀ z, ∃ w, (binPolys y i).eval z = 0 →
      ((binPolys x i).eval w = 0 ∧ (z ∈ Q → w = z) ∧
        ∀ l c, 0 < c → c < 2 ^ k → z = dyadicPt (a l) (b l) k c →
          w ∈ dyadicWindow (a l) (b l) k c) := by
    intro z
    by_cases hz : (binPolys y i).eval z = 0
    swap
    · exact ⟨0, fun h => absurd h hz⟩
    rcases hG.root_cases i z hz with ⟨l, c, hc0, hc, rfl⟩ | ⟨rfl, hzQ⟩
    · obtain ⟨w, hw, hw0⟩ := hG.exists_root_mem_dyadicWindow hI hQa hx hc0 hc hz
      refine ⟨w, fun _ => ⟨hw0, fun hQ => ?_, fun l' c' hc0' hc' he => ?_⟩⟩
      · exact absurd (hQa _ hQ l) (not_le.mpr (dyadicPt_mem_Ioo (hI.lt l) hc0 hc).1)
      · have hl : l = l' := hI.eq_of_mem (dyadicPt_mem_Ioo (hI.lt l) hc0 hc)
          (he ▸ dyadicPt_mem_Ioo (hI.lt l') hc0' hc')
        subst hl
        have := dyadicPt_injective (k := k) (hI.lt l) he
        subst this
        exact hw
    · refine ⟨z, fun _ => ⟨hxQ z hzQ, fun _ => rfl, fun l c hc0 hc he => ?_⟩⟩
      exact absurd (hQa z hzQ l) (not_le.mpr (he ▸ dyadicPt_mem_Ioo (hI.lt l) hc0 hc).1)
  choose w hw using hspec
  set Ry := (binPolys y i).roots.toFinset with hRy
  set Rx := (binPolys x i).roots.toFinset with hRx
  have hmemy : ∀ z, z ∈ Ry ↔ (binPolys y i).eval z = 0 := fun z => by
    rw [hRy, Multiset.mem_toFinset, mem_roots (hG.ne_zero i), IsRoot.def]
  have hmemx : ∀ z, z ∈ Rx ↔ (binPolys x i).eval z = 0 := fun z => by
    rw [hRx, Multiset.mem_toFinset, mem_roots (binVal_ne_zero _), IsRoot.def]
  have hinj : Set.InjOn w Ry := by
    intro z₁ hz₁ z₂ hz₂ he
    rw [Finset.mem_coe, hmemy] at hz₁ hz₂
    rcases hG.root_cases i z₁ hz₁ with ⟨l₁, c₁, h₁, hc₁, rfl⟩ | ⟨-, hQ₁⟩ <;>
      rcases hG.root_cases i z₂ hz₂ with ⟨l₂, c₂, h₂, hc₂, rfl⟩ | ⟨-, hQ₂⟩
    · have hw₁ := (hw _ hz₁).2.2 l₁ c₁ h₁ hc₁ rfl
      have hw₂ := (hw _ hz₂).2.2 l₂ c₂ h₂ hc₂ rfl
      rw [he] at hw₁
      have hl := hI.eq_of_mem (dyadicWindow_subset (hI.lt l₁) h₁ hc₁ hw₁)
        (dyadicWindow_subset (hI.lt l₂) h₂ hc₂ hw₂)
      subst hl
      rw [eq_of_mem_dyadicWindow (hI.lt l₁) h₁ h₂ hw₁ hw₂]
    · have hw₁ := (hw _ hz₁).2.2 l₁ c₁ h₁ hc₁ rfl
      rw [he, (hw _ hz₂).2.1 hQ₂] at hw₁
      exact absurd (hQa _ hQ₂ l₁) (not_le.mpr (dyadicWindow_subset (hI.lt l₁) h₁ hc₁ hw₁).1)
    · have hw₂ := (hw _ hz₂).2.2 l₂ c₂ h₂ hc₂ rfl
      rw [← he, (hw _ hz₁).2.1 hQ₁] at hw₂
      exact absurd (hQa _ hQ₁ l₂) (not_le.mpr (dyadicWindow_subset (hI.lt l₂) h₂ hc₂ hw₂).1)
    · rwa [(hw _ hz₁).2.1 hQ₁, (hw _ hz₂).2.1 hQ₂] at he
  have hsub : Ry.image w ⊆ Rx := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact (hmemx _).mpr (hw z ((hmemy z).mp hz)).1
  have hcardx : Rx.card ≤ d :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_binVal_le _))
  have hcardim : (Ry.image w).card = d := by
    rw [Finset.card_image_of_injOn hinj]
    exact hG.card_roots i
  have heq : Ry.image w = Rx := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨w, fun z hz => hw z hz, fun v hv => ?_, by rw [← heq, hcardim]⟩
  have hv' : v ∈ Ry.image w := by rw [heq]; exact (hmemx v).mpr hv
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv'
  exact ⟨z, (hmemy z).mp hz, rfl⟩

/-- Near `y`, a root of `binVal xᵢ` in `I_l` lies in the window of a dyadic root of `binVal yᵢ`. -/
theorem exists_dyadicWindow_of_root (hG : GrayZeros (binPolys y) a b Q r₀ d)
    (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hx : x ∈ binNbhd a b y)
    (hxQ : ∀ z ∈ Q, (binPolys x r₀).eval z = 0) {i : Fin k} {l : Fin j} {v : ℝ}
    (hv : (binPolys x i).eval v = 0) (hvI : v ∈ Set.Ioo (a l) (b l)) :
    ∃ c, 0 < c ∧ c < 2 ^ k ∧ (binPolys y i).eval (dyadicPt (a l) (b l) k c) = 0 ∧
      v ∈ dyadicWindow (a l) (b l) k c := by
  obtain ⟨w, hw, hsurj, -⟩ := hG.exists_rootMap hI hQa hx hxQ i
  obtain ⟨z, hz, rfl⟩ := hsurj v hv
  rcases hG.root_cases i z hz with ⟨l', c, h0, hc, rfl⟩ | ⟨-, hQ⟩
  · have hw' := (hw _ hz).2.2 l' c h0 hc rfl
    have hl := hI.eq_of_mem hvI (dyadicWindow_subset (hI.lt l') h0 hc hw')
    subst hl
    exact ⟨c, h0, hc, hz, hw'⟩
  · rw [(hw _ hz).2.1 hQ] at hvI
    exact absurd (hQa _ hQ l) (not_le.mpr hvI.1)

/-- Near `y`, every window contains at most one root of the polynomials `binVal xᵢ`. -/
theorem eq_of_root_mem_dyadicWindow (hG : GrayZeros (binPolys y) a b Q r₀ d)
    (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hx : x ∈ binNbhd a b y)
    (hxQ : ∀ z ∈ Q, (binPolys x r₀).eval z = 0) {i i' : Fin k} {v v' : ℝ}
    (hv : (binPolys x i).eval v = 0) (hv' : (binPolys x i').eval v' = 0) {l : Fin j} {c : ℕ}
    (h0 : 0 < c) (hc : c < 2 ^ k) (hw : v ∈ dyadicWindow (a l) (b l) k c)
    (hw' : v' ∈ dyadicWindow (a l) (b l) k c) : v = v' := by
  have hst := hI.lt l
  obtain ⟨c₁, h₁, hc₁, hy₁, hw₁⟩ :=
    hG.exists_dyadicWindow_of_root hI hQa hx hxQ hv (dyadicWindow_subset hst h0 hc hw)
  obtain ⟨c₂, h₂, hc₂, hy₂, hw₂⟩ :=
    hG.exists_dyadicWindow_of_root hI hQa hx hxQ hv' (dyadicWindow_subset hst h0 hc hw')
  have e₁ : c₁ = c := eq_of_mem_dyadicWindow hst h₁ h0 hw₁ hw
  have e₂ : c₂ = c := eq_of_mem_dyadicWindow hst h₂ h0 hw₂ hw'
  rw [e₁] at hy₁
  rw [e₂] at hy₂
  have hii := hG.root_unique i i' _ hy₁ hy₂
  subst hii
  obtain ⟨w, hwspec, hsurj, -⟩ := hG.exists_rootMap hI hQa hx hxQ i
  have key : ∀ z, (binPolys y i).eval z = 0 → w z ∈ dyadicWindow (a l) (b l) k c →
      z = dyadicPt (a l) (b l) k c := by
    intro z hz hwz
    rcases hG.root_cases i z hz with ⟨l', c', h0', hc', rfl⟩ | ⟨-, hQ⟩
    · have hw'' := (hwspec _ hz).2.2 l' c' h0' hc' rfl
      have hl := hI.eq_of_mem (dyadicWindow_subset hst h0 hc hwz)
        (dyadicWindow_subset (hI.lt l') h0' hc' hw'')
      subst hl
      rw [eq_of_mem_dyadicWindow hst h0' h0 hw'' hwz]
    · rw [(hwspec _ hz).2.1 hQ] at hwz
      exact absurd (hQa _ hQ l) (not_le.mpr (dyadicWindow_subset hst h0 hc hwz).1)
  obtain ⟨z, hz, rfl⟩ := hsurj v hv
  obtain ⟨z', hz', rfl⟩ := hsurj v' hv'
  rw [key z hz hw, key z' hz' hw']

/-- **Cut points.** Near `y`, every window of `I_l` contains a root of one of the polynomials
`binVal xᵢ`; with `ρ₀ = a_l` and `ρ_{2^k} = b_l` these roots are the cut points of `I_l`. -/
theorem exists_cutPts (hG : GrayZeros (binPolys y) a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hx : x ∈ binNbhd a b y) (l : Fin j) :
    ∃ ρ : ℕ → ℝ, ρ 0 = a l ∧ ρ (2 ^ k) = b l ∧
      ∀ c, 0 < c → c < 2 ^ k →
        ρ c ∈ dyadicWindow (a l) (b l) k c ∧ ∃ i, (binPolys x i).eval (ρ c) = 0 := by
  have hpos := Nat.two_pow_pos k
  have : ∀ c : ℕ, ∃ v : ℝ, (c = 0 → v = a l) ∧ (2 ^ k ≤ c → v = b l) ∧
      (0 < c → c < 2 ^ k →
        v ∈ dyadicWindow (a l) (b l) k c ∧ ∃ i, (binPolys x i).eval v = 0) := by
    intro c
    by_cases h0 : c = 0
    · exact ⟨a l, fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    by_cases hc : 2 ^ k ≤ c
    · exact ⟨b l, fun h => absurd h h0, fun _ => rfl, fun _ h => absurd h (by omega)⟩
    push Not at hc
    obtain ⟨i, hi⟩ := hG.dyadic_root l c (Nat.pos_of_ne_zero h0) hc
    obtain ⟨w, hw, hw0⟩ := hG.exists_root_mem_dyadicWindow hI hQa hx (Nat.pos_of_ne_zero h0) hc hi
    exact ⟨w, fun h => absurd h h0, fun h => absurd h (by omega), fun _ _ => ⟨hw, i, hw0⟩⟩
  choose ρ hρ using this
  exact ⟨ρ, (hρ 0).1 rfl, (hρ _).2.1 le_rfl, fun c h0 hc => (hρ c).2.2 h0 hc⟩

/-- **The sign regions near `y`.** The region of the column `c` of the sign matrix of `y` in `I_l`
is the gap between the cut points `c` and `c + 1` of `x`. -/
theorem measureReal_signRegion_cutPts (hG : GrayZeros (binPolys y) a b Q r₀ d)
    (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l)
    (hinj : ∀ l, Function.Injective (signMatrix (binPolys y) a b l)) (hx : x ∈ binNbhd a b y)
    (hxQ : ∀ z ∈ Q, (binPolys x r₀).eval z = 0) {l : Fin j} {ρ : ℕ → ℝ} (hρ0 : ρ 0 = a l)
    (hρN : ρ (2 ^ k) = b l)
    (hρ : ∀ c, 0 < c → c < 2 ^ k →
      ρ c ∈ dyadicWindow (a l) (b l) k c ∧ ∃ i, (binPolys x i).eval (ρ c) = 0)
    (c : Fin (2 ^ k)) :
    volume.real (signRegion (binPolys x) (a l) (b l) (signMatrix (binPolys y) a b l c)) =
      ρ (c + 1) - ρ c := by
  have hst := hI.lt l
  set m : ℕ → ℝ := fun c => dyadicMid (a l) (b l) k c with hm
  have hlt : ∀ c < 2 ^ k, ρ c < m c ∧ m c < ρ (c + 1) := by
    intro c hc
    constructor
    · rcases Nat.eq_zero_or_pos c with rfl | h0
      · rw [hρ0]; exact (dyadicMid_mem_Ioo hst hc).1
      · exact (hρ c h0 hc).1.2
    · by_cases hc' : c + 1 = 2 ^ k
      · rw [hc', hρN]; exact (dyadicMid_mem_Ioo hst hc).2
      · have := (hρ (c + 1) (Nat.succ_pos c) (by omega)).1.1
        simpa using this
  have hsm : StrictMonoOn ρ (Set.Iic (2 ^ k)) :=
    strictMonoOn_Iic_of_lt_succ fun c hc => by
      rw [Order.succ_eq_add_one]
      exact (hlt c hc).1.trans (hlt c hc).2
  have hroot : ∀ i v, (binPolys x i).eval v = 0 → v ∈ Set.Ioo (a l) (b l) →
      ∃ c', 0 < c' ∧ c' < 2 ^ k ∧ v = ρ c' := by
    intro i v hv hvI
    obtain ⟨c', h0, hc', -, hw⟩ := hG.exists_dyadicWindow_of_root hI hQa hx hxQ hv hvI
    obtain ⟨hρw, i', hi'⟩ := hρ c' h0 hc'
    exact ⟨c', h0, hc', hG.eq_of_root_mem_dyadicWindow hI hQa hx hxQ hv hi' h0 hc' hw hρw⟩
  have hsub : ∀ c : Fin (2 ^ k), Set.Ioo (ρ c) (ρ (c + 1)) ⊆
      signRegion (binPolys x) (a l) (b l) (signMatrix (binPolys y) a b l c) := by
    intro c u hu
    have hc := c.isLt
    have ha : a l ≤ ρ c := by
      rw [← hρ0]
      exact hsm.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr hc.le)
        (Nat.zero_le _)
    have hb : ρ (c + 1) ≤ b l := by
      rw [← hρN]
      exact hsm.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega)
    have hnz : ∀ i, ∀ z ∈ Set.Ioo (ρ c) (ρ (c + 1)), (binPolys x i).eval z ≠ 0 := by
      intro i z hz h0
      obtain ⟨c', -, hc', rfl⟩ := hroot i z h0 ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
      have h1 := (hsm.lt_iff_lt (Set.mem_Iic.mpr hc.le) (Set.mem_Iic.mpr hc'.le)).mp hz.1
      have h2 := (hsm.lt_iff_lt (Set.mem_Iic.mpr hc'.le) (Set.mem_Iic.mpr (by omega))).mp hz.2
      omega
    have huI : u ∈ Set.Ioo (a l) (b l) := ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩
    have hmc := hlt c hc
    have hsv : signVec (binPolys x) u = signVec (binPolys x) (m c) := by
      rcases le_total u (m c) with h | h
      · exact signVec_eq_of_forall_ne h fun i z hz => hnz i z ⟨hu.1.trans_le hz.1,
          hz.2.trans_lt hmc.2⟩
      · exact (signVec_eq_of_forall_ne h fun i z hz => hnz i z ⟨hmc.1.trans_le hz.1,
          hz.2.trans_lt hu.2⟩).symm
    refine (mem_signRegion_iff huI fun i => hnz i u hu).mpr (hsv.trans (funext fun i => ?_))
    have hpos := hx i l c
    exact (signBit_eq_iff_mul_pos (left_ne_zero_of_mul hpos.ne')
      (right_ne_zero_of_mul hpos.ne')).mpr hpos
  exact measureReal_signRegion_of_gaps ρ (fun c hc => ((hlt c hc).1.trans (hlt c hc).2).le)
    hρ0 hρN (hinj l) hsub c

/-- **The roots near `y` are the cut points.** -/
theorem eval_eq_zero_iff_cutPts (hG : GrayZeros (binPolys y) a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hx : x ∈ binNbhd a b y)
    (hxQ : ∀ z ∈ Q, (binPolys x r₀).eval z = 0) {ρ : Fin j → ℕ → ℝ}
    (hρ : ∀ l c, 0 < c → c < 2 ^ k →
      ρ l c ∈ dyadicWindow (a l) (b l) k c ∧ ∃ i, (binPolys x i).eval (ρ l c) = 0)
    (i : Fin k) (v : ℝ) :
    (binPolys x i).eval v = 0 ↔ (i = r₀ ∧ v ∈ Q) ∨ ∃ l c, 0 < c ∧ c < 2 ^ k ∧
      (binPolys y i).eval (dyadicPt (a l) (b l) k c) = 0 ∧ v = ρ l c := by
  constructor
  · intro hv
    obtain ⟨w, hw, hsurj, -⟩ := hG.exists_rootMap hI hQa hx hxQ i
    obtain ⟨z, hz, rfl⟩ := hsurj v hv
    rcases hG.root_cases i z hz with ⟨l, c, h0, hc, rfl⟩ | ⟨hi, hQ⟩
    · have hwz := (hw _ hz).2.2 l c h0 hc rfl
      obtain ⟨hρw, i', hi'⟩ := hρ l c h0 hc
      exact Or.inr ⟨l, c, h0, hc, hz,
        hG.eq_of_root_mem_dyadicWindow hI hQa hx hxQ hv hi' h0 hc hwz hρw⟩
    · rw [(hw _ hz).2.1 hQ]
      exact Or.inl ⟨hi, hQ⟩
  · rintro (⟨rfl, hQ⟩ | ⟨l, c, h0, hc, hy, rfl⟩)
    · exact hxQ v hQ
    · obtain ⟨hρw, i', hi'⟩ := hρ l c h0 hc
      obtain ⟨c', h0', -, hy', hw'⟩ :=
        hG.exists_dyadicWindow_of_root hI hQa hx hxQ hi' (dyadicWindow_subset (hI.lt l) h0 hc hρw)
      have e : c' = c := eq_of_mem_dyadicWindow (hI.lt l) h0' h0 hw' hρw
      subst e
      rwa [hG.root_unique i i' _ hy hy']

end GrayZeros

/-- Two hyperplanes whose polynomials have the same `d` distinct roots and the same sign at some
point are equal. -/
theorem eq_of_eval_binVal_eq_zero_iff {u v : Examples.Sphere d}
    (h : ∀ z, (binVal (u : EuclideanSpace ℝ (Fin (d + 1)))).eval z = 0 ↔
      (binVal (v : EuclideanSpace ℝ (Fin (d + 1)))).eval z = 0)
    (hcard : (binVal (u : EuclideanSpace ℝ (Fin (d + 1)))).roots.toFinset.card = d) {t : ℝ}
    (ht : 0 < (binVal (u : EuclideanSpace ℝ (Fin (d + 1)))).eval t *
      (binVal (v : EuclideanSpace ℝ (Fin (d + 1)))).eval t) : u = v := by
  set P := binVal (u : EuclideanSpace ℝ (Fin (d + 1))) with hP
  set P' := binVal (v : EuclideanSpace ℝ (Fin (d + 1))) with hP'
  have hP0 : P ≠ 0 := binVal_ne_zero u
  have hP'0 : P' ≠ 0 := binVal_ne_zero v
  have hR : P.roots.toFinset = P'.roots.toFinset := by
    ext z
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hP0, mem_roots hP'0, IsRoot.def,
      IsRoot.def, h z]
  have hfac : ∀ R : ℝ[X], R ≠ 0 → R.natDegree ≤ d → R.roots.toFinset.card = d →
      ∃ c : ℝ, c ≠ 0 ∧ R = C c * rootPoly R.roots.toFinset := fun R hR0 hRd hRc => by
    have h1 := Multiset.toFinset_card_le R.roots
    have h2 := card_roots' R
    exact ⟨_, leadingCoeff_ne_zero.mpr hR0, eq_C_mul_rootPoly (by omega) (by omega)⟩
  obtain ⟨c, hc, e₁⟩ := hfac P hP0 (natDegree_binVal_le _) hcard
  obtain ⟨c', hc', e₂⟩ := hfac P' hP'0 (natDegree_binVal_le _) (hR ▸ hcard)
  rw [← hR] at e₂
  set R := rootPoly P.roots.toFinset
  have key : binVal ((c' / c) • (u : EuclideanSpace ℝ (Fin (d + 1)))) = P' := by
    rw [binVal_smul, ← hP, smul_eq_C_mul, e₁, e₂, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hc]
  have hv := binVal_injective key
  have hnorm : |c' / c| = 1 := by
    have := congrArg norm hv
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v,
      mul_one] at this
    exact this
  have hev : P'.eval t = c' / c * P.eval t := by
    rw [← key, binVal_smul, eval_smul, smul_eq_mul, ← hP]
  rw [hev] at ht
  have hpos : 0 < c' / c := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_self_nonneg (P.eval t)]
  have h1 : c' / c = 1 := by rw [← abs_of_pos hpos]; exact hnorm
  rw [h1, one_smul] at hv
  exact Subtype.ext hv

/-! ### Local injectivity -/

variable {ℓ : Fin d} {a b : Fin j → ℝ}

theorem measureReal_signRegion_eq_of_refMapK_eq (hab : ∀ l, a l < b l)
    {x x' : Fin k → Examples.Sphere d} (h : refMapK a b x = refMapK a b x') (l : Fin j)
    (β : Fin k → ZMod 2) :
    volume.real (signRegion (binPolys x) (a l) (b l) β) =
      volume.real (signRegion (binPolys x') (a l) (b l) β) := by
  have e := congrFun (congrFun h l) β
  simp only [refMapK, testMap, sub_left_inj] at e
  rw [refMass, measureReal_intervalMass_orthant _ (hab l),
    measureReal_intervalMass_orthant _ (hab l), valPoly_binTuple, valPoly_binTuple] at e
  exact (div_left_inj₀ (sub_pos.mpr (hab l)).ne').mp e

/-- **Local injectivity at the zeros** of the reference map: near a zero `y` in the slice, the
reference map is injective on the slice. -/
theorem refMapK_locInj (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) {y : Fin (k + 1) → Examples.Sphere d}
    (hy : y ∈ sliceK ℓ) (h0 : refMapK a b y = 0) :
    ∃ U ∈ 𝓝 y, Set.InjOn (refMapK a b) (U ∩ sliceK ℓ) := by
  obtain ⟨hG, hinj⟩ := grayZeros_of_refMapK_eq_zero hI ha hd hy h0
  have hQa := natPtSet_le_of_lt (a := a) ha
  have hj := one_le_j_of_dim hd
  refine ⟨binNbhd a b y, (isOpen_binNbhd a b y).mem_nhds (hG.mem_binNbhd_self hI hQa), ?_⟩
  rintro x ⟨hx, hxs⟩ x' ⟨hx', hxs'⟩ he
  have hxQ := eval_natPtSet_of_mem_sliceK hxs
  have hxQ' := eval_natPtSet_of_mem_sliceK hxs'
  choose ρ hρ0 hρN hρ using fun l => hG.exists_cutPts hI hQa hx l
  choose ρ' hρ0' hρN' hρ' using fun l => hG.exists_cutPts hI hQa hx' l
  have hρeq : ∀ l c, c ≤ 2 ^ (k + 1) → ρ l c = ρ' l c := by
    intro l c
    induction c with
    | zero => intro _; rw [hρ0, hρ0']
    | succ c ih =>
      intro hc
      have h1 := hG.measureReal_signRegion_cutPts hI hQa hinj hx hxQ (hρ0 l) (hρN l) (hρ l)
        ⟨c, by omega⟩
      have h2 := hG.measureReal_signRegion_cutPts hI hQa hinj hx' hxQ' (hρ0' l) (hρN' l) (hρ' l)
        ⟨c, by omega⟩
      rw [measureReal_signRegion_eq_of_refMapK_eq hI.lt he] at h1
      simp only at h1 h2
      linarith [ih (by omega)]
  funext i
  have hiff : ∀ v, (binPolys x i).eval v = 0 ↔ (binPolys x' i).eval v = 0 := by
    intro v
    rw [hG.eval_eq_zero_iff_cutPts hI hQa hx hxQ hρ, hG.eval_eq_zero_iff_cutPts hI hQa hx' hxQ' hρ']
    refine or_congr Iff.rfl (exists_congr fun l => exists_congr fun c => ?_)
    constructor
    · rintro ⟨h0, hc, hy, rfl⟩
      exact ⟨h0, hc, hy, hρeq l c hc.le⟩
    · rintro ⟨h0, hc, hy, rfl⟩
      exact ⟨h0, hc, hy, (hρeq l c hc.le).symm⟩
  obtain ⟨_, -, -, hcard⟩ := hG.exists_rootMap hI hQa hx hxQ i
  set l₀ : Fin j := ⟨0, hj⟩
  set m := dyadicMid (a l₀) (b l₀) (k + 1) 0
  have h1 := hx i l₀ ⟨0, Nat.two_pow_pos _⟩
  have h2 := hx' i l₀ ⟨0, Nat.two_pow_pos _⟩
  refine eq_of_eval_binVal_eq_zero_iff hiff hcard (t := m) ?_
  simp only at h1 h2
  have hprod := mul_pos h1 h2
  by_contra hneg
  push Not at hneg
  have e : (binPolys x i).eval m * (binPolys y i).eval m *
      ((binPolys x' i).eval m * (binPolys y i).eval m) =
      (binPolys x i).eval m * (binPolys x' i).eval m *
        ((binPolys y i).eval m * (binPolys y i).eval m) := by ring
  rw [e] at hprod
  exact absurd hprod (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hneg (mul_self_nonneg _)))

end TopComb.MassPartition
