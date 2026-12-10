module

public import AdmissiblePrescribable.PLTop.PLKit.ConeRect
public import AdmissiblePrescribable.PLTop.Disk

@[expose] public section

/-!
# PL curves are polygons; the cone over a polygon off its slabs (C2♭)

* `exists_polygon`: a PL curve on `[0, 1]` is the polygon through its values at finitely many
  increasing breakpoints `0 = b 0 < ⋯ < b N = 1`.
* `coneRect_of_le`, `coneRect_of_ge`: before the first and after the last breakpoint, the PL cone
  is the segment from the end of the polygon to the apex.
* `coneRect_mem_cone`: for every `t` and `r ∈ [0, 1]` the PL cone lies in the cone over the polygon.
* `isPL_norm`: the sup norm on `ℝ^n` is PL.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Slabs

variable {N : ℕ} {b : ℕ → ℝ}

/-- Every point of `[b 0, b N]` lies in a slab. -/
theorem exists_slab (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (b 0) (b N)) :
    ∃ j < N, t ∈ Icc (b j) (b (j + 1)) := by
  classical
  have hex : ∃ j, t ≤ b (j + 1) := ⟨N - 1, by rw [Nat.sub_add_cancel hN]; exact ht.2⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra hc
    exact Nat.find_min hex (show N - 1 < Nat.find hex by omega)
      (by rw [Nat.sub_add_cancel hN]; exact ht.2)
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; exact ht.1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact (not_le.1 this).le

theorem slabW_of_le_zero {θ r : ℝ} (hθ : θ ≤ 0) (hr : 0 ≤ r) : slabW θ r = 0 :=
  max_eq_left (le_trans (min_le_left _ _) (by linarith))

theorem slabW_of_one_le {θ r : ℝ} (hθ : 1 ≤ θ) (hr : r ≤ 1) : slabW θ r = 1 - r := by
  rw [slabW, min_eq_right (by linarith), max_eq_right (by linarith)]

variable (hb : ∀ i < N, b i < b (i + 1))
include hb

/-- Before the first breakpoint, the cone is the segment from `P 0` to `c`. -/
theorem coneRect_of_le (P : ℕ → E) (c : E) {t r : ℝ} (ht : t ≤ b 0) (hr : 0 ≤ r) :
    coneRect N b P c (t, r) = (1 - r) • P 0 + r • c := by
  rw [coneRect, Finset.sum_eq_zero, add_zero]
  intro i hi
  have hi' := Finset.mem_range.1 hi
  have h1 := hb i hi'
  have h2 := mono_of_lt hb (Nat.zero_le i) hi'.le
  rw [slabW_of_le_zero (show slabθ b i t ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hr, zero_smul]

/-- After the last breakpoint, the cone is the segment from `P N` to `c`. -/
theorem coneRect_of_ge (P : ℕ → E) (c : E) {t r : ℝ} (ht : b N ≤ t) (hr : r ≤ 1) :
    coneRect N b P c (t, r) = (1 - r) • P N + r • c := by
  have hs : ∀ i ∈ Finset.range N, slabW (slabθ b i t) r • (P (i + 1) - P i) =
      (1 - r) • (P (i + 1) - P i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h1 := hb i hi'
    have h2 := mono_of_lt hb (show i + 1 ≤ N by omega) le_rfl
    rw [slabW_of_one_le (show 1 ≤ slabθ b i t by
      rw [slabθ, le_div_iff₀ (by linarith)]; linarith) hr]
  rw [coneRect, Finset.sum_congr rfl hs, ← Finset.smul_sum, Finset.sum_range_sub (fun i => P i)]
  simp only [smul_sub]
  abel

theorem polygon_of_le (P : ℕ → E) {t : ℝ} (ht : t ≤ b 0) : polygon N b P t = P 0 := by
  rw [← coneRect_zero N b P 0, coneRect_of_le hb P 0 ht le_rfl]
  simp

theorem polygon_of_ge (P : ℕ → E) {t : ℝ} (ht : b N ≤ t) : polygon N b P t = P N := by
  rw [← coneRect_zero N b P 0, coneRect_of_ge hb P 0 ht zero_le_one]
  simp

/-- **The PL cone lies in the cone over the polygon**, for every `t`. -/
theorem coneRect_mem_cone (hN : 0 < N) (P : ℕ → E) (c : E) (t : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    coneRect N b P c (t, r) ∈ coneOver c (polygon N b P '' Icc (b 0) (b N)) := by
  have hb0N : b 0 ≤ b N := mono_of_lt hb (Nat.zero_le N) le_rfl
  rcases le_or_gt t (b 0) with ht | ht
  · refine ⟨P 0, ⟨b 0, ⟨le_rfl, hb0N⟩, polygon_of_le hb P le_rfl⟩, 1 - r,
      ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
    rw [coneRect_of_le hb P c ht hr.1, AffineMap.lineMap_apply_module]
    simp only [sub_sub_cancel]
    abel
  rcases le_or_gt (b N) t with ht' | ht'
  · refine ⟨P N, ⟨b N, ⟨hb0N, le_rfl⟩, polygon_of_ge hb P le_rfl⟩, 1 - r,
      ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
    rw [coneRect_of_ge hb P c ht' hr.2, AffineMap.lineMap_apply_module]
    simp only [sub_sub_cancel]
    abel
  obtain ⟨j, hj, htj⟩ := exists_slab hN ⟨ht.le, ht'.le⟩
  refine coneOver_mono c (image_mono ?_) (coneRect_mem hb hj htj P c hr)
  exact Icc_subset_Icc (mono_of_lt hb (Nat.zero_le j) hj.le)
    (mono_of_lt hb (show j + 1 ≤ N by omega) le_rfl)

end Slabs

/-- **A PL curve on `[0, 1]` is a polygon.** -/
theorem exists_polygon {ℓ : ℝ → E} (hℓ : TauCeti.IsPiecewiseAffineOn ℓ (Icc 0 1)) :
    ∃ (N : ℕ) (b : ℕ → ℝ), 0 < N ∧ (∀ i < N, b i < b (i + 1)) ∧ b 0 = 0 ∧ b N = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, polygon N b (fun i => ℓ (b i)) t = ℓ t := by
  classical
  obtain ⟨B, h0, -, -, -, h1, hBI, hBaff⟩ := ConeDisk.exists_breakpoints hℓ
  have hcard : 1 < B.card := Finset.one_lt_card.2 ⟨0, h0, 1, h1, by norm_num⟩
  set f := B.orderEmbOfFin rfl
  set N := B.card - 1 with hNdef
  have hN : 0 < N := by omega
  let b : ℕ → ℝ := fun i => f ⟨min i N, lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  have hbf : ∀ i (hi : i ≤ N), b i = f ⟨i, by omega⟩ := fun i hi => by
    simp only [b, min_eq_left hi]
  have hb : ∀ i < N, b i < b (i + 1) := fun i hi => by
    rw [hbf i hi.le, hbf (i + 1) hi]
    exact f.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  have hmem : ∀ i, b i ∈ B := fun i => Finset.orderEmbOfFin_mem B rfl _
  have hb0 : b 0 = 0 := by
    rw [hbf 0 (Nat.zero_le _), Finset.orderEmbOfFin_zero (s := B) rfl (by omega)]
    exact le_antisymm (B.min'_le 0 h0) ((hBI _ (B.min'_mem _)).1)
  have hbN : b N = 1 := by
    rw [hbf N le_rfl, show (⟨N, _⟩ : Fin B.card) = ⟨B.card - 1, by omega⟩ from rfl,
      Finset.orderEmbOfFin_last (s := B) rfl (by omega)]
    exact le_antisymm ((hBI _ (B.max'_mem _)).2) (B.le_max' 1 h1)
  refine ⟨N, b, hN, hb, hb0, hbN, fun t ht => ?_⟩
  rw [← hb0, ← hbN] at ht
  obtain ⟨j, hj, htj⟩ := exists_slab hN ht
  -- consecutive breakpoints
  have hcons : ∀ r ∈ B, r ≤ b j ∨ b (j + 1) ≤ r := by
    intro r hr
    have : r ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hr
    obtain ⟨⟨k, hk⟩, rfl⟩ := this
    rw [hbf j hj.le, hbf (j + 1) hj]
    rcases le_or_gt k j with hkj | hkj
    · exact .inl (f.monotone (Fin.mk_le_mk.2 hkj))
    · exact .inr (f.monotone (Fin.mk_le_mk.2 (by omega)))
  obtain ⟨A, hA⟩ := hBaff _ (hmem j) _ (hmem (j + 1)) (hb j hj) hcons
  have hbj := hb j hj
  rw [polygon_eq hb hj htj, hA ⟨le_rfl, hbj.le⟩, hA ⟨hbj.le, le_rfl⟩, hA htj]
  have ht' : t = AffineMap.lineMap (b j) (b (j + 1)) (slabθ b j t) := by
    rw [AffineMap.lineMap_apply_ring', slabθ]
    field_simp
    ring
  conv_rhs => rw [ht']
  rw [show (A : ℝ → E) (AffineMap.lineMap (b j) (b (j + 1)) (slabθ b j t)) =
    (A : ℝ →ᵃ[ℝ] E) (AffineMap.lineMap (b j) (b (j + 1)) (slabθ b j t)) from rfl,
    AffineMap.apply_lineMap, AffineMap.lineMap_apply_module']
  simp only [ContinuousAffineMap.coe_toAffineMap]
  abel

/-- The sup norm is a fold of `max`. -/
theorem norm_eq_fold {n : ℕ} (y : Fin n → ℝ) :
    ‖y‖ = Finset.univ.fold max 0 (fun i => |y i|) := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_
    · exact (Finset.le_fold_max _).2 (.inl le_rfl)
    · rw [Real.norm_eq_abs]
      exact (Finset.le_fold_max _).2 (.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  · refine (Finset.fold_max_le _).2 ⟨norm_nonneg _, fun i _ => ?_⟩
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm y i

/-- **The sup norm is PL.** -/
theorem isPL_norm (n : ℕ) :
    TauCeti.IsPiecewiseAffineOn (fun y : Fin n → ℝ => ‖y‖) univ := by
  classical
  have hcoord : ∀ i : Fin n, TauCeti.IsPiecewiseAffineOn (fun y : Fin n → ℝ => |y i|) univ := by
    intro i
    have h := TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toContinuousAffineMap univ
    exact (h.max h.neg).congr fun y _ => by simp [abs_eq_max_neg]
  have key : ∀ s : Finset (Fin n), TauCeti.IsPiecewiseAffineOn
      (fun y : Fin n → ℝ => s.fold max 0 (fun i => |y i|)) univ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using TauCeti.isPiecewiseAffineOn_const (0 : ℝ) (univ : Set (Fin n → ℝ))
    | insert i s hi ih =>
      simp only [Finset.fold_insert hi]
      exact (hcoord i).max ih
  exact (key Finset.univ).congr fun y _ => norm_eq_fold y

end AdmissiblePrescribable
