module

public import AdmissiblePrescribable.RegNbhd.Wedge
public import AdmissiblePrescribable.PLTop.ConeNbhdInput
public import AdmissiblePrescribable.PLTop.Disk

@[expose] public section

/-!
# The neighbourhood function of a cone disk (C3(b))

A cone disk `D = coneOver a (ℓ([0,1]))` is the union of the cones over the segments
`[ℓ p, ℓ q]` between consecutive breakpoints of `ℓ`. Each such cone is the zero set of a wedge
function at the apex `a` (a triangle, or a segment if `ℓ p = ℓ q`; nondegenerate by the genericity
of `a`). Their minimum `ρ` is PL, nonnegative, vanishes exactly on `D`, and every sublevel set
`{ρ ≤ ε}` (`ε > 0`) is `a` plus a star body with homogeneous PL gauge, hence a PL ball with
interior `{ρ < ε}` (`exists_coneDisk_fn`).
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable.RegNbhd

variable {d : ℕ}

/-- The cone over a segment, from a point on no line through two of its points, is the zero set
of a wedge function. -/
theorem exists_wedge_coneOver_segment (a P Q : Fin d → ℝ)
    (hgen : ∀ z ∈ segment ℝ P Q, ∀ z' ∈ segment ℝ P Q, ∀ r : ℝ, a ≠ AffineMap.lineMap z' z r) :
    ∃ (k : ℕ) (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), ∀ x,
      wedgeFn L k a x = 0 ↔ x ∈ coneOver a (segment ℝ P Q) := by
  have hP := left_mem_segment ℝ P Q
  have hQ := right_mem_segment ℝ P Q
  have haP : a ≠ P := by simpa using hgen P hP P hP 0
  by_cases hPQ : P = Q
  · subst hPQ
    set u : Fin 1 → Fin d → ℝ := ![P - a]
    have hu : LinearIndependent ℝ u := by
      rw [linearIndependent_unique_iff]
      simp only [u, Matrix.cons_val_fin_one, ne_eq, sub_eq_zero]
      exact fun h => haP h.symm
    have hkd : 1 ≤ d := by
      simpa using hu.fintype_card_le_finrank
    obtain ⟨B, hB⟩ := exists_linearEquiv_castLE hkd hu
    refine ⟨1, B.symm, fun x => ?_⟩
    rw [wedgeFn_eq_zero_iff B.symm hkd (u := u) (fun i => by rw [← hB i]; simp) a x]
    rw [segment_same]
    constructor
    · rintro ⟨c, hc0, hc1, rfl⟩
      refine ⟨P, rfl, c 0, ⟨hc0 0, by simpa using hc1⟩, ?_⟩
      simp [u, AffineMap.lineMap_apply_module', add_comm]
    · rintro ⟨z, rfl, t, ht, rfl⟩
      refine ⟨![t], fun i => by fin_cases i; exact ht.1, by simpa using ht.2, ?_⟩
      simp [u, AffineMap.lineMap_apply_module', add_comm]
  · set u : Fin 2 → Fin d → ℝ := ![P - a, Q - a]
    have hu : LinearIndependent ℝ u := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases hs : s + t = 0
      · have ht : t = -s := by linarith
        subst ht
        have : s • (P - Q) = 0 := by
          rw [← sub_eq_zero.2 (rfl : s • (P - a) = s • (P - a))]
          linear_combination (norm := module) hst
        rcases smul_eq_zero.1 this with h | h
        · exact ⟨h, by simp [h]⟩
        · exact absurd (sub_eq_zero.1 h) hPQ
      · exfalso
        apply hgen Q hQ P hP (t / (s + t))
        rw [AffineMap.lineMap_apply_module']
        apply smul_right_injective _ hs
        simp only
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hs]
        linear_combination (norm := module) -hst
    have hkd : 2 ≤ d := by
      simpa using hu.fintype_card_le_finrank
    obtain ⟨B, hB⟩ := exists_linearEquiv_castLE hkd hu
    refine ⟨2, B.symm, fun x => ?_⟩
    rw [wedgeFn_eq_zero_iff B.symm hkd (u := u) (fun i => by rw [← hB i]; simp) a x]
    constructor
    · rintro ⟨c, hc0, hc1, rfl⟩
      simp only [Fin.sum_univ_two] at hc1 ⊢
      set t := c 0 + c 1
      rcases eq_or_lt_of_le (add_nonneg (hc0 0) (hc0 1)) with ht | ht
      · have h0 : c 0 = 0 := by linarith [hc0 0, hc0 1]
        have h1 : c 1 = 0 := by linarith [hc0 0, hc0 1]
        refine ⟨P, hP, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        simp [h0, h1]
      · refine ⟨AffineMap.lineMap P Q (c 1 / t), ?_, t, ⟨ht.le, hc1⟩, ?_⟩
        · rw [segment_eq_image_lineMap]
          exact ⟨c 1 / t, ⟨div_nonneg (hc0 1) ht.le, (div_le_one ht).2 (by linarith [hc0 0])⟩,
            rfl⟩
        · simp only [u, AffineMap.lineMap_apply_module', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have e : t • ((c 1 / t) • (Q - P)) = c 1 • (Q - P) := by
            rw [smul_smul, mul_div_cancel₀ _ ht.ne']
          simp only [t] at e ⊢
          linear_combination (norm := module) (-1 : ℝ) • e
    · rintro ⟨z, hz, t, ht, rfl⟩
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      refine ⟨![t * (1 - s), t * s], fun i => ?_, ?_, ?_⟩
      · fin_cases i
        · exact mul_nonneg ht.1 (by linarith [hs.2])
        · exact mul_nonneg ht.1 hs.1
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        nlinarith [ht.2, hs.1, hs.2]
      · simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, AffineMap.lineMap_apply_module']
        module

/-- A PL minimum over a nonempty finite family. -/
theorem isPiecewiseAffineOn_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → (Fin d → ℝ) → ℝ) {V : Set (Fin d → ℝ)}
    (hf : ∀ i, TauCeti.IsPiecewiseAffineOn (f i) V) :
    TauCeti.IsPiecewiseAffineOn (fun x => s.inf' hs fun i => f i x) V := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i
  | cons i s hi hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf i).min ih

/-- **The neighbourhood function of a cone disk.** -/
theorem exists_coneDisk_fn {D : Set (Fin d → ℝ)} (hD : IsConeDisk D) :
    ∃ ρ : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ρ univ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x, ρ x = 0 ↔ x ∈ D) ∧
      ∀ ε, 0 < ε → IsPLBall d {x | ρ x ≤ ε} ∧ interior {x | ρ x ≤ ε} = {x | ρ x < ε} := by
  classical
  obtain ⟨a, ℓ, hℓ, ha, rfl⟩ := hD
  obtain ⟨B, h0, -, -, -, h1, hBI, hBaff⟩ := ConeDisk.exists_breakpoints hℓ
  set I := (B ×ˢ B).filter fun pq => pq.1 < pq.2 ∧ ∀ r ∈ B, r ≤ pq.1 ∨ pq.2 ≤ r
  -- the curve is the union of the segments between consecutive breakpoints
  have hseg : ∀ pq ∈ I, ℓ '' Icc pq.1 pq.2 = segment ℝ (ℓ pq.1) (ℓ pq.2) := by
    intro pq hpq
    obtain ⟨hmem, hlt, hcons⟩ := Finset.mem_filter.1 hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hmem
    obtain ⟨A, hA⟩ := hBaff _ hp _ hq hlt hcons
    rw [hA.image_eq, ← segment_eq_Icc hlt.le]
    have := image_segment ℝ A.toAffineMap pq.1 pq.2
    refine this.trans ?_
    rw [hA ⟨le_rfl, hlt.le⟩, hA ⟨hlt.le, le_rfl⟩]
    rfl
  have hΛ : ∀ x, x ∈ ℓ '' Icc 0 1 ↔ ∃ pq ∈ I, x ∈ segment ℝ (ℓ pq.1) (ℓ pq.2) := by
    intro x
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨p, hp, q, hq, hpq, hcons, hspq⟩ := ConeDisk.exists_consecutive h0 h1 hs
      have hI : (p, q) ∈ I := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hcons⟩
      exact ⟨(p, q), hI, hseg _ hI ▸ mem_image_of_mem ℓ hspq⟩
    · rintro ⟨pq, hpq, hx⟩
      rw [← hseg pq hpq] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨hmem, -, -⟩ := Finset.mem_filter.1 hpq
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 hmem
      exact mem_image_of_mem ℓ ⟨(hBI _ hp).1.trans hs.1, hs.2.trans (hBI _ hq).2⟩
  have hgen : ∀ pq ∈ I, ∀ z ∈ segment ℝ (ℓ pq.1) (ℓ pq.2), ∀ z' ∈ segment ℝ (ℓ pq.1) (ℓ pq.2),
      ∀ r : ℝ, a ≠ AffineMap.lineMap z' z r := fun pq hpq z hz z' hz' r =>
    ha z ((hΛ z).2 ⟨pq, hpq, hz⟩) z' ((hΛ z').2 ⟨pq, hpq, hz'⟩) r
  choose k L hkL using fun pq : I => exists_wedge_coneOver_segment a (ℓ pq.1.1) (ℓ pq.1.2)
    (hgen pq pq.2)
  have hIne : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨p, hp, q, hq, hpq, hcons, -⟩ := ConeDisk.exists_consecutive h0 h1
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    exact ⟨⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hcons⟩⟩,
      Finset.mem_univ _⟩
  set ρ : (Fin d → ℝ) → ℝ := fun x => (Finset.univ : Finset I).inf' hIne
    fun pq => wedgeFn (L pq) (k pq) a x
  refine ⟨ρ, isPiecewiseAffineOn_inf' _ hIne _ fun pq => isPiecewiseAffineOn_wedgeFn _ _ _ _,
    fun x => (Finset.le_inf'_iff hIne _).2 fun pq _ => wedgeFn_nonneg _ _ _ _, fun x => ?_,
    fun ε hε => ?_⟩
  · -- the zero set
    constructor
    · intro h
      obtain ⟨pq, -, hpq⟩ := (Finset.inf'_le_iff hIne).1 h.le
      have h0 := le_antisymm hpq (wedgeFn_nonneg _ _ _ _)
      obtain ⟨z, hz, t, ht, rfl⟩ := (hkL pq x).1 h0
      exact ⟨z, (hΛ z).2 ⟨pq.1, pq.2, hz⟩, t, ht, rfl⟩
    · rintro ⟨z, hz, t, ht, rfl⟩
      obtain ⟨pq, hpq, hzs⟩ := (hΛ z).1 hz
      refine le_antisymm ?_ ((Finset.le_inf'_iff hIne _).2 fun pq _ => wedgeFn_nonneg _ _ _ _)
      exact (Finset.inf'_le_iff hIne).2 ⟨⟨pq, hpq⟩, Finset.mem_univ _,
        ((hkL ⟨pq, hpq⟩ _).2 ⟨z, hzs, t, ht, rfl⟩).le⟩
  · -- the sublevel sets: translates of a star body
    set γ : (Fin d → ℝ) → ℝ := fun v => (Finset.univ : Finset I).inf' hIne
      fun pq => wedgeGauge (L pq) (k pq) ε v
    have hγ : TauCeti.IsPiecewiseAffineOn γ univ :=
      isPiecewiseAffineOn_inf' _ hIne _ fun pq => isPiecewiseAffineOn_wedgeGauge _ _ _
    have hhom : ∀ (t : ℝ) v, 0 ≤ t → γ (t • v) = t * γ v := fun t v ht => by
      simp only [γ, wedgeGauge_smul _ _ ht]
      exact ((Finset.univ : Finset I).apply_inf'_eq_inf'_comp hIne (fun y => t * y)
        fun x y => mul_min_of_nonneg x y ht).symm
    have hpos : ∀ v, v ≠ 0 → 0 < γ v := fun v hv =>
      (Finset.lt_inf'_iff hIne).2 fun pq _ => wedgeGauge_pos _ _ hε hv
    obtain ⟨hball, hint⟩ := isPLBall_gauge hγ hhom hpos
    set T := scaleShift 1 one_ne_zero a
    have hT : ∀ {p : ℝ → ℝ → Prop}, (∀ pq : I, ∀ x,
        p (wedgeFn (L pq) (k pq) a x) ε ↔ p (wedgeGauge (L pq) (k pq) ε (x - a)) 1) →
        (∀ (f : I → ℝ) c, p ((Finset.univ : Finset I).inf' hIne f) c ↔ ∃ pq, p (f pq) c) →
        T '' {v | p (γ v) 1} = {x | p (ρ x) ε} := by
      intro p hp hinf
      ext x
      simp only [mem_image, mem_ofPred_eq, T, scaleShift_apply, one_smul]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hinf] at hv ⊢
        obtain ⟨pq, hpq⟩ := hv
        exact ⟨pq, (hp pq _).2 (by rwa [add_sub_cancel_right])⟩
      · intro hx
        refine ⟨x - a, ?_, sub_add_cancel x a⟩
        rw [hinf] at hx ⊢
        obtain ⟨pq, hpq⟩ := hx
        exact ⟨pq, (hp pq _).1 hpq⟩
    have hle := hT (p := (· ≤ ·)) (fun pq x => wedgeFn_le_iff _ _ _ hε x) fun f c => by
      simp [Finset.inf'_le_iff]
    have hlt := hT (p := (· < ·)) (fun pq x => wedgeFn_lt_iff _ _ _ hε x) fun f c => by
      simp [Finset.inf'_lt_iff]
    refine ⟨hle ▸ IsPLBall.image_affineEquiv hball T, ?_⟩
    rw [← hle, ← hlt, ← hint]
    exact (T.toHomeomorph.image_interior _).symm

end AdmissiblePrescribable.RegNbhd
