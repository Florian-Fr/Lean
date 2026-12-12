module

public import TopComb.Index.Dihedral.Chart1

@[expose] public section

/-!
# Modulo four on the cell `θ₁`

The collar identity (`collar_identity`) for the chart `chart₁` of the cell
`θ₁ = {x₀ = 0, x₁ > 0, y₀ > 0}` (arXiv:1509.02959, Section 4, Example 3.12 with Remark 4.3)
splits the degree on the cell into the degrees of the two slabs over its walls.

* The wall `x₁ = 0` is invariant under the antipodal map of `x`, which acts by `negXW` with
  `det = (−1)^n`; if it acts on the target with sign `(−1)^{n+1}`, the slab degree equals its
  negative and vanishes.
* The wall `y₀ = 0` splits by `β ∈ {0, ±π/4}` into four pieces, exchanged by the antipodal map of
  `y` (`negYW`) and the swap (the affine map `swapYW + (π/2, 0)`); if both act on the target with
  sign `(−1)^{n+1}`, all four pieces have the same degree.

So the degree on the cell is divisible by four (`four_dvd_degree_cell₁`).
-/

noncomputable section

open Set Real TauCeti

namespace TopComb.Dihedral

variable {n : ℕ}

/-! ### Signs of the symmetries of the chart -/

theorem det_negWAt (i : Fin 2) :
    (negWAt n i : (Fin 2 → Fin n → ℝ) →L[ℝ] (Fin 2 → Fin n → ℝ)).det = (-1) ^ n := by
  have h : ((negWAt n i : (Fin 2 → Fin n → ℝ) →L[ℝ] (Fin 2 → Fin n → ℝ)) :
      (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ)) =
      LinearMap.pi fun i' => (if i' = i then -LinearMap.id else LinearMap.id).comp
        (LinearMap.proj i') := by
    refine LinearMap.ext fun w => funext fun i' => funext fun j => ?_
    by_cases hi : i' = i <;> simp [negWAt_apply, hi]
  have hneg : (-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).det = (-1) ^ n := by
    rw [show (-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (-1 : ℝ) • LinearMap.id from
        LinearMap.ext fun x => by simp,
      LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one]
  show LinearMap.det _ = _
  rw [h, LinearMap.det_pi, Fin.prod_univ_two]
  fin_cases i <;> simp [hneg]

/-- The sum-and-difference map `w ↦ (w₀ + w₁, w₀ − w₁)`. -/
def sumDiff (n : ℕ) : (Fin 2 → Fin n → ℝ) ≃ₗ[ℝ] (Fin 2 → Fin n → ℝ) where
  toFun w := ![w 0 + w 1, w 0 - w 1]
  map_add' v w := by ext i j; fin_cases i <;> simp <;> ring
  map_smul' c w := by ext i j; fin_cases i <;> simp <;> ring
  invFun w := ![(1 / 2 : ℝ) • (w 0 + w 1), (1 / 2 : ℝ) • (w 0 - w 1)]
  left_inv w := by ext i j; fin_cases i <;> simp <;> ring
  right_inv w := by ext i j; fin_cases i <;> simp <;> ring

theorem det_swapW :
    (swapW n : (Fin 2 → Fin n → ℝ) →L[ℝ] (Fin 2 → Fin n → ℝ)).det = (-1) ^ n := by
  have h : ((swapW n : (Fin 2 → Fin n → ℝ) →L[ℝ] (Fin 2 → Fin n → ℝ)) :
      (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ)) =
      ((sumDiff n).symm : (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ)) ∘ₗ
        ((negWAt n 1 : (Fin 2 → Fin n → ℝ) →L[ℝ] (Fin 2 → Fin n → ℝ)) :
          (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ)) ∘ₗ
          ((sumDiff n : (Fin 2 → Fin n → ℝ) ≃ₗ[ℝ] (Fin 2 → Fin n → ℝ)) :
            (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ)) := by
    refine LinearMap.ext fun w => ?_
    apply (sumDiff n).injective
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe, swapW_apply,
      negWAt_apply]
    ext i j
    fin_cases i
    · simp [sumDiff]; ring
    · simp [sumDiff]
  show LinearMap.det _ = _
  have := LinearMap.det_conj ((negWAt n 1 : (Fin 2 → Fin n → ℝ) →L[ℝ] (Fin 2 → Fin n → ℝ)) :
    (Fin 2 → Fin n → ℝ) →ₗ[ℝ] (Fin 2 → Fin n → ℝ)) (sumDiff n).symm
  rw [LinearEquiv.symm_symm] at this
  rw [h, this]
  exact det_negWAt 1

theorem det_prodCongr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E ≃L[ℝ] E) (B : F ≃L[ℝ] F) :
    ((A.prodCongr B : (E × F) ≃L[ℝ] (E × F)) : (E × F) →L[ℝ] (E × F)).det =
      (A : E →L[ℝ] E).det * (B : F →L[ℝ] F).det :=
  LinearMap.det_prodMap (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] F)

theorem det_neg_real : ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ).det = -1 := by
  show LinearMap.det (-LinearMap.id) = -1
  rw [show (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id from
      LinearMap.ext fun x => by simp,
    LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
  ring

theorem det_refl_real : ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ).det = 1 :=
  LinearMap.det_id

theorem sign_neg_one_pow (k : ℕ) : (SignType.sign ((-1 : ℝ) ^ k) : ℤ) = (-1) ^ k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, hk.neg_one_pow]; simp
  · rw [hk.neg_one_pow, hk.neg_one_pow]; simp

theorem det_slab_negXW :
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (negXW n) : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n)) :
      (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det = (-1) ^ n := by
  rw [det_prodCongr, det_refl_real, negXW, det_prodCongr, det_refl_real, det_negWAt]; ring

theorem det_slab_negYW :
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (negYW n) : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n)) :
      (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det = (-1) ^ (n + 1) := by
  rw [det_prodCongr, det_refl_real, negYW, det_prodCongr, det_neg_real, det_negWAt]; ring

theorem det_slab_swapYW :
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (swapYW n) : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n)) :
      (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det = (-1) ^ (n + 1) := by
  rw [det_prodCongr, det_refl_real, swapYW, det_prodCongr, det_neg_real, det_swapW]; ring

/-! ### Pieces of the wall `y₀ = 0` -/

/-- The piece `p < β < q` of the domain of `(β, w)`. -/
def piece (n : ℕ) (p q : ℝ) : Set (Dom n) := Ioo p q ×ˢ ballW n

theorem isOpen_piece (p q : ℝ) : IsOpen (piece n p q) := isOpen_Ioo.prod isOpen_ballW

theorem piece_subset_wallDom {p q : ℝ} (hp : -(π / 2) ≤ p) (hq : q ≤ π / 2) :
    piece n p q ⊆ wallDom n :=
  prod_mono (Ioo_subset_Ioo hp hq) subset_rfl

theorem image_negYW_piece (c d p q : ℝ) :
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (negYW n) : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n)) ''
      (Ioo c d ×ˢ piece n p q)) = Ioo c d ×ˢ piece n (-q) (-p) := by
  ext ⟨α, β, w⟩
  simp only [mem_image, mem_prod, piece, mem_Ioo, Prod.exists,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.coe_refl', id_eq,
    negYW_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨α', β', w', ⟨hα, ⟨hβ, hw⟩⟩, rfl, rfl, rfl⟩
    refine ⟨hα, ⟨by simp; linarith [hβ.2], by simp; linarith [hβ.1]⟩, ?_⟩
    show sqn (negWAt n 1 w') < 1
    rw [sqn_negWAt]; exact hw
  · rintro ⟨hα, ⟨hβ, hw⟩⟩
    refine ⟨α, -β, negWAt n 1 w, ⟨hα, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, ?_⟩, rfl,
      neg_neg β, ?_⟩
    · show sqn (negWAt n 1 w) < 1
      rw [sqn_negWAt]; exact hw
    · ext i j; by_cases hi : i = 1 <;> simp [negWAt_apply, hi]

theorem image_swapYW_piece (c d p q : ℝ) :
    (fun u => ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (swapYW n) :
        (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n)) u + (0, (π / 2, 0))) ''
      (Ioo c d ×ˢ piece n p q) = Ioo c d ×ˢ piece n (π / 2 - q) (π / 2 - p) := by
  ext ⟨α, β, w⟩
  simp only [mem_image, mem_prod, piece, mem_Ioo, Prod.exists,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.coe_refl', id_eq,
    swapYW_apply, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨α', β', w', ⟨hα, ⟨hβ, hw⟩⟩, rfl, rfl, rfl⟩
    refine ⟨hα, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, ?_⟩
    show sqn (swapW n w') < 1
    rw [sqn_swapW]; exact hw
  · rintro ⟨hα, ⟨hβ, hw⟩⟩
    refine ⟨α, π / 2 - β, swapW n w, ⟨hα, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, ?_⟩, rfl,
      by ring, ?_⟩
    · show sqn (swapW n w) < 1
      rw [sqn_swapW]; exact hw
    · ext i j; fin_cases i <;> simp [swapW_apply]

theorem image_negXW_wallDom (c d : ℝ) :
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (negXW n) : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n)) ''
      (Ioo c d ×ˢ wallDom n)) = Ioo c d ×ˢ wallDom n := by
  ext ⟨α, β, w⟩
  simp only [mem_image, mem_prod, wallDom, mem_Ioo, Prod.exists,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.coe_refl', id_eq,
    negXW_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨α', β', w', ⟨hα, ⟨hβ, hw⟩⟩, rfl, rfl, rfl⟩
    refine ⟨hα, hβ, ?_⟩
    show sqn (negWAt n 0 w') < 1
    rw [sqn_negWAt]; exact hw
  · rintro ⟨hα, ⟨hβ, hw⟩⟩
    refine ⟨α, β, negWAt n 0 w, ⟨hα, hβ, ?_⟩, rfl, rfl, ?_⟩
    · show sqn (negWAt n 0 w) < 1
      rw [sqn_negWAt]; exact hw
    · ext i j; by_cases hi : i = 0 <;> simp [negWAt_apply, hi]

/-- Splitting a slab over a piece of the wall `y₀ = 0` at a separator `β = r`, when all zeros of
the slab map over the closed wall lie inside, off the separators `β ∈ {0, ±π/4}`. -/
theorem slab_split_piece {S : ℝ × Dom n → ℝ × Dom n} {c d : ℝ} (hS : Continuous S)
    (hz : ∀ u ∈ Icc c d ×ˢ closure (wallDom n), S u = 0 →
      u ∈ Ioo c d ×ˢ wallDom n ∧ u.2.1 ≠ 0 ∧ u.2.1 ≠ π / 4 ∧ u.2.1 ≠ -(π / 4))
    {p r q : ℝ} (hpr : p < r) (hrq : r < q) (hp : -(π / 2) ≤ p) (hq : q ≤ π / 2)
    (hp' : p = -(π / 2) ∨ p = 0 ∨ p = π / 4 ∨ p = -(π / 4))
    (hq' : q = π / 2 ∨ q = 0 ∨ q = π / 4 ∨ q = -(π / 4))
    (hr' : r = 0 ∨ r = π / 4 ∨ r = -(π / 4)) :
    brouwerDegree S (Ioo c d ×ˢ piece n p q) 0 =
      brouwerDegree S (Ioo c d ×ˢ piece n p r) 0 + brouwerDegree S (Ioo c d ×ˢ piece n r q) 0 := by
  have hsub := piece_subset_wallDom (n := n) hp hq
  refine brouwerDegree_slab_split (isOpen_piece p q)
    (isBounded_wallDom.subset hsub) (isOpen_piece p r) (isOpen_piece r q)
    (prod_mono (Ioo_subset_Ioo le_rfl hrq.le) subset_rfl)
    (prod_mono (Ioo_subset_Ioo hpr.le le_rfl) subset_rfl)
    (Set.disjoint_left.2 fun w hw hw' => by linarith [hw.1.2, hw'.1.1]) hS
    (fun u hu hSu => ?_) fun u hu h1 h2 hSu => ?_
  · have hcl : u ∈ closure (Ioo c d ×ˢ piece n p q) := frontier_subset_closure hu
    have hcl1 : u ∈ Icc c d ×ˢ closure (wallDom n) := by
      have : closure (Ioo c d ×ˢ piece n p q) ⊆ Icc c d ×ˢ closure (wallDom n) := by
        rw [closure_prod_eq]
        exact prod_mono (closure_minimal Ioo_subset_Icc_self isClosed_Icc) (closure_mono hsub)
      exact this hcl
    have hcl2 : u.2.1 ∈ Icc p q := by
      have : closure (Ioo c d ×ˢ piece n p q) ⊆ {u : ℝ × Dom n | u.2.1 ∈ Icc p q} :=
        closure_minimal (fun u hu => Ioo_subset_Icc_self hu.2.1)
          (isClosed_Icc.preimage (continuous_fst.comp continuous_snd))
      exact this hcl
    obtain ⟨⟨hu1, hu2⟩, h0, h4, h4'⟩ := hz u hcl1 hSu
    have hin : u ∈ Ioo c d ×ˢ piece n p q := by
      refine ⟨hu1, ⟨lt_of_le_of_ne hcl2.1 ?_, lt_of_le_of_ne hcl2.2 ?_⟩, hu2.2⟩
      · rintro hpe
        rcases hp' with h | h | h | h <;> rw [h] at hpe
        · exact absurd hpe.symm (ne_of_gt hu2.1.1)
        · exact h0 hpe.symm
        · exact h4 hpe.symm
        · exact h4' hpe.symm
      · rintro hqe
        rcases hq' with h | h | h | h <;> rw [h] at hqe
        · exact absurd hqe (ne_of_lt hu2.1.2)
        · exact h0 hqe
        · exact h4 hqe
        · exact h4' hqe
    rw [((isOpen_Ioo.prod (isOpen_piece p q))).frontier_eq] at hu
    exact hu.2 hin
  · have hcl1 : u ∈ Icc c d ×ˢ closure (wallDom n) :=
      ⟨Ioo_subset_Icc_self hu.1, subset_closure (hsub hu.2)⟩
    obtain ⟨_, h0, h4, h4'⟩ := hz u hcl1 hSu
    have hβ : u.2.1 = r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h1 ⟨⟨hu.2.1.1, hlt⟩, hu.2.2⟩
      · exact h2 ⟨⟨hlt, hu.2.1.2⟩, hu.2.2⟩
    rcases hr' with h | h | h <;> rw [h] at hβ
    · exact h0 hβ
    · exact h4 hβ
    · exact h4' hβ

/-! ### The cell -/

/-- **Modulo four on `θ₁`.** Let `Φ` satisfy the hypotheses of the collar identity for the chart
`chart₁` of `θ₁`, be equivariant for the antipodal maps and the swap (through linear
automorphisms `T₀`, `T₁`, `Tτ` of the target, each with determinant of sign `(−1)^{n+1}`), and
have no zeros on the separators `β ∈ {0, ±π/4}` of the wall `y₀ = 0` for `t ∈ [0, 1]`. Then
`deg(Φ 0 ∘ chart₁, θ₁)` is divisible by four. -/
theorem four_dvd_degree_cell₁ {Φ : ℝ → Amb (n + 1) → ℝ × Dom n}
    (h : CollarHyp Φ chart₁ 0 (π / 2) (wallDom n))
    (T₀ T₁ Tτ : (ℝ × Dom n) ≃L[ℝ] (ℝ × Dom n))
    (heq₀ : ∀ t z, Φ t (Function.update z 0 (-z 0)) = T₀ (Φ t z))
    (heq₁ : ∀ t z, Φ t (Function.update z 1 (-z 1)) = T₁ (Φ t z))
    (heqτ : ∀ t z, Φ t (z ∘ Equiv.swap 0 1) = Tτ (Φ t z))
    (hT₀ : (SignType.sign (T₀ : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det : ℤ) = (-1) ^ (n + 1))
    (hT₁ : (SignType.sign (T₁ : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det : ℤ) = (-1) ^ (n + 1))
    (hTτ : (SignType.sign (Tτ : (ℝ × Dom n) →L[ℝ] (ℝ × Dom n)).det : ℤ) = (-1) ^ (n + 1))
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ wallDom n, (v.1 = 0 ∨ v.1 = π / 4 ∨ v.1 = -(π / 4)) →
      Φ t (chart₁ (0, v)) ≠ 0) :
    (4 : ℤ) ∣ brouwerDegree (fun u => Φ 0 (chart₁ u)) (cellDom₁ n) 0 := by
  have hc := collar_identity h
  -- the wall `x₁ = 0`
  have hHi : brouwerDegree (slabHi Φ chart₁ (π / 2)) (Ioo (π / 2) (π / 2 + 1) ×ˢ wallDom n)
      0 = 0 := by
    have hp := brouwerDegree_image_of_equivariant
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (negXW n)) T₀
      (A := slabHi Φ chart₁ (π / 2)) (P := Ioo (π / 2) (π / 2 + 1) ×ˢ wallDom n)
      fun u _ => by
        simp only [slabHi, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.coe_refl', id_eq]
        rw [chart₁_negXW, heq₀]
    rw [image_negXW_wallDom, sign_det_trans_symm, hT₀, det_slab_negXW, sign_neg_one_pow,
      ← pow_add] at hp
    have h2 : ((-1 : ℤ) ^ (n + 1 + n)) = -1 := by
      rw [show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; simp
    rw [h2] at hp
    linarith
  -- the wall `y₀ = 0`
  have hz : ∀ u ∈ Icc (0 - 1 : ℝ) 0 ×ˢ closure (wallDom n), slabLo Φ chart₁ 0 u = 0 →
      u ∈ Ioo (0 - 1 : ℝ) 0 ×ˢ wallDom n ∧ u.2.1 ≠ 0 ∧ u.2.1 ≠ π / 4 ∧ u.2.1 ≠ -(π / 4) := by
    intro u hu hSu
    have ht : 0 - u.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩
    have h0 : (0 : ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by positivity⟩
    have hw : u.2 ∈ wallDom n := by
      by_contra hn
      have hfr : u.2 ∈ frontier (wallDom n) := by
        rw [isOpen_wallDom.frontier_eq]; exact ⟨hu.2, hn⟩
      exact h.corner _ ht 0 h0 u.2 hfr hSu
    have hlo : u.1 ≠ 0 - 1 := fun he => by
      apply h.one 0 h0 u.2 hu.2
      simpa [slabLo, he] using hSu
    have hhi : u.1 ≠ 0 := fun he => by
      apply h.wallLo u.2 hu.2
      simpa [slabLo, he] using hSu
    refine ⟨⟨⟨lt_of_le_of_ne hu.1.1 (Ne.symm hlo), lt_of_le_of_ne hu.1.2 hhi⟩, hw⟩, ?_, ?_, ?_⟩
    · exact fun hb => hsep _ ht u.2 hw (Or.inl hb) hSu
    · exact fun hb => hsep _ ht u.2 hw (Or.inr (Or.inl hb)) hSu
    · exact fun hb => hsep _ ht u.2 hw (Or.inr (Or.inr hb)) hSu
  have hS := h.continuous_slabLo
  have hπ : 0 < π := pi_pos
  have s1 := slab_split_piece hS hz (p := -(π / 2)) (r := 0) (q := π / 2) (by linarith)
    (by linarith) le_rfl le_rfl (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have s2 := slab_split_piece hS hz (p := 0) (r := π / 4) (q := π / 2) (by linarith)
    (by linarith) (by linarith) le_rfl (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
  have s3 := slab_split_piece hS hz (p := -(π / 2)) (r := -(π / 4)) (q := 0) (by linarith)
    (by linarith) le_rfl (by linarith) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl))
  have hy : ∀ p q : ℝ, brouwerDegree (slabLo Φ chart₁ 0) (Ioo (0 - 1) 0 ×ˢ piece n (-q) (-p)) 0 =
      brouwerDegree (slabLo Φ chart₁ 0) (Ioo (0 - 1) 0 ×ˢ piece n p q) 0 := by
    intro p q
    have hp := brouwerDegree_image_of_equivariant
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (negYW n)) T₁
      (A := slabLo Φ chart₁ 0) (P := Ioo (0 - 1) 0 ×ˢ piece n p q)
      fun u _ => by
        simp only [slabLo, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.coe_refl', id_eq]
        rw [chart₁_negYW, heq₁]
    rw [image_negYW_piece, sign_det_trans_symm, hT₁, det_slab_negYW, sign_neg_one_pow,
      ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by ring, pow_mul] at hp
    simpa using hp
  have hτ : brouwerDegree (slabLo Φ chart₁ 0) (Ioo (0 - 1) 0 ×ˢ piece n 0 (π / 4)) 0 =
      brouwerDegree (slabLo Φ chart₁ 0) (Ioo (0 - 1) 0 ×ˢ piece n (π / 4) (π / 2)) 0 := by
    have hp := brouwerDegree_image_of_equivariant_affine
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (swapYW n)) Tτ (0, (π / 2, 0))
      (A := slabLo Φ chart₁ 0) (P := Ioo (0 - 1) 0 ×ˢ piece n (π / 4) (π / 2))
      fun u _ => by
        simp only [slabLo, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.coe_refl', id_eq, Prod.fst_add, Prod.snd_add, add_zero]
        rw [chart₁_swapYW, heqτ]
    rw [image_swapYW_piece, hTτ, det_slab_swapYW, sign_neg_one_pow, ← pow_add,
      show n + 1 + (n + 1) = 2 * (n + 1) by ring, pow_mul,
      show π / 2 - π / 2 = 0 by ring, show π / 2 - π / 4 = π / 4 by ring] at hp
    simpa using hp
  have hy1 := hy (π / 4) (π / 2)
  have hy2 := hy 0 (π / 4)
  rw [neg_zero] at hy2
  rw [hHi, show wallDom n = piece n (-(π / 2)) (π / 2) from rfl, s1, s2, s3, hy1, hy2, hτ] at hc
  show 4 ∣ brouwerDegree _ (Ioo 0 (π / 2) ×ˢ piece n (-(π / 2)) (π / 2)) 0
  exact ⟨-brouwerDegree (slabLo Φ chart₁ 0) (Ioo (0 - 1) 0 ×ˢ piece n (π / 4) (π / 2)) 0,
    by linarith⟩

end TopComb.Dihedral
