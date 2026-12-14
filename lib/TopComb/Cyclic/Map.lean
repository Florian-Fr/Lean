module

public import TopComb.Cyclic.Slots
public import TopComb.Prescribable.Inputs

@[expose] public section

/-!
# The `ℤ/r`-map `J_n → S(W_r^{⊕d})` for composite `r`

The vertex set is `Vtx r d = Option (Fin d × (Fin h × Fin 2 ⊕ Fin e))`, `h = ⌊(r-1)/2⌋`,
`e = (r-1) mod 2`, of cardinality `(r-1)d + 1`. Complex slot `(t, k)` owns the vertices
`cv t k 0`, `cv t k 1`, real slot `(t, q)` owns `rv t q`, and `none` is extra.

* `exists_map_of_slots`: slot values `vc`, `vr` that are continuous, have the right characters, and
  vanish (real parts, for real slots) on the cone only at zero weights give the map, via
  `normalize ∘ slotSum ∘ pad`.
* `effc`, `effr`: the efficient slot values (`pval` of the two vertices, `vval` of the vertex).
* The tight blocks: `exists_map_even` (`r` even, `r ≥ 6`), `exists_map_four` (`r = 4`, `d ≥ 3`),
  `exists_map_odd` (`r` odd composite, `d ≥ 2`).
* `exists_cyclic_equivariant_map_of_not_prime`: `OzaydinCyclicStatement r d` for all `r`, `d`.
-/

noncomputable section

open Finset Complex

namespace TopComb.Cyclic

variable {r d : ℕ}

/-- The vertex set: an extra vertex, two vertices per complex slot, one per real slot. -/
abbrev Vtx (r d : ℕ) := Option (Fin d × (Fin ((r - 1) / 2) × Fin 2 ⊕ Fin ((r - 1) % 2)))

/-- The vertex `b` of complex slot `(t, k)`. -/
def cv (t : Fin d) (k : Fin ((r - 1) / 2)) (b : Fin 2) : Vtx r d := some (t, Sum.inl (k, b))

/-- The vertex of real slot `(t, q)`. -/
def rv (t : Fin d) (q : Fin ((r - 1) % 2)) : Vtx r d := some (t, Sum.inr q)

theorem card_vtx : Fintype.card (Vtx r d) = (r - 1) * d + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have : (r - 1) / 2 * 2 + (r - 1) % 2 = r - 1 := by omega
  rw [this, mul_comm]

/-! ### Padding `J_n` into the cone over `Vtx r d` -/

/-- Extension by zero along an embedding of the vertices. -/
def pad {n : ℕ} (e : Fin (n + 1) ↪ Vtx r d) (z : Fin r → Fin (n + 1) → ℝ) :
    Fin r → Vtx r d → ℝ :=
  fun i => Function.extend e (z i) 0

theorem pad_apply_emb {n : ℕ} (e : Fin (n + 1) ↪ Vtx r d) (z : Fin r → Fin (n + 1) → ℝ)
    (i : Fin r) (u : Fin (n + 1)) : pad e z i (e u) = z i u :=
  e.injective.extend_apply _ _ _

theorem pad_apply_of_not_mem {n : ℕ} (e : Fin (n + 1) ↪ Vtx r d) (z : Fin r → Fin (n + 1) → ℝ)
    (i : Fin r) {v : Vtx r d} (hv : ¬ ∃ u, e u = v) : pad e z i v = 0 :=
  Function.extend_apply' _ _ _ hv

theorem continuous_pad {n : ℕ} (e : Fin (n + 1) ↪ Vtx r d) : Continuous (pad (r := r) e) := by
  refine continuous_pi fun i => continuous_pi fun v => ?_
  by_cases hv : ∃ u, e u = v
  · obtain ⟨u, rfl⟩ := hv
    simp only [pad_apply_emb]
    fun_prop
  · simp only [pad_apply_of_not_mem e _ i hv]
    exact continuous_const

theorem pad_tupAct {n : ℕ} (e : Fin (n + 1) ↪ Vtx r d) (π : Equiv.Perm (Fin r))
    (z : Fin r → Fin (n + 1) → ℝ) : pad e (tupAct π z) = tupAct π (pad e z) := rfl

theorem pad_mem_cone {n : ℕ} (e : Fin (n + 1) ↪ Vtx r d) {z : Fin r → Fin (n + 1) → ℝ}
    (hz : z ∈ J r n) : pad e z ∈ Cone r (Vtx r d) := by
  refine ⟨fun i v => ?_, fun v i i' hi hi' => ?_⟩
  · by_cases hv : ∃ u, e u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [pad_apply_emb]
      exact hz.1 i u
    · rw [pad_apply_of_not_mem e z i hv]
  · by_cases hv : ∃ u, e u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [pad_apply_emb] at hi hi'
      by_contra hne
      have hd := hz.2.2 i i' hne
      exact Finset.disjoint_left.mp hd (by simpa [supp] using hi) (by simpa [supp] using hi')
    · exact absurd (pad_apply_of_not_mem e z i hv) hi

/-! ### The general assembly -/

variable [NeZero r]

/-- **Assembly.** Slot values with the right characters, continuous, and vanishing on the cone only
at zero weights, give `OzaydinCyclicStatement`'s map for every `n ≤ (r-1)d`. -/
theorem exists_map_of_slots
    (vc : (Fin r → Vtx r d → ℝ) → Fin d → Fin ((r - 1) / 2) → ℂ)
    (vr : (Fin r → Vtx r d → ℝ) → Fin d → Fin ((r - 1) % 2) → ℂ)
    (hc : Continuous fun z => (vc z, vr z))
    (hec : ∀ z t k, vc (tupAct (finRotate r) z) t k = ψ r ((k.val + 1 : ℕ) : ZMod r) * vc z t k)
    (her : ∀ z t q, vr (tupAct (finRotate r) z) t q = ψ r (mm r) * vr z t q)
    (hnz : ∀ z ∈ Cone r (Vtx r d), (∀ t k, vc z t k = 0) → (∀ t q, (vr z t q).re = 0) →
      ∀ v, wt z v = 0)
    (n : ℕ) (hn : n ≤ (r - 1) * d) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) := by
  have hle : n + 1 ≤ Fintype.card (Vtx r d) := by
    rw [card_vtx]
    omega
  let e : Fin (n + 1) ↪ Vtx r d :=
    (Fin.castLEEmb hle).trans (Fintype.equivFin (Vtx r d)).symm.toEmbedding
  let Y : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ :=
    fun z => slotSum (vc (pad e z)) (vr (pad e z))
  have hY : Continuous Y := continuous_slotSum.comp (hc.comp (continuous_pad e))
  have hYW : ∀ z ∈ J r n, Y z ∈ Wne r d := by
    intro z hz
    refine ⟨slotSum_mem_W _ _, fun h0 => ?_⟩
    obtain ⟨h1, h2⟩ := slotSum_eq_zero h0
    have hw := hnz _ (pad_mem_cone e hz) h1 h2
    have hzero : ∀ i u, z i u = 0 := fun i u => by
      rw [← pad_apply_emb e z i u]
      exact eq_zero_of_wt_eq_zero (pad_mem_cone e hz) (hw _) i
    have := hz.2.1
    simp [hzero] at this
  refine ⟨fun z => normalize (Y z), continuousOn_normalize.comp hY.continuousOn hYW,
    fun z hz => normalize_mem_SW (hYW z hz), fun z _ => ?_⟩
  change normalize (slotSum (vc (pad e (tupAct _ z))) (vr (pad e (tupAct _ z)))) = _
  rw [pad_tupAct]
  have h1 : vc (tupAct (finRotate r) (pad e z)) =
      fun t k => ψ r ((k.val + 1 : ℕ) : ZMod r) * vc (pad e z) t k := by
    funext t k
    exact hec _ t k
  have h2 : vr (tupAct (finRotate r) (pad e z)) = fun t q => ψ r (mm r) * vr (pad e z) t q := by
    funext t q
    exact her _ t q
  rw [h1, h2, ← slotSum_tupAct, normalize_tupAct]

/-! ### Efficient slot values -/

/-- The efficient value of complex slot `(t, k)`: `pval_{k+1}` of its two vertices. -/
def effc (z : Fin r → Vtx r d → ℝ) (t : Fin d) (k : Fin ((r - 1) / 2)) : ℂ :=
  pval ((k.val + 1 : ℕ) : ZMod r) z (cv t k 0) (cv t k 1)

/-- The efficient value of real slot `(t, q)`: `vval_{r/2}` of its vertex. -/
def effr (z : Fin r → Vtx r d → ℝ) (t : Fin d) (q : Fin ((r - 1) % 2)) : ℂ :=
  vval (mm r) z (rv t q)

theorem effc_tupAct (z : Fin r → Vtx r d → ℝ) (t : Fin d) (k : Fin ((r - 1) / 2)) :
    effc (tupAct (finRotate r) z) t k = ψ r ((k.val + 1 : ℕ) : ZMod r) * effc z t k :=
  pval_tupAct _ _ _ _

theorem effr_tupAct (z : Fin r → Vtx r d → ℝ) (t : Fin d) (q : Fin ((r - 1) % 2)) :
    effr (tupAct (finRotate r) z) t q = ψ r (mm r) * effr z t q :=
  vval_tupAct _ _ _

theorem continuous_effc (t : Fin d) (k : Fin ((r - 1) / 2)) :
    Continuous fun z : Fin r → Vtx r d → ℝ => effc z t k :=
  continuous_pval _ _ _

theorem continuous_effr (t : Fin d) (q : Fin ((r - 1) % 2)) :
    Continuous fun z : Fin r → Vtx r d → ℝ => effr z t q :=
  continuous_vval _ _

theorem wt_cv_of_effc {z : Fin r → Vtx r d → ℝ} (hz : z ∈ Cone r (Vtx r d)) {t : Fin d}
    {k : Fin ((r - 1) / 2)} (h : effc z t k = 0) (b : Fin 2) : wt z (cv t k b) = 0 := by
  obtain ⟨h0, h1⟩ := pval_eq_zero hz h
  fin_cases b
  · exact h0
  · exact h1

/-- `ψ (r/2 · x) = ±1` for `r` even. -/
theorem ψ_mm_mul (hr : 2 ∣ r) (x : ZMod r) : ψ r (mm r * x) = 1 ∨ ψ r (mm r * x) = -1 := by
  have h : ψ r (mm r * x) * ψ r (mm r * x) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← two_mul, ← mul_assoc, mm,
      show (2 : ZMod r) * ((r / 2 : ℕ) : ZMod r) = ((2 * (r / 2) : ℕ) : ZMod r) by push_cast; ring,
      Nat.mul_div_cancel' hr, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  exact mul_self_eq_one_iff.mp h

theorem wt_eq_zero_of_vval_mm {V : Type*} {z : Fin r → V → ℝ} (hr : 2 ∣ r) (hz : z ∈ Cone r V)
    {v : V} (h : (vval (mm r) z v).re = 0) : wt z v = 0 := by
  obtain ⟨i₀, hi⟩ := exists_vval_eq hz v
  rw [hi] at h
  rcases ψ_mm_mul hr (ι i₀) with h1 | h1 <;> simp [h1] at h <;> linarith

theorem wt_rv_of_effr (hr : 2 ∣ r) {z : Fin r → Vtx r d → ℝ} (hz : z ∈ Cone r (Vtx r d))
    {t : Fin d} {q : Fin ((r - 1) % 2)} (h : (effr z t q).re = 0) : wt z (rv t q) = 0 :=
  wt_eq_zero_of_vval_mm hr hz h

/-! ### The tight block for even `r` -/

theorem eq_zero_of_sq_sub_sq {u v : ℂ} (h1 : u ^ 2 - v ^ 2 = 0)
    (h2 : (u * (starRingEnd ℂ) v).re = 0) : u = 0 ∧ v = 0 := by
  have h : (u - v) * (u + v) = 0 := by linear_combination h1
  have hu : u = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · rw [show v = u by linear_combination -h, Complex.mul_conj] at h2
      simpa [Complex.normSq_eq_zero] using h2
    · rw [show v = -u by linear_combination h, map_neg, mul_neg, Complex.mul_conj] at h2
      simpa [Complex.normSq_eq_zero] using h2
  subst hu
  simpa using h1

omit [NeZero r] in
theorem mm_add_mm (hr : 2 ∣ r) : mm r + mm r = 0 := by
  rw [mm, ← Nat.cast_add, show r / 2 + r / 2 = r by omega, ZMod.natCast_self]

theorem ψ_sq_tight (hr : 2 ∣ r) (u v : ℂ) :
    (ψ r 1 * u) ^ 2 - (ψ r (1 + mm r) * v) ^ 2 = ψ r 2 * (u ^ 2 - v ^ 2) := by
  have h1 : ψ r 1 ^ 2 = ψ r 2 := by
    rw [sq, ← AddChar.map_add_eq_mul, one_add_one_eq_two]
  have h2 : ψ r (1 + mm r) ^ 2 = ψ r 2 := by
    rw [sq, ← AddChar.map_add_eq_mul,
      show 1 + mm r + (1 + mm r) = 2 + (mm r + mm r) by ring, mm_add_mm hr, add_zero]
  linear_combination u ^ 2 * h1 - v ^ 2 * h2

theorem ψ_conj_tight (hr : 2 ∣ r) (u v : ℂ) :
    ψ r 1 * u * (starRingEnd ℂ) (ψ r (1 + mm r) * v) = ψ r (mm r) * (u * (starRingEnd ℂ) v) := by
  have h : ψ r 1 * (starRingEnd ℂ) (ψ r (1 + mm r)) = ψ r (mm r) := by
    rw [conj_ψ, ← AddChar.map_add_eq_mul]
    congr 1
    have := mm_add_mm hr
    linear_combination (-1 : ZMod r) * this
  rw [map_mul]
  linear_combination u * (starRingEnd ℂ) v * h

/-- **Tight block, `r` even, `r ≥ 6`.** `u = pval_1` of complex slot `(0, 1)` (character `2`),
`v = pval_{1+r/2}` of real slot `(0, ⋆)` and `none`; slot `(0, 1)` takes `u² - v²` and slot
`(0, ⋆)` takes `u v̄`. -/
theorem exists_map_even (hr6 : 6 ≤ r) (hev : 2 ∣ r) (hd : 1 ≤ d) (n : ℕ)
    (hn : n ≤ (r - 1) * d) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) := by
  obtain ⟨m, rfl⟩ := hev
  let t0 : Fin d := ⟨0, by omega⟩
  let k1 : Fin ((2 * m - 1) / 2) := ⟨1, by omega⟩
  let q0 : Fin ((2 * m - 1) % 2) := ⟨0, by omega⟩
  let u : (Fin (2 * m) → Vtx (2 * m) d → ℝ) → ℂ := fun z => pval 1 z (cv t0 k1 0) (cv t0 k1 1)
  let v : (Fin (2 * m) → Vtx (2 * m) d → ℝ) → ℂ :=
    fun z => pval (1 + mm (2 * m)) z (rv t0 q0) none
  have hu : Continuous u := continuous_pval _ _ _
  have hv : Continuous v := continuous_pval _ _ _
  have hk1 : ((k1.val + 1 : ℕ) : ZMod (2 * m)) = 2 := by
    simp only [k1]
    norm_num
  refine exists_map_of_slots
    (fun z t k => if t = t0 ∧ k = k1 then u z ^ 2 - v z ^ 2 else effc z t k)
    (fun z t q => if t = t0 then u z * (starRingEnd ℂ) (v z) else effr z t q) ?_ ?_ ?_ ?_ n hn
  · refine continuous_prodMk.mpr ⟨continuous_pi fun t => continuous_pi fun k => ?_,
      continuous_pi fun t => continuous_pi fun q => ?_⟩
    · split_ifs
      · fun_prop
      · exact continuous_effc t k
    · split_ifs
      · fun_prop
      · exact continuous_effr t q
  · intro z t k
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [u, v, pval_tupAct, hk1]
      exact ψ_sq_tight (dvd_mul_right 2 m) _ _
    · exact effc_tupAct z t k
  · intro z t q
    split_ifs with h
    · simp only [u, v, pval_tupAct]
      exact ψ_conj_tight (dvd_mul_right 2 m) _ _
    · exact effr_tupAct z t q
  · intro z hz hvc hvr
    have h1 : u z ^ 2 - v z ^ 2 = 0 := by simpa using hvc t0 k1
    have h2 : (u z * (starRingEnd ℂ) (v z)).re = 0 := by simpa using hvr t0 q0
    obtain ⟨hu0, hv0⟩ := eq_zero_of_sq_sub_sq h1 h2
    obtain ⟨wu0, wu1⟩ := pval_eq_zero hz hu0
    obtain ⟨wv0, wv1⟩ := pval_eq_zero hz hv0
    rintro (_ | ⟨t, ⟨k, b⟩ | q⟩)
    · exact wv1
    · by_cases h : t = t0 ∧ k = k1
      · obtain ⟨rfl, rfl⟩ := h
        fin_cases b
        · exact wu0
        · exact wu1
      · have := hvc t k
        simp only [h, ite_false] at this
        exact wt_cv_of_effc hz this b
    · by_cases h : t = t0
      · subst h
        have : q = q0 := Fin.ext (by have := q.isLt; omega)
        subst this
        exact wv0
      · have := hvr t q
        simp only [h, ite_false] at this
        exact wt_rv_of_effr (dvd_mul_right 2 m) hz this

/-- **Tight block, `r = 4`, `d ≥ 3`.** `u = pval_1` of the real slots `(0, ⋆)`, `(1, ⋆)`,
`v = pval_3` of the real slot `(2, ⋆)` and `none`, `P = u² - v²`; the real slots `(0, ⋆)`,
`(1, ⋆)`, `(2, ⋆)` take `P`, `-iP` and `u v̄`. -/
theorem exists_map_four (hd : 3 ≤ d) (n : ℕ) (hn : n ≤ (4 - 1) * d) :
    ∃ g : (Fin 4 → Fin (n + 1) → ℝ) → Fin 4 → Fin d → ℝ,
      ContinuousOn g (J 4 n) ∧ Set.MapsTo g (J 4 n) (SW 4 d) ∧
      ∀ z ∈ J 4 n, g (tupAct (finRotate 4) z) = tupAct (finRotate 4) (g z) := by
  let t0 : Fin d := ⟨0, by omega⟩
  let t1 : Fin d := ⟨1, by omega⟩
  let t2 : Fin d := ⟨2, by omega⟩
  let q0 : Fin ((4 - 1) % 2) := ⟨0, by omega⟩
  have h01 : t1 ≠ t0 := by simp [t0, t1, Fin.ext_iff]
  have h02 : t2 ≠ t0 := by simp [t0, t2, Fin.ext_iff]
  have h12 : t2 ≠ t1 := by simp [t1, t2, Fin.ext_iff]
  let u : (Fin 4 → Vtx 4 d → ℝ) → ℂ := fun z => pval 1 z (rv t0 q0) (rv t1 q0)
  let v : (Fin 4 → Vtx 4 d → ℝ) → ℂ := fun z => pval (1 + mm 4) z (rv t2 q0) none
  let P : (Fin 4 → Vtx 4 d → ℝ) → ℂ := fun z => u z ^ 2 - v z ^ 2
  have hu : Continuous u := continuous_pval _ _ _
  have hv : Continuous v := continuous_pval _ _ _
  have hm : (2 : ZMod 4) = mm 4 := rfl
  have h4 : (2 : ℕ) ∣ 4 := by norm_num
  have hP : ∀ z, P (tupAct (finRotate 4) z) = ψ 4 (mm 4) * P z := by
    intro z
    simp only [P, u, v, pval_tupAct]
    rw [← hm]
    exact ψ_sq_tight h4 _ _
  refine exists_map_of_slots (fun z t k => effc z t k)
    (fun z t q => if t = t0 then P z else if t = t1 then -I * P z else
      if t = t2 then u z * (starRingEnd ℂ) (v z) else effr z t q) ?_ ?_ ?_ ?_ n hn
  · refine continuous_prodMk.mpr ⟨continuous_pi fun t => continuous_pi fun k => ?_,
      continuous_pi fun t => continuous_pi fun q => ?_⟩
    · exact continuous_effc t k
    · split_ifs
      · fun_prop
      · fun_prop
      · fun_prop
      · exact continuous_effr t q
  · intro z t k
    exact effc_tupAct z t k
  · intro z t q
    split_ifs with h0 h1 h2
    · exact hP z
    · rw [hP]
      ring
    · simp only [u, v, pval_tupAct]
      exact ψ_conj_tight h4 _ _
    · exact effr_tupAct z t q
  · intro z hz hvc hvr
    have hr0 : (P z).re = 0 := by simpa using hvr t0 q0
    have hr1 : (-I * P z).re = 0 := by simpa [h01] using hvr t1 q0
    have hr2 : (u z * (starRingEnd ℂ) (v z)).re = 0 := by simpa [h02, h12] using hvr t2 q0
    have hP0 : P z = 0 := Complex.ext hr0 (by simpa using hr1)
    obtain ⟨hu0, hv0⟩ := eq_zero_of_sq_sub_sq hP0 hr2
    obtain ⟨wu0, wu1⟩ := pval_eq_zero hz hu0
    obtain ⟨wv0, wv1⟩ := pval_eq_zero hz hv0
    rintro (_ | ⟨t, ⟨k, b⟩ | q⟩)
    · exact wv1
    · exact wt_cv_of_effc hz (hvc t k) b
    · have : q = q0 := Fin.ext (by have := q.isLt; omega)
      subst this
      by_cases g0 : t = t0
      · subst g0
        exact wu0
      by_cases g1 : t = t1
      · subst g1
        exact wu1
      by_cases g2 : t = t2
      · subst g2
        exact wv0
      have := hvr t q0
      simp only [g0, g1, g2, ite_false] at this
      exact wt_rv_of_effr h4 hz this

/-! ### The tight block for odd composite `r` -/

theorem eq_zero_of_pow_sub_pow {p : ℕ} (hp : Odd p) {u v : ℂ} {w : ℝ} (hw : 0 ≤ w) {c : ℂ}
    (hc : c ^ p = 1) (h1 : u ^ p - v ^ p = 0) (h2 : (starRingEnd ℂ) u * v + w * c = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hX : ((starRingEnd ℂ) u * v) ^ p = ((Complex.normSq (v ^ p) : ℝ) : ℂ) := by
    rw [mul_pow, ← map_pow, show u ^ p = v ^ p by linear_combination h1,
      Complex.normSq_eq_conj_mul_self]
  have hY : ((starRingEnd ℂ) u * v) ^ p = -((w ^ p : ℝ) : ℂ) := by
    rw [show (starRingEnd ℂ) u * v = -(w * c) by linear_combination h2, neg_pow, mul_pow, hc,
      hp.neg_one_pow]
    push_cast
    ring
  have hR : Complex.normSq (v ^ p) = -(w ^ p) := by
    have := hX.symm.trans hY
    exact_mod_cast this
  have hn := Complex.normSq_nonneg (v ^ p)
  have hwp := pow_nonneg hw p
  have hp0 : p ≠ 0 := by have := hp.pos; omega
  have hv : v = 0 := by
    have : Complex.normSq (v ^ p) = 0 := by linarith
    exact (pow_eq_zero_iff (n := p) hp0).mp (Complex.normSq_eq_zero.mp this)
  have hw0 : w = 0 := (pow_eq_zero_iff (n := p) hp0).mp (by linarith)
  subst hv
  refine ⟨?_, rfl, hw0⟩
  have : u ^ p = 0 := by simpa [zero_pow hp0] using h1
  exact (pow_eq_zero_iff (n := p) hp0).mp this

/-- **Tight block, `r = p b` odd, `p, b ≥ 3`, `d ≥ 2`.** `u = pval_1` of complex slot
`(0, p-1)` (character `p`), `v = pval_{1+b}` of complex slot `(1, b-1)` (character `b`); slot
`(0, p-1)` takes `u^p - v^p`, slot `(1, b-1)` takes `ū v + vval_b(none)`. -/
theorem exists_map_odd {p b : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) (hb3 : 3 ≤ b) (hpb : p * b = r)
    (hodd : r % 2 = 1) (hd : 2 ≤ d) (n : ℕ) (hn : n ≤ (r - 1) * d) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) := by
  have h3p : 3 * p ≤ r := by rw [← hpb]; nlinarith
  have h3b : 3 * b ≤ r := by rw [← hpb]; nlinarith
  let t0 : Fin d := ⟨0, by omega⟩
  let t1 : Fin d := ⟨1, by omega⟩
  have h01 : t1 ≠ t0 := by simp [t0, t1, Fin.ext_iff]
  let kp : Fin ((r - 1) / 2) := ⟨p - 1, by omega⟩
  let kb : Fin ((r - 1) / 2) := ⟨b - 1, by omega⟩
  have hkp : ((kp.val + 1 : ℕ) : ZMod r) = p := by simp only [kp]; congr 1; omega
  have hkb : ((kb.val + 1 : ℕ) : ZMod r) = b := by simp only [kb]; congr 1; omega
  have hpbz : (p : ZMod r) * b = 0 := by rw [← Nat.cast_mul, hpb, ZMod.natCast_self]
  let u : (Fin r → Vtx r d → ℝ) → ℂ := fun z => pval 1 z (cv t0 kp 0) (cv t0 kp 1)
  let v : (Fin r → Vtx r d → ℝ) → ℂ := fun z => pval (1 + (b : ZMod r)) z (cv t1 kb 0) (cv t1 kb 1)
  have hu : Continuous u := continuous_pval _ _ _
  have hv : Continuous v := continuous_pval _ _ _
  have hw : Continuous fun z : Fin r → Vtx r d → ℝ => vval (b : ZMod r) z none := continuous_vval _ _
  have hpow : ∀ a : ZMod r, ψ r a ^ p = ψ r (p * a) := fun a => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  refine exists_map_of_slots
    (fun z t k => if t = t0 ∧ k = kp then u z ^ p - v z ^ p else
      if t = t1 ∧ k = kb then (starRingEnd ℂ) (u z) * v z + vval (b : ZMod r) z none
      else effc z t k)
    (fun z t q => effr z t q) ?_ ?_ ?_ ?_ n hn
  · refine continuous_prodMk.mpr ⟨continuous_pi fun t => continuous_pi fun k => ?_,
      continuous_pi fun t => continuous_pi fun q => continuous_effr t q⟩
    split_ifs
    · fun_prop
    · fun_prop
    · exact continuous_effc t k
  · intro z t k
    split_ifs with h0 h1
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [u, v, pval_tupAct, hkp, mul_pow, hpow]
      rw [show (p : ZMod r) * (1 + b) = p * 1 + p * b by ring, hpbz, add_zero, mul_one]
      ring
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [u, v, pval_tupAct, vval_tupAct, hkb, map_mul, conj_ψ]
      have : ψ r (-1) * ψ r (1 + b) = ψ r b := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      linear_combination (starRingEnd ℂ (u z)) * v z * this
    · exact effc_tupAct z t k
  · intro z t q
    exact effr_tupAct z t q
  · intro z hz hvc _
    obtain ⟨i₀, hi⟩ := exists_vval_eq hz (none : Vtx r d)
    have h1 : u z ^ p - v z ^ p = 0 := by simpa using hvc t0 kp
    have h2 : (starRingEnd ℂ) (u z) * v z + (wt z none : ℂ) * ψ r (b * ι i₀) = 0 := by
      have := hvc t1 kb
      simp only [h01, false_and, ite_false, and_self, ite_true] at this
      rwa [hi] at this
    have hc : ψ r (b * ι i₀) ^ p = 1 := by
      rw [hpow, ← mul_assoc, hpbz, zero_mul, AddChar.map_zero_eq_one]
    obtain ⟨hu0, hv0, hw0⟩ := eq_zero_of_pow_sub_pow hp (wt_nonneg hz none) hc h1 h2
    obtain ⟨wu0, wu1⟩ := pval_eq_zero hz hu0
    obtain ⟨wv0, wv1⟩ := pval_eq_zero hz hv0
    rintro (_ | ⟨t, ⟨k, c⟩ | q⟩)
    · exact hw0
    · by_cases g0 : t = t0 ∧ k = kp
      · obtain ⟨rfl, rfl⟩ := g0
        fin_cases c
        · exact wu0
        · exact wu1
      by_cases g1 : t = t1 ∧ k = kb
      · obtain ⟨rfl, rfl⟩ := g1
        fin_cases c
        · exact wv0
        · exact wv1
      have := hvc t k
      simp only [g0, g1, ite_false] at this
      exact wt_cv_of_effc hz this c
    · exact absurd q.isLt (by omega)

end TopComb.Cyclic

namespace TopComb

/-- **(OZ^cyc_{r,d})** for every `r` and `d`: an explicit `ℤ/r`-map `J_n → S(W_r^{⊕d})` for
composite `r ≥ 4`, `d ≥ 3`, `n ≤ (r-1)d`. -/
theorem exists_cyclic_equivariant_map_of_not_prime (r d : ℕ) : OzaydinCyclicStatement r d := by
  intro hr hnp hd n hn
  have : NeZero r := ⟨by omega⟩
  rcases Nat.even_or_odd r with hev | hodd
  · have h2 : 2 ∣ r := even_iff_two_dvd.mp hev
    by_cases h4 : r = 4
    · subst h4
      exact Cyclic.exists_map_four hd n hn
    · exact Cyclic.exists_map_even (by obtain ⟨k, hk⟩ := h2; omega) h2 (by omega) n hn
  · have hr1 : r ≠ 1 := by omega
    have hpp := Nat.minFac_prime hr1
    set p := r.minFac with hpdef
    have hpr : p ∣ r := Nat.minFac_dvd r
    have hp2 : p ≠ 2 := by
      intro h
      rw [h] at hpr
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpr)
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hpr
    have hsq : p ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
    have hpb : p ≤ b := by
      rw [hb, sq] at hsq
      exact Nat.le_of_mul_le_mul_left hsq (by omega)
    exact Cyclic.exists_map_odd hpodd hp3 (by omega) hb.symm (Nat.odd_iff.mp hodd) (by omega) n hn

@[deprecated (since := "2026-12-13")] alias ozaydinCyclicInput :=
  exists_cyclic_equivariant_map_of_not_prime

end TopComb
