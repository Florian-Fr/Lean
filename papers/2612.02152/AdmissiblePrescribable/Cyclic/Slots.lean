module

public import AdmissiblePrescribable.Basic.Rep
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section

/-!
# Characters of `ℤ/r`, vertex values and slots

`ψ r = ZMod.stdAddChar`, `ψ r a = exp (2πi a/r)`, and `ι : Fin r → ZMod r` is the bijection
`i ↦ i`. The rotation `finRotate r` acts on `Fin r → V → ℝ` by `tupAct`.

* `vval j z v = ∑ i, z i v · ψ (j ι i)` is linear in `z` and has character `j`
  (`vval_tupAct`). On the cone `Cone r V` (nonnegative, at most one position per vertex) it is
  `wt z v · ψ (j ι i₀)` (`exists_vval_eq`).
* `pval j z a b = vval j z a + c₀ vval j z b` with `c₀ = exp (πi/(2r))` vanishes on the cone
  only if both weights vanish (`pval_eq_zero`): `c₀ ψ x ≠ -1` by parity.
* `emb j c i = Re (c ψ (-j ι i))` embeds a value of character `j` into `W_r`; `slotSum` sums
  `h = ⌊(r-1)/2⌋` complex slots of characters `1, …, h` and `e = (r-1) mod 2` real slots of
  character `r/2` in each of `d` coordinates. `slotSum_mem_W`, `slotSum_tupAct`, and
  `slotSum_eq_zero` (independence, by Fourier inversion).
-/

noncomputable section

open Finset Complex

namespace AdmissiblePrescribable.Cyclic

variable {r : ℕ} [NeZero r]

/-! ### The character `ψ` and the index map `ι` -/

/-- The standard additive character `ψ r a = exp (2πi a/r)` of `ZMod r`. -/
abbrev ψ (r : ℕ) [NeZero r] : AddChar (ZMod r) ℂ := ZMod.stdAddChar

/-- `Fin r → ZMod r`, `i ↦ i`. -/
def ι (i : Fin r) : ZMod r := (i.val : ZMod r)

theorem ι_add_one (i : Fin r) : ι (i + 1) = ι i + 1 := by
  simp [ι, Fin.val_add, ZMod.natCast_mod]

theorem ι_finRotate_symm (i : Fin r) : ι ((finRotate r).symm i) = ι i - 1 := by
  have h := ι_add_one ((finRotate r).symm i)
  rw [← finRotate_apply, Equiv.apply_symm_apply] at h
  rw [h]
  ring

omit [NeZero r] in
theorem ι_injective : Function.Injective (ι (r := r)) := by
  intro a b h
  have h' := (ZMod.natCast_eq_natCast_iff' a.val b.val r).mp h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
  exact Fin.ext h'

theorem ι_bijective : Function.Bijective (ι (r := r)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨ι_injective, by simp [ZMod.card]⟩

theorem sum_ψ_mul (b : ZMod r) :
    ∑ i : Fin r, ψ r (b * ι i) = if b = 0 then (r : ℂ) else 0 := by
  rw [ι_bijective.sum_comp (fun x => ψ r (b * x))]
  simp_rw [mul_comm b]
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar r)]
  split_ifs <;> simp [ZMod.card]

omit [NeZero r] in
theorem natCast_ne_zero {x : ℕ} (h0 : 0 < x) (hx : x < r) : (x : ZMod r) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_natCast_iff' x 0 r).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hx, Nat.zero_mod] at this
  omega

omit [NeZero r] in
theorem natCast_inj {x y : ℕ} (hx : x < r) (hy : y < r) (h : (x : ZMod r) = y) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x y r).mp h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem ψ_ne_zero (a : ZMod r) : ψ r a ≠ 0 := by
  intro h
  have := AddChar.norm_apply (ψ r) a
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem conj_ψ (a : ZMod r) : (starRingEnd ℂ) (ψ r a) = ψ r (-a) :=
  (AddChar.map_neg_eq_conj (ψ r) a).symm

theorem ψ_mul_conj (a : ZMod r) : ψ r a * (starRingEnd ℂ) (ψ r a) = 1 := by
  rw [conj_ψ, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-! ### Vertex values -/

variable {V : Type*} [Fintype V]

/-- The vertex value `vval j z v = ∑ i, z i v · ψ (j ι i)`. -/
def vval (j : ZMod r) (z : Fin r → V → ℝ) (v : V) : ℂ :=
  ∑ i, (z i v : ℂ) * ψ r (j * ι i)

omit [Fintype V] in
theorem vval_tupAct (j : ZMod r) (z : Fin r → V → ℝ) (v : V) :
    vval j (tupAct (finRotate r) z) v = ψ r j * vval j z v := by
  unfold vval
  simp only [tupAct_apply]
  rw [← Equiv.sum_comp (finRotate r), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.symm_apply_apply, finRotate_apply, ι_add_one, mul_add, mul_one,
    AddChar.map_add_eq_mul]
  ring

omit [Fintype V] in
theorem continuous_vval (j : ZMod r) (v : V) :
    Continuous fun z : Fin r → V → ℝ => vval j z v := by
  unfold vval
  fun_prop

/-- The cone over the deleted join on the vertex set `V`: nonnegative, and each vertex has at most
one position. -/
def Cone (r : ℕ) (V : Type*) : Set (Fin r → V → ℝ) :=
  {z | (∀ i v, 0 ≤ z i v) ∧ ∀ v i i', z i v ≠ 0 → z i' v ≠ 0 → i = i'}

/-- The weight `∑ i, z i v` of a vertex. -/
def wt (z : Fin r → V → ℝ) (v : V) : ℝ :=
  ∑ i, z i v

omit [NeZero r] [Fintype V] in
theorem wt_nonneg {z : Fin r → V → ℝ} (hz : z ∈ Cone r V) (v : V) : 0 ≤ wt z v :=
  Finset.sum_nonneg fun i _ => hz.1 i v

omit [NeZero r] [Fintype V] in
theorem eq_zero_of_wt_eq_zero {z : Fin r → V → ℝ} (hz : z ∈ Cone r V) {v : V} (h : wt z v = 0)
    (i : Fin r) : z i v = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz.1 i v).mp h i (mem_univ i)

omit [Fintype V] in
theorem exists_vval_eq {z : Fin r → V → ℝ} (hz : z ∈ Cone r V) (v : V) :
    ∃ i₀ : Fin r, ∀ j, vval j z v = (wt z v : ℂ) * ψ r (j * ι i₀) := by
  by_cases h : ∃ i₀, z i₀ v ≠ 0
  · obtain ⟨i₀, h0⟩ := h
    have hz' : ∀ i, i ≠ i₀ → z i v = 0 := fun i hi => by
      by_contra hne
      exact hi (hz.2 v i i₀ hne h0)
    refine ⟨i₀, fun j => ?_⟩
    unfold vval wt
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hz' i hi]) (by simp),
      Finset.sum_eq_single i₀ (fun i _ hi => hz' i hi) (by simp)]
  · simp only [not_exists, not_not] at h
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩, fun j => by simp [vval, wt, h]⟩

/-! ### Pair values -/

/-- `c₀ = exp (πi/(2r))`. -/
def c₀ (r : ℕ) : ℂ := Complex.exp (((Real.pi / (2 * r) : ℝ) : ℂ) * I)

omit [NeZero r] in
theorem norm_c₀ : ‖c₀ r‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem c₀_mul_ψ_ne_neg_one (x : ZMod r) : c₀ r * ψ r x ≠ -1 := by
  intro h
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, c₀, ← Complex.exp_add] at h
  have h1 : Complex.exp (((Real.pi / (2 * r) : ℝ) : ℂ) * I + 2 * Real.pi * I * x.val / r
      + Real.pi * I) = 1 := by
    rw [Complex.exp_add, h, Complex.exp_pi_mul_I]
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have key : ((1 + 4 * x.val + 2 * r : ℤ) : ℂ) = ((4 * n * r : ℤ) : ℂ) := by
    push_cast at hn ⊢
    field_simp at hn
    linear_combination hn
  have key' : (1 + 4 * x.val + 2 * r : ℤ) = 2 * (2 * n * r) := by
    have := Int.cast_injective (α := ℂ) key
    linear_combination this
  generalize 2 * n * (r : ℤ) = k at key'
  omega

theorem add_c₀_mul_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ZMod r)
    (h : (a : ℂ) + c₀ r * b * ψ r x = 0) : a = 0 ∧ b = 0 := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst hb0
    simpa using h
  · exfalso
    have hcx : c₀ r * ψ r x = -((a / b : ℝ) : ℂ) := by
      have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbpos.ne'
      push_cast
      field_simp
      linear_combination h
    have hn : ‖c₀ r * ψ r x‖ = 1 := by rw [norm_mul, norm_c₀, AddChar.norm_apply, one_mul]
    rw [hcx, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ha hbpos.le)] at hn
    rw [hn] at hcx
    exact c₀_mul_ψ_ne_neg_one x (by simpa using hcx)

/-- The pair value `pval j z a b = vval j z a + c₀ vval j z b`. -/
def pval (j : ZMod r) (z : Fin r → V → ℝ) (a b : V) : ℂ :=
  vval j z a + c₀ r * vval j z b

omit [Fintype V] in
theorem pval_tupAct (j : ZMod r) (z : Fin r → V → ℝ) (a b : V) :
    pval j (tupAct (finRotate r) z) a b = ψ r j * pval j z a b := by
  simp only [pval, vval_tupAct]
  ring

omit [Fintype V] in
theorem continuous_pval (j : ZMod r) (a b : V) :
    Continuous fun z : Fin r → V → ℝ => pval j z a b := by
  unfold pval
  have := continuous_vval (r := r) j a
  have := continuous_vval (r := r) j b
  fun_prop

omit [Fintype V] in
theorem pval_eq_zero {z : Fin r → V → ℝ} (hz : z ∈ Cone r V) {j : ZMod r} {a b : V}
    (h : pval j z a b = 0) : wt z a = 0 ∧ wt z b = 0 := by
  obtain ⟨ia, ha⟩ := exists_vval_eq hz a
  obtain ⟨ib, hb⟩ := exists_vval_eq hz b
  rw [pval, ha, hb] at h
  have h' : ψ r (j * ι ia) * ((wt z a : ℂ) + c₀ r * wt z b * ψ r (j * ι ib - j * ι ia)) = 0 := by
    rw [AddChar.map_sub_eq_div]
    have := ψ_ne_zero (j * ι ia)
    field_simp
    linear_combination h
  exact add_c₀_mul_eq_zero (wt_nonneg hz a) (wt_nonneg hz b) _
    ((mul_eq_zero.mp h').resolve_left (ψ_ne_zero _))

/-! ### Slots -/

/-- The character `r/2` of the real slots. -/
def mm (r : ℕ) : ZMod r := ((r / 2 : ℕ) : ZMod r)

/-- `emb j c i = Re (c ψ (-j ι i))`: a value of character `j` as a function on `Fin r`. -/
def emb (j : ZMod r) (c : ℂ) (i : Fin r) : ℝ :=
  (c * ψ r (-(j * ι i))).re

theorem emb_finRotate_symm (j : ZMod r) (c : ℂ) (i : Fin r) :
    emb j c ((finRotate r).symm i) = emb j (ψ r j * c) i := by
  unfold emb
  rw [ι_finRotate_symm]
  congr 1
  rw [show -(j * (ι i - 1)) = j + -(j * ι i) by ring, AddChar.map_add_eq_mul]
  ring

theorem sum_emb (j : ZMod r) (hj : j ≠ 0) (c : ℂ) : ∑ i, emb j c i = 0 := by
  have h := sum_ψ_mul (r := r) (-j)
  rw [ite_eq_right (neg_ne_zero.mpr hj)] at h
  unfold emb
  rw [← Complex.re_sum, ← Finset.mul_sum]
  simp_rw [← neg_mul]
  rw [h, mul_zero, Complex.zero_re]

theorem sum_emb_mul (a j : ZMod r) (c : ℂ) :
    ∑ i, (emb j c i : ℂ) * ψ r (a * ι i) =
      (r / 2 : ℂ) * ((if a - j = 0 then c else 0) +
        (if a + j = 0 then (starRingEnd ℂ) c else 0)) := by
  have hre : ∀ w : ℂ, (w.re : ℂ) = (w + (starRingEnd ℂ) w) / 2 := fun w => by
    rw [Complex.re_eq_add_conj]
  have h1 := sum_ψ_mul (r := r) (a - j)
  have h2 := sum_ψ_mul (r := r) (a + j)
  have expand : ∀ i : Fin r, (emb j c i : ℂ) * ψ r (a * ι i) =
      c / 2 * ψ r ((a - j) * ι i) + (starRingEnd ℂ) c / 2 * ψ r ((a + j) * ι i) := by
    intro i
    rw [emb, hre, map_mul, conj_ψ, neg_neg]
    rw [show (a - j) * ι i = -(j * ι i) + a * ι i by ring,
      show (a + j) * ι i = j * ι i + a * ι i by ring, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  split_ifs <;> ring

variable {d : ℕ}

/-- The sum over `d` coordinates of `⌊(r-1)/2⌋` complex slots of characters `1, …, ⌊(r-1)/2⌋` and
`(r-1) mod 2` real slots of character `r/2`. -/
def slotSum (vc : Fin d → Fin ((r - 1) / 2) → ℂ) (vr : Fin d → Fin ((r - 1) % 2) → ℂ) :
    Fin r → Fin d → ℝ :=
  fun i t => ∑ k : Fin ((r - 1) / 2), emb ((k.val + 1 : ℕ) : ZMod r) (vc t k) i +
    ∑ q : Fin ((r - 1) % 2), emb (mm r) (vr t q) i

omit [NeZero r] in
theorem natCast_succ_ne_zero (k : Fin ((r - 1) / 2)) : ((k.val + 1 : ℕ) : ZMod r) ≠ 0 :=
  natCast_ne_zero (by omega) (by have := k.isLt; omega)

omit [NeZero r] in
theorem mm_ne_zero (q : Fin ((r - 1) % 2)) : mm r ≠ 0 := by
  have := q.isLt
  exact natCast_ne_zero (by omega) (by omega)

theorem slotSum_mem_W (vc : Fin d → Fin ((r - 1) / 2) → ℂ) (vr : Fin d → Fin ((r - 1) % 2) → ℂ) :
    slotSum vc vr ∈ W r d := by
  change ∑ i, slotSum vc vr i = 0
  funext t
  simp only [Finset.sum_apply, slotSum, Pi.zero_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_eq_zero fun k _ => sum_emb _ (natCast_succ_ne_zero k) _, zero_add, Finset.sum_comm,
    Finset.sum_eq_zero fun q _ => sum_emb _ (mm_ne_zero q) _]

theorem slotSum_tupAct (vc : Fin d → Fin ((r - 1) / 2) → ℂ)
    (vr : Fin d → Fin ((r - 1) % 2) → ℂ) :
    tupAct (finRotate r) (slotSum vc vr) =
      slotSum (fun t k => ψ r ((k.val + 1 : ℕ) : ZMod r) * vc t k)
        (fun t q => ψ r (mm r) * vr t q) := by
  funext i t
  simp only [tupAct_apply, slotSum, emb_finRotate_symm]

theorem continuous_slotSum :
    Continuous fun p : (Fin d → Fin ((r - 1) / 2) → ℂ) × (Fin d → Fin ((r - 1) % 2) → ℂ) =>
      slotSum (r := r) p.1 p.2 := by
  unfold slotSum emb
  fun_prop

/-- Independence of the slots: if `slotSum vc vr = 0` then every complex slot value vanishes and
every real slot value has real part `0`. -/
theorem slotSum_eq_zero {vc : Fin d → Fin ((r - 1) / 2) → ℂ}
    {vr : Fin d → Fin ((r - 1) % 2) → ℂ} (h : slotSum vc vr = 0) :
    (∀ t k, vc t k = 0) ∧ ∀ t q, (vr t q).re = 0 := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  -- the Fourier coefficient of coordinate `t` at `a`
  have four : ∀ t (a : ZMod r),
      ∑ k : Fin ((r - 1) / 2), (r / 2 : ℂ) *
          ((if a - ((k.val + 1 : ℕ) : ZMod r) = 0 then vc t k else 0) +
            (if a + ((k.val + 1 : ℕ) : ZMod r) = 0 then (starRingEnd ℂ) (vc t k) else 0)) +
        ∑ q : Fin ((r - 1) % 2), (r / 2 : ℂ) *
          ((if a - mm r = 0 then vr t q else 0) +
            (if a + mm r = 0 then (starRingEnd ℂ) (vr t q) else 0)) = 0 := by
    intro t a
    have h0 : ∑ i, ((slotSum vc vr i t : ℝ) : ℂ) * ψ r (a * ι i) = 0 := by
      simp [h]
    have e1 : ∑ i, ((slotSum vc vr i t : ℝ) : ℂ) * ψ r (a * ι i) =
        ∑ k : Fin ((r - 1) / 2), ∑ i, (emb ((k.val + 1 : ℕ) : ZMod r) (vc t k) i : ℂ) *
            ψ r (a * ι i) +
          ∑ q : Fin ((r - 1) % 2), ∑ i, (emb (mm r) (vr t q) i : ℂ) * ψ r (a * ι i) := by
      simp only [slotSum, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul,
        Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      rw [Finset.sum_comm]
    rw [e1] at h0
    simpa only [sum_emb_mul] using h0
  have hlt : ∀ k : Fin ((r - 1) / 2), k.val + 1 < r := fun k => by have := k.isLt; omega
  constructor
  · intro t k₀
    have hf := four t ((k₀.val + 1 : ℕ) : ZMod r)
    rw [Finset.sum_eq_single k₀] at hf
    · rw [Finset.sum_eq_zero] at hf
      · rw [sub_self, ite_eq_left rfl, ite_eq_right, add_zero, add_zero] at hf
        · exact ((mul_eq_zero.mp hf).resolve_left (by simpa using hr0))
        · rw [← Nat.cast_add]
          exact natCast_ne_zero (by omega) (by have := k₀.isLt; omega)
      · intro q _
        have hq := q.isLt
        rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
        · rw [mm, ← Nat.cast_add]
          exact natCast_ne_zero (by omega) (by have := k₀.isLt; omega)
        · rw [sub_eq_zero, mm]
          intro he
          have := natCast_inj (hlt k₀) (by omega) he
          have := k₀.isLt
          omega
    · intro k _ hk
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rw [← Nat.cast_add]
        exact natCast_ne_zero (by omega) (by have := k₀.isLt; have := k.isLt; omega)
      · rw [sub_eq_zero]
        intro he
        exact hk (Fin.ext (by have := natCast_inj (hlt k₀) (hlt k) he; omega)).symm
    · simp
  · intro t q
    have hq := q.isLt
    have hf := four t (mm r)
    rw [Finset.sum_eq_zero, zero_add] at hf
    · have hq1 : Subsingleton (Fin ((r - 1) % 2)) := by
        constructor
        intro a b
        exact Fin.ext (by omega)
      rw [Finset.sum_eq_single q (fun q' _ hq' => absurd (Subsingleton.elim q' q) hq')
        (by simp), sub_self, ite_eq_left rfl, ite_eq_left] at hf
      · rw [Complex.add_conj] at hf
        have := (mul_eq_zero.mp hf).resolve_left (by simpa using hr0)
        have h2 : ((2 * (vr t q).re : ℝ) : ℂ) = 0 := by exact_mod_cast this
        have : 2 * (vr t q).re = 0 := by exact_mod_cast h2
        linarith
      · rw [mm, ← Nat.cast_add, show r / 2 + r / 2 = r by omega, ZMod.natCast_self]
    · intro k _
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rw [mm, ← Nat.cast_add]
        exact natCast_ne_zero (by omega) (by have := k.isLt; omega)
      · rw [sub_eq_zero, mm]
        intro he
        have := natCast_inj (by omega) (hlt k) he
        have := k.isLt
        omega

end AdmissiblePrescribable.Cyclic
