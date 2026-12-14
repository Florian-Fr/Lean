module

public import TopComb.MassPartition.MomentCurve.ReferenceKBasic

/-!
# The zeros of the reference map in the cell `θ_{k,ℓ}`

Let `[a_l, b_l]` be ordered disjoint parameter intervals right of `ℓ` on the binomial curve, with
`(k + 1) d = (2^{k+1} − 1) j + ℓ` and `ℓ < d`. A zero `x` of the reference map `refMapK a b` in
the slice `sliceK ℓ` (the hyperplane `x₀` passes through `γ(0), …, γ(ℓ − 1)`, by Lemma 3.13) is an
equipartition of the intervals one of whose hyperplanes passes through these `ℓ` points; its
polynomials have the zero structure of arXiv:1509.02959, Lemma 4.2
(`grayZeros_of_refMapK_eq_zero`). In particular `γ(ℓ)` is not on `x₀`
(`coord_ell_ne_zero_of_refMapK_eq_zero`) and `γ(0)` is on no other hyperplane
(`coord_zero_ne_zero_of_refMapK_eq_zero`).

The intervals are *generic* (`RefGenericK`) if the values `|⟨x_r, γ(0)⟩|` of the hyperplanes of
every such zero are pairwise distinct. For generic intervals:

* `refMapK_ne_zero_of_wall`: the reference map has no zeros on the boundary of the closed cell
  `θ_{k,ℓ}` in the slice;
* `eq_of_mem_thetaK_of_wkAct_mem`: every `W_{k+1}`-orbit meets `θ_{k,ℓ}` at most once (this needs
  no genericity), and `exists_wkAct_mem_thetaK`: every zero in the slice has a translate in
  `θ_{k,ℓ}`;
* `ncard_zeros_thetaK`, `finite_zeros_thetaK`: the zeros of the reference map in `θ_{k,ℓ}` are
  one representative for every orbit of the equipartitions of Theorem 1.3, so there are
  `numEquiparting j (k + 1) d ℓ` of them.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory
open TopComb.Products TopComb.GrayCode TopComb.Hyperoctahedral

namespace TopComb.MassPartition

variable {d j k : ℕ}

/-! ### The prescribed points `0, 1, …, ℓ − 1` -/

/-- The parameters `0, 1, …, ℓ − 1`. -/
def natPts (ℓ : ℕ) : Fin ℓ → ℝ := fun m => ((m : ℕ) : ℝ)

theorem natPts_injective (ℓ : ℕ) : Function.Injective (natPts ℓ) := fun m m' h =>
  Fin.ext (by simpa [natPts] using h)

/-- The set of the parameters `0, 1, …, ℓ − 1`. -/
abbrev natPtSet (ℓ : ℕ) : Finset ℝ := (univ : Finset (Fin ℓ)).image (natPts ℓ)

theorem mem_natPtSet {ℓ : ℕ} {z : ℝ} : z ∈ natPtSet ℓ ↔ ∃ n : ℕ, n < ℓ ∧ (n : ℝ) = z := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, natPts]
  exact ⟨fun ⟨m, h⟩ => ⟨m, m.isLt, h⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩⟩

theorem card_natPtSet (ℓ : ℕ) : (natPtSet ℓ).card = ℓ := card_image_points (natPts_injective ℓ)

/-! ### Zeros of the reference map -/

theorem measureReal_intervalMass_orthant (γ : PolyCurve d) {s t : ℝ} (hst : s < t)
    (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (β : Fin k → ZMod 2) :
    (γ.intervalMass s t).real (orthant x β) =
      volume.real (signRegion (fun i => γ.valPoly (x i)) s t β) / (t - s) := by
  rw [measureReal_def, γ.intervalMass_orthant, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (sub_pos.mpr hst).le]
  rfl

theorem valPoly_binTuple (x : Fin k → Examples.Sphere d) :
    (fun i => (binomialCurve d).valPoly (binTuple x i : EuclideanSpace ℝ (Fin (d + 1)))) =
      fun i => binVal (x i : EuclideanSpace ℝ (Fin (d + 1))) := by
  funext i
  exact valPoly_libCoord _

/-- **The zeros of the reference map**: every sign region of every interval has the length
`|I_l|/2^k`. -/
theorem refMapK_eq_zero_iff {a b : Fin j → ℝ} (hab : ∀ l, a l < b l)
    (x : Fin k → Examples.Sphere d) :
    refMapK a b x = 0 ↔ ∀ l β, volume.real (signRegion
      (fun i => binVal (x i : EuclideanSpace ℝ (Fin (d + 1)))) (a l) (b l) β) =
        (b l - a l) / 2 ^ k := by
  rw [refMapK, testMap_eq_zero_iff]
  refine forall_congr' fun l => forall_congr' fun β => ?_
  rw [measureReal_univ_refMass hab, refMass, measureReal_intervalMass_orthant _ (hab l),
    valPoly_binTuple]
  have hL : 0 < b l - a l := sub_pos.mpr (hab l)
  rw [div_eq_iff hL.ne']
  constructor <;> intro h <;> [rw [h]; rw [h]] <;> field_simp

/-- The reference map vanishes exactly on the equipartitions of Theorem 1.3, read in the paper's
coordinates. -/
theorem binTuple_mem_intervalEquiparts_iff {a b : Fin j → ℝ} (hab : ∀ l, a l < b l) {ℓ : ℕ}
    (q : Fin ℓ → ℝ) (x : Fin k → Examples.Sphere d) :
    binTuple x ∈ intervalEquiparts (binomialCurve d) a b q ↔
      refMapK a b x = 0 ∧
        ∃ r, ∀ m, (binVal (x r : EuclideanSpace ℝ (Fin (d + 1)))).eval (q m) = 0 := by
  rw [mem_intervalEquiparts, refMapK_eq_zero_iff hab]
  refine and_congr (forall_congr' fun l => forall_congr' fun β => ?_) ?_
  · rw [(binomialCurve d).intervalMass_orthant_eq_iff (hab l), valPoly_binTuple]
  · simp only [binTuple, hypValue_binSph_point]

section Zeros

variable {ℓ : Fin d} {a b : Fin j → ℝ}

/-- **The zero structure at a zero in the slice** (arXiv:1509.02959, Lemma 4.2): the polynomials of
a zero of the reference map in `sliceK ℓ` have the structure `GrayZeros`, with the points
`0, …, ℓ − 1` on the hyperplane `x₀`, and the blocks of the sign matrix are injective. -/
theorem grayZeros_of_refMapK_eq_zero (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) {x : Fin (k + 1) → Examples.Sphere d}
    (hx : x ∈ sliceK ℓ) (h0 : refMapK a b x = 0) :
    GrayZeros (fun i => binVal (x i : EuclideanSpace ℝ (Fin (d + 1)))) a b (natPtSet ℓ) 0 d ∧
      ∀ l, Function.Injective
        (signMatrix (fun i => binVal (x i : EuclideanSpace ℝ (Fin (d + 1)))) a b l) := by
  refine GrayZeros.of_measureReal_signRegion hI (fun i => binVal_ne_zero _)
    (fun i => natDegree_binVal_le _) (fun z hz l => ?_) (fun z hz => ?_)
    (by rw [card_natPtSet]; exact hd) ((refMapK_eq_zero_iff hI.lt x).mp h0)
  · obtain ⟨n, hn, rfl⟩ := mem_natPtSet.mp hz
    have : (n : ℝ) < ℓ := by exact_mod_cast hn
    linarith [ha l]
  · obtain ⟨n, hn, rfl⟩ := mem_natPtSet.mp hz
    refine (forall_eval_binVal_eq_zero_iff _ (by have := ℓ.isLt; omega)).mpr
      (fun m hm => hx m (Fin.lt_def.mpr hm)) n hn

theorem eval_ne_zero_of_lt_of_grayZeros {P : Fin (k + 1) → ℝ[X]} (hI : Intervals a b)
    (hG : GrayZeros P a b (natPtSet ℓ) 0 d) {z : ℝ} (hz : ∀ l, z < a l) {i : Fin (k + 1)}
    (hQ : i ≠ 0 ∨ z ∉ natPtSet ℓ) : (P i).eval z ≠ 0 := fun h0 => by
  rcases hG.root_cases i z h0 with ⟨l, c, hc0, hc, rfl⟩ | ⟨hi, hzQ⟩
  · exact (hz l).not_ge (dyadicPt_mem_Ioo (hI.lt l) hc0 hc).1.le
  · rcases hQ with h | h
    · exact h hi
    · exact h hzQ

/-- At a zero in the slice, `γ(ℓ)` is not on the hyperplane `x₀`: `x₀,ℓ ≠ 0`. -/
theorem coord_ell_ne_zero_of_refMapK_eq_zero (hI : Intervals a b)
    (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l) (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    {x : Fin (k + 1) → Examples.Sphere d} (hx : x ∈ sliceK ℓ) (h0 : refMapK a b x = 0) :
    (x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc ≠ 0 := by
  have hG := (grayZeros_of_refMapK_eq_zero hI ha hd hx h0).1
  have h := eval_ne_zero_of_lt_of_grayZeros (i := 0) hI hG ha (Or.inr fun hm => by
    obtain ⟨n, hn, he⟩ := mem_natPtSet.mp hm
    have : n = (ℓ : ℕ) := by exact_mod_cast he
    omega)
  have e : (binVal (x 0 : EuclideanSpace ℝ (Fin (d + 1)))).eval (((ℓ : ℕ)) : ℝ) =
      (x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc :=
    eval_binVal_natCast_of_lt _ (by have := ℓ.isLt; omega) fun m hm => hx m (Fin.lt_def.mpr hm)
  rwa [e] at h

/-- At a zero in the slice, `γ(0)` is on no hyperplane other than `x₀`, and not on `x₀` if
`ℓ = 0`: `x_{r,0} ≠ 0`. -/
theorem coord_zero_ne_zero_of_refMapK_eq_zero (hI : Intervals a b)
    (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l) (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    {x : Fin (k + 1) → Examples.Sphere d} (hx : x ∈ sliceK ℓ) (h0 : refMapK a b x = 0)
    {r : Fin (k + 1)} (hr : r ≠ 0 ∨ (ℓ : ℕ) = 0) :
    (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 ≠ 0 := by
  have hG := (grayZeros_of_refMapK_eq_zero hI ha hd hx h0).1
  have h := eval_ne_zero_of_lt_of_grayZeros (i := r) (z := 0) hI hG
    (fun l => (Nat.cast_nonneg _).trans_lt (ha l)) (hr.imp id fun h hm => by
      obtain ⟨n, hn, -⟩ := mem_natPtSet.mp hm
      omega)
  rwa [eval_binVal_zero] at h

end Zeros

/-! ### Genericity and the walls -/

/-- **Generic intervals**: at every zero of the reference map in the slice `sliceK ℓ`, the values
`|⟨x_r, γ(0)⟩| = |x_{r,0}|` of the `k + 1` hyperplanes are pairwise distinct. -/
def RefGenericK (k : ℕ) (ℓ : Fin d) (a b : Fin j → ℝ) : Prop :=
  ∀ x : Fin (k + 1) → Examples.Sphere d, x ∈ sliceK ℓ → refMapK a b x = 0 →
    ∀ r s, r ≠ s → |(x r : EuclideanSpace ℝ (Fin (d + 1))) 0| ≠
      |(x s : EuclideanSpace ℝ (Fin (d + 1))) 0|

/-- **No zeros on the boundary of the cell**: for generic intervals, the reference map has no zeros
in the slice with `x₀,ℓ = 0` or `x_{r,0} = x_{r+1,0}`. -/
theorem refMapK_ne_zero_of_wall {ℓ : Fin d} {a b : Fin j → ℝ} (hI : Intervals a b)
    (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l) (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    (hgen : RefGenericK k ℓ a b) (x : Fin (k + 1) → Examples.Sphere d) (hx : x ∈ sliceK ℓ)
    (hw : (x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc = 0 ∨
      ∃ r : Fin k, (x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0 =
        (x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0) :
    refMapK a b x ≠ 0 := fun h0 => by
  rcases hw with hw | ⟨r, hr⟩
  · exact coord_ell_ne_zero_of_refMapK_eq_zero hI ha hd hx h0 hw
  · exact hgen x hx h0 _ _ (show r.castSucc < r.succ from Fin.castSucc_lt_succ).ne (by rw [hr])

/-! ### One zero in `θ` for every orbit -/

theorem coe_signFlip_apply (b : ZMod 2) (v : Examples.Sphere d) (i : Fin (d + 1)) :
    ((signFlip b v : Examples.Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) i =
      signFlip b ((v : EuclideanSpace ℝ (Fin (d + 1))) i) := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

theorem signFlip_signBit_self (u : ℝ) : signFlip (signBit u) u = |u| := by
  by_cases h : 0 < u
  · simp [signBit_of_pos h, abs_of_pos h]
  · rw [signBit, ite_eq_right_of_eq_false _ _ (eq_false h), signFlip_one,
      abs_of_nonpos (not_lt.mp h)]

theorem abs_signFlip (b : ZMod 2) (u : ℝ) : |signFlip b u| = |u| := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

theorem thetaK_strictMono {ℓ : Fin d} {x : Fin (k + 1) → Examples.Sphere d} (hx : x ∈ thetaK ℓ) :
    StrictMono fun r => (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 :=
  Fin.strictMono_iff_lt_succ.mpr hx.2.2

theorem thetaK_coord_zero_nonneg {ℓ : Fin d} {x : Fin (k + 1) → Examples.Sphere d}
    (hx : x ∈ thetaK ℓ) : 0 ≤ (x 0 : EuclideanSpace ℝ (Fin (d + 1))) 0 := by
  rcases Nat.eq_zero_or_pos (ℓ : ℕ) with h | h
  · have : ℓ.castSucc = (0 : Fin (d + 1)) := Fin.ext (by simp [h])
    have := hx.2.1
    rw [‹ℓ.castSucc = 0›] at this
    exact this.le
  · exact (hx.1 0 (Fin.lt_def.mpr (by simpa using h))).ge

theorem thetaK_coord_pos {ℓ : Fin d} {x : Fin (k + 1) → Examples.Sphere d} (hx : x ∈ thetaK ℓ)
    {r : Fin (k + 1)} (hr : r ≠ 0) : 0 < (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 :=
  (thetaK_coord_zero_nonneg hx).trans_lt (thetaK_strictMono hx (Fin.pos_iff_ne_zero.mpr hr))

theorem thetaK_coord_nonneg {ℓ : Fin d} {x : Fin (k + 1) → Examples.Sphere d} (hx : x ∈ thetaK ℓ)
    (r : Fin (k + 1)) : 0 ≤ (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact thetaK_coord_zero_nonneg hx
  · exact (thetaK_coord_pos hx hr).le

/-- **An orbit meets `θ_{k,ℓ}` at most once.** -/
theorem eq_of_mem_thetaK_of_wkAct_mem {ℓ : Fin d} {x : Fin (k + 1) → Examples.Sphere d}
    (hx : x ∈ thetaK ℓ) (g : Wk (k + 1)) (hg : wkAct g x ∈ thetaK ℓ) : wkAct g x = x := by
  set π := g.right.symm with hπ
  set β := Multiplicative.toAdd g.left with hβ
  have happ : ∀ i, wkAct (α := Examples.Sphere d) g x i = signFlip (β i) (x (π i)) :=
    fun i => rfl
  set v : Fin (k + 1) → ℝ := fun r => (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 with hv
  have hu : ∀ i, ((wkAct g x i : Examples.Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) 0 =
      v (π i) := by
    intro i
    have h1 := thetaK_coord_nonneg hg i
    rw [happ, coe_signFlip_apply] at h1 ⊢
    rw [← abs_of_nonneg h1, abs_signFlip, abs_of_nonneg (thetaK_coord_nonneg hx _)]
  have hvm := thetaK_strictMono hx
  have hum := thetaK_strictMono hg
  have hπm : StrictMono fun i => π i := fun i i' hii' => by
    have := hum hii'
    simp only at this
    rw [hu, hu] at this
    exact hvm.lt_iff_lt.mp this
  have hπid : ∀ i, π i = i := fun i => congrFun hπm.eq_id i
  funext i
  rw [happ, hπid]
  rcases zmod_two_eq_zero_or_one (β i) with h | h
  · rw [h, signFlip_zero]
  · exfalso
    have hui := hu i
    rw [happ, coe_signFlip_apply, h, signFlip_one, hπid] at hui
    have hvi : v i = 0 := by simp only [hv] at hui ⊢; linarith
    rcases eq_or_ne i 0 with rfl | hi
    · have h1 := hg.2.1
      have h2 := hx.2.1
      rw [happ, coe_signFlip_apply, h, signFlip_one, hπid] at h1
      linarith
    · exact (thetaK_coord_pos hx hi).ne' hvi

/-- **Every zero in the slice has a translate in `θ_{k,ℓ}`**, for generic intervals: reorient the
hyperplanes so that `γ(0)` (and `γ(ℓ)` for `x₀`) is on their positive sides, and sort them by
their values at `γ(0)`. -/
theorem exists_wkAct_mem_thetaK {ℓ : Fin d} {a b : Fin j → ℝ} (hI : Intervals a b)
    (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l) (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    (hgen : RefGenericK k ℓ a b) {x : Fin (k + 1) → Examples.Sphere d} (hx : x ∈ sliceK ℓ)
    (h0 : refMapK a b x = 0) : ∃ g : Wk (k + 1), wkAct g x ∈ thetaK ℓ := by
  set v : Fin (k + 1) → ℝ := fun r => (x r : EuclideanSpace ℝ (Fin (d + 1))) 0 with hv
  set w : Fin (k + 1) → ℝ := fun r => |v r| with hw
  have hwinj : Function.Injective w := fun r s h => by
    by_contra hrs
    exact hgen x hx h0 r s hrs h
  set τ := Tuple.sort w with hτ
  have hmono : StrictMono (w ∘ τ) :=
    (Tuple.monotone_sort w).strictMono_of_injective (hwinj.comp τ.injective)
  set bit : Fin (k + 1) → ZMod 2 := fun r =>
    if r = 0 then signBit ((x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc) else signBit (v r)
    with hbit
  have hell := coord_ell_ne_zero_of_refMapK_eq_zero hI ha hd hx h0
  have hkey : ∀ r, ((signFlip (bit r) (x r) : Examples.Sphere d) :
      EuclideanSpace ℝ (Fin (d + 1))) 0 = w r := by
    intro r
    rw [coe_signFlip_apply]
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [hbit, ite_true]
      rcases Nat.eq_zero_or_pos (ℓ : ℕ) with hl | hl
      · have : ℓ.castSucc = (0 : Fin (d + 1)) := Fin.ext (by simp [hl])
        rw [this]
        exact signFlip_signBit_self _
      · have h0' : (x 0 : EuclideanSpace ℝ (Fin (d + 1))) 0 = 0 :=
          hx 0 (Fin.lt_def.mpr (by simpa using hl))
        simp only [hw, hv, h0', abs_zero]
        rcases zmod_two_eq_zero_or_one (signBit ((x 0 : EuclideanSpace ℝ (Fin (d + 1)))
          ℓ.castSucc)) with h | h <;> rw [h] <;> simp
    · simp only [hbit, hr, ite_false]
      exact signFlip_signBit_self _
  let g : Wk (k + 1) := ⟨Multiplicative.ofAdd fun i => bit (τ i), τ.symm⟩
  have happ : ∀ i, wkAct g x i = signFlip (bit (τ i)) (x (τ i)) := fun i => by
    simp [wkAct, g]
  refine ⟨g, ⟨?_, ?_, fun r => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos (ℓ : ℕ) with hl | hl
    · intro i hi
      exact absurd (Fin.lt_def.mp hi) (by simp [hl])
    · have hw0 : w 0 = 0 := by
        simp only [hw, hv]
        rw [hx 0 (Fin.lt_def.mpr (by simpa using hl)), abs_zero]
      have hτ0 : τ 0 = 0 := by
        have hle : w (τ 0) ≤ w (τ (τ.symm 0)) :=
          (Tuple.monotone_sort w) (Fin.zero_le _)
        rw [Equiv.apply_symm_apply, hw0] at hle
        exact hwinj (le_antisymm hle (abs_nonneg _) |>.trans hw0.symm)
      intro i hi
      rw [happ, hτ0, coe_signFlip_apply, hx i hi]
      rcases zmod_two_eq_zero_or_one (bit 0) with h | h <;> rw [h] <;> simp
  · rw [happ]
    rcases Nat.eq_zero_or_pos (ℓ : ℕ) with hl | hl
    · have : ℓ.castSucc = (0 : Fin (d + 1)) := Fin.ext (by simp [hl])
      rw [this, hkey]
      exact abs_pos.mpr (coord_zero_ne_zero_of_refMapK_eq_zero hI ha hd hx h0 (Or.inr hl))
    · have hw0 : w 0 = 0 := by
        simp only [hw, hv]
        rw [hx 0 (Fin.lt_def.mpr (by simpa using hl)), abs_zero]
      have hτ0 : τ 0 = 0 := by
        have hle : w (τ 0) ≤ w (τ (τ.symm 0)) :=
          (Tuple.monotone_sort w) (Fin.zero_le _)
        rw [Equiv.apply_symm_apply, hw0] at hle
        exact hwinj (le_antisymm hle (abs_nonneg _) |>.trans hw0.symm)
      rw [hτ0, coe_signFlip_apply]
      simp only [hbit, ite_true]
      rw [signFlip_signBit_self]
      exact abs_pos.mpr hell
  · rw [happ, happ, hkey, hkey]
    exact hmono (show r.castSucc < r.succ from Fin.castSucc_lt_succ)

/-! ### The count -/

section Count

variable {ℓ : Fin d} {a b : Fin j → ℝ}

theorem one_le_j_of_dim (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) : 1 ≤ j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have := ℓ.isLt
    have : d ≤ (k + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos k)
    omega
  · exact h

theorem binTuple_mem_of_mem_thetaK (hI : Intervals a b) {x : Fin (k + 1) → Examples.Sphere d}
    (hx : x ∈ thetaK ℓ) (h0 : refMapK a b x = 0) :
    binTuple x ∈ intervalEquiparts (binomialCurve d) a b (natPts ℓ) :=
  (binTuple_mem_intervalEquiparts_iff hI.lt _ x).mpr ⟨h0, 0, fun m =>
    (forall_eval_binVal_eq_zero_iff _ (by have := ℓ.isLt; omega)).mpr
      (fun m' hm' => hx.1 m' (Fin.lt_def.mpr hm')) m m.isLt⟩

/-- The zeros of the reference map in `θ_{k,ℓ}`. -/
abbrev zerosThetaK (ℓ : Fin d) (a b : Fin j → ℝ) : Set (Fin (k + 1) → Examples.Sphere d) :=
  {x | x ∈ thetaK ℓ ∧ refMapK a b x = 0}

/-- A zero in `θ_{k,ℓ}` and its orbit of equipartitions. -/
def zeroOrbit (hI : Intervals a b) (x : zerosThetaK (k := k) ℓ a b) :
    MulAction.orbitRel.Quotient (Wk (k + 1))
      (intervalEquiparts (k := k + 1) (binomialCurve d) a b (natPts ℓ)) :=
  ⟦⟨binTuple x.1, binTuple_mem_of_mem_thetaK hI x.2.1 x.2.2⟩⟧

theorem zeroOrbit_injective (hI : Intervals a b) :
    Function.Injective (zeroOrbit (k := k) (ℓ := ℓ) hI) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  have hg' : binTuple (wkAct g y) = binTuple x := by
    rw [binTuple_wkAct]
    exact congrArg Subtype.val hg
  have hxy : wkAct g y = x := binTuple_injective hg'
  have := eq_of_mem_thetaK_of_wkAct_mem hy.1 g (hxy ▸ hx.1)
  exact Subtype.ext (hxy.symm.trans this)

theorem zeroOrbit_surjective (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) (hgen : RefGenericK k ℓ a b) :
    Function.Surjective (zeroOrbit (k := k) (ℓ := ℓ) hI) := by
  rintro ⟨y, hy⟩
  set x₀ : Fin (k + 1) → Examples.Sphere d := fun i => binSphInv (y i) with hx₀
  have hbx₀ : binTuple x₀ = y := funext fun i => binSph_binSphInv (y i)
  have hy' := hy
  rw [← hbx₀, binTuple_mem_intervalEquiparts_iff hI.lt] at hy'
  obtain ⟨h0, r, hr⟩ := hy'
  set g₁ : Wk (k + 1) := Wk.perm (Equiv.swap 0 r)
  set x₁ := wkAct g₁ x₀ with hx₁
  have hx₁0 : x₁ 0 = x₀ r := by
    simp [hx₁, g₁, wkAct_perm, Equiv.swap_apply_left]
  have hs₁ : x₁ ∈ sliceK ℓ := fun m hm => by
    rw [hx₁0]
    exact (forall_eval_binVal_eq_zero_iff _ (by have := ℓ.isLt; omega)).mp
      (fun n hn => hr ⟨n, hn⟩) m (Fin.lt_def.mp hm)
  have hz₁ : refMapK a b x₁ = 0 := by
    rw [refMapK, hx₁, binTuple_wkAct,
      (isWkMapOn_testMap (isMass_refMass a b)).equivariant _ _ (Set.mem_univ _)]
    rw [refMapK] at h0
    rw [h0, map_zero]
  obtain ⟨g₂, hg₂⟩ := exists_wkAct_mem_thetaK hI ha hd hgen hs₁ hz₁
  have hz₂ : refMapK a b (wkAct g₂ x₁) = 0 := by
    rw [refMapK, binTuple_wkAct,
      (isWkMapOn_testMap (isMass_refMass a b)).equivariant _ _ (Set.mem_univ _)]
    rw [refMapK] at hz₁
    rw [hz₁, map_zero]
  refine ⟨⟨wkAct g₂ x₁, hg₂, hz₂⟩, Quotient.sound (MulAction.orbitRel_apply.mpr ?_)⟩
  refine ⟨g₂ * g₁, Subtype.ext ?_⟩
  rw [SubMulAction.val_smul]
  change wkAct (g₂ * g₁) y = binTuple (wkAct g₂ (wkAct g₁ x₀))
  rw [binTuple_wkAct, binTuple_wkAct, hbx₀, isGroupAct_wkAct.mul]

theorem natPts_le (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l) (m : Fin ℓ) (l : Fin j) : natPts ℓ m ≤ a l := by
  have : ((m : ℕ) : ℝ) < ℓ := by exact_mod_cast m.isLt
  simp only [natPts]
  linarith [ha l]

theorem finite_orbits_intervalEquiparts (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) :
    Finite (MulAction.orbitRel.Quotient (Wk (k + 1))
      (intervalEquiparts (k := k + 1) (binomialCurve d) a b (natPts ℓ))) := by
  have : Finite (intervalEquiparts (k := k + 1) (binomialCurve d) a b (natPts ℓ)) :=
    (intervalEquipartsEquiv (k := k + 1) (binomialCurve d) a b (natPts ℓ) hI
      (natPts_injective ℓ) (natPts_le ha) hd ℓ.isLt.le (one_le_j_of_dim hd)).finite_iff.mpr
      inferInstance
  infer_instance

/-- **The zeros in `θ_{k,ℓ}` are the orbits of equipartitions.** -/
def zerosThetaKEquiv (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) (hgen : RefGenericK k ℓ a b) :
    zerosThetaK (k := k) ℓ a b ≃ MulAction.orbitRel.Quotient (Wk (k + 1))
      (intervalEquiparts (k := k + 1) (binomialCurve d) a b (natPts ℓ)) :=
  Equiv.ofBijective (zeroOrbit hI) ⟨zeroOrbit_injective hI, zeroOrbit_surjective hI ha hd hgen⟩

/-- For generic intervals the reference map has finitely many zeros in `θ_{k,ℓ}`. -/
theorem finite_zeros_thetaK (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) (hgen : RefGenericK k ℓ a b) :
    (zerosThetaK (k := k) ℓ a b).Finite := by
  have := finite_orbits_intervalEquiparts hI ha hd
  have : Finite (zerosThetaK (k := k) ℓ a b) := (zerosThetaKEquiv hI ha hd hgen).finite_iff.mpr this
  exact Set.toFinite _

/-- **The number of zeros in `θ_{k,ℓ}`**: for generic intervals right of `ℓ`, the reference map has
`numEquiparting j (k + 1) d ℓ` zeros in `θ_{k,ℓ}`, one for every orbit of the equipartitions of
Theorem 1.3 of arXiv:1509.02959. -/
theorem ncard_zeros_thetaK (hI : Intervals a b) (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l)
    (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ) (hgen : RefGenericK k ℓ a b) :
    (zerosThetaK (k := k) ℓ a b).ncard = numEquiparting j (k + 1) d ℓ := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (zerosThetaKEquiv hI ha hd hgen)]
  exact card_orbits_intervalEquiparts (binomialCurve d) a b (natPts ℓ) hI (natPts_injective ℓ)
    (natPts_le ha) hd ℓ.isLt.le
    (one_le_j_of_dim hd)

end Count

end TopComb.MassPartition
