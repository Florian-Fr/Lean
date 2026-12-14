module

public import TopComb.MassPartition.MomentCurve.ReferenceKGeneric

/-!
# The reference map on the cell `θ_{k,ℓ}`

Let `(k + 1) d = (2^{k+1} − 1) j + ℓ` with `ℓ < d`. The test map of `j` interval masses on the
binomial moment curve, read in the paper's coordinates (`refMapK a b`), is a reference map on the
cell `θ_{k,ℓ}` in the sense of `IsReferenceK` whenever the number `numEquiparting j (k + 1) d ℓ`
of `ℓ`-equiparting matrices is odd:

* `isReferenceK_refMapK`: for ordered generic intervals right of `ℓ`; the fields are the
  `W_{k+1}`-equivariance and the shield (`isWkMapOn_refMapK`, `isStrictShieldedK_refMapK`), no
  zeros on the boundary of the cell (`refMapK_ne_zero_of_wall`), one zero in `θ_{k,ℓ}` for each
  orbit of equipartitions, hence `numEquiparting j (k + 1) d ℓ` of them (`ncard_zeros_thetaK`,
  arXiv:1509.02959, Theorem 1.3 and Lemma 3.13), and local injectivity at these zeros
  (`refMapK_locInj`);
* `exists_isReferenceK`: such intervals exist, namely `κ [ℓ + 1 + 2l, ℓ + 2 + 2l]` for a suitable
  scale `κ ≥ 1` (`exists_refGenericK`).
-/

@[expose] public section

noncomputable section

open TopComb.GrayCode TopComb.Hyperoctahedral

namespace TopComb.MassPartition

variable {d j k : ℕ} {ℓ : Fin d}

/-- **The reference map** on the cell `θ_{k,ℓ}`: for ordered generic intervals right of `ℓ` and an
odd number of `ℓ`-equiparting matrices, the reference map satisfies `IsReferenceK`. -/
theorem isReferenceK_refMapK {a b : Fin j → ℝ} (hI : Intervals a b)
    (ha : ∀ l, ((ℓ : ℕ) : ℝ) < a l) (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    (hgen : RefGenericK k ℓ a b) (hodd : Odd (numEquiparting j (k + 1) d ℓ)) :
    IsReferenceK ℓ (refMapK (d := d) (k := k + 1) a b) where
  isWkMap := isWkMapOn_refMapK a b
  isStrictShielded := isStrictShieldedK_refMapK hI.lt
  wall x hx _ _ hw := refMapK_ne_zero_of_wall hI ha hd hgen x hx hw
  finite := finite_zeros_thetaK hI ha hd hgen
  odd_ncard := by
    have := ncard_zeros_thetaK (k := k) hI ha hd hgen
    rw [zerosThetaK] at this
    rw [this]
    exact hodd
  locInj x hx h0 := refMapK_locInj hI ha hd hx.1 h0

/-- **A reference map exists** on the cell `θ_{k,ℓ}` when the number of `ℓ`-equiparting matrices
is odd. -/
theorem exists_isReferenceK (hd : (k + 1) * d = (2 ^ (k + 1) - 1) * j + ℓ)
    (hodd : Odd (numEquiparting j (k + 1) d ℓ)) :
    ∃ a b : Fin j → ℝ, IsReferenceK ℓ (refMapK (d := d) (k := k + 1) a b) := by
  set a₀ : Fin j → ℝ := fun l => ((ℓ : ℕ) : ℝ) + 1 + 2 * (l : ℕ) with ha₀
  set b₀ : Fin j → ℝ := fun l => ((ℓ : ℕ) : ℝ) + 2 + 2 * (l : ℕ) with hb₀
  have hI : Intervals a₀ b₀ := by
    refine ⟨fun l => by simp only [ha₀, hb₀]; linarith, fun l l' h => ?_⟩
    have h' : (l : ℕ) + 1 ≤ l' := h
    have h'' : ((l : ℕ) : ℝ) + 1 ≤ (l' : ℕ) := by exact_mod_cast h'
    simp only [ha₀, hb₀]
    linarith
  have ha : ∀ l, ((ℓ : ℕ) : ℝ) < a₀ l := fun l => by
    simp only [ha₀]
    have : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨κ, hκ, hgen⟩ := exists_refGenericK hI ha hd
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  refine ⟨_, _, isReferenceK_refMapK (intervals_mul hI hκ0) (fun l => (ha l).trans_le
    (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans (ha l).le) hκ)) hd hgen hodd⟩

end TopComb.MassPartition
