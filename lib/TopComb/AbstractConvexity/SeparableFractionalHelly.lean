module

public import TopComb.AbstractConvexity.FractionalHelly
public import TopComb.AbstractConvexity.WeakColorfulHelly

/-!
# The fractional Helly number of separable convexity spaces

Let `C` be a separable convexity space with finite Radon number. If the halfspaces have dual VC
dimension at most `d`, then the convex sets have the fractional Helly property for `(d + 1)`-tuples.
In particular the fractional Helly number is at most `2 ^ r` if the Radon number is at most `r`.

* `TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparatingFamily`: the theorem for a
  separating family of convex sets with dual VC dimension at most `d` in place of the halfspaces.
* `TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparable`,
  `TopComb.AbstractConvexity.fractionalHellyNumber_le_of_isSeparable`: **the theorem of Holmsen and
  Patáková**.
* `TopComb.AbstractConvexity.exists_hasFractionalHelly_two_pow`,
  `TopComb.AbstractConvexity.fractionalHellyNumber_le_two_pow`: the bound `2 ^ r`.
* `TopComb.AbstractConvexity.fractionalHellyNumber_le_of_vcDimLE`: the bound `2 ^ (d + 1)` if the
  halfspaces have VC dimension at most `d`.

By the theorem of Holmsen and Lee the convex sets have the fractional Helly property for `m`-tuples,
where `m` depends only on `r`. The weak colorful Helly theorem for `d + 1` families lowers `m` to
`d + 1`, see `TopComb.Piercing.exists_hasFractionalHelly_of_weakColorfulHelly`.

## References

* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
* A. F. Holmsen, Z. Patáková, *The fractional Helly number for separable convexity spaces*,
  arXiv:2412.01445.
-/

@[expose] public section

open TopComb.Piercing

namespace TopComb.AbstractConvexity

variable {X : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)}

/-- **The fractional Helly theorem for a separating family**: for all `r`, `d` and `α > 0` there is
`β > 0` such that the convex sets of every convexity space with Radon number at most `r` and with a
separating family of convex sets of dual VC dimension at most `d` have the fractional Helly property
`FH(d + 1, α, β)`. The case of the family of all halfspaces is Theorem 1 of arXiv:2412.01445. -/
theorem exists_hasFractionalHelly_of_isSeparatingFamily (r d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)},
      C.radonNumber 2 ≤ r → IsSeparatingFamily C 𝓗 → DualVCDimLE 𝓗 d →
      HasFractionalHelly C.sets (d + 1) α β := by
  let m := max 1 (colorfulHellyNumber r)
  obtain ⟨p, hp⟩ := exists_hasWeakColorfulHelly_of_isSeparatingFamily (r - 1) d
    (le_max_left 1 (colorfulHellyNumber r))
  obtain ⟨α', hα', h⟩ := exists_hasFractionalHelly_of_weakColorfulHelly d.succ_pos m p hα
  obtain ⟨β', hβ', h'⟩ := exists_hasFractionalHelly_of_radonNumber_le
    (le_max_right 1 (colorfulHellyNumber r)) hα'
  obtain ⟨β, hβ, h''⟩ := h β' hβ'
  exact ⟨β, hβ, fun hr h𝓗 hd => h'' (hp (hellyBound_of_radonNumber_le hr) h𝓗 hd) (h' hr)⟩

/-- **The fractional Helly theorem for separable convexity spaces** (Theorem 1 of arXiv:2412.01445,
A. F. Holmsen, Z. Patáková): for all `r`, `d` and `α > 0` there is `β > 0` such that the convex sets
of every separable convexity space with Radon number at most `r` whose halfspaces have dual VC
dimension at most `d` have the fractional Helly property `FH(d + 1, α, β)`. -/
theorem exists_hasFractionalHelly_of_isSeparable (r d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X}, IsSeparable C →
      C.radonNumber 2 ≤ r → DualVCDimLE (halfspaces C) d →
      HasFractionalHelly C.sets (d + 1) α β := by
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_of_isSeparatingFamily r d hα
  exact ⟨β, hβ, fun hC hr hd => h hr hC.isSeparatingFamily hd⟩

/-- **The bound `2 ^ r`** (Corollary 2 of arXiv:2412.01445): for all `r` and `α > 0` there is
`β > 0` such that the convex sets of every separable convexity space with Radon number at most `r`
have the fractional Helly property `FH(2 ^ r, α, β)`. -/
theorem exists_hasFractionalHelly_two_pow (r : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X}, IsSeparable C →
      C.radonNumber 2 ≤ r → HasFractionalHelly C.sets (2 ^ r) α β := by
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_of_isSeparable r (2 ^ r - 1) hα
  refine ⟨β, hβ, fun hC hr => ?_⟩
  have h1 := h hC hr (dualVCDimLE_halfspaces hr)
  rwa [Nat.sub_add_cancel Nat.one_le_two_pow] at h1

/-! ### Bounds for the fractional Helly number -/

/-- If the Radon number is finite and some separating family of convex sets has dual VC dimension at
most `d`, then the fractional Helly number is at most `d + 1`. -/
theorem IsSeparatingFamily.fractionalHellyNumber_le (h𝓗 : IsSeparatingFamily C 𝓗)
    (hr : C.radonNumber 2 ≠ ⊤) {d : ℕ} (hd : DualVCDimLE 𝓗 d) :
    fractionalHellyNumber C.sets ≤ (d + 1 : ℕ) := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hr
  refine fractionalHellyNumber_le_iff.2 fun α hα => ?_
  obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_of_isSeparatingFamily r d hα
  exact ⟨β, hβ, h hr.ge h𝓗 hd⟩

/-- **The fractional Helly number of a separable convexity space** (Theorem 1 of arXiv:2412.01445,
A. F. Holmsen, Z. Patáková): if the Radon number is finite and the halfspaces have dual VC dimension
at most `d`, then the fractional Helly number is at most `d + 1`. -/
theorem fractionalHellyNumber_le_of_isSeparable (hC : IsSeparable C) (hr : C.radonNumber 2 ≠ ⊤)
    {d : ℕ} (hd : DualVCDimLE (halfspaces C) d) :
    fractionalHellyNumber C.sets ≤ (d + 1 : ℕ) :=
  hC.isSeparatingFamily.fractionalHellyNumber_le hr hd

/-- If the Radon number of a separable convexity space is finite and the halfspaces have VC
dimension at most `d`, then the fractional Helly number is at most `2 ^ (d + 1)` (Section 1.3 of
arXiv:2412.01445). -/
theorem fractionalHellyNumber_le_of_vcDimLE (hC : IsSeparable C) (hr : C.radonNumber 2 ≠ ⊤)
    {d : ℕ} (hd : VCDimLE (halfspaces C) d) :
    fractionalHellyNumber C.sets ≤ (2 ^ (d + 1) : ℕ) := by
  have h := fractionalHellyNumber_le_of_isSeparable hC hr hd.dualVCDimLE
  rwa [Nat.sub_add_cancel Nat.one_le_two_pow] at h

/-- **The fractional Helly number is at most `2 ^ r`** in every separable convexity space with Radon
number at most `r` (Corollary 2 of arXiv:2412.01445, A. F. Holmsen, Z. Patáková). -/
theorem fractionalHellyNumber_le_two_pow (hC : IsSeparable C) {r : ℕ} (hr : C.radonNumber 2 ≤ r) :
    fractionalHellyNumber C.sets ≤ (2 ^ r : ℕ) :=
  fractionalHellyNumber_le_iff.2 fun α hα => by
    obtain ⟨β, hβ, h⟩ := exists_hasFractionalHelly_two_pow r hα
    exact ⟨β, hβ, h hC hr⟩

end TopComb.AbstractConvexity
