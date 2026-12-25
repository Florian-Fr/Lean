module

public import TopComb.TransformationGroups.SphereInvolutions.LinearObject
public import TopComb.TransformationGroups.SphereInvolutions.SumClasses

/-!
# The opposite object

The opposite of the normal form of a long involution `t` is the normal form of `r t r`, where `r` is
the reflection of `ℝⁿ` in the first coordinate
(`TopComb.SphereInvolution.neg_cpt_equivalent`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

variable {n k : ℕ}

/-- The reflection of `ℝⁿ` in the first coordinate as a diffeomorphism. -/
def reflectDiffeo (n : ℕ) : Euc n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Euc n :=
  (ContinuousLinearEquiv.equivOfInverse (reflectFirst n) (reflectFirst n) reflectFirst_reflectFirst
    reflectFirst_reflectFirst).toDiffeomorph

theorem mfderiv_reflectDiffeo (v w : Euc n) :
    (mfderiv (𝓡 n) (𝓡 n) (reflectDiffeo n) v w : Euc n) = reflectFirst n w := by
  rw [show ⇑(reflectDiffeo n) = reflectFirst n from rfl, mfderiv_eq_fderiv, (reflectFirst n).fderiv]
  rfl

theorem reflectFirst_flipFrame [NeZero k] (hk : k ≤ n) (i : Fin k) :
    reflectFirst n (flipFrame (stdFrame n k) i) = stdFrame n k i :=
  (congrArg (reflectFirst n) (reflectFirst_stdFrame hk i)).symm.trans (reflectFirst_reflectFirst _)

/-- **The mirror image** `r t r` of a long involution, with the orientation of the fixed set that is
the standard one outside the unit ball. -/
def LongInvolution.mirror [NeZero k] (hk : k ≤ n) (t : LongInvolution n k) :
    LongInvolution n k where
  toFun v := reflectDiffeo n (t (reflectDiffeo n v))
  contMDiff := (reflectDiffeo n).contMDiff.comp (t.contMDiff.comp (reflectDiffeo n).contMDiff)
  involutive v := by
    change reflectFirst n (t (reflectFirst n (reflectFirst n (t (reflectFirst n v))))) = v
    rw [reflectFirst_reflectFirst, t.involutive, reflectFirst_reflectFirst]
  eq_lin v hv := by
    change reflectFirst n (t (reflectFirst n v)) = _
    rw [t.eq_lin _ (hv.trans_eq (norm_reflectFirst v).symm), linInvolution_reflectFirst,
      reflectFirst_reflectFirst]
  fixedOrientation := (t.fixedOrientation.comap (reflectDiffeo n).isLocalDiffeomorph
    (((reflectDiffeo n).contMDiff.comp (t.contMDiff.comp
      (reflectDiffeo n).contMDiff)).mdifferentiable (by simp))
    (t.contMDiff.mdifferentiable (by simp)) fun _ => reflectFirst_reflectFirst _).reverse
  positive v hv hL := by
    have h1 : 1 < ‖reflectFirst n v‖ := hv.trans_eq (norm_reflectFirst v).symm
    have h2 : linInvolution n k (reflectFirst n v) = reflectFirst n v := by
      rw [linInvolution_reflectFirst, hL]
    refine ⟨?_, ?_⟩
    · change reflectFirst n (t (reflectFirst n v)) = v
      rw [t.eq_lin _ h1.le, h2, reflectFirst_reflectFirst]
    · refine (congrArg (t.fixedOrientation.Positive (reflectFirst n v)) (funext fun i => ?_)).mpr
        (t.positive _ h1 h2)
      exact (mfderiv_reflectDiffeo v _).trans (reflectFirst_flipFrame hk i)

namespace SphereInvolution

variable {A B : SphereInvolution n k} [NeZero n] [NeZero k]

theorem Equivalent.neg (h : A.Equivalent B) : A.neg.Equivalent B.neg :=
  let ⟨g, h⟩ := h
  ⟨g, h.apply_eq, h.preserves.reverse, h.preserves_fixed.reverse⟩

/-- **The opposite of a normal form** is the normal form of the mirror image. -/
theorem neg_cpt_equivalent {hk0 : k ≠ 0} {hk : k ≤ n} (hk' : k < n) (t : LongInvolution n k) :
    (cpt hk0 hk t).neg.Equivalent (cpt hk0 hk (t.mirror hk)) := by
  let U := (linDiffeo n 1).trans (linDiffeo n 0)
  have hU : ∀ v, stereo n (reflectFirst n v) = U (stereo n v) := stereo_reflectFirst
  have hS := isPositiveChart_stereo (n := n) hk0 hk
  have hUU : ∀ x, U (U x) = x := fun x => by
    change linSph n 0 (linSph n 1 (linSph n 0 (linSph n 1 x))) = x
    rw [linSph_comm (k := 0) 1]
    exact (congrArg (linSph n 0) (congrArg (linSph n 0) ((linDiffeo n 1).left_inv _))).trans
      ((linDiffeo n 0).left_inv x)
  have hc : ∀ x, U ((cpt hk0 hk t).neg x) = cpt hk0 hk (t.mirror hk) (U x) := fun x => by
    by_cases hx : x ∈ range (stereo n)
    · obtain ⟨v, rfl⟩ := hx
      have h1 : cpt hk0 hk t (stereo n v) = stereo n (t v) := ins_apply hS v
      have h2 : cpt hk0 hk (t.mirror hk) (stereo n (reflectFirst n v)) =
        stereo n (t.mirror hk (reflectFirst n v)) := ins_apply hS _
      refine (congrArg U h1).trans ?_
      rw [← hU, ← hU, h2]
      change _ = stereo n (reflectFirst n (t (reflectFirst n (reflectFirst n v))))
      rw [reflectFirst_reflectFirst]
    · have hx' : U x ∉ range (stereo n) := fun ⟨w, hw⟩ => hx ⟨reflectFirst n w, by
        rw [hU, hw, hUU]⟩
      have h1 : cpt hk0 hk t x = linSph n k x := ins_of_notMem hS fun ⟨v, _, h⟩ => hx ⟨v, h⟩
      have h2 : cpt hk0 hk (t.mirror hk) (U x) = linSph n k (U x) :=
        ins_of_notMem hS fun ⟨v, _, h⟩ => hx' ⟨v, h⟩
      refine (congrArg U h1).trans (Eq.trans ?_ h2.symm)
      change linSph n 0 (linSph n 1 (linSph n k x)) = _
      rw [linSph_comm (k := k) 1, linSph_comm (k := k) 0]
      rfl
  -- The orientations are compared at a fixed point outside the ball.
  obtain ⟨v, hv, hv2⟩ := exists_norm_eq_linInvolution (n := n) hk0 hk zero_le_two
  have hv' : linInvolution n k (reflectFirst n v) = reflectFirst n v := by
    rw [linInvolution_reflectFirst, hv]
  have hframe : ∀ {j : ℕ} [NeZero j] (_ : j ≤ n) (i : Fin j),
      (mfderiv (𝓡 n) (𝓡 n) U (stereo n v) (mfderiv (𝓡 n) (𝓡 n) (stereo n) v
        (flipFrame (stdFrame n j) i : Euc n)) : Euc n) =
        mfderiv (𝓡 n) (𝓡 n) (stereo n) (reflectFirst n v) (stdFrame n j i) := fun hj i =>
    (mfderiv_mfderiv_stereo hU v _).trans
      (congrArg (mfderiv (𝓡 n) (𝓡 n) (stereo n) (reflectFirst n v) : Euc n → Euc n)
        (reflectFirst_flipFrame hj i))
  have hflip : ∀ {j : ℕ} [NeZero j], (flipFrame fun i => (mfderiv (𝓡 n) (𝓡 n) (stereo n) v
      (flipFrame (stdFrame n j) i : Euc n) : Euc n)) = fun i : Fin j =>
        (mfderiv (𝓡 n) (𝓡 n) (stereo n) v (stdFrame n j i) : Euc n) := fun {j _} => by
    refine (flipFrame_map (mfderiv (𝓡 n) (𝓡 n) (stereo n) v : Euc n →L[ℝ] Euc n).toLinearMap
      _).trans ?_
    exact funext fun i => congrArg (mfderiv (𝓡 n) (𝓡 n) (stereo n) v : Euc n → Euc n)
      (congrFun (flipFrame_flipFrame (stdFrame n j)) i)
  refine ⟨U, isEquivalence_of_point (NeZero.ne n) ((cpt hk0 hk t).neg.isPreconnected_fixed hk0 hk')
    hc (x := stereo n v) (y := stereo n v)
    (b := fun i => mfderiv (𝓡 n) (𝓡 n) (stereo n) v (flipFrame (stdFrame n n) i : Euc n)) ?_ ?_
    (c := fun i => mfderiv (𝓡 n) (𝓡 n) (stereo n) v (flipFrame (stdFrame n k) i : Euc n)) ?_ ?_⟩
  · exact (congrArg ((linear hk0 hk).orientation.Positive (stereo n v)) hflip).mpr (hS.positive v)
  · exact (hS.positive (reflectFirst n v)).congr_point (hU v) fun i => hframe le_rfl i
  · exact (congrArg ((cpt hk0 hk t).fixedOrientation.Positive (stereo n v)) hflip).mpr
      (ins_fixedPositive_chart hS (t.positive v (by rw [hv2]; exact one_lt_two) hv))
  · exact (ins_fixedPositive_chart hS ((t.mirror hk).positive _
      (by rw [norm_reflectFirst, hv2]; exact one_lt_two) hv')).congr_point (hU v)
      fun i => hframe hk i

end SphereInvolution

end TopComb
