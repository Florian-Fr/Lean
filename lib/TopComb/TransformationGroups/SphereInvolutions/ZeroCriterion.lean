module

public import TopComb.TransformationGroups.SphereInvolutions.DiscCenter

/-!
# The objects that represent zero

Bredon, *Introduction to Compact Transformation Groups*, p. 338: an object represents zero if and
only if it is equivalent to the restriction of a smooth involution of the disc. An involution of the
disc that is linear near the centre is an involution of `Sⁿ × [0, 1]` outside a small ball.

* `TopComb.SphereInvolution.ExtendsOverDisc.lEquivalent_linear`: objects that extend over the disc
  are `L`-equivalent to the linear one;
* `TopComb.SphereInvolution.lEquivalent_linear_iff`: the characterization.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

variable {n k m : ℕ}

/-- The radius `ε + (1 - ε) s`. -/
def annulusRadius (ε : ℝ) (s : Icc (0 : ℝ) 1) : ℝ := ε + (1 - ε) * s

/-- The parametrization `(x, s) ↦ (ε + (1 - ε) s) x` of the region between two spheres. -/
def annulus (n : ℕ) (ε : ℝ) (z : USph n × Icc (0 : ℝ) 1) : Euc (n + 1) :=
  annulusRadius ε z.2 • (z.1 : Euc (n + 1))

/-- **An involution of the disc that is linear near the centre as an involution of `Sⁿ × [0, 1]`.**
-/
theorem exists_annulus_involution {T : Euc (n + 1) → Euc (n + 1)} {A : USph n → USph n} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hT : ContDiffOn ℝ ∞ T (closedBall 0 1))
    (hTm : MapsTo T (closedBall 0 1) (closedBall 0 1)) (hTi : ∀ y ∈ closedBall 0 1, T (T y) = y)
    (hTA : ∀ x : USph n, T x = A x) (h0 : ∀ y, ‖y‖ < ε₀ → T y = linInvolution (n + 1) m y) :
    ∃ J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1, ContMDiff (modelC n) (modelC n) ∞ J ∧
      Function.Involutive J ∧ (∀ x, J (x, 0) = (linS n m x, 0)) ∧ ∀ x, J (x, 1) = (A x, 1) := by
  obtain ⟨ε, hε, hεm⟩ := exists_between (lt_min hε₀ one_pos)
  have hε' := hεm.trans_le (min_le_left _ _)
  have hε1 := hεm.trans_le (min_le_right _ _)
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  have hr : ∀ s : Icc (0 : ℝ) 1, ε ≤ annulusRadius ε s ∧ annulusRadius ε s ≤ 1 := fun s => by
    have h1 := mul_nonneg h1ε.le s.2.1
    have h2 := mul_le_mul_of_nonneg_left s.2.2 h1ε.le
    exact ⟨le_add_of_nonneg_right h1, by change ε + (1 - ε) * s ≤ 1; linarith⟩
  have hr0 : ∀ s, 0 < annulusRadius ε s := fun s => hε.trans_le (hr s).1
  have hq : ∀ z, ‖annulus n ε z‖ = annulusRadius ε z.2 := fun z => by
    rw [annulus, norm_smul, Real.norm_of_nonneg (hr0 _).le, mem_sphere_zero_iff_norm.1 z.1.2,
      mul_one]
  have hqb : ∀ z, annulus n ε z ∈ closedBall (0 : Euc (n + 1)) 1 := fun z =>
    mem_closedBall_zero_iff.2 ((hq z).trans_le (hr z.2).2)
  have hqi : Function.Injective (annulus n ε) := fun z w h => by
    have h1 : annulusRadius ε z.2 = annulusRadius ε w.2 := by rw [← hq, h, hq]
    refine Prod.ext ?_ (Subtype.ext (mul_left_cancel₀ h1ε.ne' (add_left_cancel h1)))
    rw [← sphNormalize_smul (hr0 z.2) z.1, ← sphNormalize_smul (hr0 w.2) w.1]
    exact congrArg _ h
  -- The image under the involution stays outside the small ball.
  have hu : ∀ z, ε ≤ ‖T (annulus n ε z)‖ := fun z => not_lt.1 fun h => by
    have h1 := h0 _ (h.trans hε')
    rw [hTi _ (hqb z)] at h1
    have h2 := (hq z).symm.trans ((congrArg norm h1).trans ((linInvolution _ _).norm_map _))
    exact h.not_ge ((hr z.2).1.trans_eq h2)
  have hu0 : ∀ z, T (annulus n ε z) ≠ 0 := fun z => norm_pos_iff.1 (hε.trans_le (hu z))
  have hqs : ContMDiff (modelC n) (𝓡 (n + 1)) ∞ (annulus n ε) :=
    (contMDiff_const.add (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  have hTs : ContMDiff (modelC n) (𝓡 (n + 1)) ∞ fun z => T (annulus n ε z) :=
    hT.contMDiffOn.comp_contMDiff hqs hqb
  let J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1 := fun z =>
    (sphNormalize n (T (annulus n ε z)), ⟨(‖T (annulus n ε z)‖ - ε) / (1 - ε),
      div_nonneg (sub_nonneg.2 (hu z)) h1ε.le, (div_le_one h1ε).2
        (sub_le_sub_right (mem_closedBall_zero_iff.1 (hTm (hqb z))) ε)⟩)
  have hqJ : ∀ z, annulus n ε (J z) = T (annulus n ε z) := fun z => by
    have h1 : annulusRadius ε (J z).2 = ‖T (annulus n ε z)‖ := by
      change ε + (1 - ε) * ((‖T (annulus n ε z)‖ - ε) / (1 - ε)) = _
      rw [mul_div_cancel₀ _ h1ε.ne', add_sub_cancel]
    rw [annulus, h1]
    exact norm_smul_sphNormalize (hu0 z)
  refine ⟨J, ?_, fun z => hqi ?_, fun x => hqi ?_, fun x => hqi ?_⟩
  · refine ContMDiff.prodMk (fun z => (contMDiffAt_sphNormalize (hu0 z)).comp z (hTs z))
      (contMDiff_Icc_of_coe fun z => ?_)
    have h1 : ContDiffAt ℝ ∞ (fun y : Euc (n + 1) => (‖y‖ - ε) / (1 - ε)) (T (annulus n ε z)) :=
      ((contDiffAt_id.norm ℝ (hu0 z)).sub contDiffAt_const).div_const _
    exact ContMDiffAt.comp z (g := fun y : Euc (n + 1) => (‖y‖ - ε) / (1 - ε))
      (f := fun z => T (annulus n ε z)) h1.contMDiffAt (hTs z)
  · rw [hqJ, hqJ, hTi _ (hqb z)]
  · have h1 : annulusRadius ε 0 = ε := by simp [annulusRadius]
    rw [hqJ, h0 _ (by rw [hq, h1]; exact hε'), annulus, annulus, map_smul]
    rfl
  · have h1 : ∀ x : USph n, annulus n ε (x, 1) = x := fun x => by simp [annulus, annulusRadius]
    rw [hqJ, h1, h1, hTA]

namespace SphereInvolution

variable {A : SphereInvolution n k}

/-- **Objects that extend over the disc represent zero** (Bredon, *Introduction to Compact
Transformation Groups*, p. 338). -/
theorem ExtendsOverDisc.lEquivalent_linear (hk0 : k ≠ 0) (hk : k < n) (h : A.ExtendsOverDisc) :
    A.LEquivalent (linear hk0 hk.le) := by
  have : NeZero k := ⟨hk0⟩
  obtain ⟨m, hm, T, ε, hε, h1, h2, h3, h4, h5⟩ := h.exists_linear_center
  obtain ⟨J, hJ, hJi, hJ₀, hJ₁⟩ := exists_annulus_involution hε h1 h2 h3 h4 h5
  obtain ⟨F⟩ := nonempty_flattening hJ hJi (fun x => by rw [hJ₀]) fun x => by rw [hJ₁]
  have hlo : ∀ x, ∀ t ≤ 0, F.lift (x, t) = (linS n m x, t) := fun x t ht => by
    rw [F.lift_eq (Or.inl (ht.trans_lt F.ε_pos)), Flattening.D, F.S_of_nonpos x t ht, hJ₀]
  have hhi := F.lift_of_one_le (B := A) hJ₁
  -- The dimension and the orientation of the fixed set.
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  obtain ⟨c, hc⟩ := A.fixedOrientation.exists_positive hx
  obtain ⟨h6, h7⟩ := isFixedFrame_of_product (K := F.lift) (t := 2) hc (by
    filter_upwards [lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with s hs x using hhi x hs.le)
  obtain ⟨rfl, hO⟩ := nonempty_fixedOrientation_polar hlo hm F.contMDiff_lift F.lift_lift h6 h7
  let L : SphereInvolution n k := { linear hk0 hk.le with orientation := A.orientation }
  rcases exists_cylinder (A := L) hk F.contMDiff_lift F.lift_lift hO hlo (fun x t => hhi x) rfl
    with ⟨⟨K⟩⟩ | ⟨⟨K⟩⟩
  · exact LEquivalent.symm (CylEquivalent.lEquivalent
      ⟨_, _, (equivalent_linear hk0 hk fun _ => rfl).symm, .refl A, ⟨K⟩⟩)
  · exact LEquivalent.symm (CylEquivalent.lEquivalent
      ⟨_, _, (equivalent_linear hk0 hk fun _ => rfl).symm, .refl A, ⟨K⟩⟩)

/-- **The objects that represent zero** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.8.2, p. 338): an object is `L`-equivalent to the linear involution if and only if it is
equivalent to the restriction of a smooth involution of the disc. -/
theorem lEquivalent_linear_iff (hk0 : k ≠ 0) (hk : k < n) :
    A.LEquivalent (linear hk0 hk.le) ↔ ∃ B, A.Equivalent B ∧ B.ExtendsOverDisc :=
  ⟨LEquivalent.exists_extendsOverDisc, fun ⟨_, h, h'⟩ =>
    h.lEquivalent.trans (h'.lEquivalent_linear hk0 hk)⟩

end SphereInvolution

end TopComb
