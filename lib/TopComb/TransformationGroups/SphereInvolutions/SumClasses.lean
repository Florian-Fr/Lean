module

public import TopComb.TransformationGroups.SphereInvolutions.Sum

/-!
# The commutative monoid of classes of smooth involutions of spheres

* `TopComb.SphereInvolution.IsSum A B C`: the class of `C` is the sum of the classes of `A` and `B`;
* `TopComb.SphereInvolution.IsSum.equivalent`, `TopComb.SphereInvolution.IsSum.comm`,
  `TopComb.SphereInvolution.IsSum.right_comm`, `TopComb.SphereInvolution.isSum_linear`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

namespace SphereInvolution

variable {n k : ℕ} {A B C D : SphereInvolution n k} {e e' : Euc n → USph n}
  {t t' : LongInvolution n k} {hk0 : k ≠ 0} {hk : k ≤ n}

/-- The two stereographic charts have disjoint unit balls. -/
theorem rot_stereo_notMem {v : Euc n} (hv : ‖v‖ < 1) :
    rot n (stereo n v) ∉ stereo n '' closedBall 0 1 := by
  rintro ⟨w, hw, h⟩
  have h1 := congrArg (fun x : USph n => (x : Euc (n + 1)) 0) h
  simp only [coe_rot_zero, coe_stereo_zero] at h1
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have h2 : (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 + 1)⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg w]) (by positivity)
  have h3 : 0 < (1 - ‖v‖ ^ 2) * (‖v‖ ^ 2 + 1)⁻¹ :=
    mul_pos (by nlinarith [norm_nonneg v]) (by positivity)
  linarith

theorem stereo_notMem {v : Euc n} (hv : ‖v‖ < 1) :
    stereo n v ∉ (rot n ∘ stereo n) '' closedBall 0 1 := by
  rintro ⟨w, hw, h⟩
  exact rot_stereo_notMem hv ⟨w, hw, by rw [← h, Function.comp_apply, rot_rot]⟩

/-- The chart at the centre of the complement, restricted to the open unit ball. -/
def outerChart (n : ℕ) : Euc n → USph n := (rot n ∘ stereo n) ∘ ballParam 0 1

/-- The stereographic chart restricted to the open unit ball. -/
def innerChart (n : ℕ) : Euc n → USph n := stereo n ∘ ballParam 0 1

theorem isPositiveChart_outerChart (hk0 : k ≠ 0) (hk : k ≤ n) :
    (linear hk0 hk).IsPositiveChart (outerChart n) :=
  (isPositiveChart_rot_stereo hk0 hk).comp_ballParam hk (map_zero _) one_pos

theorem isPositiveChart_innerChart (hk0 : k ≠ 0) (hk : k ≤ n) :
    (linear hk0 hk).IsPositiveChart (innerChart n) :=
  (isPositiveChart_stereo hk0 hk).comp_ballParam hk (map_zero _) one_pos

theorem norm_ballParam_lt (v : Euc n) : ‖ballParam 0 1 v‖ < 1 :=
  mem_ball_zero_iff.1 (ballParam_mem 0 one_pos v)

/-- **The insertion depends only on the class of the inserted object.** -/
theorem ins_equivalent_of_cpt (hk' : k < n) (he : A.IsPositiveChart e)
    (H : (cpt hk0 hk t).Equivalent (cpt hk0 hk t')) :
    (ins hk0 hk A e he t).Equivalent (ins hk0 hk A e he t') := by
  obtain ⟨g, hg⟩ := H
  have hS := isPositiveChart_stereo hk0 hk
  have hc : ∀ t : LongInvolution n k, (cpt hk0 hk t).IsPositiveChart (outerChart n) := fun t =>
    hS.ins (isPositiveChart_outerChart hk0 hk) fun v => rot_stereo_notMem (norm_ballParam_lt v)
  obtain ⟨g', hg', h1⟩ := exists_isEquivalence_chart hk0 hk (isPreconnected_fixed hk0 hk' _)
    ((hc t).comp_isEquivalence hg) (hc t')
  -- The diffeomorphism `f` is the identity near the centre of the second chart.
  let f : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n := g.trans g'
  have hf : (cpt hk0 hk t).IsEquivalence (cpt hk0 hk t') f := hg.trans hg'
  have hfid : ∀ v, ‖v‖ ≤ 1 → f (outerChart n v) = outerChart n v := h1
  have hc0 : outerChart n 0 = rot n (stereo n 0) := by simp [outerChart, ballParam]
  have hN : f (rot n (stereo n 0)) = rot n (stereo n 0) := hc0 ▸ hfid 0 (by simp)
  have hN' : f.symm (rot n (stereo n 0)) = rot n (stereo n 0) := by
    conv_lhs => rw [← hN]
    exact f.symm_apply_apply _
  have hst : ∀ v, stereo n (stereoConj f v) = f (stereo n v) := stereo_stereoConj f.injective hN
  have hst' : ∀ v, stereo n (stereoConj f.symm v) = f.symm (stereo n v) :=
    stereo_stereoConj f.symm.injective hN'
  let q : Euc n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Euc n :=
    { toFun := stereoConj f
      invFun := stereoConj f.symm
      left_inv := fun v => injective_stereo (by rw [hst', hst, f.symm_apply_apply])
      right_inv := fun v => injective_stereo (by rw [hst, hst', f.apply_symm_apply])
      contMDiff_toFun := contMDiff_stereoConj f.contMDiff f.injective hN
      contMDiff_invFun := contMDiff_stereoConj f.symm.contMDiff f.symm.injective hN' }
  have hq : ∀ v, stereo n (q v) = f (stereo n v) := hst
  obtain ⟨R, hR⟩ : ∃ R, ∀ v, R ≤ ‖v‖ → q v = v := by
    have h2 : ∀ᶠ x in 𝓝 (rot n (stereo n 0)), f x = x := by
      have h3 := (hc t).isOpenEmbedding.isOpenMap _ (isOpen_ball (x := (0 : Euc n)) (ε := 1))
      filter_upwards [h3.mem_nhds ⟨0, by simp, hc0⟩]
      rintro _ ⟨v, hv, rfl⟩
      exact hfid v (mem_ball_zero_iff.1 hv).le
    have h4 : ∀ᶠ v in 𝓝 (0 : Euc n), f (rot n (stereo n v)) = rot n (stereo n v) :=
      (isPositiveChart_rot_stereo hk0 hk).contMDiff.continuous.continuousAt.eventually h2
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h4
    refine ⟨2 / δ, fun v hv => injective_stereo ?_⟩
    have hv0 : 0 < ‖v‖ := (by positivity : 0 < 2 / δ).trans_le hv
    have h5 := h4 (inversion n v) (by
      rw [mem_ball_zero_iff, norm_inversion, inv_lt_comm₀ hv0 hδ]
      refine lt_of_lt_of_le ?_ hv
      rw [inv_eq_one_div]
      gcongr
      norm_num)
    rwa [rot_stereo (inversion_ne_zero (norm_pos_iff.1 hv0)), inversion_inversion, ← hq] at h5
  refine ins_equivalent_of_conj hk' he q hR fun v => injective_stereo ?_
  rw [hq]
  have h6 : ∀ (t : LongInvolution n k) v, cpt hk0 hk t (stereo n v) = stereo n (t v) :=
    fun t v => ins_apply hS v
  rw [← h6, hf.apply_eq, ← hq, h6]

/-- **The sum of classes**: the class of `C` is that of the insertion into `A` of the normal form of
`B`. -/
def IsSum (hk0 : k ≠ 0) (hk : k ≤ n) (A B C : SphereInvolution n k) : Prop :=
  ∃ e, ∃ he : A.IsPositiveChart e, ∃ t, B.Equivalent (cpt hk0 hk t) ∧
    C.Equivalent (ins hk0 hk A e he t)

theorem exists_isPositiveChart' (hk' : k < n) (A : SphereInvolution n k) :
    ∃ e, A.IsPositiveChart e :=
  let ⟨_, hx⟩ := A.exists_apply_eq
  let ⟨e, he, _⟩ := exists_isPositiveChart hk' A hx
  ⟨e, he⟩

theorem exists_equivalent_cpt (hk0 : k ≠ 0) (hk : k ≤ n) (hk' : k < n) (B : SphereInvolution n k) :
    ∃ t, B.Equivalent (cpt hk0 hk t) :=
  let ⟨_, hφ⟩ := exists_isPositiveChart' hk' B
  let ⟨t, h, H, _⟩ := exists_isEquivalence_cpt hk0 hk hk' B hφ
  ⟨t, h, H⟩

theorem exists_isSum (hk0 : k ≠ 0) (hk : k ≤ n) (hk' : k < n) (A B : SphereInvolution n k) :
    ∃ C, IsSum hk0 hk A B C :=
  let ⟨e, he⟩ := exists_isPositiveChart' hk' A
  let ⟨t, ht⟩ := exists_equivalent_cpt hk0 hk hk' B
  ⟨_, e, he, t, ht, .refl _⟩

/-- **The sum is well defined on classes.** -/
theorem IsSum.equivalent (hk' : k < n) {A' B' C' : SphereInvolution n k}
    (h : IsSum hk0 hk A B C) (h' : IsSum hk0 hk A' B' C') (hA : A.Equivalent A')
    (hB : B.Equivalent B') : C.Equivalent C' := by
  obtain ⟨e, he, t, h1, h2⟩ := h
  obtain ⟨e', he', t', h3, h4⟩ := h'
  exact h2.trans ((ins_equivalent_chart hk' hA he he').trans
    ((ins_equivalent_of_cpt hk' he' (h1.symm.trans (hB.trans h3))).trans h4.symm))

theorem IsSum.congr (hk' : k < n) {A' B' C' : SphereInvolution n k} (h : IsSum hk0 hk A B C)
    (hA : A.Equivalent A') (hB : B.Equivalent B') (hC : C.Equivalent C') :
    IsSum hk0 hk A' B' C' := by
  obtain ⟨C₁, h₁⟩ := exists_isSum hk0 hk hk' A' B'
  have h2 := hC.symm.trans (h.equivalent hk' h₁ hA hB)
  obtain ⟨e, he, t, h3, h4⟩ := h₁
  exact ⟨e, he, t, h3, h2.trans h4⟩

/-- **The linear object is a neutral element.** -/
theorem isSum_linear (hk0 : k ≠ 0) (hk : k ≤ n) (hk' : k < n) (A : SphereInvolution n k) :
    IsSum hk0 hk A (linear hk0 hk) A :=
  let ⟨e, he⟩ := exists_isPositiveChart' hk' A
  ⟨e, he, .lin hk, (ins_lin_equivalent hk' _).symm, (ins_lin_equivalent hk' he).symm⟩

/-- **Commutativity of the sum**: the rotation exchanges the two charts of the linear object. -/
theorem IsSum.comm (hk' : k < n) (h : IsSum hk0 hk A B C) : IsSum hk0 hk B A C := by
  obtain ⟨tA, hA⟩ := exists_equivalent_cpt hk0 hk hk' A
  obtain ⟨tB, hB⟩ := exists_equivalent_cpt hk0 hk hk' B
  have hi := isPositiveChart_innerChart hk0 hk
  have ho := isPositiveChart_outerChart hk0 hk
  have h1 : ∀ v, outerChart n v ∉ innerChart n '' closedBall 0 1 := fun v => by
    rintro ⟨w, -, h⟩
    exact rot_stereo_notMem (norm_ballParam_lt v)
      ⟨_, mem_closedBall_zero_iff.2 (norm_ballParam_lt w).le, h⟩
  have h2 : ∀ v, innerChart n v ∉ outerChart n '' closedBall 0 1 := fun v => by
    rintro ⟨w, -, h⟩
    exact stereo_notMem (norm_ballParam_lt v)
      ⟨_, mem_closedBall_zero_iff.2 (norm_ballParam_lt w).le, h⟩
  -- The sum of the classes of insertions along the two charts of the linear object.
  have key : ∀ (A B : SphereInvolution n k) (tA tB : LongInvolution n k),
      A.Equivalent (cpt hk0 hk tA) → B.Equivalent (cpt hk0 hk tB) →
      IsSum hk0 hk A B (ins hk0 hk (ins hk0 hk _ _ hi tA) _ (hi.ins ho h1) tB) :=
    fun A B tA tB hA hB => IsSum.congr hk' ⟨_, _, tB, .refl _, .refl _⟩
      ((ins_equivalent_chart hk' (.refl _) hi _).trans hA.symm) hB.symm (.refl _)
  refine (key B A tB tA hB hA).congr hk' (.refl _) (.refl _)
    (Equivalent.symm ((h.equivalent hk' (key A B tA tB hA hB) (.refl _) (.refl _)).trans ?_))
  refine (ins_ins_equivalent hk' hi ho h1 h2).trans ?_
  -- The rotation carries one iterated insertion to the other one.
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk ho.injective 1
  have hR := isEquivalence_rotDiffeo hk0 hk'
  have hR1 : ∀ v, rotDiffeo n (outerChart n v) = innerChart n v := fun v => rot_rot _
  have hR2 : ∀ v, rotDiffeo n (innerChart n v) = outerChart n v := fun v => rfl
  have hR3 : ∀ x, x ∉ outerChart n '' closedBall 0 1 →
      rotDiffeo n x ∉ innerChart n '' closedBall 0 1 := by
    rintro x hx ⟨v, hv, h⟩
    exact hx ⟨v, hv, (rotDiffeo n).injective ((hR1 v).trans h)⟩
  have hR4 : ∀ x, x ∉ innerChart n '' closedBall 0 1 →
      rotDiffeo n x ∉ outerChart n '' closedBall 0 1 := by
    rintro x hx ⟨v, hv, h⟩
    exact hx ⟨v, hv, (rotDiffeo n).injective ((hR2 v).trans h)⟩
  refine ⟨rotDiffeo n, isEquivalence_of_point (by omega) (isPreconnected_fixed hk0 hk' _)
    (fun x => ?_) (ho.positive w) (hR.preserves _ _ (ho.positive w))
    (ins_fixedPositive _ (h1 w) (ins_fixedPositive ho hwK (ho.fixedPositive w hw)))
    (ins_fixedPositive _ (hR4 _ (h1 w)) (ins_fixedPositive hi (hR3 _ hwK)
      (hR.preserves_fixed _ _ (ho.fixedPositive w hw))))⟩
  by_cases hx : x ∈ innerChart n '' closedBall 0 1
  · obtain ⟨v, -, rfl⟩ := hx
    rw [ins_apply, hR2, hR2, ins_apply]
  · by_cases hx' : x ∈ outerChart n '' closedBall 0 1
    · obtain ⟨v, -, rfl⟩ := hx'
      rw [ins_of_notMem _ hx, ins_apply, hR1, hR1, ins_of_notMem _ (h2 v), ins_apply]
    · rw [ins_of_notMem _ hx, ins_of_notMem _ hx', ins_of_notMem _ (hR4 _ hx),
        ins_of_notMem _ (hR3 _ hx'), hR.apply_eq]

/-- **The sums `(A + B) + C` and `(A + C) + B` agree.** -/
theorem IsSum.right_comm (hk' : k < n) {E F : SphereInvolution n k} (h : IsSum hk0 hk A B D)
    (h' : IsSum hk0 hk D C E) (h'' : IsSum hk0 hk A C F) : IsSum hk0 hk F B E := by
  obtain ⟨e, he⟩ := exists_isPositiveChart' hk' A
  obtain ⟨tB, hB⟩ := exists_equivalent_cpt hk0 hk hk' B
  obtain ⟨tC, hC⟩ := exists_equivalent_cpt hk0 hk hk' C
  obtain ⟨w, hw, hw3⟩ := exists_norm_eq_linInvolution (n := n) hk0 hk (R := 3) (by norm_num)
  have h1 := he.comp_ballParam hk (map_zero _) one_pos
  have h2 := he.comp_ballParam hk hw one_pos
  have hne : ∀ u v, ballParam (0 : Euc n) 1 u ≠ ballParam w 1 v := fun u v h => by
    have h3 := ballParam_mem w one_pos v
    rw [← h, mem_ball, dist_eq_norm] at h3
    have h4 := norm_ballParam_lt u
    have h5 := norm_sub_norm_le w (ballParam 0 1 u)
    rw [norm_sub_rev] at h5
    linarith
  have h3 : ∀ v, (e ∘ ballParam w 1) v ∉ (e ∘ ballParam 0 1) '' closedBall 0 1 := by
    rintro v ⟨u, -, h⟩
    exact hne u v (he.injective h)
  have h4 : ∀ v, (e ∘ ballParam 0 1) v ∉ (e ∘ ballParam w 1) '' closedBall 0 1 := by
    rintro v ⟨u, -, h⟩
    exact hne v u (he.injective h.symm)
  have hD := h.equivalent hk' ⟨_, h1, tB, hB, .refl _⟩ (.refl _) (.refl _)
  have hE := h'.equivalent hk' ⟨_, h1.ins h2 h3, tC, hC, .refl _⟩ hD (.refl _)
  have hF := h''.equivalent hk' ⟨_, h2, tC, hC, .refl _⟩ (.refl _) (.refl _)
  exact IsSum.congr hk' ⟨_, h2.ins h1 h4, tB, hB, hE.trans (ins_ins_equivalent hk' h1 h2 h3 h4)⟩
    hF.symm (.refl _) (.refl _)

end SphereInvolution

end TopComb
