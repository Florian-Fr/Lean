module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.UnrolledOrientation
public import TopComb.TransformationGroups.SphereInvolutions.LEquivalence

/-!
# `L`-equivalent involutions are related by a cylinder with product ends

* `TopComb.SmoothInvolution.Flattening.cylinder`: the cylinder with product ends that is given by a
  smooth involution of `M × [0, 1]` which preserves the ends;
* `TopComb.SmoothInvolution.LEquivalent.cylEquivalent`: `L`-equivalent objects are related by a
  cylinder with product ends.

The statements extend those of `TopComb.TransformationGroups.SphereInvolutions.LEquivalence` from
`Sⁿ` to manifolds `M`; for `M = Sⁿ` the last one is
`TopComb.SphereInvolution.LEquivalent.cylEquivalent`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1}
  {A B : SmoothInvolution n k M}

namespace Flattening

variable (F : Flattening n J)

theorem lift_of_nonpos (hA : ∀ x, J (x, 0) = (A x, 0)) (x : M) {t : ℝ} (ht : t ≤ 0) :
    F.lift (x, t) = (A x, t) := by
  rw [F.lift_eq (.inl (ht.trans_lt F.ε_pos)), D, F.S_of_nonpos x t ht, hA]

theorem lift_of_one_le (hB : ∀ x, J (x, 1) = (B x, 1)) (x : M) {t : ℝ} (ht : 1 ≤ t) :
    F.lift (x, t) = (B x, t) := by
  rw [F.lift_eq (.inr (show 1 - F.ε < t by linarith [F.ε_pos])), D, F.S_of_one_le x t ht, hB]

/-- The orientation of the fixed set of the involution of `M × ℝ`. -/
def fixedOrientation (o' : FixedOrientation (modelC n) J (k + 1))
    (hA : ∀ x, J (x, 0) = (A x, 0)) (hB : ∀ x, J (x, 1) = (B x, 1)) (hfA : FitsAt o' A 0)
    (hfB : FitsAt o' B 1) : FixedOrientation (modelQ n) F.lift (k + 1) where
  Positive z b := (z.2 ∈ Ioo (0 : ℝ) 1 → o'.Positive (F.D z)
      fun j => mfderiv (modelQ n) (modelC n) F.D z (b j)) ∧
    (z.2 ≤ 0 → (A.fixedOrientation.prodLine A.mdifferentiable).Positive z b) ∧
    (1 ≤ z.2 → (B.fixedOrientation.prodLine B.mdifferentiable).Positive z b)
  apply_eq_of_positive := fun {z b} h => by
    rcases le_or_gt z.2 0 with h0 | h0
    · exact (F.lift_of_nonpos hA z.1 h0).trans (FixedOrientation.apply_eq_of_positive _ (h.2.1 h0))
    rcases le_or_gt 1 z.2 with h1 | h1
    · exact (F.lift_of_one_le hB z.1 h1).trans (FixedOrientation.apply_eq_of_positive _ (h.2.2 h1))
    · refine F.D_injOn (F.lift_mem ⟨h0, h1⟩) ⟨h0, h1⟩ ?_
      rw [F.D_lift, o'.apply_eq_of_positive (h.1 ⟨h0, h1⟩)]
  orientsNear := fun ⟨x, t⟩ hz => by
    have hP₁ : ∀ (z : M × ℝ) (_ : z.2 ∈ Ioo (0 : ℝ) 1)
        (b : Fin (k + 1) → TangentSpace (modelQ n) z), ((z.2 ∈ Ioo (0 : ℝ) 1 → o'.Positive (F.D z)
          fun j => mfderiv (modelQ n) (modelC n) F.D z (b j)) ∧
        (z.2 ≤ 0 → (A.fixedOrientation.prodLine A.mdifferentiable).Positive z b) ∧
        (1 ≤ z.2 → (B.fixedOrientation.prodLine B.mdifferentiable).Positive z b)) ↔
          o'.Positive (F.D z) fun j => mfderiv (modelQ n) (modelC n) F.D z (b j) :=
      fun z hz b => ⟨fun h => h.1 hz, fun h => ⟨fun _ => h, fun h' => absurd hz.1 h'.not_gt,
        fun h' => absurd hz.2 h'.not_gt⟩⟩
    have hP₂ : ∀ (z : M × ℝ) (_ : z.2 ≤ 0)
        (b : Fin (k + 1) → TangentSpace (modelQ n) z), ((z.2 ∈ Ioo (0 : ℝ) 1 → o'.Positive (F.D z)
          fun j => mfderiv (modelQ n) (modelC n) F.D z (b j)) ∧
        (z.2 ≤ 0 → (A.fixedOrientation.prodLine A.mdifferentiable).Positive z b) ∧
        (1 ≤ z.2 → (B.fixedOrientation.prodLine B.mdifferentiable).Positive z b)) ↔
          (A.fixedOrientation.prodLine A.mdifferentiable).Positive z b :=
      fun z hz b => ⟨fun h => h.2.1 hz, fun h => ⟨fun h' => absurd h'.1 hz.not_gt, fun _ => h,
        fun h' => absurd (h'.trans hz) one_pos.not_ge⟩⟩
    have hP₃ : ∀ (z : M × ℝ) (_ : 1 ≤ z.2)
        (b : Fin (k + 1) → TangentSpace (modelQ n) z), ((z.2 ∈ Ioo (0 : ℝ) 1 → o'.Positive (F.D z)
          fun j => mfderiv (modelQ n) (modelC n) F.D z (b j)) ∧
        (z.2 ≤ 0 → (A.fixedOrientation.prodLine A.mdifferentiable).Positive z b) ∧
        (1 ≤ z.2 → (B.fixedOrientation.prodLine B.mdifferentiable).Positive z b)) ↔
          (B.fixedOrientation.prodLine B.mdifferentiable).Positive z b :=
      fun z hz b => ⟨fun h => h.2.2 hz, fun h => ⟨fun h' => absurd h'.2 hz.not_gt,
        fun h' => absurd (hz.trans h') one_pos.not_ge, fun _ => h⟩⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · refine ((A.fixedOrientation.prodLine A.mdifferentiable).orientsNear (x, t)
        ((F.lift_of_nonpos hA x h.le).symm.trans hz)).congr ?_ ?_
      all_goals filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with y hy
      · exact (F.lift_of_nonpos hA y.1 (le_of_lt hy)).symm
      · exact fun _ b => (hP₂ y (le_of_lt hy) b).symm
    · refine F.orientsNear_end o' hA hfA (uniqueDiffOn_Iic 0) self_mem_Iic F.S_of_nonpos
        (fun x t ht => F.lift_of_nonpos hA x ht) ?_ hP₁ hP₂ hz
      filter_upwards [gt_mem_nhds one_pos] with t ht
      exact (le_or_gt t 0).imp_right fun h => ⟨h, ht⟩
    rcases lt_trichotomy t 1 with h1 | rfl | h1
    · have hI : IsOpen {q : M × ℝ | q.2 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
      refine (o'.orientsNear (F.D (x, t)) (by rw [← F.D_lift, hz])).comap hz
        (F.isLocalDiffeomorphAt_D ⟨h, h1⟩)
        (.of_forall fun y => F.contMDiff_lift.mdifferentiable (by simp) _)
        (.of_forall fun y => F.contMDiff.mdifferentiable (by simp) _) (.of_forall F.D_lift) ?_
      filter_upwards [hI.mem_nhds ⟨h, h1⟩] with y hy using fun _ b => hP₁ y hy b
    · refine F.orientsNear_end o' hB hfB (uniqueDiffOn_Ici 1) self_mem_Ici F.S_of_one_le
        (fun x t ht => F.lift_of_one_le hB x ht) ?_ hP₁ hP₃ hz
      filter_upwards [lt_mem_nhds one_pos] with t ht
      exact (le_or_gt 1 t).imp_right fun h => ⟨ht, h⟩
    · refine ((B.fixedOrientation.prodLine B.mdifferentiable).orientsNear (x, t)
        ((F.lift_of_one_le hB x h1.le).symm.trans hz)).congr ?_ ?_
      all_goals filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h1] with y hy
      · exact (F.lift_of_one_le hB y.1 (le_of_lt hy)).symm
      · exact fun _ b => (hP₃ y (le_of_lt hy) b).symm

/-- **The cylinder with product ends** of an involution of `M × [0, 1]`. -/
def cylinder (o' : FixedOrientation (modelC n) J (k + 1)) (hA : ∀ x, J (x, 0) = (A x, 0))
    (hB : ∀ x, J (x, 1) = (B x, 1)) (hfA : FitsAt o' A 0) (hfB : FitsAt o' B 1)
    (hAB : A.orientation = B.orientation) : Cylinder A B where
  toFun := F.lift
  contMDiff := F.contMDiff_lift
  involutive := F.lift_lift
  lo := 0
  hi := 1
  eq_lo x _ ht := F.lift_of_nonpos hA x ht
  eq_hi x _ ht := F.lift_of_one_le hB x ht
  orientation_eq := hAB
  fo := F.fixedOrientation o' hA hB hfA hfB
  pos_lo _ _ ht b hb := ⟨fun h => absurd h.1 ht.not_gt, fun _ => ⟨b, hb, .refl _⟩,
    fun h => absurd (h.trans_lt ht) one_pos.not_gt⟩
  pos_hi _ _ ht b hb := ⟨fun h => absurd h.2 ht.not_gt, fun h => absurd (ht.trans_le h)
    one_pos.not_gt, fun _ => ⟨b, hb, .refl _⟩⟩

end Flattening

/-- **Orientations of the two ends agree** if they fit to an orientation of `M × [0, 1]`. -/
theorem orientation_eq_of_fits [T2Space M] [CompactSpace M] [Nonempty M]
    (o : FixedOrientation (modelC n) (id : M × Icc (0 : ℝ) 1 → _) (n + 1))
    {A B : SmoothInvolution n n M} (hA : ∀ x, A x = x) (hB : ∀ x, B x = x) (hfA : FitsAt o A 0)
    (hfB : FitsAt o B 1) {x : M} {b : Fin n → TangentSpace (𝓡 n) x}
    (hb : A.fixedOrientation.Positive x b) : B.fixedOrientation.Positive x b := by
  obtain ⟨F⟩ := nonempty_flattening (n := n) (J := (id : M × Icc (0 : ℝ) 1 → _)) contMDiff_id
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h₀ : ∀ x : M, (id (x, (0 : Icc (0 : ℝ) 1)) : M × Icc (0 : ℝ) 1) = (A x, 0) :=
    fun x => by rw [hA, id]
  have h₁ : ∀ x : M, (id (x, (1 : Icc (0 : ℝ) 1)) : M × Icc (0 : ℝ) 1) = (B x, 1) :=
    fun x => by rw [hB, id]
  have hl : F.lift = id := funext fun z => by
    by_cases h : z.2 ∈ Ioo (0 : ℝ) 1
    · exact F.D_injOn (F.lift_mem h) h (F.D_lift z)
    · rw [F.lift_eq (F.not_mem_Ioo h)]
      rfl
  let p := F.fixedOrientation o h₀ h₁ hfA hfB
  have h2 : p.Positive (x, -1) (consFrame (0, 1) b) := ⟨fun h => absurd h.1 (by norm_num),
    fun _ => ⟨b, hb, .refl _⟩, fun h => absurd h (by norm_num)⟩
  have h3 : ∀ t : ℝ, IsFixedFrame (modelQ n) F.lift (x, t) (consFrame (0, 1) b) := fun t => by
    have h4 := h2.isFixedFrame
    rw [hl] at h4 ⊢
    refine ⟨h4.1, fun v => (h4.2 v).trans ?_⟩
    rw [mfderiv_id, mfderiv_id]
    exact Iff.rfl
  have h4 := p.positive_iff_of_preconnected (Z := ℝ) (γ := fun t => (x, t))
    (b := fun _ => consFrame (0, 1) b) (Continuous.prodMk_right x) (fun j =>
      continuous_iff_continuousAt.2 fun t => ?_) (fun t => by rw [hl]; rfl) h3 (-1) 2
  · obtain ⟨c, hc, h5⟩ := (h4.1 h2).2.2 one_le_two
    have h6 : (0 : Euc n) - (1 / 1 : ℝ) • (0 : Euc n) ∈
        Submodule.span ℝ (range (c : Fin n → Euc n)) := by
      rw [smul_zero, sub_zero]
      exact Submodule.zero_mem _
    exact (hc.iff_sameSide b).2 ((sameSide_consFrame_iff (E := Euc n) one_pos one_pos h6).1 h5)
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact continuousAt_tangent_prod (γ := fun _ : ℝ => x) (b := fun _ => (0 : Euc n))
        continuousAt_const continuousAt_id continuousAt_const
    · exact continuousAt_tangent_prod (γ := fun _ : ℝ => x) (b := fun _ => b j)
        continuousAt_const continuousAt_id continuousAt_const

theorem exists_positive_map {h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N}
    {m : ℕ} {T : M → M} {T' : N → N} {o : FixedOrientation (𝓡 n) T m}
    {o' : FixedOrientation (𝓡 n) T' m} (ho : o.Preserves o' h) (hc : ∀ x, h (T x) = T' (h x))
    {x : M} {b : Fin m → TangentSpace (𝓡 n) (h x)} (hb : o'.Positive (h x) b) :
    ∃ c, o.Positive x c ∧ ∀ i, (b i : Euc n) = mfderiv (𝓡 n) (𝓡 n) h x (c i) := by
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv (h.isLocalDiffeomorph x)
  have h1 : ∀ i, (b i : Euc n) = mfderiv (𝓡 n) (𝓡 n) h x (L.symm (b i)) := fun i =>
    (L.apply_symm_apply (b i)).symm.trans (hL _)
  refine ⟨fun i => L.symm (b i), ?_, h1⟩
  refine (ho.positive_iff (h.injective ((hc x).trans (o'.apply_eq_of_positive hb)))
    (h.isLocalDiffeomorph x) _).1 (hb.congr_point rfl fun i => (h1 i).symm)

theorem apply_conj_of_end {A : SmoothInvolution n k N} {h : N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M}
    {i : Icc (0 : ℝ) 1} (hJ : ∀ x, J (h x, i) = (h (A x), i)) (x : M) :
    J (x, i) = (A.conj h x, i) := by
  obtain ⟨y, rfl⟩ : ∃ y, h y = x := ⟨h.symm x, h.apply_symm_apply x⟩
  rw [hJ, (A.isEquivalence_conj h).apply_eq]

/-- **`L`-equivalent objects are related by a cylinder with product ends.** -/
theorem LEquivalent.cylEquivalent [T2Space M] [CompactSpace M] {B : SmoothInvolution n k N}
    (h : A.LEquivalent B) : A.CylEquivalent B := by
  obtain ⟨J, o, o', hJ, hi, ⟨h₀, hJ₀, ho₀, ho₀'⟩, ⟨h₁, hJ₁, ho₁, ho₁'⟩⟩ := h
  have : Nonempty M := ⟨A.exists_apply_eq.choose⟩
  have hs : ∀ x : M, ∃ y, h₀ y = x := fun x => ⟨h₀.symm x, h₀.apply_symm_apply x⟩
  have hs' : ∀ x : M, ∃ y, h₁ y = x := fun x => ⟨h₁.symm x, h₁.apply_symm_apply x⟩
  have hE₀ := A.isEquivalence_conj h₀
  have hE₁ := B.isEquivalence_conj h₁
  obtain ⟨F⟩ := nonempty_flattening hJ hi (fun x => by rw [apply_conj_of_end hJ₀])
    (fun x => by rw [apply_conj_of_end hJ₁])
  have hf₀ : FitsAt o' (A.conj h₀) 0 := fun x b ν hb hν hν' => by
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨c, hc, hbc⟩ := exists_positive_map hE₀.preserves_fixed hE₀.apply_eq hb
    obtain rfl : b = fun i => (mfderiv (𝓡 n) (𝓡 n) h₀ y (c i) : Euc n) := funext hbc
    exact ho₀' y c ν hc hν hν'
  have hf₁ : FitsAt o' (B.conj h₁) 1 := fun x b ν hb hν hν' => by
    obtain ⟨y, rfl⟩ := hs' x
    obtain ⟨c, hc, hbc⟩ := exists_positive_map hE₁.preserves_fixed hE₁.apply_eq hb
    obtain rfl : b = fun i => (mfderiv (𝓡 n) (𝓡 n) h₁ y (c i) : Euc n) := funext hbc
    exact ho₁' y c ν hc hν hν'
  have hg₀ : FitsAt o (idObject (A.conj h₀).orientation) 0 := fun x b ν hb hν _ => by
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨c, hc, hbc⟩ := exists_positive_map hE₀.preserves (fun _ => rfl) hb
    obtain rfl : b = fun i => (mfderiv (𝓡 n) (𝓡 n) h₀ y (c i) : Euc n) := funext hbc
    exact ho₀ y c ν hc hν
  have hg₁ : FitsAt o (idObject (B.conj h₁).orientation) 1 := fun x b ν hb hν _ => by
    obtain ⟨y, rfl⟩ := hs' x
    obtain ⟨c, hc, hbc⟩ := exists_positive_map hE₁.preserves (fun _ => rfl) hb
    obtain rfl : b = fun i => (mfderiv (𝓡 n) (𝓡 n) h₁ y (c i) : Euc n) := funext hbc
    exact ho₁ y c ν hc hν
  have hor : (A.conj h₀).orientation = (B.conj h₁).orientation := by
    refine FixedOrientation.ext fun x _ b => ?_
    obtain ⟨c, hc⟩ := (A.conj h₀).orientation.exists_positive (x := x) rfl
    have h1 := orientation_eq_of_fits o (fun _ => rfl) (fun _ => rfl) hg₀ hg₁ hc
    exact (hc.iff_sameSide b).trans (FixedOrientation.Positive.iff_sameSide
      (o := (B.conj h₁).orientation) h1 b).symm
  exact ⟨_, _, ⟨h₀, hE₀⟩, ⟨h₁, hE₁⟩,
    ⟨F.cylinder o' (apply_conj_of_end hJ₀) (apply_conj_of_end hJ₁) hf₀ hf₁ hor⟩⟩

end TopComb.SmoothInvolution
