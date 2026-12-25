module

public import TopComb.TransformationGroups.SphereInvolutions.SumClasses
public import TopComb.TransformationGroups.SphereInvolutions.ProductOrientation

/-!
# Cylinders with product ends

* `TopComb.SphereInvolution.Cylinder A B`: a smooth involution of `Sⁿ × ℝ` that is `A × id` near the
  lower end and `B × id` near the upper end, with an orientation of the fixed set;
* `TopComb.SphereInvolution.CylEquivalent`: the relation given by cylinders. It is an equivalence
  relation: `CylEquivalent.symm`, `CylEquivalent.trans`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

/-- The model of `Sⁿ × ℝ`. -/
abbrev modelQ (n : ℕ) : ModelWithCorners ℝ (Euc n × ℝ) (ModelProd (Euc n) ℝ) :=
  (𝓡 n).prod 𝓘(ℝ, ℝ)

/-- The differential of a product with a diffeomorphism of the line. -/
theorem mfderiv_prodMap_line {n : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [TopologicalSpace M'] [ChartedSpace (Euc n) M'] {f : M → M'} {x : M}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) {g : ℝ → ℝ} {t c : ℝ} (hg : HasDerivAt g c t)
    (v : Euc n × ℝ) : (mfderiv (modelQ n) (modelQ n) (Prod.map f g) (x, t) v : Euc n × ℝ) =
      ((mfderiv (𝓡 n) (𝓡 n) f x v.1 : Euc n), v.2 * c) := by
  rw [mfderiv_prodMap hf hg.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hg.hasFDerivAt.fderiv]
  rfl

namespace SphereInvolution

variable {n k : ℕ} {A B C A' B' : SphereInvolution n k}

/-- **Cylinders with product ends** between two involutions of `Sⁿ` with the same orientation of the
sphere: a smooth involution of `Sⁿ × ℝ` that is `A × id` below `lo` and `B × id` above `hi`, with an
orientation of the fixed set that is given at both ends by the direction of the line and the
orientations of the fixed sets of `A` and `B`. -/
structure Cylinder (A B : SphereInvolution n k) where
  /-- The involution. -/
  toFun : USph n × ℝ → USph n × ℝ
  contMDiff : ContMDiff (modelQ n) (modelQ n) ∞ toFun
  involutive : Function.Involutive toFun
  /-- The upper bound of the lower end. -/
  lo : ℝ
  /-- The lower bound of the upper end. -/
  hi : ℝ
  eq_lo : ∀ x, ∀ t ≤ lo, toFun (x, t) = (A x, t)
  eq_hi : ∀ x t, hi ≤ t → toFun (x, t) = (B x, t)
  orientation_eq : A.orientation = B.orientation
  /-- The orientation of the fixed set. -/
  fo : FixedOrientation (modelQ n) toFun (k + 1)
  pos_lo : ∀ x, ∀ t < lo, ∀ b, A.fixedOrientation.Positive x b →
    fo.Positive (x, t) (consFrame (0, 1) b)
  pos_hi : ∀ x t, hi < t → ∀ b, B.fixedOrientation.Positive x b →
    fo.Positive (x, t) (consFrame (0, 1) b)

namespace Cylinder

instance : CoeFun (Cylinder A B) fun _ => USph n × ℝ → USph n × ℝ := ⟨toFun⟩

/-- The product cylinder. -/
def refl (A : SphereInvolution n k) : Cylinder A A where
  toFun := Prod.map A id
  contMDiff := A.contMDiff.prodMap contMDiff_id
  involutive _ := Prod.ext (A.involutive _) rfl
  lo := 0
  hi := 1
  eq_lo _ _ _ := rfl
  eq_hi _ _ _ := rfl
  orientation_eq := rfl
  fo := A.fixedOrientation.prodLine A.mdifferentiable
  pos_lo _ _ _ b hb := ⟨b, hb, .refl _⟩
  pos_hi _ _ _ b hb := ⟨b, hb, .refl _⟩

/-- The positive frames at the lower end. -/
theorem pos_lo_iff (J : Cylinder A B) {x : USph n} (hx : A x = x) {t : ℝ} (ht : t < J.lo)
    (c : Fin (k + 1) → TangentSpace (modelQ n) (x, t)) : J.fo.Positive (x, t) c ↔
      (A.fixedOrientation.prodLine A.mdifferentiable).Positive (x, t) c := by
  obtain ⟨b, hb⟩ := A.fixedOrientation.exists_positive hx
  exact ((J.pos_lo x t ht b hb).iff_sameSide c).trans
    (FixedOrientation.prodLine_positive_iff hb c).symm

/-- The positive frames at the upper end. -/
theorem pos_hi_iff (J : Cylinder A B) {x : USph n} (hx : B x = x) {t : ℝ} (ht : J.hi < t)
    (c : Fin (k + 1) → TangentSpace (modelQ n) (x, t)) : J.fo.Positive (x, t) c ↔
      (B.fixedOrientation.prodLine B.mdifferentiable).Positive (x, t) c := by
  obtain ⟨b, hb⟩ := B.fixedOrientation.exists_positive hx
  exact ((J.pos_hi x t ht b hb).iff_sameSide c).trans
    (FixedOrientation.prodLine_positive_iff hb c).symm

/-- **Transport of a cylinder** by a diffeomorphism of the sphere and a translation. -/
def transport (J : Cylinder A B) {g : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n} (hA : A.IsEquivalence A' g)
    (hB : B.IsEquivalence B' g) (c : ℝ) : Cylinder A' B' :=
  have hθ : ContMDiff (modelQ n) (modelQ n) ∞ (Prod.map g.symm fun t : ℝ => t + -c) :=
    g.symm.contMDiff.prodMap (contDiff_id.add contDiff_const).contMDiff
  have hθ' : ContMDiff (modelQ n) (modelQ n) ∞ (Prod.map g fun t : ℝ => t + c) :=
    g.contMDiff.prodMap (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun t : ℝ => t + c).contMDiff
  let θ : (USph n × ℝ) ≃ₘ^∞⟮modelQ n, modelQ n⟯ (USph n × ℝ) :=
    { toFun := Prod.map g.symm fun t : ℝ => t + -c
      invFun := Prod.map g fun t : ℝ => t + c
      left_inv := fun z => Prod.ext (g.apply_symm_apply _) (by simp)
      right_inv := fun z => Prod.ext (g.symm_apply_apply _) (by simp)
      contMDiff_toFun := hθ
      contMDiff_invFun := hθ' }
  have hJ : ContMDiff (modelQ n) (modelQ n) ∞ fun z => θ.symm (J (θ z)) :=
    θ.symm.contMDiff.comp (J.contMDiff.comp θ.contMDiff)
  have hpos : ∀ (x : USph n) (t : ℝ) (b : Fin k → Euc n),
      (fun i => (mfderiv (modelQ n) (modelQ n) θ (x, t) (consFrame (0, 1) b i) : Euc n × ℝ)) =
        consFrame (0, 1) fun i => (mfderiv (𝓡 n) (𝓡 n) g.symm x (b i) : Euc n) := fun x t b => by
    funext i
    refine (mfderiv_prodMap_line (g.symm.mdifferentiable (by simp) x)
      ((hasDerivAt_id t).add_const (-c)) _).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext (map_zero _) (one_mul 1)
    · exact Prod.ext rfl (zero_mul 1)
  { toFun := fun z => θ.symm (J (θ z))
    contMDiff := hJ
    involutive := fun z => (congrArg (fun w => θ.symm (J w)) (θ.apply_symm_apply (J (θ z)))).trans
      ((congrArg θ.symm (J.involutive (θ z))).trans (θ.symm_apply_apply z))
    lo := J.lo + c
    hi := J.hi + c
    eq_lo := fun x t ht => by
      have h1 : J (θ (x, t)) = (A (g.symm x), t + -c) := J.eq_lo _ _ (by linarith)
      rw [h1]
      refine Prod.ext ?_ (neg_add_cancel_right t c)
      exact (hA.apply_eq _).trans (congrArg A' (g.apply_symm_apply x))
    eq_hi := fun x t ht => by
      have h1 : J (θ (x, t)) = (B (g.symm x), t + -c) := J.eq_hi _ _ (by linarith)
      rw [h1]
      refine Prod.ext ?_ (neg_add_cancel_right t c)
      exact (hB.apply_eq _).trans (congrArg B' (g.apply_symm_apply x))
    orientation_eq := FixedOrientation.ext fun x _ b => by
      rw [← hA.symm.preserves.positive_iff rfl (g.symm.isLocalDiffeomorph x), J.orientation_eq,
        ← hB.symm.preserves.positive_iff rfl (g.symm.isLocalDiffeomorph x)]
    fo := J.fo.comap θ.isLocalDiffeomorph (hJ.mdifferentiable (by simp))
      (J.contMDiff.mdifferentiable (by simp)) fun z => θ.apply_symm_apply _
    pos_lo := fun x t ht b hb => by
      have h1 := J.pos_lo (g.symm x) (t + -c) (by linarith) _ (hA.symm.preserves_fixed x b hb)
      refine ⟨?_, (hpos x t b) ▸ h1⟩
      exact (congrArg θ.symm (J.fo.apply_eq_of_positive h1)).trans (θ.symm_apply_apply (x, t))
    pos_hi := fun x t ht b hb => by
      have h1 := J.pos_hi (g.symm x) (t + -c) (by linarith) _ (hB.symm.preserves_fixed x b hb)
      refine ⟨?_, (hpos x t b) ▸ h1⟩
      exact (congrArg θ.symm (J.fo.apply_eq_of_positive h1)).trans (θ.symm_apply_apply (x, t)) }

/-- **Reversal of a cylinder.** -/
def symm (J : Cylinder A B) : Cylinder B A :=
  have hθ : ContMDiff (modelQ n) (modelQ n) ∞ (Prod.map (id : USph n → USph n) fun t : ℝ => -t) :=
    contMDiff_id.prodMap contDiff_neg.contMDiff
  let θ : (USph n × ℝ) ≃ₘ^∞⟮modelQ n, modelQ n⟯ (USph n × ℝ) :=
    { toFun := Prod.map id fun t : ℝ => -t
      invFun := Prod.map id fun t : ℝ => -t
      left_inv := fun z => Prod.ext rfl (neg_neg _)
      right_inv := fun z => Prod.ext rfl (neg_neg _)
      contMDiff_toFun := hθ
      contMDiff_invFun := hθ }
  have hJ : ContMDiff (modelQ n) (modelQ n) ∞ fun z => θ.symm (J (θ z)) :=
    θ.symm.contMDiff.comp (J.contMDiff.comp θ.contMDiff)
  have hpos : ∀ (x : USph n) (t : ℝ) (b : Fin k → Euc n),
      (fun i => (mfderiv (modelQ n) (modelQ n) θ (x, t) (flipFrame (consFrame (0, 1) b) i) :
        Euc n × ℝ)) = consFrame (0, 1) b := fun x t b => by
    funext i
    refine (mfderiv_prodMap_line mdifferentiableAt_id (hasDerivAt_neg t) _).trans ?_
    rw [mfderiv_id]
    refine (congrArg (fun v : Euc n × ℝ => (v.1, v.2 * -1))
      (congrFun (flipFrame_consFrame (0 : Euc n) 1 b) i)).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext neg_zero (neg_mul_neg 1 1 |>.trans (one_mul 1))
    · exact Prod.ext rfl (zero_mul _)
  { toFun := fun z => θ.symm (J (θ z))
    contMDiff := hJ
    involutive := fun z => (congrArg (fun w => θ.symm (J w)) (θ.apply_symm_apply (J (θ z)))).trans
      ((congrArg θ.symm (J.involutive (θ z))).trans (θ.symm_apply_apply z))
    lo := -J.hi
    hi := -J.lo
    eq_lo := fun x t ht => by
      have h1 : J (θ (x, t)) = (B x, -t) := J.eq_hi _ _ (by linarith)
      rw [h1]
      exact Prod.ext rfl (neg_neg t)
    eq_hi := fun x t ht => by
      have h1 : J (θ (x, t)) = (A x, -t) := J.eq_lo _ _ (by linarith)
      rw [h1]
      exact Prod.ext rfl (neg_neg t)
    orientation_eq := J.orientation_eq.symm
    fo := (J.fo.comap θ.isLocalDiffeomorph (hJ.mdifferentiable (by simp))
      (J.contMDiff.mdifferentiable (by simp)) fun z => θ.apply_symm_apply _).reverse
    pos_lo := fun x t ht b hb => by
      have h1 := J.pos_hi x (-t) (by linarith) b hb
      refine ⟨?_, (hpos x t b).symm ▸ h1⟩
      exact (congrArg θ.symm (J.fo.apply_eq_of_positive h1)).trans (θ.symm_apply_apply (x, t))
    pos_hi := fun x t ht b hb => by
      have h1 := J.pos_lo x (-t) (by linarith) b hb
      refine ⟨?_, (hpos x t b).symm ▸ h1⟩
      exact (congrArg θ.symm (J.fo.apply_eq_of_positive h1)).trans (θ.symm_apply_apply (x, t)) }

/-- **Stacking of cylinders.** -/
def stack (J₁ : Cylinder A B) (J₂ : Cylinder B C) (h : J₁.hi < J₂.lo) : Cylinder A C :=
  let m := (J₁.hi + J₂.lo) / 2
  have hm₁ : J₁.hi < m := by simp only [m]; linarith
  have hm₂ : m < J₂.lo := by simp only [m]; linarith
  let J : USph n × ℝ → USph n × ℝ := fun z => if z.2 ≤ m then J₁ z else J₂ z
  have h₁ : ∀ z : USph n × ℝ, z.2 < J₂.lo → J z = J₁ z := fun z hz => by
    by_cases hz' : z.2 ≤ m
    · exact ite_eq_left hz'
    · rw [show J z = J₂ z from ite_eq_right hz']
      exact (J₂.eq_lo z.1 z.2 hz.le).trans (J₁.eq_hi z.1 z.2 (by linarith)).symm
  have h₂ : ∀ z : USph n × ℝ, J₁.hi < z.2 → J z = J₂ z := fun z hz => by
    by_cases hz' : z.2 ≤ m
    · rw [show J z = J₁ z from ite_eq_left hz']
      exact (J₁.eq_hi z.1 z.2 hz.le).trans (J₂.eq_lo z.1 z.2 (by linarith)).symm
    · exact ite_eq_right hz'
  have he₁ : ∀ z : USph n × ℝ, z.2 < J₂.lo → J₁ =ᶠ[𝓝 z] J := fun z hz => by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz] with y hy
      using (h₁ y hy).symm
  have he₂ : ∀ z : USph n × ℝ, J₁.hi < z.2 → J₂ =ᶠ[𝓝 z] J := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with y hy
      using (h₂ y hy).symm
  have hcase : ∀ z : USph n × ℝ, z.2 < J₂.lo ∨ J₁.hi < z.2 := fun z =>
    (lt_or_ge z.2 J₂.lo).imp_right h.trans_le
  -- The positive frames of the two orientations agree in the middle.
  have hmid : ∀ z : USph n × ℝ, J₁.hi < z.2 → z.2 < J₂.lo → B z.1 = z.1 → ∀ b,
      J₁.fo.Positive z b ↔ J₂.fo.Positive z b := fun z hz hz' hB b =>
    (J₁.pos_hi_iff (x := z.1) hB hz b).trans (J₂.pos_lo_iff (x := z.1) hB hz' b).symm
  let P : ∀ z : USph n × ℝ, (Fin (k + 1) → TangentSpace (modelQ n) z) → Prop := fun z b =>
    if z.2 ≤ m then J₁.fo.Positive z b else J₂.fo.Positive z b
  have hfix : ∀ z : USph n × ℝ, J₁.hi < z.2 → z.2 < J₂.lo → J z = z → B z.1 = z.1 :=
    fun z hz hz' hJ => congrArg Prod.fst
      ((J₁.eq_hi z.1 z.2 hz.le).symm.trans ((h₁ z hz').symm.trans hJ))
  have hP₁ : ∀ z : USph n × ℝ, z.2 < J₂.lo → J z = z → ∀ b, J₁.fo.Positive z b ↔ P z b :=
    fun z hz hJ b => by
      by_cases hz' : z.2 ≤ m
      · exact iff_of_eq (ite_eq_left hz').symm
      · exact (hmid z (by linarith) hz (hfix z (by linarith) hz hJ) b).trans
          (iff_of_eq (ite_eq_right hz').symm)
  have hP₂ : ∀ z : USph n × ℝ, J₁.hi < z.2 → J z = z → ∀ b, J₂.fo.Positive z b ↔ P z b :=
    fun z hz hJ b => by
      by_cases hz' : z.2 ≤ m
      · exact (hmid z hz (by linarith) (hfix z hz (by linarith) hJ) b).symm.trans
          (iff_of_eq (ite_eq_left hz').symm)
      · exact iff_of_eq (ite_eq_right hz').symm
  { toFun := J
    contMDiff := fun z => (hcase z).elim
      (fun hz => (J₁.contMDiff z).congr_of_eventuallyEq (he₁ z hz).symm)
      fun hz => (J₂.contMDiff z).congr_of_eventuallyEq (he₂ z hz).symm
    involutive := fun z => by
      by_cases hz : z.2 < J₂.lo
      · rw [h₁ z hz, h₁, J₁.involutive]
        by_contra h'
        have h1 := J₁.eq_hi (J₁ z).1 (J₁ z).2 (by linarith [not_lt.1 h'])
        have h2 := congrArg Prod.snd ((J₁.involutive z).symm.trans h1)
        exact h' (h2 ▸ hz)
      · have hz' : J₁.hi < z.2 := h.trans_le (not_lt.1 hz)
        rw [h₂ z hz', h₂, J₂.involutive]
        by_contra h'
        have h1 := J₂.eq_lo (J₂ z).1 (J₂ z).2 (by linarith [not_lt.1 h'])
        have h2 := congrArg Prod.snd ((J₂.involutive z).symm.trans h1)
        exact h' (h2 ▸ hz')
    lo := min J₁.lo J₁.hi
    hi := max J₂.lo J₂.hi
    eq_lo := fun x t ht => (h₁ (x, t) ((ht.trans (min_le_right _ _)).trans_lt h)).trans
      (J₁.eq_lo x t (ht.trans (min_le_left _ _)))
    eq_hi := fun x t ht => (h₂ (x, t) (h.trans_le ((le_max_left _ _).trans ht))).trans
      (J₂.eq_hi x t ((le_max_right _ _).trans ht))
    orientation_eq := J₁.orientation_eq.trans J₂.orientation_eq
    fo :=
      { Positive := P
        apply_eq_of_positive := fun {z b} hb => by
          by_cases hz : z.2 ≤ m
          · rw [h₁ z (by linarith)]
            exact J₁.fo.apply_eq_of_positive ((iff_of_eq (ite_eq_left hz)).1 hb)
          · rw [h₂ z (by linarith)]
            exact J₂.fo.apply_eq_of_positive ((iff_of_eq (ite_eq_right hz)).1 hb)
        orientsNear := fun z hJz => (hcase z).elim
          (fun hz => (J₁.fo.orientsNear z ((h₁ z hz).symm.trans hJz)).congr (he₁ z hz) (by
            filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz]
              with y hy hJ b using hP₁ y hy hJ b))
          fun hz => (J₂.fo.orientsNear z ((h₂ z hz).symm.trans hJz)).congr (he₂ z hz) (by
            filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz]
              with y hy hJ b using hP₂ y hy hJ b) }
    pos_lo := fun x t ht b hb => by
      have ht' := lt_min_iff.1 ht
      have h1 := J₁.pos_lo x t ht'.1 b hb
      have hz : t < J₂.lo := ht'.2.trans h
      exact (hP₁ (x, t) hz ((h₁ (x, t) hz).trans (J₁.fo.apply_eq_of_positive h1)) _).1 h1
    pos_hi := fun x t ht b hb => by
      have ht' := max_lt_iff.1 ht
      have h1 := J₂.pos_hi x t ht'.2 b hb
      have hz : J₁.hi < t := h.trans ht'.1
      exact (hP₂ (x, t) hz ((h₂ (x, t) hz).trans (J₂.fo.apply_eq_of_positive h1)) _).1 h1 }

end Cylinder

/-- **The relation given by cylinders** with product ends, up to `≈` at the ends. -/
def CylEquivalent (A B : SphereInvolution n k) : Prop :=
  ∃ A' B', A.Equivalent A' ∧ B.Equivalent B' ∧ Nonempty (Cylinder A' B')

theorem Equivalent.cylEquivalent (h : A.Equivalent B) : A.CylEquivalent B :=
  ⟨B, B, h, .refl B, ⟨.refl B⟩⟩

theorem CylEquivalent.symm (h : A.CylEquivalent B) : B.CylEquivalent A :=
  let ⟨A', B', hA, hB, ⟨J⟩⟩ := h
  ⟨B', A', hB, hA, ⟨J.symm⟩⟩

theorem CylEquivalent.trans (h : A.CylEquivalent B) (h' : B.CylEquivalent C) :
    A.CylEquivalent C := by
  obtain ⟨A₁, B₁, hA, hB, ⟨J₁⟩⟩ := h
  obtain ⟨B₂, C₂, hB', hC, ⟨J₂⟩⟩ := h'
  obtain ⟨g, hg⟩ := hB'.symm.trans hB
  have hC' := C₂.isEquivalence_conj g
  exact ⟨A₁, _, hA, hC.trans ⟨g, hC'⟩, ⟨J₁.stack (J₂.transport hg hC' (J₁.hi - J₂.lo + 1)) (by
    change J₁.hi < J₂.lo + (J₁.hi - J₂.lo + 1)
    linarith)⟩⟩

end SphereInvolution

end TopComb
