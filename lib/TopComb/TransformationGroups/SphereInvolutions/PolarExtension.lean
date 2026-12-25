module

public import TopComb.TransformationGroups.SphereInvolutions.AcyclicFixedSets
public import TopComb.TransformationGroups.SphereInvolutions.Slab
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Involutions of `Sⁿ × ℝ` as involutions of `ℝⁿ⁺¹`

Polar coordinates `(x, t) ↦ exp(t) x` identify `Sⁿ × ℝ` with `ℝⁿ⁺¹ ∖ {0}`. A smooth involution of
`Sⁿ × ℝ` that is given by a linear involution near the lower end extends to `ℝⁿ⁺¹`.

* `TopComb.expPolar`: polar coordinates;
* `TopComb.polarExt`: the involution of `ℝⁿ⁺¹`;
* `TopComb.nonempty_fixedOrientation_polar`: the fixed set of the involution of `Sⁿ × ℝ` is
  orientable, and it has the same dimension at both ends.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

variable {n k m : ℕ}

/-- **Polar coordinates** `(x, t) ↦ exp(t) x`. -/
def expPolar (n : ℕ) (z : USph n × ℝ) : Euc (n + 1) := Real.exp z.2 • (z.1 : Euc (n + 1))

theorem norm_expPolar (z : USph n × ℝ) : ‖expPolar n z‖ = Real.exp z.2 := by
  rw [expPolar, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mem_sphere_zero_iff_norm.1 z.1.2, mul_one]

theorem expPolar_ne_zero (z : USph n × ℝ) : expPolar n z ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_expPolar z).trans_ne (Real.exp_pos _).ne')

theorem expPolar_sphNormalize {y : Euc (n + 1)} (hy : y ≠ 0) :
    expPolar n (sphNormalize n y, Real.log ‖y‖) = y := by
  rw [expPolar, Real.exp_log (norm_pos_iff.2 hy)]
  exact norm_smul_sphNormalize hy

theorem sphNormalize_expPolar (z : USph n × ℝ) :
    (sphNormalize n (expPolar n z), Real.log ‖expPolar n z‖) = z :=
  Prod.ext (sphNormalize_smul (Real.exp_pos _) _) (by rw [norm_expPolar, Real.log_exp])

theorem contMDiff_expPolar : ContMDiff (modelQ n) (𝓡 (n + 1)) ∞ (expPolar n) :=
  (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)

theorem injective_expPolar : Function.Injective (expPolar n) :=
  Function.LeftInverse.injective (g := fun y =>
    (sphNormalize n y, Real.log ‖y‖)) sphNormalize_expPolar

theorem isLocalDiffeomorph_expPolar : IsLocalDiffeomorph (modelQ n) (𝓡 (n + 1)) ∞ (expPolar n) :=
    fun z =>
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ :=
    { toFun := expPolar n
      invFun := fun y => (sphNormalize n y, Real.log ‖y‖)
      source := univ
      target := {0}ᶜ
      map_source' := fun z _ => expPolar_ne_zero z
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => sphNormalize_expPolar z
      right_inv' := fun _ hy => expPolar_sphNormalize hy
      open_source := isOpen_univ
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := contMDiff_expPolar.contMDiffOn
      contMDiffOn_invFun := fun _ hy => ((contMDiffAt_sphNormalize hy).prodMk
        ((contDiffAt_id.norm ℝ hy).log (norm_ne_zero_iff.2 hy)).contMDiffAt).contMDiffWithinAt })
    (mem_univ z) fun _ _ => rfl

/-- The linear involution of `Sⁿ` that fixes the first `m` coordinates. -/
abbrev linS (n m : ℕ) : USph n → USph n := isometrySph (linInvolution (n + 1) m)

theorem expPolar_linS (x : USph n) (t : ℝ) :
    expPolar n (linS n m x, t) = linInvolution (n + 1) m (expPolar n (x, t)) :=
  (map_smul (linInvolution (n + 1) m) (Real.exp t) (x : Euc (n + 1))).symm

/-- **The extension to `ℝⁿ⁺¹`** of an involution of `Sⁿ × ℝ` that is linear near the lower end. -/
def polarExt (m : ℕ) (K : USph n × ℝ → USph n × ℝ) : Euc (n + 1) → Euc (n + 1) :=
  graft (expPolar n) (expPolar n ∘ K) (linInvolution (n + 1) m)

theorem mem_polar_image {a : ℝ} {y : Euc (n + 1)} :
    y ∈ expPolar n '' (univ ×ˢ Ici a) ↔ Real.exp a ≤ ‖y‖ := by
  refine ⟨?_, fun h => ⟨_, ⟨mem_univ _, ?_⟩, expPolar_sphNormalize (norm_pos_iff.1
    ((Real.exp_pos a).trans_le h))⟩⟩
  · rintro ⟨z, ⟨-, hz⟩, rfl⟩
    rw [norm_expPolar]
    exact Real.exp_le_exp.2 hz
  · exact (Real.le_log_iff_exp_le ((Real.exp_pos a).trans_le h)).2 h

theorem isClosed_polar_image {a : ℝ} : IsClosed (expPolar n '' (univ ×ˢ Ici a)) := by
  rw [show expPolar n '' (univ ×ˢ Ici a) = {y | Real.exp a ≤ ‖y‖} from ext fun _ => mem_polar_image]
  exact isClosed_le continuous_const continuous_norm

section Extension

variable {K : USph n × ℝ → USph n × ℝ} {a : ℝ} (hK : ∀ x, ∀ t ≤ a, K (x, t) = (linS n m x, t))

theorem polarExt_polar (z : USph n × ℝ) : polarExt m K (expPolar n z) = expPolar n (K z) :=
  graft_apply injective_expPolar z

include hK

theorem comp_polar : ∀ z ∉ (univ : Set (USph n)) ×ˢ Ici a,
    (expPolar n ∘ K) z = linInvolution (n + 1) m (expPolar n z) := fun ⟨x, t⟩ hz => by
  have ht : t ≤ a := le_of_lt (not_le.1 fun h => hz ⟨mem_univ _, h⟩)
  rw [Function.comp_apply, hK x t ht, expPolar_linS]

theorem polarExt_of_lt {y : Euc (n + 1)} (hy : ‖y‖ < Real.exp a) :
    polarExt m K y = linInvolution (n + 1) m y :=
  graft_of_notMem_image injective_expPolar (comp_polar hK) fun h => (mem_polar_image.1 h).not_gt hy

theorem contMDiff_polarExt (hs : ContMDiff (modelQ n) (modelQ n) ∞ K) :
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (polarExt m K) :=
  contMDiff_graft injective_expPolar isLocalDiffeomorph_expPolar (comp_polar hK)
    isClosed_polar_image (contMDiff_expPolar.comp hs)
    fun _ _ => (linInvolution (n + 1) m).contDiff.contMDiff.contMDiffAt

theorem involutive_polarExt (hi : Function.Involutive K) : Function.Involutive (polarExt m K) :=
  graft_involutive injective_expPolar hi linInvolution_linInvolution (comp_polar hK) fun y hy h =>
    hy (mem_polar_image.2 ((mem_polar_image.1 h).trans_eq ((linInvolution (n + 1) m).norm_map y)))

/-- **The fixed set of an involution of `Sⁿ × ℝ`** that is linear at the lower end is orientable if
it has a point with a frame; the length of the frame is the dimension of the fixed set of the linear
involution. -/
theorem nonempty_fixedOrientation_polar [NeZero k] (hm : m ≤ n + 1)
    (hs : ContMDiff (modelQ n) (modelQ n) ∞ K) (hi : Function.Involutive K) {z : USph n × ℝ}
    (hz : K z = z) {b : Fin k → TangentSpace (modelQ n) z} (hb : IsFixedFrame (modelQ n) K z b) :
    k = m ∧ Nonempty (FixedOrientation (modelQ n) K k) := by
  have hS := contMDiff_polarExt hK hs
  have hSi := involutive_polarExt hK hi
  have hSd := hS.mdifferentiable (by simp)
  have hKd := hs.mdifferentiable (by simp)
  have hc : ∀ z, expPolar n (K z) = polarExt m K (expPolar n z) := fun z => (polarExt_polar z).symm
  have h1 : polarExt m K (expPolar n z) = expPolar n z := by rw [polarExt_polar, hz]
  have h2 := (isFixedFrame_map_iff (isLocalDiffeomorph_expPolar z) (hKd z) (hSd _) hz
    (.of_forall hc)).2 hb
  obtain ⟨O⟩ := nonempty_fixedOrientation_euclidean hSi hS h1 h2
  refine ⟨?_, ⟨O.comap isLocalDiffeomorph_expPolar hKd hSd hc⟩⟩
  -- The dimension at the origin.
  have h3 : polarExt m K =ᶠ[𝓝 0] linInvolution (n + 1) m := by
    filter_upwards [ball_mem_nhds (0 : Euc (n + 1)) (Real.exp_pos a)] with y hy
      using polarExt_of_lt hK (mem_ball_zero_iff.1 hy)
  have h0 : polarExt m K 0 = 0 := h3.eq_of_nhds.trans (map_zero _)
  obtain ⟨c, hc1, hc2⟩ := exists_isFixedFrame_of_isPreconnected hSi hS
    (isPreconnected_fixed_euclidean hSi hS.continuous) h1 h2 h0
  have h4 := isFixedFrame_stdFrame (n := n + 1) hm 0
  refine IsFixedFrame.card_eq (I := 𝓡 (n + 1)) (T := linInvolution (n + 1) m) (x := 0) (b := c)
    ⟨hc1, fun v => ?_⟩ h4
  rw [hc2, h3.mfderiv_eq]
  exact Iff.rfl

end Extension

/-! ### Cylinders from orientable fixed sets -/

namespace SphereInvolution

variable {A B : SphereInvolution n k}

/-- **Orientations at a product end.** Let `K` be `A × id` on the image of the increasing map `g`.
If the direction of the line and a positive frame of `A` form a positive frame for `O` at one point,
the same holds at all points. -/
theorem positive_of_product (hk0 : k ≠ 0) (hk : k < n) {K : USph n × ℝ → USph n × ℝ}
    (hs : ContMDiff (modelQ n) (modelQ n) ∞ K) (O : FixedOrientation (modelQ n) K (k + 1))
    {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, HasDerivAt g (g' t) t) (hpos : ∀ t, 0 < g' t)
    (hgK : ∀ x t, K (x, g t) = (A x, g t)) {x₀ : USph n} {t₀ : ℝ} {b₀ : Fin k → Euc n}
    (hb₀ : A.fixedOrientation.Positive x₀ b₀) (h₀ : O.Positive (x₀, g t₀) (consFrame (0, 1) b₀))
    {x : USph n} (t : ℝ) {b : Fin k → Euc n} (hb : A.fixedOrientation.Positive x b) :
    O.Positive (x, g t) (consFrame (0, 1) b) := by
  have hι : IsLocalDiffeomorph (modelQ n) (modelQ n) ∞ (Prod.map id g : USph n × ℝ → USph n × ℝ) :=
    (Diffeomorph.refl (𝓡 n) (USph n) ∞).isLocalDiffeomorph.prodMap fun t =>
      TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hg.contMDiff.contMDiffOn isOpen_univ
        (mem_univ t) (BoundarylessManifold.isInteriorPoint' t) (by simp) (by
          rw [mfderiv_eq_fderiv, (hg' t).hasFDerivAt.fderiv]
          exact fun u v h => mul_right_cancel₀ (M₀ := ℝ) (hpos t).ne' h) (by simp)
  have key : ∀ (x : USph n) (t : ℝ) (b : Fin k → Euc n), SameSide (E := Euc n × ℝ)
      (fun i => (mfderiv (modelQ n) (modelQ n) (Prod.map id g) (x, t) (consFrame (0, 1) b i) :
        Euc n × ℝ)) (consFrame (0, 1) b) := fun x t b => by
    have h1 : (fun i => (mfderiv (modelQ n) (modelQ n) (Prod.map id g) (x, t)
        (consFrame (0, 1) b i) : Euc n × ℝ)) = consFrame (0, g' t) b := by
      funext i
      refine (mfderiv_prodMap_line mdifferentiableAt_id (hg' t) _).trans ?_
      rw [mfderiv_id]
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Prod.ext rfl (one_mul _)
      · exact Prod.ext rfl (zero_mul _)
    rw [h1]
    refine (sameSide_consFrame_iff (hpos t) one_pos ?_).2 (.refl b)
    rw [smul_zero, sub_zero]
    exact Submodule.zero_mem _
  have h1 := FixedOrientation.preserves_of_isPreconnected (ψ := Prod.map id g)
    (o' := A.fixedOrientation.prodLine A.mdifferentiable) (o := O) hι
    ((A.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp)) (hs.mdifferentiable (by simp))
    (fun z => (hgK z.1 z.2).symm) (by
      convert (A.isPreconnected_fixed hk0 hk).prod (isPreconnected_univ (α := ℝ)) using 1
      ext z
      exact ⟨fun h => ⟨congrArg Prod.fst h, mem_univ _⟩, fun h => Prod.ext h.1 rfl⟩)
    (x := (x₀, t₀)) ⟨b₀, hb₀, .refl _⟩ ((h₀.iff_sameSide _).2 (key x₀ t₀ b₀))
  have h2 := h1 (x, t) _ ⟨b, hb, .refl _⟩
  exact (h2.iff_sameSide _).2 (key x t b).symm

/-- Frames of the fixed set at a product end. -/
theorem isFixedFrame_of_product {K : USph n × ℝ → USph n × ℝ} {x : USph n} {t : ℝ}
    {c : Fin k → Euc n} (hc : A.fixedOrientation.Positive x c)
    (h : ∀ᶠ s in 𝓝 t, ∀ x, K (x, s) = (A x, s)) :
    K (x, t) = (x, t) ∧ IsFixedFrame (modelQ n) K (x, t) (consFrame (0, 1) c) := by
  have h1 : K =ᶠ[𝓝 (x, t)] Prod.map A id := by
    filter_upwards [continuous_snd.continuousAt.eventually h] with z hz using hz z.1
  have h2 : (A.fixedOrientation.prodLine A.mdifferentiable).Positive (x, t)
    (consFrame (0, 1) c) := ⟨c, hc, .refl _⟩
  refine ⟨h1.eq_of_nhds.trans (FixedOrientation.apply_eq_of_positive _ h2),
    h2.isFixedFrame.1, fun v => ?_⟩
  rw [h2.isFixedFrame.2, h1.mfderiv_eq]
  exact Iff.rfl

/-- The object with the opposite orientation of the fixed set. -/
def flipFixed [NeZero k] (A : SphereInvolution n k) : SphereInvolution n k :=
  { A with fixedOrientation := A.fixedOrientation.reverse }

/-- **Involutions of `Sⁿ × ℝ` with product ends and orientable fixed set.** They define a cylinder
if the orientation of the fixed set of one end is suitably chosen. -/
theorem exists_cylinder [NeZero k] (hk : k < n) {K : USph n × ℝ → USph n × ℝ}
    (hs : ContMDiff (modelQ n) (modelQ n) ∞ K) (hi : Function.Involutive K)
    (hO : Nonempty (FixedOrientation (modelQ n) K (k + 1))) {a b : ℝ}
    (hlo : ∀ x, ∀ t ≤ a, K (x, t) = (A x, t)) (hhi : ∀ x t, b ≤ t → K (x, t) = (B x, t))
    (hAB : A.orientation = B.orientation) :
    Nonempty (Cylinder A B) ∨ Nonempty (Cylinder A.flipFixed B) := by
  have hk0 : k ≠ 0 := NeZero.ne k
  -- Both ends are images of increasing maps.
  have hg₁ : ∀ t, HasDerivAt (fun t => a - Real.exp (-t)) (Real.exp (-t)) t := fun t => by
    simpa using ((hasDerivAt_neg t).exp).const_sub a
  have hg₂ : ∀ t, HasDerivAt (fun t => b + Real.exp t) (Real.exp t) t := fun t =>
    (Real.hasDerivAt_exp t).const_add b
  obtain ⟨x₀, hx₀⟩ := A.exists_apply_eq
  obtain ⟨c₀, hc₀⟩ := A.fixedOrientation.exists_positive hx₀
  obtain ⟨x₁, hx₁⟩ := B.exists_apply_eq
  obtain ⟨c₁, hc₁⟩ := B.fixedOrientation.exists_positive hx₁
  have h₀ := isFixedFrame_of_product (t := a - Real.exp (-0)) hc₀ (by
    filter_upwards [gt_mem_nhds (sub_lt_self a (Real.exp_pos (-0)))] with s hs x
      using hlo x s (le_of_lt hs))
  have h₁ := isFixedFrame_of_product (t := b + Real.exp 0) hc₁ (by
    filter_upwards [lt_mem_nhds (lt_add_of_pos_right b (Real.exp_pos 0))] with s hs x
      using hhi x s (le_of_lt hs))
  -- The orientation that is the given one at the upper end.
  obtain ⟨O, hO⟩ : ∃ O : FixedOrientation (modelQ n) K (k + 1),
      O.Positive (x₁, b + Real.exp 0) (consFrame (0, 1) c₁) := by
    obtain ⟨O⟩ := hO
    by_cases h : O.Positive (x₁, b + Real.exp 0) (consFrame (0, 1) c₁)
    · exact ⟨O, h⟩
    · exact ⟨O.reverse, (O.positive_flipFrame_iff h₁.1 h₁.2).2 h⟩
  have key : ∀ {A : SphereInvolution n k}, (∀ x, ∀ t ≤ a, K (x, t) = (A x, t)) →
      A.orientation = B.orientation → ∀ {c : Fin k → Euc n}, A.fixedOrientation.Positive x₀ c →
      O.Positive (x₀, a - Real.exp (-0)) (consFrame (0, 1) c) → Nonempty (Cylinder A B) :=
    fun {A} hlo hAB c hc h => ⟨{
      toFun := K
      contMDiff := hs
      involutive := hi
      lo := a
      hi := b
      eq_lo := hlo
      eq_hi := hhi
      orientation_eq := hAB
      fo := O
      pos_lo := fun x t ht c hc' => by
        have h1 := positive_of_product hk0 hk hs O (contDiff_const.sub contDiff_neg.exp) hg₁
          (fun _ => Real.exp_pos _) (fun x t => hlo x _ (sub_le_self a (Real.exp_pos _).le)) hc h
          (-Real.log (a - t)) hc'
        rwa [neg_neg, Real.exp_log (sub_pos.2 ht), sub_sub_cancel] at h1
      pos_hi := fun x t ht c hc' => by
        have h1 := positive_of_product hk0 hk hs O (contDiff_const.add Real.contDiff_exp) hg₂
          Real.exp_pos (fun x t => hhi x _ (le_add_of_nonneg_right (Real.exp_pos _).le)) hc₁ hO
          (Real.log (t - b)) hc'
        rwa [Real.exp_log (sub_pos.2 ht), add_sub_cancel] at h1 }⟩
  by_cases h : O.Positive (x₀, a - Real.exp (-0)) (consFrame (0, 1) c₀)
  · exact Or.inl (key hlo hAB hc₀ h)
  · have h1 : A.flipFixed.fixedOrientation.Positive x₀ (flipFrame c₀) :=
      (congrArg (A.fixedOrientation.Positive x₀) (flipFrame_flipFrame c₀)).mpr hc₀
    refine Or.inr (key hlo hAB h1 ?_)
    have h2 := (O.positive_flipFrame_iff h₀.1 h₀.2).2 h
    have hl := hc₀.isFixedFrame.1
    have hc : ∀ i, c₀ i ∈ Submodule.span ℝ (range (flipFrame c₀)) := fun i => by
      rw [span_flipFrame]
      exact Submodule.subset_span (mem_range_self i)
    have h3 : ¬SameSide (E := Euc n) c₀ (flipFrame c₀) := fun h =>
      (sameSide_flipFrame_iff hl hl fun i => Submodule.subset_span (mem_range_self i)).1 h.symm
        (.refl c₀)
    have h4 : (0 : Euc n) - ((1 : ℝ) / 1) • (0 : Euc n) ∈
        Submodule.span ℝ (range (flipFrame c₀)) := by
      rw [smul_zero, sub_zero]
      exact Submodule.zero_mem _
    refine (h2.iff_sameSide _).2 (SameSide.symm ((sameSide_flipFrame_iff (E := Euc n × ℝ)
      (linearIndependent_consFrame one_ne_zero hl)
      (linearIndependent_consFrame one_ne_zero (linearIndependent_flipFrame hl)) ?_).2
      fun h => h3 ((sameSide_consFrame_iff one_pos one_pos h4).1 h)))
    refine Fin.cases (Submodule.subset_span ⟨0, rfl⟩) fun i => ?_
    refine (mem_span_consFrame (E := Euc n) one_ne_zero).2 ?_
    have h5 : (consFrame ((0 : Euc n), (1 : ℝ)) (c₀ : Fin k → Euc n) i.succ).1 -
        ((0 : ℝ) / 1) • (0 : Euc n) = c₀ i := by rw [smul_zero, sub_zero]; rfl
    exact h5 ▸ hc i

end SphereInvolution

end TopComb
