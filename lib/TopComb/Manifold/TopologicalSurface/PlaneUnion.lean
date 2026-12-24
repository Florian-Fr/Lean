module

public import TopComb.Manifold.TopologicalSurface.PlaneArcs
public import TauCeti.Topology.Homeomorph.ClosedBall
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Unions of open plane sets

* `TopComb.Surface.exists_homeomorph_eqOn_closedBall`: an embedding of a closed disc in the plane
  extends to a homeomorphism of the plane (by the Schoenflies theorem).
* `TopComb.Surface.exists_extend_plane`: an open embedding of the plane in `M` can be changed off a
  given disc so that its image contains a given compact set, if every compact subset of `M` lies in
  an open set homeomorphic to the plane.
* `TopComb.Surface.nonempty_homeomorph_complex_of_forall_isCompact`: a `σ`-compact Hausdorff space
  every compact subset of which lies in an open set homeomorphic to the plane is homeomorphic to
  the plane.
-/

@[expose] public section

open Set Topology Function Filter

noncomputable section

namespace TopComb.Surface

/-- An embedding of the closed unit disc in the plane that is the identity on the unit circle maps
the closed unit disc onto itself. -/
theorem image_closedBall_of_eqOn_sphere {G : ℂ → ℂ} (hG : ContinuousOn G (Metric.closedBall 0 1))
    (hi : InjOn G (Metric.closedBall 0 1)) (h1 : ∀ z, ‖z‖ = 1 → G z = z) :
    G '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.ball_subset_closedBall
  have ho : ∀ U ⊆ Metric.ball (0 : ℂ) 1, IsOpen U → IsOpen (G '' U) := fun U hU hUo =>
    hUo.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (hG.mono (hU.trans hsub))
      (hi.mono (hU.trans hsub)) rfl
  -- a point of the open disc is sent to a point of norm less than one
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z ∈ Metric.ball (0 : ℂ) 1 := by
    obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hG.norm
    have hmax' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖G z‖ ≤ ‖G m‖ := fun z hz => hmax hz
    have hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ < ‖G m‖ := by
      intro z hz
      by_contra hle
      push Not at hle
      have hn := (ho _ subset_rfl Metric.isOpen_ball).mem_nhds ⟨z, hz, rfl⟩
      have hc : Tendsto (fun t : ℝ => (t : ℂ) * G z) (𝓝[>] 1) (𝓝 (G z)) := by
        have : Tendsto (fun t : ℝ => (t : ℂ) * G z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * G z)) :=
          (Complex.continuous_ofReal.mul continuous_const).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨y, hy, hyt⟩, ht⟩ := ((hc.eventually hn).and self_mem_nhdsWithin).exists
      have ht : 1 < t := ht
      have h2 := hmax' y (hsub hy)
      rw [hyt, norm_mul, Complex.norm_of_nonneg (by linarith)] at h2
      have h3 : ‖G z‖ = 0 := by nlinarith [norm_nonneg (G z)]
      have h4 : ‖G m‖ = 0 := le_antisymm (hle.trans h3.le) (norm_nonneg _)
      have h5 := hmax' 1 (by simp)
      rw [h1 1 (by simp), h4] at h5
      norm_num at h5
    have hm1 : ‖m‖ = 1 := by
      by_contra hne
      exact lt_irrefl _ (hlt m (mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm)
        hne)))
    intro z hz
    have := hlt z hz
    rwa [h1 m hm1, hm1, ← mem_ball_zero_iff] at this
  have hcl : MapsTo G (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
    · rwa [h1 z h]
    · exact hsub (hball z (mem_ball_zero_iff.2 h))
  have hK : IsClosed (G '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hG).isClosed
  refine Subset.antisymm (image_subset_iff.2 hcl) fun z hz => ?_
  rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
  · exact ⟨z, hz, h1 z h⟩
  · have h0 : Metric.ball (0 : ℂ) 1 ⊆ G '' Metric.ball 0 1 := by
      refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
        (ho _ subset_rfl Metric.isOpen_ball) ⟨G 0, hball 0 (by simp), 0, by simp, rfl⟩ ?_
      rintro w ⟨hw, hw1⟩
      obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono hsub) hK hw
      refine ⟨y, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun h => ?_),
        rfl⟩
      rw [h1 y h, mem_ball_zero_iff, h] at hw1
      exact lt_irrefl _ hw1
    obtain ⟨y, hy, hyz⟩ := h0 (mem_ball_zero_iff.2 h)
    exact ⟨y, hsub hy, hyz⟩

/-- **Discs in the plane are standard.** An embedding of the closed disc of radius `r` in the plane
extends to a homeomorphism of the plane. -/
theorem exists_homeomorph_eqOn_closedBall {e : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (he : ContinuousOn e (Metric.closedBall 0 r)) (hi : InjOn e (Metric.closedBall 0 r)) :
    ∃ F : ℂ ≃ₜ ℂ, EqOn F e (Metric.closedBall 0 r) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ) hr0
  have hm : MapsTo m (Metric.closedBall 0 1) (Metric.closedBall 0 r) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖(r : ℂ) * z‖ ≤ r
    rw [norm_mul, Complex.norm_of_nonneg hr.le]
    nlinarith
  have hc : ContinuousOn (e ∘ m) (Metric.closedBall 0 1) := he.comp m.continuous.continuousOn hm
  have hci : InjOn (e ∘ m) (Metric.closedBall 0 1) := hi.comp m.injective.injOn hm
  have hS : ∀ w : S1, (w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun w =>
    Metric.sphere_subset_closedBall w.2
  obtain ⟨E, hE⟩ := exists_homeomorph_circle (b := fun w : S1 => e (m w))
    (hc.comp_continuous continuous_subtype_val hS)
    fun v w h => Subtype.ext (hci (hS v) (hS w) h)
  let G : ℂ → ℂ := fun z => E.symm (e (m z))
  have hG : ContinuousOn G (Metric.closedBall 0 1) := E.symm.continuous.comp_continuousOn hc
  have hGi : InjOn G (Metric.closedBall 0 1) := E.symm.injective.injOn.comp hci (mapsTo_univ _ _)
  have hG1 : ∀ z, ‖z‖ = 1 → G z = z := fun z hz => by
    change E.symm (e (m z)) = z
    rw [E.symm_apply_eq]
    exact (hE ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).symm
  have him := image_closedBall_of_eqOn_sphere hG hGi hG1
  let g : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z =>
    ⟨G z, him.subset (mem_image_of_mem G z.2)⟩
  have hg : Continuous g := (hG.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _
  have hgb : Bijective g := by
    refine ⟨fun a b h => Subtype.ext (hGi a.2 b.2 (congrArg Subtype.val h)), fun z => ?_⟩
    obtain ⟨y, hy, hyz⟩ := him.symm.subset z.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
  let k : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hg
  have hk : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z := fun z hz =>
    Subtype.ext (hG1 z hz)
  refine ⟨m.symm.trans ((k.extendClosedBall hk).trans E), fun z hz => ?_⟩
  have hz' : m.symm z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖(r : ℂ)⁻¹ * z‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    linarith
  have h2 := k.extendClosedBall_coe hk ⟨m.symm z, hz'⟩
  simp only [Homeomorph.trans_apply] at h2 ⊢
  rw [h2]
  change E (E.symm (e (m (m.symm z)))) = e z
  rw [E.apply_symm_apply, m.apply_symm_apply]

/-- **Radial stretching.** There is a homeomorphism of the plane that is the identity on the disc of
radius `r` and carries the disc of radius `r + 1` onto a set containing the disc of radius `R`. -/
theorem exists_stretch {r : ℝ} (hr : 0 ≤ r) (R : ℝ) : ∃ s : ℂ ≃ₜ ℂ,
    EqOn s id (Metric.closedBall 0 r) ∧
      Metric.closedBall 0 R ⊆ s '' Metric.closedBall 0 (r + 1) := by
  let c : ℝ → ℝ := fun t => 1 + |R| * max 0 (t - r)
  have hc : Continuous c := by fun_prop
  have hc1 : ∀ t, 1 ≤ c t := fun t =>
    le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (le_max_left _ _))
  have hcm : Monotone c := fun s t h => by
    change 1 + _ ≤ 1 + _
    gcongr
  let s : ℂ → ℂ := fun z => (c ‖z‖ : ℂ) * z
  have hs : Continuous s := by fun_prop
  have hsn : ∀ z, ‖s z‖ = c ‖z‖ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_of_nonneg (by linarith [hc1 ‖z‖])]
  have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → c a * a < c b * b := fun a b ha hab => by
    have h1 := hcm hab.le
    have h2 := hc1 a
    nlinarith
  have hsi : Injective s := by
    intro z w h
    have h1 : ‖z‖ = ‖w‖ := by
      have h2 : c ‖z‖ * ‖z‖ = c ‖w‖ * ‖w‖ := by rw [← hsn, ← hsn, h]
      rcases lt_trichotomy ‖z‖ ‖w‖ with h3 | h3 | h3
      · exact absurd h2 (hmono _ _ (norm_nonneg _) h3).ne
      · exact h3
      · exact absurd h2 (hmono _ _ (norm_nonneg _) h3).ne'
    have h4 : (c ‖z‖ : ℂ) * z = (c ‖z‖ : ℂ) * w := by
      change (c ‖z‖ : ℂ) * z = (c ‖w‖ : ℂ) * w at h
      rwa [← h1] at h
    exact mul_left_cancel₀ (by exact_mod_cast (by linarith [hc1 ‖z‖] : c ‖z‖ ≠ 0)) h4
  have hcov : ∀ T, 0 ≤ T → ∀ z, ‖z‖ ≤ c T * T → ∃ y, ‖y‖ ≤ T ∧ s y = z := by
    intro T hT z hz
    have hf : ContinuousOn (fun t => c t * t) (Icc 0 T) := by fun_prop
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hT hf
      (show ‖z‖ ∈ Icc (c 0 * 0) (c T * T) from ⟨by simp, hz⟩)
    obtain ⟨w, hw⟩ := exists_eq_mul z
    have hw1 : ‖(w : ℂ)‖ = 1 := norm_coe_S1 w
    have hn : ‖(t * w : ℂ)‖ = t := by rw [norm_mul, hw1, mul_one, Complex.norm_of_nonneg ht.1]
    refine ⟨t * w, hn.trans_le ht.2, ?_⟩
    change (c ‖(t * w : ℂ)‖ : ℂ) * (t * w) = z
    rw [hn, hw, ← htz]
    push_cast
    ring
  have hss : Surjective s := fun z => by
    obtain ⟨y, -, hy⟩ := hcov ‖z‖ (norm_nonneg _) z (by nlinarith [hc1 ‖z‖, norm_nonneg z])
    exact ⟨y, hy⟩
  have ho := hs.isOpenEmbedding_of_injective (E := ℂ) (F := ℂ) hsi rfl
  refine ⟨(Equiv.ofBijective s ⟨hsi, hss⟩).toHomeomorphOfIsInducing ho.isInducing,
    fun z hz => ?_, fun z hz => ?_⟩
  · change (c ‖z‖ : ℂ) * z = z
    have : c ‖z‖ = 1 := by
      change 1 + |R| * max 0 (‖z‖ - r) = 1
      rw [max_eq_left (by linarith [mem_closedBall_zero_iff.1 hz]), mul_zero, add_zero]
    rw [this]; simp
  · obtain ⟨y, hy, hyz⟩ := hcov (r + 1) (by linarith) z (by
      have h1 : c (r + 1) = 1 + |R| := by
        change 1 + |R| * max 0 (r + 1 - r) = _
        rw [add_sub_cancel_left, max_eq_right zero_le_one, mul_one]
      rw [h1]
      have h2 := mem_closedBall_zero_iff.1 hz
      nlinarith [le_abs_self R, abs_nonneg R])
    exact ⟨y, mem_closedBall_zero_iff.2 hy, hyz⟩

variable {M : Type*} [TopologicalSpace M]

/-- **Changing a plane chart off a disc.** Suppose that every compact subset of `M` lies in an open
set homeomorphic to the plane. Let `ψ : ℂ → M` be an open embedding, `r > 0` and `A ⊆ M` compact.
There is an open embedding `ψ'` that agrees with `ψ` on the disc of radius `r` and maps the disc of
radius `r + 1` onto a set containing `A`. -/
theorem exists_extend_plane (h : ∀ A : Set M, IsCompact A → ∃ χ : ℂ → M, IsOpenEmbedding χ ∧
    A ⊆ range χ) {ψ : ℂ → M} (hψ : IsOpenEmbedding ψ) {r : ℝ} (hr : 0 < r) {A : Set M}
    (hA : IsCompact A) : ∃ ψ' : ℂ → M, IsOpenEmbedding ψ' ∧ EqOn ψ' ψ (Metric.closedBall 0 r) ∧
      A ⊆ ψ' '' Metric.closedBall 0 (r + 1) := by
  obtain ⟨χ, hχ, hsub⟩ := h (A ∪ ψ '' Metric.closedBall 0 r)
    (hA.union ((isCompact_closedBall (0 : ℂ) r).image hψ.continuous))
  choose! e he using fun z (hz : z ∈ Metric.closedBall (0 : ℂ) r) =>
    hsub (.inr (mem_image_of_mem ψ hz))
  have hec : ContinuousOn e (Metric.closedBall 0 r) := by
    rw [hχ.isEmbedding.isInducing.continuousOn_iff]
    exact hψ.continuous.continuousOn.congr he
  have hei : InjOn e (Metric.closedBall 0 r) := fun a ha b hb hab =>
    hψ.injective (by rw [← he a ha, ← he b hb, hab])
  obtain ⟨F, hF⟩ := exists_homeomorph_eqOn_closedBall hr hec hei
  have hψ₁ := hχ.comp F.isOpenEmbedding
  have hA' : IsCompact ((χ ∘ F) ⁻¹' A) := by
    refine hψ₁.isEmbedding.isInducing.isCompact_preimage' hA fun x hx => ?_
    obtain ⟨y, rfl⟩ := hsub (.inl hx)
    exact ⟨F.symm y, by simp⟩
  obtain ⟨R, hR⟩ := hA'.isBounded.subset_closedBall 0
  obtain ⟨s, hs1, hs2⟩ := exists_stretch hr.le R
  refine ⟨(χ ∘ F) ∘ s, hψ₁.comp s.isOpenEmbedding, fun z hz => ?_, fun x hx => ?_⟩
  · simp only [comp_apply, hs1 hz, id, hF hz, he z hz]
  · obtain ⟨y, rfl⟩ := hsub (.inl hx)
    obtain ⟨z, hz, hzy⟩ := hs2 (hR (show F.symm y ∈ (χ ∘ F) ⁻¹' A by simpa using hx))
    exact ⟨z, hz, by simp [hzy]⟩

/-- **Unions of open plane sets.** A nonempty `σ`-compact Hausdorff space, every compact subset of
which lies in an open set homeomorphic to the plane, is homeomorphic to the plane. -/
theorem nonempty_homeomorph_complex_of_forall_isCompact [SigmaCompactSpace M]
    (h : ∀ A : Set M, IsCompact A → ∃ χ : ℂ → M, IsOpenEmbedding χ ∧ A ⊆ range χ) :
    Nonempty (M ≃ₜ ℂ) := by
  let T : Type _ := {ψ : ℂ → M // IsOpenEmbedding ψ}
  have hstep : ∀ (n : ℕ) (ψ : T), ∃ ψ' : T, EqOn ψ'.1 ψ.1 (Metric.closedBall 0 (n + 1)) ∧
      compactCovering M n ⊆ ψ'.1 '' Metric.closedBall 0 (n + 1 + 1) := fun n ψ => by
    obtain ⟨ψ', h1, h2, h3⟩ := exists_extend_plane h ψ.2 (show (0 : ℝ) < n + 1 by positivity)
      (isCompact_compactCovering M n)
    exact ⟨⟨ψ', h1⟩, h2, h3⟩
  choose next hn1 hn2 using hstep
  obtain ⟨ψ₀, hψ₀, -⟩ := h ∅ isCompact_empty
  let ψ : ℕ → T := fun n => Nat.rec ⟨ψ₀, hψ₀⟩ next n
  have hsucc : ∀ n, ψ (n + 1) = next n (ψ n) := fun _ => rfl
  have hstab : ∀ n k, EqOn (ψ (n + k)).1 (ψ n).1 (Metric.closedBall 0 (n + 1)) := by
    intro n k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro z hz
      rw [← ih hz, ← add_assoc, hsucc]
      refine hn1 _ _ (Metric.closedBall_subset_closedBall ?_ hz)
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let Ψ : ℂ → M := fun z => (ψ ⌈‖z‖⌉₊).1 z
  have hΨ : ∀ n, EqOn Ψ (ψ n).1 (Metric.closedBall 0 (n + 1)) := by
    intro n z hz
    have h1 : z ∈ Metric.closedBall (0 : ℂ) (⌈‖z‖⌉₊ + 1) :=
      mem_closedBall_zero_iff.2 ((Nat.le_ceil _).trans (by linarith))
    rcases le_total n ⌈‖z‖⌉₊ with hle | hle
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      change (ψ ⌈‖z‖⌉₊).1 z = _
      rw [hk]; exact hstab n k hz
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have := hstab ⌈‖z‖⌉₊ k h1
      rw [← hk] at this
      exact this.symm
  have hin : ∀ z : ℂ, ∃ n : ℕ, z ∈ Metric.ball (0 : ℂ) (n + 1) := fun z => by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, mem_ball_zero_iff.2 (by linarith)⟩
  have hcont : Continuous Ψ := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨n, hn⟩ := hin z
    refine (ψ n).2.continuous.continuousAt.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hn] with w hw
    exact (hΨ n (Metric.ball_subset_closedBall hw)).symm
  have hinj : Injective Ψ := fun z w hzw => by
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ ‖w‖)
    have h1 : z ∈ Metric.closedBall (0 : ℂ) (n + 1) :=
      mem_closedBall_zero_iff.2 (by linarith [le_max_left ‖z‖ ‖w‖])
    have h2 : w ∈ Metric.closedBall (0 : ℂ) (n + 1) :=
      mem_closedBall_zero_iff.2 (by linarith [le_max_right ‖z‖ ‖w‖])
    rw [hΨ n h1, hΨ n h2] at hzw
    exact (ψ n).2.injective hzw
  have hsurj : Surjective Ψ := fun x => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering M).symm ▸ mem_univ x :
      x ∈ ⋃ n, compactCovering M n)
    obtain ⟨z, hz, hzx⟩ := hn2 n (ψ n) hn
    refine ⟨z, ?_⟩
    rw [hΨ (n + 1) (by simpa using hz)]
    exact hzx
  have hopen : IsOpenMap Ψ := by
    rw [isOpenMap_iff_nhds_le]
    intro z
    obtain ⟨n, hn⟩ := hin z
    have h1 : Ψ =ᶠ[𝓝 z] (ψ n).1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hn] with w hw
      exact hΨ n (Metric.ball_subset_closedBall hw)
    rw [map_congr h1, h1.eq_of_nhds]
    exact (ψ n).2.isOpenMap.nhds_le z
  exact ⟨((Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen).symm⟩

end TopComb.Surface
