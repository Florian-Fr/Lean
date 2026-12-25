module

public import TopComb.TransformationGroups.SphereInvolutions.LinearObject
public import TopComb.TransformationGroups.SphereInvolutions.SumClasses

/-!
# Involutions of the disc that are linear near the centre

* `TopComb.exists_linear_model`: a smooth involution of `ℝᴺ` is linear near the origin after
  conjugation with a diffeomorphism of compact support;
* `TopComb.SphereInvolution.ExtendsOverDisc.exists_linear_center`: a smooth involution of the disc
  can be chosen linear near the centre, with the same restriction to the sphere.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

open SphereInvolution

variable {N : ℕ}

/-- **Germs of diffeomorphisms.** Up to a reflection of the source, the germ at `0` of a local
diffeomorphism of `ℝᴺ` is the germ of a diffeomorphism of compact support. -/
theorem exists_diffeomorph_germ [NeZero N] {g : Euc N → Euc N}
    (hg : IsLocalDiffeomorphAt (𝓡 N) (𝓡 N) ∞ g 0) :
    ∃ r : Euc N →L[ℝ] Euc N, (r = .id ℝ _ ∨ r = reflectFirst N) ∧
      ∃ Ψ : Euc N ≃ₘ^∞⟮𝓡 N, 𝓡 N⟯ Euc N, (∃ R, ∀ v, R ≤ ‖v‖ → Ψ v = v) ∧ ⇑Ψ =ᶠ[𝓝 0] g ∘ r := by
  obtain ⟨Ψ₁, -, h1, ⟨K, hK, hK'⟩, -⟩ := exists_equivariant_diffeomorph_apply_eq (I := 𝓡 N)
    (T := (id : Euc N → Euc N)) (fun _ => rfl) contMDiff_id (x := 0) (y := g 0) rfl rfl (by
      rw [show {x : Euc N | id x = x} = univ from eq_univ_of_forall fun _ => rfl]
      exact isPreconnected_univ)
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_closedBall 0
  let h : Euc N → Euc N := Ψ₁.symm ∘ g
  have h0 : h 0 = 0 := (congrArg Ψ₁.symm h1).symm.trans (Ψ₁.symm_apply_apply 0)
  have hh : IsLocalDiffeomorphAt (𝓡 N) (𝓡 N) ∞ h 0 :=
    hg.comp _ _ (Ψ₁.symm.isLocalDiffeomorph _)
  have hhd : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ h v :=
    hh.eventually.mono fun v hv => hv.contMDiffAt.contDiffAt
  have key : ∀ r : Euc N →L[ℝ] Euc N,
      SameSide (fun i => fderiv ℝ h 0 (r (stdFrame N N i))) (stdFrame N N) →
      ∃ Ψ : Euc N ≃ₘ^∞⟮𝓡 N, 𝓡 N⟯ Euc N, (∃ R, ∀ v, R ≤ ‖v‖ → Ψ v = v) ∧
        ⇑Ψ =ᶠ[𝓝 0] g ∘ r := fun r hr => by
    have h2 : fderiv ℝ (h ∘ r) 0 = (fderiv ℝ h 0).comp r := by
      have h3 : HasFDerivAt h (fderiv ℝ h 0) (r 0) := by
        rw [map_zero]
        exact (hhd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      exact (h3.comp 0 r.hasFDerivAt).fderiv
    have h4 : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (h ∘ r) v := by
      filter_upwards [(r.continuous.tendsto' 0 0 (map_zero r)).eventually hhd] with v hv
      exact hv.comp v r.contDiff.contDiffAt
    have h5 : SameSide (fun i => fderiv ℝ (h ∘ r) 0 (stdFrame N N i)) (stdFrame N N) := h2 ▸ hr
    obtain ⟨φ, -, ⟨R, hR⟩, h6⟩ := realizesGerm_linInvolution (k := N) le_rfl h4
      ((congrArg h (map_zero r)).trans h0)
      (.of_forall fun v => by rw [coe_linInvolution_self]; rfl) h5 h5
    refine ⟨φ.trans Ψ₁, ⟨max R (R₁ + 1), fun v hv => ?_⟩, ?_⟩
    · change Ψ₁ (φ v) = v
      rw [hR v (le_of_max_le_left hv)]
      refine hK' v fun h => ?_
      linarith [le_of_max_le_right hv, mem_closedBall_zero_iff.1 (hR₁ h)]
    · filter_upwards [h6] with v hv
      exact (congrArg Ψ₁ hv).trans (Ψ₁.apply_symm_apply _)
  by_cases hs : SameSide (fun i => fderiv ℝ h 0 (stdFrame N N i)) (stdFrame N N)
  · exact ⟨_, Or.inl rfl, key (.id ℝ _) hs⟩
  refine ⟨_, Or.inr rfl, key _ ?_⟩
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv hh
  have hL' : ∀ v : Euc N, fderiv ℝ h 0 v = L v := fun v =>
    (congrArg (fun M : Euc N →L[ℝ] Euc N => M v) mfderiv_eq_fderiv).symm.trans (hL v).symm
  have h2 : (fun i => fderiv ℝ h 0 (reflectFirst N (stdFrame N N i))) =
      flipFrame fun i => fderiv ℝ h 0 (stdFrame N N i) :=
    (funext fun i => congrArg (fderiv ℝ h 0) (reflectFirst_stdFrame le_rfl i)).trans
      (flipFrame_map (fderiv ℝ h 0).toLinearMap _).symm
  rw [h2]
  have hli := linearIndependent_stdFrame (n := N) le_rfl
  refine (sameSide_flipFrame_iff ?_ hli fun i => ?_).2 hs
  · exact hli.map' (fderiv ℝ h 0).toLinearMap (LinearMap.ker_eq_bot.2 fun v w hvw =>
      L.injective ((hL' v).symm.trans (hvw.trans (hL' w))))
  · rw [mem_span_stdFrame_iff le_rfl, coe_linInvolution_self]
    rfl

/-- **Smooth involutions of `ℝᴺ` are linear near a point**: after conjugation with a diffeomorphism
of compact support the involution is linear near the origin. -/
theorem exists_linear_model [NeZero N] {T : Euc N → Euc N} (hT : Function.Involutive T)
    (hs : ContDiff ℝ ∞ T) : ∃ m ≤ N, ∃ Ψ : Euc N ≃ₘ^∞⟮𝓡 N, 𝓡 N⟯ Euc N,
      (∃ R, ∀ v, R ≤ ‖v‖ → Ψ v = v) ∧ ∀ᶠ v in 𝓝 0, T (Ψ v) = Ψ (linInvolution N m v) := by
  obtain ⟨⟨p, hp⟩⟩ := (connectedSpace_fixed_euclidean hT hs.continuous).toNonempty
  obtain ⟨e, h1, h2, h3, h4, h5, -⟩ := exists_linearizing_chart (I := 𝓡 N) hT hs.contMDiff hp
  obtain ⟨m, b, hb⟩ := exists_isFixedFrame (𝓡 N) T p
  let D : Euc N →L[ℝ] Euc N := mfderiv (𝓡 N) (𝓡 N) T p
  have hD : ∀ v, D (D v) = v := fun v => by
    have h6 : HasFDerivAt T D p := by
      rw [show D = fderiv ℝ T p from mfderiv_eq_fderiv]
      exact (hs.differentiable (by simp) p).hasFDerivAt
    have h7 : HasFDerivAt T D (T p) := (show T p = p from hp).symm ▸ h6
    have h8 := (h7.comp p h6).unique ((hasFDerivAt_id p).congr_of_eventuallyEq
      (.of_forall hT))
    exact congrArg (fun L : Euc N →L[ℝ] Euc N => L v) h8
  obtain ⟨P, -, hP⟩ := exists_linearEquiv_of_frame (D := D.toLinearMap) hD hb.1 hb.2
  have h0 : (0 : Euc N) ∈ e.target := h2 ▸ e.map_source h1
  let Q : Euc N ≃L[ℝ] Euc N := P.toContinuousLinearEquiv
  have hg : IsLocalDiffeomorphAt (𝓡 N) (𝓡 N) ∞ (e.symm ∘ Q) 0 :=
    (Q.toDiffeomorph.isLocalDiffeomorph 0).comp _ _
      (isLocalDiffeomorphAt_symm h3 h4 ((map_zero Q).symm ▸ h0))
  have hgT : ∀ᶠ v in 𝓝 0, e.symm (Q (linInvolution N m v)) = T (e.symm (Q v)) := by
    filter_upwards [(Q.continuous.tendsto' 0 0 (map_zero Q)).eventually
      (e.open_target.mem_nhds h0)] with v hv
    have h7 := h5 _ (e.map_target hv)
    rw [e.right_inv hv] at h7
    rw [← e.left_inv h7.1, h7.2]
    exact congrArg e.symm (hP v)
  obtain ⟨r, hr, Ψ, hΨ, hΨg⟩ := exists_diffeomorph_germ hg
  have hrL : ∀ v, r (linInvolution N m v) = linInvolution N m (r v) := fun v => by
    rcases hr with rfl | rfl
    · rfl
    · exact (linInvolution_reflectFirst v).symm
  have hm := LinearIndependent.fintype_card_le_finrank (R := ℝ) (M := Euc N) hb.1
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hm
  refine ⟨m, hm, Ψ, hΨ, ?_⟩
  filter_upwards [hΨg, ((linInvolution N m).continuous.tendsto' 0 0 (map_zero _)).eventually hΨg,
    (r.continuous.tendsto' 0 0 (map_zero r)).eventually hgT] with v hv hv' hv''
  rw [hv, hv']
  exact hv''.symm.trans (congrArg (fun w => e.symm (Q w)) (hrL v).symm)

namespace SphereInvolution

variable {n k : ℕ}

/-- **Extensions over the disc that are linear near the centre.** -/
theorem ExtendsOverDisc.exists_linear_center {A : SphereInvolution n k} (h : A.ExtendsOverDisc) :
    ∃ m ≤ n + 1, ∃ (T : Euc (n + 1) → Euc (n + 1)) (ε : ℝ), 0 < ε ∧
      ContDiffOn ℝ ∞ T (closedBall 0 1) ∧ MapsTo T (closedBall 0 1) (closedBall 0 1) ∧
      (∀ y ∈ closedBall 0 1, T (T y) = y) ∧ (∀ x : USph n, T x = A x) ∧
      ∀ y, ‖y‖ < ε → T y = linInvolution (n + 1) m y := by
  obtain ⟨T, hT, hTm, hTi, hTA⟩ := h
  -- The open ball is parametrized by the euclidean space.
  let D : Euc (n + 1) → Euc (n + 1) := ballParam 0 1
  let φ : Euc (n + 1) → Euc (n + 1) := (OpenPartialHomeomorph.univBall 0 1).symm
  have hφD : ∀ v, φ (D v) = v := fun v => (OpenPartialHomeomorph.univBall _ _).left_inv (by simp)
  have hDφ : ∀ y : Euc (n + 1), ‖y‖ < 1 → D (φ y) = y := fun y hy =>
    (OpenPartialHomeomorph.univBall _ _).right_inv (by
      rw [OpenPartialHomeomorph.univBall_target _ one_pos]
      exact mem_ball_zero_iff.2 hy)
  have hφs : ∀ y : Euc (n + 1), ‖y‖ < 1 → ContDiffAt ℝ ∞ φ y := fun y hy =>
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy))
  have hDi : Function.Injective D := injective_ballParam 0 1
  have hDs := (isLocalDiffeomorph_ballParam (n := n + 1) 0 one_pos).contMDiff.contDiff
  have hS : ∀ y : Euc (n + 1), ‖y‖ = 1 → ‖T y‖ = 1 := fun y hy =>
    (congrArg norm (hTA ⟨y, mem_sphere_zero_iff_norm.2 hy⟩)).trans
      (mem_sphere_zero_iff_norm.1 (A _).2)
  have hB : ∀ y : Euc (n + 1), ‖y‖ < 1 → ‖T y‖ < 1 := fun y hy => by
    have h1 := mem_closedBall_zero_iff.2 hy.le
    refine (mem_closedBall_zero_iff.1 (hTm h1)).lt_of_ne fun h2 => ?_
    have h3 := hS _ h2
    rw [hTi y h1] at h3
    exact hy.ne h3
  let T' : Euc (n + 1) → Euc (n + 1) := fun v => φ (T (D v))
  have hDT : ∀ v, D (T' v) = T (D v) := fun v => hDφ _ (hB _ (norm_ballParam_lt v))
  have hT'i : Function.Involutive T' := fun v => hDi (by
    rw [hDT, hDT, hTi _ (mem_closedBall_zero_iff.2 (norm_ballParam_lt v).le)])
  have hT's : ContDiff ℝ ∞ T' := contDiff_iff_contDiffAt.2 fun v =>
    (hφs _ (hB _ (norm_ballParam_lt v))).comp v ((hT.contDiffAt (mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_ballParam_lt v)))
      ball_subset_closedBall)).comp v hDs.contDiffAt)
  obtain ⟨m, hm, Ψ, ⟨R, hR⟩, hΨ⟩ := exists_linear_model hT'i hT's
  -- The conjugate involution agrees with the given one near the sphere.
  let t : Euc (n + 1) → Euc (n + 1) := fun v => Ψ.symm (T' (Ψ v))
  obtain ⟨R', hR'⟩ := (((isCompact_closedBall (0 : Euc (n + 1)) R).image
    hT's.continuous).union (isCompact_closedBall 0 R)).isBounded.subset_closedBall 0
  have ht : ∀ v ∉ closedBall (0 : Euc (n + 1)) R', (D ∘ t) v = T (D v) := fun v hv => by
    have h1 : v ∉ closedBall (0 : Euc (n + 1)) R := fun h => hv (hR' (Or.inr h))
    have h2 : T' v ∉ closedBall (0 : Euc (n + 1)) R := fun h =>
      hv (hR' (Or.inl ⟨_, h, hT'i v⟩))
    rw [mem_closedBall_zero_iff, not_le] at h1 h2
    change D (Ψ.symm (T' (Ψ v))) = _
    rw [hR v h1.le, ← hDT]
    exact congrArg D (Ψ.injective ((Ψ.apply_symm_apply _).trans (hR _ h2.le).symm))
  let S := graft D (D ∘ t) T
  have hSD : ∀ v, S (D v) = D (t v) := graft_apply hDi
  have hC : IsClosed (D '' closedBall 0 R') := ((isCompact_closedBall _ _).image
    hDs.continuous).isClosed
  have hsph : ∀ y : Euc (n + 1), ‖y‖ = 1 → y ∉ D '' closedBall 0 R' := by
    rintro _ hy ⟨v, -, rfl⟩
    exact (norm_ballParam_lt v).ne hy
  have hST : ∀ y : Euc (n + 1), ‖y‖ = 1 → S y = T y := fun y hy =>
    graft_of_notMem_image hDi ht (hsph y hy)
  have hcase : ∀ y ∈ closedBall (0 : Euc (n + 1)) 1, (∃ v, D v = y) ∨ ‖y‖ = 1 := fun y hy =>
    (mem_closedBall_zero_iff.1 hy).lt_or_eq.imp (fun h => ⟨φ y, hDφ y h⟩) fun h => h
  have ht0 : ∀ᶠ y in 𝓝 (0 : Euc (n + 1)), S y = linInvolution (n + 1) m y := by
    have h0 : φ 0 = 0 := by
      have h1 := hφD 0
      rwa [show D 0 = 0 by simp [D, ballParam]] at h1
    have h1 : Tendsto φ (𝓝 0) (𝓝 0) := by
      have h2 := (hφs 0 (by simp)).continuousAt
      rwa [ContinuousAt, h0] at h2
    filter_upwards [h1.eventually hΨ, ball_mem_nhds 0 one_pos] with y hy hy'
    have h2 := hDφ y (mem_ball_zero_iff.1 hy')
    have h3 : t (φ y) = linInvolution (n + 1) m (φ y) :=
      (congrArg Ψ.symm hy).trans (Ψ.symm_apply_apply _)
    rw [← h2, hSD, h3]
    exact linInvolution_ballParam (map_zero _) one_pos _
  obtain ⟨ε, hε, h0⟩ := Metric.eventually_nhds_iff_ball.1 ht0
  refine ⟨m, hm, S, ε, hε, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun x => ?_,
    fun y hy => h0 y (mem_ball_zero_iff.2 hy)⟩
  · rcases hcase y hy with ⟨v, rfl⟩ | h1
    · obtain ⟨ψ, h2, h3, h4⟩ := eventually_graft_eq (g := D ∘ t) (J := T) hDi
        (isLocalDiffeomorph_ballParam (n := n + 1) 0 one_pos v)
      have h5 : ContDiff ℝ ∞ (D ∘ t) := hDs.comp
        (Ψ.symm.contMDiff.contDiff.comp (hT's.comp Ψ.contMDiff.contDiff))
      exact ((h5.contDiffAt.comp _ h2.contMDiffAt.contDiffAt).congr_of_eventuallyEq
        h4).contDiffWithinAt
    · have h2 := eventuallyEq_graft hDi ht hC (hsph y h1)
      exact (hT y hy).congr_of_eventuallyEq (nhdsWithin_le_nhds h2) h2.eq_of_nhds
  · rcases hcase y hy with ⟨v, rfl⟩ | h1
    · rw [hSD]
      exact mem_closedBall_zero_iff.2 (norm_ballParam_lt _).le
    · rw [hST y h1]
      exact hTm hy
  · rcases hcase y hy with ⟨v, rfl⟩ | h1
    · rw [hSD, hSD]
      simp only [t, Ψ.apply_symm_apply, hT'i (Ψ v), Ψ.symm_apply_apply]
    · rw [hST y h1, hST _ (hS y h1), hTi y hy]
  · rw [hST _ (mem_sphere_zero_iff_norm.1 x.2), hTA]

end SphereInvolution

end TopComb
