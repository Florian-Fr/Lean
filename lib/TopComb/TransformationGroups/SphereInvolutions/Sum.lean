module

public import TopComb.TransformationGroups.SphereInvolutions.Model

/-!
# Insertion of involutions and the sum of classes

* `TopComb.LongInvolution n k`: a smooth involution of `ℝⁿ` that is linear outside the unit ball,
  with an orientation of its fixed set;
* `TopComb.SphereInvolution.ins`: the insertion of a long involution along an invariant chart;
* `TopComb.SphereInvolution.cpt`: the insertion into the linear object;
* `TopComb.SphereInvolution.ins_equivalent_chart`: the insertion does not depend on the chart.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

/-- **Long involutions**: smooth involutions of `ℝⁿ` that agree with the linear involution outside
the unit ball, with an orientation of the fixed set that is the standard one there. -/
structure LongInvolution (n k : ℕ) where
  /-- The involution. -/
  toFun : Euc n → Euc n
  contMDiff : ContMDiff (𝓡 n) (𝓡 n) ∞ toFun
  involutive : Function.Involutive toFun
  eq_lin : ∀ v, 1 ≤ ‖v‖ → toFun v = linInvolution n k v
  /-- The orientation of the fixed set. -/
  fixedOrientation : FixedOrientation (𝓡 n) toFun k
  positive : ∀ v, 1 < ‖v‖ → linInvolution n k v = v → fixedOrientation.Positive v (stdFrame n k)

variable {n k : ℕ}

instance : CoeFun (LongInvolution n k) fun _ => Euc n → Euc n := ⟨LongInvolution.toFun⟩

/-- The linear involution as a long involution. -/
def LongInvolution.lin (hk : k ≤ n) : LongInvolution n k where
  toFun := linInvolution n k
  contMDiff := (linInvolution n k).contDiff.contMDiff
  involutive := linInvolution_linInvolution
  eq_lin _ _ := rfl
  fixedOrientation := linearFixedOrientation
    (linInvolution n k).toContinuousLinearEquiv.toContinuousLinearMap (stdFrame n k)
    (linearIndependent_stdFrame hk) (mem_span_stdFrame_iff hk)
  positive _ _ hv := ⟨hv, .refl _⟩

namespace SphereInvolution

variable {A B C D : SphereInvolution n k} {e e' : Euc n → USph n} {t t' : LongInvolution n k}

theorem IsPositiveChart.isClosed_image (he : A.IsPositiveChart e) (R : ℝ) :
    IsClosed (e '' closedBall 0 R) :=
  ((isCompact_closedBall 0 R).image he.contMDiff.continuous).isClosed

theorem IsPositiveChart.notMem_image (he : A.IsPositiveChart e) {R : ℝ} {x : USph n}
    (hx : x ∉ e '' closedBall 0 R) : A x ∉ e '' closedBall 0 R := by
  rintro ⟨v, hv, h⟩
  refine hx ⟨linInvolution n k v, ?_, by rw [he.apply_eq, h, A.involutive]⟩
  rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]

theorem _root_.TopComb.LongInvolution.eq_lin_of_notMem (t : LongInvolution n k) {v : Euc n}
    (hv : v ∉ closedBall (0 : Euc n) 1) : t v = linInvolution n k v :=
  t.eq_lin v (not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)).le

theorem IsPositiveChart.comp_long (he : A.IsPositiveChart e) (t : LongInvolution n k) :
    ∀ v ∉ closedBall (0 : Euc n) 1, (e ∘ t) v = A (e v) := fun v hv => by
  rw [Function.comp_apply, t.eq_lin_of_notMem hv, he.apply_eq]

/-- The positive frames of the fixed set in an invariant chart. -/
theorem IsPositiveChart.fixedPositive_iff (he : A.IsPositiveChart e) {v : Euc n}
    (hv : linInvolution n k v = v) (b : Fin k → TangentSpace (𝓡 n) v) :
    A.fixedOrientation.Positive (e v) (fun i => mfderiv (𝓡 n) (𝓡 n) e v (b i)) ↔
      SameSide (E := Euc n) b (stdFrame n k) :=
  ((he.fixedPositive v hv).iff_sameSide _).trans (sameSide_mfderiv_iff (he.isLocalDiffeomorph v))

/-- **Insertion of a long involution** `t` along an invariant chart `e` of `A`: the involution
`e ∘ t ∘ e⁻¹` on the image of `e` and `A` elsewhere, with the same orientation of the sphere. -/
def ins (hk0 : k ≠ 0) (hk : k ≤ n) (A : SphereInvolution n k) (e : Euc n → USph n)
    (he : A.IsPositiveChart e) (t : LongInvolution n k) : SphereInvolution n k where
  toFun := graft e (e ∘ t) A
  contMDiff := contMDiff_graft he.injective he.isLocalDiffeomorph (he.comp_long t)
    (he.isClosed_image 1) (he.contMDiff.comp t.contMDiff) fun x _ => A.contMDiff x
  involutive := graft_involutive he.injective t.involutive A.involutive (he.comp_long t)
    fun _ => he.notMem_image
  exists_apply_eq := by
    obtain ⟨w, hw, hwR⟩ := exists_norm_eq_linInvolution (n := n) hk0 hk zero_le_one
    exact ⟨e w, by rw [graft_apply he.injective, Function.comp_apply, t.eq_lin w hwR.ge, hw]⟩
  orientation := A.orientation
  fixedOrientation := t.fixedOrientation.glue he.injective he.isLocalDiffeomorph
    (he.isClosed_image 1) (t.contMDiff.mdifferentiable (by simp))
    ((contMDiff_graft he.injective he.isLocalDiffeomorph (he.comp_long t)
      (he.isClosed_image 1) (he.contMDiff.comp t.contMDiff) fun x _ =>
        A.contMDiff x).mdifferentiable
        (by simp)) (fun v => (graft_apply (g := e ∘ t) (J := A) he.injective v).symm)
    (fun x hx => eventuallyEq_graft he.injective (he.comp_long t) (he.isClosed_image 1) hx)
    A.fixedOrientation fun v hv b => by
      by_cases h : linInvolution n k v = v
      · rw [he.fixedPositive_iff h, (t.positive v (not_le.1 fun h =>
          hv (mem_closedBall_zero_iff.2 h)) h).iff_sameSide]
        exact Iff.rfl
      · refine iff_of_false (fun h' => h ?_) fun h' => h (he.injective ?_)
        · rw [← t.eq_lin_of_notMem hv]
          exact t.fixedOrientation.apply_eq_of_positive h'
        · rw [he.apply_eq]
          exact A.fixedOrientation.apply_eq_of_positive h'

variable {hk0 : k ≠ 0} {hk : k ≤ n}

theorem ins_apply (he : A.IsPositiveChart e) (v : Euc n) : ins hk0 hk A e he t (e v) = e (t v) :=
  graft_apply he.injective v

theorem ins_of_notMem (he : A.IsPositiveChart e) {x : USph n} (hx : x ∉ e '' closedBall 0 1) :
    ins hk0 hk A e he t x = A x :=
  graft_of_notMem_image he.injective (he.comp_long t) hx

theorem ins_fixedPositive (he : A.IsPositiveChart e) {x : USph n} (hx : x ∉ e '' closedBall 0 1)
    {b : Fin k → TangentSpace (𝓡 n) x} (hb : A.fixedOrientation.Positive x b) :
    (ins hk0 hk A e he t).fixedOrientation.Positive x b :=
  ⟨(ins_of_notMem (hk0 := hk0) (hk := hk) he hx).trans (A.fixedOrientation.apply_eq_of_positive hb),
    Or.inl ⟨hx, hb⟩⟩

theorem ins_fixedPositive_chart (he : A.IsPositiveChart e) {v : Euc n}
    {b : Fin k → TangentSpace (𝓡 n) v} (hb : t.fixedOrientation.Positive v b) :
    (ins hk0 hk A e he t).fixedOrientation.Positive (e v)
      fun i => mfderiv (𝓡 n) (𝓡 n) e v (b i) :=
  ⟨(ins_apply (hk0 := hk0) (hk := hk) he v).trans
    (congrArg e (t.fixedOrientation.apply_eq_of_positive hb)), Or.inr ⟨v, b, rfl, hb, fun _ => rfl⟩⟩

/-- **Equivalences of objects with the same involution.** -/
theorem isEquivalence_refl_of_eq (hk0 : k ≠ 0) (hk : k < n) (h : ∀ x, A x = B x)
    (ho : A.orientation = B.orientation) {x : USph n} {b : Fin k → TangentSpace (𝓡 n) x}
    (h₁ : A.fixedOrientation.Positive x b) (h₂ : B.fixedOrientation.Positive x b) :
    A.IsEquivalence B (Diffeomorph.refl (𝓡 n) (USph n) ∞) := by
  obtain ⟨c, hc⟩ := A.orientation.exists_positive (x := x) rfl
  have hid : ⇑(Diffeomorph.refl (𝓡 n) (USph n) ∞) =ᶠ[𝓝 x] id := .of_forall fun _ => rfl
  exact isEquivalence_of_point (by omega) (isPreconnected_fixed hk0 hk A) h hc
    (positive_of_eventuallyEq_id hid (ho ▸ hc)) h₁ (positive_of_eventuallyEq_id hid h₂)

/-- **Insertion and equivalences** that carry one chart to the other one on the unit ball. -/
theorem ins_equivalent_of_eqOn (hk' : k < n) {h : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n}
    (H : A.IsEquivalence B h) (he : A.IsPositiveChart e) (he' : B.IsPositiveChart e')
    (hh : ∀ v, ‖v‖ ≤ 1 → h (e v) = e' v) :
    (ins hk0 hk A e he t).Equivalent (ins hk0 hk B e' he' t) := by
  have key : ∀ x ∉ e '' closedBall 0 1, h x ∉ e' '' closedBall 0 1 := by
    rintro x hx ⟨v, hv, h'⟩
    exact hx ⟨v, hv, h.injective ((hh v (mem_closedBall_zero_iff.1 hv)).trans h')⟩
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk he.injective 1
  refine ⟨h, isEquivalence_of_point (by omega) (isPreconnected_fixed hk0 hk' _) (fun x => ?_)
    (he.positive w) (H.preserves _ _ (he.positive w))
    (ins_fixedPositive he hwK (he.fixedPositive w hw))
    (ins_fixedPositive he' (key _ hwK) (H.preserves_fixed _ _ (he.fixedPositive w hw)))⟩
  by_cases hx : x ∈ e '' closedBall 0 1
  · obtain ⟨v, hv, rfl⟩ := hx
    have hv' := mem_closedBall_zero_iff.1 hv
    have htv : ‖t v‖ ≤ 1 := by
      by_contra hc
      have h1 := t.eq_lin _ (not_le.1 hc).le
      rw [t.involutive] at h1
      rw [h1, LinearIsometryEquiv.norm_map] at hv'
      exact hc hv'
    rw [ins_apply, hh _ htv, hh _ hv', ins_apply]
  · rw [ins_of_notMem he hx, ins_of_notMem he' (key x hx), H.apply_eq]

/-- **The insertion does not depend on the chart.** -/
theorem ins_equivalent_chart (hk' : k < n) (H : A.Equivalent B) (he : A.IsPositiveChart e)
    (he' : B.IsPositiveChart e') : (ins hk0 hk A e he t).Equivalent (ins hk0 hk B e' he' t) := by
  obtain ⟨h, H⟩ := H
  obtain ⟨h', H', h1⟩ := exists_isEquivalence_chart hk0 hk (isPreconnected_fixed hk0 hk' B)
    (he.comp_isEquivalence H) he'
  exact ins_equivalent_of_eqOn hk' (H.trans H') he he' h1

/-- Insertions of long involutions that are conjugate by a diffeomorphism of compact support. -/
theorem ins_equivalent_of_conj (hk' : k < n) (he : A.IsPositiveChart e)
    (q : Euc n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Euc n) {R : ℝ} (hR : ∀ v, R ≤ ‖v‖ → q v = v)
    (hq : ∀ v, q (t v) = t' (q v)) :
    (ins hk0 hk A e he t).Equivalent (ins hk0 hk A e he t') := by
  have hR' : ∀ v, max R 1 ≤ ‖v‖ → q v = v := fun v hv => hR v ((le_max_left _ _).trans hv)
  obtain ⟨D, hD, hD'⟩ := exists_diffeomorph_insert he.injective he.isLocalDiffeomorph q hR'
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk he.injective (max R 1)
  have hsub : ∀ x ∉ e '' closedBall 0 (max R 1), x ∉ e '' closedBall 0 1 := fun x hx hx' =>
    hx (image_mono (closedBall_subset_closedBall (le_max_right _ _)) hx')
  have hDid : D =ᶠ[𝓝 (e w)] id := by
    filter_upwards [(he.isClosed_image _).isOpen_compl.mem_nhds hwK] with x hx using hD' x hx
  refine ⟨D, isEquivalence_of_point (by omega) (isPreconnected_fixed hk0 hk' _) (fun x => ?_)
    (he.positive w) (positive_of_eventuallyEq_id hDid (he.positive w))
    (ins_fixedPositive he (hsub _ hwK) (he.fixedPositive w hw))
    (positive_of_eventuallyEq_id hDid
      (ins_fixedPositive he (hsub _ hwK) (he.fixedPositive w hw)))⟩
  rcases mem_range_or_notMem_image x e (closedBall 0 (max R 1)) with ⟨v, rfl⟩ | hx
  · rw [ins_apply, hD, hD, ins_apply, hq]
  · rw [ins_of_notMem he (hsub _ hx), hD' _ hx, hD' _ (he.notMem_image hx),
      ins_of_notMem he (hsub _ hx)]

/-- A chart whose image avoids the inserted ball is a chart of the insertion. -/
theorem IsPositiveChart.ins (he : A.IsPositiveChart e) (he' : A.IsPositiveChart e')
    (hd : ∀ v, e' v ∉ e '' closedBall 0 1) :
    (SphereInvolution.ins hk0 hk A e he t).IsPositiveChart e' where
  isLocalDiffeomorph := he'.isLocalDiffeomorph
  injective := he'.injective
  apply_eq v := (he'.apply_eq v).trans (ins_of_notMem he (hd v)).symm
  positive := he'.positive
  fixedPositive v hv := ins_fixedPositive he (hd v) (he'.fixedPositive v hv)

/-- **Insertions along disjoint charts commute.** -/
theorem ins_ins_equivalent (hk' : k < n) (he : A.IsPositiveChart e) (he' : A.IsPositiveChart e')
    (hd : ∀ v, e' v ∉ e '' closedBall 0 1) (hd' : ∀ v, e v ∉ e' '' closedBall 0 1) :
    (ins hk0 hk (ins hk0 hk A e he t) e' (he.ins he' hd) t').Equivalent
      (ins hk0 hk (ins hk0 hk A e' he' t') e (he'.ins he hd') t) := by
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk he.injective 1
  refine ⟨_, isEquivalence_refl_of_eq hk0 hk' (fun x => ?_) rfl
    (ins_fixedPositive _ (hd' w) (ins_fixedPositive he hwK (he.fixedPositive w hw)))
    (ins_fixedPositive _ hwK (ins_fixedPositive he' (hd' w) (he.fixedPositive w hw)))⟩
  by_cases hx : x ∈ e '' closedBall 0 1
  · obtain ⟨v, -, rfl⟩ := hx
    rw [ins_of_notMem _ (hd' v), ins_apply, ins_apply]
  · by_cases hx' : x ∈ e' '' closedBall 0 1
    · obtain ⟨v, -, rfl⟩ := hx'
      rw [ins_apply, ins_of_notMem _ (hd v), ins_apply]
    · rw [ins_of_notMem _ hx', ins_of_notMem _ hx, ins_of_notMem _ hx, ins_of_notMem _ hx']

/-- The insertion of the linear involution changes nothing. -/
theorem ins_lin_equivalent (hk' : k < n) (he : A.IsPositiveChart e) :
    (ins hk0 hk A e he (.lin hk)).Equivalent A := by
  obtain ⟨w, hw, -, hwK⟩ := exists_notMem_image hk0 hk he.injective 1
  refine ⟨_, isEquivalence_refl_of_eq hk0 hk' (fun x => ?_) rfl
    (ins_fixedPositive he hwK (he.fixedPositive w hw)) (he.fixedPositive w hw)⟩
  by_cases hx : x ∈ e '' closedBall 0 1
  · obtain ⟨v, -, rfl⟩ := hx
    exact (ins_apply he v).trans (he.apply_eq v)
  · exact ins_of_notMem he hx

/-! ### Transport of objects and the normal form -/

/-- **Transport of an object** along a diffeomorphism. -/
def conj (A : SphereInvolution n k) (h : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) : SphereInvolution n k where
  toFun x := h (A (h.symm x))
  contMDiff := h.contMDiff.comp (A.contMDiff.comp h.symm.contMDiff)
  involutive x := by simp [A.involutive _]
  exists_apply_eq := let ⟨x, hx⟩ := A.exists_apply_eq; ⟨h x, by simp [hx]⟩
  orientation := A.orientation.comap h.symm.isLocalDiffeomorph mdifferentiable_id
    mdifferentiable_id fun _ => rfl
  fixedOrientation := A.fixedOrientation.comap h.symm.isLocalDiffeomorph
    ((h.contMDiff.comp (A.contMDiff.comp h.symm.contMDiff)).mdifferentiable (by simp))
    A.mdifferentiable fun _ => h.symm_apply_apply _

theorem isEquivalence_conj (A : SphereInvolution n k) (h : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) :
    A.IsEquivalence (A.conj h) h :=
  IsEquivalence.symm (A := A.conj h) (h := h.symm)
    ⟨fun _ => h.symm_apply_apply _, fun _ _ h => h.2, fun _ _ h => h.2⟩

/-- The reflection of the sphere that reverses the orientation. -/
def reflectionDiffeo (n : ℕ) : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n where
  toFun := linSph n (n - 1)
  invFun := linSph n (n - 1)
  left_inv _ := Subtype.ext (linInvolution_linInvolution _)
  right_inv _ := Subtype.ext (linInvolution_linInvolution _)
  contMDiff_toFun := contMDiff_isometrySph _
  contMDiff_invFun := contMDiff_isometrySph _

/-- The differential of a diffeomorphism of `Sⁿ` that corresponds to a linear map of `ℝⁿ`. -/
theorem mfderiv_mfderiv_stereo {r : Euc n →L[ℝ] Euc n} {U : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n}
    (hU : ∀ v, stereo n (r v) = U (stereo n v)) (v w : Euc n) :
    (mfderiv (𝓡 n) (𝓡 n) U (stereo n v) (mfderiv (𝓡 n) (𝓡 n) (stereo n) v w) : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) (stereo n) (r v) (r w) := by
  have hd := (contMDiff_stereo (n := n)).mdifferentiable (by simp)
  refine (mfderiv_comp_apply v (U.mdifferentiable (by simp) _) (hd v) w).symm.trans ?_
  have h1 : ⇑U ∘ stereo n = stereo n ∘ r := funext fun v => (hU v).symm
  have h2 := mfderiv_comp_apply v (g := stereo n) (f := r) (hd _) r.mdifferentiableAt w
  have h3 : (mfderiv (𝓡 n) (𝓡 n) r v w : Euc n) = r w := by
    rw [mfderiv_eq_fderiv, r.fderiv]
    rfl
  rw [h1]
  exact h2.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) (stereo n) (r v) : Euc n → Euc n) h3)

theorem mfderiv_stereo_of_eq_zero {y : Euc n} (hy : y = 0) (w : Euc n) : @Eq (Euc n)
    (mfderiv (𝓡 n) (𝓡 n) (stereo n) y w) (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 w) := by
  subst hy
  rfl

/-- Each object is equivalent to one with the standard orientation of the sphere. -/
theorem exists_isEquivalence_orientation (hk0 : k ≠ 0) (hk : k ≤ n) (B : SphereInvolution n k) :
    ∃ B' h, B.IsEquivalence B' h ∧ B'.orientation = (linear hk0 hk).orientation := by
  have : NeZero n := ⟨by omega⟩
  by_cases ho : B.orientation = (linear hk0 hk).orientation
  · exact ⟨B, _, .refl B, ho⟩
  let S := isPositiveChart_stereo hk0 hk
  let g := reflectionDiffeo n
  let c : Fin n → TangentSpace (𝓡 n) (stereo n 0) := fun i =>
    mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 (stdFrame n n i : Euc n)
  have huniv : IsPreconnected {x : USph n | id x = x} := by
    rw [show {x : USph n | id x = x} = univ from eq_univ_of_forall fun _ => rfl]
    exact isPreconnected_univ_sph (by omega)
  refine ⟨B.conj g, g, B.isEquivalence_conj g, FixedOrientation.eq_of_isPreconnected huniv
    (x := stereo n 0) (b := c) ⟨rfl, ?_⟩ (S.positive 0)⟩
  have hBc : ¬B.orientation.Positive (stereo n 0) c := fun h =>
    ho (FixedOrientation.eq_of_isPreconnected huniv h (S.positive 0))
  have h1 := (FixedOrientation.positive_flipFrame_iff rfl (S.positive 0).isFixedFrame).2 hBc
  have hg0 : stereo n 0 = g.symm (stereo n 0) := by
    change _ = linSph n (n - 1) _
    rw [← stereo_linInvolution, map_zero]
  refine ((h1.iff_sameSide _).2 (sameSide_reflect_last
    (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0).toLinearMap)).congr_point hg0 fun i => ?_
  let r : Euc n →L[ℝ] Euc n := (linInvolution n (n - 1)).toContinuousLinearEquiv
  have h2 : ∀ w : Euc n, @Eq (Euc n)
      (mfderiv (𝓡 n) (𝓡 n) g.symm (stereo n 0) (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 w))
      (mfderiv (𝓡 n) (𝓡 n) (stereo n) 0 (r w)) := fun w =>
    (mfderiv_mfderiv_stereo (r := r) (U := g.symm) (fun v => stereo_linInvolution v) 0 w).trans
      (mfderiv_stereo_of_eq_zero (map_zero r) _)
  exact h2 _

/-- A point that is not the centre of the second chart is in the image of the first one. -/
theorem exists_stereo_eq {x : USph n} (hx : x ≠ rot n (stereo n 0)) : ∃ v, stereo n v = x := by
  rcases mem_range_stereo x with h | ⟨v, rfl⟩
  · exact h
  · by_cases hv : v = 0
    · exact absurd (by rw [hv]; rfl) hx
    · exact ⟨_, (rot_stereo hv).symm⟩

/-- A map of the sphere in the stereographic chart. -/
def stereoConj (f : USph n → USph n) : Euc n → Euc n := stereoInv n ∘ f ∘ stereo n

theorem stereo_stereoConj {f : USph n → USph n} (hi : Function.Injective f)
    (hf : f (rot n (stereo n 0)) = rot n (stereo n 0)) (v : Euc n) :
    stereo n (stereoConj f v) = f (stereo n v) := by
  obtain ⟨w, hw⟩ := exists_stereo_eq (x := f (stereo n v)) fun h =>
    rot_stereo_zero ⟨v, hi (h.trans hf.symm)⟩
  change stereo n (stereoInv n (f (stereo n v))) = _
  rw [← hw, stereoInv_stereo]

theorem contMDiff_stereoConj {f : USph n → USph n} (hs : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hi : Function.Injective f) (hf : f (rot n (stereo n 0)) = rot n (stereo n 0)) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (stereoConj f) := fun v => by
  refine (contMDiffAt_stereoInv ?_).comp v (hs.comp contMDiff_stereo).contMDiffAt
  have h1 := one_sub_stereo (stereoConj f v)
  rw [stereo_stereoConj hi hf] at h1
  intro h
  rw [Function.comp_apply] at h
  rw [h, sub_self] at h1
  have : 2 * (‖stereoConj f v‖ ^ 2 + 1)⁻¹ ≠ 0 := by positivity
  exact this h1.symm

/-- The insertion of a long involution into the linear object. -/
def cpt (hk0 : k ≠ 0) (hk : k ≤ n) (t : LongInvolution n k) : SphereInvolution n k :=
  ins hk0 hk (linear hk0 hk) (stereo n) (isPositiveChart_stereo hk0 hk) t

/-- The identity of `Sⁿ` as an involution, with a given orientation. -/
def idObject (o : FixedOrientation (𝓡 n) (id : USph n → USph n) n) :
    SphereInvolution n n where
  toFun := id
  contMDiff := contMDiff_id
  involutive _ := rfl
  exists_apply_eq := ⟨stereo n 0, rfl⟩
  orientation := o
  fixedOrientation := o

theorem IsPositiveChart.idObject (he : A.IsPositiveChart e)
    {o : FixedOrientation (𝓡 n) (id : USph n → USph n) n} (ho : A.orientation = o) :
    (SphereInvolution.idObject o).IsPositiveChart e where
  isLocalDiffeomorph := he.isLocalDiffeomorph
  injective := he.injective
  apply_eq v := congrArg e (congrFun (coe_linInvolution_self n) v)
  positive v := ho ▸ he.positive v
  fixedPositive v _ := ho ▸ he.positive v

/-- **The normal form.** Each object is equivalent to the insertion of a long involution into the
linear object; the equivalence can be chosen so that it carries a given invariant chart to the
chart at the centre of the complement. -/
theorem exists_isEquivalence_cpt (hk0 : k ≠ 0) (hk : k ≤ n) (hk' : k < n) (B : SphereInvolution n k)
    {φ : Euc n → USph n} (hφ : B.IsPositiveChart φ) :
    ∃ t h, B.IsEquivalence (cpt hk0 hk t) h ∧ ∀ v, ‖v‖ ≤ 1 → h (φ v) = rot n (stereo n v) := by
  have hn : n ≠ 0 := by omega
  obtain ⟨B₁, g, hg, ho⟩ := exists_isEquivalence_orientation hk0 hk B
  have hS := isPositiveChart_stereo hk0 hk
  have hS' := isPositiveChart_rot_stereo hk0 hk
  have hφ₁ := hφ.comp_isEquivalence hg
  obtain ⟨H, hH, hHφ⟩ := exists_isEquivalence_chart hn le_rfl
    (by
      rw [show {x : USph n | idObject (linear hk0 hk).orientation x = x} = univ from
        eq_univ_of_forall fun _ => rfl]
      exact isPreconnected_univ_sph hn)
    (hφ₁.idObject ho) (hS'.idObject rfl)
  obtain ⟨B₂, hB₂, ho₂⟩ : ∃ B₂, B₁.IsEquivalence B₂ H ∧
      B₂.orientation = (linear hk0 hk).orientation := by
    refine ⟨B₁.conj H, B₁.isEquivalence_conj H, FixedOrientation.ext fun x _ b => ?_⟩
    have h1 := (hH.symm.preserves).positive_iff (x := x) rfl (H.symm.isLocalDiffeomorph x) b
    refine Iff.trans ⟨fun h => ?_, fun h => ⟨rfl, ?_⟩⟩ h1
    · exact ho ▸ h.2
    · exact ho ▸ h
  have hφ₂ := hφ₁.comp_isEquivalence hB₂
  -- The involution `B₂` fixes the centre of the second chart.
  have hN : B₂ (rot n (stereo n 0)) = rot n (stereo n 0) := by
    have h1 := hφ₂.apply_eq 0
    rw [map_zero] at h1
    have h2 : (H ∘ (g ∘ φ)) 0 = rot n (stereo n 0) := hHφ 0 (by simp)
    rw [h2] at h1
    exact h1.symm
  have hi := B₂.involutive.injective
  have hst := stereo_stereoConj hi hN
  have hts := contMDiff_stereoConj B₂.contMDiff hi hN
  have hlin : ∀ v, 1 ≤ ‖v‖ → stereoConj B₂ v = linInvolution n k v := fun v hv => by
    have hv0 : v ≠ 0 := by
      rintro rfl
      norm_num at hv
    have hw : ‖inversion n v‖ ≤ 1 := by
      rw [norm_inversion]
      exact inv_le_one_of_one_le₀ hv
    have h1 : ∀ u, ‖u‖ ≤ 1 → (H ∘ (g ∘ φ)) u = rot n (stereo n u) := hHφ
    have h2 : rot n (stereo n (inversion n v)) = stereo n v := by
      rw [rot_stereo (inversion_ne_zero hv0), inversion_inversion]
    refine injective_stereo ?_
    rw [hst, ← h2, ← h1 _ hw, ← hφ₂.apply_eq, h1 _ (by rwa [LinearIsometryEquiv.norm_map]),
      stereo_linInvolution, ← linSph_rot, h2, stereo_linInvolution]
  obtain ⟨t, ht, htp⟩ : ∃ t : LongInvolution n k, (∀ v, stereo n (t v) = B₂ (stereo n v)) ∧
      ∀ v b, t.fixedOrientation.Positive v b → B₂.fixedOrientation.Positive (stereo n v)
        fun i => mfderiv (𝓡 n) (𝓡 n) (stereo n) v (b i) := by
    refine ⟨{
      toFun := stereoConj B₂
      contMDiff := hts
      involutive := fun v => injective_stereo (by rw [hst, hst, B₂.involutive])
      eq_lin := hlin
      fixedOrientation := B₂.fixedOrientation.comap isLocalDiffeomorph_stereo
        (hts.mdifferentiable (by simp)) B₂.mdifferentiable hst
      positive := fun v hv hL => by
        refine ⟨by rw [hlin v hv.le, hL], ?_⟩
        have hv0 : v ≠ 0 := by
          rintro rfl
          norm_num at hv
        have hw : ‖inversion n v‖ < 1 := by
          rw [norm_inversion]
          exact inv_lt_one_of_one_lt₀ hv
        have hwL : linInvolution n k (inversion n v) = inversion n v := by
          rw [linInvolution_inversion, hL]
        have h2 : (H ∘ (g ∘ φ)) (inversion n v) = stereo n v := by
          refine (hHφ _ hw.le).trans ?_
          rw [Function.comp_apply, rot_stereo (inversion_ne_zero hv0), inversion_inversion]
        have h3 : H ∘ (g ∘ φ) =ᶠ[𝓝 (inversion n v)] rot n ∘ stereo n := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with u hu using
            hHφ u (mem_ball_zero_iff.1 hu).le
        have h4 := (hS'.fixedPositive _ hwL).congr_point
          ((h3.eq_of_nhds).symm.trans h2) fun _ => rfl
        have h5 := (hφ₂.fixedPositive _ hwL).congr_point h2 fun _ => rfl
        refine (h5.iff_sameSide _).2 (((h4.iff_sameSide _).1 (hS.fixedPositive v hL)).trans ?_)
        rw [h3.mfderiv_eq]
        exact .refl _ }, hst, fun _ _ h => h.2⟩
  obtain ⟨w, hw, hw1, hwK⟩ := exists_notMem_image hk0 hk (injective_stereo (n := n)) 1
  have h6 : B₂.fixedOrientation.Positive (stereo n w)
      fun i => mfderiv (𝓡 n) (𝓡 n) (stereo n) w (stdFrame n k i : Euc n) :=
    htp w _ (t.positive w hw1 hw)
  have h7 : (cpt hk0 hk t).fixedOrientation.Positive (stereo n w)
      fun i => mfderiv (𝓡 n) (𝓡 n) (stereo n) w (stdFrame n k i : Euc n) :=
    ins_fixedPositive hS hwK (hS.fixedPositive w hw)
  have h8 : ∀ x, B₂ x = cpt hk0 hk t x := fun x => by
    by_cases hx : x = rot n (stereo n 0)
    · rw [hx, hN]
      refine Eq.symm ((graft_of_notMem_range rot_stereo_zero).trans ?_)
      change linSph n k _ = _
      rw [linSph_rot, ← stereo_linInvolution, map_zero]
    · obtain ⟨v, rfl⟩ := exists_stereo_eq hx
      exact ((ins_apply hS v).trans (ht v)).symm
  have h9 : B₂.orientation = (cpt hk0 hk t).orientation := ho₂
  have h10 := isEquivalence_refl_of_eq hk0 hk' h8 h9 h6 h7
  exact ⟨t, _, (hg.trans hB₂).trans h10, hHφ⟩

end SphereInvolution

end TopComb
