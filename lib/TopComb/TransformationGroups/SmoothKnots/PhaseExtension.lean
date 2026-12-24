module

public import TopComb.TransformationGroups.SmoothKnots.MeanPhase
public import TopComb.Homotopy.DiskHomeomorphismCircle
public import TopComb.TransformationGroups.UnitaryOverDiskClutching
public import TauCeti.Topology.VectorBundle.OrthonormalTrivialization

/-!
# Phases on plane bundles that are linear near the zero section

Let `E → N` be a euclidean plane bundle and `f` a map from the set of nonzero vectors to `S¹` that
has degree `±1` on the unit circles of the fibres. The mean phases of `f` on the unit circles give a
linear isometry `L_y : E_y ≅ ℂ`, and `f` can be changed inside the unit disk bundle such that near
the zero section it is the phase of `L`.

* `TopComb.phaseExt`: the change of the phase in one plane.
* `TopComb.exists_linear_phase`: the result for bundles.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle TauCeti OrthonormalBasis

namespace TopComb

/-- The direction of a complex number. -/
def phaseDir (w : ℂ) : Circle := Circle.exp w.arg

theorem norm_mul_phaseDir (w : ℂ) : (‖w‖ : ℂ) * phaseDir w = w := by
  rw [phaseDir, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem coe_phaseDir {w : ℂ} (hw : w ≠ 0) : (phaseDir w : ℂ) = w / ‖w‖ := by
  rw [eq_div_iff (by simpa using hw), mul_comm, norm_mul_phaseDir]

theorem continuousOn_phaseDir : ContinuousOn phaseDir {0}ᶜ := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun w : ℂ ↦ w / ‖w‖) ?_ fun w hw ↦ coe_phaseDir hw
  exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    fun w hw ↦ by simpa using hw

theorem phaseDir_mul (c : Circle) {w : ℂ} (hw : w ≠ 0) : phaseDir (c * w) = c * phaseDir w := by
  refine Subtype.ext ?_
  rw [coe_phaseDir (mul_ne_zero (Circle.coe_ne_zero c) hw), Circle.coe_mul, coe_phaseDir hw,
    norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

theorem phaseDir_coe (z : Circle) : phaseDir z = z :=
  Subtype.ext (by rw [coe_phaseDir (Circle.coe_ne_zero z), Circle.norm_coe]; simp)

/-- **The change of a phase in the unit disk**: `w c e^{i χ(|w|) g(w/|w|)}` for `|w| ≤ 1`, where
`χ(r) = max(0, 2 r - 1)`, and `γ` outside of the unit disk. -/
def phaseExt (γ : ℂ → Circle) (c : Circle) (g : Circle → ℝ) (w : ℂ) : ℂ :=
  if ‖w‖ ≤ 1 then w * (c * Circle.exp (max 0 (2 * ‖w‖ - 1) * g (phaseDir w)) : Circle) else γ w

section phaseExt

variable {γ : ℂ → Circle} {c : Circle} {g : Circle → ℝ}

theorem phaseExt_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : phaseExt γ c g w = w * c := by
  rw [phaseExt, ite_eq_left (hw.trans (by norm_num)), max_eq_left (by linarith)]
  simp

theorem norm_phaseExt (w : ℂ) : ‖phaseExt γ c g w‖ = min 1 ‖w‖ := by
  rw [phaseExt]
  split_ifs with h
  · rw [norm_mul, Circle.norm_coe, mul_one, min_eq_right h]
  · rw [Circle.norm_coe, min_eq_left (not_le.1 h).le]

theorem phaseExt_of_one_le (h : IsMeanPhase (fun z ↦ γ z) c g) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    phaseExt γ c g w = γ w := by
  rcases hw.eq_or_lt with hw | hw
  · have h1 : (phaseDir w : ℂ) = w := by
      rw [coe_phaseDir (fun h0 ↦ by simp [h0] at hw), ← hw]
      simp
    rw [phaseExt, ite_eq_left hw.ge, ← hw, ← h1, h.eq (phaseDir w), phaseDir_coe]
    norm_num [mul_assoc]
  · exact ite_eq_right (not_le.2 hw)

/-- Rotations. -/
theorem phaseExt_rotate (a : Circle) (w : ℂ) :
    phaseExt (fun z ↦ γ (a * z)) (a * c) (fun z ↦ g (a * z)) w = phaseExt γ c g (a * w) := by
  rw [phaseExt, phaseExt, norm_mul, Circle.norm_coe, one_mul]
  split_ifs with h
  · by_cases hw : w = 0
    · simp [hw]
    · rw [phaseDir_mul a hw]
      push_cast
      ring
  · rfl

end phaseExt

/-- **Dependence on parameters** of the change of the phase. -/
theorem continuous_phaseExt {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {Γ : T × ℂ → Circle} (hΓ : ContinuousOn Γ {p | p.2 ≠ 0}) {c : T → Circle}
    {g : T → Circle → ℝ} (h : ∀ t, IsMeanPhase (fun z ↦ Γ (t, z)) (c t) (g t)) :
    Continuous c ∧
      Continuous fun p : T × ℂ ↦ phaseExt (fun z ↦ Γ (p.1, z)) (c p.1) (g p.1) p.2 := by
  have h1 : Continuous fun p : T × Circle ↦ Γ (p.1, p.2) :=
    hΓ.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p ↦ Circle.coe_ne_zero p.2
  obtain ⟨hc, hg⟩ := continuous_of_isMeanPhase h1 h
  refine ⟨hc, continuous_iff_continuousAt.2 fun ⟨t₀, w₀⟩ ↦ ?_⟩
  by_cases hw : w₀ = 0
  · have h2 : (fun p : T × ℂ ↦ p.2 * (c p.1 : ℂ)) =ᶠ[𝓝 (t₀, w₀)]
        fun p ↦ phaseExt (fun z ↦ Γ (p.1, z)) (c p.1) (g p.1) p.2 := by
      have h3 : {p : T × ℂ | ‖p.2‖ < 1 / 2} ∈ 𝓝 (t₀, w₀) :=
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
          (by simp [hw])
      filter_upwards [h3] with p hp using (phaseExt_of_norm_le (le_of_lt hp)).symm
    exact (continuous_snd.mul (continuous_subtype_val.comp
      (hc.comp continuous_fst))).continuousAt.congr h2
  · have hO : IsOpen {p : T × ℂ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine ContinuousOn.continuousAt (s := {p : T × ℂ | p.2 ≠ 0}) ?_ (hO.mem_nhds hw)
    have hdir : Continuous fun p : {p : T × ℂ | p.2 ≠ 0} ↦ phaseDir p.1.2 :=
      continuousOn_phaseDir.comp_continuous (continuous_snd.comp continuous_subtype_val)
        fun p ↦ p.2
    rw [continuousOn_iff_continuous_domRestrict]
    have hn : Continuous fun p : {p : T × ℂ | p.2 ≠ 0} ↦ ‖p.1.2‖ := by fun_prop
    refine Continuous.congr (f := fun p : {p : T × ℂ | p.2 ≠ 0} ↦ if ‖p.1.2‖ ≤ 1 then
      p.1.2 * (c p.1.1 * Circle.exp (max 0 (2 * ‖p.1.2‖ - 1) * g p.1.1 (phaseDir p.1.2)) :
        Circle) else (Γ p.1 : ℂ)) ?_ fun p ↦ rfl
    refine Continuous.if_le ?_ ?_ hn continuous_const fun p hp ↦ ?_
    · refine (continuous_snd.comp continuous_subtype_val).mul (continuous_subtype_val.comp ?_)
      refine (hc.comp (continuous_fst.comp continuous_subtype_val)).mul
        (Circle.exp.continuous.comp ?_)
      refine (continuous_const.max ((continuous_const.mul hn).sub continuous_const)).mul ?_
      exact hg.comp ((continuous_fst.comp continuous_subtype_val).prodMk hdir)
    · exact continuous_subtype_val.comp
        (hΓ.comp_continuous continuous_subtype_val fun p ↦ p.2)
    · have h4 := phaseExt_of_one_le (γ := fun z ↦ Γ (p.1.1, z)) (h p.1.1) hp.ge
      rw [phaseExt, ite_eq_left hp.le] at h4
      exact h4

/-! ### Bundles -/

section Bundle

variable {N : Type*} [TopologicalSpace N] {E : N → Type*} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ y, NormedAddCommGroup (E y)] [∀ y, InnerProductSpace ℝ (E y)] [FiberBundle ℂ E]
  [VectorBundle ℝ ℂ E] [IsContinuousRiemannianBundle ℂ E]

/-- The loop `z ↦ f(a z)` of a linear isometry `a : ℂ → E_y`. -/
def fibreLoop {f : TotalSpace ℂ E → Circle} (hf : ContinuousOn f {v | v.2 ≠ 0}) {y : N}
    (a : ℂ ≃ₗᵢ[ℝ] E y) : C(Circle, Circle) :=
  ⟨fun z ↦ f ⟨y, a z⟩, hf.comp_continuous
    ((FiberBundle.continuous_totalSpaceMk ℂ E y).comp (a.continuous.comp continuous_subtype_val))
      fun z ↦ by simp⟩

variable {f : TotalSpace ℂ E → Circle} (hf : ContinuousOn f {v | v.2 ≠ 0})

omit [VectorBundle ℝ ℂ E] [IsContinuousRiemannianBundle ℂ E] in
/-- Two linear isometries differ by a rotation or by a rotation and the conjugation. -/
theorem circleDegree_fibreLoop {y : N} (a b : ℂ ≃ₗᵢ[ℝ] E y) :
    (∃ c : Circle, ∀ z, b z = a (c * z)) ∧
        (fibreLoop hf b).circleDegree = (fibreLoop hf a).circleDegree ∨
      (fibreLoop hf b).circleDegree = -(fibreLoop hf a).circleDegree := by
  obtain ⟨c, h | h⟩ := linear_isometry_complex (b.trans a.symm)
  · have h1 : ∀ z, b z = a (c * z) := fun z ↦ by
      have := congrArg a (LinearIsometryEquiv.congr_fun h z)
      simpa using this
    refine Or.inl ⟨⟨c, h1⟩, ?_⟩
    have h2 : fibreLoop hf b = (fibreLoop hf a).comp
        ⟨fun z ↦ c * ContinuousMap.id Circle z, by fun_prop⟩ := by
      ext z
      simp [fibreLoop, h1]
    rw [h2, circleDegree_comp, ContinuousMap.circleDegree_mul_left,
      ContinuousMap.circleDegree_id, mul_one]
  · have h1 : ∀ z, b z = a (c * (starRingEnd ℂ) z) := fun z ↦ by
      have := congrArg a (LinearIsometryEquiv.congr_fun h z)
      simpa using this
    refine Or.inr ?_
    have h2 : fibreLoop hf b = (fibreLoop hf a).comp
        ⟨fun z ↦ c * (ContinuousMap.id Circle)⁻¹ z, by fun_prop⟩ := by
      ext z
      simp only [fibreLoop, h1, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Circle.coe_mul,
        ContinuousMap.inv_apply, ContinuousMap.id_apply, Circle.coe_inv_eq_conj]
    rw [h2, circleDegree_comp, ContinuousMap.circleDegree_mul_left,
      circleDegree_inv_eq_neg, ContinuousMap.circleDegree_id, mul_neg, mul_one]

omit [VectorBundle ℝ ℂ E] [IsContinuousRiemannianBundle ℂ E] in
/-- Isometries of degree one. -/
theorem exists_degree_eq_one {y : N}
    (h : ∃ a : ℂ ≃ₗᵢ[ℝ] E y, IsUnit (fibreLoop hf a).circleDegree) :
    ∃ a : ℂ ≃ₗᵢ[ℝ] E y, (fibreLoop hf a).circleDegree = 1 := by
  obtain ⟨a, ha⟩ := h
  rcases Int.isUnit_iff.1 ha with h1 | h1
  · exact ⟨a, h1⟩
  · refine ⟨Complex.conjLIE.trans a, ?_⟩
    have h2 : fibreLoop hf (Complex.conjLIE.trans a) = (fibreLoop hf a).comp
        (ContinuousMap.id Circle)⁻¹ := by
      ext z
      simp only [fibreLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply,
        ContinuousMap.inv_apply, ContinuousMap.id_apply, Circle.coe_inv_eq_conj]
    rw [h2, circleDegree_comp, circleDegree_inv_eq_neg,
      ContinuousMap.circleDegree_id, h1]
    norm_num

/-- **Phases that are linear near the zero section.** Let `f` be a map from the nonzero vectors of
the euclidean plane bundle `E` to `S¹` of degree `±1` on the unit circles. There are linear
isometries `L_y : E_y ≅ ℂ`, depending continuously on `y`, and a map `w : E → ℂ` with
`|w(v)| = min(1, |v|)`, `w(v) = L(v)` for `|v| ≤ 1/2` and `w(v) = f(v)` for `|v| ≥ 1`. -/
theorem exists_linear_phase [FirstCountableTopology N]
    (h : ∀ y, ∃ a : ℂ ≃ₗᵢ[ℝ] E y, IsUnit (fibreLoop hf a).circleDegree) :
    ∃ (L : ∀ y, E y ≃ₗᵢ[ℝ] ℂ) (w : TotalSpace ℂ E → ℂ),
      (Continuous fun v : TotalSpace ℂ E ↦ L v.1 v.2) ∧ Continuous w ∧
        (∀ v, ‖w v‖ = min 1 ‖v.2‖) ∧ (∀ v, ‖v.2‖ ≤ 1 / 2 → w v = L v.1 v.2) ∧
          ∀ v, 1 ≤ ‖v.2‖ → w v = f v := by
  choose a ha using fun y ↦ exists_degree_eq_one hf (h y)
  choose c g hcg using fun y ↦ exists_isMeanPhase _ (ha y)
  let L : ∀ y, E y ≃ₗᵢ[ℝ] ℂ := fun y ↦ (a y).symm.trans (rotation (c y))
  let w : TotalSpace ℂ E → ℂ := fun v ↦
    phaseExt (fun z ↦ f ⟨v.1, a v.1 z⟩) (c v.1) (g v.1) ((a v.1).symm v.2)
  -- The formulas hold for all isometries of degree one.
  have key : ∀ (y : N) (b : ℂ ≃ₗᵢ[ℝ] E y) (c' : Circle) (g' : Circle → ℝ),
      (fibreLoop hf b).circleDegree = 1 → IsMeanPhase (fibreLoop hf b) c' g' →
      ∀ z : ℂ, L y (b z) = z * c' ∧
        w ⟨y, b z⟩ = phaseExt (fun z ↦ f ⟨y, b z⟩) c' g' z := by
    intro y b c' g' hb hg' z
    rcases circleDegree_fibreLoop hf (a y) b with ⟨⟨d, hd⟩, -⟩ | h1
    · have h2 : IsMeanPhase (fibreLoop hf b) (d * c y) (fun z ↦ g y (d * z)) := by
        have h3 := (hcg y).rotate d
        have h4 : (fun z ↦ fibreLoop hf (a y) (d * z)) = fibreLoop hf b := by
          ext z
          simp [fibreLoop, hd]
        rwa [h4] at h3
      obtain ⟨rfl, rfl⟩ := hg'.unique h2
      constructor
      · simp only [L, LinearIsometryEquiv.trans_apply, hd, LinearIsometryEquiv.symm_apply_apply,
          rotation_apply, Circle.coe_mul]
        ring
      · simp only [w, hd, LinearIsometryEquiv.symm_apply_apply]
        exact (phaseExt_rotate (γ := fun z ↦ f ⟨y, a y z⟩) d z).symm
    · rw [hb, ha y] at h1
      norm_num at h1
  -- Continuity in a trivialization.
  have hcont : ∀ y₀ : N, ∃ U ∈ 𝓝 y₀,
      ContinuousOn (fun v : TotalSpace ℂ E ↦ L v.1 v.2) (π ℂ E ⁻¹' U) ∧
        ContinuousOn w (π ℂ E ⁻¹' U) := by
    intro y₀
    obtain ⟨e, he, hy₀, hnorm⟩ := exists_orthonormal_trivialization (E := E)
      Complex.orthonormalBasisOneI y₀
    have hb0 : ∀ y ∈ e.baseSet, ∃ b : ℂ ≃ₗᵢ[ℝ] E y, ∀ v : E y, (e ⟨y, v⟩).2 = b.symm v :=
      fun y hy ↦ ⟨LinearIsometryEquiv.symm ⟨e.linearEquivAt ℝ y hy, fun v ↦ hnorm y hy v⟩,
        fun v ↦ rfl⟩
    have : ∀ y, Nonempty (ℂ ≃ₗᵢ[ℝ] E y) := fun y ↦ ⟨a y⟩
    choose! b₀ hb₀ using hb0
    have hb₀' : ∀ y ∈ e.baseSet, ∀ z : ℂ, (⟨y, b₀ y z⟩ : TotalSpace ℂ E) =
        e.toOpenPartialHomeomorph.symm (y, z) := fun y hy z ↦ by
      have h1 : e ⟨y, b₀ y z⟩ = (y, z) := Prod.ext (e.coe_fst (e.mem_source.2 hy))
        ((hb₀ y hy _).trans ((b₀ y).symm_apply_apply z))
      rw [← h1]
      exact (e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hy)).symm
    -- An isometry `s` of `ℂ` for which the degree is one at `y₀`.
    let s : ℂ ≃ₗᵢ[ℝ] ℂ := (a y₀).trans (b₀ y₀).symm
    let b : ∀ y, ℂ ≃ₗᵢ[ℝ] E y := fun y ↦ s.trans (b₀ y)
    have hby₀ : b y₀ = a y₀ := by
      ext z
      simp [b, s]
    have hbc : ContinuousOn (fun p : N × ℂ ↦ (⟨p.1, b p.1 p.2⟩ : TotalSpace ℂ E))
        (e.baseSet ×ˢ univ) := by
      refine ContinuousOn.congr (f := fun p : N × ℂ ↦ e.toOpenPartialHomeomorph.symm (p.1, s p.2))
        ?_ fun p hp ↦ hb₀' p.1 hp.1 _
      have h1 : Continuous fun p : N × ℂ ↦ (p.1, s p.2) :=
        continuous_fst.prodMk (s.continuous.comp continuous_snd)
      refine e.toOpenPartialHomeomorph.continuousOn_symm.comp h1.continuousOn fun p hp ↦ ?_
      exact e.mem_target.2 hp.1
    let V : Set N := {y | y ∈ e.baseSet ∧ (fibreLoop hf (b y)).circleDegree = 1}
    have hV : IsOpen V := by
      have hF : Continuous fun p : e.baseSet × Circle ↦ f ⟨p.1, b p.1 p.2⟩ := by
        have h1 : Continuous fun p : e.baseSet × Circle ↦ ((p.1 : N), (p.2 : ℂ)) :=
          (continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)
        exact hf.comp_continuous (hbc.comp_continuous h1 fun p ↦ ⟨p.1.2, mem_univ _⟩)
          fun p ↦ by simp
      let F : C(e.baseSet × Circle, Circle) := ⟨_, hF⟩
      have h1 : IsOpen {y : e.baseSet | (F.curry y).circleDegree = 1} :=
        (isOpen_discrete ({1} : Set ℤ)).preimage
          (ContinuousMap.continuous_circleDegree.comp F.curry.continuous)
      have h2 : V = Subtype.val '' {y : e.baseSet | (F.curry y).circleDegree = 1} := by
        ext y
        constructor
        · rintro ⟨h3, h4⟩
          exact ⟨⟨y, h3⟩, h4, rfl⟩
        · rintro ⟨⟨y, h3⟩, h4, rfl⟩
          exact ⟨h3, h4⟩
      rw [h2]
      exact e.open_baseSet.isOpenMap_subtype_val _ h1
    choose c' g' hcg' using fun y : V ↦ exists_isMeanPhase _ y.2.2
    have hΓ : ContinuousOn (fun p : V × ℂ ↦ f ⟨p.1, b p.1 p.2⟩) {p | p.2 ≠ 0} :=
      hf.comp (hbc.comp_continuous (f := fun p : V × ℂ ↦ ((p.1 : N), p.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.2.1, mem_univ _⟩).continuousOn fun p hp ↦ by simpa using hp
    obtain ⟨hc₁, hc₂⟩ := continuous_phaseExt hΓ hcg'
    -- The coordinates of a vector.
    let q : π ℂ E ⁻¹' V → V × ℂ := fun v ↦ (⟨v.1.1, v.2⟩, (b v.1.1).symm v.1.2)
    have hq : Continuous q := by
      refine Continuous.prodMk (((FiberBundle.continuous_proj ℂ E).comp
        continuous_subtype_val).subtype_mk _) ?_
      refine Continuous.congr (f := fun v : π ℂ E ⁻¹' V ↦ s.symm (e v.1).2) ?_ fun v ↦ ?_
      · exact s.symm.continuous.comp (continuous_snd.comp (e.continuousOn.comp_continuous
          continuous_subtype_val fun v ↦ e.mem_source.2 v.2.1))
      · change s.symm (e ⟨v.1.1, v.1.2⟩).2 = _
        rw [hb₀ _ v.2.1]
        rfl
    have hbq : ∀ v : π ℂ E ⁻¹' V, b v.1.1 (q v).2 = v.1.2 := fun v ↦
      (b v.1.1).apply_symm_apply _
    refine ⟨V, hV.mem_nhds ⟨hy₀, by rw [hby₀]; exact ha y₀⟩, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun v ↦ (q v).2 * (c' (q v).1 : ℂ)) ?_ fun v ↦ ?_
      · exact (continuous_snd.comp hq).mul
          (continuous_subtype_val.comp (hc₁.comp (continuous_fst.comp hq)))
      · have h1 := (key v.1.1 (b v.1.1) _ _ v.2.2 (hcg' (q v).1) (q v).2).1
        rw [hbq] at h1
        exact h1.symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (hc₂.comp hq) fun v ↦ ?_
      have h1 := (key v.1.1 (b v.1.1) _ _ v.2.2 (hcg' (q v).1) (q v).2).2
      rw [hbq] at h1
      exact h1.symm
  have hcont' : ∀ F : TotalSpace ℂ E → ℂ, (∀ y₀ : N, ∃ U ∈ 𝓝 y₀,
      ContinuousOn F (π ℂ E ⁻¹' U)) → Continuous F := fun F hF ↦ by
    refine continuous_iff_continuousAt.2 fun v ↦ ?_
    obtain ⟨U, hU, h1⟩ := hF v.1
    exact h1.continuousAt ((FiberBundle.continuous_proj ℂ E).continuousAt.preimage_mem_nhds hU)
  refine ⟨L, w, hcont' _ fun y ↦ ?_, hcont' _ fun y ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨U, hU, h1, -⟩ := hcont y
    exact ⟨U, hU, h1⟩
  · obtain ⟨U, hU, -, h1⟩ := hcont y
    exact ⟨U, hU, h1⟩
  · simp only [w]
    rw [norm_phaseExt, LinearIsometryEquiv.norm_map]
  · simp only [w, L]
    rw [phaseExt_of_norm_le (by rwa [LinearIsometryEquiv.norm_map])]
    simp [mul_comm]
  · simp only [w]
    rw [phaseExt_of_one_le (γ := fun z ↦ f ⟨v.1, a v.1 z⟩) (hcg v.1)
      (by rwa [LinearIsometryEquiv.norm_map]), LinearIsometryEquiv.apply_symm_apply]

end Bundle

end TopComb
