import SphericalRips.RipsYdLoop

/-!
# The low-degree homology of `Y_d`, with no further hypotheses

Manuscript, Lemma `lem:monodromy`, Proposition `prop:Yhom` and Theorem `thm:main-conn`, for the
space `Y_d = Q_d ∪_f D_*` of the critical attachment (`SphericalRips.Attach.Yd`, `d = k + 2`).

* **`pentagonLoop_Yd`** (`lem:monodromy`): the attaching map `f` carries the boundary loop
  `V₀ → V₂ → V₄ → V₁ → V₃ → V₀` of the fibre `P_*` over `1` to a loop in `Q_d` whose lift to
  positively oriented frames has frame monodromy a three-cycle of three ring labels.
* **`apexData_Yd`** (`d ≥ 5`): a three-cycle of three apices is a rotation in `G⁺` fixing `P_*`
  pointwise; it relabels the starting frame of the loop by a three-cycle of apex labels, disjoint
  from the ring monodromy, and `f` is `SO(d)`-equivariant.
* **`pentagonFrameData`**: the frame data of `Y_d` for every `d ≥ 3`.
* `secondModelHomology_Yd_uncond`, **`pathConnectedSpace_Yd'`, `isZero_Yd_one_uncond`,
  `exists_Yd_two_int`, `nonempty_Yd_two_zmod_uncond`** (`prop:Yhom`): `Y_d` is path-connected,
  `H₁(Y_d) = 0`, `H₂(Y₃) ≅ ℤ` with image `3ℤ` in `H₂(Y₃, Q₃) ≅ ℤ`, and `H₂(Y_d) ≅ ℤ/2` for every
  `d ≥ 4`.
* `main_conn_Yd_uncond`: Theorem `thm:main-conn` for every `n = k + 1 ≥ 2`, given only the
  homotopy equivalence `VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` just to the right of `r*_n`.
-/

noncomputable section

open Finset Topology Real CategoryTheory TopComb CategoryTheory.Limits TopComb.CriticalSphere
  TopComb.CriticalSphere.RegularFrame TopComb.Rips.Plateau
open scoped RealInnerProductSpace

namespace SphericalRips.Yd

open SphericalRips.Law SphericalRips.Mono SphericalRips.Attach SphericalRips.AttHom
  SphericalRips.Conn

/-! ## Three-cycles up to conjugation -/

section Perm

variable {α : Type} [Fintype α] [DecidableEq α]

theorem isThreeCycle_conj {σ : Equiv.Perm α} (h : σ.IsThreeCycle) (w : Equiv.Perm α) :
    (w⁻¹ * σ⁻¹ * w).IsThreeCycle := by
  have e := Equiv.Perm.cycleType_conj (σ := σ⁻¹) (τ := w⁻¹)
  rw [inv_inv] at e
  change (w⁻¹ * σ⁻¹ * w).cycleType = {3}
  rw [e]; exact h.inv

/-- The conjugate `w⁻¹ σ⁻¹ w` of a three-cycle, as an element of the alternating group. -/
def conjAlt {σ : Equiv.Perm α} (h : σ.IsThreeCycle) (w : Equiv.Perm α) : alternatingGroup α :=
  ⟨w⁻¹ * σ⁻¹ * w, Equiv.Perm.mem_alternatingGroup.mpr (isThreeCycle_conj h w).sign⟩

end Perm

/-! ## The pentagon loop -/

section Loop

variable {k : ℕ} (hk : 1 ≤ k)

variable (k) in
/-- The recovered regular simplices along the boundary loop of the fibre. -/
def recLoop : Path (recA k 0 0) (recA k 4 1) :=
  ((((recP (k := k) (j := 0) (by norm_num)).trans
    ((recP (k := k) (j := 1) (by norm_num)).cast
      (recA_junction (k := k) (j := 0) (by norm_num) : recA k 0 1 = recA k 1 0) rfl)).trans
    ((recP (k := k) (j := 2) (by norm_num)).cast
      (recA_junction (k := k) (j := 1) (by norm_num) : recA k 1 1 = recA k 2 0) rfl)).trans
    ((recP (k := k) (j := 3) (by norm_num)).cast
      (recA_junction (k := k) (j := 2) (by norm_num) : recA k 2 1 = recA k 3 0) rfl)).trans
    ((recP (k := k) (j := 4) (by norm_num)).cast
      (recA_junction (k := k) (j := 3) (by norm_num) : recA k 3 1 = recA k 4 0) rfl)

/-- `f [1, v]` is the regular simplex `A`. -/
def LoopRel (v : sphereIn (pGauge (critData k).inj)) (A : Fin (k + 3) → Eu (k + 2)) : Prop :=
  ∃ h : IsRegU (n := k + 1) A,
    fCrit hk (sPt 1 v) = LabelledSimplex.law (card_fin_vert (k + 1)) (mkLab A h)

theorem loopRel_edge {j : ℕ} (hj : j < 5) (s : unitInterval) :
    LoopRel hk (edgeP k j s) (recP hj s) :=
  ⟨isRegU_recA hj s.2, fCrit_edgePt hk hj s⟩

theorem loopRel_cast {j : ℕ} (hj : j < 5) {x₀ x₁ : sphereIn (pGauge (critData k).inj)}
    {a₀ a₁ : Fin (k + 3) → Eu (k + 2)} (hx : x₀ = edgePt k j 0) (hx' : x₁ = edgePt k j 1)
    (ha : a₀ = recA k j 0) (ha' : a₁ = recA k j 1) (t : unitInterval) :
    LoopRel hk (((edgeP k j).cast hx hx') t) (((recP hj).cast ha ha') t) := by
  rw [Path.cast_coe, Path.cast_coe]; exact loopRel_edge hk hj t

/-- **Along the whole boundary loop, `f [1, ·]` is the recovered regular simplex.** -/
theorem loopRel_loop (t : unitInterval) : LoopRel hk (ydLoop k t) (recLoop k t) := by
  unfold ydLoop recLoop
  refine Path.trans_rel (LoopRel hk) (Path.trans_rel (LoopRel hk) (Path.trans_rel (LoopRel hk)
    (Path.trans_rel (LoopRel hk) (loopRel_edge hk (j := 0) (by norm_num))
      (loopRel_cast hk (j := 1) (by norm_num) _ _ _ _))
    (loopRel_cast hk (j := 2) (by norm_num) _ _ _ _))
    (loopRel_cast hk (j := 3) (by norm_num) _ _ _ _))
    (loopRel_cast hk (j := 4) (by norm_num) _ _ _ _) t

include hk in
theorem isRegU_recLoop (t : unitInterval) : IsRegU (n := k + 1) (recLoop k t) := by
  obtain ⟨h, -⟩ := loopRel_loop hk t; exact h

theorem isRegU_recA00 : IsRegU (n := k + 1) (recA k 0 0) :=
  isRegU_recA (j := 0) (by norm_num) ⟨le_rfl, zero_le_one⟩

variable (k) in
/-- A labelling of the reference simplex making the starting frame positively oriented. -/
def loopPerm : Equiv.Perm (Fin (k + 3)) := (exists_perm_det_frameM (isRegU_recA00 (k := k))).choose

theorem det_loopPerm : (frameM (loopPerm k) ((recLoop k).toContinuousMap 0)).det = 1 := by
  change (frameM (loopPerm k) (recLoop k 0)).det = 1
  rw [Path.source]
  exact (exists_perm_det_frameM (isRegU_recA00 (k := k))).choose_spec

include hk in
/-- **The frame lift of the image of the boundary loop**: positively oriented frames. -/
def loopFrame : C(unitInterval, Rotation (k + 1)) :=
  liftRot (loopPerm k) (recLoop k).toContinuousMap (isRegU_recLoop hk) det_loopPerm

theorem loopFrame_apply (t : unitInterval) :
    ((loopFrame hk t : Rotation (k + 1)) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) =
      frameM (loopPerm k) (recLoop k t) := rfl

/-- **Lemma `lem:monodromy` for `Y_d`**: the image under the attaching map `f` of the boundary
loop of the fibre of `D_*` over `1` lifts to positively oriented frames with frame monodromy the
three-cycle `π⁻¹ σ⁻¹ π` of three ring labels. -/
def pentagonLoop_Yd : YdPentagonLoop k hk where
  base := edgePt k 0 0
  loop := ydLoop k
  frame := loopFrame hk
  mono := conjAlt (ringSigma_isThreeCycle (k := k)) (loopPerm k)
  isThreeCycle := isThreeCycle_conj (ringSigma_isThreeCycle (k := k)) (loopPerm k)
  lifts t := by
    change _ = eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
      (pGauge_pRep _) (isAttachment_Yd' hk) (1, ydLoop k t))
    rw [eQY_attachSphereMap]
    obtain ⟨h, hr⟩ := loopRel_loop hk t
    rw [hr]
    exact qmk_eq_law h (loopFrame hk t) rfl
  endpoint := by
    apply Subtype.ext
    change frameM (loopPerm k) (recLoop k 1) =
      frameM (loopPerm k) (recLoop k 0) * frameMatrix (reference (k + 1)) (reference (k + 1))
        ((loopPerm k)⁻¹ * (ringSigma k)⁻¹ * loopPerm k)
    rw [Path.source, Path.target, recA_close]
    exact frameM_comp_perm (loopPerm k) isRegU_recA00 (ringSigma k)

theorem pentagonLoop_Yd_frame_zero :
    (((pentagonLoop_Yd hk).frame 0 : Rotation (k + 1)) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) =
      frameM (loopPerm k) (recA k 0 0) := by
  change frameM (loopPerm k) (recLoop k 0) = _
  rw [Path.source]

end Loop

/-! ## The apex rotation -/

section Apex

variable {k : ℕ} (hk3 : 3 ≤ k)

/-- The three-cycle `(0 1 2)` of the first three apices. -/
def apexPe : Equiv.Perm (Fin k) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩

theorem apexPe_isThreeCycle : (apexPe hk3).IsThreeCycle :=
  Equiv.Perm.isThreeCycle_swap_mul_swap_same (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff])

theorem apexPe_inv : (apexPe hk3)⁻¹ =
    Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  simp [apexPe, mul_inv_rev, Equiv.swap_inv]

theorem exists_apexRot : ∃ g : SOg (k + 2),
    rot (k + 2) g = (critSymmEquiv k (1, apexPe hk3) : OrthEu (k + 2)) :=
  exists_rot_eq (mem_symmGroupPlus.mp
    (critSymm_threeCycle_mem_plus k (apexPe_isThreeCycle hk3)).1).2

/-- **The apex rotation**: the rotation of `X^*_d` permuting three apices cyclically and fixing
the ring and the other apices; it lies in `G⁺`. -/
def apexRot : attGrp (critM k) :=
  ⟨(exists_apexRot hk3).choose, by
    rw [mem_attGrp, (exists_apexRot hk3).choose_spec]
    exact (critSymmEquiv k (1, apexPe hk3)).2⟩

/-- The relabelling of `X^*_d` by the apex rotation. -/
abbrev apexψ : Equiv.Perm (CIdx k) := critPerm k (1, apexPe hk3)

theorem rot_apexRot (I : CIdx k) :
    rot (k + 2) (apexRot hk3) (critM k I) = critM k (apexψ hk3 I) := by
  change rot (k + 2) (exists_apexRot hk3).choose (critM k I) = _
  rw [(exists_apexRot hk3).choose_spec, critSymmEquiv_apply]

theorem attPerm_apexRot : attPerm (critM_injective k) (apexRot hk3) = apexψ hk3 :=
  Equiv.ext fun I => critM_injective k (by
    rw [← rot_attPerm (critM_injective k) (apexRot hk3) I, rot_apexRot])

theorem apexψ_inl (a : ZMod 5) : apexψ hk3 (.inl a) = .inl a := by
  rw [critPerm_inl, dihedralFun_one]

theorem apexψ_symm : (apexψ hk3).symm = critPerm k (1, (apexPe hk3)⁻¹) := by
  rw [← Equiv.Perm.inv_def, ← map_inv, Prod.inv_mk, inv_one]

theorem apexψ_symm_inl (a : ZMod 5) : (apexψ hk3).symm (.inl a) = .inl a := by
  rw [apexψ_symm, critPerm_inl, dihedralFun_one]

theorem apexψ_symm_inr (j : Fin k) : (apexψ hk3).symm (.inr j) = .inr ((apexPe hk3)⁻¹ j) := by
  rw [apexψ_symm, critPerm_inr]

/-- **The apex rotation fixes `P_*` pointwise.** -/
theorem apexRot_fix (v : plane (critM k)) : pRep (critM_injective k) (apexRot hk3) v = v := by
  apply Subtype.ext
  funext I
  rw [coe_pRep_apply, permL_apply, attPerm_apexRot]
  rcases I with a | j
  · rw [apexψ_symm_inl]
  · rw [apexψ_symm_inr, plane_apex_eq_zero k v.2, plane_apex_eq_zero k v.2]

theorem ctr_apexψ (I : CIdx k) : ctr (critData k).inj ((apexψ hk3).symm I) =
    ctr (critData k).inj I := by
  have := congrFun (permL_ctr (critData k).inj (apexRot hk3)) I
  rwa [permL_apply, attPerm_apexRot] at this

theorem vtxW_apexψ (I : CIdx k) : vtxW k 0 ((apexψ hk3).symm I) = vtxW k 0 I := by
  rcases I with a | j
  · rw [apexψ_symm_inl]
  · rw [apexψ_symm_inr]
    have h := plane_apex_eq_zero k (sub_ctr_mem k (vtxW_balanced k 0))
    have h1 := h ((apexPe hk3)⁻¹ j)
    have h2 := h j
    simp only [Pi.sub_apply, sub_eq_zero] at h1 h2
    rw [h1, h2]
    have := ctr_apexψ hk3 (.inr j)
    rwa [apexψ_symm_inr] at this

theorem apexψ_rz (z : ZMod 5) (I : CIdx k) : apexψ hk3 (rz k z I) = rz k z (apexψ hk3 I) := by
  rcases I with a | j
  · by_cases h : a = z
    · subst h; simp [rz, dihedralFun_one]
    · simp [rz, dihedralFun_one, h]
  · simp [rz, critPerm_inr]

/-- The relabelling of the tuple labels by the apex rotation. -/
def apexψ' : Equiv.Perm (Fin (k + 5)) := (εk k).trans ((apexψ hk3).trans (εk k).symm)

theorem rot_xz (z : ZMod 5) :
    (fun i => rotationIsometry (n := k + 1) (apexRot hk3 : SOg (k + 2)) (xz k z i)) =
      fun i => xz k z (apexψ' hk3 i) := by
  funext i
  rw [rotationIsometry_eq, xz, rot_apexRot, apexψ_rz]
  simp [xz, apexψ']

/-- The relabelling of the apex colours by the apex rotation. -/
def apexZeta : Equiv.Perm (Fin (k + 3)) :=
  Equiv.swap (apexC k ⟨0, by omega⟩) (apexC k ⟨2, by omega⟩) *
    Equiv.swap (apexC k ⟨0, by omega⟩) (apexC k ⟨1, by omega⟩)

theorem apexZeta_apexC (j : Fin k) :
    apexZeta hk3 (apexC k j) = apexC k ((apexPe hk3)⁻¹ j) := by
  rw [apexPe_inv, apexZeta, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    (apexC_injective k).swap_apply, (apexC_injective k).swap_apply]

theorem apexZeta_ringC (c : Fin 3) : apexZeta hk3 (ringC k c) = ringC k c := by
  rw [apexZeta, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (ringC_ne_apexC k _ _) (ringC_ne_apexC k _ _),
    Equiv.swap_apply_of_ne_of_ne (ringC_ne_apexC k _ _) (ringC_ne_apexC k _ _)]

theorem apexZeta_isThreeCycle : (apexZeta hk3).IsThreeCycle := by
  refine Equiv.Perm.isThreeCycle_swap_mul_swap_same ?_ ?_ ?_ <;>
    exact fun e => absurd ((apexC_injective k) e) (by simp [Fin.ext_iff])

theorem disjoint_apexZeta_ringSigma : (apexZeta hk3).Disjoint (ringSigma k) := by
  intro x
  by_cases hx : (x : ℕ) < 3
  · left
    have hne : ∀ j : Fin k, x ≠ apexC k j := fun j e => by
      rw [e] at hx; simp [apexC] at hx
    rw [apexZeta, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
      Equiv.swap_apply_of_ne_of_ne (hne _) (hne _)]
  · right
    have hne : ∀ c : Fin 3, x ≠ ringC k c := fun c e => by
      rw [e] at hx; exact hx (by simp [ringC])
    rw [ringSigma, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne _) (hne _),
      Equiv.swap_apply_of_ne_of_ne (hne _) (hne _)]

/-- **The apex rotation relabels the starting recovered simplex by the apex three-cycle.** -/
theorem rot_recA00 :
    (fun c => rotationIsometry (n := k + 1) (apexRot hk3 : SOg (k + 2)) (recA k 0 0 c)) =
      recA k 0 0 ∘ (apexZeta hk3).symm := by
  have hp := isBal_pw k 0 (s := 0) ⟨le_rfl, zero_le_one⟩
  have hc := sptCol_edge k (j := 0) (by norm_num) (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [recA, ← recVec_iso _ hp hc, rot_xz, recVec_reindex]
  have hpw : (fun i => pw k 0 0 ((apexψ' hk3).symm i)) = pw k 0 0 := by
    funext i
    simp only [pw, edgeWt_at_zero, apexψ', Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
    exact vtxW_apexψ hk3 _
  have hcol : (fun i => tupCol k 0 ((apexψ' hk3).symm i)) =
      fun i => apexZeta hk3 (tupCol k 0 i) := by
    funext i
    simp only [tupCol, apexψ', Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rcases εk k i with a | j
    · rw [apexψ_symm_inl]; simp only [edgeCol, Sum.elim_inl]; rw [apexZeta_ringC]
    · rw [apexψ_symm_inr]; simp only [edgeCol, Sum.elim_inr]; rw [apexZeta_apexC]
  rw [hpw, hcol]
  exact recVec_perm (apexZeta hk3) fun _ _ => rfl

variable {hk : 1 ≤ k}

/-- **The apex data of `Y_d`, `d ≥ 5`** (proof of `prop:Yhom` for `d = 5, 6`). -/
def apexData_Yd : YdApexData hk (pentagonLoop_Yd hk) where
  rot := apexRot hk3
  rot_fix := apexRot_fix hk3
  rotPath := PathConnectedSpace.somePath _ _
  equivariant := eQY_attachSphereMap_mul hk
  apexMono := conjAlt (apexZeta_isThreeCycle hk3) (loopPerm k)
  apexMono_isThreeCycle := isThreeCycle_conj (apexZeta_isThreeCycle hk3) (loopPerm k)
  disjoint := by
    have h := ((disjoint_apexZeta_ringSigma hk3).inv_left.inv_right).conj (loopPerm k)⁻¹
    rwa [inv_inv] at h
  apex := by
    apply Subtype.ext
    change (apexRot hk3 : SOg (k + 2)).1 * ((pentagonLoop_Yd hk).frame 0).1 =
      ((pentagonLoop_Yd hk).frame 0).1 * frameMatrix (reference (k + 1)) (reference (k + 1))
        ((loopPerm k)⁻¹ * (apexZeta hk3)⁻¹ * loopPerm k)
    rw [pentagonLoop_Yd_frame_zero, rot_mul_frameM (loopPerm k) isRegU_recA00, rot_recA00]
    exact frameM_comp_perm (loopPerm k) isRegU_recA00 (apexZeta hk3)

end Apex

/-! ## The homology of `Y_d` -/

section Hom

variable {k : ℕ} (hk : 1 ≤ k)

variable (k) in
/-- **The frame data of `Y_d`**: the pentagon loop of `lem:monodromy`, and the apex data for
`d = 5, 6`. -/
def pentagonFrameData : PentagonFrameData k hk where
  loop := pentagonLoop_Yd hk
  apexData h := apexData_Yd (hk := hk) (by omega)

/-- **Proposition `prop:Yhom` for `Y_d`, every `d ≥ 3`**: `Y_d` is compact, Hausdorff, nonempty
and path-connected, `H₁(Y_d) = 0`, `H₂(Y₃) ≅ ℤ` and `H₂(Y_d) ≅ ℤ/2` for `d ≥ 4`. -/
theorem secondModelHomology_Yd_uncond : SecondModelHomology (k + 1) (Yd hk) :=
  secondModelHomology_Yd hk (pentagonFrameData k hk)

/-- **`Y_d` is path-connected.** -/
theorem pathConnectedSpace_Yd' : PathConnectedSpace (Yd hk) := inferInstance

/-- **`H₁(Y_d) = 0`** (`prop:Yhom`). -/
theorem isZero_Yd_one_uncond : IsZero (Hs (TopCat.of (Yd hk)) 1) :=
  isZero_Yd_one hk (pentagonFrameData k hk)

/-- **`H₂(Y₃) ≅ ℤ`, with image `3ℤ` in `H₂(Y₃, Q₃) ≅ ℤ`** (`prop:Yhom`, `d = 3`): there is an
isomorphism `e : H₂(Y₃) ≅ ℤ` such that the image of `y` in `H₂(Y₃, Q₃) ≅ ℤ` is `3 · e y`. -/
theorem exists_Yd_two_int :
    ∃ e : Hs (TopCat.of (Yd (k := 1) le_rfl)) 2 ≃+ ℤ, ∀ y,
      attachTopEquivInt (attGrp (critM 1)) (pRep (critM_injective 1)) (pGauge_pRep _)
        (isDiskGauge_pGauge _ (critM_hasIntPt 1)) (isAttachment_Yd' le_rfl) det_pRep_pos_one
        (attachRelMap (degreeEquiv (finrank_plane_eq 1) _ y)) = 3 * e y :=
  exists_attachHTwoEquivInt (isDiskGauge_pGauge _ (critM_hasIntPt 1)) (finrank_plane_eq 1)
    (pentagonLoop_Yd le_rfl) det_pRep_pos_one

/-- **`H₂(Y_d) ≅ ℤ/2` for every `d ≥ 4`** (`prop:Yhom`: `d = 4`, `d = 5, 6` and `d ≥ 7`). -/
theorem nonempty_Yd_two_zmod_uncond (hk2 : 2 ≤ k) :
    Nonempty (Hs (TopCat.of (Yd hk)) 2 ≃+ ZMod 2) :=
  nonempty_Yd_two_zmod hk (pentagonFrameData k hk) (by omega)

/-- **Theorem `thm:main-conn`** for every `n = k + 1 ≥ 2`, given the homotopy equivalence
`VR(Sⁿ; r) ≃ Sⁿ ∗ Y_d` just to the right of `r*_n` (`RightOfRStar`). -/
theorem main_conn_Yd_uncond (hR : RightOfRStar (k + 1) (Yd hk)) :
    ∃ ε > 0,
      (∀ (r : ℝ) (h0 : 0 < r), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        conn (VRSphere (k + 1) r h0) = (((plateauConn (k + 1) : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ (r : ℝ) (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        conn (VRSphere (k + 1) r h0) = (((k + 1 + 2 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ i, 1 ≤ i → i ≤ k + 1 + 2 → IsZero (Hz (VRSphere (k + 1) r h0) i)) ∧
        (k + 1 = 2 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ℤ)) ∧
        (3 ≤ k + 1 → Nonempty (Hz (VRSphere (k + 1) r h0) (k + 1 + 3) ≃+ ZMod 2))) ∧
      (∀ (r r' : ℝ) (h0 : 0 < r) (h0' : 0 < r'), zeta (k + 1) < r → r ≤ rStar (k + 1) →
        rStar (k + 1) < r' → r' < rStar (k + 1) + ε →
        IsEmpty (ContinuousMap.HomotopyEquiv (VRSphere (k + 1) r h0) (VRSphere (k + 1) r' h0'))) :=
  main_conn_Yd hk hR (pentagonFrameData k hk)

end Hom

end SphericalRips.Yd
