module

public import TopComb.PLTop.DisjSurgery
public import TopComb.PLTop.Surgery.SAsm

@[expose] public section

/-!
# Disjunction in a convex open set: the surgery of a middle step

`exists_surg_sub` is `TopComb.DisjData.StepPre.exists_surg` with one more property of the regular
neighbourhood `U` of the disk: it lies in a given open set `W` that contains the disk. The proof is
that of the theorem named above, where `U` is chosen with finitely many properties that hold for all
small neighbourhoods. The private lemmas are copies of private lemmas of
`TopComb.PLTop.DisjSurgery`.
-/

noncomputable section

open Set Filter Topology Module Finset TopComb TopComb.DisjData

namespace TopComb.TolerantTverberg.Dimension

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  {S : D.StepPre i hi g δ wX wY AX AY}

/-- A closed ball of `ℝ^n` for the sup metric is a convex polyhedron (a box). -/
private theorem isConvexPolyhedron_closedBall {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    TauCeti.IsConvexPolyhedron (Metric.closedBall x ρ) := by
  let e : Fin n ⊕ Fin n → (Fin n → ℝ) →ᴬ[ℝ] ℝ := Sum.elim
    (fun j => (ContinuousLinearMap.proj j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin n → ℝ) (x j + ρ))
    (fun j => ContinuousAffineMap.const ℝ (Fin n → ℝ) (x j - ρ) -
      (ContinuousLinearMap.proj j).toContinuousAffineMap)
  convert TauCeti.isConvexPolyhedron_setOf_forall e using 1
  ext z
  simp only [Metric.mem_closedBall, dist_pi_le_iff hρ, Real.dist_eq, abs_le,
    neg_le_sub_iff_le_add, tsub_le_iff_right, Sum.forall, Sum.elim_inl,
    ContinuousAffineMap.coe_sub, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousAffineMap.coe_const, Pi.sub_apply, ContinuousLinearMap.proj_apply,
    Function.const_apply, zero_add, Sum.elim_inr, mem_ofPred_eq, e]
  exact ⟨fun h => ⟨fun j => by linarith [(h j).2], fun j => (h j).1⟩,
    fun h j => ⟨h.2 j, by linarith [h.1 j]⟩⟩

/-- An affine subspace of `ℝ^d` is a convex polyhedron: a fibre of a linear map whose kernel is
its direction. -/
private theorem isConvexPolyhedron_mk' (X : Fin d → ℝ) (V : Submodule ℝ (Fin d → ℝ)) :
    TauCeti.IsConvexPolyhedron (AffineSubspace.mk' X V : Set (Fin d → ℝ)) := by
  let T : (Fin d → ℝ) →ₗ[ℝ] Fin (finrank ℝ ((Fin d → ℝ) ⧸ V)) → ℝ :=
    (Module.finBasis ℝ ((Fin d → ℝ) ⧸ V)).equivFun.toLinearMap ∘ₗ V.mkQ
  have hker : LinearMap.ker T = V := by
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  convert (isConvexPolyhedron_closedBall (T X) le_rfl).preimage
    (LinearMap.toContinuousLinearMap T).toContinuousAffineMap using 1
  ext z
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', Metric.closedBall_zero, Set.mem_preimage,
    mem_singleton_iff]
  change z -ᵥ X ∈ V ↔ T z = T X
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker, vsub_eq_sub]

/-- A linear endomorphism with positive determinant is bijective. -/
private theorem bijective_of_det_pos {n : ℕ} {T : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hT : 0 < LinearMap.det T) : Function.Bijective T :=
  (Module.End.isUnit_iff T).1 ((LinearMap.isUnit_iff_isUnit_det T).2 (isUnit_iff_ne_zero.2 hT.ne'))

/-- An affine map that agrees, near an interior point of the cube, with a map injective on the
cube has injective linear part. -/
private theorem injective_linear_of_injOn {k : ℕ} {f : (Fin k → ℝ) → Fin d → ℝ}
    {A : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ} {w : Fin k → ℝ} (hf : InjOn f (unitCube k))
    (hw : w ∈ interior (unitCube k)) (hA : ∀ᶠ v in 𝓝 w, f v = A v) :
    Function.Injective A.linear := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hlim : Tendsto (fun t : ℝ => t • v + w) (𝓝 0) (𝓝 w) :=
    ((continuous_id.smul continuous_const).add continuous_const).tendsto' _ _ (by simp)
  have hI : ∀ᶠ v in 𝓝 w, v ∈ unitCube k := mem_interior_iff_mem_nhds.1 hw
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (hI.and hA))
  have ht : dist (ε / 2) 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨hmem, heq⟩ := hball ht
  have h1 : f ((ε / 2) • v + w) = f w := by
    rw [heq, hA.self_of_nhds, ← vadd_eq_add, AffineMap.map_vadd, map_smul, hv, smul_zero,
      zero_vadd]
  have h2 := hf hmem (interior_subset hw) h1
  rw [add_eq_right, smul_eq_zero] at h2
  exact h2.resolve_left (half_pos hε).ne'

/-- The sheet `A_F^X = J^X_{i+1} ∘ R⁺_X` has the range of `J^X_{i+1}`. -/
private theorem loc_range_AFX (L : S.Loc) :
    LinearMap.range L.AFX.linear = LinearMap.range (D.JX ⟨i + 1, hi⟩).2 := by
  rw [L.AFX_lin]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RXp).2)

private theorem loc_range_AFY (L : S.Loc) :
    LinearMap.range L.AFY.linear = LinearMap.range (D.JY ⟨i + 1, hi⟩).2 := by
  rw [L.AFY_lin]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RYp).2)

/-- The two sheets at `X` are transverse. -/
private theorem loc_sup_X (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY) :
    LinearMap.range L.AFX.linear ⊔ LinearMap.range L.AGX.linear = ⊤ := by
  rw [(loc_range_AFX L), L.AGX_lin, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RXm).2), sup_comm]
  exact hδ.sup_X hi

private theorem loc_sup_Y (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY) :
    LinearMap.range L.AFY.linear ⊔ LinearMap.range L.AGY.linear = ⊤ := by
  rw [(loc_range_AFY L), L.AGY_lin, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RYm).2), sup_comm]
  exact hδ.sup_Y hi

/-- **The signs of the new ball** from the last clause of the surgery lemma: merging the
sheets at `X` (`exists_sheetSign_merge`) multiplies the old sign by `intOr`, the same factor at `X`
and `Y`. -/
private theorem loc_sign_new (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY)
    {AX' AY' : (Fin (D.qq (i + 1)) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    {αX αY : (Fin (D.qq (i + 1)) → ℝ) →ₗ[ℝ] Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ}
    {βX βY : (Fin (D.qq (i + 1)) → ℝ) →ₗ[ℝ] Fin (D.qq i) → ℝ}
    (hXα : AX'.linear = L.AFX.linear ∘ₗ αX) (hXβ : AX'.linear = L.AGX.linear ∘ₗ βX)
    (hYα : AY'.linear = L.AFY.linear ∘ₗ αY) (hYβ : AY'.linear = L.AGY.linear ∘ₗ βY)
    (hor : intOr L.AFX.linear L.AGX.linear αX βX = intOr L.AFY.linear L.AGY.linear αY βY)
    (hinj : Function.Injective AX'.linear) :
    D.sigX (i + 1) AX' = -D.sigY (i + 1) AY' ∧ D.sigX (i + 1) AX' ≠ 0 := by
  have hk : D.qq (i + 1) + d = D.qq i + (#(D.σ ⟨i + 1, hi⟩) - 1) := by
    have h1 := D.qq_succ i hi
    have h2 := D.card_σ ⟨i + 1, hi⟩
    omega
  obtain ⟨c, hc, hm⟩ := exists_sheetSign_merge (d := d) (#(D.σ ⟨i + 1, hi⟩) - 1) (D.qq i)
    (D.qq (i + 1)) (((List.ofFn D.JX).drop (i + 1 + 1)).map Sigma.fst)
  have hns : ((List.ofFn D.JY).drop (i + 1 + 1)).map Sigma.fst =
      ((List.ofFn D.JX).drop (i + 1 + 1)).map Sigma.fst := by
    rw [List.map_drop, List.map_drop, List.map_ofFn, List.map_ofFn]
    rfl
  have eX := hm L.AFX.linear L.AGX.linear αX βX _ rfl (hXα.symm.trans hXβ) (loc_sup_X L hδ) hk
  have eY := hm L.AFY.linear L.AGY.linear αY βY _ hns (hYα.symm.trans hYβ) (loc_sup_Y L hδ) hk
  rw [← hXα, L.sheetSign_X] at eX
  rw [← hYα, L.sheetSign_Y, ← hor] at eY
  change D.sigX i AX * _ = c * D.sigX (i + 1) AX' at eX
  change D.sigY i AY * _ = c * D.sigY (i + 1) AY' at eY
  have hι := intOr_eq_one_or (hXα.symm.trans hXβ) (loc_sup_X L hδ) hk (hXα ▸ hinj)
  have h1 := hδ.sign_eq
  have h2 := hδ.sign_ne
  rcases hc with rfl | rfl <;> rcases hι with h | h <;> rw [h] at eX eY <;> constructor <;> omega

/-- **The surgery of a middle step** with the regular neighbourhood `U = {h ≤ 0}` in a given open
neighbourhood `W` of the disk. -/
theorem exists_surg_sub (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    (hi2 : i + 2 < r) (L : S.Loc) (Pr : S.Probe L) {W : Set (Fin d → ℝ)} (hW : IsOpen W)
    (hSW : S.disk ⊆ W) : ∃ M : S.Surg L.ρ₁, {z | M.h z ≤ 0} ⊆ W := by
  -- the dimensions `p = d_{i+1}`, `q = qᵢ`, `k = q_{i+1}`
  have hσ := D.card_σ ⟨i + 1, hi⟩
  have hqs := D.qq_succ i hi
  have hp2 : #(D.σ ⟨i + 1, hi⟩) - 1 + 2 ≤ d := by have := D.le_sub_two ⟨i + 1, hi⟩; omega
  have hq2 : D.qq i + 2 ≤ d := D.qq_add_two_le i (by omega)
  have hk2 : 2 ≤ D.qq (i + 1) := D.two_le_qq (i + 1) (by omega)
  -- C3(b): the regular neighbourhood `U = {h ≤ 0}`, inside the thin neighbourhoods for `ρ₁`
  obtain ⟨h, hPL, hball, hint, hdisk, ⟨⟨⟨hTs, hTf⟩, hTc, hTm⟩, hUW⟩, hbF, hbG, -⟩ :=
    exists_regNbhd S.disk_cone (S.F_pl hg) (S.G_pl hδ) ⟨1, le_rfl, S.arc_p⟩
      ⟨1, le_rfl, S.arc_m⟩ S.arc_p_sub S.arc_m_sub (m := fun _ : Bool => D.qq (i + 1))
      (pr := fun b w => cond b (Pr.gX w) (Pr.gY w))
      (fun b => by cases b <;> exact isPiecewiseAffineOn_affineMap _ _)
      (fun b => by
        cases b
        exacts [⟨0, zero_le_one, Pr.gY_disk.2⟩, ⟨0, zero_le_one, Pr.gX_disk.2⟩])
      (fun b => by cases b; exacts [Pr.gY_disk.1, Pr.gX_disk.1])
      ((((S.thin_space L.ρ₁ L.ρ₁_pos).and S.thin_face).and
        (S.thin_coin.and (S.thin_meet L.ρ₁ L.ρ₁_pos))).and
        (eventually_smallSets_subset.2 (hW.mem_nhdsSet.2 hSW)))
  have hhc : Continuous h := continuousOn_univ.1 hPL.continuousOn
  have hX0 : h D.X < 0 := hdisk S.X_mem
  have hY0 : h D.Y < 0 := hdisk S.Y_mem
  have hbG' : IsPLBall _ {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} := hbG.1
  have hGc : IsCompact (S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0}) :=
    hbG'.isCompact.image_of_continuousOn ((S.G_pl hδ).continuousOn.mono fun _ hv => hv.1)
  have hXG : D.X ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} :=
    ⟨S.uXm, ⟨interior_subset S.uXm_mem, by rw [S.G_uXm hδ]; exact hX0.le⟩, S.G_uXm hδ⟩
  have hYG : D.Y ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} :=
    ⟨S.uYm, ⟨interior_subset S.uYm_mem, by rw [S.G_uYm hδ]; exact hY0.le⟩, S.G_uYm hδ⟩
  -- the affine sheets along the two components
  obtain ⟨c₀, hc₀, hcX, hcY⟩ := D.exists_sheetSign
  have hJX : Function.Injective (D.JX ⟨i + 1, hi⟩).2 := sheetSign_ne_zero_injective
    (by rw [hcX]; rcases hc₀ with rfl | rfl <;> norm_num) (List.mem_ofFn.2 ⟨_, rfl⟩)
  have hJY : Function.Injective (D.JY ⟨i + 1, hi⟩).2 := sheetSign_ne_zero_injective
    (by rw [hcY]; rcases hc₀ with rfl | rfl <;> norm_num) (List.mem_ofFn.2 ⟨_, rfl⟩)
  have hAFX : Function.Injective L.AFX.linear := by
    rw [L.AFX_lin]
    exact hJX.comp (bijective_of_det_pos S.det_RXp).1
  have hAFY : Function.Injective L.AFY.linear := by
    rw [L.AFY_lin]
    exact hJY.comp (bijective_of_det_pos S.det_RYp).1
  have hAGX : Function.Injective L.AGX.linear := by
    rw [L.AGX_lin]
    exact hδ.injective_X.comp (bijective_of_det_pos S.det_RXm).1
  have hAGY : Function.Injective L.AGY.linear := by
    rw [L.AGY_lin]
    exact hδ.injective_Y.comp (bijective_of_det_pos S.det_RYm).1
  -- the Whitney circle: its cone, and its directions at `X` and `Y`
  have hrangeGX : LinearMap.range L.AGX.linear = LinearMap.range AX.linear := by
    rw [L.AGX_lin]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RXm).2)
  have hrangeGY : LinearMap.range L.AGY.linear = LinearMap.range AY.linear := by
    rw [L.AGY_lin]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RYm).2)
  have hdirpX : L.AFX.linear (S.uYp - S.uXp) ∉ LinearMap.range L.AGX.linear := by
    rw [hrangeGX, L.AFX_lin]
    exact S.dir_pX
  have hdirpY : L.AFY.linear (S.uYp - S.uXp) ∉ LinearMap.range L.AGY.linear := by
    rw [hrangeGY, L.AFY_lin]
    exact S.dir_pY
  have hdirmX : L.AGX.linear (S.uYm - S.uXm) ∉ LinearMap.range L.AFX.linear := by
    rw [(loc_range_AFX L), L.AGX_lin]
    exact S.dir_mX
  have hdirmY : L.AGY.linear (S.uYm - S.uXm) ∉ LinearMap.range L.AFY.linear := by
    rw [(loc_range_AFY L), L.AGY_lin]
    exact S.dir_mY
  obtain ⟨c, hcd, hcG, hpc⟩ := S.circle_apex
  have hcone : coneOver c (S.F '' segment ℝ S.uXp S.uYp ∪ S.G '' segment ℝ S.uXm S.uYm) ⊆
      {z | h z < 0} := hcd.trans hdisk
  have hcone' : ∀ x ∈ S.F '' segment ℝ S.uXp S.uYp ∪ S.G '' segment ℝ S.uXm S.uYm,
      ∀ r ∈ Ioc (0 : ℝ) 1, x + r • (c - x) ∉ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} :=
    fun x hx r hr ⟨v, hv, he⟩ => hcG x hx r hr ⟨v, hv.1, he⟩
  -- the background: the faces of `K`, `Z = g`, `W = |K| \ Tp(b_F)`
  have hgp := (isStrongGP_iff_gpOn D.K g).1 hg.sgp
  have hrel : GPRel {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} S.F
      (fun ρ : D.K.faces => face (ρ : Finset (Fin (D.N + 1))))
      (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1) g
      (D.K.space \ S.Tp '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}) :=
    gpRel_of_gpOn S.Tp_pl (Function.LeftInverse.injective S.Tpinv_Tp) disjoint_sdiff_left
      (hgp.mono (subset_univ _)) ⟨D.σ ⟨i + 1, hi⟩, D.exact.1 _⟩
      (fun _ ⟨u, hu, hTu⟩ => hTu ▸ openFace_subset_face _ (S.Tp_sub ⟨u, hu.1, rfl⟩)) rfl
  -- the polyhedron `Q`
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Fin d → ℝ), Q =
      ((AffineSubspace.mk' D.X (D.VX ⟨i + 1, hi⟩) : Set (Fin d → ℝ)) ∩
        Metric.closedBall D.X L.ρ₁ ∩ {z | h z ≤ 0}) ∪
      ((AffineSubspace.mk' D.Y (D.VY ⟨i + 1, hi⟩) : Set (Fin d → ℝ)) ∩
        Metric.closedBall D.Y L.ρ₁ ∩ {z | h z ≤ 0}) := ⟨_, rfl⟩
  have hQpoly : IsPolyhedron Q := by
    rw [hQ]
    refine IsPolyhedron.union ?_ ?_ <;>
      exact (isPolyhedron_of_isConvexPolyhedron ((isConvexPolyhedron_mk' _ _).inter
        (isConvexPolyhedron_closedBall _ L.ρ₁_pos.le))).inter_sublevel
        (hPL.mono (subset_univ _)) 0
  have hQcpt : IsCompact Q := by
    refine ((isCompact_closedBall D.X L.ρ₁).union
      (isCompact_closedBall D.Y L.ρ₁)).of_isClosed_subset hQpoly.isClosed ?_
    rw [hQ]
    exact union_subset_union (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)
  have hQU : Q ⊆ {z | h z ≤ 0} := by
    rw [hQ]
    exact union_subset (fun _ hz => hz.2) (fun _ hz => hz.2)
  have hQdim : DimLE Q ((d : ℤ) - (#(D.σ ⟨i + 1, hi⟩) - 1 : ℕ)) := by
    rw [hQ]
    apply DimLE.union
    · refine dimLE_of_subset (inter_subset_left.trans inter_subset_left) ?_
      have := D.finrank_VX ⟨i + 1, hi⟩
      rw [AffineSubspace.direction_mk']
      omega
    · refine dimLE_of_subset (inter_subset_left.trans inter_subset_left) ?_
      have := D.finrank_VY ⟨i + 1, hi⟩
      rw [AffineSubspace.direction_mk']
      omega
  have hFQ : S.F '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} ∩ Q ⊆ {D.X, D.Y} := by
    rw [hQ]
    rintro _ ⟨⟨u, hu, rfl⟩, (⟨⟨hzV, hzB⟩, -⟩ | ⟨⟨hzV, hzB⟩, -⟩)⟩
    · have hs := L.sheet_X ⟨i + 1, hi⟩ (S.Tp u)
        (openFace_subset_face _ (S.Tp_sub ⟨u, hu.1, rfl⟩))
        ((Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt)
      rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      rw [AffineSubspace.mem_mk'] at hs
      have h0 := Submodule.mem_inf.2 ⟨hzV, hs⟩
      rw [D.VX_inf, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h0
      exact Or.inl h0
    · have hs := L.sheet_Y ⟨i + 1, hi⟩ (S.Tp u)
        (openFace_subset_face _ (S.Tp_sub ⟨u, hu.1, rfl⟩))
        ((Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt)
      rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      rw [AffineSubspace.mem_mk'] at hs
      have h0 := Submodule.mem_inf.2 ⟨hzV, hs⟩
      rw [D.VY_inf, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h0
      exact Or.inr h0
  -- near `X` and `Y`, `Q` lies in the affine `G`-sheet
  have hQX : ∀ z ∈ Q, dist z D.X < L.ρ₂ → z - D.X ∈ LinearMap.range L.AGX.linear := by
    intro z hz hd
    rw [hQ] at hz
    rcases hz with ⟨⟨hzV, -⟩, -⟩ | ⟨⟨-, hzB⟩, -⟩
    · rw [hrangeGX]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
      exact L.VX_le hδ hzV
    · have h1 := Metric.mem_closedBall.1 hzB
      have := dist_triangle_right D.X D.Y z
      rw [dist_comm D.X z, dist_comm D.Y z] at this
      linarith [L.ρ₁_lt, L.ρ₂_lt]
  have hQY : ∀ z ∈ Q, dist z D.Y < L.ρ₂ → z - D.Y ∈ LinearMap.range L.AGY.linear := by
    intro z hz hd
    rw [hQ] at hz
    rcases hz with ⟨⟨-, hzB⟩, -⟩ | ⟨⟨hzV, -⟩, -⟩
    · have h1 := Metric.mem_closedBall.1 hzB
      have := dist_triangle_right D.X D.Y z
      rw [dist_comm D.X z, dist_comm D.Y z] at this
      linarith [L.ρ₁_lt, L.ρ₂_lt]
    · rw [hrangeGY]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
      exact L.VY_le hδ hzV
  -- `Q` lies in `G(b_G)` (for the surgery lemma)
  have hQG : Q ⊆ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} := by
    intro z hz
    rw [hQ] at hz
    rcases hz with ⟨⟨hzV, hzB⟩, hzh⟩ | ⟨⟨hzV, hzB⟩, hzh⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      obtain ⟨v, hv, hGv⟩ := Pr.G_cover_X z
        (AffineSubspace.mem_mk'.2 (L.VX_le hδ hzV)) (Metric.mem_closedBall.1 hzB)
      exact ⟨v, ⟨hv, hGv ▸ hzh⟩, hGv⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      obtain ⟨v, hv, hGv⟩ := Pr.G_cover_Y z
        (AffineSubspace.mem_mk'.2 (L.VY_le hδ hzV)) (Metric.mem_closedBall.1 hzB)
      exact ⟨v, ⟨hv, hGv ▸ hzh⟩, hGv⟩
  -- near `X` and `Y`, `Q` lies in a plane of the `G`-sheet that misses the axis direction
  have hQX' : ∃ V : Submodule ℝ (Fin d → ℝ), V ≤ LinearMap.range L.AGX.linear ∧
      V ⊓ LinearMap.range L.AFX.linear = ⊥ ∧
      (∀ z ∈ Q, dist z D.X < L.ρ₂ → z - D.X ∈ V) ∧ L.AGX.linear (S.uYm - S.uXm) ∉ V := by
    refine ⟨D.VX ⟨i + 1, hi⟩, hrangeGX ▸ L.VX_le hδ,
      by rw [(loc_range_AFX L)]; exact D.VX_inf _, fun z hz hd => ?_, ?_⟩
    · rw [hQ] at hz
      rcases hz with ⟨⟨hzV, -⟩, -⟩ | ⟨⟨-, hzB⟩, -⟩
      · rwa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
      · have h1 := Metric.mem_closedBall.1 hzB
        have := dist_triangle_right D.X D.Y z
        rw [dist_comm D.X z, dist_comm D.Y z] at this
        linarith [L.ρ₁_lt, L.ρ₂_lt]
    · rw [L.AGX_lin]
      exact S.dirV_mX hi2
  have hQY' : ∃ V : Submodule ℝ (Fin d → ℝ), V ≤ LinearMap.range L.AGY.linear ∧
      V ⊓ LinearMap.range L.AFY.linear = ⊥ ∧
      (∀ z ∈ Q, dist z D.Y < L.ρ₂ → z - D.Y ∈ V) ∧ L.AGY.linear (S.uYm - S.uXm) ∉ V := by
    refine ⟨D.VY ⟨i + 1, hi⟩, hrangeGY ▸ L.VY_le hδ,
      by rw [(loc_range_AFY L)]; exact D.VY_inf _, fun z hz hd => ?_, ?_⟩
    · rw [hQ] at hz
      rcases hz with ⟨⟨-, hzB⟩, -⟩ | ⟨⟨hzV, -⟩, -⟩
      · have h1 := Metric.mem_closedBall.1 hzB
        have := dist_triangle_right D.X D.Y z
        rw [dist_comm D.X z, dist_comm D.Y z] at this
        linarith [L.ρ₁_lt, L.ρ₂_lt]
      · rwa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
    · rw [L.AGY_lin]
      exact S.dirV_mY hi2
  -- the open axis of `G` misses `Q`
  have hP2 : S.G '' openSegment ℝ S.uXm S.uYm ∩ Q = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨v, hv, rfl⟩, hvQ⟩
    rw [openSegment_eq_image_lineMap] at hv
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hv
    have hvc : AffineMap.lineMap S.uXm S.uYm t ∈ unitCube (D.qq i) :=
      interior_subset ((convex_unitCube (D.qq i)).interior.segment_subset S.uXm_mem S.uYm_mem
        (segment_eq_image_lineMap ℝ S.uXm S.uYm ▸ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩))
    have hQ2 := hvQ
    rw [hQ] at hQ2
    rcases hQ2 with ⟨⟨hzV, hzB⟩, -⟩ | ⟨⟨hzV, hzB⟩, -⟩
    · have hd := (Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt
      have he := (L.G_affX _ hvc hd).self_of_nhds
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, he, ← L.AGX_uXm,
        ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, AffineMap.lineMap_vsub_left, map_smul,
        vsub_eq_sub] at hzV
      refine S.dirV_mX hi2 ?_
      have := (D.VX ⟨i + 1, hi⟩).smul_mem t⁻¹ hzV
      rwa [inv_smul_smul₀ ht0.ne', L.AGX_lin] at this
    · have hd := (Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt
      have he := (L.G_affY _ hvc hd).self_of_nhds
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, he, ← L.AGY_uYm,
        ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, AffineMap.lineMap_vsub_right, map_smul,
        vsub_eq_sub] at hzV
      refine S.dirV_mY hi2 ?_
      have := (D.VY ⟨i + 1, hi⟩).smul_mem (-(1 - t)⁻¹) hzV
      rwa [smul_smul, neg_mul, inv_mul_cancel₀ (sub_ne_zero.2 ht1.ne'), neg_one_smul,
        ← map_neg, neg_sub, L.AGY_lin] at this
  -- the surgery lemma
  obtain ⟨F', δ', ⟨hF'pl, hF'fr, hF'X, hF'Y, hF'lt⟩, ⟨hδ'pl, hδ'inj, hδ'sub, hδ'int⟩,
      ⟨P, KO, -, -, hKOc, hKOsub, hPKO, hKOG, hrelP⟩,
      ⟨wX', wY', AX', AY', αX, αY, βX, βY, hwX', hwY', hδwX', hδwY', haffX', haffY',
        hXα, hXβ, hYα, hYβ, hor⟩, hclean, hQ'⟩ :=
    surgeryCone d (#(D.σ ⟨i + 1, hi⟩) - 1) (D.qq i) (D.qq (i + 1)) hp2 hq2 (by omega) hk2
      h hPL S.F S.G (S.F_pl hg) S.F_injOn (S.G_pl hδ) ((S.G_injOn hδ).mono fun _ hv => hv.1)
      D.X D.Y S.uXp S.uYp S.uXm S.uYm S.uXp_mem S.uYp_mem S.uXm_mem S.uYm_mem
      (S.F_uXp hg) (S.F_uYp hg) (S.G_uXm hδ) (S.G_uYm hδ) L.ρ₂ L.AFX L.AFY L.AGX L.AGY
      (L.ρ₁_pos.trans L.ρ₁_lt) L.ρ₂_lt hAFX hAFY hAGX hAGY L.F_affX L.F_affY L.G_affX L.G_affY
      (loc_sup_X L hδ) (loc_sup_Y L hδ)
      (fun u hu hhu v hv _ huv => (hTm u hu v hv huv hhu).imp (·.trans L.ρ₁_lt) (·.trans L.ρ₁_lt))
      hdirpX hdirpY hdirmX hdirmY c hcone hcone' hpc S.axis_two (D.N + 1) D.K.faces
      (fun ρ => face (ρ : Finset (Fin (D.N + 1)))) (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1)
      g (D.K.space \ S.Tp '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0})
      (fun ρ => isPolytopeLE_face (D.K.nonempty_of_mem _ ρ.2))
      (fun ρ => hg.gp.1.isPiecewiseAffineOn.mono (face_subset_space ρ.2))
      (hgp.mono (subset_univ _)) hrel Q hQpoly hQcpt (hQdim.mono subset_rfl (by omega))
      (hQdim.mono inter_subset_left (by omega)) hFQ hQG hQX' hQY' hP2 hQX hQY
  -- the adapter (C5): `F''`, equal to `F'` wherever `F'` meets `G(b_G) ∪ Q`
  have hΩ : IsClosed (S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} ∪ Q) :=
    hGc.isClosed.union hQcpt.isClosed
  have hKOΩ : ∀ u ∈ KO,
      F' u ∉ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} ∪ Q := by
    intro u hu hmem
    have hub : u ∈ {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} :=
      ⟨interior_subset (hKOsub hu).1, (hKOsub hu).2.le⟩
    rcases hmem with hG | hQu
    · exact Set.disjoint_left.1 hKOG ⟨u, hu, rfl⟩ hG
    · rcases hQ' ⟨⟨u, hub, rfl⟩, hQu⟩ with hX | hY
      · exact Set.disjoint_left.1 hKOG ⟨u, hu, rfl⟩ (hX ▸ hXG)
      · exact Set.disjoint_left.1 hKOG ⟨u, hu, rfl⟩ (hY ▸ hYG)
  obtain ⟨F'', hF''pl, hF''eq, hF''ne, hF''near, hF''rel⟩ :=
    S.exists_adapt hg hPL hbF hF'pl hF'fr hF'lt hKOc hKOsub hPKO hrelP hΩ hKOΩ
  have hF''lt : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
      h (F'' u) ≤ 0 ∧ (h (F'' u) < 0 ↔ h (S.F u) < 0) := by
    intro u hu hhu
    by_cases he : F'' u = F' u
    · rw [he]
      exact hF'lt u hu hhu
    · obtain ⟨-, h1, h2⟩ := hF''ne u hu hhu he
      exact ⟨h1.le, iff_of_true h1 h2⟩
  have hF''G : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
      F'' u ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} ∪ Q → F'' u = F' u := by
    intro u hu hhu hmem
    by_contra he
    exact (hF''ne u hu hhu he).1 hmem
  have hF'G : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
      F' u ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} → F'' u = F' u :=
    fun u hu hhu hmem => hF''eq u hu hhu (Or.inl (Or.inl hmem))
  have hF''Q : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 → F'' u ∈ Q → F'' u = D.X ∨ F'' u = D.Y := by
    intro u hu hhu hQu
    have he := hF''G u hu hhu (Or.inr hQu)
    rw [he] at hQu ⊢
    exact hQ' ⟨⟨u, ⟨hu, hhu⟩, rfl⟩, hQu⟩
  have hδ'G : ∀ z ∈ δ' '' unitCube (D.qq (i + 1)),
      z ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} := fun z hz => (hδ'sub hz).2
  -- reading off the new map and the new ball
  have hfr := hbF.frontier_eq hhc (S.F_pl hg).continuousOn
  have hρ := L.ρ₂_lt
  have hρ' := L.ρ₁_lt
  have hρ'' := L.ρ₁_pos
  have hsign := loc_sign_new L hδ hXα hXβ hYα hYβ hor (injective_linear_of_injOn hδ'inj hwX' haffX')
  have hF''X : ∀ᶠ u in 𝓝 S.uXp, F'' u = S.F u := by
    have hX' : F' S.uXp = D.X := hF'X.self_of_nhds.trans (S.F_uXp hg)
    filter_upwards [hF''near S.uXp (interior_subset S.uXp_mem)
      (by rw [S.F_uXp hg]; exact hX0) (Or.inl (hX' ▸ hXG)), hF'X] with u h1 h2
    rw [h1, h2]
  have hF''Y : ∀ᶠ u in 𝓝 S.uYp, F'' u = S.F u := by
    have hY' : F' S.uYp = D.Y := hF'Y.self_of_nhds.trans (S.F_uYp hg)
    filter_upwards [hF''near S.uYp (interior_subset S.uYp_mem)
      (by rw [S.F_uYp hg]; exact hY0) (Or.inl (hY' ▸ hYG)), hF'Y] with u h1 h2
    rw [h1, h2]
  refine ⟨{
    h := h
    h_pl := hPL
    U_ball := hball
    U_int := hint
    disk_sub := hdisk
    bF := hbF
    bG := hbG
    thin_space := hTs
    thin_face := hTf
    thin_coin := hTc
    F' := F''
    F'_pl := hF''pl
    F'_frontier := fun u hu h0 =>
      (hF''eq u hu h0.le (Or.inr h0)).trans (hF'fr u hu h0)
    F'_X := hF''X
    F'_Y := hF''Y
    F'_proper := ⟨fun u hu => (hF''lt u hu.1 hu.2).1, fun u hu => by
      rw [frontier_sublevel hhc hint, hfr]
      obtain ⟨h1, h2⟩ := hF''lt u hu.1 hu.2
      simp only [mem_ofPred_eq]
      constructor
      · intro he
        exact ⟨hu.1, le_antisymm hu.2 (not_lt.1 fun hlt => (h2.2 hlt).ne he)⟩
      · rintro ⟨-, he⟩
        exact le_antisymm h1 (not_lt.1 fun hlt => (h2.1 hlt).ne he)⟩
    F'_rel := hF''rel
    F'_Q_X := fun u hu hhu hV hd => by
      have hQu : F'' u ∈ Q := by
        rw [hQ]
        exact Or.inl ⟨⟨hV, Metric.mem_closedBall.2 hd⟩, (hF''lt u hu hhu).1⟩
      rcases hF''Q u hu hhu hQu with h1 | h1
      · exact h1
      · rw [h1, dist_comm] at hd
        linarith
    F'_Q_Y := fun u hu hhu hV hd => by
      have hQu : F'' u ∈ Q := by
        rw [hQ]
        exact Or.inr ⟨⟨hV, Metric.mem_closedBall.2 hd⟩, (hF''lt u hu hhu).1⟩
      rcases hF''Q u hu hhu hQu with h1 | h1
      · rw [h1] at hd
        linarith
      · exact h1
    δ' := δ'
    wX' := wX'
    wY' := wY'
    AX' := AX'
    AY' := AY'
    δ'_pl := hδ'pl
    δ'_inj := hδ'inj
    δ'_sub := by
      intro z hz
      obtain ⟨⟨u, hu, rfl⟩, hzG⟩ := hδ'sub hz
      exact ⟨⟨u, hu, hF'G u hu.1 hu.2 hzG⟩, hzG⟩
    δ'_int := hδ'int
    wX'_mem := hwX'
    wY'_mem := hwY'
    δ'_wX' := hδwX'
    δ'_wY' := hδwY'
    aff_wX' := haffX'
    aff_wY' := haffY'
    clean := by
      rintro z ⟨hz, hzSI⟩
      have hzG := hδ'G z (image_mono interior_subset hz)
      have hz' : z ∉ F' '' selfIntPts F' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} := by
        rintro ⟨u, ⟨hu, u', hu', hne, he⟩, rfl⟩
        refine hzSI ⟨u, ⟨hu, u', hu', hne, ?_⟩, hF'G u hu.1 hu.2 hzG⟩
        rw [hF'G u hu.1 hu.2 hzG, hF'G u' hu'.1 hu'.2 (by rw [he]; exact hzG), he]
      filter_upwards [hclean z ⟨hz, hz'⟩] with w hw hw'
      obtain ⟨⟨u, hu, rfl⟩, hwG⟩ := hw'
      have he := hF''G u hu.1 hu.2 (Or.inl hwG)
      exact hw ⟨⟨u, hu, he.symm⟩, hwG⟩
    sign_eq := hsign.1
    sign_ne := hsign.2 }, hUW⟩

end TopComb.TolerantTverberg.Dimension
