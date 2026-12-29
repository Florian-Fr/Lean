module

public import TopComb.PLTop.DisjPaths

@[expose] public section

/-!
# Disjunction in a convex open set: regions and paths

The global disjunction theorem (`TopComb.GlobalDisjunctionStmt`) is proved in the modules
`TopComb.PLTop.Disj*`. The modules `TopComb.TolerantTverberg.Dimension.Disjunction*` repeat those
steps of the proof in which a choice is made, with the choices inside given open convex sets. Every
construction that needs no change is taken from there.

`Region D` contains the data for a disjunction problem `D`: open convex sets `Oⱼ` with `xⱼ`, `yⱼ` in
`Oⱼ`, and an open convex set `W` of `ℝ^d` that contains the images of `relint σⱼ ∩ Oⱼ`. The faces
`σⱼ` are maximal in the complex. The map `f` will be changed on the sets `relint σⱼ ∩ Oⱼ` only, and
the new images of these sets lie in `W`.

`Region.exists_cp` and `Region.exists_paths` are `TopComb.DisjData.exists_cp` and
`TopComb.DisjData.exists_paths` with the path `θ₊` in `Oⱼ`. The private lemmas are copies of private
lemmas of `TopComb.PLTop.DisjPaths`.
-/

noncomputable section

open Set Filter Topology Module Finset TopComb TopComb.DisjData

namespace TopComb.TolerantTverberg.Dimension

/-- Open convex sets in which a disjunction problem `D` is to be solved. -/
structure Region {r d : ℕ} (D : DisjData r d) where
  /-- The set in which the face `σⱼ` may be moved. -/
  O : Fin r → Set (Fin (D.N + 1) → ℝ)
  /-- The set that has to contain the images. -/
  W : Set (Fin d → ℝ)
  isOpen_O : ∀ j, IsOpen (O j)
  convex_O : ∀ j, Convex ℝ (O j)
  x_mem : ∀ j, D.x j ∈ O j
  y_mem : ∀ j, D.y j ∈ O j
  isOpen_W : IsOpen W
  convex_W : Convex ℝ W
  maps : ∀ j, MapsTo D.f (openFace (D.σ j) ∩ O j) W
  /-- The faces `σⱼ` are maximal. -/
  maximal : ∀ j, ∀ p ∈ D.K.space, p ∈ upCone (D.σ j) → p ∈ openFace (D.σ j)

namespace Region

variable {r d : ℕ} {D : DisjData r d} (R : Region D)

theorem convex_cell (j : Fin r) : Convex ℝ (openFace (D.σ j) ∩ R.O j) :=
  (convex_openFace _).inter (R.convex_O j)

/-- From `xⱼ` one can move a little in every direction of `σⱼ` inside `relint σⱼ ∩ Oⱼ`. -/
theorem exists_add_smul_mem (j : Fin r) {v : Fin (D.N + 1) → ℝ} (hv : v ∈ faceDir (D.σ j)) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, D.x j + t • v ∈ openFace (D.σ j) ∩ R.O j := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_add_smul_mem_openFace (D.x_mem_openFace j) hv
  have hc : Continuous fun t : ℝ => D.x j + t • v := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), D.x j + t • v ∈ R.O j :=
    hc.continuousAt.preimage_mem_nhds (by simpa using (R.isOpen_O j).mem_nhds (R.x_mem j))
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ⟨h₁ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
    h₂ ?_⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2.trans_le (min_le_right _ _)

end Region

/-! ### Auxiliary facts -/

/-- A point of `a → c → b` other than its ends lies on one of the half-open segments, so it
avoids a set that these segments avoid. -/
private theorem notMem_of_mem_twoSeg {E : Type*} [AddCommGroup E] [Module ℝ E] {a c b : E}
    {S : Set E} (hac : ∀ t ∈ Set.Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ S)
    (hcb : ∀ t ∈ Set.Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ S) {p : E}
    (hp : p ∈ twoSeg a c b) (hpa : p ≠ a) (hpb : p ≠ b) : p ∉ S := by
  rcases hp with hp | hp <;> rw [segment_eq_image_lineMap] at hp <;>
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
  · refine hac t ⟨lt_of_le_of_ne ht0 ?_, ht1⟩
    rintro rfl
    exact hpa (AffineMap.lineMap_apply_zero _ _)
  · refine hcb t ⟨ht0, lt_of_le_of_ne ht1 ?_⟩
    rintro rfl
    exact hpb (AffineMap.lineMap_apply_one _ _)

/-- For an injective linear map `A`, `dim A⁻¹(U) = dim (range A ⊓ U)`. -/
private theorem finrank_comap_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {A : V →ₗ[ℝ] W} (hA : Function.Injective A)
    (U : Submodule ℝ W) : finrank ℝ (U.comap A) = finrank ℝ ↥(LinearMap.range A ⊓ U) := by
  rw [← Submodule.map_comap_eq]
  exact (Submodule.equivMapOfInjective A hA _).finrank_eq

/-- The difference of two points of a face is a direction of the face. -/
private theorem sub_mem_faceDir {N : ℕ} {σ : Finset (Fin (N + 1))} {p q : Fin (N + 1) → ℝ}
    (hp : p ∈ face σ) (hq : q ∈ face σ) : p - q ∈ faceDir σ := by
  rw [mem_faceDir]
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.1.2, hq.1.2, sub_self]
  · rw [Pi.sub_apply, zero_of_mem_face hp hu, zero_of_mem_face hq hu, sub_self]

/-- An affine map whose linear part is injective in the edge coordinates of `σ` is injective on
the face `σ`. -/
private theorem eq_of_mem_face_of_eq {N d : ℕ} {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty)
    {A : (Fin (N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hA : Function.Injective (A.linear ∘ₗ edgeMap σ))
    {u v : Fin (N + 1) → ℝ} (hu : u ∈ face σ) (hv : v ∈ face σ) (huv : A u = A v) : u = v := by
  have hdir := sub_mem_faceDir hu hv
  rw [← range_edgeMap hσ] at hdir
  obtain ⟨w, hw⟩ := hdir
  have h0 : (A.linear ∘ₗ edgeMap σ) w = (A.linear ∘ₗ edgeMap σ) 0 := by
    rw [LinearMap.comp_apply, hw, ← vsub_eq_sub, AffineMap.linear_apply_vsub, huv, vsub_self,
      map_zero]
  rw [hA h0, map_zero] at hw
  exact sub_eq_zero.1 hw.symm

variable {r d : ℕ} (D : DisjData r d)

/-- The sheets `J^Xⱼ` are injective. -/
private theorem injective_JX (j : Fin r) : Function.Injective (D.JX j).2 := by
  obtain ⟨c, hc, hX, -⟩ := D.exists_sheetSign
  refine sheetSign_ne_zero_injective (l := List.ofFn D.JX) ?_ (List.mem_ofFn.2 ⟨j, rfl⟩)
  rcases hc with rfl | rfl <;> simp [hX]

/-- The sheets `J^Yⱼ` are injective. -/
private theorem injective_JY (j : Fin r) : Function.Injective (D.JY j).2 := by
  obtain ⟨c, hc, -, hY⟩ := D.exists_sheetSign
  refine sheetSign_ne_zero_injective (l := List.ofFn D.JY) ?_ (List.mem_ofFn.2 ⟨j, rfl⟩)
  rcases hc with rfl | rfl <;> simp [hY]

variable {D}

/-- **The path `θ₊`** in `relint σⱼ ∩ Oⱼ`, for a map `g` in strong general position that agrees on
`σⱼ` near `xⱼ`, `yⱼ` with the sheets `A^Xⱼ`, `A^Yⱼ`: it avoids, off its ends, the closed cover of
the self-intersections of `g` on `σⱼ` and the planes `xⱼ + e((J^Xⱼ)⁻¹ V_X)`,
`yⱼ + e((J^Yⱼ)⁻¹ V_Y)` (`e` the edge coordinates of `σⱼ`). This is `TopComb.DisjData.exists_cp` with
the corner in `Oⱼ`. -/
theorem Region.exists_cp (R : Region D) {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hsgp : IsStrongGP D.K g) (hcont : ContinuousOn g D.K.space) (j : Fin r)
    (hsx : ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.x j) < ε → g p = D.AX j p)
    (hsy : ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p (D.y j) < ε → g p = D.AY j p)
    {VX VY : Submodule ℝ (Fin d → ℝ)}
    (hVX : (finrank ℝ ↥(LinearMap.range (D.JX j).2 ⊓ VX) : ℤ) ≤ #(D.σ j) - 3)
    (hVY : (finrank ℝ ↥(LinearMap.range (D.JY j).2 ⊓ VY) : ℤ) ≤ #(D.σ j) - 3) :
    ∃ cp : Fin (D.N + 1) → ℝ, LinearIndependent ℝ ![cp - D.x j, D.y j - cp] ∧
      twoSeg (D.x j) cp (D.y j) ⊆ openFace (D.σ j) ∩ R.O j ∧
      (∀ p ∈ twoSeg (D.x j) cp (D.y j), p ≠ D.x j → p ≠ D.y j →
        ∀ q ∈ D.K.space, g q = g p → q = p) ∧
      (∃ O : Set (Fin (D.N + 1) → ℝ), IsOpen O ∧ twoSeg (D.x j) cp (D.y j) ⊆ O ∧
        InjOn g (O ∩ face (D.σ j))) ∧
      (D.AX j).linear (cp - D.x j) ∉ VX ∧ (D.AY j).linear (cp - D.y j) ∉ VY := by
  have hσK := D.exact.1 j
  have hσne : (D.σ j).Nonempty := D.K.nonempty_of_mem _ hσK
  have hgx : g (D.x j) = D.X := by
    obtain ⟨ε, hε, hεA⟩ := hsx
    rw [hεA _ (openFace_subset_face _ (D.x_mem_openFace j)) (by rwa [dist_self]), D.AX_x]
  have hgy : g (D.y j) = D.Y := by
    obtain ⟨ε, hε, hεA⟩ := hsy
    rw [hεA _ (openFace_subset_face _ (D.y_mem_openFace j)) (by rwa [dist_self]), D.AY_y]
  obtain ⟨n, P, hSI, hP⟩ := hsgp.dimLE_selfInt D.card_faces hσK
  have hCcl : IsClosed (⋃ k, (P k : Set (Fin (D.N + 1) → ℝ))) :=
    isClosed_iUnion_of_finite fun k => (P k).isClosed_of_finiteDimensional
  set Px := AffineSubspace.mk' (D.x j) ((VX.comap (D.JX j).2).map (edgeMap (D.σ j)))
  set Py := AffineSubspace.mk' (D.y j) ((VY.comap (D.JY j).2).map (edgeMap (D.σ j)))
  have hPx : DimLE (Px : Set (Fin (D.N + 1) → ℝ)) ((#(D.σ j) : ℤ) - 3) :=
    dimLE_of_subset subset_rfl (le_trans (by
      rw [AffineSubspace.direction_mk']
      exact_mod_cast (Submodule.finrank_map_le _ _).trans
        (finrank_comap_of_injective (injective_JX D j) VX).le) hVX)
  have hPy : DimLE (Py : Set (Fin (D.N + 1) → ℝ)) ((#(D.σ j) : ℤ) - 3) :=
    dimLE_of_subset subset_rfl (le_trans (by
      rw [AffineSubspace.direction_mk']
      exact_mod_cast (Submodule.finrank_map_le _ _).trans
        (finrank_comap_of_injective (injective_JY D j) VY).le) hVY)
  have hC : DimLE (⋃ k, (P k : Set (Fin (D.N + 1) → ℝ))) ((#(D.σ j) : ℤ) - 3) :=
    ⟨n, P, subset_rfl, hP⟩
  have hxy : D.x j ≠ D.y j := fun h => D.X_ne_Y (by rw [← hgx, ← hgy, h])
  have hdim := le_finrank_faceDir (D.σ j)
  obtain ⟨cp, ⟨hcp, hcpO⟩, hind, hac, hcb⟩ := exists_two_segment_avoiding_indep
    (O := openFace (D.σ j) ∩ R.O j) (fun v hv => R.exists_add_smul_mem j hv)
    ((hC.union hPx).union hPy) (by omega) (by omega) hxy
  have hθR : twoSeg (D.x j) cp (D.y j) ⊆ openFace (D.σ j) ∩ R.O j :=
    Set.union_subset
      ((R.convex_cell j).segment_subset ⟨D.x_mem_openFace j, R.x_mem j⟩ ⟨hcp, hcpO⟩)
      ((R.convex_cell j).segment_subset ⟨hcp, hcpO⟩ ⟨D.y_mem_openFace j, R.y_mem j⟩)
  have hθ : twoSeg (D.x j) cp (D.y j) ⊆ openFace (D.σ j) := hθR.trans inter_subset_left
  have hθK : twoSeg (D.x j) cp (D.y j) ⊆ face (D.σ j) := hθ.trans (openFace_subset_face _)
  have hnotS : ∀ p ∈ twoSeg (D.x j) cp (D.y j), p ≠ D.x j → p ≠ D.y j →
      p ∉ (⋃ k, (P k : Set (Fin (D.N + 1) → ℝ))) ∪ (Px : Set (Fin (D.N + 1) → ℝ)) ∪
        (Py : Set (Fin (D.N + 1) → ℝ)) :=
    fun p hp h1 h2 => notMem_of_mem_twoSeg hac hcb hp h1 h2
  have huniq : ∀ p ∈ twoSeg (D.x j) cp (D.y j), p ≠ D.x j → p ≠ D.y j →
      ∀ q ∈ D.K.space, g q = g p → q = p := by
    intro p hp h1 h2 q hq hgq
    by_contra hqp
    exact hnotS p hp h1 h2 (Or.inl (Or.inl (hSI ⟨hθK hp, q, hq, hqp, hgq⟩)))
  refine ⟨cp, hind, hθR, huniq, ?_, fun h => ?_, fun h => ?_⟩
  · -- `g` is injective on `θ₊`
    have hinjθ : InjOn g (twoSeg (D.x j) cp (D.y j)) := by
      intro p hp p' hp' hgpp'
      have hXY : g (D.x j) ≠ g (D.y j) := by
        rw [hgx, hgy]
        exact D.X_ne_Y
      by_cases hp1 : p ≠ D.x j ∧ p ≠ D.y j
      · exact (huniq p hp hp1.1 hp1.2 p' (face_subset_space hσK (hθK hp')) hgpp'.symm).symm
      by_cases hp2 : p' ≠ D.x j ∧ p' ≠ D.y j
      · exact huniq p' hp' hp2.1 hp2.2 p (face_subset_space hσK (hθK hp)) hgpp'
      rw [not_and_or, not_not, not_not] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · rfl
      · exact absurd hgpp' hXY
      · exact absurd hgpp'.symm hXY
      · rfl
    -- `g` is locally injective on `σⱼ` along `θ₊`
    have hloc : ∀ p ∈ twoSeg (D.x j) cp (D.y j), ∃ ε > 0,
        InjOn g (face (D.σ j) ∩ Metric.ball p ε) := by
      intro p hp
      by_cases hpx : p = D.x j
      · obtain ⟨ε, hε, hεA⟩ := hsx
        refine ⟨ε, hε, fun u hu v hv huv => ?_⟩
        rw [hpx] at hu hv
        rw [hεA u hu.1 hu.2, hεA v hv.1 hv.2] at huv
        exact eq_of_mem_face_of_eq hσne (injective_JX D j) hu.1 hv.1 huv
      by_cases hpy : p = D.y j
      · obtain ⟨ε, hε, hεA⟩ := hsy
        refine ⟨ε, hε, fun u hu v hv huv => ?_⟩
        rw [hpy] at hu hv
        rw [hεA u hu.1 hu.2, hεA v hv.1 hv.2] at huv
        exact eq_of_mem_face_of_eq hσne (injective_JY D j) hu.1 hv.1 huv
      obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hCcl.isOpen_compl p
        fun h => hnotS p hp hpx hpy (Or.inl (Or.inl h))
      refine ⟨ε, hε, fun u hu v hv huv => ?_⟩
      by_contra huv'
      exact hεC hu.2 (hSI ⟨hu.1, v, face_subset_space hσK hv.1, Ne.symm huv', huv.symm⟩)
    obtain ⟨ε, hε, hεinj⟩ := exists_injOn_thickening (isCompact_twoSeg _ _ _) hθK
      (hcont.mono (face_subset_space hσK)) hinjθ hloc
    exact ⟨Metric.thickening ε _, Metric.isOpen_thickening, Metric.self_subset_thickening hε _,
      by rwa [Set.inter_comm]⟩
  · -- the corner is off `Px`
    apply hac 1 ⟨one_pos, le_rfl⟩
    rw [AffineMap.lineMap_apply_one]
    refine Or.inl (Or.inr ?_)
    have hdir := sub_mem_faceDir (openFace_subset_face _ hcp)
      (openFace_subset_face _ (D.x_mem_openFace j))
    rw [← range_edgeMap hσne] at hdir
    obtain ⟨u, hu⟩ := hdir
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← hu]
    refine Submodule.mem_map_of_mem ?_
    change (D.AX j).linear (edgeMap (D.σ j) u) ∈ VX
    rwa [hu]
  · -- the corner is off `Py`
    apply hcb 0 ⟨le_rfl, zero_lt_one⟩
    rw [AffineMap.lineMap_apply_zero]
    refine Or.inr ?_
    have hdir := sub_mem_faceDir (openFace_subset_face _ hcp)
      (openFace_subset_face _ (D.y_mem_openFace j))
    rw [← range_edgeMap hσne] at hdir
    obtain ⟨u, hu⟩ := hdir
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← hu]
    refine Submodule.mem_map_of_mem ?_
    change (D.AY j).linear (edgeMap (D.σ j) u) ∈ VY
    rwa [hu]

/-- The intersection of the sheet of the ball and the next sheet at `X` has dimension `q_{i+1}`. -/
private theorem finrank_inf_le {i : ℕ} (hi : i + 1 < r) {J : Block d}
    (hJ : J.1 = D.dd ⟨i + 1, hi⟩) (A : (Fin (D.qq i) → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (htop : LinearMap.range A ⊔ LinearMap.range J.2 = ⊤) :
    finrank ℝ ↥(LinearMap.range J.2 ⊓ LinearMap.range A) ≤ D.qq (i + 1) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range J.2) (LinearMap.range A)
  rw [sup_comm, htop, finrank_top, Module.finrank_fin_fun] at h1
  have h2 := LinearMap.finrank_range_le J.2
  have h3 := LinearMap.finrank_range_le A
  rw [Module.finrank_fin_fun] at h2 h3
  have h4 := D.qq_succ i hi
  omega

/-- **The paths of a step**, with `θ₊` in `O_{i+1}`: the path `γ` is that of
`TopComb.DisjData.exists_paths`. -/
theorem Region.exists_paths (R : Region D) {i : ℕ} (hi : i + 1 < r)
    {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hg : D.StepInv i g)
    {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
    {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hδ : D.BallInv i g δ wX wY AX AY) :
    ∃ P : D.Paths i hi g δ wX wY AX AY, P.θ ⊆ R.O ⟨i + 1, hi⟩ := by
  obtain ⟨P₀⟩ := DisjData.exists_paths hi hg hδ
  have h2 := D.card_σ ⟨i + 1, hi⟩
  have h3 := D.qq_succ i hi
  have h4 := D.le_sub_two ⟨i + 1, hi⟩
  have h5 := D.qq_add_two_le i (by omega)
  have hJX : (D.JX ⟨i + 1, hi⟩).1 = D.dd ⟨i + 1, hi⟩ := by
    change #(D.σ _) - 1 = _
    omega
  have hJY : (D.JY ⟨i + 1, hi⟩).1 = D.dd ⟨i + 1, hi⟩ := by
    change #(D.σ _) - 1 = _
    omega
  have hX := finrank_inf_le hi hJX AX.linear (hδ.sup_X hi)
  have hY := finrank_inf_le hi hJY AY.linear (hδ.sup_Y hi)
  obtain ⟨cp, hcpi, hθ, huniq, hinj, hpX, hpY⟩ := R.exists_cp hg.sgp hg.continuousOn ⟨i + 1, hi⟩
    (hg.sheet_x _) (hg.sheet_y _)
    (VX := LinearMap.range AX.linear) (VY := LinearMap.range AY.linear) (by omega) (by omega)
  exact ⟨{ P₀ with
    cp := cp
    cp_indep := hcpi
    θ_sub := hθ.trans inter_subset_left
    uniq := huniq
    injOn := hinj
    dir_pX := hpX
    dir_pY := hpY }, hθ.trans inter_subset_right⟩

end TopComb.TolerantTverberg.Dimension
