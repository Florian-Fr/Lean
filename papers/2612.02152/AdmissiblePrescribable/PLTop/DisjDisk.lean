module

public import AdmissiblePrescribable.PLTop.DisjLoop
public import AdmissiblePrescribable.PLTop.Disk
public import AdmissiblePrescribable.PLTop.DiskCone
public import AdmissiblePrescribable.PLTop.ConeNbhdInput
public import AdmissiblePrescribable.PLTop.ApexPiece

@[expose] public section

/-!
# The disk of a step (Thm 6.1)

For the paths `P`, the disk is the cone `coneOver a λ` over the closed curve `λ = P.Λ` from a
generic apex `a`. For generic `a`:
* it is a PL 2-ball (`eventually_generic_isPLBallIn_coneOver`, `4 ≤ d`);
* it meets `g(|K|)` off `λ` in finitely many points `g(pt l)`, each with a unique preimage
  `pt l`, in the open face of a `(d-2)`-face `ρ l`, with `g` injective on `|K|` near `pt l`
  (`eventually_generic_coneOver_inter_space`);
* near `X` it meets the plane `X + (range J^X_{i+1} ⊓ range A_X)` only in `X`, and likewise at `Y`
  (`eq_of_mem_coneOver_of_sub_mem`: near `X`, `λ` is two rays `X + ℝ≥0 v₊`, `X + ℝ≥0 v₋` with
  `v± ∉ L` (`Paths.near_X`, `Paths.dir_pX`, `Paths.dir_mX`), and the apex avoids the affine
  subspaces `X + (L ⊔ ℝ v±)`, of dimension `≤ q_{i+1} + 1 ≤ d - 1`; the radius of the cone is
  determined, `curve_radius`).

`Paths.Disk P` records these; `Disk.cases` classifies the preimages of the points of the disk.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-- **The cone meets a plane through a point of the curve only there, near it.** Let `λ` be
compact, near `X` the union of two rays `X + ℝ≥0 v₁`, `X + ℝ≥0 v₂`, and let the apex `a` see `X`
only at radius `1`. If `v₁, v₂ ∉ V` and `a - X ∉ V ⊔ ℝ vₖ`, then near `X` the cone over `λ` meets
`X + V` only in `X`. -/
theorem eq_of_mem_coneOver_of_sub_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Λ : Set E} (hΛ : IsCompact Λ) {a X : E}
    (hrad : ∀ w ∈ Λ, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a w t = X → t = 1)
    {v₁ v₂ : E} {η : ℝ} (hη : 0 < η)
    (hloc : ∀ w ∈ Λ, dist w X < η → ∃ c : ℝ, 0 ≤ c ∧ (w = X + c • v₁ ∨ w = X + c • v₂))
    {V : Submodule ℝ E} (hv₁ : v₁ ∉ V) (hv₂ : v₂ ∉ V)
    (ha₁ : a - X ∉ V ⊔ Submodule.span ℝ {v₁}) (ha₂ : a - X ∉ V ⊔ Submodule.span ℝ {v₂}) :
    ∃ ρ > 0, ∀ z ∈ coneOver a Λ, z - X ∈ V → dist z X < ρ → z = X := by
  -- points of the cone near `X` lie on segments from `a` to points of `Λ` near `X`
  obtain ⟨ρ, hρ, hnear⟩ : ∃ ρ > 0, ∀ w ∈ Λ, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (AffineMap.lineMap a w t) X < ρ → dist w X < η := by
    set S := (Λ ×ˢ Icc (0 : ℝ) 1) ∩ {p | η ≤ dist p.1 X}
    have hS : IsCompact S := (hΛ.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_const))
    have hF : Continuous fun p : E × ℝ => dist (AffineMap.lineMap a p.1 p.2) X :=
      (AffineMap.lineMap_continuous_uncurry.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).dist continuous_const
    have hmem : ∀ w ∈ Λ, ∀ t ∈ Icc (0 : ℝ) 1, ¬ dist w X < η → (w, t) ∈ S :=
      fun w hw t ht h => ⟨⟨hw, ht⟩, not_lt.1 h⟩
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · refine ⟨1, one_pos, fun w hw t ht _ => ?_⟩
      by_contra hcon
      have := hmem w hw t ht hcon
      rw [hSe] at this
      exact this
    · obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hSne hF.continuousOn
      refine ⟨dist (AffineMap.lineMap a p₀.1 p₀.2) X, dist_pos.2 fun heq => ?_,
        fun w hw t ht hd => ?_⟩
      · have ht1 := hrad p₀.1 hp₀.1.1 p₀.2 hp₀.1.2 heq
        rw [ht1, AffineMap.lineMap_apply_one] at heq
        have := hp₀.2
        rw [mem_ofPred_eq, heq, dist_self] at this
        linarith
      · by_contra hcon
        exact absurd (isMinOn_iff.1 hmin (w, t) (hmem w hw t ht hcon)) (not_le.2 hd)
  refine ⟨ρ, hρ, ?_⟩
  rintro z ⟨w, hw, t, ht, rfl⟩ hzV hzd
  -- if `w = X + c v` with `v ∉ V` and `a - X ∉ V ⊔ ℝ v`, the point is `X`
  have key : ∀ v : E, v ∉ V → a - X ∉ V ⊔ Submodule.span ℝ {v} → ∀ c : ℝ, w = X + c • v →
      AffineMap.lineMap a w t = X := by
    intro v hv ha c hwc
    have hz : AffineMap.lineMap a w t - X = (1 - t) • (a - X) + (t * c) • v := by
      rw [AffineMap.lineMap_apply_module', hwc]
      module
    by_cases ht1 : t = 1
    · subst ht1
      rw [AffineMap.lineMap_apply_one, hwc] at hzV ⊢
      rw [add_sub_cancel_left] at hzV
      by_cases hc : c = 0
      · rw [hc, zero_smul, add_zero]
      · exact absurd ((V.smul_mem_iff hc).1 hzV) hv
    · refine absurd ?_ ha
      have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
      have ha' : a - X = (1 - t)⁻¹ • ((AffineMap.lineMap a w t - X) - (t * c) • v) := by
        rw [hz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1t, one_smul]
      rw [ha']
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hzV)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))))
  obtain ⟨c, -, hwc | hwc⟩ := hloc w hw (hnear w hw t ht hzd)
  · exact key v₁ hv₁ ha₁ c hwc
  · exact key v₂ hv₂ ha₂ c hwc

namespace DisjData

variable {r d : ℕ} {D : DisjData r d}

namespace Paths

variable {i : ℕ} {hi : i + 1 < r} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
  {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
  {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}

/-- **The disk of a step** (see the module docstring): the cone over `λ` from the apex. -/
structure Disk (P : D.Paths i hi g δ wX wY AX AY) where
  apex : Fin d → ℝ
  disk_ball : IsPLBallIn 2 (coneOver apex P.Λ)
  /-- The disk is a cone disk, the form of C3(b) (`RegNbhdConeInput`). -/
  disk_cone : IsConeDisk (coneOver apex P.Λ)
  /-- The apex is on no line through two points of `λ`. -/
  apex_line : ∀ z ∈ P.Λ, ∀ z' ∈ P.Λ, ∀ r : ℝ, apex ≠ AffineMap.lineMap z' z r
  /-- The apex lies on no affine piece of `δ` (for C1♭ with `q = d - 2`). -/
  apex_piece : ∀ (B : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) (V : Set (Fin (D.qq i) → ℝ)),
    IsOpen V → V.Nonempty → V ⊆ unitCube (D.qq i) → EqOn δ B V → apex ∉ Set.range B
  /-- The points of `|K|` mapped into the disk off `λ`. -/
  ι : Type
  ι_finite : Finite ι
  pt : ι → Fin (D.N + 1) → ℝ
  ρ : ι → Finset (Fin (D.N + 1))
  ρ_mem : ∀ l, ρ l ∈ D.K.faces ∧ #(ρ l) + 1 = d
  pt_mem : ∀ l, pt l ∈ openFace (ρ l)
  pt_disk : ∀ l, g (pt l) ∈ coneOver apex P.Λ
  pt_notMem : ∀ l, g (pt l) ∉ P.Λ
  pt_uniq : ∀ l, ∀ q ∈ D.K.space, g q = g (pt l) → q = pt l
  pt_loc : ∀ l, ∃ ε > 0, ∀ p' ∈ D.K.space, dist p' (pt l) < ε →
    ∀ q ∈ D.K.space, g q = g p' → q = p'
  pt_cover : ∀ p ∈ D.K.space, g p ∈ coneOver apex P.Λ → g p ∉ P.Λ → ∃ l, p = pt l
  /-- Near `X`, the disk meets `X + (range J^X_{i+1} ⊓ range A_X)` only in `X`. -/
  plane_X : ∃ ρ > 0, ∀ z ∈ coneOver apex P.Λ,
    z ∈ AffineSubspace.mk' D.X
      (LinearMap.range (D.JX ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AX.linear) →
    dist z D.X < ρ → z = D.X
  plane_Y : ∃ ρ > 0, ∀ z ∈ coneOver apex P.Λ,
    z ∈ AffineSubspace.mk' D.Y
      (LinearMap.range (D.JY ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AY.linear) →
    dist z D.Y < ρ → z = D.Y

/-- **The disk of a step exists.** -/
theorem exists_disk (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    (P : D.Paths i hi g δ wX wY AX AY) : Nonempty P.Disk := by
  classical
  have hd : 4 ≤ d := by
    have := D.two_mul_le
    have := D.two_le
    omega
  have hpl := P.loop_pl hg hδ
  have hcl : P.loop 0 = P.loop 1 := by rw [P.loop_zero hg, P.loop_one hδ]
  have himg := P.loop_image hg hδ
  have hΛ1 : DimLE P.Λ 1 := himg ▸ dimLE_image_Icc hpl
  obtain ⟨B, h0, -, -, -, h1, -, hBaff⟩ := ConeDisk.exists_breakpoints hpl
  -- the planes `X + (L ⊔ ℝ v)` through `X`, `Y` have positive codimension
  have hdir : ∀ L : Submodule ℝ (Fin d → ℝ), finrank ℝ L ≤ D.qq (i + 1) → ∀ Z v : Fin d → ℝ,
      (AffineSubspace.mk' Z (L ⊔ Submodule.span ℝ {v})).direction ≠ ⊤ := by
    intro L hL Z v htop
    rw [AffineSubspace.direction_mk'] at htop
    have h1 := Submodule.finrank_add_le_finrank_add_finrank L (Submodule.span ℝ {v})
    have h2 : finrank ℝ (Submodule.span ℝ {v}) ≤ 1 :=
      (finrank_span_le_card ({v} : Set (Fin d → ℝ))).trans (by simp)
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    have h3 := D.qq_add_two_le (i + 1) hi
    omega
  have hL : ∀ (J : Block d) (A : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ), J.1 = D.dd ⟨i + 1, hi⟩ →
      LinearMap.range A.linear ⊔ LinearMap.range J.2 = ⊤ →
      finrank ℝ ↥(LinearMap.range J.2 ⊓ LinearMap.range A.linear) ≤ D.qq (i + 1) := by
    intro J A hJ htop
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range J.2)
      (LinearMap.range A.linear)
    rw [sup_comm, htop, finrank_top, Module.finrank_fin_fun] at h1
    have h2 := LinearMap.finrank_range_le J.2
    have h3 := LinearMap.finrank_range_le A.linear
    rw [Module.finrank_fin_fun] at h2 h3
    have h4 := D.qq_succ i hi
    omega
  have hcard : (D.JX ⟨i + 1, hi⟩).1 = D.dd ⟨i + 1, hi⟩ := by
    change #(D.σ _) - 1 = _
    rw [D.card_σ]
    rfl
  have hcard' : (D.JY ⟨i + 1, hi⟩).1 = D.dd ⟨i + 1, hi⟩ := by
    change #(D.σ _) - 1 = _
    rw [D.card_σ]
    rfl
  have hLX := hL _ AX hcard (hδ.sup_X hi)
  have hLY := hL _ AY hcard' (hδ.sup_Y hi)
  -- a generic apex
  have hgen := (eventually_generic_isPLBallIn_coneOver hd hpl (P.loop_injOn hg hδ) hcl).and
    ((eventually_generic_coneOver_inter_space hg.gp.1 hg.sgp D.card_faces hΛ1).and
      ((ConeDisk.eventually_forall_ne_lineMap hd B P.loop
        (ConeDisk.exists_mem_line h0 h1 hBaff)).and
        ((eventually_genericFilter_not_mem _ (hdir _ hLX D.X P.vXp)).and
          ((eventually_genericFilter_not_mem _ (hdir _ hLX D.X P.vXm)).and
            ((eventually_genericFilter_not_mem _ (hdir _ hLY D.Y P.vYp)).and
              ((eventually_genericFilter_not_mem _ (hdir _ hLY D.Y P.vYm)).and
                (eventually_genericFilter_not_mem_pieces
                  (show D.qq i < d by have := D.qq_add_two_le i (by omega); omega) hδ.pl)))))))
  obtain ⟨a, -, hball, ⟨hSfin, hS⟩, hline, hXp, hXm, hYp, hYm, hpiece⟩ :=
    genericFilter.exists_mem isOpen_univ univ_nonempty hgen
  rw [himg] at hball
  -- the radius of a point of the cone is determined by the point
  have hrad : ∀ Z ∈ P.Λ, ∀ w ∈ P.Λ, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a w t = Z → t = 1 := by
    intro Z hZ w hw t _ h
    rw [← himg] at hZ hw
    obtain ⟨s₀, hs₀, rfl⟩ := hZ
    obtain ⟨s, hs, rfl⟩ := hw
    exact ConeDisk.curve_radius hline hs hs₀ (h.trans (AffineMap.lineMap_apply_one _ _).symm)
  -- the points of `g(|K|)` on the cone off `λ`
  set S := (coneOver a P.Λ ∩ g '' D.K.space) \ P.Λ
  have hS' : ∀ w : S, ∃ p ∈ D.K.space, g p = w ∧
      (∃ ρ ∈ D.K.faces, #ρ + 1 = d ∧ p ∈ openFace ρ) ∧ (∀ q ∈ D.K.space, g q = w → q = p) ∧
      ∃ ε > 0, ∀ p' ∈ D.K.space, dist p' p < ε → ∀ q ∈ D.K.space, g q = g p' → q = p' :=
    fun w => hS w w.2
  choose pt _ hgpt hρ huniq hloc using hS'
  choose ρ hρK hρd hptρ using hρ
  refine ⟨{ apex := a
            disk_ball := hball
            disk_cone := ⟨a, P.loop, hpl, hline, by rw [himg]⟩
            apex_line := by rw [← himg]; exact hline
            apex_piece := hpiece
            ι := S
            ι_finite := hSfin.to_subtype
            pt := pt
            ρ := ρ
            ρ_mem := fun l => ⟨hρK l, hρd l⟩
            pt_mem := hptρ
            pt_disk := fun l => by rw [hgpt l]; exact l.2.1.1
            pt_notMem := fun l => by rw [hgpt l]; exact l.2.2
            pt_uniq := fun l q hq h => huniq l q hq (h.trans (hgpt l))
            pt_loc := hloc
            pt_cover := fun p hp h₁ h₂ => ⟨⟨g p, ⟨h₁, p, hp, rfl⟩, h₂⟩, huniq _ p hp rfl⟩
            plane_X := ?_
            plane_Y := ?_ }⟩
  · obtain ⟨η, hη, hnear⟩ := P.near_X hg hδ
    exact eq_of_mem_coneOver_of_sub_mem (P.isCompact_Λ hg hδ) (hrad _ (P.X_mem_Λ hg)) hη hnear
      (fun h => P.dir_pX (Submodule.mem_inf.1 h).2) (fun h => P.dir_mX (Submodule.mem_inf.1 h).1)
      hXp hXm
  · obtain ⟨η, hη, hnear⟩ := P.near_Y hg hδ
    exact eq_of_mem_coneOver_of_sub_mem (P.isCompact_Λ hg hδ) (hrad _ (P.Y_mem_Λ hg)) hη hnear
      (fun h => P.dir_pY (Submodule.mem_inf.1 h).2) (fun h => P.dir_mY (Submodule.mem_inf.1 h).1)
      hYp hYm

namespace Disk

variable {P : D.Paths i hi g δ wX wY AX AY} (Q : P.Disk)

/-- The disk. -/
def disk : Set (Fin d → ℝ) := coneOver Q.apex P.Λ

theorem Λ_subset_disk : P.Λ ⊆ Q.disk :=
  subset_coneOver _ _

theorem X_mem (hg : D.StepInv i g) : D.X ∈ Q.disk :=
  Q.Λ_subset_disk (P.X_mem_Λ hg)

theorem Y_mem (hg : D.StepInv i g) : D.Y ∈ Q.disk :=
  Q.Λ_subset_disk (P.Y_mem_Λ hg)

theorem isCompact_disk : IsCompact Q.disk := by
  obtain ⟨φ, hφ, -, himg⟩ := Q.disk_ball
  rw [disk, ← himg]
  exact (isCompact_unitCube 2).image_of_continuousOn hφ.continuousOn

theorem pt_space (l : Q.ι) : Q.pt l ∈ D.K.space :=
  face_subset_space (Q.ρ_mem l).1 (openFace_subset_face _ (Q.pt_mem l))

/-- **The preimages of the points of the disk.** -/
theorem cases (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space) (hgp : g p ∈ Q.disk) :
    g p = D.X ∨ g p = D.Y ∨ (p ∈ P.θ ∧ p ≠ D.x ⟨i + 1, hi⟩ ∧ p ≠ D.y ⟨i + 1, hi⟩) ∨
      (∃ w ∈ P.γ, w ≠ wX ∧ w ≠ wY ∧ g p = δ w) ∨ ∃ l, p = Q.pt l := by
  by_cases hΛ : g p ∈ P.Λ
  · rcases P.cases_Λ hg hδ hp hΛ with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Q.pt_cover p hp hgp hΛ))))

/-- The points of `σ'` mapped into the disk lie on `θ₊` or are among the `pt l`. -/
theorem face_cases (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    {p : Fin (D.N + 1) → ℝ}
    (hp : p ∈ face (D.σ ⟨i + 1, hi⟩)) (hgp : g p ∈ Q.disk) : p ∈ P.θ ∨ ∃ l, p = Q.pt l := by
  have hpK : p ∈ D.K.space := face_subset_space (D.exact.1 _) hp
  rcases Q.cases hg hδ hpK hgp with h | h | h | ⟨w, hw, hwX, hwY, h⟩ | h
  · obtain ⟨j, rfl⟩ := hg.eq_x_of_eq_X hpK h
    by_cases hj : j = ⟨i + 1, hi⟩
    · exact Or.inl (hj ▸ P.x_mem_θ)
    · exact absurd rfl (ne_of_mem_face_of_disjoint (D.exact.2.1 j _ hj)
        (openFace_subset_face _ (D.x_mem_openFace j)) hp)
  · obtain ⟨j, rfl⟩ := hg.eq_y_of_eq_Y hpK h
    by_cases hj : j = ⟨i + 1, hi⟩
    · exact Or.inl (hj ▸ P.y_mem_θ)
    · exact absurd rfl (ne_of_mem_face_of_disjoint (D.exact.2.1 j _ hj)
        (openFace_subset_face _ (D.y_mem_openFace j)) hp)
  · exact Or.inl h.1
  · exact absurd hp (P.notMem_face_of_eq_δ hw hwX hwY hpK h)
  · exact Or.inr h

/-- The points of `I^q` mapped by `δ` into the disk lie on `γ` or are mapped to some `g (pt l)`. -/
theorem cases_δ (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    {v : Fin (D.qq i) → ℝ} (hv : v ∈ unitCube (D.qq i)) (hδv : δ v ∈ Q.disk) :
    v ∈ P.γ ∨ ∃ l, δ v = g (Q.pt l) := by
  -- `δ v` has a preimage `q` in `relint σ₀`
  obtain ⟨q, hq0, hgq⟩ := hδ.sub D.i0 (Nat.zero_le _) (mem_image_of_mem δ hv)
  have hqK : q ∈ D.K.space := face_subset_space (D.exact.1 _) (openFace_subset_face _ hq0)
  by_cases hΛ : δ v ∈ P.Λ
  · left
    rcases hΛ with ⟨p, hp, hgp⟩ | ⟨w, hw, hδw⟩
    · by_cases hpx : p = D.x ⟨i + 1, hi⟩
      · rw [hδ.inj hv (P.γ_subset P.wX_mem_γ) (by rw [← hgp, hpx, hg.g_x, hδ.δ_wX])]
        exact P.wX_mem_γ
      by_cases hpy : p = D.y ⟨i + 1, hi⟩
      · rw [hδ.inj hv (P.γ_subset P.wY_mem_γ) (by rw [← hgp, hpy, hg.g_y, hδ.δ_wY])]
        exact P.wY_mem_γ
      -- `p` is the only preimage of `g p`, but `q ∈ relint σ₀` is another one
      have hne : D.i0 ≠ ⟨i + 1, hi⟩ := by
        simp [DisjData.i0]
      exact absurd (P.uniq p hp hpx hpy q hqK (hgq.trans hgp.symm))
        (ne_of_mem_face_of_disjoint (D.exact.2.1 _ _ hne) (openFace_subset_face _ hq0)
          (openFace_subset_face _ (P.θ_sub hp)))
    · rw [hδ.inj hv (P.γ_subset hw) hδw.symm]
      exact hw
  · obtain ⟨l, rfl⟩ := Q.pt_cover q hqK (hgq ▸ hδv) (hgq ▸ hΛ)
    exact Or.inr ⟨l, hgq.symm⟩

/-- No `pt l` lies on `θ₊`. -/
theorem pt_notMem_θ (l : Q.ι) : Q.pt l ∉ P.θ := fun h =>
  Q.pt_notMem l (mem_union_left (δ '' P.γ) (mem_image_of_mem g h))

/-- No point of `γ` is mapped to some `g (pt l)`. -/
theorem δ_ne_pt {w : Fin (D.qq i) → ℝ} (hw : w ∈ P.γ) (l : Q.ι) : δ w ≠ g (Q.pt l) :=
  fun h => Q.pt_notMem l (h ▸ mem_union_right (g '' P.θ) (mem_image_of_mem δ hw))

end Disk

end Paths

end DisjData

end AdmissiblePrescribable
