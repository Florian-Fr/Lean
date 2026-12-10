module

public import AdmissiblePrescribable.PLTop.DisjPaths

@[expose] public section

/-!
# The closed curve of a step (Thm 6.1)

For the paths `P : Paths D i hi g δ wX wY AX AY`, the closed curve `λ = g(θ₊) ∪ δ(γ)` (`P.Λ`) is
run through by `P.loop` on `[0, 1]`: PL, injective on `[0, 1)`, closed (`loop 0 = loop 1 = X`).
Points of `λ₊ = g(θ₊)` other than `X`, `Y` have a unique preimage, those of `δ(I)` have one in
`relint σ₀` as well, so `λ₊ ∩ λ₋ = {X, Y}`.

* `cases_Λ`: the preimages in `|K|` of the points of `λ`;
* `near_X`, `near_Y`: near `X`, `λ` is the union of the two rays `X + ℝ≥0 v₊`, `X + ℝ≥0 v₋` with
  `v₊ = A^X_{i+1}(c₊ - x')` and `v₋ = A_X(c₋ - w_X)` (`g` and `δ` are affine near `x'` and `w_X`,
  and the points of `θ₊`, `γ` mapped near `X` are near `x'`, `w_X`: `exists_near_of_unique`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-- A two-segment path read backwards has independent directions as well. -/
private theorem linearIndependent_pair_swap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a c b : E} (h : LinearIndependent ℝ ![c - a, b - c]) :
    LinearIndependent ℝ ![c - b, a - c] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h (-t) (-s) (by rw [← hst]; module)
  constructor <;> linarith [this.1, this.2]

private theorem isCompact_segment' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- Near the end `a` of a compact set `C ⊆ [a, c] ∪ T` with `a ∉ T` (`T` closed), a map `φ` that
is continuous on `C`, takes the value `φ a` only at `a`, and agrees near `a` with an affine map
`A`, runs along the ray `φ a + ℝ≥0 A.linear (c - a)`. -/
private theorem exists_near_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {C : Set E} (hC : IsCompact C) {a c : E} {T : Set E} (hT : IsClosed T) (haT : a ∉ T)
    (hCT : C ⊆ segment ℝ a c ∪ T) (ha : a ∈ C) {φ : E → Fin d → ℝ} (hφ : ContinuousOn φ C)
    (huniq : ∀ p ∈ C, φ p = φ a → p = a) {A : E →ᵃ[ℝ] Fin d → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hA : ∀ p ∈ C, dist p a < ε → φ p = A p) :
    ∃ η > 0, ∀ p ∈ C, dist (φ p) (φ a) < η →
      ∃ t : ℝ, 0 ≤ t ∧ φ p = φ a + t • A.linear (c - a) := by
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl a haT
  obtain ⟨η, hη, hnear⟩ := exists_near_of_unique hC hφ huniq (lt_min hε hε')
  refine ⟨η, hη, fun p hp hpη => ?_⟩
  have hpa := hnear p hp hpη
  have hpS : p ∈ segment ℝ a c := by
    rcases hCT hp with hp' | hp'
    · exact hp'
    · exact absurd hp' (hball (Metric.mem_ball.2 (hpa.trans_le (min_le_right _ _))))
  rw [segment_eq_image_lineMap] at hpS
  obtain ⟨t, ht, rfl⟩ := hpS
  have hAa : φ a = A a := hA a ha (by rw [dist_self]; exact hε)
  have hlin : A.linear (c - a) = A c - A a := by
    simpa using A.linear_apply_vsub c a
  refine ⟨t, ht.1, ?_⟩
  rw [hA _ hp (hpa.trans_le (min_le_left _ _)), hAa, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_module', hlin, add_comm]

namespace DisjData

variable {r d : ℕ} {D : DisjData r d}

namespace Paths

variable {i : ℕ} {hi : i + 1 < r} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
  {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
  {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (P : D.Paths i hi g δ wX wY AX AY)

theorem x_mem_θ : D.x ⟨i + 1, hi⟩ ∈ P.θ :=
  left_mem_twoSeg _ _ _

theorem y_mem_θ : D.y ⟨i + 1, hi⟩ ∈ P.θ :=
  right_mem_twoSeg _ _ _

theorem wX_mem_γ : wX ∈ P.γ :=
  left_mem_twoSeg _ _ _

theorem wY_mem_γ : wY ∈ P.γ :=
  right_mem_twoSeg _ _ _

theorem θ_subset_openFace : P.θ ⊆ openFace (D.σ ⟨i + 1, hi⟩) :=
  P.θ_sub

theorem θ_subset_space : P.θ ⊆ D.K.space := fun _ hp =>
  face_subset_space (D.exact.1 _) (openFace_subset_face _ (P.θ_sub hp))

theorem γ_subset_interior : P.γ ⊆ interior (unitCube (D.qq i)) :=
  P.γ_sub

theorem γ_subset : P.γ ⊆ unitCube (D.qq i) :=
  P.γ_sub.trans interior_subset

theorem isCompact_θ : IsCompact P.θ :=
  isCompact_twoSeg _ _ _

theorem isCompact_γ : IsCompact P.γ :=
  isCompact_twoSeg _ _ _

theorem isCompact_Λ (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    IsCompact P.Λ :=
  (P.isCompact_θ.image_of_continuousOn (hg.continuousOn.mono P.θ_subset_space)).union
    (P.isCompact_γ.image_of_continuousOn (hδ.pl.continuousOn.mono P.γ_subset))

theorem X_mem_Λ (hg : D.StepInv i g) : D.X ∈ P.Λ := by
  rw [← hg.g_x ⟨i + 1, hi⟩]
  exact mem_union_left (δ '' P.γ) (mem_image_of_mem g P.x_mem_θ)

theorem Y_mem_Λ (hg : D.StepInv i g) : D.Y ∈ P.Λ := by
  rw [← hg.g_y ⟨i + 1, hi⟩]
  exact mem_union_left (δ '' P.γ) (mem_image_of_mem g P.y_mem_θ)

/-- `g` is injective on `θ₊`. -/
private theorem injOn_θ : InjOn g P.θ := by
  obtain ⟨O, -, hO, hinj⟩ := P.injOn
  refine hinj.mono fun p hp => ?_
  exact ⟨hO hp, openFace_subset_face _ (P.θ_sub hp)⟩

private theorem θ_eq : P.θ = twoPath (D.x ⟨i + 1, hi⟩) P.cp (D.y ⟨i + 1, hi⟩) '' Icc 0 1 :=
  (twoPath_image _ _ _).symm

private theorem γ_eq : P.γ = twoPath wY P.cm wX '' Icc 0 1 :=
  ((twoPath_image _ _ _).trans (twoSeg_symm _ _ _)).symm

private theorem loop_eq_left {s : ℝ} (hs : s ≤ 1 / 2) :
    P.loop s = g (twoPath (D.x ⟨i + 1, hi⟩) P.cp (D.y ⟨i + 1, hi⟩) (2 * s)) :=
  ite_eq_left hs

private theorem loop_eq_right' {s : ℝ} (hs : ¬ s ≤ 1 / 2) :
    P.loop s = δ (twoPath wY P.cm wX (2 * s - 1)) :=
  ite_eq_right hs

private theorem loop_eq_right (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) {s : ℝ}
    (hs : 1 / 2 ≤ s) : P.loop s = δ (twoPath wY P.cm wX (2 * s - 1)) := by
  rcases hs.lt_or_eq with hs | rfl
  · exact P.loop_eq_right' (not_le.2 hs)
  · rw [P.loop_eq_left le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, twoPath_one,
      twoPath_zero, hg.g_y, hδ.δ_wY]

theorem loop_zero (hg : D.StepInv i g) : P.loop 0 = D.X := by
  rw [P.loop_eq_left (by norm_num), mul_zero, twoPath_zero, hg.g_x]

theorem loop_one (hδ : D.BallInv i g δ wX wY AX AY) : P.loop 1 = D.X := by
  rw [P.loop_eq_right' (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, twoPath_one,
    hδ.δ_wX]

/-- An affine reparametrization of the line is PL. -/
private theorem isPiecewiseAffineOn_affine (α β : ℝ) (V : Set ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun s : ℝ => α * s + β) V := by
  refine (isPiecewiseAffineOn_affineMap (AffineMap.lineMap β (α + β)) V).congr fun s _ => ?_
  simp only [AffineMap.lineMap_apply_module', smul_eq_mul]
  ring

private theorem isPolyhedron_Icc (a b : ℝ) : IsPolyhedron (Icc a b) := by
  rw [← Ici_inter_Iic]
  exact isPolyhedron_of_isConvexPolyhedron
    ((isConvexPolyhedron_Ici a).inter (isConvexPolyhedron_Iic b))

theorem loop_pl (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    TauCeti.IsPiecewiseAffineOn P.loop (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  refine TauCeti.IsPiecewiseAffineOn.union (isPolyhedron_Icc _ _) (isPolyhedron_Icc _ _) ?_ ?_
  · -- on `[0, 1/2]` the loop is `g ∘ θ₊ ∘ (2 ·)`
    have h := (isPiecewiseAffineOn_twoPath (D.x ⟨i + 1, hi⟩) P.cp (D.y ⟨i + 1, hi⟩)).comp
      (isPiecewiseAffineOn_affine 2 0 (Icc 0 (1 / 2))) (mapsTo_univ _ _)
    refine (hg.gp.1.isPiecewiseAffineOn.comp h fun s hs => ?_).congr fun s hs => ?_
    · refine P.θ_subset_space (P.θ_eq ▸ mem_image_of_mem _ ?_)
      constructor <;> linarith [hs.1, hs.2]
    · simp only [Function.comp_apply, add_zero]
      exact P.loop_eq_left hs.2
  · -- on `[1/2, 1]` it is `δ` along `γ` reversed, `w_Y → c₋ → w_X` (both are `Y` at `1/2`)
    have h := (isPiecewiseAffineOn_twoPath wY P.cm wX).comp
      (isPiecewiseAffineOn_affine 2 (-1) (Icc (1 / 2) 1)) (mapsTo_univ _ _)
    refine (hδ.pl.comp h fun s hs => ?_).congr fun s hs => ?_
    · refine P.γ_subset (P.γ_eq ▸ mem_image_of_mem _ ?_)
      constructor <;> linarith [hs.1, hs.2]
    · simp only [Function.comp_apply, ← sub_eq_add_neg]
      exact P.loop_eq_right hg hδ hs.1

theorem loop_image (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    P.loop '' Icc 0 1 = P.Λ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    by_cases h : s ≤ 1 / 2
    · rw [P.loop_eq_left h]
      refine mem_union_left _ (mem_image_of_mem g (P.θ_eq ▸ mem_image_of_mem _ ?_))
      constructor <;> linarith [hs.1]
    · rw [P.loop_eq_right' h]
      refine mem_union_right _ (mem_image_of_mem δ (P.γ_eq ▸ mem_image_of_mem _ ?_))
      constructor <;> linarith [hs.2]
  · rintro _ (⟨p, hp, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [P.θ_eq] at hp
      obtain ⟨u, hu, rfl⟩ := hp
      refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [P.loop_eq_left (by linarith [hu.2]), mul_div_cancel₀ _ two_ne_zero]
    · rw [P.γ_eq] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [P.loop_eq_right hg hδ (by linarith [hu.1]), show 2 * ((u + 1) / 2) - 1 = u by ring]

/-- Points of `δ(γ)` other than `X`, `Y` are not in `g(σ')`. -/
theorem notMem_face_of_eq_δ {w : Fin (D.qq i) → ℝ} (hw : w ∈ P.γ)
    (hwX : w ≠ wX) (hwY : w ≠ wY) {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space)
    (hgp : g p = δ w) : p ∉ face (D.σ ⟨i + 1, hi⟩) := by
  intro hpf
  obtain ⟨j, hj, hpj, -⟩ := P.sclean w hw hwX hwY p hp hgp
  have hne : j ≠ ⟨i + 1, hi⟩ := by
    rintro rfl
    simp at hj
  exact ne_of_mem_face_of_disjoint (D.exact.2.1 j _ hne) (openFace_subset_face _ hpj) hpf rfl

/-- The closed curve is simple: `λ₊ ∩ λ₋ = {X, Y}`. -/
theorem loop_injOn (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    InjOn P.loop (Ico 0 1) := by
  have hTp := twoPath_injOn P.cp_indep
  have hTm := twoPath_injOn (linearIndependent_pair_swap P.cm_indep)
  -- a point of `g(θ₊)` is not a point of `δ(γ)` off its ends
  have hmix : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, s ≤ 1 / 2 → ¬ s' ≤ 1 / 2 →
      P.loop s ≠ P.loop s' := by
    intro s hs s' hs' h h' heq
    rw [P.loop_eq_left h, P.loop_eq_right' h'] at heq
    have hu : 2 * s' - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 h'], by linarith [hs'.2]⟩
    have hw : twoPath wY P.cm wX (2 * s' - 1) ∈ P.γ := P.γ_eq ▸ mem_image_of_mem _ hu
    have hwY : twoPath wY P.cm wX (2 * s' - 1) ≠ wY := by
      intro hY
      have := hTm hu ⟨le_rfl, zero_le_one⟩ (hY.trans (twoPath_zero _ _ _).symm)
      linarith [not_le.1 h']
    have hwX : twoPath wY P.cm wX (2 * s' - 1) ≠ wX := by
      intro hX
      have := hTm hu ⟨zero_le_one, le_rfl⟩ (hX.trans (twoPath_one _ _ _).symm)
      linarith [hs'.2]
    have hp : twoPath (D.x ⟨i + 1, hi⟩) P.cp (D.y ⟨i + 1, hi⟩) (2 * s) ∈ P.θ :=
      P.θ_eq ▸ mem_image_of_mem _ ⟨by linarith [hs.1], by linarith⟩
    exact P.notMem_face_of_eq_δ hw hwX hwY (P.θ_subset_space hp) heq
      (openFace_subset_face _ (P.θ_sub hp))
  intro s hs s' hs' heq
  by_cases h : s ≤ 1 / 2 <;> by_cases h' : s' ≤ 1 / 2
  · rw [P.loop_eq_left h, P.loop_eq_left h'] at heq
    have hu : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    have hu' : 2 * s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith⟩
    have := hTp hu hu' (P.injOn_θ (P.θ_eq ▸ mem_image_of_mem _ hu)
      (P.θ_eq ▸ mem_image_of_mem _ hu') heq)
    linarith
  · exact absurd heq (hmix s hs s' hs' h h')
  · exact absurd heq.symm (hmix s' hs' s hs h' h)
  · rw [P.loop_eq_right hg hδ (not_le.1 h).le, P.loop_eq_right hg hδ (not_le.1 h').le] at heq
    have hu : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 h], by linarith [hs.2]⟩
    have hu' : 2 * s' - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 h'], by linarith [hs'.2]⟩
    have := hTm hu hu' (hδ.inj (P.γ_subset (P.γ_eq ▸ mem_image_of_mem _ hu))
      (P.γ_subset (P.γ_eq ▸ mem_image_of_mem _ hu')) heq)
    linarith

/-- **The preimages of the points of `λ`.** -/
theorem cases_Λ (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space) (hgp : g p ∈ P.Λ) :
    g p = D.X ∨ g p = D.Y ∨ (p ∈ P.θ ∧ p ≠ D.x ⟨i + 1, hi⟩ ∧ p ≠ D.y ⟨i + 1, hi⟩) ∨
      ∃ w ∈ P.γ, w ≠ wX ∧ w ≠ wY ∧ g p = δ w := by
  rcases hgp with ⟨q, hq, hgq⟩ | ⟨w, hw, hδw⟩
  · by_cases hqx : q = D.x ⟨i + 1, hi⟩
    · left
      rw [← hgq, hqx, hg.g_x]
    by_cases hqy : q = D.y ⟨i + 1, hi⟩
    · refine Or.inr (Or.inl ?_)
      rw [← hgq, hqy, hg.g_y]
    obtain rfl := P.uniq q hq hqx hqy p hp hgq.symm
    exact Or.inr (Or.inr (Or.inl ⟨hq, hqx, hqy⟩))
  · by_cases hwX : w = wX
    · left
      rw [← hδw, hwX, hδ.δ_wX]
    by_cases hwY : w = wY
    · refine Or.inr (Or.inl ?_)
      rw [← hδw, hwY, hδ.δ_wY]
    exact Or.inr (Or.inr (Or.inr ⟨w, hw, hwX, hwY, hδw.symm⟩))

/-- `θ₊`, read from `y'`: `θ₊ ⊆ [y', c₊] ∪ [x', c₊]`. -/
private theorem θ_subset_Y :
    P.θ ⊆ segment ℝ (D.y ⟨i + 1, hi⟩) P.cp ∪ segment ℝ (D.x ⟨i + 1, hi⟩) P.cp := by
  rintro p (hp | hp)
  · exact Or.inr hp
  · exact Or.inl (segment_symm ℝ P.cp (D.y ⟨i + 1, hi⟩) ▸ hp)

/-- `γ`, read from `w_Y`: `γ ⊆ [w_Y, c₋] ∪ [w_X, c₋]`. -/
private theorem γ_subset_Y : P.γ ⊆ segment ℝ wY P.cm ∪ segment ℝ wX P.cm := by
  rintro p (hp | hp)
  · exact Or.inr hp
  · exact Or.inl (segment_symm ℝ P.cm wY ▸ hp)

/-- Near `x'`, `g(θ₊)` is the ray `X + ℝ≥0 v₊`. -/
private theorem near_θ_X (hg : D.StepInv i g) : ∃ η > 0, ∀ p ∈ P.θ, dist (g p) D.X < η →
    ∃ c : ℝ, 0 ≤ c ∧ g p = D.X + c • P.vXp := by
  obtain ⟨ε, hε, hA⟩ := hg.sheet_x ⟨i + 1, hi⟩
  have h := exists_near_ray P.isCompact_θ (isCompact_segment' _ _).isClosed
    (left_notMem_segment P.cp_indep) subset_rfl P.x_mem_θ (hg.continuousOn.mono P.θ_subset_space)
    (fun p hp h => P.injOn_θ hp P.x_mem_θ h) hε
    (fun p hp hpd => hA p (openFace_subset_face _ (P.θ_sub hp)) hpd)
  rw [hg.g_x] at h
  exact h

/-- Near `y'`, `g(θ₊)` is the ray `Y + ℝ≥0 v₊`. -/
private theorem near_θ_Y (hg : D.StepInv i g) : ∃ η > 0, ∀ p ∈ P.θ, dist (g p) D.Y < η →
    ∃ c : ℝ, 0 ≤ c ∧ g p = D.Y + c • P.vYp := by
  obtain ⟨ε, hε, hA⟩ := hg.sheet_y ⟨i + 1, hi⟩
  have h := exists_near_ray P.isCompact_θ (isCompact_segment' _ _).isClosed
    (right_notMem_segment P.cp_indep) P.θ_subset_Y P.y_mem_θ
    (hg.continuousOn.mono P.θ_subset_space) (fun p hp h => P.injOn_θ hp P.y_mem_θ h) hε
    (fun p hp hpd => hA p (openFace_subset_face _ (P.θ_sub hp)) hpd)
  rw [hg.g_y] at h
  exact h

/-- Near `w_X`, `δ(γ)` is the ray `X + ℝ≥0 v₋`. -/
private theorem near_γ_X (hδ : D.BallInv i g δ wX wY AX AY) : ∃ η > 0, ∀ w ∈ P.γ,
    dist (δ w) D.X < η → ∃ c : ℝ, 0 ≤ c ∧ δ w = D.X + c • P.vXm := by
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.1 hδ.aff_wX
  have h := exists_near_ray P.isCompact_γ (isCompact_segment' _ _).isClosed
    (left_notMem_segment P.cm_indep) subset_rfl P.wX_mem_γ (hδ.pl.continuousOn.mono P.γ_subset)
    (fun w hw h => hδ.inj (P.γ_subset hw) (P.γ_subset P.wX_mem_γ) h) hε
    (fun w _ hwd => hA hwd)
  rw [hδ.δ_wX] at h
  exact h

/-- Near `w_Y`, `δ(γ)` is the ray `Y + ℝ≥0 v₋`. -/
private theorem near_γ_Y (hδ : D.BallInv i g δ wX wY AX AY) : ∃ η > 0, ∀ w ∈ P.γ,
    dist (δ w) D.Y < η → ∃ c : ℝ, 0 ≤ c ∧ δ w = D.Y + c • P.vYm := by
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.1 hδ.aff_wY
  have h := exists_near_ray P.isCompact_γ (isCompact_segment' _ _).isClosed
    (right_notMem_segment P.cm_indep) P.γ_subset_Y P.wY_mem_γ
    (hδ.pl.continuousOn.mono P.γ_subset)
    (fun w hw h => hδ.inj (P.γ_subset hw) (P.γ_subset P.wY_mem_γ) h) hε
    (fun w _ hwd => hA hwd)
  rw [hδ.δ_wY] at h
  exact h

/-- **Near `X`, `λ` is two rays.** -/
theorem near_X (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    ∃ η > 0, ∀ z ∈ P.Λ, dist z D.X < η →
      ∃ c : ℝ, 0 ≤ c ∧ (z = D.X + c • P.vXp ∨ z = D.X + c • P.vXm) := by
  obtain ⟨η₁, hη₁, h₁⟩ := P.near_θ_X hg
  obtain ⟨η₂, hη₂, h₂⟩ := P.near_γ_X hδ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  rintro _ (⟨p, hp, rfl⟩ | ⟨w, hw, rfl⟩) hz
  · obtain ⟨c, hc, h⟩ := h₁ p hp (hz.trans_le (min_le_left _ _))
    exact ⟨c, hc, Or.inl h⟩
  · obtain ⟨c, hc, h⟩ := h₂ w hw (hz.trans_le (min_le_right _ _))
    exact ⟨c, hc, Or.inr h⟩

/-- **Near `Y`, `λ` is two rays.** -/
theorem near_Y (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    ∃ η > 0, ∀ z ∈ P.Λ, dist z D.Y < η →
      ∃ c : ℝ, 0 ≤ c ∧ (z = D.Y + c • P.vYp ∨ z = D.Y + c • P.vYm) := by
  obtain ⟨η₁, hη₁, h₁⟩ := P.near_θ_Y hg
  obtain ⟨η₂, hη₂, h₂⟩ := P.near_γ_Y hδ
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  rintro _ (⟨p, hp, rfl⟩ | ⟨w, hw, rfl⟩) hz
  · obtain ⟨c, hc, h⟩ := h₁ p hp (hz.trans_le (min_le_left _ _))
    exact ⟨c, hc, Or.inl h⟩
  · obtain ⟨c, hc, h⟩ := h₂ w hw (hz.trans_le (min_le_right _ _))
    exact ⟨c, hc, Or.inr h⟩

end Paths

end DisjData

end AdmissiblePrescribable
