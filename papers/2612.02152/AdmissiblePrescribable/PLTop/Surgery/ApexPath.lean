module

public import AdmissiblePrescribable.PLTop.Surgery.ChartPush

@[expose] public section

/-!
# The apex path, avoiding extra hyperplanes (C1♭)

`exists_good_path` (`PLTop/Whitney/Path.lean`) and `exists_pushoff_margin` (`ChartPush.lean`),
with an extra finite family of affine functionals `g'` that must not vanish at the apex `c` (when
non-constant). C1♭ uses it for the open conditions of `GBase.exists_gbase`: the apex off the line
`v_X v_Y`, and `c − v_X ∉ span β_X`, `v_Y − c ∉ span β_Y`. The proofs are those of
`PLTop/Whitney/Path.lean`, with `g'` added to the family of `exists_generic_apex`.
-/

noncomputable section

open Set Filter Topology Metric Module Matrix

namespace AdmissiblePrescribable

theorem exists_good_path_avoid {q d : ℕ} {ι' : Type*} [Finite ι'] (g' : ι' → (Fin q → ℝ) →ᴬ[ℝ] ℝ) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hUo : IsOpen U) (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ j, (g' j : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 → g' j c ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ (c' : Fin q → ℝ) (r : ℝ) (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ)
        (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧ apexPath a c b s ∈ ball c' r ∧
          ball c' r ⊆ K ∧ φ c' = 0 ∧
          ∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
      (∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ 1 → ∃ s ∈ Ioo a' b', ∃ ρ > 0,
        ∃ A : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ), ∀ x ∈ ball (apexPath a c b s) ρ, G x = A x) := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hGpl
  choose m g hg using fun i => TauCeti.isConvexPolyhedron_iff.1 (hC i)
  have hcov' : unitCube q ⊆ ⋃ i, {x | ∀ l, g i l x ≤ 0} := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨i, by rw [← hg i]; exact hi⟩
  have hG' : ∀ i, EqOn G (A i) (unitCube q ∩ {x | ∀ l, g i l x ≤ 0}) := fun i x hx =>
    heq i ⟨hx.1, by rw [hg i]; exact hx.2⟩
  let gg : (Σ i, Fin (m i)) → (Fin q → ℝ) →ᴬ[ℝ] ℝ := fun k => g k.1 k.2
  obtain ⟨c, hc, h1', h2', h3'⟩ := exists_generic_apex (Sum.elim gg g') a b (midpoint ℝ a b) hε
  have hsk : skel gg ⊆ skel (Sum.elim gg g') := by
    rintro x ⟨k, k', h, h', hind⟩
    exact ⟨Sum.inl k, Sum.inl k', h, h', hind⟩
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap a c t ∉ skel gg := fun t ht hs => h1' t ht (hsk hs)
  have h2 : ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap c b t ∉ skel gg := fun t ht hs => h2' t ht (hsk hs)
  have h3 : ∀ k, (gg k : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 → gg k c ≠ 0 := fun k hk => h3' (Sum.inl k) hk
  set γ := apexPath a c b
  have hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := fun s hs =>
    hUε s hs (mem_ball.2 ((dist_apexPath_le a c b hs).trans_lt (by rwa [← dist_eq_norm])))
  have hnotskel : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ skel gg := by
    intro s hs
    simp only [γ, apexPath]
    split_ifs with h
    · exact h1 _ ⟨by linarith [hs.1], by linarith⟩
    · exact h2 _ ⟨by linarith, by linarith [hs.2]⟩
  -- a ball inside `U`
  have hballU : ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U := fun x hx => Metric.isOpen_iff.1 hUo x hx
  have hsingle : ∀ (v : Fin q → ℝ) (ρ : ℝ) (A' : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < ρ →
      v ∈ U → (∀ x ∈ ball v ρ, G x = A' x) → ∃ (c' : Fin q → ℝ) (r : ℝ)
        (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)), 0 < r ∧
        v ∈ ball c' r ∧ ball c' r ⊆ K ∧ φ c' = 0 ∧
        ∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x) := by
    intro v ρ A' hρ hv hA'
    obtain ⟨ρU, hρU, hU'⟩ := hballU v hv
    refine ⟨v, min ρ ρU, ContinuousAffineMap.const ℝ _ 0, A', A', lt_min hρ hρU,
      mem_ball_self (lt_min hρ hρU), fun x hx => hUK (hU' (ball_subset_ball (min_le_right _ _) hx)),
      rfl, fun x hx => ⟨fun _ => hA' x (ball_subset_ball (min_le_left _ _) hx),
        fun _ => hA' x (ball_subset_ball (min_le_left _ _) hx)⟩⟩
  refine ⟨c, hc, fun j hj => h3' (Sum.inr j) hj, hγU, fun s hs => ?_, fun a' b' ha' hab hb' => ?_⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [apexPath_zero a c b]
      exact hsingle a ρa Aa hρa (by rw [← apexPath_zero a c b]; exact hγU 0 hs) hAa
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · rw [apexPath_one a c b]
      exact hsingle b ρb Ab hρb (by rw [← apexPath_one a c b]; exact hγU 1 hs) hAb
    have hv := hUI (hγU s hs)
    obtain ⟨r, hr, φ, A₁, A₂, hφ, htwo⟩ := Walls.exists_two_piece g A hcov' hG' hv
      fun i l i' l' h h' hind => hnotskel s ⟨hs0, hs1⟩ ⟨⟨i, l⟩, ⟨i', l'⟩, h, h', hind⟩
    obtain ⟨ρU, hρU, hU'⟩ := hballU _ (hγU s hs)
    exact ⟨γ s, min r ρU, φ, A₁, A₂, lt_min hr hρU, mem_ball_self (lt_min hr hρU),
      fun x hx => hUK (hU' (ball_subset_ball (min_le_right _ _) hx)), hφ,
      fun x hx => htwo x (ball_subset_ball (min_le_left _ _) hx)⟩
  · -- finitely many wall parameters
    set J := {k : Σ i, Fin (m i) // (gg k : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0}
    have := Fintype.ofFinite (Σ i, Fin (m i))
    set Z : Set ℝ := ⋃ k : J, ({s | gg k (AffineMap.lineMap a c (2 * s)) = 0} ∪
      {s | gg k (AffineMap.lineMap c b (2 * s - 1)) = 0})
    have hZ : Z.Finite := by
      refine Set.finite_iUnion fun k => Set.Finite.union ?_ ?_
      · refine ((subsingleton_zero_lineMap (gg k) a c (h3 k k.2)).preimage
          (f := fun s : ℝ => 2 * s) fun x y hxy => by simpa using hxy).finite
      · have hcb : gg k c ≠ 0 := h3 k k.2
        refine ((subsingleton_zero_lineMap (gg k) b c hcb).preimage
          (f := fun s : ℝ => 1 - (2 * s - 1)) fun x y hxy => by simp at hxy; linarith).finite.subset
          fun s hs => ?_
        simp only [mem_preimage, mem_ofPred_eq]
        rw [AffineMap.lineMap_apply_one_sub]
        exact hs
    obtain ⟨s, hsI, hsZ⟩ := ((Set.Ioo_infinite hab).sdiff hZ).nonempty
    have hsI' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
    have hv := hUI (hγU s hsI')
    have hwall : ∀ i l, g i l (γ s) = 0 → (g i l : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear = 0 := by
      intro i l h0
      by_contra hl
      apply hsZ
      refine mem_iUnion.2 ⟨⟨⟨i, l⟩, hl⟩, ?_⟩
      simp only [γ, apexPath] at h0
      split_ifs at h0
      · exact Or.inl h0
      · exact Or.inr h0
    obtain ⟨ρ, hρ, A', hA'⟩ := exists_single_piece g A hcov' hG' hv hwall
    exact ⟨s, hsI, ρ, hρ, A', hA'⟩


variable {p q d : ℕ}

/-- **`exists_pushoff_margin`, with an apex off the zero sets of extra functionals.** -/
theorem exists_pushoff_margin_avoid {ι' : Type*} [Finite ι'] (g' : ι' → (Fin q → ℝ) →ᴬ[ℝ] ℝ) (h : p + q = d) (hp : 0 < p) {G : (Fin q → ℝ) → Fin d → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)) {K U : Set (Fin q → ℝ)}
    (hK : IsCompact K) (hKc : K ⊆ unitCube q) (hinj : InjOn G K) (hUo : IsOpen U)
    (hUI : U ⊆ interior (unitCube q)) (hUK : U ⊆ K) {a b : Fin q → ℝ} (hab : a ≠ b) {ε : ℝ}
    (hε : 0 < ε) (hUε : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε ⊆ U)
    {Aa Ab : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)} {ρa ρb : ℝ} (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hAa : ∀ x ∈ ball a ρa, G x = Aa x) (hAb : ∀ x ∈ ball b ρb, G x = Ab x)
    {P₀ P₁ : Matrix (Fin d) (Fin p) ℝ} (hP₀ : 0 < (blk h P₀ (linMat Aa)).det)
    (hP₁ : 0 < (blk h P₁ (linMat Ab)).det) :
    ∃ c ∈ ball (midpoint ℝ a b) ε, (∀ j, (g' j : (Fin q → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 → g' j c ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, apexPath a c b s ∈ U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, pathParam a c b (apexPath a c b s) = s) ∧
      ∃ S : Steps d p, S.N₀ = P₀ ∧ S.Nend = P₁ ∧
        (∀ k, 0 < S.a k ∧ S.a k < S.b k ∧ S.b k < 1) ∧
        (∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Fin p → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
          (∀ i, |z i| ≤ 1) → ∀ v ∈ K, G v ≠ G (apexPath a c b s) + S.disp s z) ∧
        ∃ η > 0, ∃ C', 0 ≤ C' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ (c' : Fin q → ℝ) (r : ℝ)
          (φ : (Fin q → ℝ) →ᴬ[ℝ] ℝ) (A₁ A₂ : (Fin q → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
          ball (apexPath a c b s) η ⊆ ball c' r ∧
          (∀ x ∈ ball c' r, (φ x ≤ 0 → G x = A₁ x) ∧ (0 ≤ φ x → G x = A₂ x)) ∧
          ∀ x ∈ ball (apexPath a c b s) η, ∀ N ∈ S.frames (pathParam a c b x),
            ∀ l ∈ Icc (0 : ℝ) 1, ∀ z w,
              ‖w‖ + ‖z‖ ≤ C' * ‖((1 - l) • linMat A₁ + l • linMat A₂) *ᵥ w + N *ᵥ z‖ := by
  set ε' := min ε (‖b - a‖ / (2 * q + 2)) with hε'
  have hε'0 : 0 < ε' := lt_min hε (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hab.symm))
    (by positivity))
  have hUε' : ∀ t ∈ Icc (0 : ℝ) 1, ball (AffineMap.lineMap a b t) ε' ⊆ U :=
    fun t ht => (ball_subset_ball (min_le_left _ _)).trans (hUε t ht)
  obtain ⟨c, hc, hg', hγU, hloc, hdense⟩ :=
    exists_good_path_avoid g' hGpl hUo hUI hUK hε'0 hUε' hρa hρb hAa hAb
  have hcε : c ∈ ball (midpoint ℝ a b) ε := ball_subset_ball (min_le_left _ _) hc
  obtain ⟨hm, hT⟩ := pathParam_ok hab
    (lt_of_lt_of_le (mem_ball_iff_norm.1 hc) (min_le_right _ _))
  have hπγ : ∀ s ∈ Icc (0 : ℝ) 1, pathParam a c b (apexPath a c b s) = s :=
    fun s _ => pathParam_apexPath hm hT s
  obtain ⟨l, hl⟩ := exists_chainOK h hp hinj (continuous_apexPath a c b) hloc hdense hρa hρb
    (by simpa [apexPath_zero] using hAa) (by simpa [apexPath_one] using hAb) hP₀ hP₁
  have hGc : ContinuousOn G K := hGpl.continuousOn.mono hKc
  obtain ⟨S, hS0, hS1, hab', hcol, hmar⟩ := exists_steps_margin_of_chainOK hK hGc hinj
    (continuous_apexPath a c b).continuousOn (fun s hs => hUK (hγU s hs)) hl
  exact ⟨c, hcε, hg', hγU, hπγ, S, hS0, hS1, hab', hcol,
    hmar _ (continuous_pathParam a c b) hπγ⟩


/-- The affine functional of a proper affine subspace: zero on it, with non-zero linear part. -/
theorem exists_affine_vanishing' {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} (hV : V ≠ ⊤)
    (v : Fin n → ℝ) : ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ, (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ).linear ≠ 0 ∧
      ∀ x, x - v ∈ V → g x = 0 := by
  obtain ⟨f, hf0, hfV⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.2 hV)
  set g : (Fin n → ℝ) →ᴬ[ℝ] ℝ := (LinearMap.toContinuousLinearMap f).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (-f v) with hg
  have hgx : ∀ x, g x = f x - f v := fun x => by simp [hg, sub_eq_add_neg]
  refine ⟨g, ?_, fun x hx => ?_⟩
  · intro h
    apply hf0
    refine LinearMap.ext fun x => ?_
    have h2 := (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ).linear_apply_vsub x 0
    rw [h] at h2
    have h3 : g x - g 0 = 0 := by simpa using h2.symm
    rw [hgx, hgx, map_zero] at h3
    simpa using h3
  · have := hfV hx
    simp only [LinearMap.mem_ker, map_sub] at this
    rw [hgx, this]

/-- An apex off `v + range β` gives the injectivity hypothesis of `GBase.exists_gbase`. -/
theorem inj_of_not_mem_range {n k : ℕ} {β : Matrix (Fin n) (Fin k) ℝ}
    (hβ : Function.Injective β.mulVec) {w : Fin n → ℝ}
    (hw : w ∉ LinearMap.range (Matrix.mulVecLin β)) :
    ∀ (z : Fin k → ℝ) (a : ℝ), β *ᵥ z + a • w = 0 → z = 0 ∧ a = 0 := by
  intro z a h
  have ha : a = 0 := by
    by_contra ha
    apply hw
    refine ⟨-a⁻¹ • z, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    have : β *ᵥ z = -(a • w) := eq_neg_of_add_eq_zero_left h
    rw [this, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, inv_mul_cancel₀ ha, one_smul]
  subst ha
  refine ⟨hβ (by simpa using h), rfl⟩

/-- An apex off the line through `v_X ≠ v_Y` gives the independence hypothesis of
`GBase.exists_gbase`. -/
theorem indep_of_not_mem_span {n : ℕ} {vX c vY : Fin n → ℝ} (hXY : vX ≠ vY)
    (hc : c - vX ∉ Submodule.span ℝ {vY - vX}) :
    ∀ a b : ℝ, a • (c - vX) + b • (vY - c) = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have e : (a - b) • (c - vX) = -(b • (vY - vX)) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← h]; module
  by_cases hab : a - b = 0
  · rw [hab, zero_smul, zero_eq_neg, smul_eq_zero] at e
    rcases e with hb | he
    · exact ⟨by linarith, hb⟩
    · exact absurd (sub_eq_zero.1 he).symm hXY
  · exfalso
    apply hc
    have : c - vX = (a - b)⁻¹ • ((a - b) • (c - vX)) := by
      rw [smul_smul, inv_mul_cancel₀ hab, one_smul]
    rw [this, e]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

end AdmissiblePrescribable
