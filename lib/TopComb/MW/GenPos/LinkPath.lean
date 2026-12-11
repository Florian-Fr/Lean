module

public import TopComb.PLMfd.SphereArc

@[expose] public section

/-!
# Paths in a link for the vertex sectors (for `PushOffStmt 1`)

* `TopComb.MW.SectorPath.exists_breakpoints`: a PL path on an interval has finitely many breakpoints
  such that between consecutive ones (for every finite refinement) it is affine and lies in one of
  finitely many given closed convex sets.
* `TopComb.MW.SectorPath.exists_sectorPath`: in a PL `n`-sphere `S` (`n ≥ 4`) with a bad set `B` of
  dimension `≤ n - 2`, two bad points `u₁`, `u₂` are joined by an injective PL path that is good on
  the open interval and starts and ends along prescribed segments `[u₁, a]`, `[b, u₂]` with good
  open parts. The middle part is the injective arc of lemma (C′)
  (`TopComb.IsPLSphere.joinedArc_diff`), truncated at its last visit to `[u₁, a]` and its first
  visit to `[b, u₂]` afterwards.
-/

noncomputable section

open Set Metric TopComb

namespace TopComb.MW

namespace SectorPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Breakpoints -/

/-- `s < t` are consecutive points of the finite set `T`. -/
def Consec (T : Finset ℝ) (s t : ℝ) : Prop :=
  s ∈ T ∧ t ∈ T ∧ s < t ∧ ∀ r ∈ T, ¬ (s < r ∧ r < t)

/-- Consecutive values of the increasing enumeration of a finite set are consecutive points. -/
theorem consec_orderEmbOfFin (T : Finset ℝ) {k : ℕ} (hk : k + 1 < T.card) :
    Consec T (T.orderEmbOfFin rfl ⟨k, by omega⟩) (T.orderEmbOfFin rfl ⟨k + 1, hk⟩) := by
  refine ⟨T.orderEmbOfFin_mem rfl _, T.orderEmbOfFin_mem rfl _,
    (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by omega)), fun r hr ⟨h1, h2⟩ => ?_⟩
  have hr' : r ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hr
  obtain ⟨j, rfl⟩ := hr'
  have h1' := (T.orderEmbOfFin rfl).lt_iff_lt.1 h1
  have h2' := (T.orderEmbOfFin rfl).lt_iff_lt.1 h2
  rw [Fin.lt_def] at h1' h2'
  simp only at h1' h2'
  omega

/-- **Breakpoints of a PL path.** A path piecewise affine on `[a, b]` whose image is covered by
finitely many closed convex sets has a finite set of breakpoints such that, for every finite
refinement, between consecutive points the path is affine and lies in one of the sets. -/
theorem exists_breakpoints {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseAffineOn γ (Icc a b)) {ι : Type*} [Finite ι] (F : ι → Set E)
    (hFc : ∀ j, Convex ℝ (F j)) (hFcl : ∀ j, IsClosed (F j))
    (hcov : MapsTo γ (Icc a b) (⋃ j, F j)) :
    ∃ T : Finset ℝ, a ∈ T ∧ b ∈ T ∧ (T : Set ℝ) ⊆ Icc a b ∧
      ∀ T' : Finset ℝ, T ⊆ T' → (T' : Set ℝ) ⊆ Icc a b → ∀ s t, Consec T' s t →
        (∃ A : ℝ →ᴬ[ℝ] E, EqOn γ A (Icc s t)) ∧ ∃ j, MapsTo γ (Icc s t) (F j) := by
  classical
  obtain ⟨n, C, A, hC, hcovC, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hγ
  have : Fintype ι := Fintype.ofFinite ι
  -- the pieces
  set I : Fin n × ι → Set ℝ := fun q => Icc a b ∩ C q.1 ∩ (A q.1) ⁻¹' F q.2
  have hIc : ∀ q, Convex ℝ (I q) := fun q =>
    ((convex_Icc a b).inter (hC q.1).convex).inter ((hFc q.2).affine_preimage (A q.1).toAffineMap)
  have hIcl : ∀ q, IsClosed (I q) := fun q =>
    (isClosed_Icc.inter (hC q.1).isClosed).inter ((hFcl q.2).preimage (A q.1).continuous)
  have hIsub : ∀ q, I q ⊆ Icc a b := fun q x hx => hx.1.1
  set T : Finset ℝ := ({a, b} ∪ Finset.univ.biUnion fun q => ({sInf (I q), sSup (I q)} : Finset ℝ)).filter
    (· ∈ Icc a b)
  refine ⟨T, ?_, ?_, fun x hx => (Finset.mem_filter.1 hx).2, fun T' hTT' hT' s t hst => ?_⟩
  · exact Finset.mem_filter.2 ⟨by simp, le_rfl, hab⟩
  · exact Finset.mem_filter.2 ⟨by simp, hab, le_rfl⟩
  obtain ⟨hs, ht, hlt, hcons⟩ := hst
  set m := (s + t) / 2 with hm_def
  have hsm : s < m := by rw [hm_def]; linarith
  have hmt : m < t := by rw [hm_def]; linarith
  have hm : m ∈ Icc a b := ⟨by linarith [(hT' hs).1], by linarith [(hT' ht).2]⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovC hm)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hm)
  have hmI : m ∈ I (k, j) := ⟨⟨hm, hk⟩, by
    show A k m ∈ F j
    rw [← heq k ⟨hm, hk⟩]; exact hj⟩
  have hbdd : BddBelow (I (k, j)) := ⟨a, fun x hx => (hIsub _ hx).1⟩
  have hbdd' : BddAbove (I (k, j)) := ⟨b, fun x hx => (hIsub _ hx).2⟩
  have hinf := (hIcl (k, j)).csInf_mem ⟨m, hmI⟩ hbdd
  have hsup := (hIcl (k, j)).csSup_mem ⟨m, hmI⟩ hbdd'
  have hinfT : sInf (I (k, j)) ∈ T' := hTT' (Finset.mem_filter.2 ⟨by
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨(k, j), by simp⟩, hIsub _ hinf⟩)
  have hsupT : sSup (I (k, j)) ∈ T' := hTT' (Finset.mem_filter.2 ⟨by
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨(k, j), by simp⟩, hIsub _ hsup⟩)
  have h1 : sInf (I (k, j)) ≤ s := by
    by_contra h
    push Not at h
    exact hcons _ hinfT ⟨h, (csInf_le hbdd hmI).trans_lt hmt⟩
  have h2 : t ≤ sSup (I (k, j)) := by
    by_contra h
    push Not at h
    exact hcons _ hsupT ⟨hsm.trans_le (le_csSup hbdd' hmI), h⟩
  have hsub : Icc s t ⊆ I (k, j) := fun x hx =>
    (convex_iff_ordConnected.1 (hIc (k, j))).out hinf hsup ⟨h1.trans hx.1, hx.2.trans h2⟩
  refine ⟨⟨A k, fun x hx => heq k ⟨(hsub hx).1.1, (hsub hx).1.2⟩⟩, j, fun x hx => ?_⟩
  have := (hsub hx).2
  rw [mem_preimage, ← heq k ⟨(hsub hx).1.1, (hsub hx).1.2⟩] at this
  exact this

/-! ### The sector path -/

theorem isClosed_segment (x y : E) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (AffineMap.lineMap_continuous)).isClosed

theorem lineMap_mem_segment (x y : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ segment ℝ x y := by
  rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩

open SpherePath in
/-- **The sector path.** In a PL `n`-sphere, `n ≥ 4`, two bad points are joined by an injective
PL path, good on the open interval, running along `[u₁, a]` on `[0, 1/2]` and along `[b, u₂]`
on `[3/4, 1]`. -/
theorem exists_sectorPath [FiniteDimensional ℝ E] {S B : Set E} {n : ℕ} (hS : IsPLSphere n S)
    (hn : 4 ≤ n) (hB : DimLE B ((n : ℤ) - 2)) {u₁ u₂ a b : E} (hu₁ : u₁ ∈ B) (hu₂ : u₂ ∈ B)
    (ha : a ∈ S \ B) (hb : b ∈ S \ B) (hab : a ≠ b) (hsa : segment ℝ u₁ a ⊆ S)
    (hsb : segment ℝ b u₂ ⊆ S) (hga : ∀ x ∈ segment ℝ u₁ a, x ≠ u₁ → x ∉ B)
    (hgb : ∀ x ∈ segment ℝ b u₂, x ≠ u₂ → x ∉ B)
    (hdisj : Disjoint (segment ℝ u₁ a) (segment ℝ b u₂)) :
    ∃ γ : ℝ → E, TauCeti.IsPiecewiseAffineOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = u₁ ∧
      γ 1 = u₂ ∧ MapsTo γ (Icc 0 1) S ∧ (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ B) ∧
      MapsTo γ (Icc 0 (1 / 2)) (segment ℝ u₁ a) ∧ MapsTo γ (Icc (3 / 4) 1) (segment ℝ b u₂) := by
  obtain ⟨δ, hδ, hδinj, hδ0, hδ1, hδS⟩ := hS.joinedArc_diff hn hB ha hb hab
  have hδc : ContinuousOn δ (Icc 0 1) := hδ.continuousOn
  -- the last visit to `[u₁, a]`
  set P₁ := Icc (0 : ℝ) 1 ∩ δ ⁻¹' segment ℝ u₁ a
  have hP₁ : IsClosed P₁ := hδc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_segment _ _)
  have h0P₁ : (0 : ℝ) ∈ P₁ := ⟨⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, hδ0]; exact right_mem_segment ℝ _ _⟩
  set t₁ := sSup P₁
  have ht₁ : t₁ ∈ P₁ := hP₁.csSup_mem ⟨0, h0P₁⟩ ⟨1, fun x hx => hx.1.2⟩
  have hle₁ : ∀ t ∈ P₁, t ≤ t₁ := fun t ht => le_csSup ⟨1, fun x hx => hx.1.2⟩ ht
  -- the first visit to `[b, u₂]` after `t₁`
  set P₂ := Icc t₁ 1 ∩ δ ⁻¹' segment ℝ b u₂
  have hP₂ : IsClosed P₂ := (hδc.mono (Icc_subset_Icc_left ht₁.1.1)).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_segment _ _)
  have h1P₂ : (1 : ℝ) ∈ P₂ := ⟨⟨ht₁.1.2, le_rfl⟩, by rw [mem_preimage, hδ1]; exact left_mem_segment ℝ _ _⟩
  set t₂ := sInf P₂
  have ht₂ : t₂ ∈ P₂ := hP₂.csInf_mem ⟨1, h1P₂⟩ ⟨t₁, fun x hx => hx.1.1⟩
  have hle₂ : ∀ t ∈ P₂, t₂ ≤ t := fun t ht => csInf_le ⟨t₁, fun x hx => hx.1.1⟩ ht
  have ht₁₂ : t₁ < t₂ := by
    refine lt_of_le_of_ne ht₂.1.1 fun h => ?_
    have h1 := ht₁.2
    have h2 := ht₂.2
    rw [← h] at h2
    exact Set.disjoint_left.1 hdisj h1 h2
  have ht₁I : t₁ ∈ Icc (0 : ℝ) 1 := ht₁.1
  have ht₂I : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₁I.1.trans ht₂.1.1, ht₂.1.2⟩
  set c₁ := δ t₁
  set c₂ := δ t₂
  have hc₁ : c₁ ∈ segment ℝ u₁ a := ht₁.2
  have hc₂ : c₂ ∈ segment ℝ b u₂ := ht₂.2
  have hc₁B : c₁ ∉ B := (hδS ht₁I).2
  have hc₂B : c₂ ∉ B := (hδS ht₂I).2
  have hu₁c₁ : u₁ ≠ c₁ := fun h => hc₁B (h ▸ hu₁)
  have hc₂u₂ : c₂ ≠ u₂ := fun h => hc₂B (h ▸ hu₂)
  -- the middle part, reparametrized
  set φ : ℝ →ᴬ[ℝ] ℝ := lineCAM t₁ t₂
  have hφ : ∀ s, φ s = t₁ + s * (t₂ - t₁) := fun s => by
    simp only [φ, lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  have hφI : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Icc t₁ t₂ := fun s hs => by
    rw [hφ]; constructor <;> nlinarith [hs.1, hs.2]
  have hφI' : ∀ s ∈ Icc (0 : ℝ) 1, φ s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨ht₁I.1.trans (hφI s hs).1, (hφI s hs).2.trans ht₂I.2⟩
  set μ : ℝ → E := δ ∘ φ with hμ
  set σ₁ : ℝ → E := ⇑(lineCAM u₁ c₁) with hσ₁
  set σ₂ : ℝ → E := ⇑(lineCAM c₂ u₂) with hσ₂
  set ν := concat μ σ₂ with hν
  have hμ0 : μ 0 = c₁ := by
    rw [hμ, Function.comp_apply, hφ]; simp [c₁]
  have hμ1 : μ 1 = c₂ := by
    rw [hμ, Function.comp_apply, hφ]; simp [c₂]
  have hσ₁0 : σ₁ 0 = u₁ := by rw [hσ₁, lineCAM_apply]; simp
  have hσ₁1 : σ₁ 1 = c₁ := by rw [hσ₁, lineCAM_apply]; simp
  have hσ₂0 : σ₂ 0 = c₂ := by rw [hσ₂, lineCAM_apply]; simp
  have hσ₂1 : σ₂ 1 = u₂ := by rw [hσ₂, lineCAM_apply]; simp
  have hν0 : ν 0 = c₁ := by rw [hν, concat_zero, hμ0]
  -- facts on the pieces
  have hμinj : InjOn μ (Icc 0 1) := fun s hs s' hs' h => by
    have := hδinj (hφI' s hs) (hφI' s' hs') h
    rw [hφ, hφ] at this
    have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.2 ht₁₂.ne'
    exact mul_right_cancel₀ hne (by linarith)
  have hσ₁inj : InjOn σ₁ (Icc 0 1) := fun s _ s' _ h => lineMap_injective hu₁c₁ h
  have hσ₂inj : InjOn σ₂ (Icc 0 1) := fun s _ s' _ h => lineMap_injective hc₂u₂ h
  have hσ₁seg : ∀ s ∈ Icc (0 : ℝ) 1, σ₁ s ∈ segment ℝ u₁ a := fun s hs =>
    (convex_segment u₁ a).segment_subset (left_mem_segment ℝ _ _) hc₁ (lineMap_mem_segment _ _ hs)
  have hσ₂seg : ∀ s ∈ Icc (0 : ℝ) 1, σ₂ s ∈ segment ℝ b u₂ := fun s hs =>
    (convex_segment b u₂).segment_subset hc₂ (right_mem_segment ℝ _ _) (lineMap_mem_segment _ _ hs)
  have hμ₁ : ∀ s ∈ Icc (0 : ℝ) 1, μ s ∈ segment ℝ u₁ a → s = 0 := fun s hs h => by
    have h1 := hle₁ _ ⟨hφI' s hs, h⟩
    have h2 := (hφI s hs).1
    rw [hφ] at h1
    have : s * (t₂ - t₁) = 0 := le_antisymm (by linarith) (mul_nonneg hs.1 (by linarith))
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (sub_ne_zero.2 ht₁₂.ne')
  have hμ₂ : ∀ s ∈ Icc (0 : ℝ) 1, μ s ∈ segment ℝ b u₂ → s = 1 := fun s hs h => by
    have h1 := hle₂ _ ⟨⟨(hφI s hs).1, (hφI' s hs).2⟩, h⟩
    have h2 := (hφI s hs).2
    rw [hφ] at h1 h2
    have : (1 - s) * (t₂ - t₁) = 0 := le_antisymm (by nlinarith) (mul_nonneg (by linarith [hs.2])
      (by linarith))
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (sub_ne_zero.2 ht₁₂.ne')
  have hνinj : InjOn ν (Icc 0 1) := concat_injOn hμinj hσ₂inj fun s hs t ht h => by
    have h1 := hμ₂ s hs (h ▸ hσ₂seg t ht)
    refine ⟨h1, hσ₂inj ht ⟨le_rfl, zero_le_one⟩ ?_⟩
    rw [← h, h1, hμ1, hσ₂0]
  -- the values of `ν`
  have hνval : ∀ t ∈ Icc (0 : ℝ) 1, (∃ s ∈ Icc (0 : ℝ) 1, ν t = μ s) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, ν t = σ₂ s := fun t ht => concat_mem ht
  refine ⟨concat σ₁ ν, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine concat_pl (TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _)
      (concat_pl (hδ.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _) hφI')
        (TauCeti.isPiecewiseAffineOn_continuousAffineMap _ _) (by rw [hμ1, hσ₂0])) ?_
    rw [hσ₁1, hν0]
  · refine concat_injOn hσ₁inj hνinj fun s hs t ht h => ?_
    rcases hνval t ht with ⟨r, hr, hνr⟩ | ⟨r, hr, hνr⟩
    · have hr0 := hμ₁ r hr (by rw [← hνr, ← h]; exact hσ₁seg s hs)
      have ht0 : t = 0 := by
        by_contra hne
        have : ν t = ν 0 := by rw [hνr, hr0, hν0, hμ0]
        exact hne (hνinj ht ⟨le_rfl, zero_le_one⟩ this)
      refine ⟨hσ₁inj hs ⟨zero_le_one, le_rfl⟩ ?_, ht0⟩
      rw [h, ht0, hν0, hσ₁1]
    · exact absurd (hνr ▸ h ▸ hσ₁seg s hs) (Set.disjoint_right.1 hdisj (hσ₂seg r hr))
  · rw [concat_zero, hσ₁0]
  · rw [concat_one, hν, concat_one, hσ₂1]
  · intro t ht
    rcases concat_mem (γ := σ₁) (γ' := ν) ht with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
    · rw [h]; exact hsa (hσ₁seg s hs)
    · rw [h]
      rcases hνval s hs with ⟨r, hr, h'⟩ | ⟨r, hr, h'⟩
      · rw [h']; exact (hδS (hφI' r hr)).1
      · rw [h']; exact hsb (hσ₂seg r hr)
  · intro t ht
    rw [hν]
    simp only [concat]
    split_ifs with h1 h2
    · refine hga _ (hσ₁seg _ ⟨by linarith [ht.1], by linarith⟩) fun h => ?_
      have : σ₁ (2 * t) = σ₁ 0 := by rw [h, hσ₁0]
      have := hσ₁inj ⟨by linarith [ht.1], by linarith⟩ ⟨le_rfl, zero_le_one⟩ this
      linarith [ht.1]
    · exact (hδS (hφI' _ ⟨by linarith, by linarith⟩)).2
    · refine hgb _ (hσ₂seg _ ⟨by linarith, by linarith [ht.2]⟩) fun h => ?_
      have : σ₂ (2 * (2 * t - 1) - 1) = σ₂ 1 := by rw [h, hσ₂1]
      have := hσ₂inj ⟨by linarith, by linarith [ht.2]⟩ ⟨zero_le_one, le_rfl⟩ this
      linarith [ht.2]
  · intro t ht
    simp only [concat, show t ≤ 1 / 2 from ht.2, ↓reduceIte]
    exact hσ₁seg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    rw [hν]
    simp only [concat]
    split_ifs with h1 h2
    · linarith [ht.1]
    · have : 2 * (2 * t - 1) = 1 := by linarith [ht.1]
      rw [this, show μ 1 = c₂ from hμ1]
      exact hc₂
    · exact hσ₂seg _ ⟨by linarith, by linarith [ht.2]⟩

end SectorPath

end TopComb.MW
