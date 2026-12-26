module

public import TopComb.FixedSetClosing.HandleAttachment

@[expose] public section

/-!
# The overlap of a one-handle with a manifold

The part of the one-handle that is glued to the manifold is the disjoint union of two sets, and each
of them is star-shaped with centre `(-1, 0)` in the coordinates `(h, v)`.

* `TopComb.FixedSetClosing.exists_contraction`: the contraction of the two parts.
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti unitInterval

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

variable {d : ℕ}

/-- The segment from the centre `(-1, 0)` to `q`. -/
def centerSegment (t : ℝ) (q : ℝ × Euc d) : ℝ × Euc d := (-1 + t * (q.1 + 1), t • q.2)

theorem continuous_centerSegment :
    Continuous fun p : ℝ × (ℝ × Euc d) ↦ centerSegment p.1 p.2 := by
  unfold centerSegment
  fun_prop

/-- **The set `{G > 0}` is star-shaped.** -/
theorem gauge_centerSegment {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {q : ℝ × Euc d} (hq : 0 < gauge q) :
    0 < gauge (centerSegment t q) := by
  rcases h0.lt_or_eq with h0 | rfl
  · rcases lt_max_iff.1 hq with h | h
    · refine lt_max_iff.2 (.inl ?_)
      simp only [centerSegment]
      nlinarith
    · refine lt_max_iff.2 (.inr ?_)
      simp only [centerSegment, norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [mul_pos h0 h]
  · refine lt_max_iff.2 (.inl ?_)
    simp [centerSegment]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E ≃L[ℝ] ℝ × Euc d}

/-- The inverse of the coordinates on one side of the overlap. -/
theorem exists_sideInverse (e : E ≃L[ℝ] ℝ × Euc d) (b : Bool) :
    ∃ ρ : {q : ℝ × Euc d // 0 < gauge q} → E, Continuous ρ ∧
      (∀ q, (side b (e (ρ q))).1 < 0 ∧ handleCoord b (e (ρ q)) = q) ∧
      ∀ p (hp : 0 < gauge (handleCoord b (e p))), (side b (e p)).1 < 0 →
        ρ ⟨handleCoord b (e p), hp⟩ = p := by
  have h1 : ∀ q : {q : ℝ × Euc d // 0 < gauge q}, ∃ p : E, (side b (e p)).1 < 0 ∧
      handleCoord b (e p) = q := fun q ↦ by
    obtain ⟨p, hp, hpq⟩ := exists_handleMap_of_gauge q.2
    refine ⟨e.symm (side b p), ?_, ?_⟩
    · rwa [e.apply_symm_apply, side_side]
    · rw [e.apply_symm_apply, handleCoord, side_side, hpq]
  choose ρ hρ hρ' using h1
  have h2 : ∀ p q : E, (side b (e p)).1 < 0 → (side b (e q)).1 < 0 →
      handleCoord b (e p) = handleCoord b (e q) → p = q := fun p q hp hq h ↦
    e.injective (injOn_handleCoord b (mem_sidePart_of_neg hp) (mem_sidePart_of_neg hq) h)
  refine ⟨ρ, continuous_iff_continuousAt.2 fun q ↦ ?_, fun q ↦ ⟨hρ q, hρ' q⟩,
    fun p hp hp' ↦ h2 _ _ (hρ _) hp' (hρ' _)⟩
  intro U hU
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Euc d) ∞ (fun p ↦ handleCoord b (e p)) (ρ q) :=
    (e.toDiffeomorph.isLocalDiffeomorph _).comp
      (hg := isLocalDiffeomorphAt_handleCoord (mem_sidePart_of_neg (hρ q)))
  have h4 : (fun p ↦ handleCoord b (e p)) '' (U ∩ {p | (side b (e p)).1 < 0}) ∈
      𝓝 (q : ℝ × Euc d) := by
    rw [← hρ' q, ← h3.map_nhds_eq]
    exact image_mem_map (inter_mem hU ((isOpen_sideNeg b).mem_nhds (hρ q)))
  refine mem_map.2 (mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds h4) ?_)
  rintro q' ⟨p, ⟨hp, hp'⟩, hpq⟩
  have h5 : p = ρ q' := h2 _ _ hp' (hρ q') (hpq.trans (hρ' q').symm)
  change ρ q' ∈ U
  rwa [← h5]

variable (e) in
/-- The side `b` of the overlap. -/
abbrev OverlapSide (b : Bool) : Type := {p : overlap e // (side b (e p)).1 < 0}

/-- **The two parts of the overlap are contractible**: a homotopy from the map that is constant on
the two sides to the identity. -/
theorem exists_contraction (e : E ≃L[ℝ] ℝ × Euc d) :
    ∃ (z : Bool → overlap e) (G : I × overlap e → overlap e), Continuous G ∧ (∀ p, G (1, p) = p) ∧
      (∀ b, (side b (e (z b))).1 < 0 ∧ handleCoord b (e (z b)) = (-1, 0)) ∧
      ∀ b (p : overlap e), (side b (e p)).1 < 0 → G (0, p) = z b := by
  choose ρ hρ h₁ h₂ using exists_sideInverse e
  have hg : ∀ (b : Bool) (p : overlap e), (side b (e p)).1 < 0 →
      0 < gauge (handleCoord b (e p)) := by
    rintro b ⟨p, c, hc, hp⟩ hb
    rwa [side_eq_of_neg hb hc]
  let g : ∀ b, I × OverlapSide e b → overlap e := fun b q ↦
    ⟨ρ b ⟨_, gauge_centerSegment q.1.2.1 q.1.2.2 (hg b q.2.1 q.2.2)⟩, b, (h₁ b _).1, by
      rw [(h₁ b _).2]
      exact gauge_centerSegment q.1.2.1 q.1.2.2 (hg b q.2.1 q.2.2)⟩
  have hgc : ∀ b, Continuous (g b) := fun b ↦ by
    refine ((hρ b).comp ?_).subtype_mk _
    refine Continuous.subtype_mk ?_ _
    have h3 : Continuous fun p : OverlapSide e b ↦ handleCoord b (e p.1) :=
      continuous_iff_continuousAt.2 fun p ↦ (continuousAt_handleCoord p.2).comp
        (f := fun p : OverlapSide e b ↦ e p.1) (by fun_prop)
    exact continuous_centerSegment.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (h3.comp continuous_snd))
  have hside : ∀ p : overlap e, ¬(side true (e p)).1 < 0 → (side false (e p)).1 < 0 := by
    rintro ⟨p, c, hc, hp⟩ h
    cases c
    · exact hc
    · exact (h hc).elim
  let G : I × overlap e → overlap e := fun q ↦
    if h : (side true (e q.2)).1 < 0 then g true (q.1, ⟨q.2, h⟩) else
      g false (q.1, ⟨q.2, hside q.2 h⟩)
  have hG : ∀ b t (p : overlap e) (h : (side b (e p)).1 < 0), G (t, p) = g b (t, ⟨p, h⟩) := by
    intro b t p h
    cases b
    · refine dite_eq_right fun h' ↦ ?_
      exact absurd (side_eq_of_neg h' h) (by decide)
    · exact dite_eq_left h
  have hz0 : 0 < gauge ((-1, 0) : ℝ × Euc d) := lt_max_iff.2 (.inl (by norm_num))
  let z : Bool → overlap e := fun b ↦ ⟨ρ b ⟨_, hz0⟩, b, (h₁ b _).1, by rw [(h₁ b _).2]; exact hz0⟩
  refine ⟨z, G, continuous_iff_continuousAt.2 fun ⟨t, p⟩ ↦ ?_, fun p ↦ ?_, fun b ↦ h₁ b _,
    fun b p h ↦ ?_⟩
  · obtain ⟨p, b, hb, hp⟩ := p
    have h3 : IsOpenEmbedding (Prod.map (id : I → I) (Subtype.val : OverlapSide e b → overlap e)) :=
      IsOpenEmbedding.id.prodMap
        ((isOpen_sideNeg b).preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    have h4 : ContinuousAt (G ∘ Prod.map (id : I → I) (Subtype.val : OverlapSide e b → overlap e))
        (t, ⟨⟨p, b, hb, hp⟩, hb⟩) :=
      (hgc b).continuousAt.congr (.of_forall fun q ↦ (hG b q.1 q.2.1 q.2.2).symm)
    exact h3.continuousAt_iff.1 h4
  · obtain ⟨p, b, hb, hp⟩ := p
    rw [hG b 1 _ hb]
    refine Subtype.ext ((congrArg (ρ b) (Subtype.ext ?_)).trans (h₂ b p hp hb))
    simp [centerSegment]
  · rw [hG b 0 p h]
    refine Subtype.ext (congrArg (ρ b) (Subtype.ext ?_))
    simp [centerSegment]

end TopComb.FixedSetClosing
