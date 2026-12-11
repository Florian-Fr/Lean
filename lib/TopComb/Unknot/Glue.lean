module

public import TopComb.Unknot.Standard

@[expose] public section

/-!
# Gluing standard pairs (A5 (a), (b); E1)

This file proves the gluing statements for standard pairs (A5) and the passage from balls to spheres
(E1).

## Main results

* `TopComb.exists_plEquiv_hemisphere`: the model ball pair is the hemisphere pair
  `(crossSphere (m+2) ∩ {s · x₀ ≥ 0}, … ∩ coordSub)` of the model sphere, by a PL homeomorphism
  that is `x ↦ (0, x)` on the boundary sphere (the cone from the pole on the equator).
* **A5 (a)** `TopComb.IsStdBallPair.exists_glue`, `TopComb.IsStdBallPair.isStdSpherePair_union`: two
  standard `(q, n)` ball pairs that meet exactly in their common boundary, with matching
  sub-balls there, form a standard `(q, n)` sphere pair; the PL homeomorphism from the model sends
  the hemisphere `{x₀ ≤ 0}` onto the second ball.
* **A5 (b)** `TopComb.IsStdBallPair.exists_face`: a standard `(q, n)` ball pair `(B, D)` whose
  boundary sphere pair is cut into two standard `(q−1, n−1)` ball pairs `(F, F ∩ D)`,
  `(F', F' ∩ D)` (`n ≥ 1`) is PL homeomorphic, as a triad, to the model ball pair with the lower
  hemisphere of its boundary as the face.
* **E1** `TopComb.IsSpherePair.isStdSpherePair_of`, `TopComb.unknotSphereStmt_of`: `Sₙ` from `Pₙ`, local
  flatness of sphere pairs (B3) and the complement of a ball in a sphere (RS 3.13).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV, p. IV-3 (balls ⇒
  spheres), Lemma 18, Lemma 19.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Cor. 3.13,
  Ch. 7.
-/

noncomputable section

open Set TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Hemispheres of the model sphere are model balls -/

/-- The hemisphere `crossSphere (m+2) ∩ {s · x₀ ≥ 0}` (`s = ±1`) is the model `(m+1, n)` ball pair,
by a PL homeomorphism that is `x ↦ (0, x)` on the boundary sphere and carries the boundary sphere
exactly onto the equator. -/
theorem exists_plEquiv_hemisphere {m n : ℕ} (hnm : n ≤ m + 1) {s : ℝ}
    (hs : |s| = 1) :
    ∃ Ψ : PLEquiv (crossBall (m + 1)) (hemisphere (m + 1) s),
      Ψ.MapsPair (coordSub (m + 1) n) (coordSub (m + 2) (n + 1)) ∧
      Ψ.MapsPair (crossSphere (m + 1)) (equator (m + 1)) ∧
      ∀ y (hy : y ∈ crossSphere (m + 1)),
        (Ψ.toHomeomorph ⟨y, crossSphere_subset_crossBall hy⟩ : Fin (m + 2) → ℝ) =
          consZero (m + 1) y := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hφ : (plEquivEquator (m + 1)).MapsPair (coordSub (m + 1) n)
      (equator (m + 1) ∩ coordSub (m + 2) (n + 1)) := fun x => by
    rw [← plEquivEquator_mapsPair x]
    exact ⟨fun h => h.2, fun h => ⟨Subtype.coe_prop _, h⟩⟩
  have hH := coneSet_hemisphere (q := m + 1) (Nat.succ_pos m) hs
  obtain ⟨Φ, hΦ, hΦb⟩ : ∃ Φ : PLEquiv (crossBall (m + 1))
      (coneSet (s • Pi.single 0 1) (equator (m + 1))),
      (∀ x, (Φ.toHomeomorph x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) s ∩ coordSub (m + 2) (n + 1)
        ↔ (x : Fin (m + 1) → ℝ) ∈ coordSub (m + 1) n) ∧
      ∀ y (hy : y ∈ crossSphere (m + 1)),
        (Φ.toHomeomorph ⟨y, crossSphere_subset_crossBall hy⟩ : Fin (m + 2) → ℝ) =
          (plEquivEquator (m + 1)).toHomeomorph ⟨y, hy⟩ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨Φ, hΦ, hΦb, -⟩ := exists_coneExtension_model_zero (plEquivEquator (m + 1))
        (isConeInjective_hemisphere (q := m + 1) hs0)
      exact ⟨Φ, fun x => by rw [hemisphere_inter_coordSub_one hs, ← hΦ x], hΦb⟩
    · obtain ⟨Φ, hΦ, hΦb, -⟩ := exists_coneExtension_model hn hnm inter_subset_left
        (plEquivEquator (m + 1)) hφ (isConeInjective_hemisphere (q := m + 1) hs0)
      have hHL := coneSet_hemisphere_coordSub (q := m + 1) (Nat.succ_le_succ hn)
        (Nat.succ_le_succ hnm) hs
      exact ⟨Φ, fun x => by rw [← hΦ x, hHL], hΦb⟩
  refine ⟨Φ.cast rfl hH, fun x => ?_, fun x => ?_, fun y hy => ?_⟩
  · rw [PLEquiv.cast_apply, ← hΦ x]
    exact ⟨fun h => ⟨hH.subset (Subtype.coe_prop _), h⟩, fun h => h.2⟩
  · rw [PLEquiv.cast_apply]
    constructor
    · intro hx
      set y := dropZero (m + 1) (Φ.toHomeomorph ⟨x, _⟩ : Fin (m + 2) → ℝ)
      have hcons : consZero (m + 1) y = Φ.toHomeomorph ⟨x, _⟩ := consZero_dropZero hx.2
      have hy : y ∈ crossSphere (m + 1) := by
        rw [mem_crossSphere, ← l1Norm_consZero, hcons]
        exact hx.1
      have h1 := hΦb y hy
      rw [plEquivEquator_apply] at h1
      simp only at h1
      rw [hcons] at h1
      have := congrArg Subtype.val (Φ.toHomeomorph.injective (Subtype.ext h1))
      simp only at this
      rw [← this]
      exact hy
    · intro hx
      rw [hΦb x hx, plEquivEquator_apply]
      exact ⟨by rw [mem_crossSphere, l1Norm_consZero]; exact hx, consZero_apply_zero _⟩
  · rw [PLEquiv.cast_apply, hΦb y hy, plEquivEquator_apply]

theorem hemisphere_union_hemisphere (m : ℕ) :
    hemisphere m 1 ∪ hemisphere m (-1) = crossSphere (m + 1) := by
  ext x
  simp only [hemisphere, mem_union, mem_inter_iff, mem_ofPred_eq, one_mul, neg_one_mul,
    neg_nonneg]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total 0 (x 0) with h0 | h0
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h0⟩

theorem hemisphere_inter_hemisphere (m : ℕ) :
    hemisphere m 1 ∩ hemisphere m (-1) = equator m := by
  ext x
  simp only [hemisphere, equator, mem_inter_iff, mem_ofPred_eq, one_mul, neg_one_mul,
    neg_nonneg]
  constructor
  · rintro ⟨⟨h, h1⟩, -, h2⟩
    exact ⟨h, le_antisymm h2 h1⟩
  · rintro ⟨h, h0⟩
    exact ⟨⟨h, h0.ge⟩, h, h0.le⟩

/-! ### A5 (a): two standard ball pairs glued along the boundary -/

omit [FiniteDimensional ℝ E] in
/-- The boundary sphere of a standard pair, as a PL homeomorphism from the model sphere. -/
theorem PLEquiv.mapsPair_crossSphere_plBoundary {q : ℕ} {B : Set E}
    (e : PLEquiv (crossBall q) B) : e.MapsPair (crossSphere q) (plBoundary q B) := fun x => by
  rw [e.image_plBoundary (isPLBall_crossBall q), plBoundary_crossBall]

/-- **A5 (a), gluing two standard ball pairs** (Zeeman Lemma 18, corollary). Let `(B₁, D₁)` and
`(B₂, D₂)` be standard `(m+1, n)` ball pairs with `B₁ ∩ B₂ = ∂B₁ = ∂B₂` and
`D₁ ∩ ∂B₁ = D₂ ∩ ∂B₂`. Then there is a PL homeomorphism of the model `(m+1, n)` sphere pair onto
`(B₁ ∪ B₂, D₁ ∪ D₂)` that carries the hemisphere `{x₀ ≤ 0}` onto `B₂` (and `{x₀ ≥ 0}` onto `B₁`). -/
theorem IsStdBallPair.exists_glue {m n : ℕ} {B₁ D₁ B₂ D₂ : Set E}
    (h₁ : IsStdBallPair (m + 1) n B₁ D₁) (h₂ : IsStdBallPair (m + 1) n B₂ D₂)
    (hB : B₁ ∩ B₂ = plBoundary (m + 1) B₁)
    (hB₂ : plBoundary (m + 1) B₂ = plBoundary (m + 1) B₁)
    (hD : D₁ ∩ plBoundary (m + 1) B₁ = D₂ ∩ plBoundary (m + 1) B₂) :
    ∃ e : PLEquiv (crossSphere (m + 2)) (B₁ ∪ B₂),
      e.MapsPair (coordSub (m + 2) (n + 1)) (D₁ ∪ D₂) ∧
      e.MapsPair (hemisphere (m + 1) 1) B₁ ∧ e.MapsPair (hemisphere (m + 1) (-1)) B₂ := by
  obtain ⟨hnm, hDB₁, e₁, he₁⟩ := h₁
  obtain ⟨-, hDB₂, e₂, he₂⟩ := h₂
  -- the two halves of the model sphere
  obtain ⟨ΨP, hΨPp, hΨPe, hΨPb⟩ := exists_plEquiv_hemisphere hnm (s := 1) (by simp)
  obtain ⟨ΨM, hΨMp, hΨMe, hΨMb⟩ := exists_plEquiv_hemisphere hnm (s := -1) (by simp)
  -- the boundary maps and the correcting homeomorphism `G` of the model ball
  have hsB₁ := e₁.mapsPair_crossSphere_plBoundary
  have hsB₂ := e₂.mapsPair_crossSphere_plBoundary
  rw [hB₂] at hsB₂
  let b₁ := e₁.restrictPair (crossSphere_subset_crossBall) (plBoundary_subset _ _) hsB₁
  let b₂ := e₂.restrictPair (crossSphere_subset_crossBall) (hB₂ ▸ plBoundary_subset _ _) hsB₂
  have hb₁ : ∀ y : crossSphere (m + 1), (b₁.toHomeomorph y : E) =
      e₁.toHomeomorph ⟨y, crossSphere_subset_crossBall y.2⟩ := PLEquiv.restrictPair_apply _ _ _ _
  have hb₂ : ∀ y : crossSphere (m + 1), (b₂.toHomeomorph y : E) =
      e₂.toHomeomorph ⟨y, crossSphere_subset_crossBall y.2⟩ := PLEquiv.restrictPair_apply _ _ _ _
  let h := b₁.trans b₂.symm
  have hh : ∀ y : crossSphere (m + 1),
      (e₂.toHomeomorph ⟨h.toHomeomorph y, crossSphere_subset_crossBall (h.toHomeomorph y).2⟩ :
        E) = e₁.toHomeomorph ⟨y, crossSphere_subset_crossBall y.2⟩ := fun y => by
    rw [← hb₂, ← hb₁]
    show ((b₂.toHomeomorph (b₂.toHomeomorph.symm (b₁.toHomeomorph y))) : E) = _
    rw [Homeomorph.apply_symm_apply]
  -- `D₂ ∩ B₁ ⊆ D₁` and `D₁ ∩ B₂ ⊆ D₂`
  have hD₂₁ : ∀ z ∈ D₂, z ∈ B₁ → z ∈ D₁ := fun z hz hz₁ => by
    have hzb : z ∈ plBoundary (m + 1) B₁ := hB.subset ⟨hz₁, hDB₂ hz⟩
    have : z ∈ D₂ ∩ plBoundary (m + 1) B₂ := ⟨hz, hB₂.ge hzb⟩
    rw [← hD] at this
    exact this.1
  have hD₁₂ : ∀ z ∈ D₁, z ∈ B₂ → z ∈ D₂ := fun z hz hz₂ => by
    have hzb : z ∈ plBoundary (m + 1) B₁ := hB.subset ⟨hDB₁ hz, hz₂⟩
    have : z ∈ D₁ ∩ plBoundary (m + 1) B₁ := ⟨hz, hzb⟩
    rw [hD] at this
    exact this.1
  have hhp : h.MapsPair (coordSub (m + 1) n) (coordSub (m + 1) n) := fun y => by
    rw [← he₂ ⟨h.toHomeomorph y, crossSphere_subset_crossBall (h.toHomeomorph y).2⟩, hh y,
      ← he₁ ⟨(y : Fin (m + 1) → ℝ), crossSphere_subset_crossBall y.2⟩]
    have hyb : (e₁.toHomeomorph ⟨y, crossSphere_subset_crossBall y.2⟩ : E) ∈ plBoundary (m + 1) B₁ :=
      (hsB₁ _).2 y.2
    exact ⟨fun h2 => hD₂₁ _ h2 (Subtype.coe_prop _),
      fun h1 => hD₁₂ _ h1 (hB.ge hyb).2⟩
  obtain ⟨G, hGp, hGb⟩ := exists_extend_crossSphere hnm h hhp
  -- the two pieces
  let ψP := ΨP.symm.trans e₁
  let ψM := ΨM.symm.trans (G.trans e₂)
  have hψP : ∀ x : hemisphere (m + 1) 1,
      (ψP.toHomeomorph x : E) = e₁.toHomeomorph (ΨP.toHomeomorph.symm x) := fun _ => rfl
  have hψM : ∀ x : hemisphere (m + 1) (-1),
      (ψM.toHomeomorph x : E) = e₂.toHomeomorph (G.toHomeomorph (ΨM.toHomeomorph.symm x)) :=
    fun _ => rfl
  -- inverse images of equator points
  have hinvP : ∀ y (hy : y ∈ crossSphere (m + 1)) (hx : consZero (m + 1) y ∈ hemisphere (m + 1) 1),
      ΨP.toHomeomorph.symm ⟨_, hx⟩ = ⟨y, crossSphere_subset_crossBall hy⟩ := fun y hy hx => by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hΨPb y hy).symm
  have hinvM : ∀ y (hy : y ∈ crossSphere (m + 1)) (hx : consZero (m + 1) y ∈ hemisphere (m + 1) (-1)),
      ΨM.toHomeomorph.symm ⟨_, hx⟩ = ⟨y, crossSphere_subset_crossBall hy⟩ := fun y hy hx => by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hΨMb y hy).symm
  have hequator : ∀ x ∈ equator (m + 1), dropZero (m + 1) x ∈ crossSphere (m + 1) ∧
      consZero (m + 1) (dropZero (m + 1) x) = x := fun x hx => by
    have hc := consZero_dropZero hx.2
    refine ⟨?_, hc⟩
    rw [mem_crossSphere, ← l1Norm_consZero, hc]
    exact hx.1
  have hpolyP : IsCompactPolyhedron (hemisphere (m + 1) 1) :=
    ΨP.isCompactPolyhedron (isCompactPolyhedron_crossBall _)
  have hpolyM : IsCompactPolyhedron (hemisphere (m + 1) (-1)) :=
    ΨM.isCompactPolyhedron (isCompactPolyhedron_crossBall _)
  obtain ⟨e, heqP, heqM⟩ := PLEquiv.exists_union hpolyP hpolyM ψP ψM
    (fun x hxP hxM => by
      have hxe : x ∈ equator (m + 1) := (hemisphere_inter_hemisphere (m + 1)).subset ⟨hxP, hxM⟩
      obtain ⟨hy, hc⟩ := hequator x hxe
      rw [hψP, hψM]
      have hxP2 : consZero (m + 1) (dropZero (m + 1) x) ∈ hemisphere (m + 1) 1 := by
        rw [hc]; exact hxP
      have hxM2 : consZero (m + 1) (dropZero (m + 1) x) ∈ hemisphere (m + 1) (-1) := by
        rw [hc]; exact hxM
      have eP := hinvP _ hy hxP2
      have eM := hinvM _ hy hxM2
      have hxP' : (⟨x, hxP⟩ : hemisphere (m + 1) 1) = ⟨_, hxP2⟩ := Subtype.ext hc.symm
      have hxM' : (⟨x, hxM⟩ : hemisphere (m + 1) (-1)) = ⟨_, hxM2⟩ := Subtype.ext hc.symm
      rw [hxP', hxM', eP, eM]
      have hG := hGb _ hy
      have : G.toHomeomorph ⟨dropZero (m + 1) x, crossSphere_subset_crossBall hy⟩ =
          ⟨h.toHomeomorph ⟨_, hy⟩, crossSphere_subset_crossBall (h.toHomeomorph ⟨_, hy⟩).2⟩ :=
        Subtype.ext hG
      rw [this, hh])
    (fun z ⟨hz₁, hz₂⟩ => by
      have hzb : z ∈ plBoundary (m + 1) B₁ := hB.subset ⟨hz₁, hz₂⟩
      obtain ⟨y, hy, rfl⟩ := (hsB₁.eq_image (plBoundary_subset _ _)).subset hzb
      have hy' : (y : Fin (m + 1) → ℝ) ∈ crossSphere (m + 1) := hy
      have hxP : consZero (m + 1) y ∈ hemisphere (m + 1) 1 :=
        equator_subset_hemisphere _ (by
          refine ⟨by rw [mem_crossSphere, l1Norm_consZero]; exact hy', consZero_apply_zero _⟩)
      refine ⟨_, hxP, equator_subset_hemisphere _ ⟨hxP.1, consZero_apply_zero _⟩, ?_⟩
      rw [hψP, hinvP _ hy' hxP])
  have hU := hemisphere_union_hemisphere (m + 1)
  refine ⟨e.cast hU rfl, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [PLEquiv.cast_apply]
    rcases (hU.ge x.2 : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1))
      with hx | hx
    · rw [show (⟨x, _⟩ : ↥(hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1))) = ⟨x, Or.inl hx⟩
        from rfl, heqP x hx, hψP]
      set w := ΨP.toHomeomorph.symm ⟨x, hx⟩
      have hxw : (ΨP.toHomeomorph w : Fin (m + 2) → ℝ) = x := by simp [w]
      rw [← hxw, hΨPp w, ← he₁ w]
      exact ⟨fun h' => h'.elim id fun h2 => hD₂₁ _ h2 (Subtype.coe_prop _), Or.inl⟩
    · rw [show (⟨x, _⟩ : ↥(hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1))) = ⟨x, Or.inr hx⟩
        from rfl, heqM x hx, hψM]
      set w := ΨM.toHomeomorph.symm ⟨x, hx⟩
      have hxw : (ΨM.toHomeomorph w : Fin (m + 2) → ℝ) = x := by simp [w]
      rw [← hxw, hΨMp w, ← hGp w, ← he₂ (G.toHomeomorph w)]
      exact ⟨fun h' => h'.elim (fun h1 => hD₁₂ _ h1 (Subtype.coe_prop _)) id, Or.inr⟩
  · rw [PLEquiv.cast_apply]
    by_cases hx : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1
    · rw [show (⟨x, _⟩ : ↥(hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1))) = ⟨x, Or.inl hx⟩
        from rfl, heqP x hx]
      exact ⟨fun _ => hx, fun _ => Subtype.coe_prop _⟩
    · have hx' : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) (-1) :=
        (hU.ge x.2 : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1)).resolve_left hx
      rw [show (⟨x, _⟩ : ↥(hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1))) = ⟨x, Or.inr hx'⟩
        from rfl, heqM x hx']
      refine ⟨fun h1 => absurd ?_ hx, fun h => absurd h hx⟩
      -- a point of `B₂` in `B₁` lies on the common boundary, the image of the equator
      have hzb : (ψM.toHomeomorph ⟨x, hx'⟩ : E) ∈ plBoundary (m + 1) B₁ :=
        hB.subset ⟨h1, Subtype.coe_prop _⟩
      rw [hψM, ← hB₂] at hzb
      have hw := (e₂.mapsPair_crossSphere_plBoundary _).1 hzb
      have hG' := (G.mapsPair_crossSphere_plBoundary (ΨM.toHomeomorph.symm ⟨x, hx'⟩)).1
        (by rw [plBoundary_crossBall]; exact hw)
      have hxe := (hΨMe _).2 hG'
      simp only [Homeomorph.apply_symm_apply] at hxe
      exact equator_subset_hemisphere _ hxe
  · rw [PLEquiv.cast_apply]
    by_cases hx : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) (-1)
    · rw [show (⟨x, _⟩ : ↥(hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1))) = ⟨x, Or.inr hx⟩
        from rfl, heqM x hx]
      exact ⟨fun _ => hx, fun _ => Subtype.coe_prop _⟩
    · have hx' : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1 :=
        (hU.ge x.2 : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1)).resolve_right hx
      rw [show (⟨x, _⟩ : ↥(hemisphere (m + 1) 1 ∪ hemisphere (m + 1) (-1))) = ⟨x, Or.inl hx'⟩
        from rfl, heqP x hx']
      refine ⟨fun h2 => absurd ?_ hx, fun h => absurd h hx⟩
      have hzb : (ψP.toHomeomorph ⟨x, hx'⟩ : E) ∈ plBoundary (m + 1) B₁ :=
        hB.subset ⟨Subtype.coe_prop _, h2⟩
      rw [hψP] at hzb
      have hw := (hsB₁ _).1 hzb
      have hxe := (hΨPe _).2 hw
      simp only [Homeomorph.apply_symm_apply] at hxe
      exact equator_subset_hemisphere _ hxe

end TopComb

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A5 (a)**, existence form: two standard `(m+1, n)` ball pairs meeting exactly in their
common boundary, with matching sub-balls there, form a standard `(m+1, n)` sphere pair. -/
theorem IsStdBallPair.isStdSpherePair_union {m n : ℕ} {B₁ D₁ B₂ D₂ : Set E}
    (h₁ : IsStdBallPair (m + 1) n B₁ D₁) (h₂ : IsStdBallPair (m + 1) n B₂ D₂)
    (hB : B₁ ∩ B₂ = plBoundary (m + 1) B₁)
    (hB₂ : plBoundary (m + 1) B₂ = plBoundary (m + 1) B₁)
    (hD : D₁ ∩ plBoundary (m + 1) B₁ = D₂ ∩ plBoundary (m + 1) B₂) :
    IsStdSpherePair (m + 1) n (B₁ ∪ B₂) (D₁ ∪ D₂) := by
  obtain ⟨e, he, -, -⟩ := h₁.exists_glue h₂ hB hB₂ hD
  exact ⟨h₁.1, union_subset_union h₁.2.1 h₂.2.1, e, he⟩

/-- **A5 (b), standard faces.** Let `(B, D)` be a standard `(m+2, n)` ball pair, `n ≥ 1`, whose
boundary is the union of two `(m+1)`-balls `F`, `F'` with `F ∩ F' = ∂F = ∂F'`, such that
`(F, F ∩ D)` and `(F', F' ∩ D)` are standard `(m+1, n−1)` ball pairs. Then `(B, D; F)` is PL
homeomorphic to the model ball pair with the lower hemisphere `{x₀ ≤ 0}` of its boundary as `F`. -/
theorem IsStdBallPair.exists_face {m n : ℕ} (hn : 1 ≤ n) {B D F F' : Set E}
    (h : IsStdBallPair (m + 2) n B D) (hF : IsStdBallPair (m + 1) (n - 1) F (F ∩ D))
    (hF' : IsStdBallPair (m + 1) (n - 1) F' (F' ∩ D))
    (hFF' : F ∪ F' = plBoundary (m + 2) B) (hI : F ∩ F' = plBoundary (m + 1) F)
    (hbd : plBoundary (m + 1) F' = plBoundary (m + 1) F) :
    ∃ e : PLEquiv (crossBall (m + 2)) B, e.MapsPair (coordSub (m + 2) n) D ∧
      e.MapsPair (hemisphere (m + 1) (-1)) F := by
  obtain ⟨hnm, hDB, eB, heB⟩ := h
  have hn1 : n - 1 + 1 = n := by omega
  -- glue `F'` (upper) and `F` (lower)
  obtain ⟨σ, hσ, -, hσF⟩ := hF'.exists_glue hF
    (by rw [inter_comm, hI, hbd]) hbd.symm
    (by
      rw [hbd]
      ext z
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨⟨(hI.ge h3).1, h2⟩, h3⟩
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨⟨(hI.ge h3).2, h2⟩, h3⟩)
  have hU : F' ∪ F = plBoundary (m + 2) B := by rw [union_comm, hFF']
  rw [hn1] at hσ
  let σ' := σ.cast rfl hU
  have hσ' : ∀ x : crossSphere (m + 2), (σ'.toHomeomorph x : E) = σ.toHomeomorph x :=
    fun x => PLEquiv.cast_apply _ _ _ _
  -- the boundary of `eB`
  have hsB := eB.mapsPair_crossSphere_plBoundary
  let b := eB.restrictPair crossSphere_subset_crossBall (plBoundary_subset _ _) hsB
  have hb : ∀ y : crossSphere (m + 2), (b.toHomeomorph y : E) =
      eB.toHomeomorph ⟨y, crossSphere_subset_crossBall y.2⟩ := PLEquiv.restrictPair_apply _ _ _ _
  let g := σ'.trans b.symm
  have hg : ∀ y : crossSphere (m + 2),
      (eB.toHomeomorph ⟨g.toHomeomorph y, crossSphere_subset_crossBall (g.toHomeomorph y).2⟩ :
        E) = σ.toHomeomorph y := fun y => by
    rw [← hb, ← hσ']
    show ((b.toHomeomorph (b.toHomeomorph.symm (σ'.toHomeomorph y))) : E) = _
    rw [Homeomorph.apply_symm_apply]
  have hgp : g.MapsPair (coordSub (m + 2) n) (coordSub (m + 2) n) := fun y => by
    rw [← heB ⟨g.toHomeomorph y, crossSphere_subset_crossBall (g.toHomeomorph y).2⟩, hg y,
      ← hσ y]
    have hyb : (σ.toHomeomorph y : E) ∈ F' ∪ F := Subtype.coe_prop _
    constructor
    · intro hD
      rcases hyb with h' | h'
      · exact Or.inl ⟨h', hD⟩
      · exact Or.inr ⟨h', hD⟩
    · rintro (h' | h')
      · exact h'.2
      · exact h'.2
  obtain ⟨G, hGp, hGb⟩ := exists_extend_crossSphere hnm g hgp
  refine ⟨G.trans eB, hGp.trans heB, fun x => ?_⟩
  show (eB.toHomeomorph (G.toHomeomorph x) : E) ∈ F ↔ (x : Fin (m + 2) → ℝ) ∈ _
  by_cases hx : (x : Fin (m + 2) → ℝ) ∈ crossSphere (m + 2)
  · have hG := hGb _ hx
    have : G.toHomeomorph x = ⟨g.toHomeomorph ⟨x, hx⟩,
        crossSphere_subset_crossBall (g.toHomeomorph ⟨x, hx⟩).2⟩ := Subtype.ext hG
    rw [this, hg ⟨x, hx⟩]
    exact hσF ⟨x, hx⟩
  · refine ⟨fun hxF => absurd ?_ hx, fun hx' => absurd hx'.1 hx⟩
    have hb' : (eB.toHomeomorph (G.toHomeomorph x) : E) ∈ plBoundary (m + 2) B :=
      hFF' ▸ Or.inl hxF
    have h1 := (hsB _).1 hb'
    have h2 := (G.mapsPair_crossSphere_plBoundary x).1 (by rw [plBoundary_crossBall]; exact h1)
    exact h2

/-! ### E1: spheres from balls -/

omit [FiniteDimensional ℝ E] in
theorem IsPLSphere.isCompact {n : ℕ} {S : Set E} (h : IsPLSphere n S) : IsCompact S := by
  obtain ⟨e⟩ := h
  have : CompactSpace (frontier (TopComb.unitCube (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompactPolyhedron_frontier_unitCube (n + 1)).isCompact
  have h := isCompact_range (continuous_subtype_val.comp e.toHomeomorph.continuous)
  rwa [e.toHomeomorph.surjective.range_comp, Subtype.range_coe] at h

omit [FiniteDimensional ℝ E] in
theorem IsPLSphere.nonempty {n : ℕ} {S : Set E} (h : IsPLSphere n S) : S.Nonempty := by
  obtain ⟨e⟩ := h
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ frontier (TopComb.unitCube (n + 1)) := by
    rw [frontier_unitCube]
    exact ⟨⟨le_rfl, zero_le_one⟩, 0, Or.inl rfl⟩
  exact ⟨_, (e.toHomeomorph ⟨0, h0⟩).2⟩

/-- **E1, `Sₙ` from `Pₙ`** (Zeeman p. IV-3), for one sphere pair. Let `(S, T)` be a locally flat
`(m+1, n)` sphere pair in a space where proper `(m+1, n)` ball pairs are standard, and
assume the complement of a ball in a sphere is a ball (`BallComplementStmt`). Then `(S, T)` is
standard: a standard star pair `(U, U ∩ T)` at a point of `T` and its complement are standard ball
pairs glued along their common boundary (A5 (a)). -/
theorem IsSpherePair.isStdSpherePair_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m n : ℕ} {S T : Set E}
    (hST : IsSpherePair (m + 1) n S T) (hlf : IsLocallyFlatPair (m + 1) n S T)
    (hBC : BallComplementStmt)
    (hP : ∀ B D : Set E, IsProperBallPair (m + 1) n B D → IsStdBallPair (m + 1) n B D) :
    IsStdSpherePair (m + 1) n S T := by
  obtain ⟨hS, hT, hTS⟩ := hST
  have hSc := hS.isCompact.isClosed
  have hTc := hT.isCompact.isClosed
  obtain ⟨x, hx⟩ := hT.nonempty
  obtain ⟨U, hUS, -, hU⟩ := hlf x hx
  obtain ⟨⟨hUb, hUTb, -⟩, hUp⟩ := hU.isProperBallPair
  obtain ⟨hCb, hCbd, hCU⟩ := hBC (m + 1) E S U hS hUb hUS
  obtain ⟨hCTb, hCTbd, hCTU⟩ := hBC n E T (U ∩ T) hT hUTb inter_subset_right
  set C := closure (S \ U)
  set CT := closure (T \ (U ∩ T))
  have hCTC : CT ⊆ C := closure_mono fun z hz => ⟨hTS hz.1, fun hzU => hz.2 ⟨hzU, hz.1⟩⟩
  have hCTT : CT ⊆ T := closure_minimal sdiff_subset hTc
  have hCS : C ⊆ S := closure_minimal sdiff_subset hSc
  -- the complement pair is proper
  have hbdCT : CT ∩ plBoundary (m + 1) U = plBoundary n (U ∩ T) := by
    apply Subset.antisymm
    · rintro z ⟨hz, hzb⟩
      rw [← hUp]
      exact ⟨⟨plBoundary_subset _ _ hzb, hCTT hz⟩, hzb⟩
    · intro z hz
      refine ⟨(hCTU.ge hz).1, ?_⟩
      rw [← hUp] at hz
      exact hz.2
  have hCp : IsProperBallPair (m + 1) n C CT :=
    ⟨⟨hCb, hCTb, hCTC⟩, by rw [hCbd, hCTbd, hbdCT]⟩
  have hCstd := hP C CT hCp
  -- glue
  have hglue := hU.isStdSpherePair_union hCstd (by rw [inter_comm, hCU]) hCbd
    (by rw [hCbd, hbdCT, hUp])
  have hUC : U ∪ C = S := by
    apply Subset.antisymm (union_subset hUS hCS)
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr (subset_closure ⟨hz, hzU⟩)
  have hUCT : U ∩ T ∪ CT = T := by
    apply Subset.antisymm (union_subset inter_subset_right hCTT)
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl ⟨hzU, hz⟩
    · exact Or.inr (subset_closure ⟨hz, fun h => hzU h.1⟩)
  rw [hUC, hUCT] at hglue
  exact hglue

/-- **E1, `Sₙ` from `Pₙ`**, as statements: `Pₙ`, local flatness of sphere pairs (B3)
and the complement of a ball in a sphere (RS 3.13) give `Sₙ`. -/
theorem unknotSphereStmt_of {n : ℕ} (hP : UnknotBallStmt n)
    (hLF : LocallyFlatSphereStmt n) (hBC : BallComplementStmt) : UnknotSphereStmt n := by
  intro q hq E _ _ _ S T hST
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact hST.isStdSpherePair_of (hLF (m + 1) hq E S T hST) hBC (hP (m + 1) hq E)

end TopComb
