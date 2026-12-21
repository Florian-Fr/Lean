module

public import TopComb.HW.FKTL6JoinBd
public import TopComb.HW.FKTProp4Model
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.Glue

@[expose] public section

/-!
# The move rel `∂` from two ball pairs (input of Weber's Lemma 6, step 5)

Weber's Lemma 6 ([We67, §6]) replaces the ball `P₀ = J ∩ f₁(B₂ᵖ)` of the ball `J` of Lemma 5
by a ball `P₁` whose boundary differs from `∂P₀` only inside a ball `Bd = Δ * B ⊆ ∂J`, where
`Q = Δ * A` is replaced by `Q' = Δ * A'` with `∂Q' = ∂Q`, and moves `J` by a PL
self-homeomorphism `Ψ` carrying the old balls to the new ones (step 5 of (DM)).

* `image_eq_of_inv`: the image of a set under an ambient bijection.
* `exists_relMove`: **the move rel `∂`**. Let `J` be a PL `(M + 1)`-ball, `Bd ⊆ ∂J` a PL
  `M`-ball, `(Bd, Q)`, `(Bd, Q')` proper `(M, P)` ball pairs with `∂Q = ∂Q'`, and `(J, P₀)`,
  `(J, P₁)` proper `(M + 1, P + 1)` ball pairs with `∂P₀ ∩ Bd = Q` and
  `∂P₁ = (∂P₀ ∖ Bd) ∪ Q'` (`1 ≤ P`, `P + 3 ≤ M`). Then a PL self-homeomorphism `Ψ` of `J`
  is the identity on `∂J ∖ Bd` and carries `Bd`, `Q`, `P₀` onto `Bd`, `Q'`, `P₁`. Proof: Zeeman's
  unknotting makes the four pairs standard; the Alexander trick rel `∂` and the extension rel `∂`
  of standard pairs give `H` on `Bd` with `H(Q) = Q'`; `H ∪ id` on `∂J` (the complement of a ball
  in a sphere is a ball) extends to `J`; the same two steps in `J` carry the image of `P₀` to `P₁`.
-/

noncomputable section

open Set

namespace TopComb.HW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The image of a set under an ambient bijection onto `Y`. -/
theorem image_eq_of_inv {α : Type*} {f g : α → α} {X Y : Set α} (hf : MapsTo f X Y)
    (hg : MapsTo g Y X) (hfg : LeftInvOn f g Y) : f '' X = Y :=
  Subset.antisymm hf.image_subset fun y hy => ⟨g y, hg hy, hfg hy⟩

/-- **The move rel `∂` from two ball pairs** (step 5 of the proof of Weber's disjoining
move). See the module docstring. -/
theorem exists_relMove {M P : ℕ} (hP : 1 ≤ P) (hPM : P + 3 ≤ M) {J Bd Q Q' P₀ P₁ : Set E}
    (hJ : IsPLBallE (M + 1) J) (hBdJ : Bd ⊆ plBoundary (M + 1) J)
    (hQ : IsProperBallPair M P Bd Q) (hQ' : IsProperBallPair M P Bd Q')
    (hQQ' : plBoundary P Q = plBoundary P Q')
    (hP₀ : IsProperBallPair (M + 1) (P + 1) J P₀) (hP₁ : IsProperBallPair (M + 1) (P + 1) J P₁)
    (hP₀Bd : plBoundary (P + 1) P₀ ∩ Bd = Q)
    (hbd : plBoundary (P + 1) P₁ = (plBoundary (P + 1) P₀ \ Bd) ∪ Q') :
    ∃ Ψ Ψ' : E → E, TauCeti.IsPLOn Ψ J ∧ TauCeti.IsPLOn Ψ' J ∧ MapsTo Ψ J J ∧ MapsTo Ψ' J J ∧
      LeftInvOn Ψ' Ψ J ∧ LeftInvOn Ψ Ψ' J ∧
      (∀ y ∈ plBoundary (M + 1) J, y ∉ Bd → Ψ y = y) ∧
      Ψ '' Bd = Bd ∧ Ψ '' Q = Q' ∧ Ψ '' P₀ = P₁ := by
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  have hBd : IsPLBallE M Bd := hQ.1.1
  -- A. the Alexander trick rel `∂` on `Q`, extended to `Bd` rel `∂Bd`
  obtain ⟨g, g', hg, hg', hgm, hg'm, hgi, hgi', hgfix⟩ :=
    exists_relBoundary_homeo hQ.1.2.1 hQ'.1.2.1 hQQ'
  have hQs := MW.unknotBallStmt_all' (P' + 1) M (by omega) E Bd Q hQ
  have hQ's := MW.unknotBallStmt_all' (P' + 1) M (by omega) E Bd Q' hQ'
  obtain ⟨H, H', hH, hH', hHm, hH'm, hHi, hHi', hHfix, hHg⟩ :=
    exists_relHomeo_of_isStdBallPair (by omega) (by omega) hQs hQ's hg hg' hgm hg'm hgi hgi'
      hgfix
  -- B. `H ∪ id` on the sphere `∂J`
  have hS : IsPLSphere M (plBoundary (M + 1) J) := hJ.isPLSphere_plBoundary
  have hSc : IsClosed (plBoundary (M + 1) J) := hS.isCompact.isClosed
  obtain ⟨hC, -, hCBd⟩ := UKCollar.ballComplementStmt M E _ Bd hS hBd hBdJ
  have hBdC : Bd ∪ closure (plBoundary (M + 1) J \ Bd) = plBoundary (M + 1) J := by
    refine Subset.antisymm (union_subset hBdJ (closure_minimal sdiff_subset hSc)) ?_
    intro y hy
    by_cases hyB : y ∈ Bd
    · exact Or.inl hyB
    · exact Or.inr (subset_closure ⟨hy, hyB⟩)
  obtain ⟨G, G', hG, hG', hGm, hG'm, hGi, hGi', hGH, hGid⟩ :=
    exists_extend_by_id hBd.isCompactPolyhedron' hC.isCompactPolyhedron' hH hH' hHm hH'm hHi hHi'
      fun y hy => hHfix y (hCBd ▸ ⟨hy.2, hy.1⟩)
  rw [hBdC] at hG hG' hGm hG'm hGi hGi'
  -- C. extension to `J`
  obtain ⟨Φ, hΦ⟩ := PLEquiv.exists_extend_plBoundary hJ hJ
    (PLEquiv.ofInverse G G' hG hG' hGm hG'm hGi hGi')
  obtain ⟨F, F', hF, hF', hFm, hF'm, hFi, hFi', hFe, -⟩ := UKCollar.exists_maps' Φ
  have hFS : ∀ y ∈ plBoundary (M + 1) J, F y = G y := fun y hy => by
    rw [hFe y (plBoundary_subset _ _ hy), hΦ y hy]
    rfl
  have hFBd : ∀ y ∈ Bd, F y = H y := fun y hy => by rw [hFS y (hBdJ hy), hGH y hy]
  have hFout : ∀ y ∈ plBoundary (M + 1) J, y ∉ Bd → F y = y := fun y hy hyB => by
    rw [hFS y hy, hGid y hyB]
  have hFbd : ∀ x ∈ J, F x ∈ plBoundary (M + 1) J ↔ x ∈ plBoundary (M + 1) J := fun x hx => by
    rw [hFe x hx]
    exact Φ.image_plBoundary hJ ⟨x, hx⟩
  have hFQ : F '' Q = Q' := by
    exact (image_congr fun y hy => (hFBd y (hQ.1.2.2 hy)).trans (hHg y hy)).trans
      (image_eq_of_inv hgm hg'm hgi')
  have hFBd' : F '' Bd = Bd := by
    exact (image_congr fun y hy => hFBd y hy).trans (image_eq_of_inv hHm hH'm hHi')
  -- D. the image `P₂` of `P₀` is a proper ball with the boundary of `P₁`
  have hP₀J : P₀ ⊆ J := hP₀.1.2.2
  have hP₂J : F '' P₀ ⊆ J := (hFm.mono_left hP₀J).image_subset
  have hP₂ : IsProperBallPair (M + 1) (P' + 1 + 1) J (F '' P₀) := by
    refine hP₀.of_pairPLHomeomorphic hP₂J ⟨Φ, fun x => ?_⟩
    rw [← hFe x x.2]
    constructor
    · rintro ⟨x', hx', hxx⟩
      have h1 := hFi x x.2
      have h2 := hFi x' (hP₀J hx')
      rw [hxx] at h2
      rw [← h1, h2]
      exact hx'
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hP₀S : plBoundary (P' + 1 + 1) P₀ = P₀ ∩ plBoundary (M + 1) J := hP₀.2.symm
  have hQsub : Q ⊆ P₀ ∩ plBoundary (M + 1) J := by
    rw [← hP₀Bd, hP₀S]
    exact inter_subset_left
  have hbdP₂ : plBoundary (P' + 1 + 1) (F '' P₀) = plBoundary (P' + 1 + 1) P₁ := by
    rw [← hP₂.2, hbd, hP₀S]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hyS⟩
      have hxS : x ∈ plBoundary (M + 1) J := (hFbd x (hP₀J hx)).1 hyS
      by_cases hxB : x ∈ Bd
      · right
        rw [← hFQ]
        refine ⟨x, ?_, rfl⟩
        rw [← hP₀Bd, hP₀S]
        exact ⟨⟨hx, hxS⟩, hxB⟩
      · left
        rw [hFout x hxS hxB]
        exact ⟨⟨hx, hxS⟩, hxB⟩
    · rintro (⟨⟨hyP, hyS⟩, hyB⟩ | hy)
      · exact ⟨⟨y, hyP, hFout y hyS hyB⟩, hyS⟩
      · have hyQ' := hy
        rw [← hFQ] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨⟨x, (hQsub hx).1, rfl⟩, hBdJ (hQ'.1.2.2 hyQ')⟩
  -- E. the move of `P₂` onto `P₁` rel `∂J`
  obtain ⟨g₂, g₂', hg₂, hg₂', hg₂m, hg₂'m, hg₂i, hg₂i', hg₂fix⟩ :=
    exists_relBoundary_homeo hP₂.1.2.1 hP₁.1.2.1 hbdP₂
  have hP₂s := MW.unknotBallStmt_all' (P' + 1 + 1) (M + 1) (by omega) E J _ hP₂
  have hP₁s := MW.unknotBallStmt_all' (P' + 1 + 1) (M + 1) (by omega) E J _ hP₁
  obtain ⟨H₂, H₂', hH₂, hH₂', hH₂m, hH₂'m, hH₂i, hH₂i', hH₂fix, hH₂g⟩ :=
    exists_relHomeo_of_isStdBallPair (by omega) (by omega) hP₂s hP₁s hg₂ hg₂' hg₂m hg₂'m hg₂i
      hg₂i' hg₂fix
  -- F. `Ψ = H₂ ∘ F`
  refine ⟨H₂ ∘ F, F' ∘ H₂', hH₂.comp hF hFm, hF'.comp hH₂' hH₂'m, hH₂m.comp hFm,
    hF'm.comp hH₂'m, fun x hx => ?_, fun y hy => ?_, fun y hy hyB => ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [hH₂i (hFm hx), hFi x hx]
  · simp only [Function.comp_apply]
    rw [hFi' _ (hH₂'m hy), hH₂i' hy]
  · simp only [Function.comp_apply]
    rw [hFout y hy hyB, hH₂fix y hy]
  · rw [image_comp, hFBd']
    exact (image_congr (g := id) fun y hy => hH₂fix y (hBdJ hy)).trans (image_id _)
  · rw [image_comp, hFQ]
    exact (image_congr (g := id) fun y hy => hH₂fix y (hBdJ (hQ'.1.2.2 hy))).trans (image_id _)
  · rw [image_comp]
    exact (image_congr fun y hy => hH₂g y hy).trans (image_eq_of_inv hg₂m hg₂'m hg₂i')

end TopComb.HW
