module

public import TopComb.HW.SBMove
public import TopComb.HW.SBProtect
public import TopComb.HW.FKTLemma6
public import TopComb.Unknot.SignedCutExchange

@[expose] public section

/-!
# Step B by the single ball: the induction step

The induction step of the single-ball proof of Step B.

`prop7_core`: in the situation `Prop7Sit` of one step (`τ` the first face of `S` that meets `σ`
badly, `f` in general position), the bad pair is cleaned, keeping Weber's invariant, the
injectivity on `|L|` and the earlier clean pairs. The new map is `starMove K σ H f`
(`HW/FKTLemma6.lean`): `H ∘ f` on the faces containing `σ`, `f` elsewhere, where `H` is the move
(`BallMoveStmt`) of the ball `D` of Lemma 3 (`exists_oneBall`, with Lemma 1 `signedCutBallStmt`
and `triangFullFamilyStmt`):

* the faces of the star not containing `σ` lie in the third family of `X`, so their images meet
  `D` only in `A ⊆ ∂D`, where `H` is the identity (`IsStarMove.fix`);
* faces disjoint from `σ` (first family) and the earlier faces of `S` (second family) meet `D`
  only in `A ⊆ f(σ)`, so `winv_starMove` and `clean_starMove` apply;
* `(σ, τ)` becomes clean: outside `D` the sheets meet in `R = f(σ ∩ τ)` (as `Z ⊆ int D`), inside
  in `H(D_P) ∩ D_Q = A ⊆ R`, and `f` is unchanged on `τ`.

`BallMoveStmt` (the move, from Lemma 4 in the cube model) is the hypothesis.
-/

noncomputable section

open Set Finset

namespace TopComb.HW

variable {N d n : ℕ} {K : Cx N} {S : Set (Finset (Fin (N + 1)))} {σ τ : Finset (Fin (N + 1))}
  {rank : Finset (Fin (N + 1)) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

/-- The image of the closed star of a face under a map PL on `|K|` is compact. -/
theorem isCompact_image_starSet (hf : IsPLOn K f) (σ : Finset (Fin (N + 1))) :
    IsCompact (f '' starSet K σ) := by
  have hc : IsCompact (starSet K σ) :=
    (Set.toFinite {T | T ∈ K.faces ∧ σ ⊆ T}).isCompact_biUnion fun T _ => isCompact_face T
  have hsub : starSet K σ ⊆ K.space := fun x hx => by
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    exact face_subset_space hT.1 hxT
  exact hc.image_of_continuousOn
    ((isPLOn_iff_isPiecewiseAffineOn.1 hf).continuousOn.mono hsub)

/-- **The induction step of the single-ball proof** : in the situation
of one step, the first bad pair `(σ, τ)` is cleaned, keeping Weber's invariant, the injectivity on
`|L|` and the clean pairs `(σ, η)` with `rank η < rank τ`. -/
theorem prop7_core (hM : BallMoveStmt) (h : Prop7Sit n d K S σ τ rank f) :
    ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K f' ∧ InjOn f' (spaceOf S) ∧
      ∀ η ∈ S, rank η ≤ rank τ → Clean f' σ η := by
  classical
  obtain ⟨A, D, -, -, hAcol, hAR, -, hDR, hDX, hZ, hDP, hDQ, hbd⟩ :=
    exists_oneBall signedCutBallStmt triangFullFamilyStmt h
  obtain ⟨⟨v, hv⟩, hστ, hτσ, -⟩ := h.shape
  have hσK := h.memσ
  have hτK := h.memτK
  have hσne : σ.Nonempty := K.nonempty_of_mem σ hσK
  -- the dimensions
  have hσ2 : 1 < #σ := by
    obtain ⟨w, hwσ, hwτ⟩ := Finset.not_subset.1 hστ
    exact Finset.one_lt_card.2 ⟨v, (Finset.mem_inter.1 hv).1, w, hwσ,
      fun e => hwτ (e ▸ (Finset.mem_inter.1 hv).2)⟩
  have hτ2 : 1 < #τ := by
    obtain ⟨w, hwτ, hwσ⟩ := Finset.not_subset.1 hτσ
    exact Finset.one_lt_card.2 ⟨v, (Finset.mem_inter.1 hv).2, w, hwτ,
      fun e => hwσ (e ▸ (Finset.mem_inter.1 hv).1)⟩
  have hσn := h.card_le σ hσK
  have hτn := h.card_le τ hτK
  obtain ⟨hn3, hnd⟩ := h.range
  obtain ⟨H, hHpl, hHinj, hHfix, hHD, hHA⟩ := hM (#σ - 1) (#τ - 1) d D (D ∩ f '' face σ)
    (D ∩ f '' face τ) A (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hDP hDQ hbd hAcol
  -- `A` lies on the boundary of `D`, where `H` is the identity
  have hAbd : A ⊆ plBoundary d D := fun y hy => by
    rw [← hbd] at hy
    have hy' : y ∈ plBoundary (#σ - 1) (D ∩ f '' face σ) := hy.1
    rw [← hDP.2] at hy'
    exact hy'.2
  have hHA' : ∀ y ∈ A, H y = y := fun y hy => hHfix y fun h' => h'.2 (hAbd hy)
  have hHout : ∀ y, y ∉ D → H y = y := fun y hy => hHfix y fun h' => hy h'.1
  have hRP : f '' face (σ ∩ τ) ⊆ f '' face σ :=
    image_mono (face_subset_face_of_subset Finset.inter_subset_left)
  -- a protected face meets `D` only in `A ⊆ f(σ)`
  have hprot : ∀ η ∈ protFaces K S σ τ rank, D ∩ f '' face η ⊆ A := fun η hη y hy =>
    hDX ⟨hy.1, mem_iUnion₂.2 ⟨η, hη, hy.2⟩⟩
  -- the star move
  have hstar : IsStarMove K σ f H D := by
    refine ⟨hHinj.injOn, ?_, ?_, fun y _ hy => hHout y hy, fun y _ hy => hHD hy⟩
    · exact (hHpl.mono (subset_univ _)).isPiecewiseAffineOn_of_isCompact
        (isCompact_image_starSet h.inv.1 σ)
    · intro T hT hσT x ⟨hxT, hxs⟩
      obtain ⟨T', hT', hxT'⟩ := mem_iUnion₂.1 hxs
      have hxη : x ∈ face (T ∩ T') := (face_inter T T').symm ▸ ⟨hxT, hxT'⟩
      have hηne : (T ∩ T').Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [he, face_empty_eq] at hxη
        exact hxη
      have hηK : T ∩ T' ∈ K.faces := K.down_closed T' hT'.1 _ Finset.inter_subset_right hηne
      have hηX : T ∩ T' ∈ protFaces K S σ τ rank :=
        ⟨hηK, Or.inr (Or.inr ⟨fun hs => hσT (hs.trans Finset.inter_subset_left), T', hT'.1,
          hT'.2, Finset.inter_subset_right⟩)⟩
      by_cases hxD : f x ∈ D
      · exact hHA' _ (hprot _ hηX ⟨hxD, x, hxη, rfl⟩)
      · exact hHout _ hxD
  refine ⟨starMove K σ H f, winv_starMove hstar h.inv hσK fun T hT hdis => ?_,
    injOn_starMove hstar h.sub h.notMem h.down hσne h.injS, fun η hη hle => ?_⟩
  · -- a face disjoint from `σ`
    rw [Set.disjoint_left]
    rintro y hyD hyT
    have hyA := hprot T ⟨hT, Or.inl hdis.symm⟩ ⟨hyD, hyT⟩
    exact Set.disjoint_left.1 (h.inv.2.2 σ hσK T hT hdis) (hRP (hAR hyA)) hyT
  have hση : ¬ σ ⊆ η := not_subset_of_notMem h.notMem h.down hσne hη
  rcases hle.lt_or_eq with hlt | heq
  · -- an earlier clean face
    have hcl := h.first η hη hlt
    refine clean_starMove hstar h.inv hσK (h.sub hη) hση (fun y hy => ?_) hcl
    have hyA := hprot η ⟨h.sub hη, Or.inr (Or.inl ⟨hη, hlt⟩)⟩ hy
    exact hcl ⟨hRP (hAR hyA), hy.2⟩
  · -- the bad pair becomes clean
    have hητ : η = τ := h.rank_inj hη h.memτ heq
    subst hητ
    have hστ' : ¬ σ ⊆ η := hση
    have heqτ := starMove_eqOn hstar hτK hστ'
    have hσs : face σ ⊆ starSet K σ := face_subset_starSet hσK subset_rfl
    have hRτ : face (σ ∩ η) ⊆ face η := face_subset_face_of_subset Finset.inter_subset_right
    have hR : ∀ y ∈ f '' face (σ ∩ η), y ∈ starMove K σ H f '' face (σ ∩ η) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, heqτ (hRτ hz)⟩
    rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', hx'y⟩⟩
    rw [heqτ hx', starMove_of_mem (hσs hx)] at hx'y
    rw [starMove_of_mem (hσs hx)]
    refine hR _ ?_
    by_cases hxD : f x ∈ D
    · have hHx : H (f x) ∈ H '' (D ∩ f '' face σ) ∩ (D ∩ f '' face η) :=
        ⟨⟨f x, ⟨hxD, x, hx, rfl⟩, rfl⟩, hHD hxD, x', hx', hx'y⟩
      rw [hHA] at hHx
      exact hAR hHx
    · rw [hHout _ hxD] at hx'y ⊢
      by_contra hxR
      exact hxD (hZ ⟨⟨⟨x, hx, rfl⟩, ⟨x', hx', hx'y⟩⟩, hxR⟩).1

end TopComb.HW
