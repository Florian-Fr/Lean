module

public import TopComb.HW.LocalEmb
public import TopComb.MW.Global.Local

@[expose] public section

/-!
# The local step and the completion for the nondegenerate cell step

Copies of two steps of the cell step of the globalization (`TopComb.MW.HInv.step`), with the
outputs that the nondegenerate cell step needs:

* `TopComb.HW.exists_local_emb`: `TopComb.MW.BallData.exists_local` in the embedded pairing
  `FamilyClass.emb` (local disjunction and the embedded local realization
  `TopComb.HW.LocalRealizationEmbStmt`). The final family `L 1` is a family of PL embeddings, and
  it equals the old family when no local theorem is applied (`(r - 1) d > ∑ nᵢ + 1`).
* `TopComb.HW.exists_completion_fin`: `TopComb.MW.BallData.exists_completion`, with a prescribed
  final map: the completed homotopy ends at a given map `φ₁` that agrees with `h' ∘ L 1 i ∘ g'ᵢ`
  on the disks (in the cell step, the ambient move of `TopComb.HW.exists_move`).

The proofs are those of `TopComb.MW.Global.Local` and `TopComb.MW.Global.Completion`; the changes
are marked in the docstrings.
-/

noncomputable section

namespace TopComb.HW

open Set Metric TopComb TopComb.MW
open Finset (card)

variable {r N d : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {σ : Fin r → Finset (Fin (N + 1))}

/-- **Completion with a prescribed final map**: `TopComb.MW.BallData.exists_completion`, where the
homotopy also ends at a given map `φ₁` on `|K|` (continuous, equal to `f` off `int β`, mapping
`f⁻¹β` into `β` and equal to `h' ∘ L 1 i ∘ g'ᵢ` on `Nᵢ`): add `{1} × f⁻¹β` to the closed set of
the Tietze extension. -/
theorem exists_completion_fin (D : BallData K f σ) (hf : ContinuousOn f K.space)
    (hσK : ∀ i, σ i ∈ K.faces)
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (L : ℝ → CubeFamily r d (dims σ))
    (hLc : ∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L p.1 i p.2)
      (Icc 0 1 ×ˢ Cube (dims σ i)))
    (hLm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, MapsTo (L t i) (Cube (dims σ i)) (Cube d))
    (hL0 : ∀ i, EqOn (L 0 i) (D.family i) (Cube (dims σ i)))
    (hLb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, EqOn (L t i) (D.family i) (sphere 0 1))
    {φ₁ : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hφc : ContinuousOn φ₁ K.space)
    (hφout : ∀ x, f x ∉ interior D.β → φ₁ x = f x) (hφβ : ∀ x, f x ∈ D.β → φ₁ x ∈ D.β)
    (hφN : ∀ i, ∀ x ∈ D.Nset i, φ₁ x = D.h' (L 1 i (D.g' i x))) :
    ∃ ft : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ,
      ContinuousOn (fun p : ℝ × (Fin (N + 1) → ℝ) => ft p.1 p.2) (Icc 0 1 ×ˢ K.space) ∧
      (∀ x ∈ K.space, ft 0 x = f x) ∧
      (∀ t, ∀ x, f x ∉ D.β → ft t x = f x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, f x ∈ D.β → ft t x ∈ D.β) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ D.Nset i, ft t x = D.h' (L t i (D.g' i x))) ∧
      ∀ x ∈ K.space, ft 1 x = φ₁ x := by
  classical
  have hKc : IsClosed K.space := by
    rw [K.space_eq_biUnion]
    exact K.faces.toFinite.isClosed_biUnion fun σ _ => isClosed_face σ
  set Dom : Set (Fin (N + 1) → ℝ) := K.space ∩ f ⁻¹' D.β
  set Fr : Set (Fin (N + 1) → ℝ) := K.space ∩ f ⁻¹' (D.β \ interior D.β)
  have hDom : IsClosed Dom := hf.preimage_isClosed_of_isClosed hKc D.isClosed_β
  have hFr : IsClosed Fr :=
    hf.preimage_isClosed_of_isClosed hKc (D.isClosed_β.sdiff isOpen_interior)
  have hNsub : ∀ i, D.Nset i ⊆ K.space := fun i x hx => K.face_subset_space (hσK i) hx.1
  -- the map on the closed set
  let Φ : ℝ × (Fin (N + 1) → ℝ) → Fin d → ℝ := fun p =>
    if hp : ∃ i, p.2 ∈ D.Nset i then L p.1 hp.choose (D.g' hp.choose p.2) else D.h (f p.2)
  have hΦN : ∀ i, ∀ p : ℝ × (Fin (N + 1) → ℝ), p.2 ∈ D.Nset i →
      Φ p = L p.1 i (D.g' i p.2) := by
    intro i p hp
    have hex : ∃ j, p.2 ∈ D.Nset j := ⟨i, hp⟩
    simp only [Φ, hex, ↓reduceDIte]
    have e : hex.choose = i := D.Nset_disjoint hdisj hex.choose_spec hp
    generalize hc : hex.choose = c at e ⊢
    subst e
    rfl
  have hΦO : ∀ p : ℝ × (Fin (N + 1) → ℝ), (¬ ∃ i, p.2 ∈ D.Nset i) → Φ p = D.h (f p.2) :=
    fun p hp => by simp only [Φ, hp, ↓reduceDIte]
  -- `Φ = h ∘ f` at time `0` on `Dom` and on `[0,1] × Fr`
  have hΦhf : ∀ p : ℝ × (Fin (N + 1) → ℝ), p.2 ∈ Dom →
      (p.1 = 0 ∨ (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Fr)) →
      Φ p = D.h (f p.2) := by
    intro p hpD hp
    by_cases hN : ∃ i, p.2 ∈ D.Nset i
    · obtain ⟨i, hi⟩ := hN
      rw [hΦN i p hi]
      rcases hp with h0 | ⟨ht, hF⟩
      · rw [h0, hL0 i (D.g'_mapsTo i hi), D.family_g' hi]
      · rw [hLb _ ht i (mem_sphere_zero_iff_norm.2 (D.norm_g'_eq_one hi hF.2.2)), D.family_g' hi]
    · exact hΦO p hN
  set C : Set (ℝ × (Fin (N + 1) → ℝ)) :=
    ({0} ×ˢ Dom) ∪ (⋃ i, Icc 0 1 ×ˢ D.Nset i) ∪ (Icc 0 1 ×ˢ Fr)
  have hhf : ContinuousOn (fun p : ℝ × (Fin (N + 1) → ℝ) => D.h (f p.2)) (univ ×ˢ Dom) :=
    D.h_cont.comp (hf.comp continuous_snd.continuousOn
      fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ univ ×ˢ Dom) => hp.2.1)
      fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ univ ×ˢ Dom) => hp.2.2
  have hC : IsClosed C :=
    ((isClosed_singleton.prod hDom).union (isClosed_iUnion_of_finite fun i =>
      isClosed_Icc.prod (D.isClosed_Nset hf hσK i))).union (isClosed_Icc.prod hFr)
  have hΦc : ContinuousOn Φ C := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_singleton.prod hDom) (isClosed_iUnion_of_finite fun i =>
        isClosed_Icc.prod (D.isClosed_Nset hf hσK i)))
      ?_ ((isClosed_singleton.prod hDom).union (isClosed_iUnion_of_finite fun i =>
        isClosed_Icc.prod (D.isClosed_Nset hf hσK i))) (isClosed_Icc.prod hFr)
    · exact (hhf.mono (prod_mono (subset_univ _) subset_rfl)).congr fun p hp =>
        hΦhf p hp.2 (Or.inl hp.1)
    · refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun i => isClosed_Icc.prod (D.isClosed_Nset hf hσK i)) fun i => ?_
      refine ContinuousOn.congr ?_ fun p hp => hΦN i p hp.2
      exact (hLc i).comp (continuous_fst.continuousOn.prodMk ((D.g'_cont i).comp
        continuous_snd.continuousOn
          fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ D.Nset i) => hp.2))
        fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ D.Nset i) =>
          ⟨hp.1, D.g'_mapsTo i hp.2⟩
    · exact (hhf.mono (prod_mono (subset_univ _)
        fun (x : Fin (N + 1) → ℝ) (hx : x ∈ Fr) => (⟨hx.1, hx.2.1⟩ : x ∈ Dom))).congr fun p hp =>
        hΦhf p ⟨hp.2.1, hp.2.2.1⟩ (Or.inr hp)
  have hΦm : MapsTo Φ C (closedBall 0 1) := by
    rintro p ((hp | hp) | hp)
    · rw [hΦhf p hp.2 (Or.inl hp.1)]; exact D.h_mapsTo hp.2.2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      rw [hΦN i p hi.2]; exact hLm _ hi.1 i (D.g'_mapsTo i hi.2)
    · rw [hΦhf p ⟨hp.2.1, hp.2.2.1⟩ (Or.inr hp)]; exact D.h_mapsTo hp.2.2.1
  -- the prescribed final map at time `1`
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let Φ' : ℝ × (Fin (N + 1) → ℝ) → Fin d → ℝ := fun p =>
    if p.1 = 1 ∧ p.2 ∈ Dom then D.h (φ₁ p.2) else Φ p
  have hΦ'C : EqOn Φ' Φ C := by
    intro p hp
    simp only [Φ']
    split_ifs with h1
    · obtain ⟨ht, hD⟩ := h1
      rcases hp with (hp | hp) | hp
      · have h0 : p.1 = 0 := hp.1
        rw [ht] at h0
        exact absurd h0 one_ne_zero
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        rw [hΦN i p hi.2, hφN i p.2 hi.2, D.h_h' _ (hLm 1 hI1 i (D.g'_mapsTo i hi.2)), ht]
      · rw [hΦhf p hD (Or.inr hp), hφout _ hp.2.2.2]
    · rfl
  have hC' : IsClosed (C ∪ ({1} ×ˢ Dom)) := hC.union (isClosed_singleton.prod hDom)
  have hΦ'c : ContinuousOn Φ' (C ∪ ({1} ×ˢ Dom)) := by
    refine ContinuousOn.union_of_isClosed (hΦc.congr hΦ'C) ?_ hC (isClosed_singleton.prod hDom)
    refine (D.h_cont.comp (hφc.comp continuous_snd.continuousOn
      fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ ({1} : Set ℝ) ×ˢ Dom) => hp.2.1)
      fun (p : ℝ × (Fin (N + 1) → ℝ)) (hp : p ∈ ({1} : Set ℝ) ×ˢ Dom) =>
        hφβ _ hp.2.2).congr fun p hp => ?_
    have h1 : p.1 = 1 := hp.1
    simp only [Φ', h1, hp.2, and_self, ↓reduceIte, Function.comp]
  have hΦ'm : MapsTo Φ' (C ∪ ({1} ×ˢ Dom)) (closedBall 0 1) := by
    rintro p (hp | hp)
    · rw [hΦ'C hp]; exact hΦm hp
    · have h1 : p.1 = 1 := hp.1
      simp only [Φ', h1, hp.2, and_self, ↓reduceIte]
      exact D.h_mapsTo (hφβ _ hp.2.2)
  obtain ⟨Ψ, hΨc, hΨm, hΨC'⟩ := exists_extension_closedBall hC' hΦ'c hΦ'm
  have hΨC : EqOn Ψ Φ C := fun p hp => (hΨC' (Or.inl hp)).trans (hΦ'C hp)
  refine ⟨fun t x => if f x ∈ D.β then D.h' (Ψ (t, x)) else f x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    have hsplit : Icc (0 : ℝ) 1 ×ˢ K.space =
        (Icc 0 1 ×ˢ Dom) ∪ (Icc 0 1 ×ˢ (K.space ∩ f ⁻¹' (interior D.β)ᶜ)) := by
      rw [← prod_union]
      congr 1
      ext x
      simp only [Dom, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      constructor
      · intro hx; by_cases h : f x ∈ D.β
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, fun h' => h (interior_subset h')⟩
      · rintro (h | h) <;> exact h.1
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hDom)
      (isClosed_Icc.prod (hf.preimage_isClosed_of_isClosed hKc isOpen_interior.isClosed_compl))
    · refine (D.h'_cont.comp hΨc.continuousOn fun p _ => hΨm p).congr fun p hp => ?_
      have hpβ : f p.2 ∈ D.β := hp.2.2
      simp only [hpβ, ↓reduceIte, Function.comp]
    · refine (hf.comp continuous_snd.continuousOn
        fun (p : ℝ × (Fin (N + 1) → ℝ))
          (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (K.space ∩ f ⁻¹' (interior D.β)ᶜ)) => hp.2.1).congr
        fun p hp => ?_
      simp only [Function.comp]
      split_ifs with h
      · have hpC : p ∈ C := Or.inr ⟨hp.1, hp.2.1, h, hp.2.2⟩
        rw [hΨC hpC, hΦhf p ⟨hp.2.1, h⟩ (Or.inr ⟨hp.1, hp.2.1, h, hp.2.2⟩), D.h'_h _ h]
      · rfl
  · intro x hx
    simp only
    split_ifs with h
    · have hxD : x ∈ Dom := ⟨hx, h⟩
      have hpC : ((0 : ℝ), x) ∈ C := Or.inl (Or.inl ⟨mem_singleton _, hxD⟩)
      rw [hΨC hpC, hΦhf ((0 : ℝ), x) hxD (Or.inl rfl), D.h'_h _ h]
    · rfl
  · intro t x hx
    simp only [hx, ↓reduceIte]
  · intro t _ x hx
    simp only [hx, ↓reduceIte]
    exact D.h'_mapsTo (hΨm _)
  · intro t ht i x hx
    simp only [hx.2, ↓reduceIte]
    have hpC : (t, x) ∈ C := Or.inl (Or.inr (mem_iUnion.2 ⟨i, ht, hx⟩))
    rw [hΨC hpC, hΦN i (t, x) hx]
  · intro x hx
    simp only
    split_ifs with h
    · have hp : ((1 : ℝ), x) ∈ C ∪ ({1} ×ˢ Dom) := Or.inr ⟨mem_singleton _, hx, h⟩
      rw [hΨC' hp]
      have hxD : x ∈ Dom := ⟨hx, h⟩
      simp only [Φ', hxD, and_self, ↓reduceIte]
      exact D.h'_h _ (hφβ x h)
    · exact (hφout x fun hi => h (interior_subset hi)).symm

/-- **The local step in the embedded pairing**: `TopComb.MW.BallData.exists_local` for
`Reg = FamilyClass.emb r d`, with the embedded local theorems (`LocalDisjunctionEmbStmt`,
`LocalRealizationEmbStmt`). The
final family `L 1` is a family of PL embeddings, and it is the old family `F` when
`(r - 1) d > ∑ nᵢ + 1` (no local theorem is applied then). -/
theorem exists_local_emb (D : BallData K f σ) {k : ℕ} (ld : LocalDisjunctionEmbStmt r d k)
    (lr : LocalRealizationEmbStmt r d k) (hnk : ∀ i, dims σ i ≤ k) (hr : 2 ≤ r)
    (hmono : Monotone (dims σ)) (hW : WhitneyRange r d (dims σ)) (hcod : ∀ i, dims σ i + 3 ≤ d)
    (hZ : ¬ (r - 1) * d ≤ ∑ i, dims σ i → RFoldFree D.family)
    (hf : ∀ i, ContinuousOn f (face (σ i)))
    {Ψ0 : CubeSp (dims σ) → Fin r → Fin d → ℝ} (hΨ0 : ContinuousOn Ψ0 (closedBall 0 (1 / 2)))
    (hΨ0m : MapsTo Ψ0 (closedBall 0 (1 / 2)) (OffDiag r d D.β))
    (hΨ0S : ∀ u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2), Ψ0 u = fr f (D.chart' u)) :
    ∃ (L : ℝ → CubeFamily r d (dims σ)) (Q : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L p.1 i p.2)
        (Icc 0 1 ×ˢ Cube (dims σ i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (L t)) ∧
      (∀ i, EqOn (L 0 i) (D.family i) (Cube (dims σ i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, EqOn (L t i) (D.family i) (sphere 0 1)) ∧
      RFoldFree (L 1) ∧
      IsHtpy Q (closedBall 0 (1 / 2)) (Ydel r d) ∧
      (∀ u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2), Q 0 u = Ψ0 u) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2),
        Q t u = fun i => D.h' (L t i (D.trans' u i))) ∧
      (∀ u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2),
        Q 1 u = fun i => D.h' (L 1 i (D.trans' u i))) ∧
      FamilyClass.emb r d (dims σ) (L 1) ∧
      (¬ (r - 1) * d ≤ ∑ i, dims σ i + 1 → ∀ i, EqOn (L 1 i) (D.family i) (Cube (dims σ i))) := by
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFp : IsProperFamily D.family := D.family_isProper hf
  have hhalf : closedBall (0 : CubeSp (dims σ)) (1 / 2) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  -- local disjunction
  obtain ⟨F₁, hF₁p, hF₁R, hF₁b, hF₁f, hF₁w⟩ : ∃ F₁ : CubeFamily r d (dims σ), IsProperFamily F₁ ∧
      FamilyClass.emb r d _ F₁ ∧ (∀ i, EqOn (F₁ i) (D.family i) (sphere 0 1)) ∧ RFoldFree F₁ ∧
      (¬ (r - 1) * d ≤ ∑ i, dims σ i → F₁ = D.family) := by
    by_cases hw : (r - 1) * d ≤ ∑ i, dims σ i
    · have hG : ∃ G : CubeSp (dims σ) → Fin r → Fin d → ℝ, ContinuousOn G (CubeProd (dims σ)) ∧
          MapsTo G (CubeProd (dims σ)) (OffDiag r d (Cube d)) ∧
          EqOn G (tup D.family) (CubeProdBd (dims σ)) := by
        refine ⟨fun v i => D.h (Ψ0 (D.trans v) i), ?_,
          fun v hv => D.offDiag_h (hΨ0m (D.trans_mapsTo hv)), fun v hv => ?_⟩
        · refine continuousOn_pi.2 fun i => D.h_cont.comp ((continuous_apply i).comp_continuousOn
            (hΨ0.comp D.continuousOn_trans D.trans_mapsTo)) fun v hv =>
              (hΨ0m (D.trans_mapsTo hv)).1 i
        · funext i
          have hvb : v ∈ closedBall (0 : CubeSp (dims σ)) 1 := sphere_subset_closedBall hv
          simp only [tup, BallData.family]
          rw [hΨ0S _ (D.trans_mem_sphere hv), fr, D.chart'_trans hvb]
      obtain ⟨F', h1, h2, h3, h4⟩ :=
        ld (dims σ) hnk hr hmono hW hw D.family hFp D.pl D.family_injOn hG
      exact ⟨F', h1, h2, h3, h4, fun h => absurd hw h⟩
    · exact ⟨D.family, hFp, FamilyClass.hasPL_emb r d _ _ D.pl D.family_injOn, fun _ _ _ => rfl,
        hZ hw, fun _ => rfl⟩
  -- the straight line from `F` to `F₁`
  set L₁ : ℝ → CubeFamily r d (dims σ) := fun t i u => (1 - t) • D.family i u + t • F₁ i u
  have hL₁c : ∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L₁ p.1 i p.2)
      (Icc 0 1 ×ˢ Cube (dims σ i)) := by
    intro i
    exact ((continuous_const.sub continuous_fst).continuousOn.smul ((hFp i).1.comp
      continuous_snd.continuousOn mapsTo_prod_snd)).add (continuous_fst.continuousOn.smul
      ((hF₁p i).1.comp continuous_snd.continuousOn mapsTo_prod_snd))
  have hL₁p : ∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (L₁ t) := fun t ht =>
    isProperFamily_line hFp hF₁p hF₁b ht
  have hL₁b : ∀ t, ∀ i, EqOn (L₁ t i) (D.family i) (sphere 0 1) := by
    intro t i u hu
    simp only [L₁, hF₁b i hu, ← add_smul, sub_add_cancel, one_smul]
  have hL₁0 : ∀ i u, L₁ 0 i u = D.family i u := fun i u => by simp [L₁]
  have hL₁1 : ∀ i u, L₁ 1 i u = F₁ i u := fun i u => by simp [L₁]
  -- homotopy extension on the disk along `h' ∘ L₁`
  set b : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ := fun s u i => D.h' (L₁ s i (D.trans' u i))
  have htrans'S : ∀ u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2), D.trans' u ∈ closedBall 0 1 :=
    fun u hu => sphere_subset_closedBall (D.trans'_mem_sphere hu)
  have hb : IsHtpy b (sphere 0 (1 / 2)) (OffDiag r d D.β) := by
    refine ⟨continuousOn_pi.2 fun i => ?_, fun s hs u hu =>
      D.offDiag_h' (D.tup_mem_offDiag (hL₁p s hs) (hL₁b s) (D.trans'_mem_sphere hu))⟩
    refine D.h'_cont.comp ((hL₁c i).comp (continuous_fst.continuousOn.prodMk
      ((continuous_apply i).comp_continuousOn (D.continuousOn_trans'.comp
        continuous_snd.continuousOn (mapsTo_prod_snd.mono_right sphere_subset_closedBall))))
      fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 (1 / 2)) =>
        ⟨hp.1, BallData.mem_cube_of_closedBall (htrans'S _ hp.2) i⟩)
      fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 (1 / 2)) =>
        (hL₁p p.1 hp.1 i).2.1 (BallData.mem_cube_of_closedBall (htrans'S _ hp.2) i)
  obtain ⟨Q4, hQ4, hQ40, hQ4S⟩ := exists_hep_closedBall (E := CubeSp (dims σ)) (R := 1 / 2)
    (by norm_num) hΨ0 hΨ0m hb fun u hu => by
      funext i
      simp only [b, hL₁0, D.h'_family_trans' (sphere_subset_closedBall hu), hΨ0S u hu, fr]
  -- the input of local realization
  set ΨL : CubeSp (dims σ) → Fin r → Fin d → ℝ := fun v i => D.h (Q4 1 (D.trans v) i)
  have hQ41 : ContinuousOn (Q4 1) (closedBall 0 (1 / 2)) := hQ4.continuousOn_slice hI1
  have hΨLc : ContinuousOn ΨL (CubeProd (dims σ)) :=
    continuousOn_pi.2 fun i => D.h_cont.comp ((continuous_apply i).comp_continuousOn
      (hQ41.comp D.continuousOn_trans D.trans_mapsTo)) fun v hv =>
        (hQ4.mapsTo 1 hI1 (D.trans_mapsTo hv)).1 i
  have hΨLm : MapsTo ΨL (CubeProd (dims σ)) (OffDiag r d (Cube d)) := fun v hv =>
    D.offDiag_h (hQ4.mapsTo 1 hI1 (D.trans_mapsTo hv))
  have hΨLS : EqOn ΨL (tup F₁) (CubeProdBd (dims σ)) := by
    intro v hv
    funext i
    have hvb : v ∈ closedBall (0 : CubeSp (dims σ)) 1 := sphere_subset_closedBall hv
    simp only [ΨL, tup]
    rw [hQ4S 1 hI1 _ (D.trans_mem_sphere hv)]
    simp only [b, hL₁1, D.trans'_trans hvb]
    exact D.h_h' _ ((hF₁p i).2.1 (BallData.mem_cube_of_closedBall hvb i))
  -- local realization, or low connectivity
  obtain ⟨Fl, G, hFlc, hFlp, hFl0, hFl1, hGc, hGm, hG0, hG1, hFle, hFlw⟩ :
      ∃ (Fl : ℝ → CubeFamily r d (dims σ)) (G : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ),
      (∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => Fl p.1 i p.2)
        (Icc 0 1 ×ˢ Cube (dims σ i))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (Fl t) ∧ ∀ i, EqOn (Fl t i) (F₁ i) (sphere 0 1)) ∧
      (∀ i, EqOn (Fl 0 i) (F₁ i) (Cube (dims σ i))) ∧ RFoldFree (Fl 1) ∧
      ContinuousOn (fun p : ℝ × CubeSp (dims σ) => G p.1 p.2) (Icc 0 1 ×ˢ CubeProd (dims σ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (CubeProd (dims σ)) (OffDiag r d (Cube d)) ∧
        EqOn (G t) (tup (Fl t)) (CubeProdBd (dims σ))) ∧
      EqOn (G 0) ΨL (CubeProd (dims σ)) ∧ EqOn (G 1) (tup (Fl 1)) (CubeProd (dims σ)) ∧
      FamilyClass.emb r d (dims σ) (Fl 1) ∧ (¬ (r - 1) * d ≤ ∑ i, dims σ i + 1 → Fl 1 = F₁) := by
    by_cases hw1 : (r - 1) * d ≤ ∑ i, dims σ i + 1
    · obtain ⟨Fl, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
        lr (dims σ) hnk hr hmono hW hw1 hcod F₁ hF₁p hF₁R hF₁f ΨL hΨLc hΨLm hΨLS
      exact ⟨Fl, G, a1, a2, a3, a4, a5, a6, a7, a8, a9, fun h => absurd hw1 h⟩
    · push Not at hw1
      have htc : ContinuousOn (tup F₁) (CubeProd (dims σ)) := continuousOn_pi.2 fun i =>
        (hF₁p i).1.comp (continuous_apply i).continuousOn fun v hv =>
          BallData.mem_cube_of_closedBall hv i
      have htm : MapsTo (tup F₁) (CubeProd (dims σ)) (OffDiag r d (Cube d)) := fun v hv =>
        ⟨fun i => (hF₁p i).2.1 (BallData.mem_cube_of_closedBall hv i), hF₁f v hv⟩
      obtain ⟨G, hGc, hGm, hG0, hG1⟩ := lowConnProd hw1 hΨLc htc hΨLm htm hΨLS
      refine ⟨fun _ => F₁, G, fun i => (hF₁p i).1.comp continuous_snd.continuousOn
        fun p hp => hp.2, fun t _ => ⟨hF₁p, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, hF₁f, hGc,
        fun t ht => ⟨(hGm t ht).1, fun v hv => ((hGm t ht).2 hv).trans (hΨLS hv)⟩, hG0, hG1,
        hF₁R, fun _ => rfl⟩
  -- the local homotopy
  set L : ℝ → CubeFamily r d (dims σ) := fun t i u =>
    htpyConcat (fun s u => L₁ s i u) (fun s u => Fl s i u) t u
  have hLc : ∀ i, ContinuousOn (fun p : ℝ × (Fin (dims σ i) → ℝ) => L p.1 i p.2)
      (Icc 0 1 ×ˢ Cube (dims σ i)) := by
    intro i
    have h1 : IsHtpy (fun s u => L₁ s i u) (Cube (dims σ i)) (Cube d) :=
      ⟨hL₁c i, fun s hs => (hL₁p s hs i).2.1⟩
    have h2 : IsHtpy (fun s u => Fl s i u) (Cube (dims σ i)) (Cube d) :=
      ⟨hFlc i, fun s hs => ((hFlp s hs).1 i).2.1⟩
    exact (h1.concat h2 (fun u hu => by rw [hL₁1, hFl0 i hu]) isClosed_closedBall).cont
  have hLp : ∀ t ∈ Icc (0 : ℝ) 1, IsProperFamily (L t) := by
    intro t ht
    simp only [L, htpyConcat]
    split_ifs with h
    · exact hL₁p _ ⟨by linarith [ht.1], by linarith⟩
    · exact (hFlp _ ⟨by linarith, by linarith [ht.2]⟩).1
  have hLb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, EqOn (L t i) (D.family i) (sphere 0 1) := by
    intro t ht i u hu
    simp only [L, htpyConcat]
    split_ifs with h
    · exact hL₁b _ i hu
    · rw [(hFlp _ ⟨by linarith, by linarith [ht.2]⟩).2 i hu, hF₁b i hu]
  have hL1 : ∀ i u, L 1 i u = Fl 1 i u := fun i u => by simp [L]
  -- the disk homotopy after realization
  set Q5 : ℝ → CubeSp (dims σ) → Fin r → Fin d → ℝ := fun s u i => D.h' (G s (D.trans' u) i)
  have hQ5 : IsHtpy Q5 (closedBall 0 (1 / 2)) (OffDiag r d D.β) := by
    refine ⟨continuousOn_pi.2 fun i => ?_, fun s hs u hu =>
      D.offDiag_h' ((hGm s hs).1 (D.trans'_mapsTo hu))⟩
    refine D.h'_cont.comp ((continuous_apply i).comp_continuousOn (hGc.comp
      (continuous_fst.continuousOn.prodMk (D.continuousOn_trans'.comp continuous_snd.continuousOn
        mapsTo_prod_snd))
        fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 (1 / 2)) =>
          (⟨hp.1, D.trans'_mapsTo hp.2⟩ : p.1 ∈ Icc (0 : ℝ) 1 ∧ D.trans' p.2 ∈ CubeProd (dims σ))))
      fun (p : ℝ × CubeSp (dims σ)) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 (1 / 2)) =>
        ((hGm p.1 hp.1).1 (D.trans'_mapsTo hp.2)).1 i
  have hQ : IsHtpy (htpyConcat Q4 Q5) (closedBall 0 (1 / 2)) (Ydel r d) := by
    refine (hQ4.mono_right fun _ hy => hy.2).concat (hQ5.mono_right fun _ hy => hy.2)
      (fun u hu => ?_) isClosed_closedBall
    funext i
    simp only [Q5]
    rw [hG0 (D.trans'_mapsTo hu)]
    simp only [ΨL, D.trans_trans' hu]
    exact (D.h'_h _ ((hQ4.mapsTo 1 hI1 hu).1 i)).symm
  refine ⟨L, htpyConcat Q4 Q5, hLc, hLp, fun i u hu => ?_, hLb, ?_, hQ, fun u hu => ?_,
    fun t ht u hu => ?_, fun u hu => ?_, fun i => ⟨(hFle i).1.congr fun u _ => hL1 i u,
      (hFle i).2.congr fun u _ => (hL1 i u).symm⟩, fun hw1 i u _ => ?_⟩
  · simp [L, hL₁0]
  · intro x hx; obtain ⟨i, j, h⟩ := hFl1 x hx; exact ⟨i, j, by rw [hL1, hL1]; exact h⟩
  · simp [hQ40 u hu]
  · funext i
    simp only [htpyConcat, L]
    split_ifs with h
    · rw [hQ4S _ ⟨by linarith [ht.1], by linarith⟩ u hu]
    · simp only [Q5]
      rw [((hGm _ ⟨by linarith, by linarith [ht.2]⟩).2 (D.trans'_mem_sphere hu))]
      rfl
  · funext i
    simp only [htpyConcat_one, Q5, hL1]
    rw [hG1 (D.trans'_mapsTo hu)]
    rfl
  · have hw : ¬ (r - 1) * d ≤ ∑ i, dims σ i := fun h => hw1 (le_trans h (Nat.le_succ _))
    rw [hL1, hFlw hw1, hF₁w hw]

end TopComb.HW
