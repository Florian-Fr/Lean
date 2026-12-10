module

public import AdmissiblePrescribable.PLTop.DisjExtend

@[expose] public section

/-!
# The new ball of a middle step (Thm 6.1)

The ball `δ'` of the surgery satisfies the ball invariants 5 – 7 at level `i + 1` for the new map
`gn`.
* `δ'(I) ⊆ F'(b_F) = gn(Tp(b_F)) ⊆ gn(relint σ_{i+1})`, and
  `δ'(I) ⊆ G(b_G) ⊆ δ(I) ⊆ g(relint σⱼ) = gn(relint σⱼ)` for `j ≤ i` (`gn = g` off
  `upCone σ_{i+1}`).
* Clean points (invariant 6): if `z ∈ δ'(int I)` is clean for `gn` at level `i + 1`, then
  `z ∉ F'(SI(F'))` (two points of `b_F` over `z` give two preimages in `σ_{i+1}`) and `z` is
  clean for `g` at level `i`. Near `z`: a point `z'` of `⋂_{j ≤ i+1} gn(relint σⱼ)` is in
  `F'(b_F)` (its preimage in `σ_{i+1}` lies in `P ∩ σ_{i+1} = Tp(b_F)`, or off `P` in the tube by
  `Surg.thin_face`, not in a ball by `ball_far`), and in `G(b_G)` (by invariant 6 of `δ` at `z`,
  `z' ∈ δ(I)`; near `z = δ(Tm v)`, `v ∈ int b_G`, `δ(I)` is `δ(Tm(int b_G))`). So `z' ∈ δ'(I)` by
  clause 5 of `SurgeryCone` (`Surg.clean`).
* Signs (invariant 7): `Surg.sign_eq`, `Surg.sign_ne`.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

namespace StepPre

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  {S : D.StepPre i hi g δ wX wY AX AY} {ρ₁ : ℝ}

/-- A point of a closed face `σⱼ`, `j ≤ i`, is not in the cone over `σ_{i+1}` (the faces of the
cell are disjoint and nonempty). -/
private theorem notMem_upCone_succ {j : Fin r} (hj : (j : ℕ) ≤ i) {p : Fin (D.N + 1) → ℝ}
    (hp : p ∈ face (D.σ j)) : p ∉ upCone (D.σ ⟨i + 1, hi⟩) := by
  intro hpc
  have hne : j ≠ ⟨i + 1, hi⟩ := Fin.ne_of_val_ne fun h => by
    simp only at h
    omega
  obtain ⟨v, hv⟩ := D.K.nonempty_of_mem _ (D.exact.1 ⟨i + 1, hi⟩)
  exact Finset.disjoint_left.1 (D.exact.2.1 j ⟨i + 1, hi⟩ hne) (hp.2 (hpc.2 hv)) hv

/-- `gn = g` on the closed faces `σⱼ`, `j ≤ i`: they miss `upCone σ_{i+1}`, so `cut > 0`
there. -/
private theorem Ext.eq_of_mem_face {M : S.Surg ρ₁} {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hgn : Ext M gn) {j : Fin r} (hj : (j : ℕ) ≤ i) {p : Fin (D.N + 1) → ℝ}
    (hp : p ∈ face (D.σ j)) : gn p = g p := by
  have hpK : p ∈ D.K.space := face_subset_space (D.exact.1 j) hp
  have hcut : 0 < S.cut p :=
    lt_of_not_ge fun h => notMem_upCone_succ hj hp (S.cut_upCone p hpK h)
  exact hgn.eq_off p hpK (lt_max_of_lt_right hcut)

/-- `gn` and `g` have the same images of the open faces `σⱼ`, `j ≤ i`. -/
private theorem Ext.image_openFace {M : S.Surg ρ₁} {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hgn : Ext M gn) {j : Fin r} (hj : (j : ℕ) ≤ i) :
    gn '' openFace (D.σ j) = g '' openFace (D.σ j) :=
  EqOn.image_eq fun _ hp => Ext.eq_of_mem_face hgn hj (openFace_subset_face _ hp)

/-- **The new ball of a middle step.** -/
theorem newBall (hδ : D.BallInv i g δ wX wY AX AY) (M : S.Surg ρ₁)
    {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hgn : Ext M gn) :
    D.BallInv (i + 1) gn M.δ' M.wX' M.wY' M.AX' M.AY' := by
  refine ⟨M.δ'_pl, M.δ'_inj, ?_, M.wX'_mem, M.wY'_mem, M.δ'_wX', M.δ'_wY', M.aff_wX',
    M.aff_wY', ?_, M.sign_eq, M.sign_ne⟩
  · -- invariant 5: `δ'(I) ⊆ F'(b_F) ∩ G(b_G)`
    intro j hj z hz
    by_cases hji : (j : ℕ) ≤ i
    · -- `G(b_G) ⊆ δ(I) ⊆ g(relint σⱼ) = gn(relint σⱼ)`
      obtain ⟨v, ⟨hvI, -⟩, rfl⟩ := (M.δ'_sub hz).2
      rw [Ext.image_openFace hgn hji]
      exact hδ.sub j hji ⟨S.Tm v, interior_subset (S.Tm_sub ⟨v, hvI, rfl⟩), rfl⟩
    · -- `F'(b_F) = gn(Tp(b_F)) ⊆ gn(relint σ_{i+1})`
      obtain rfl : j = ⟨i + 1, hi⟩ := Fin.ext (show (j : ℕ) = i + 1 by omega)
      obtain ⟨u, ⟨huI, huh⟩, rfl⟩ := (M.δ'_sub hz).1
      exact ⟨S.Tp u, S.Tp_sub ⟨u, huI, rfl⟩, hgn.tube u huI huh⟩
  · -- invariant 6
    intro z hzδ hz
    have hσ' := D.exact.1 ⟨i + 1, hi⟩
    have hzI : z ∈ M.δ' '' unitCube (D.qq (i + 1)) := image_mono interior_subset hzδ
    obtain ⟨-, v₀, ⟨hv₀I, hv₀h⟩, hv₀z⟩ := M.δ'_sub hzI
    -- `z` is not the image of a self-intersection point of `F'`
    have hzSI : z ∉ M.F' '' selfIntPts M.F' {u | u ∈ unitCube _ ∧ M.h (S.F u) ≤ 0} := by
      rintro ⟨u, ⟨⟨huI, huh⟩, u', ⟨hu'I, hu'h⟩, hne, hFu'⟩, hFu⟩
      obtain ⟨p, -, -, huniq⟩ := hz ⟨i + 1, hi⟩ le_rfl
      have h1 : S.Tp u = p := huniq _ (openFace_subset_face _ (S.Tp_sub ⟨u, huI, rfl⟩))
        ((hgn.tube u huI huh).trans hFu)
      have h2 : S.Tp u' = p := huniq _ (openFace_subset_face _ (S.Tp_sub ⟨u', hu'I, rfl⟩))
        ((hgn.tube u' hu'I hu'h).trans (hFu'.trans hFu))
      apply hne
      rw [← S.Tpinv_Tp u', h2, ← h1, S.Tpinv_Tp]
    have hM := M.clean z ⟨hzδ, hzSI⟩
    -- near `z`, `h < 0`
    have hhc : Continuous M.h := continuousOn_univ.1 M.h_pl.continuousOn
    have hneg : ∀ᶠ z' in 𝓝 z, M.h z' < 0 := (hhc.tendsto z).eventually (gt_mem_nhds (M.δ'_int hzI))
    -- near `z`, points are far from the balls
    obtain ⟨κ, hκ, hfar⟩ := S.ball_far
    have hnear : ∀ᶠ z' in 𝓝 z, dist z' z < κ := Metric.ball_mem_nhds z hκ
    -- a point of `gn(relint σ_{i+1})` near `z` is in `F'(b_F)`
    have hF : ∀ z', M.h z' < 0 → dist z' z < κ → z' ∈ gn '' openFace (D.σ ⟨i + 1, hi⟩) →
        z' ∈ M.F' '' {u | u ∈ unitCube _ ∧ M.h (S.F u) ≤ 0} := by
      rintro z' hz'h hz'κ ⟨p, hp, rfl⟩
      have hpf : p ∈ face (D.σ ⟨i + 1, hi⟩) := openFace_subset_face _ hp
      have hpK : p ∈ D.K.space := face_subset_space hσ' hpf
      by_cases hφ : max (M.h (g p)) (S.cut p) ≤ 0
      · obtain ⟨u, huI, rfl⟩ := (S.cut_face_le _ hpf).1 (le_of_max_le_right hφ)
        exact ⟨u, ⟨huI, le_of_max_le_left hφ⟩, (hgn.tube u huI (le_of_max_le_left hφ)).symm⟩
      · rw [hgn.eq_off p hpK (not_le.1 hφ)] at hz'h hz'κ
        rcases M.thin_face p hpf hz'h.le with ⟨u, hu, rfl⟩ | ⟨l, hl⟩
        · exact absurd (max_lt hz'h ((S.cut_face_lt _ hpf).2 ⟨u, hu, rfl⟩)).le hφ
        · have h1 := hfar l p hl v₀ hv₀I
          change κ ≤ dist (g p) (S.G v₀) at h1
          rw [hv₀z] at h1
          exact absurd hz'κ (not_lt.2 h1)
    -- `z` is clean for `g` at level `i`
    have hzc : D.IsClean i g z := by
      intro j hj
      obtain ⟨p, hp, hpz, huniq⟩ := hz j (by omega)
      exact ⟨p, hp, (Ext.eq_of_mem_face hgn hj (openFace_subset_face _ hp)).symm.trans hpz,
        fun p' hp' hp'z => huniq p' hp' ((Ext.eq_of_mem_face hgn hj hp').trans hp'z)⟩
    have hTmv₀ : S.Tm v₀ ∈ interior (unitCube (D.qq i)) := S.Tm_sub ⟨v₀, hv₀I, rfl⟩
    have hδc := hδ.clean z ⟨S.Tm v₀, hTmv₀, hv₀z⟩ hzc
    -- near `z`, `δ(I)` is `δ(Tm(int I))`
    have hTminvc : Continuous S.Tminv := continuousOn_univ.1 S.Tminv_pl.continuousOn
    have hOo : IsOpen (S.Tminv ⁻¹' interior (unitCube (D.qq i))) :=
      isOpen_interior.preimage hTminvc
    have hCc : IsCompact (δ '' (unitCube (D.qq i) \ S.Tminv ⁻¹' interior (unitCube (D.qq i)))) :=
      ((isCompact_unitCube _).diff hOo).image_of_continuousOn
        (hδ.pl.continuousOn.mono sdiff_subset)
    have hzC : z ∉ δ '' (unitCube (D.qq i) \ S.Tminv ⁻¹' interior (unitCube (D.qq i))) := by
      rintro ⟨w, ⟨hwI, hwO⟩, hwz⟩
      have hw : w = S.Tm v₀ := hδ.inj hwI (interior_subset hTmv₀) (hwz.trans hv₀z.symm)
      apply hwO
      rw [hw, Set.mem_preimage, S.Tminv_Tm]
      exact M.bG.2.1 ⟨hv₀I, hv₀h⟩
    have hCn : ∀ᶠ z' in 𝓝 z,
        z' ∉ δ '' (unitCube (D.qq i) \ S.Tminv ⁻¹' interior (unitCube (D.qq i))) :=
      hCc.isClosed.isOpen_compl.mem_nhds hzC
    filter_upwards [hM, hneg, hnear, hδc, hCn] with z' hM' hneg' hnear' hδc' hCn' hall
    refine hM' ⟨hF z' hneg' hnear' (hall ⟨i + 1, hi⟩ le_rfl), ?_⟩
    -- `z' ∈ δ(I)` by invariant 6 of `δ`, hence `z' ∈ G(b_G)`
    obtain ⟨w, hwI, hwz'⟩ := hδc' fun j hj => by
      rw [← Ext.image_openFace hgn hj]
      exact hall j (by omega)
    have hwO : w ∈ S.Tminv ⁻¹' interior (unitCube (D.qq i)) := by
      by_contra hwO
      exact hCn' ⟨w, ⟨hwI, hwO⟩, hwz'⟩
    have hGw : S.G (S.Tminv w) = z' := by
      change δ (S.Tm (S.Tminv w)) = z'
      rw [S.Tm_Tminv, hwz']
    exact ⟨S.Tminv w, ⟨interior_subset hwO, hGw ▸ hneg'.le⟩, hGw⟩

end StepPre

end DisjData

end AdmissiblePrescribable
