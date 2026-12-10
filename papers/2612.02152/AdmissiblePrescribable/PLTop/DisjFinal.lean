module

public import AdmissiblePrescribable.PLTop.DisjWhitney

@[expose] public section

/-!
# The last step: the map after the Whitney move (Thm 6.1)

After the Whitney move `W : Whit S ρ₁` (`i + 2 = r`): `σ_{r-1}` has the largest dimension, so
`upCone σ_{r-1} ∩ |K| = relint σ_{r-1}` and `P = |K| ∩ {max (h ∘ g) cut ≤ 0} = Tp(b_F)`.
* `W.gt = F' ∘ Tp⁻¹` on `P`, `g` elsewhere, is PL (`glue_le`; on `{max = 0}`, `F' = F`).
* `W.gt` has no coincidence over `U` on any cell (`no_interPts_final` with `B = G(b_G)`):
  (H1) from `thin_space`, `Loc.cone_X`; (H2) from `ball_inj`, `ball_cut`; (H3) from `F'_disj`,
  `thin_face`, `ball_far`; (H4) from `thin_last`.
* The C5 approximation within the margin follows in `DisjLast.lean`.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

variable {r d : ℕ}

/-- The conclusion of Thm 6.1 for `D` (`GlobalDisjunctionStmt`). -/
def Concl (D : DisjData r d) (f' : (Fin (D.N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  IsGP D.K D.dd f' ∧ IsStrongGP D.K f' ∧
    (∀ p ∈ D.K.space, (∀ j, p ∉ upCone (D.σ j)) → f' p = D.f p) ∧
    (∀ ν, IsCell D.K D.dd ((r - 1) * d) ν → (∀ π : Equiv.Perm (Fin r), tupAct π D.σ ≠ ν) →
      interPts f' ν = interPts D.f ν ∧ ∀ z ∈ interPts f' ν, localSign f' ν z = localSign D.f ν z) ∧
    interPts f' D.σ = interPts D.f D.σ \ {D.x, D.y} ∧
    (∀ z ∈ interPts f' D.σ, localSign f' D.σ z = localSign D.f D.σ z) ∧
    ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν → ∀ z ∈ interPts f' ν, ∀ k, f' (z k) = D.f (z k)

variable {D : DisjData r d}

namespace StepPre

variable {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  {S : D.StepPre i hi g δ wX wY AX AY} {ρ₁ : ℝ}

/-- The map after the Whitney move: `F' ∘ Tp⁻¹` on `P`, `g` elsewhere. -/
def Whit.gt (W : S.Whit ρ₁) : (Fin (D.N + 1) → ℝ) → Fin d → ℝ :=
  fun p => if max (W.h (g p)) (S.cut p) ≤ 0 then W.F' (S.Tpinv p) else g p

/-- On `P = {max (h ∘ g) cut ≤ 0}`, `W.gt = F' ∘ Tp⁻¹`. -/
private theorem Whit.gt_of_le (W : S.Whit ρ₁) {p : Fin (D.N + 1) → ℝ}
    (hP : max (W.h (g p)) (S.cut p) ≤ 0) : W.gt p = W.F' (S.Tpinv p) :=
  ite_eq_left hP

/-- Off `P`, `W.gt = g`. -/
private theorem Whit.gt_of_pos (W : S.Whit ρ₁) {p : Fin (D.N + 1) → ℝ}
    (hP : 0 < max (W.h (g p)) (S.cut p)) : W.gt p = g p :=
  ite_eq_right (not_le.2 hP)

/-- In the last step `σ_{i+1}` has the largest dimension, so a point of `|K|` in
`upCone σ_{i+1}` is in `relint σ_{i+1}`. -/
private theorem mem_openFace_last (hi2 : i + 2 = r) {p : Fin (D.N + 1) → ℝ}
    (hp : p ∈ D.K.space) (hpc : p ∈ upCone (D.σ ⟨i + 1, hi⟩)) :
    p ∈ openFace (D.σ ⟨i + 1, hi⟩) := by
  have hcard := D.card_le_last _ hp.2.2
  rw [show D.last = ⟨i + 1, hi⟩ from Fin.ext (show r - 1 = i + 1 by omega)] at hcard
  exact ⟨hpc.1, (Finset.eq_of_subset_of_card_le hpc.2 hcard).symm⟩

/-- A point of a closed face `σⱼ`, `j ≠ i + 1`, is not in the cone over `σ_{i+1}` (the faces of
the cell are disjoint and nonempty). -/
private theorem notMem_upCone_last {j : Fin r} (hj : j ≠ ⟨i + 1, hi⟩)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ face (D.σ j)) : p ∉ upCone (D.σ ⟨i + 1, hi⟩) := by
  intro hpc
  obtain ⟨v, hv⟩ := D.K.nonempty_of_mem _ (D.exact.1 ⟨i + 1, hi⟩)
  exact Finset.disjoint_left.1 (D.exact.2.1 j ⟨i + 1, hi⟩ hj) (hp.2 (hpc.2 hv)) hv

/-- In the last step, `P = Tp(b_F)`. -/
theorem Whit.mem_P (hi2 : i + 2 = r) (W : S.Whit ρ₁) {p : Fin (D.N + 1) → ℝ}
    (hp : p ∈ D.K.space) (hP : max (W.h (g p)) (S.cut p) ≤ 0) :
    ∃ u ∈ unitCube _, W.h (S.F u) ≤ 0 ∧ S.Tp u = p := by
  have hcut : S.cut p ≤ 0 := le_of_max_le_right hP
  obtain ⟨u, huI, rfl⟩ := (S.cut_face_le p (openFace_subset_face _
    (mem_openFace_last hi2 hp (S.cut_upCone p hp hcut)))).1 hcut
  exact ⟨u, huI, le_of_max_le_left hP, rfl⟩

/-- `W.gt = g` on `{max (h ∘ g) cut ≥ 0}`: off `P` by definition; on `{max = 0}`, `p = Tp u`
with `u ∈ b_F ⊆ int I`, so `cut p < 0`, `h (F u) = 0` and `F' u = F u` (`F'_frontier`). -/
theorem Whit.gt_eq (hi2 : i + 2 = r) (W : S.Whit ρ₁)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space) (hP : 0 ≤ max (W.h (g p)) (S.cut p)) :
    W.gt p = g p := by
  rcases hP.lt_or_eq with hP' | hP'
  · exact Whit.gt_of_pos W hP'
  · obtain ⟨u, huI, huh, rfl⟩ := Whit.mem_P hi2 W hp hP'.ge
    have hcut : S.cut (S.Tp u) < 0 :=
      (S.cut_face_lt _ (openFace_subset_face _ (S.Tp_sub ⟨u, huI, rfl⟩))).2
        ⟨u, W.bF.2.1 ⟨huI, huh⟩, rfl⟩
    rw [Whit.gt_of_le W hP'.ge, S.Tpinv_Tp]
    exact W.F'_frontier u huI
      (le_antisymm huh ((le_max_iff.1 hP).resolve_right (not_le.2 hcut)))

/-- `W.gt` is PL on `|K|` (`glue_le`: the two pieces agree on `{max (h ∘ g) cut = 0}`). -/
theorem Whit.gt_pl (hg : D.StepInv i g) (hi2 : i + 2 = r) (W : S.Whit ρ₁) :
    IsPLOn D.K W.gt := by
  have hgpl : TauCeti.IsPiecewiseAffineOn g D.K.space := hg.gp.1.isPiecewiseAffineOn
  have hφpl : TauCeti.IsPiecewiseAffineOn (fun p => max (W.h (g p)) (S.cut p)) D.K.space :=
    (W.h_pl.comp hgpl (mapsTo_univ _ _)).max (S.cut_pl.mono (subset_univ _))
  -- on `P`, `Tp⁻¹` maps into `b_F`, where `F'` is PL
  have hF'pl : TauCeti.IsPiecewiseAffineOn (fun p => W.F' (S.Tpinv p))
      (D.K.space ∩ {p | max (W.h (g p)) (S.cut p) ≤ 0}) := by
    refine W.F'_pl.comp (S.Tpinv_pl.mono (subset_univ _)) ?_
    rintro p ⟨hp, hP⟩
    obtain ⟨u, huI, huh, rfl⟩ := Whit.mem_P hi2 W hp hP
    rw [S.Tpinv_Tp]
    exact ⟨huI, huh⟩
  have hpl : TauCeti.IsPiecewiseAffineOn
      (fun p => if max (W.h (g p)) (S.cut p) ≤ 0 then W.F' (S.Tpinv p) else g p) D.K.space :=
    TauCeti.IsPiecewiseAffineOn.glue_le (isPolyhedron_space D.K) hφpl hF'pl
      (hgpl.mono inter_subset_left) fun p hp h0 =>
        (Whit.gt_of_le W h0.le).symm.trans (Whit.gt_eq hi2 W hp h0.ge)
  exact isPLOn_of_isPiecewiseAffineOn hpl

/-- `W.gt` has no coincidence over `U` on any cell (`no_interPts_final`). -/
theorem Whit.no_coin (hi2 : i + 2 = r) (L : S.Loc) (W : S.Whit L.ρ₁)
    {ν : Fin r → Finset (Fin (D.N + 1))} (hν : IsPiCell D.K D.dd ν)
    {x : Fin r → Fin (D.N + 1) → ℝ} (hx : x ∈ interPts W.gt ν) (k : Fin r) :
    0 < W.h (W.gt (x k)) := by
  have hσ' := D.exact.1 ⟨i + 1, hi⟩
  -- a point of `|K|` in a cone `upCone σⱼ` is in a cone `upCone σⱼ`, `j ≠ i + 1`, or in
  -- `relint σ_{i+1}`
  have hcone : ∀ p ∈ D.K.space, ∀ j : Fin r, p ∈ upCone (D.σ j) →
      (∃ j ≠ (⟨i + 1, hi⟩ : Fin r), p ∈ upCone (D.σ j)) ∨ p ∈ openFace (D.σ ⟨i + 1, hi⟩) := by
    intro p hp j hpj
    by_cases hj : j = ⟨i + 1, hi⟩
    · rw [hj] at hpj
      exact Or.inr (mem_openFace_last hi2 hp hpj)
    · exact Or.inl ⟨j, hj, hpj⟩
  -- `P ⊆ relint σ_{i+1}`
  have hPσ : ∀ p ∈ D.K.space, max (W.h (g p)) (S.cut p) ≤ 0 →
      p ∈ openFace (D.σ ⟨i + 1, hi⟩) := by
    intro p hp hP
    obtain ⟨u, huI, -, rfl⟩ := Whit.mem_P hi2 W hp hP
    exact S.Tp_sub ⟨u, huI, rfl⟩
  -- (H1): `thin_space` off `P`, `Loc.cone_X`, `Loc.cone_Y`
  have H1 : ∀ p ∈ D.K.space, W.gt p ∈ {z | W.h z ≤ 0} →
      (∃ j ≠ (⟨i + 1, hi⟩ : Fin r), p ∈ upCone (D.σ j)) ∨ p ∈ openFace (D.σ ⟨i + 1, hi⟩) ∨
        ∃ l, p ∈ S.ball l := by
    intro p hp hU
    by_cases hP : max (W.h (g p)) (S.cut p) ≤ 0
    · exact Or.inr (Or.inl (hPσ p hp hP))
    · have hgp : W.h (g p) ≤ 0 := by
        rw [← Whit.gt_of_pos W (not_le.1 hP)]
        exact hU
      rcases W.thin_space p hp hgp with ⟨j, -, hpj⟩ | hl | hX | hY
      · exact (hcone p hp j hpj).imp id Or.inl
      · exact Or.inr (Or.inr hl)
      · obtain ⟨j, hpj⟩ := L.cone_X p hp (hX.trans L.ρ₁_lt)
        exact (hcone p hp j hpj).imp id Or.inl
      · obtain ⟨j, hpj⟩ := L.cone_Y p hp (hY.trans L.ρ₁_lt)
        exact (hcone p hp j hpj).imp id Or.inl
  -- (H2): ball points are off `P`; `ball_inj`
  have H2 : ∀ l, ∀ p ∈ S.ball l, ∀ q ∈ D.K.space, W.gt q = W.gt p →
      q = p ∨ q ∈ openFace (D.σ ⟨i + 1, hi⟩) := by
    intro l p hpl q hq hqp
    rw [Whit.gt_of_pos W (lt_max_of_lt_right (S.ball_cut l p hpl))] at hqp
    by_cases hQ : max (W.h (g q)) (S.cut q) ≤ 0
    · exact Or.inr (hPσ q hq hQ)
    · rw [Whit.gt_of_pos W (not_le.1 hQ)] at hqp
      exact Or.inl (S.ball_inj l p hpl q hq hqp)
  -- (H3): `F'_disj` on `P`; off `P`, `thin_face` and `ball_far`
  obtain ⟨κ, hκ, hfar⟩ := S.ball_far
  have H3 : ∀ z ∈ {z | W.h z ≤ 0},
      z ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ W.h (S.G v) ≤ 0} →
      ∀ p ∈ openFace (D.σ ⟨i + 1, hi⟩), W.gt p ≠ z := by
    rintro _ - ⟨v, ⟨hvI, hvh⟩, rfl⟩ p hp hpz
    have hpf : p ∈ face (D.σ ⟨i + 1, hi⟩) := openFace_subset_face _ hp
    by_cases hP : max (W.h (g p)) (S.cut p) ≤ 0
    · obtain ⟨u, huI, huh, rfl⟩ := Whit.mem_P hi2 W (face_subset_space hσ' hpf) hP
      rw [Whit.gt_of_le W hP, S.Tpinv_Tp] at hpz
      exact W.F'_disj u huI huh v hvI hvh hpz
    · rw [Whit.gt_of_pos W (not_le.1 hP)] at hpz
      have hgp : W.h (g p) ≤ 0 := by
        rw [hpz]
        exact hvh
      rcases W.thin_face p hpf hgp with ⟨u, hu, rfl⟩ | ⟨l, hl⟩
      · exact hP (max_le hgp ((S.cut_face_lt _ hpf).2 ⟨u, hu, rfl⟩).le)
      · have h1 := hfar l p hl v hvI
        change κ ≤ dist (g p) (S.G v) at h1
        rw [hpz, dist_self] at h1
        exact absurd h1 (not_le.2 hκ)
  -- (H4): off `upCone σ_{i+1}`, `W.gt = g`; `thin_last`
  have H4 : ∀ z ∈ {z | W.h z ≤ 0},
      (∀ j ≠ (⟨i + 1, hi⟩ : Fin r), ∃ p ∈ openFace (D.σ j), W.gt p = z) →
      z ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ W.h (S.G v) ≤ 0} := by
    intro z hz hall
    obtain ⟨v, hvI, hvz⟩ := W.thin_last z hz fun j hj => by
      have hj' : j ≠ ⟨i + 1, hi⟩ := Fin.ne_of_val_ne fun h => by
        simp only at h
        omega
      obtain ⟨p, hp, hpz⟩ := hall j hj'
      have hpf : p ∈ face (D.σ j) := openFace_subset_face _ hp
      have hpK : p ∈ D.K.space := face_subset_space (D.exact.1 j) hpf
      have hcut : 0 < S.cut p :=
        lt_of_not_ge fun h => notMem_upCone_last hj' hpf (S.cut_upCone p hpK h)
      exact ⟨p, hp, (Whit.gt_of_pos W (lt_max_of_lt_right hcut)).symm.trans hpz⟩
    refine ⟨v, ⟨hvI, ?_⟩, hvz⟩
    rw [hvz]
    exact hz
  exact not_le.1 (no_interPts_final D.two_le D.five_le D.sum_eq D.faces_le D.isCell.1
    (fun j => by simp only [dims, D.card_σ, Nat.add_sub_cancel]) ⟨i + 1, hi⟩
    (fun j => D.mono (Fin.le_def.2 (show (j : ℕ) ≤ i + 1 by omega))) S.ρ S.ball S.ρ_mem
    S.ball_sub H1 H2 H3 H4 hν hx k)

end StepPre

end DisjData

end AdmissiblePrescribable
