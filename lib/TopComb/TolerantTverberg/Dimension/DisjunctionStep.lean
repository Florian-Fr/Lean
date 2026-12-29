module

public import TopComb.TolerantTverberg.Dimension.DisjunctionBase
public import TopComb.TolerantTverberg.Dimension.DisjunctionGeom
public import TopComb.TolerantTverberg.Dimension.DisjunctionSurgery
public import TopComb.PLTop.DisjMiddle
public import TopComb.PLGen.C4

@[expose] public section

/-!
# Disjunction in a convex open set: the middle steps

`Region.Inv R i g` adds to the invariants `TopComb.DisjData.StepInv` that `g` differs
from `f` only on the sets `relint σⱼ ∩ Oⱼ`, that `g` maps these sets into `W`, and that the ball
lies in `W`. `Region.exists_inv`: some map satisfies the invariants at every level `i ≤ r - 2`.

`stepInv_succ` repeats the second half of the proof of `TopComb.DisjData.step`, which does not give
the new map explicitly; the private lemmas are copies of private lemmas of
`TopComb.PLTop.DisjMiddle`.
-/

noncomputable section

open Set Filter Topology Module Finset TopComb TopComb.DisjData

namespace TopComb.TolerantTverberg.Dimension

/-- The invariants after step `i` inside the region `R`. -/
structure Region.Inv {r d : ℕ} {D : DisjData r d} (R : Region D) (i : ℕ)
    (g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ) : Prop where
  inv : D.StepInv i g
  eq_off : ∀ p ∈ D.K.space, (∀ j, p ∉ openFace (D.σ j) ∩ R.O j) → g p = D.f p
  maps : ∀ j, MapsTo g (openFace (D.σ j) ∩ R.O j) R.W
  ball : ∃ (δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ) (wX wY : Fin (D.qq i) → ℝ)
    (AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ), D.BallInv i g δ wX wY AX AY ∧
      MapsTo δ (unitCube (D.qq i)) R.W

section

variable {r d : ℕ} {D : DisjData r d}

/-- Two points of a closed face differ by a direction of the face, in edge coordinates. -/
private theorem sub_mem_range_edgeMap {N : ℕ} {s : Finset (Fin (N + 1))} (hs : s.Nonempty)
    {p q : Fin (N + 1) → ℝ} (hp : p ∈ face s) (hq : q ∈ face s) :
    p - q ∈ LinearMap.range (edgeMap s) := by
  rw [range_edgeMap hs, mem_faceDir]
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.1.2, hq.1.2, sub_self]
  · rw [Pi.sub_apply, zero_of_mem_face hp hu, zero_of_mem_face hq hu, sub_self]

/-- A point of `relint σⱼ` is not in the cone over another face `σₖ` of the cell. -/
private theorem notMem_upCone_of_ne {j k : Fin r} (hjk : j ≠ k) {z : Fin (D.N + 1) → ℝ}
    (hz : z ∈ openFace (D.σ j)) : z ∉ upCone (D.σ k) := by
  intro hzk
  obtain ⟨v, hv⟩ := D.K.nonempty_of_mem _ (D.exact.1 k)
  exact Finset.disjoint_left.1 (D.exact.2.1 j k hjk)
    ((mem_upCone_of_mem_openFace hz).1 hzk hv) hv

end

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  {S : D.StepPre i hi g δ wX wY AX AY}
  {ρ₁ : ℝ} {M : S.Surg ρ₁} {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}

/-- `gn = g` near a point of `|K|` off the cone `upCone σ_{i+1}`: there `cut > 0`. -/
private theorem eq_near_of_notMem_upCone (hgn : StepPre.Ext M gn) {q : Fin (D.N + 1) → ℝ}
    (hq : q ∈ D.K.space) (hqc : q ∉ upCone (D.σ ⟨i + 1, hi⟩)) :
    ∃ ε > 0, ∀ p ∈ D.K.space, dist p q < ε → gn p = g p := by
  have hcut : 0 < S.cut q := lt_of_not_ge fun h => hqc (S.cut_upCone q hq h)
  have hcont : Continuous S.cut := continuousOn_univ.1 S.cut_pl.continuousOn
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 ((hcont.tendsto q).eventually (lt_mem_nhds hcut))
  exact ⟨ε, hε, fun p hp hpq => hgn.eq_off p hp (lt_max_of_lt_right (hball hpq))⟩

/-- `gn = g` on `σ_{i+1}` near `Tp u₀` if `F' = F` near `u₀ ∈ int I`: near `Tp u₀`, a point
`p` of `σ_{i+1}` is `Tp u` with `u` near `u₀`, and `gn p` is `F' u = F u = g p` (on `P`) or
`g p` (off `P`). -/
private theorem eq_near_Tp (hgn : StepPre.Ext M gn) {u₀ : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ}
    (hu₀ : u₀ ∈ interior (unitCube _)) (hF : ∀ᶠ u in 𝓝 u₀, M.F' u = S.F u) :
    ∃ ε > 0, ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), dist p (S.Tp u₀) < ε → gn p = g p := by
  have hcont : Continuous S.Tpinv := continuousOn_univ.1 S.Tpinv_pl.continuousOn
  have hT : Tendsto S.Tpinv (𝓝 (S.Tp u₀)) (𝓝 u₀) := by
    simpa only [S.Tpinv_Tp] using hcont.tendsto (S.Tp u₀)
  have hI : ∀ᶠ u in 𝓝 u₀, u ∈ unitCube _ := mem_interior_iff_mem_nhds.1 hu₀
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hT.eventually (hI.and hF))
  refine ⟨ε, hε, fun p hp hpq => ?_⟩
  obtain ⟨hu, hFu⟩ := hball hpq
  have hσ := D.exact.1 ⟨i + 1, hi⟩
  have hTp : S.Tp (S.Tpinv p) = p := S.Tp_Tpinv p (sub_mem_range_edgeMap
    (D.K.nonempty_of_mem _ hσ) hp (openFace_subset_face _ (D.x_mem_openFace _)))
  have hFp : S.F (S.Tpinv p) = g p := by
    change g (S.Tp (S.Tpinv p)) = g p
    rw [hTp]
  by_cases hh : M.h (g p) ≤ 0
  · calc gn p = gn (S.Tp (S.Tpinv p)) := by rw [hTp]
      _ = M.F' (S.Tpinv p) := hgn.tube _ hu (by rw [hFp]; exact hh)
      _ = g p := hFu.trans hFp
  · exact hgn.eq_off p (face_subset_space hσ hp) (lt_max_of_lt_left (not_le.1 hh))

/-- The map `gn` of a middle step satisfies the invariants at level `i + 1`: the second half of the
proof of `TopComb.DisjData.step`. -/
theorem stepInv_succ (hg : D.StepInv i g) (hi2 : i + 2 < r) (L : S.Loc) {M : S.Surg L.ρ₁}
    (hδ : D.BallInv i g δ wX wY AX AY) (hgn : StepPre.Ext M gn) : D.StepInv (i + 1) gn := by
  obtain ⟨hgp, htop⟩ := StepPre.count hg hi2 L M hgn
  -- invariant 4 near the points of `relint σⱼ`, `j ≠ i + 1`: there `gn = g`
  have hfar : ∀ j : Fin r, j ≠ ⟨i + 1, hi⟩ → ∀ q ∈ openFace (D.σ j),
      (∃ ε > 0, ∀ p ∈ face (D.σ j), dist p q < ε → g p = D.f p) →
      ∃ ε > 0, ∀ p ∈ face (D.σ j), dist p q < ε → gn p = D.f p := by
    rintro j hj q hq ⟨ε₁, hε₁, h₁⟩
    have hσ := D.exact.1 j
    obtain ⟨ε₂, hε₂, h₂⟩ := eq_near_of_notMem_upCone hgn
      (face_subset_space hσ (openFace_subset_face _ hq)) (notMem_upCone_of_ne hj hq)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp hpq => ?_⟩
    rw [h₂ p (face_subset_space hσ hp) (hpq.trans_le (min_le_right _ _)),
      h₁ p hp (hpq.trans_le (min_le_left _ _))]
  -- invariant 4 near `x_{i+1} = Tp u_X` and `y_{i+1} = Tp u_Y`: there `F' = F`
  have hnear : ∀ u₀ ∈ interior (unitCube _), (∀ᶠ u in 𝓝 u₀, M.F' u = S.F u) →
      (∃ ε > 0, ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), dist p (S.Tp u₀) < ε → g p = D.f p) →
      ∃ ε > 0, ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), dist p (S.Tp u₀) < ε → gn p = D.f p := by
    rintro u₀ hu₀ hF ⟨ε₁, hε₁, h₁⟩
    obtain ⟨ε₂, hε₂, h₂⟩ := eq_near_Tp hgn hu₀ hF
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp hpq => ?_⟩
    rw [h₂ p hp (hpq.trans_le (min_le_right _ _)), h₁ p hp (hpq.trans_le (min_le_left _ _))]
  refine ⟨hgp, hgn.sgp, ?_, ?_, ?_, ?_, ?_, M.δ', M.wX', M.wY', M.AX', M.AY',
    StepPre.newBall hδ M hgn⟩
  · -- invariant 2: off `upCone σ_{i+1}`, `cut > 0`, so `gn = g = f`
    intro p hp hoff
    have hcut : 0 < S.cut p :=
      lt_of_not_ge fun h => hoff ⟨i + 1, hi⟩ le_rfl (S.cut_upCone p hp h)
    rw [hgn.eq_off p hp (lt_max_of_lt_right hcut)]
    exact hg.eq_off p hp fun j hj => hoff j (by omega)
  · -- invariant 3: by `count` and invariant 3 for `g`
    intro ν hν
    obtain ⟨h₁, h₂, -⟩ := htop ν hν
    obtain ⟨h₃, h₄⟩ := hg.top ν hν
    exact ⟨h₁.trans h₃, fun z hz => (h₂ z hz).trans (h₄ z (h₁ ▸ hz))⟩
  · -- the image points of the top coincidences: by `count` and the invariant for `g`
    intro ν hν z hz k
    obtain ⟨h₁, -, h₂⟩ := htop ν hν
    rw [h₂ z hz k]
    exact hg.top_val ν hν z (h₁ ▸ hz) k
  · intro j
    by_cases hj : j = ⟨i + 1, hi⟩
    · subst hj
      rw [← S.Tp_uXp]
      exact hnear S.uXp S.uXp_mem M.F'_X (by rw [S.Tp_uXp]; exact hg.near_x _)
    · exact hfar j hj _ (D.x_mem_openFace j) (hg.near_x j)
  · intro j
    by_cases hj : j = ⟨i + 1, hi⟩
    · subst hj
      rw [← S.Tp_uYp]
      exact hnear S.uYp S.uYp_mem M.F'_Y (by rw [S.Tp_uYp]; exact hg.near_y _)
    · exact hfar j hj _ (D.y_mem_openFace j) (hg.near_y j)

/-- A point `p` of `|K|` with `cut p ≤ 0` lies in `relint σ_{i+1} ∩ O_{i+1}` if the tube does. -/
theorem Region.mem_cell_of_cut_le (R : Region D) (hT : S.Tp '' unitCube _ ⊆ R.O ⟨i + 1, hi⟩)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ D.K.space) (hcut : S.cut p ≤ 0) :
    p ∈ openFace (D.σ ⟨i + 1, hi⟩) ∩ R.O ⟨i + 1, hi⟩ := by
  have h := R.maximal _ p hp (S.cut_upCone p hp hcut)
  exact ⟨h, hT ((S.cut_face_le p (openFace_subset_face _ h)).1 hcut)⟩

/-- **A middle step** inside the region. -/
theorem Region.Inv.step {R : Region D} (h : R.Inv i g) (hi2 : i + 2 < r) :
    ∃ g', R.Inv (i + 1) g' := by
  have hi1 : i + 1 < r := by omega
  obtain ⟨δ, wX, wY, AX, AY, hδ, hδW⟩ := h.ball
  obtain ⟨S, hSW, hT⟩ := R.exists_stepPre (hi := hi1) h.inv hδ (h.maps _) hδW
  obtain ⟨L, ⟨Pr⟩⟩ := S.exists_loc_probe h.inv hδ
  obtain ⟨M, hM⟩ := exists_surg_sub h.inv hδ hi2 L Pr R.isOpen_W hSW
  obtain ⟨gn, hgn⟩ := StepPre.exists_ext (PLGen.exists_pl_extension_into_ball d) h.inv M
  refine ⟨gn, stepInv_succ h.inv hi2 L hδ hgn, fun p hp hoff => ?_, fun j p hpj => ?_,
    M.δ', M.wX', M.wY', M.AX', M.AY', StepPre.newBall hδ M hgn,
    fun w hw => hM (show M.h _ ≤ 0 from (M.δ'_int ⟨w, hw, rfl⟩).le)⟩
  · have hcut : 0 < S.cut p := lt_of_not_ge fun hc => hoff _ (R.mem_cell_of_cut_le hT hp hc)
    rw [hgn.eq_off p hp (lt_max_of_lt_right hcut)]
    exact h.eq_off p hp hoff
  · have hp : p ∈ D.K.space := face_subset_space (D.exact.1 j) (openFace_subset_face _ hpj.1)
    by_cases hP : max (M.h (g p)) (S.cut p) ≤ 0
    · exact hM (hgn.maps p hp hP)
    · rw [hgn.eq_off p hp (not_le.1 hP)]
      exact h.maps j hpj

/-- **Step 0** inside the region. -/
theorem Region.inv_zero (R : Region D) : R.Inv 0 D.f :=
  ⟨D.base, fun _ _ _ => rfl, R.maps, R.exists_ball_zero⟩

/-- Some map satisfies the invariants at level `n ≤ r - 2`. -/
theorem Region.exists_inv (R : Region D) : ∀ n, n + 2 ≤ r → ∃ g, R.Inv n g
  | 0, _ => ⟨D.f, R.inv_zero⟩
  | n + 1, hn => by
    obtain ⟨g, hg⟩ := R.exists_inv n (by omega)
    exact hg.step (by omega)

end TopComb.TolerantTverberg.Dimension
