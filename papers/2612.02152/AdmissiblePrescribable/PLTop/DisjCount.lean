module

public import AdmissiblePrescribable.PLTop.DisjExtend

@[expose] public section

/-!
# The counting of a middle step (Thm 6.1)

The new map `gn` of a middle step (`Ext`) is in general position, and on every cell of dimension
`(r-1)d` its coincidences, their signs and their image points are those of `g`.

Proof. `isGP_of_localized'` with `U = int U = {h < 0}`; `hagree` and `hpre` are `Ext.agree`,
`Ext.pre`; `hfr` is `Surg.thin_coin` (the coincidence images of `g` in `U` are `X`, `Y`, in
`{h < 0}`). For `hin`, let `x` be a coincidence of `gn` with value `z ∈ {h < 0}`.
* Away from `X`, `Y` (`dist ≥ ρ₁`): impossible by `no_interPts_step` (`3 ≤ r`,
  `S = {0, …, i + 1}`, `i₀ = i + 1`): (H1) from `Surg.thin_space` and `P ⊆ upCone σ_{i+1}`
  (`cut_upCone`); (H2) from `ball_inj` and `ball_cut` (the balls miss `P`).
* Near `X` (`dist < ρ₁`): every `x k` lies in a cone `upCone σⱼ` (`Loc.cone_X`, or `P`), so
  `ν` is a permutation of `σ` (slot argument, as in `exists_tupAct_eq_of_forall_mem_upCone`).
  The points on `σⱼ`, `j ≠ i + 1`, are off `P`, so `z ∈ X + range J^Xⱼ` (`Loc.sheet_X`); the
  point on `σ_{i+1}` is in `Tp(b_F)` (then `z ∈ F'(b_F)`) or off `P` (then
  `z ∈ X + range J^X_{i+1}`). Hence `z ∈ X + V_X`, and `z = X` by `Surg.F'_Q_X`, resp. by
  `VX_inf`. Then `x` is a permutation of `D.x` (`eq_x_of_eq_X` for `gn`, which is in strong
  general position), a coincidence of `g`, and `gn = g` near each `x k` (`P` is closed and misses
  `x_j`, `j ≠ i + 1`; near `x_{i+1}`, `F' = F`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-- **Slot argument for a top cell.** If every point of a coincidence on a cell `ν` lies in a cone
over a face of the exact cell `σ`, then `ν` is a permutation of `σ`, and the points lie in the
open faces. -/
private theorem exists_slot_eq {r N d : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {σ ν : Fin r → Finset (Fin (N + 1))} (hσ : IsExactCell K dd σ) (hν : IsPiCell K dd ν)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f ν)
    (hslot : ∀ l, ∃ j, x l ∈ upCone (σ j)) :
    ∃ s : Fin r → Fin r, Function.Bijective s ∧
      ∀ l, ν l = σ (s l) ∧ x l ∈ openFace (σ (s l)) := by
  choose s hs using hslot
  have hinj : Function.Injective s := by
    refine slot_injective hν.2.1 hx s fun l m hlm hdj => ?_
    obtain ⟨v, hv⟩ := K.nonempty_of_mem _ (hσ.1 (s l))
    have hm := (hs m).2
    rw [← hlm] at hm
    exact Finset.disjoint_left.1 hdj ((hs l).2 hv) (hm hv)
  have hbij : Function.Bijective s := Finite.injective_iff_bijective.1 hinj
  have hsub : ∀ l, σ (s l) ⊆ ν l := fun l => (hs l).2.trans (hx.1 l).2
  have hdle : ∀ l ∈ Finset.univ, dims σ (s l) ≤ dims ν l := fun l _ => by
    have := Finset.card_le_card (hsub l)
    simp only [dims]
    omega
  have hsumσ : ∑ l, dims σ (s l) = ∑ j, dd j := by
    rw [hbij.sum_comp (dims σ)]
    exact hσ.prodDim_eq
  have heq : ∀ l ∈ Finset.univ, dims σ (s l) = dims ν l :=
    (Finset.sum_eq_sum_iff_of_le hdle).1
      (le_antisymm (Finset.sum_le_sum hdle) (by rw [hsumσ]; exact hν.prodDim_le))
  refine ⟨s, hbij, fun l => ?_⟩
  have h1 := heq l (Finset.mem_univ _)
  have hne := (K.nonempty_of_mem _ (hσ.1 (s l))).card_pos
  simp only [dims] at h1
  have hc : σ (s l) = ν l := eq_of_subset_of_card_le (hsub l) (by omega)
  refine ⟨hc.symm, (hx.1 l).1, subset_antisymm ?_ (hs l).2⟩
  rw [hc]
  exact (hx.1 l).2

/-- Differences of points of a face are directions of the face. -/
private theorem sub_mem_range_edgeMap {N : ℕ} {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty)
    {p q : Fin (N + 1) → ℝ} (hp : p ∈ face σ) (hq : q ∈ face σ) :
    p - q ∈ LinearMap.range (edgeMap σ) := by
  have h0 : ∀ z ∈ face σ, ∀ u ∉ σ, z u = 0 := fun z hz u hu => by
    by_contra h
    exact hu (hz.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  rw [range_edgeMap hσ, mem_faceDir]
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.1.2, hq.1.2, sub_self]
  · rw [Pi.sub_apply, h0 p hp u hu, h0 q hq u hu, sub_self]

namespace DisjData

namespace StepPre

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  {S : D.StepPre i hi g δ wX wY AX AY}

/-- A point of a face `σⱼ`, `j ≠ i + 1`, is not in the cone over `σ_{i+1}`. -/
private theorem notMem_upCone_of_mem_face {j : Fin r} (hj : j ≠ ⟨i + 1, hi⟩)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ face (D.σ j)) : p ∉ upCone (D.σ ⟨i + 1, hi⟩) := by
  intro hc
  obtain ⟨v, hv⟩ := D.K.nonempty_of_mem _ (D.exact.1 ⟨i + 1, hi⟩)
  exact Finset.disjoint_left.1 (D.exact.2.1 j _ hj) (hp.2 (hc.2 hv)) hv

/-- `gn = g` off the cone over `σ_{i+1}` (which contains `P`). -/
private theorem gn_eq_of_notMem_upCone {ρ₁ : ℝ} {M : S.Surg ρ₁}
    {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hgn : Ext M gn) {p : Fin (D.N + 1) → ℝ}
    (hp : p ∈ D.K.space) (hpc : p ∉ upCone (D.σ ⟨i + 1, hi⟩)) : gn p = g p :=
  hgn.eq_off p hp (not_le.1 fun h => hpc (S.cut_upCone p hp (le_of_max_le_right h)))

/-- `gn = g` on the faces `σⱼ`, `j ≠ i + 1`. -/
private theorem gn_eq_of_mem_face {ρ₁ : ℝ} {M : S.Surg ρ₁}
    {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hgn : Ext M gn) {j : Fin r} (hj : j ≠ ⟨i + 1, hi⟩)
    {p : Fin (D.N + 1) → ℝ} (hp : p ∈ face (D.σ j)) : gn p = g p :=
  gn_eq_of_notMem_upCone hgn (face_subset_space (D.exact.1 j) hp)
    (notMem_upCone_of_mem_face hj hp)

/-- `gn` keeps the coincidence `w` (`x` or `y`) over `Z ∈ U` (`X` or `Y`). -/
private theorem gn_w {ρ₁ : ℝ} {M : S.Surg ρ₁} {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hgn : Ext M gn) {Z : Fin d → ℝ} {w : Fin r → Fin (D.N + 1) → ℝ}
    (hw : ∀ j, w j ∈ openFace (D.σ j)) (hgw : ∀ j, g (w j) = Z)
    {uZ : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ} (huZ : uZ ∈ unitCube _)
    (hTp : S.Tp uZ = w ⟨i + 1, hi⟩) (hZ : M.h Z ≤ 0) (hF'Z : M.F' uZ = S.F uZ) (j : Fin r) :
    gn (w j) = Z := by
  by_cases hj : j = ⟨i + 1, hi⟩
  · have hF : S.F uZ = Z := by
      change g (S.Tp uZ) = Z
      rw [hTp, hgw]
    rw [hj, ← hTp, hgn.tube uZ huZ (by rw [hF]; exact hZ), hF'Z, hF]
  · rw [gn_eq_of_mem_face hgn hj (openFace_subset_face _ (hw j)), hgw]

/-- Near a point `Tp uZ` around which `F' = F`, the maps `g` and `gn` agree on `σ_{i+1}`. -/
private theorem agreeNear_tube (hg : D.StepInv i g) {ρ₁ : ℝ} {M : S.Surg ρ₁}
    {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hgn : Ext M gn)
    {uZ : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ} (huZ : uZ ∈ interior (unitCube _))
    (hh : M.h (S.F uZ) < 0) (hF'Z : ∀ᶠ u in 𝓝 uZ, M.F' u = S.F u) :
    AgreeNear g gn (D.σ ⟨i + 1, hi⟩) (S.Tp uZ) := by
  have hhc : Continuous M.h := continuousOn_univ.1 M.h_pl.continuousOn
  have hFc : ContinuousAt S.F uZ :=
    (S.F_pl hg).continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 huZ)
  have hev : ∀ᶠ u in 𝓝 uZ, u ∈ unitCube _ ∧ M.h (S.F u) < 0 ∧ M.F' u = S.F u := by
    filter_upwards [mem_interior_iff_mem_nhds.1 huZ,
      ((hhc.tendsto _).comp hFc).eventually (gt_mem_nhds hh), hF'Z] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hTc : Continuous S.Tpinv := continuousOn_univ.1 S.Tpinv_pl.continuousOn
  have hev' : ∀ᶠ p in 𝓝 (S.Tp uZ), S.Tpinv p ∈ unitCube _ ∧
      M.h (S.F (S.Tpinv p)) < 0 ∧ M.F' (S.Tpinv p) = S.F (S.Tpinv p) := by
    have h := hTc.tendsto (S.Tp uZ)
    rw [S.Tpinv_Tp] at h
    exact h.eventually hev
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hev'
  refine ⟨ε, hε, fun p hp hpd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hεp hpd
  have hTT : S.Tp (S.Tpinv p) = p := S.Tp_Tpinv p (sub_mem_range_edgeMap
    (D.K.nonempty_of_mem _ (D.exact.1 _)) hp (openFace_subset_face _ (D.x_mem_openFace _)))
  rw [← hTT, hgn.tube _ h1 h2.le, h3]
  rfl

/-- **Away from `X` and `Y`**, `gn` has no coincidence over `int U` (`no_interPts_step`). -/
private theorem hin_far (hi2 : i + 2 < r) {ρ₁ : ℝ} (M : S.Surg ρ₁)
    {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hgn : Ext M gn)
    {ν : Fin r → Finset (Fin (D.N + 1))} (hν : IsPiCell D.K D.dd ν)
    {x : Fin r → Fin (D.N + 1) → ℝ} (hx : x ∈ interPts gn ν) (k : Fin r)
    (hU : M.h (gn (x k)) < 0) (hX : ρ₁ ≤ dist (gn (x k)) D.X)
    (hY : ρ₁ ≤ dist (gn (x k)) D.Y) : False := by
  have hS : #(Finset.univ.filter (fun j : Fin r => (j : ℕ) ≤ i + 1)) < r := by
    have h : Finset.univ.filter (fun j : Fin r => (j : ℕ) ≤ i + 1) = Finset.Iic ⟨i + 1, hi⟩ := by
      ext j
      simp [Fin.le_def]
    rw [h, Fin.card_Iic]
    show i + 1 + 1 < r
    omega
  have hP : ∀ p ∈ D.K.space, max (M.h (g p)) (S.cut p) ≤ 0 →
      p ∈ upCone (D.σ ⟨i + 1, hi⟩) :=
    fun p hp h => S.cut_upCone p hp (le_of_max_le_right h)
  refine no_interPts_step (by omega) (fun j => D.K.nonempty_of_mem _ (D.exact.1 j)) _ hS
    ⟨i + 1, hi⟩ (U := {z | M.h z < 0 ∧ ρ₁ ≤ dist z D.X ∧ ρ₁ ≤ dist z D.Y}) S.ρ S.ball
    S.ball_sub ?_ ?_ hν hx k ⟨hU, hX, hY⟩
  · rintro p hp ⟨hpU, hpX, hpY⟩
    by_cases hPp : max (M.h (g p)) (S.cut p) ≤ 0
    · exact Or.inl ⟨⟨i + 1, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, hP p hp hPp⟩
    · rw [hgn.eq_off p hp (not_le.1 hPp)] at hpU hpX hpY
      rcases M.thin_space p hp hpU.le with ⟨j, hj, hpj⟩ | hb | hd | hd
      · exact Or.inl ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hpj⟩
      · exact Or.inr hb
      · exact absurd hd (not_lt.2 hpX)
      · exact absurd hd (not_lt.2 hpY)
  · intro l p hp q hq hqp
    have hpK : p ∈ D.K.space :=
      face_subset_space (S.ρ_mem l).1 (openFace_subset_face _ (S.ball_sub l hp))
    by_cases hPq : max (M.h (g q)) (S.cut q) ≤ 0
    · exact Or.inr (hP q hq hPq)
    · rw [hgn.eq_off q hq (not_le.1 hPq),
        hgn.eq_off p hpK (lt_max_of_lt_right (S.ball_cut l p hp))] at hqp
      exact Or.inl (S.ball_inj l p hp q hq hqp)

/-- **Near `X` (or `Y`)**: a coincidence of `gn` over `int U` near `Z` is a coincidence of `g`
over `Z`, near which `gn = g`. Stated for a side `(Z, w, J, uZ)`: `(X, x, J^X, u_X)` or
`(Y, y, J^Y, u_Y)`. -/
private theorem hin_near (hg : D.StepInv i g) (L : S.Loc) (M : S.Surg L.ρ₁)
    {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hgn : Ext M gn) {Z : Fin d → ℝ}
    {w : Fin r → Fin (D.N + 1) → ℝ} {J : Fin r → Block d}
    {uZ : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ} (hw : ∀ j, w j ∈ openFace (D.σ j))
    (hgw : ∀ j, g (w j) = Z) (hTp : S.Tp uZ = w ⟨i + 1, hi⟩)
    (huZ : uZ ∈ interior (unitCube _)) (hF'Z : ∀ᶠ u in 𝓝 uZ, M.F' u = S.F u)
    (hcone : ∀ p ∈ D.K.space, dist (g p) Z < L.ρ₂ → ∃ j, p ∈ upCone (D.σ j))
    (hsheet : ∀ j, ∀ p ∈ face (D.σ j), dist (g p) Z < L.ρ₂ →
      g p ∈ AffineSubspace.mk' Z (LinearMap.range (J j).2))
    (hQ : ∀ u ∈ unitCube _, M.h (S.F u) ≤ 0 → M.F' u ∈ AffineSubspace.mk' Z
      (⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (J l).2) →
      dist (M.F' u) Z ≤ L.ρ₁ → M.F' u = Z)
    (hV : (⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (J l).2) ⊓
      LinearMap.range (J ⟨i + 1, hi⟩).2 = ⊥)
    (heqZ : ∀ p ∈ D.K.space, gn p = Z → ∃ j, p = w j)
    {ν : Fin r → Finset (Fin (D.N + 1))} (hν : IsPiCell D.K D.dd ν)
    {x : Fin r → Fin (D.N + 1) → ℝ} (hx : x ∈ interPts gn ν) {z : Fin d → ℝ}
    (hxz : ∀ l, gn (x l) = z) (hU : M.h z < 0) (hd : dist z Z < L.ρ₁) :
    x ∈ interPts g ν ∧ ∀ l, AgreeNear g gn (ν l) (x l) := by
  have hxK : ∀ l, x l ∈ D.K.space := fun l => face_subset_space (hν.1 l) (hx.1 l)
  have hd₂ : dist z Z < L.ρ₂ := hd.trans L.ρ₁_lt
  -- every point lies in a cone over a face of `σ`, so `ν` is a permutation of `σ`
  have hslot : ∀ l, ∃ j, x l ∈ upCone (D.σ j) := by
    intro l
    by_cases hc : x l ∈ upCone (D.σ ⟨i + 1, hi⟩)
    · exact ⟨_, hc⟩
    · refine hcone (x l) (hxK l) ?_
      rw [← gn_eq_of_notMem_upCone hgn (hxK l) hc, hxz]
      exact hd₂
  obtain ⟨s, hs, hνs⟩ := exists_slot_eq D.exact hν hx hslot
  -- the points on `σⱼ`, `j ≠ i + 1`, give `z ∈ Z + range Jⱼ`
  have hsh : ∀ j, j ≠ ⟨i + 1, hi⟩ → z - Z ∈ LinearMap.range (J j).2 := by
    intro j hj
    obtain ⟨l, rfl⟩ := hs.2 j
    have h1 := gn_eq_of_mem_face hgn hj (openFace_subset_face _ (hνs l).2)
    have h2 := hsheet (s l) (x l) (openFace_subset_face _ (hνs l).2)
      (by rw [← h1, hxz]; exact hd₂)
    rwa [AffineSubspace.mem_mk', vsub_eq_sub, ← h1, hxz] at h2
  have hzV : z - Z ∈ ⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (J l).2 :=
    (Submodule.mem_iInf _).2 fun j => (Submodule.mem_iInf _).2 fun hj => hsh j hj
  -- the point on `σ_{i+1}`: `z = Z`
  have hzZ : z = Z := by
    obtain ⟨l₀, hl₀⟩ := hs.2 ⟨i + 1, hi⟩
    have hface : x l₀ ∈ face (D.σ ⟨i + 1, hi⟩) := by
      rw [← hl₀]
      exact openFace_subset_face _ (hνs l₀).2
    by_cases hP : max (M.h (g (x l₀))) (S.cut (x l₀)) ≤ 0
    · obtain ⟨u, hu, hTu⟩ := (S.cut_face_le _ hface).1 (le_of_max_le_right hP)
      have hhu : M.h (S.F u) ≤ 0 := by
        change M.h (g (S.Tp u)) ≤ 0
        rw [hTu]
        exact le_of_max_le_left hP
      have hzF : M.F' u = z := by rw [← hxz l₀, ← hTu, hgn.tube u hu hhu]
      rw [← hzF] at hzV hd ⊢
      exact hQ u hu hhu (by rwa [AffineSubspace.mem_mk', vsub_eq_sub]) hd.le
    · have h1 := hgn.eq_off _ (hxK l₀) (not_le.1 hP)
      have h2 := hsheet _ (x l₀) hface (by rw [← h1, hxz]; exact hd₂)
      rw [AffineSubspace.mem_mk', vsub_eq_sub, ← h1, hxz] at h2
      have h3 := Submodule.mem_inf.2 ⟨hzV, h2⟩
      rwa [hV, Submodule.mem_bot, sub_eq_zero] at h3
  -- so `x` is a permutation of `w`, a coincidence of `g`
  have hxw : ∀ l, ∃ j, x l = w j := fun l => heqZ _ (hxK l) (by rw [hxz, hzZ])
  have hgx : ∀ l, g (x l) = Z := fun l => by
    obtain ⟨j, hj⟩ := hxw l
    rw [hj, hgw]
  refine ⟨⟨hx.1, fun a b => by rw [hgx, hgx]⟩, fun l => ?_⟩
  -- `g = gn` near each point
  rw [(hνs l).1]
  by_cases hl : s l = ⟨i + 1, hi⟩
  · obtain ⟨j, hj⟩ := hxw l
    have hj' : j = ⟨i + 1, hi⟩ := by
      by_contra hne
      have h1 := (hνs l).2.2
      rw [hj, (hw j).2, hl] at h1
      obtain ⟨v, hv⟩ := D.K.nonempty_of_mem _ (D.exact.1 j)
      exact Finset.disjoint_left.1 (D.exact.2.1 j _ hne) hv (h1 ▸ hv)
    rw [hl, hj, hj', ← hTp]
    refine agreeNear_tube hg hgn huZ ?_ hF'Z
    change M.h (g (S.Tp uZ)) < 0
    rw [hTp, hgw, ← hzZ]
    exact hU
  · exact ⟨1, one_pos, fun p hp _ => (gn_eq_of_mem_face hgn hl hp).symm⟩

/-- **The counting of a middle step.** -/
theorem count (hg : D.StepInv i g) (hi2 : i + 2 < r) (L : S.Loc) (M : S.Surg L.ρ₁)
    {gn : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} (hgn : Ext M gn) :
    IsGP D.K D.dd gn ∧ ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν →
      interPts gn ν = interPts g ν ∧ (∀ z ∈ interPts gn ν, localSign gn ν z = localSign g ν z) ∧
        ∀ z ∈ interPts gn ν, ∀ k, gn (z k) = g (z k) := by
  have hhc : Continuous M.h := continuousOn_univ.1 M.h_pl.continuousOn
  have hXh : M.h D.X < 0 := M.disk_sub S.X_mem
  have hYh : M.h D.Y < 0 := M.disk_sub S.Y_mem
  have hgnx : ∀ j, gn (D.x j) = D.X := gn_w hgn D.x_mem_openFace hg.g_x
    (interior_subset S.uXp_mem) S.Tp_uXp hXh.le M.F'_X.self_of_nhds
  have hgny : ∀ j, gn (D.y j) = D.Y := gn_w hgn D.y_mem_openFace hg.g_y
    (interior_subset S.uYp_mem) S.Tp_uYp hYh.le M.F'_Y.self_of_nhds
  -- the coincidence images of `g` on the frontier of `U` (there are none)
  have hfr : ∀ ν, IsPiCell D.K D.dd ν → ∀ x ∈ interPts g ν, ∀ k,
      g (x k) ∉ frontier {z | M.h z < 0} := by
    intro ν hν x hx k hk
    have h0 : M.h (g (x k)) = 0 := frontier_lt_subset_eq hhc continuous_const hk
    rcases lt_or_ge (prodDim ν) ((r - 1) * d) with hlt | hge
    · rw [hg.gp.2.2.1 ν hν hlt] at hx
      exact hx
    · rcases M.thin_coin ν ⟨hν, le_antisymm (hν.prodDim_le.trans D.sum_eq.le) hge⟩ x hx k
        h0.le with h | h
      · rw [h] at h0
        exact hXh.ne h0
      · rw [h] at h0
        exact hYh.ne h0
  -- the coincidences of `gn` over `U`
  have hin : ∀ ν, IsPiCell D.K D.dd ν → ∀ x ∈ interPts gn ν,
      (∃ k, gn (x k) ∈ {z | M.h z < 0}) →
      x ∈ interPts g ν ∧ ∀ k, AgreeNear g gn (ν k) (x k) := by
    rintro ν hν x hx ⟨k, hk⟩
    have hxz : ∀ l, gn (x l) = gn (x k) := fun l => hx.2 l k
    by_cases hX : dist (gn (x k)) D.X < L.ρ₁
    · exact hin_near hg L M hgn D.x_mem_openFace hg.g_x S.Tp_uXp S.uXp_mem M.F'_X L.cone_X
        L.sheet_X M.F'_Q_X (D.VX_inf _) (fun p hp hgp => D.eq_x_of_eq_X hgn.sgp
          ⟨D.hx.1, fun a b => by rw [hgnx, hgnx]⟩ hp fun j => by rw [hgp, hgnx])
        hν hx hxz hk hX
    by_cases hY : dist (gn (x k)) D.Y < L.ρ₁
    · exact hin_near hg L M hgn D.y_mem_openFace hg.g_y S.Tp_uYp S.uYp_mem M.F'_Y L.cone_Y
        L.sheet_Y M.F'_Q_Y (D.VY_inf _) (fun p hp hgp => D.eq_y_of_eq_Y hgn.sgp
          ⟨D.hy.1, fun a b => by rw [hgny, hgny]⟩ hp fun j => by rw [hgp, hgny])
        hν hx hxz hk hY
    exact (hin_far hi2 M hgn hν hx k hk (not_lt.1 hX) (not_lt.1 hY)).elim
  obtain ⟨hGP, hkeep, hsub, hsign, hval⟩ := isGP_of_localized' hg.gp (U := {z | M.h z < 0})
    (isOpen_lt hhc continuous_const) hgn.pl hgn.cont
    (fun p hp h => hgn.agree p hp (not_lt.1 h)) hgn.pre hfr hin
  refine ⟨hGP, fun ν hν => ⟨subset_antisymm (hsub ν hν.1) fun x hx => ?_,
    fun z hz => hsign ν hν z hz, fun z hz => hval ν hν.1 z hz⟩⟩
  by_cases hU : ∃ k, M.h (g (x k)) < 0
  · obtain ⟨k, hk⟩ := hU
    have hxK : ∀ l, x l ∈ D.K.space := fun l => face_subset_space (hν.1.1 l) (hx.1 l)
    refine ⟨hx.1, fun a b => ?_⟩
    rcases M.thin_coin ν hν x hx k hk.le with h | h
    · obtain ⟨ja, hja⟩ := hg.eq_x_of_eq_X (hxK a) (by rw [hx.2 a k, h])
      obtain ⟨jb, hjb⟩ := hg.eq_x_of_eq_X (hxK b) (by rw [hx.2 b k, h])
      rw [hja, hjb, hgnx, hgnx]
    · obtain ⟨ja, hja⟩ := hg.eq_y_of_eq_Y (hxK a) (by rw [hx.2 a k, h])
      obtain ⟨jb, hjb⟩ := hg.eq_y_of_eq_Y (hxK b) (by rw [hx.2 b k, h])
      rw [hja, hjb, hgny, hgny]
  · push Not at hU
    exact hkeep ν hν.1 x hx fun k => not_lt.2 (hU k)

end StepPre

end DisjData

end AdmissiblePrescribable
