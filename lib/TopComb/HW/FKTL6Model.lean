module

public import TopComb.HW.FKTL6Desc
public import TopComb.HW.FKTL6JoinBd
public import TopComb.HW.FKTProp5

@[expose] public section

/-!
# The join model of `Δ * B` (input of Weber's Lemma 6, the link step)

In the link step of Weber's disjoining move for `r ≥ 1`, the ball `Bd = Δ * B` (an internal join
with unique join coordinates) is the image of the cube of `ℝᵘ × (ℝʳ × ℝᶜ)` (sup norms) under the
collapse map
`χ(x, w, x') = ν(w) σ(−w/‖w‖) + (1 − ν(w)) χ_B(x, x')`, `ν(w) = min ‖w‖ 1`,
where `σ` parametrizes `Δ` by the unit sphere of `ℝʳ` and `χ_B` is a cube chart of `B` carrying
`[-1,1]ᵘ × 0` onto a ball `A_q ⊆ B`. The model of Weber's Prop. 5 (`suspCube`) maps through `χ`
to the join `Δ * (χ_B ∘ h)`.

* `IsJoinInj.coords`, `IsJoinInj.mem_of_mem_joinSet`: unique join coordinates.
* `joinModel cB cD`: the collapse map `χ` (with a radial clamp on `(x, x')`, so that it is defined
  and continuous everywhere); `IsJoinModel`: the hypotheses on the charts.
* `continuous_joinModel`, `joinModel_mem`, `joinModel_mem_left_iff` (`χ m ∈ Δ ↔ ‖w‖ ≥ 1`),
  `joinModel_mem_q_iff` (`χ m ∈ A_q ↔ (w, x') = 0`), `injOn_joinModel` (on `‖w‖ < 1`),
  `image_joinModel`, `image_joinModel_M0`, `tendsto_joinModel` (near `‖w‖ = 1`, `χ` depends only
  on `w`).
* `jinv`: the inverse of `χ` on `Bd ∖ Δ`, continuous; `jw`: the `ℝʳ`-coordinate of `Bd`,
  continuous on `Bd`.
-/

noncomputable section

open Set Metric Filter Topology Function

namespace TopComb.HW

section JoinCoords

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Unique join coordinates**, in coordinates: equal points `(1 - t) x + t y` have equal `t`,
equal `x` unless `t = 1` and equal `y` unless `t = 0`. -/
theorem IsJoinInj.coords {S T : Set V} (h : IsJoinInj S T) {x x' y y' : V} {t t' : ℝ}
    (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T) (hy' : y' ∈ T) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (he : (1 - t) • x + t • y = (1 - t') • x' + t' • y') :
    t = t' ∧ (t ≠ 1 → x = x') ∧ (t ≠ 0 → y = y') := by
  have key := h ⟨x, hx, y, hy, t, ht, rfl⟩ ⟨x', hx', y', hy', t', ht', rfl⟩
    (by rw [joinSum_joinPt, joinSum_joinPt]; exact he)
  simp only [TopComb.joinPt, Prod.mk.injEq] at key
  obtain ⟨h1, h2, h3⟩ := key
  subst h3
  refine ⟨rfl, fun ht1 => ?_, fun ht0 => ?_⟩
  · exact smul_right_injective V (sub_ne_zero.2 (Ne.symm ht1)) h1
  · exact smul_right_injective V ht0 h2

/-- A join point with `t ≠ 0` is not in the left factor. -/
theorem IsJoinInj.not_mem_left {S T : Set V} (h : IsJoinInj S T) {x y : V} {t : ℝ} (hx : x ∈ S)
    (hy : y ∈ T) (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : t ≠ 0) : (1 - t) • x + t • y ∉ S := fun hm =>
  ht0 (h.coords hx hm hy hy ht ⟨le_rfl, zero_le_one⟩ (by simp)).1

/-- A join point with `t ≠ 1` is not in the right factor. -/
theorem IsJoinInj.not_mem_right {S T : Set V} (h : IsJoinInj S T) {x y : V} {t : ℝ} (hx : x ∈ S)
    (hy : y ∈ T) (ht : t ∈ Icc (0 : ℝ) 1) (ht1 : t ≠ 1) : (1 - t) • x + t • y ∉ T := fun hm =>
  ht1 (h.coords hx hx hy hm ht ⟨zero_le_one, le_rfl⟩ (by simp)).1

/-- **A join point over `X ⊆ T`** with `t ≠ 0` has its `T`-coordinate in `X`. -/
theorem IsJoinInj.mem_of_mem_joinSet {S T X : Set V} (h : IsJoinInj S T) (hX : X ⊆ T) {x y : V}
    {t : ℝ} (hx : x ∈ S) (hy : y ∈ T) (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : t ≠ 0)
    (hm : (1 - t) • x + t • y ∈ joinSet S X) : y ∈ X := by
  rcases hm with (hm | hm) | hm
  · exact absurd hm (h.not_mem_left hx hy ht ht0)
  · have := h.coords hx hx hy (hX hm) ht ⟨zero_le_one, le_rfl⟩ (by simp)
    rw [this.2.2 ht0]; exact hm
  · obtain ⟨a, ha, hm⟩ := mem_iUnion₂.1 hm
    obtain ⟨b, hb, s, t', hs, ht', hst, he⟩ := mem_iUnion₂.1 hm
    have hs' : s = 1 - t' := by linarith
    subst hs'
    have := h.coords hx ha hy (hX hb) ht ⟨ht', by linarith⟩ he.symm
    rw [this.2.2 ht0]; exact hb

end JoinCoords

section Model

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u r c : ℕ}

/-- The radial clamp onto the unit ball. -/
def jclamp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : F) : F := (max 1 ‖p‖)⁻¹ • p

theorem jclamp_pos {F : Type*} [NormedAddCommGroup F] (p : F) : 0 < max 1 ‖p‖ :=
  lt_max_of_lt_left one_pos

theorem norm_jclamp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : F) :
    ‖jclamp p‖ ≤ 1 := by
  rw [jclamp, norm_smul, norm_inv, Real.norm_of_nonneg (jclamp_pos p).le,
    inv_mul_le_iff₀ (jclamp_pos p), mul_one]
  exact le_max_right _ _

theorem jclamp_of_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : F}
    (hp : ‖p‖ ≤ 1) : jclamp p = p := by
  rw [jclamp, max_eq_left hp, inv_one, one_smul]

theorem continuous_jclamp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (jclamp : F → F) :=
  ((continuous_const.max continuous_norm).inv₀ fun p => (jclamp_pos p).ne').smul continuous_id

/-- The direction `−w / ‖w‖` on the unit sphere (`0` at `0`). -/
def jdir (w : Fin r → ℝ) : Fin r → ℝ := -(‖w‖⁻¹ • w)

theorem jdir_mem {w : Fin r → ℝ} (hw : w ≠ 0) : jdir w ∈ sphere (0 : Fin r → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, jdir, norm_neg, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

theorem jdir_zero : jdir (0 : Fin r → ℝ) = 0 := by simp [jdir]

theorem continuousAt_jdir {w : Fin r → ℝ} (hw : w ≠ 0) : ContinuousAt jdir w :=
  ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw)).smul continuousAt_id).neg

theorem eq_of_jdir_eq {w w' : Fin r → ℝ} (hw : w ≠ 0) (hn : ‖w‖ = ‖w'‖)
    (he : jdir w = jdir w') : w = w' := by
  rw [jdir, jdir, neg_inj, ← hn] at he
  exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hw)) he

theorem jdir_smul_neg {v : Fin r → ℝ} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) :
    jdir (-(s • v)) = v := by
  rw [jdir, norm_neg, norm_smul, Real.norm_of_nonneg hs.le, hv, mul_one, smul_neg, neg_neg,
    smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- The model space `ℝᵘ × (ℝʳ × ℝᶜ)`. -/
abbrev JM (u r c : ℕ) : Type := (Fin u → ℝ) × ((Fin r → ℝ) × (Fin c → ℝ))

/-- The `(x, x')`-coordinates of a model point. -/
def jp (m : JM u r c) : (Fin u → ℝ) × (Fin c → ℝ) := (m.1, m.2.2)

theorem continuous_jp : Continuous (jp : JM u r c → _) := by unfold jp; fun_prop

/-- The join parameter `t = 1 − min ‖w‖ 1` of a model point. -/
def jt (m : JM u r c) : ℝ := 1 - min ‖m.2.1‖ 1

theorem jt_mem (m : JM u r c) : jt m ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold jt; linarith [min_le_right ‖m.2.1‖ 1],
    by unfold jt; linarith [le_min (norm_nonneg m.2.1) zero_le_one]⟩

/-- **The collapse map** `χ(x, w, x') = ν(w) cD(−w/‖w‖) + (1 − ν(w)) cB(clamp (x, x'))`. -/
def joinModel (cB : (Fin u → ℝ) × (Fin c → ℝ) → E) (cD : (Fin r → ℝ) → E) (m : JM u r c) : E :=
  (1 - jt m) • cD (jdir m.2.1) + jt m • cB (jclamp (jp m))

/-- The hypotheses on the charts: `cB` a chart of `B` from the cube carrying `[-1,1]ᵘ × 0` onto
`A_q`, `cD` a parametrization of `Δ` by the unit sphere, unique join coordinates. -/
structure IsJoinModel (cB : (Fin u → ℝ) × (Fin c → ℝ) → E) (cD : (Fin r → ℝ) → E)
    (Δ B Aq : Set E) : Prop where
  cB_cont : ContinuousOn cB (closedBall 0 1)
  cB_maps : MapsTo cB (closedBall 0 1) B
  cB_inj : InjOn cB (closedBall 0 1)
  cB_surj : SurjOn cB (closedBall 0 1) B
  cB_q : ∀ p ∈ closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1, cB p ∈ Aq ↔ p.2 = 0
  q_sub : Aq ⊆ B
  cD_cont : ContinuousOn cD (sphere 0 1)
  cD_maps : MapsTo cD (sphere 0 1) Δ
  cD_inj : InjOn cD (sphere 0 1)
  cD_surj : SurjOn cD (sphere 0 1) Δ
  Δ_ne : Δ.Nonempty
  inj : IsJoinInj Δ B

variable {cB : (Fin u → ℝ) × (Fin c → ℝ) → E} {cD : (Fin r → ℝ) → E} {Δ B Aq : Set E}

theorem jt_eq_zero_iff (m : JM u r c) : jt m = 0 ↔ 1 ≤ ‖m.2.1‖ := by
  unfold jt
  constructor
  · intro h
    by_contra h'
    rw [min_eq_left (not_le.1 h').le] at h
    linarith
  · intro h; rw [min_eq_right h]; ring

theorem jt_eq_one_iff (m : JM u r c) : jt m = 1 ↔ m.2.1 = 0 := by
  unfold jt
  constructor
  · intro h
    have h0 : min ‖m.2.1‖ 1 = 0 := by linarith
    rcases min_choice ‖m.2.1‖ 1 with h1 | h1
    · rw [h1] at h0; exact norm_eq_zero.1 h0
    · rw [h1] at h0; norm_num at h0
  · intro h; simp [h]

theorem continuous_jt : Continuous (jt : JM u r c → ℝ) := by unfold jt; fun_prop

theorem jclamp_mem_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : F) :
    jclamp p ∈ closedBall (0 : F) 1 := mem_closedBall_zero_iff.2 (norm_jclamp_le p)

namespace IsJoinModel

variable (hM : IsJoinModel cB cD Δ B Aq)
include hM

theorem B_ne : B.Nonempty :=
  ⟨cB 0, hM.cB_maps (mem_closedBall_self zero_le_one)⟩

/-- Every model point is a join point `(1 − t) δ + t b` with `δ ∈ Δ`, `b = cB (clamp (x, x'))`. -/
theorem rep (m : JM u r c) : ∃ δ ∈ Δ, joinModel cB cD m = (1 - jt m) • δ +
    jt m • cB (jclamp (jp m)) ∧ (m.2.1 ≠ 0 → δ = cD (jdir m.2.1)) := by
  by_cases hw : m.2.1 = 0
  · obtain ⟨δ, hδ⟩ := hM.Δ_ne
    refine ⟨δ, hδ, ?_, fun h => absurd hw h⟩
    have : jt m = 1 := by simp [jt, hw]
    simp [joinModel, this]
  · exact ⟨_, hM.cD_maps (jdir_mem hw), rfl, fun _ => rfl⟩

theorem cB_clamp_mem (m : JM u r c) : cB (jclamp (jp m)) ∈ B :=
  hM.cB_maps (jclamp_mem_closedBall _)

theorem joinModel_mem (m : JM u r c) : joinModel cB cD m ∈ joinSet Δ B := by
  obtain ⟨δ, hδ, he, -⟩ := hM.rep m
  rw [mem_joinSet_iff hM.B_ne]
  exact Or.inr ⟨δ, hδ, _, hM.cB_clamp_mem m, jt m, jt_mem m, he⟩

/-- `χ m ∈ Δ` iff `‖w‖ ≥ 1`. -/
theorem joinModel_mem_left_iff (m : JM u r c) : joinModel cB cD m ∈ Δ ↔ 1 ≤ ‖m.2.1‖ := by
  obtain ⟨δ, hδ, he, -⟩ := hM.rep m
  constructor
  · intro h
    by_contra h'
    have ht0 : jt m ≠ 0 := fun h0 => h' ((jt_eq_zero_iff m).1 h0)
    rw [he] at h
    exact hM.inj.not_mem_left hδ (hM.cB_clamp_mem m) (jt_mem m) ht0 h
  · intro h
    rw [he, (jt_eq_zero_iff m).2 h]
    simpa using hδ

/-- `χ m ∈ A_q` iff `(w, x') = 0`. -/
theorem joinModel_mem_q_iff (m : JM u r c) : joinModel cB cD m ∈ Aq ↔ m.2 = 0 := by
  obtain ⟨δ, hδ, he, -⟩ := hM.rep m
  have hcl : ∀ p : (Fin u → ℝ) × (Fin c → ℝ), (jclamp p).2 = 0 ↔ p.2 = 0 := fun p => by
    rw [jclamp, Prod.smul_snd, smul_eq_zero, or_iff_right (inv_ne_zero (jclamp_pos p).ne')]
  constructor
  · intro h
    have ht1 : jt m = 1 := by
      by_contra ht1
      rw [he] at h
      exact hM.inj.not_mem_right hδ (hM.cB_clamp_mem m) (jt_mem m) ht1 (hM.q_sub h)
    have hw := (jt_eq_one_iff m).1 ht1
    rw [he, ht1] at h
    simp only [sub_self, zero_smul, one_smul, zero_add] at h
    have h2 := ((hcl _).1 ((hM.cB_q _ (jclamp_mem_closedBall _)).1 h))
    exact Prod.ext hw h2
  · intro h
    have hw : m.2.1 = 0 := congrArg Prod.fst h
    have hx : m.2.2 = 0 := congrArg Prod.snd h
    have ht1 : jt m = 1 := (jt_eq_one_iff m).2 hw
    rw [he, ht1]
    simp only [sub_self, zero_smul, one_smul, zero_add]
    exact (hM.cB_q _ (jclamp_mem_closedBall _)).2 ((hcl _).2 hx)

/-- The part `‖w‖ < 1` of the cube. -/
def M0 (u r c : ℕ) : Set (JM u r c) := {m | ‖m‖ ≤ 1 ∧ ‖m.2.1‖ < 1}

omit hM in
theorem M0_subset : M0 u r c ⊆ closedBall 0 1 := fun _ hm => mem_closedBall_zero_iff.2 hm.1

omit hM in
theorem norm_jp_le {m : JM u r c} (hm : ‖m‖ ≤ 1) : ‖jp m‖ ≤ 1 := by
  simp only [jp, Prod.norm_def] at hm ⊢
  exact max_le (le_trans (le_max_left _ _) hm)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))

omit hM in
theorem norm_w_le {m : JM u r c} (hm : ‖m‖ ≤ 1) : ‖m.2.1‖ ≤ 1 :=
  le_trans (norm_fst_le m.2) (le_trans (norm_snd_le m) hm)

/-- **`χ` is injective on `‖w‖ < 1`**. -/
theorem injOn_joinModel : InjOn (joinModel cB cD) (M0 u r c) := by
  intro m hm m' hm' h
  obtain ⟨δ, hδ, he, hδe⟩ := hM.rep m
  obtain ⟨δ', hδ', he', hδe'⟩ := hM.rep m'
  rw [he, he'] at h
  obtain ⟨htt, hδδ, hbb⟩ := hM.inj.coords hδ hδ' (hM.cB_clamp_mem m) (hM.cB_clamp_mem m')
    (jt_mem m) (jt_mem m') h
  have hpos : jt m ≠ 0 := fun h0 => absurd ((jt_eq_zero_iff m).1 h0) (not_le.2 hm.2)
  have hp : jp m = jp m' := by
    have := hM.cB_inj (jclamp_mem_closedBall _) (jclamp_mem_closedBall _) (hbb hpos)
    rwa [jclamp_of_norm_le (norm_jp_le hm.1), jclamp_of_norm_le (norm_jp_le hm'.1)] at this
  have hn : ‖m.2.1‖ = ‖m'.2.1‖ := by
    have h1 : min ‖m.2.1‖ 1 = min ‖m'.2.1‖ 1 := by unfold jt at htt; linarith
    rwa [min_eq_left hm.2.le, min_eq_left hm'.2.le] at h1
  have hw : m.2.1 = m'.2.1 := by
    by_cases hw0 : m.2.1 = 0
    · rw [hw0, norm_zero] at hn
      rw [hw0, norm_eq_zero.1 hn.symm]
    · have hw0' : m'.2.1 ≠ 0 := fun h0 => hw0 (by rw [h0, norm_zero] at hn; exact norm_eq_zero.1 hn)
      have ht1 : jt m ≠ 1 := fun h1 => hw0 ((jt_eq_one_iff m).1 h1)
      have hd := hδδ ht1
      rw [hδe hw0, hδe' hw0'] at hd
      exact eq_of_jdir_eq hw0 hn (hM.cD_inj (jdir_mem hw0) (jdir_mem hw0') hd)
  have h1 : m.1 = m'.1 := congrArg (fun p : (Fin u → ℝ) × (Fin c → ℝ) => p.1) hp
  have h2 : m.2.2 = m'.2.2 := congrArg (fun p : (Fin u → ℝ) × (Fin c → ℝ) => p.2) hp
  exact Prod.ext h1 (Prod.ext hw h2)

/-- On the cube, `χ` determines the `ℝʳ`-coordinate `w`. -/
theorem w_eq_of_joinModel_eq {m m' : JM u r c} (hm : m ∈ closedBall 0 1)
    (hm' : m' ∈ closedBall 0 1) (h : joinModel cB cD m = joinModel cB cD m') :
    m.2.1 = m'.2.1 := by
  have hm1 := mem_closedBall_zero_iff.1 hm
  have hm1' := mem_closedBall_zero_iff.1 hm'
  by_cases hw : ‖m.2.1‖ < 1
  · have hw' : ‖m'.2.1‖ < 1 := by
      by_contra hw'
      have := (hM.joinModel_mem_left_iff m').2 (not_lt.1 hw')
      rw [← h] at this
      exact hw.not_ge ((hM.joinModel_mem_left_iff m).1 this)
    exact congrArg (fun m => m.2.1) (hM.injOn_joinModel ⟨hm1, hw⟩ ⟨hm1', hw'⟩ h)
  · have hw1 : ‖m.2.1‖ = 1 := le_antisymm (norm_w_le hm1) (not_lt.1 hw)
    have hΔ := (hM.joinModel_mem_left_iff m).2 hw1.ge
    rw [h] at hΔ
    have hw1' : ‖m'.2.1‖ = 1 := le_antisymm (norm_w_le hm1') ((hM.joinModel_mem_left_iff m').1 hΔ)
    have hw0 : m.2.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw1; exact zero_ne_one hw1
    have hw0' : m'.2.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw1'; exact zero_ne_one hw1'
    have e1 : joinModel cB cD m = cD (jdir m.2.1) := by
      simp [joinModel, (jt_eq_zero_iff m).2 hw1.ge]
    have e2 : joinModel cB cD m' = cD (jdir m'.2.1) := by
      simp [joinModel, (jt_eq_zero_iff m').2 hw1'.ge]
    rw [e1, e2] at h
    exact eq_of_jdir_eq hw0 (hw1.trans hw1'.symm)
      (hM.cD_inj (jdir_mem hw0) (jdir_mem hw0') h)

/-- **`χ` maps the cube onto `Δ * B`.** -/
theorem image_joinModel : joinModel cB cD '' closedBall (0 : JM u r c) 1 = joinSet Δ B := by
  refine Subset.antisymm (image_subset_iff.2 fun m _ => hM.joinModel_mem m) ?_
  intro y hy
  rw [mem_joinSet_iff hM.B_ne] at hy
  rcases hy with hy | ⟨a, ha, b, hb, t, ht, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hM.cB_surj hy
    refine ⟨(p.1, (0, p.2)), ?_, ?_⟩
    · have hp1 := mem_closedBall_zero_iff.1 hp
      rw [mem_closedBall_zero_iff]
      simp only [Prod.norm_def, norm_zero] at hp1 ⊢
      exact max_le (le_trans (le_max_left _ _) hp1)
        (max_le zero_le_one (le_trans (le_max_right _ _) hp1))
    · have hjt : jt ((p.1, (0, p.2)) : JM u r c) = 1 := by simp [jt]
      have hjp : jp ((p.1, (0, p.2)) : JM u r c) = p := rfl
      simp only [joinModel, hjt, hjp, sub_self, zero_smul, one_smul, zero_add,
        jclamp_of_norm_le (mem_closedBall_zero_iff.1 hp)]
  · obtain ⟨v, hv, rfl⟩ := hM.cD_surj ha
    obtain ⟨p, hp, rfl⟩ := hM.cB_surj hb
    have hv1 := mem_sphere_zero_iff_norm.1 hv
    have hp1 := mem_closedBall_zero_iff.1 hp
    set m : JM u r c := (p.1, (-((1 - t) • v), p.2)) with hmdef
    have hwn : ‖m.2.1‖ = 1 - t := by
      simp only [hmdef, norm_neg, norm_smul, hv1, mul_one]
      exact Real.norm_of_nonneg (by linarith [ht.2])
    refine ⟨m, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      simp only [Prod.norm_def] at hp1 ⊢
      refine max_le (le_trans (le_max_left _ _) hp1) (max_le ?_ (le_trans (le_max_right _ _) hp1))
      have : ‖m.2.1‖ ≤ 1 := by rw [hwn]; linarith [ht.1]
      exact this
    · have hjt : jt m = t := by
        unfold jt; rw [hwn, min_eq_left (by linarith [ht.1])]; ring
      have hjp : jp m = p := rfl
      simp only [joinModel, hjt, hjp, jclamp_of_norm_le hp1]
      rcases eq_or_lt_of_le ht.2 with ht1 | ht1
      · rw [ht1]; simp
      · rw [show m.2.1 = -((1 - t) • v) from rfl, jdir_smul_neg hv1 (by linarith)]

/-- `χ` maps `‖w‖ < 1` onto `Δ * B ∖ Δ`. -/
theorem image_joinModel_M0 : joinModel cB cD '' M0 u r c = joinSet Δ B \ Δ := by
  ext y
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨hM.joinModel_mem m, fun h => hm.2.not_ge ((hM.joinModel_mem_left_iff m).1 h)⟩
  · rintro ⟨hy, hyΔ⟩
    rw [← hM.image_joinModel] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨m, ⟨mem_closedBall_zero_iff.1 hm,
      not_le.1 fun h => hyΔ ((hM.joinModel_mem_left_iff m).2 h)⟩, rfl⟩

/-- `cD` is bounded on the sphere and at `0`. -/
theorem exists_bound_cD : ∃ C, ∀ w : Fin r → ℝ, ‖cD (jdir w)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : Fin r → ℝ) 1).image_of_continuousOn
    hM.cD_cont).isBounded.exists_norm_le
  refine ⟨max C ‖cD 0‖, fun w => ?_⟩
  by_cases hw : w = 0
  · rw [hw, jdir_zero]; exact le_max_right _ _
  · exact (hC _ ⟨_, jdir_mem hw, rfl⟩).trans (le_max_left _ _)

theorem exists_bound_cB : ∃ C, ∀ p : (Fin u → ℝ) × (Fin c → ℝ), ‖cB (jclamp p)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : (Fin u → ℝ) × (Fin c → ℝ)) 1).image_of_continuousOn
    hM.cB_cont).isBounded.exists_norm_le
  exact ⟨C, fun p => hC _ ⟨_, jclamp_mem_closedBall p, rfl⟩⟩

theorem continuous_cB_clamp : Continuous fun p : (Fin u → ℝ) × (Fin c → ℝ) => cB (jclamp p) :=
  hM.cB_cont.comp_continuous continuous_jclamp jclamp_mem_closedBall

theorem continuousAt_cD_jdir {w : Fin r → ℝ} (hw : w ≠ 0) : ContinuousAt (fun w => cD (jdir w)) w :=
  (hM.cD_cont.continuousWithinAt (jdir_mem hw)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨continuousAt_jdir hw, by
      filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
      exact jdir_mem hw'⟩)

/-- **`χ` is continuous.** -/
theorem continuous_joinModel : Continuous (joinModel cB cD : JM u r c → E) := by
  have h2 : Continuous fun m : JM u r c => jt m • cB (jclamp (jp m)) :=
    continuous_jt.smul (hM.continuous_cB_clamp.comp continuous_jp)
  have h1 : Continuous fun m : JM u r c => (1 - jt m) • cD (jdir m.2.1) := by
    have hw : Continuous fun w : Fin r → ℝ => min ‖w‖ 1 • cD (jdir w) := by
      obtain ⟨C, hC⟩ := hM.exists_bound_cD
      refine continuous_iff_continuousAt.2 fun w => ?_
      by_cases hw : w = 0
      · subst hw
        rw [ContinuousAt, show min ‖(0 : Fin r → ℝ)‖ 1 • cD (jdir 0) = 0 by simp]
        refine Tendsto.zero_smul_isBoundedUnder_le ?_ (isBoundedUnder_of ⟨C, fun w => hC w⟩)
        have : Tendsto (fun w : Fin r → ℝ => min ‖w‖ 1) (𝓝 0) (𝓝 (min ‖(0 : Fin r → ℝ)‖ 1)) :=
          (continuous_norm.min continuous_const).continuousAt
        simpa using this
      · exact (continuous_norm.min continuous_const).continuousAt.smul
          (hM.continuousAt_cD_jdir hw)
    refine (hw.comp (continuous_fst.comp continuous_snd)).congr fun m => ?_
    simp [jt]
  exact h1.add h2

/-- **Near `‖w‖ = 1`, `χ` depends only on `w`**: if the `ℝʳ`-coordinates tend to `w₀` with
`‖w₀‖ ≥ 1`, the images tend to `cD (−w₀ / ‖w₀‖)`. -/
theorem tendsto_joinModel {α : Type*} {l : Filter α} {Y : α → JM u r c} {w₀ : Fin r → ℝ}
    (hw₀ : 1 ≤ ‖w₀‖) (hY : Tendsto (fun x => (Y x).2.1) l (𝓝 w₀)) :
    Tendsto (fun x => joinModel cB cD (Y x)) l (𝓝 (cD (jdir w₀))) := by
  have hw0 : w₀ ≠ 0 := fun h => by rw [h, norm_zero] at hw₀; linarith
  obtain ⟨C₁, hC₁⟩ := hM.exists_bound_cD
  obtain ⟨C₂, hC₂⟩ := hM.exists_bound_cB
  have heq : ∀ m : JM u r c, joinModel cB cD m =
      cD (jdir m.2.1) + jt m • (cB (jclamp (jp m)) - cD (jdir m.2.1)) := fun m => by
    simp only [joinModel, smul_sub, sub_smul, one_smul]; abel
  simp only [heq]
  rw [← add_zero (cD (jdir w₀))]
  refine Tendsto.add ((hM.continuousAt_cD_jdir hw0).tendsto.comp hY) ?_
  refine Tendsto.zero_smul_isBoundedUnder_le ?_ (isBoundedUnder_of ⟨C₂ + C₁, fun x => ?_⟩)
  · have h1 : Tendsto (fun x => jt (Y x)) l (𝓝 (1 - min ‖w₀‖ 1)) :=
      ((continuous_const.sub (continuous_norm.min continuous_const)).continuousAt.tendsto).comp hY
    rwa [min_eq_right hw₀, sub_self] at h1
  · exact (norm_sub_le _ _).trans (add_le_add (hC₂ _) (hC₁ _))

omit hM in
theorem joinModel_of_one_le {m : JM u r c} (hm : 1 ≤ ‖m.2.1‖) :
    joinModel cB cD m = cD (jdir m.2.1) := by
  simp [joinModel, (jt_eq_zero_iff m).2 hm]

omit hM in
theorem joinModel_of_norm_le (m : JM u r c) (hm : ‖m.2.1‖ ≤ 1) :
    joinModel cB cD m = ‖m.2.1‖ • cD (jdir m.2.1) + (1 - ‖m.2.1‖) • cB (jclamp (jp m)) := by
  simp [joinModel, jt, min_eq_left hm]

/-! ### The inverse on `Δ * B ∖ Δ` and the `ℝʳ`-coordinate -/

omit hM in
/-- The inverse of `χ` on `Δ * B ∖ Δ`. -/
def jinv (cB : (Fin u → ℝ) × (Fin c → ℝ) → E) (cD : (Fin r → ℝ) → E) (y : E) : JM u r c :=
  invFunOn (joinModel cB cD) (M0 u r c) y

omit hM in
/-- The `ℝʳ`-coordinate of a point of `Δ * B` (any preimage in the cube). -/
def jw (cB : (Fin u → ℝ) × (Fin c → ℝ) → E) (cD : (Fin r → ℝ) → E) (y : E) : Fin r → ℝ :=
  (invFunOn (joinModel cB cD) (closedBall (0 : JM u r c) 1) y).2.1

theorem jinv_spec {y : E} (hy : y ∈ joinSet Δ B \ Δ) :
    jinv (u := u) (c := c) cB cD y ∈ M0 u r c ∧ joinModel cB cD (jinv cB cD y) = y := by
  rw [← hM.image_joinModel_M0 (u := u) (c := c)] at hy
  exact invFunOn_image_spec hy

theorem jinv_joinModel {m : JM u r c} (hm : m ∈ M0 u r c) :
    jinv cB cD (joinModel cB cD m) = m :=
  invFunOn_apply_of_injOn hM.injOn_joinModel hm

/-- **The inverse of `χ` is continuous on `Δ * B ∖ Δ`.** -/
theorem continuousOn_jinv :
    ContinuousOn (jinv (u := u) (c := c) cB cD) (joinSet Δ B \ Δ) := by
  rw [← hM.image_joinModel_M0 (u := u) (c := c)]
  refine continuousOn_invFunOn_image (isCompact_closedBall _ _) M0_subset
    hM.continuous_joinModel.continuousOn hM.injOn_joinModel fun m hm m₀ hm₀ he => ?_
  refine ⟨mem_closedBall_zero_iff.1 hm, not_le.1 fun h => ?_⟩
  have := (hM.joinModel_mem_left_iff m).2 h
  rw [he] at this
  exact hm₀.2.not_ge ((hM.joinModel_mem_left_iff m₀).1 this)

theorem jw_joinModel {m : JM u r c} (hm : m ∈ closedBall 0 1) :
    jw cB cD (joinModel cB cD m) = m.2.1 := by
  have h1 := invFunOn_pos (f := joinModel cB cD) (s := closedBall (0 : JM u r c) 1)
    (b := joinModel cB cD m) ⟨m, hm, rfl⟩
  exact hM.w_eq_of_joinModel_eq h1.1 hm h1.2

/-- **The `ℝʳ`-coordinate is continuous on `Δ * B`.** -/
theorem continuousOn_jw : ContinuousOn (jw (u := u) (c := c) cB cD) (joinSet Δ B) := by
  rw [← hM.image_joinModel (u := u) (c := c)]
  refine continuousOn_of_comp_image (isCompact_closedBall _ _) hM.continuous_joinModel.continuousOn
    ?_
  exact (continuous_fst.comp continuous_snd).continuousOn.congr fun m hm =>
    hM.jw_joinModel hm

theorem jw_jinv {y : E} (hy : y ∈ joinSet Δ B \ Δ) :
    jw cB cD y = (jinv (u := u) (c := c) cB cD y).2.1 := by
  obtain ⟨h1, h2⟩ := hM.jinv_spec (u := u) (c := c) hy
  conv_lhs => rw [← h2]
  exact hM.jw_joinModel (M0_subset h1)

end IsJoinModel

end Model

end TopComb.HW
