module

public import TopComb.PLTop.Whitney.CoreAvoid
public import TopComb.PLTop.Whitney.CoreEnds
public import TopComb.PLTop.Whitney.MidGeneric
public import TopComb.PLTop.Whitney.SweepMove

@[expose] public section

/-!
# The data of the injective Whitney move

`InjSetup d p' q` collects what the proof of the injective Whitney move
(`PLTop/Whitney/InjStatement.lean`) takes from the sheets before the core is built: the
sublevel domains `A = b_F`, `K = b_G` of the sheets `F`, `G`; the chart `χ` of the box of `F`
around the Whitney arc, with the arc `α t = F (χ (t, 0))`, its box frame `D t`, its planar ends
`X + P₀ (-t, w)`, `Y + P₁ (t - 1, w)` and the transversality of its secants (`exists_fbox_ends`,
`PLTop/Whitney/FBoxEnds.lean`); the slab `β x + Nf x z` along the Whitney arc of `G`, with its
planar ends `X + x g`, `Y + (1 - x) g_Y`, its margins and its avoidance of `G(K)`
(`exists_slab`, `PLTop/Whitney/Slab.lean`); the local sheets of `F(A)` at `X`, `Y`; and the
cone over the Whitney circle with its margin in `{h < 0}`. One constant `L` bounds all Lipschitz
constants and norms.

`InjParams S` adds the scale of the core: the width `x₁` of the planar ends of the slab and the
thickness `M` of the slab, with the smallness conditions the construction needs. The core
parameters are fractions of `M`: `κ = μ = M / 16` (depth), `t₂ = M / 8`, `t₃ = M / 4` (lift
region), core interval `[-M / 16, 1 + M / 16]`, slab parameter `s t = x₁ / 2 + (1 - x₁) t`.
-/

noncomputable section

open Set Metric Matrix

namespace TopComb

namespace InjMove

/-- The data of the injective Whitney move before the core is built. See the module docstring. -/
structure InjSetup (d p' q : ℕ) where
  hpq : p' + 1 + q = d
  hp' : 2 ≤ p'
  hq : 3 ≤ q
  F : (Fin (p' + 1) → ℝ) → Fin d → ℝ
  A : Set (Fin (p' + 1) → ℝ)
  G : (Fin q → ℝ) → Fin d → ℝ
  K : Set (Fin q → ℝ)
  h : (Fin d → ℝ) → ℝ
  X : Fin d → ℝ
  Y : Fin d → ℝ
  χ : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ
  D : ℝ → (Fin p' → ℝ) →L[ℝ] Fin d → ℝ
  T : ℝ
  T₀ : ℝ
  ε₁ : ℝ
  P₀ : Matrix (Fin d) (Fin (p' + 1)) ℝ
  P₁ : Matrix (Fin d) (Fin (p' + 1)) ℝ
  AG₀ : Matrix (Fin d) (Fin q) ℝ
  AG₁ : Matrix (Fin d) (Fin q) ℝ
  u₀ : Fin q → ℝ
  u₁ : Fin q → ℝ
  β : ℝ → Fin d → ℝ
  Nf : ℝ → Matrix (Fin d) (Fin (p' + 1)) ℝ
  L : ℝ
  xX : ℝ
  η : ℝ
  r : ℝ
  r₀ : ℝ
  ρS : ℝ
  CS : ℝ
  c : Fin d → ℝ
  Λ : Set (Fin d → ℝ)
  δh : ℝ
  hA : IsCompact A
  hFc : ContinuousOn F A
  hFi : InjOn F A
  hAh : ∀ u ∈ A, h (F u) ≤ 0
  hK : IsCompact K
  hGc : ContinuousOn G K
  hh : Continuous h
  hL : 0 ≤ L
  hFL : ∀ u ∈ A, ∀ u' ∈ A, ‖F u - F u'‖ ≤ L * dist u u'
  hFb : ∀ u ∈ A, ‖F u‖ ≤ L
  hGL : ∀ v ∈ K, ∀ v' ∈ K, ‖G v - G v'‖ ≤ L * dist v v'
  hGb : ∀ v ∈ K, ‖G v‖ ≤ L
  hFG : ∀ u ∈ A, ∀ v ∈ K, F u = G v → F u = X ∨ F u = Y
  hT₀ : 0 < T₀
  hT₀T : T₀ ≤ T
  hT₀4 : T₀ ≤ 1 / 4
  hε₁ : 0 < ε₁
  hχc : ContinuousOn χ (Icc (-T) (1 + T) ×ˢ closedBall 0 ε₁)
  hχi : InjOn χ (Icc (-T) (1 + T) ×ˢ closedBall 0 ε₁)
  hχA : ∀ t ∈ Icc (-T) (1 + T), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
    χ (t, w) ∈ A ∧ h (F (χ (t, w))) < 0
  hFD : ∀ t ∈ Icc (-T) (1 + T), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
    F (χ (t, w)) = F (χ (t, 0)) + D t w
  hEX : ∀ t ∈ Icc (-T₀) T₀, ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
    F (χ (t, w)) = X + P₀ *ᵥ Fin.cons (-t) w
  hEY : ∀ t ∈ Icc (1 - T₀) (1 + T₀), ∀ w ∈ closedBall (0 : Fin p' → ℝ) ε₁,
    F (χ (t, w)) = Y + P₁ *ᵥ Fin.cons (t - 1) w
  hr : 0 < r
  htr : ∀ t ∈ Icc (-T) (1 + T), ∀ t₁ t₂ : ℝ, |t₁ - t| < r → |t₂ - t| < r → t₁ ≠ t₂ →
    ∀ (v : ℝ) (w : Fin p' → ℝ), v • (F (χ (t₂, 0)) - F (χ (t₁, 0))) + D t w = 0 →
      v = 0 ∧ w = 0
  hαL : ∀ t ∈ Icc (-T) (1 + T), ∀ t' ∈ Icc (-T) (1 + T),
    ‖F (χ (t, 0)) - F (χ (t', 0))‖ ≤ L * |t - t'| ∧ ∀ w, ‖D t w - D t' w‖ ≤ L * |t - t'| * ‖w‖
  hDb : ∀ t ∈ Icc (-T) (1 + T), ∀ w, ‖D t w‖ ≤ L * ‖w‖
  hαPL : ∃ B : Finset ℝ, AffOff (fun t => F (χ (t, 0))) B (-T) (1 + T)
  hη : 0 < η
  hFX : ∀ w ∈ F '' A, dist w X < η → ∃ z, w = X + P₀ *ᵥ z
  hFY : ∀ w ∈ F '' A, dist w Y < η → ∃ z, w = Y + P₁ *ᵥ z
  hdet₀ : (blk hpq P₀ AG₀).det ≠ 0
  hdet₁ : (blk hpq P₁ AG₁).det ≠ 0
  hu₀ : u₀ ≠ 0
  hu₁ : u₁ ≠ 0
  hβc : ContinuousOn β (Icc 0 1)
  hβi : InjOn β (Icc 0 1)
  hβK : ∀ x ∈ Icc (0 : ℝ) 1, β x ∈ G '' K
  hβF : ∀ x ∈ Ioo (0 : ℝ) 1, β x ∉ F '' A
  hβPL : ∃ B : Finset ℝ, AffOff β B 0 1
  hxX : 0 < xX
  hβX : ∀ x ∈ Icc 0 xX, β x = X + x • (AG₀ *ᵥ u₀) ∧ Nf x = P₀
  hβY : ∀ x ∈ Icc (1 - xX) 1, β x = Y + (1 - x) • (AG₁ *ᵥ u₁) ∧ Nf x = P₁
  hNL : ∀ s s' z, ‖Nf s *ᵥ z - Nf s' *ᵥ z‖ ≤ L * |s - s'| * ‖z‖
  hNb : ∀ s z, ‖Nf s *ᵥ z‖ ≤ L * ‖z‖
  hr₀ : 0 < r₀
  hslab : ∀ x ∈ Icc (0 : ℝ) 1, ∀ z : Fin (p' + 1) → ℝ, z ≠ 0 → ‖z‖ ≤ r₀ →
    β x + Nf x *ᵥ z ∉ G '' K
  hρS : 0 < ρS
  hCS : 0 ≤ CS
  hsec : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| < ρS → ∃ g : Fin d → ℝ,
    β s' - β s = (s' - s) • g ∧
      ∀ (v : ℝ) (z : Fin (p' + 1) → ℝ), |v| + ‖z‖ ≤ CS * ‖v • g + Nf s' *ᵥ z‖
  hNPL : ∃ Bn : Finset ℝ, ∀ (z : Fin (p' + 1) → ℝ) (a' b' : ℝ),
    AffOff (fun s => Nf s *ᵥ z) Bn a' b'
  hδh : 0 < δh
  hZ : ∀ w, ∀ z ∈ coneOver c Λ, dist w z < δh → h w < 0
  hXΛ : X ∈ Λ
  hYΛ : Y ∈ Λ
  hαΛ : ∀ t ∈ Icc (-T) (1 + T), ∃ l ∈ Λ, dist (F (χ (t, 0))) l < δh / 8
  hβΛ : ∀ x ∈ Icc (0 : ℝ) 1, ∃ l ∈ Λ, dist (β x) l < δh / 8

variable {d p' q : ℕ}

/-- The first standard vector of `ℝ^p`. -/
abbrev e₀ (p' : ℕ) : Fin (p' + 1) → ℝ := Pi.single 0 1

theorem norm_e₀ (p' : ℕ) : ‖e₀ p'‖ = 1 := by
  rw [e₀, Pi.norm_single, norm_one]

namespace InjSetup

variable (S : InjSetup d p' q)

/-- The Whitney arc of `F`. -/
def α (t : ℝ) : Fin d → ℝ := S.F (S.χ (t, 0))

theorem cons_zero_zero : (Fin.cons 0 0 : Fin (p' + 1) → ℝ) = 0 := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem α_X {t : ℝ} (ht : t ∈ Icc (-S.T₀) S.T₀) : S.α t = S.X + (-t) • (S.P₀ *ᵥ e₀ p') := by
  rw [α, S.hEX t ht 0 (mem_closedBall_self S.hε₁.le), cons_eq_single_add, mulVec_add,
    mulVec_smul, cons_zero_zero, mulVec_zero, add_zero]

theorem α_Y {t : ℝ} (ht : t ∈ Icc (1 - S.T₀) (1 + S.T₀)) :
    S.α t = S.Y + (t - 1) • (S.P₁ *ᵥ e₀ p') := by
  rw [α, S.hEY t ht 0 (mem_closedBall_self S.hε₁.le), cons_eq_single_add, mulVec_add,
    mulVec_smul, cons_zero_zero, mulVec_zero, add_zero]

theorem α_inj : InjOn S.α (Icc (-S.T) (1 + S.T)) := fun t ht t' ht' he => by
  have h1 := S.hχA t ht 0 (mem_closedBall_self S.hε₁.le)
  have h2 := S.hχA t' ht' 0 (mem_closedBall_self S.hε₁.le)
  have := S.hχi ⟨ht, mem_closedBall_self S.hε₁.le⟩ ⟨ht', mem_closedBall_self S.hε₁.le⟩
    (S.hFi h1.1 h2.1 he)
  simpa using this

theorem α_mem {t : ℝ} (ht : t ∈ Icc (-S.T) (1 + S.T)) : S.α t ∈ S.F '' S.A :=
  ⟨_, (S.hχA t ht 0 (mem_closedBall_self S.hε₁.le)).1, rfl⟩

/-- A linear map is determined by its values on a ball. -/
theorem clm_eq_of_ball {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : E →L[ℝ] W} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ w ∈ closedBall (0 : E) ε, f w = g w) : f = g := by
  ext w
  by_cases hw : w = 0
  · rw [hw, map_zero, map_zero]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hm : (ε / ‖w‖) • w ∈ closedBall (0 : E) ε := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hn.ne']
  have := h _ hm
  rw [map_smul, map_smul] at this
  exact smul_right_injective W (by positivity : ε / ‖w‖ ≠ 0) this

theorem D_X {t : ℝ} (ht : t ∈ Icc (-S.T₀) S.T₀) : S.D t = tailFrame S.P₀ := by
  have htT : t ∈ Icc (-S.T) (1 + S.T) :=
    ⟨by linarith [ht.1, S.hT₀T], by linarith [ht.2, S.hT₀T, S.hT₀]⟩
  refine clm_eq_of_ball S.hε₁ fun w hw => ?_
  have h1 := S.hFD t htT w hw
  rw [S.hEX t ht w hw, S.hEX t ht 0 (mem_closedBall_self S.hε₁.le)] at h1
  rw [tailFrame_apply]
  have e : S.P₀ *ᵥ Fin.cons (-t) w = S.P₀ *ᵥ Fin.cons (-t) 0 + S.P₀ *ᵥ Fin.cons 0 w := by
    rw [← mulVec_add]; congr 1; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [e, ← add_assoc] at h1
  exact (add_left_cancel h1).symm

theorem D_Y {t : ℝ} (ht : t ∈ Icc (1 - S.T₀) (1 + S.T₀)) : S.D t = tailFrame S.P₁ := by
  have htT : t ∈ Icc (-S.T) (1 + S.T) :=
    ⟨by linarith [ht.1, S.hT₀T, S.hT₀4], by linarith [ht.2, S.hT₀T]⟩
  refine clm_eq_of_ball S.hε₁ fun w hw => ?_
  have h1 := S.hFD t htT w hw
  rw [S.hEY t ht w hw, S.hEY t ht 0 (mem_closedBall_self S.hε₁.le)] at h1
  rw [tailFrame_apply]
  have e : S.P₁ *ᵥ Fin.cons (t - 1) w =
      S.P₁ *ᵥ Fin.cons (t - 1) 0 + S.P₁ *ᵥ Fin.cons 0 w := by
    rw [← mulVec_add]; congr 1; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [e, ← add_assoc] at h1
  exact (add_left_cancel h1).symm

/-- The sheet of `F` in the plane of the slab near `X`: `g, n₀` and the tail of `P₀` are
independent. -/
theorem indep_X (a b : ℝ) (z : Fin p' → ℝ)
    (h0 : a • (S.AG₀ *ᵥ S.u₀) + b • (S.P₀ *ᵥ e₀ p') + tailFrame S.P₀ z = 0) :
    a = 0 ∧ b = 0 ∧ z = 0 := by
  have e : S.P₀ *ᵥ Fin.cons b z + S.AG₀ *ᵥ (a • S.u₀) = 0 := by
    rw [← planeL_cons_add_tail, mulVec_smul, ← h0]; abel
  obtain ⟨h1, h2⟩ := eq_zero_of_det_blk_ne_zero S.hpq S.hdet₀ e
  refine ⟨(smul_eq_zero.1 h2).resolve_right S.hu₀, by simpa using congrFun h1 0,
    funext fun j => by simpa using congrFun h1 j.succ⟩

theorem indep_Y (a b : ℝ) (z : Fin p' → ℝ)
    (h0 : a • (S.AG₁ *ᵥ S.u₁) + b • (S.P₁ *ᵥ e₀ p') + tailFrame S.P₁ z = 0) :
    a = 0 ∧ b = 0 ∧ z = 0 := by
  have e : S.P₁ *ᵥ Fin.cons b z + S.AG₁ *ᵥ (a • S.u₁) = 0 := by
    rw [← planeL_cons_add_tail, mulVec_smul, ← h0]; abel
  obtain ⟨h1, h2⟩ := eq_zero_of_det_blk_ne_zero S.hpq S.hdet₁ e
  refine ⟨(smul_eq_zero.1 h2).resolve_right S.hu₁, by simpa using congrFun h1 0,
    funext fun j => by simpa using congrFun h1 j.succ⟩

end InjSetup

/-- The scale of the core. See the module docstring. -/
structure InjParams {d p' q : ℕ} (S : InjSetup d p' q) where
  x₁ : ℝ
  M : ℝ
  δ : ℝ
  hx₁ : 0 < x₁
  hx₁X : x₁ ≤ S.xX
  hx₁4 : x₁ ≤ 1 / 4
  hx₁η : x₁ * (‖S.AG₀ *ᵥ S.u₀‖ + ‖S.AG₁ *ᵥ S.u₁‖) < S.η / 2
  hx₁h : x₁ * (‖S.AG₀ *ᵥ S.u₀‖ + ‖S.AG₁ *ᵥ S.u₁‖) < S.δh / 16
  hδ : 0 < δ
  hδβ : ∀ x ∈ Icc x₁ (1 - x₁), ∀ w ∈ S.F '' S.A, δ ≤ dist (S.β x) w
  hM : 0 < M
  hMx : M ≤ x₁
  hMT : M ≤ S.T₀
  hMr : M ≤ S.r₀
  hMinj : InjOn (fun k : ℝ × ℝ => S.β k.1 + k.2 • (S.Nf k.1 *ᵥ e₀ p')) (Icc 0 1 ×ˢ Icc (-M) M)
  hMη : M * (‖S.P₀ *ᵥ e₀ p'‖ + ‖S.P₁ *ᵥ e₀ p'‖) < S.η / 2
  hMδ : M * S.L < δ
  hMh : M * (S.L + 1) < S.δh / 16
  hMs : 3 * (S.CS + 1) * (M * (S.L + 1)) < 1 / 2

namespace InjParams

variable {S : InjSetup d p' q} (P : InjParams S)

def κ : ℝ := P.M / 16
def μ : ℝ := P.M / 16
def t₂ : ℝ := P.M / 8
def t₃ : ℝ := P.M / 4
def a₀ : ℝ := -(P.M / 16)
def b₀ : ℝ := 1 + P.M / 16
def s (t : ℝ) : ℝ := P.x₁ / 2 + (1 - P.x₁) * t
def βs (t : ℝ) : Fin d → ℝ := S.β (P.s t)
def nf (t : ℝ) : Fin d → ℝ := S.Nf (P.s t) *ᵥ e₀ p'

/-- The rails of the core for the segment parameter `π`. -/
def rails (π : (Fin d → ℝ) × (Fin d → ℝ)) : ℕ → ℝ → Fin d → ℝ :=
  coreRail S.α P.βs P.nf P.κ P.μ P.t₂ P.t₃ π.1 π.2

/-- The global planar coordinates of the rigid part. -/
def Θ : ℝ × ℝ → ℝ × ℝ := railW 3 (globRail P.s (depth P.κ P.μ) P.μ)

end InjParams

namespace InjParams

variable {S : InjSetup d p' q} (P : InjParams S)

/-! ### The numbers -/

theorem M_le_quarter : P.M ≤ 1 / 4 := P.hMx.trans P.hx₁4

theorem κ_pos : 0 < P.κ := by unfold κ; linarith [P.hM]
theorem μ_pos : 0 < P.μ := by unfold μ; linarith [P.hM]
theorem κμ_le : P.κ + P.μ ≤ P.t₂ := by unfold κ μ t₂; linarith
theorem t₂_lt : P.t₂ < P.t₃ := by unfold t₂ t₃; linarith [P.hM]
theorem t₂_pos : 0 < P.t₂ := by unfold t₂; linarith [P.hM]
theorem t₃_pos : 0 < P.t₃ := by unfold t₃; linarith [P.hM]
theorem t₃_lt : P.t₃ < 1 / 2 := by unfold t₃; linarith [P.M_le_quarter]
theorem t₃_le : P.t₃ ≤ 1 - P.t₃ := by linarith [P.t₃_lt]
theorem two_t₃_lt : 2 * P.t₃ < 1 - 2 * P.t₃ := by unfold t₃; linarith [P.M_le_quarter]
theorem a₀_neg : P.a₀ < 0 := by unfold a₀; linarith [P.hM]
theorem b₀_gt : 1 < P.b₀ := by unfold b₀; linarith [P.hM]
theorem a₀_ge : -S.T₀ ≤ P.a₀ := by unfold a₀; linarith [P.hMT, P.hM]
theorem b₀_le : P.b₀ ≤ 1 + S.T₀ := by unfold b₀; linarith [P.hMT, P.hM]
theorem a₀_geT : -S.T ≤ P.a₀ := P.a₀_ge.trans' (neg_le_neg S.hT₀T)
theorem b₀_leT : P.b₀ ≤ 1 + S.T := P.b₀_le.trans (by linarith [S.hT₀T])
theorem two_t₃_le : 2 * P.t₃ ≤ S.T₀ := by unfold t₃; linarith [P.hMT, P.hM]
theorem max_ab : max (-P.a₀) (P.b₀ - 1) = P.M / 16 := by
  unfold a₀ b₀; rw [neg_neg, add_sub_cancel_left, max_self]
theorem core_M : 2 * max (-P.a₀) (P.b₀ - 1) + P.t₃ + P.κ + 3 * P.μ ≤ P.M := by
  rw [max_ab]; unfold t₃ κ μ; linarith [P.hM]
theorem Icc_core_T : Icc P.a₀ P.b₀ ⊆ Icc (-S.T) (1 + S.T) :=
  Icc_subset_Icc P.a₀_geT P.b₀_leT

theorem s_sub (t t' : ℝ) : P.s t - P.s t' = (1 - P.x₁) * (t - t') := by unfold s; ring
theorem abs_s_sub_le (t t' : ℝ) : |P.s t - P.s t'| ≤ |t - t'| := by
  rw [s_sub, abs_mul, abs_of_pos (by linarith [P.hx₁4])]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [P.hx₁])
theorem s_mono : StrictMonoOn P.s (Icc P.a₀ P.b₀) := fun t _ t' _ h => by
  have := P.s_sub t' t; nlinarith [P.hx₁4]
theorem s_one_sub (t : ℝ) : P.s (1 - t) = 1 - P.s t := by unfold s; ring
theorem s_pos {t : ℝ} (ht : P.a₀ ≤ t) : 0 < P.s t := by
  unfold s; unfold a₀ at ht; nlinarith [P.hMx, P.hx₁4, P.hM]
theorem s_lt {t : ℝ} (ht : t ≤ P.b₀) : P.s t < 1 := by
  have := P.s_pos (t := 1 - t) (by unfold a₀; unfold b₀ at ht; linarith)
  rw [s_one_sub] at this; linarith
theorem s_mem {t : ℝ} (ht : t ∈ Icc P.a₀ P.b₀) : 0 < P.s t ∧ P.s t < 1 :=
  ⟨P.s_pos ht.1, P.s_lt ht.2⟩
theorem s_le_x₁ {t : ℝ} (ht : t ≤ 2 * P.t₃) : P.s t ≤ P.x₁ := by
  unfold s; unfold t₃ at ht
  rcases le_total t 0 with h | h
  · nlinarith [P.hx₁4, P.hx₁]
  · nlinarith [P.hMx, P.hx₁4]
theorem s_ge {t : ℝ} (ht : 1 - 2 * P.t₃ ≤ t) : 1 - P.x₁ ≤ P.s t := by
  have := P.s_le_x₁ (t := 1 - t) (by linarith)
  rw [s_one_sub] at this; linarith

/-- The planar end of the slab near `X`, in the notation of the rigid core. -/
theorem βX {x : ℝ} (hx : x ∈ Icc 0 P.x₁) :
    S.β x = S.X + x • (S.AG₀ *ᵥ S.u₀) ∧ S.Nf x *ᵥ e₀ p' = S.P₀ *ᵥ e₀ p' := by
  obtain ⟨h1, h2⟩ := S.hβX x ⟨hx.1, hx.2.trans P.hx₁X⟩
  exact ⟨h1, by rw [h2]⟩

theorem βY {x : ℝ} (hx : x ∈ Icc (1 - P.x₁) 1) :
    S.β x = S.Y + (1 - x) • (S.AG₁ *ᵥ S.u₁) ∧ S.Nf x *ᵥ e₀ p' = S.P₁ *ᵥ e₀ p' := by
  obtain ⟨h1, h2⟩ := S.hβY x ⟨by linarith [hx.1, P.hx₁X], hx.2⟩
  exact ⟨h1, by rw [h2]⟩

theorem αX {t : ℝ} (ht : t ∈ Icc P.a₀ (2 * P.t₃)) :
    S.α t = S.X + (-t) • (S.P₀ *ᵥ e₀ p') :=
  S.α_X ⟨P.a₀_ge.trans ht.1, ht.2.trans P.two_t₃_le⟩

theorem αY {t : ℝ} (ht : t ∈ Icc (1 - 2 * P.t₃) P.b₀) :
    S.α t = S.Y + (t - 1) • (S.P₁ *ᵥ e₀ p') :=
  S.α_Y ⟨by linarith [ht.1, P.two_t₃_le], ht.2.trans P.b₀_le⟩

theorem nfX {t : ℝ} (ht : t ∈ Icc P.a₀ (2 * P.t₃)) : P.nf t = S.P₀ *ᵥ e₀ p' :=
  (P.βX ⟨(P.s_pos ht.1).le, P.s_le_x₁ ht.2⟩).2

theorem nfY {t : ℝ} (ht : t ∈ Icc (1 - 2 * P.t₃) P.b₀) : P.nf t = S.P₁ *ᵥ e₀ p' :=
  (P.βY ⟨P.s_ge ht.1, (P.s_lt ht.2).le⟩).2

end InjParams

end InjMove

end TopComb
