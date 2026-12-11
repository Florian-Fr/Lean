module

public import TopComb.MW.LinearFrame.Bridge.NewSheet

@[expose] public section

/-!
# Verticality of the new sheet over `ψ(W)` (the surgery-step bridge)

(A3) of `TopComb.MW.LinearFrame.Model` and the push lemma. With `Θ = Θ_Q × ψ` on the slab (Θ3) and
the up region away from `Cube × ψ(U₁)` (Θ4), the new sheet `σᵢ* = Θ(P* ∩ V₀′) ∪ (σᵢ ∖ Θ(V₀′))` is
exactly vertical over `ψ(W)`, `W = {|s| < ⅛, |a| < ½}`, because the slices of `P*` for `(s, a) ∈ W`
do not depend on `(s, a)` (`Model.mem_Pstar_iff`).

* `TopComb.MW.LinearFrame.psi_injective`: `ψ` is injective (from the injectivity of `Θ` on the slab).
* `TopComb.MW.LinearFrame.vert_newSheet`: `(p, t) ∈ σᵢ* ↔ (p, t′) ∈ σᵢ*` for `t, t′ ∈ ψ(W)`.
-/

noncomputable section

open Set Metric Module

namespace TopComb.MW.LinearFrame

open Model

variable {d ni nr k : ℕ} (D : SurgeryData d ni nr k)

/-- The slab point with `σ`-part `q` and vertical part `u`. -/
def slabPt (q : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ)) (u : ℝ × (Fin D.ca → ℝ)) :
    D.ModelPt := (u.1, q.1, q.2.1, u.2, q.2.2)

/-- The open vertical window `W = {|s| < ⅛, |a| < ½}`. -/
def Wwin (ca : ℕ) : Set (ℝ × (Fin ca → ℝ)) := {u | |u.1| < 1 / 8 ∧ ‖u.2‖ < 1 / 2}

variable {D}

theorem slabPt_mem {q : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ)}
    {u : ℝ × (Fin D.ca → ℝ)} (hq : ‖q.1‖ ≤ 2 ∧ ‖q.2.1‖ ≤ 2 ∧ ‖q.2.2‖ ≤ 1) (hu1 : |u.1| ≤ 1 / 2)
    (hu2 : ‖u.2‖ ≤ 2) : slabPt D q u ∈ modelSlab k D.q' D.ca D.β := by
  have := abs_le.1 hu1
  exact ⟨⟨by simp only [slabPt, Pt.s]; linarith, by simp only [slabPt, Pt.s]; linarith, hq.1,
    hq.2.1, hu2, hq.2.2⟩, by simp only [slabPt, mem_ofPred_eq, Pt.s]; linarith⟩

theorem qPart_slabPt (q : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ))
    (u : ℝ × (Fin D.ca → ℝ)) : SurgeryData.qPart (slabPt D q u) = q := rfl

theorem uPart_slabPt (q : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ))
    (u : ℝ × (Fin D.ca → ℝ)) : SurgeryData.uPart (slabPt D q u) = u := rfl

theorem slabPt_qPart_uPart (z : D.ModelPt) :
    slabPt D (SurgeryData.qPart z) (SurgeryData.uPart z) = z := rfl

variable {Θ : D.ModelPt → (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
  {ΘQ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) → Fin nr → ℝ}
  {ψ : ℝ × (Fin D.ca → ℝ) →ₗ[ℝ] Fin (d - nr) → ℝ}

/-- **`ψ` is injective**: otherwise two slab points with the same `σ`-part would have the same
image under `Θ`. -/
theorem psi_injective (hΘi : InjOn Θ (modelBox k D.q' D.ca D.β))
    (hΘ3 : ∀ z ∈ modelSlab k D.q' D.ca D.β, ΘQ (SurgeryData.qPart z) ∈ Cube nr ∧
      ψ (SurgeryData.uPart z) ∈ D.U ∧ Θ z = (ΘQ (SurgeryData.qPart z), ψ (SurgeryData.uPart z))) :
    Function.Injective ψ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  set ε : ℝ := 1 / (4 * (‖v‖ + 1))
  have hε : 0 < ε := by positivity
  have hεv : ε * ‖v‖ ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg v]
  have hq : ‖(0 : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ)).1‖ ≤ 2 ∧
      ‖(0 : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ)).2.1‖ ≤ 2 ∧
      ‖(0 : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ)).2.2‖ ≤ 1 := by simp
  have h1 : |(ε • v).1| ≤ 1 / 2 := by
    have := norm_fst_le (ε • v)
    rw [norm_smul, Real.norm_of_nonneg hε.le] at this
    rw [← Real.norm_eq_abs]; linarith
  have h2 : ‖(ε • v).2‖ ≤ 2 := by
    have := norm_snd_le (ε • v)
    rw [norm_smul, Real.norm_of_nonneg hε.le] at this
    linarith
  have hz := slabPt_mem (D := D) hq h1 h2
  have hz0 := slabPt_mem (D := D) (u := 0) hq (by simp) (by simp)
  have e1 := (hΘ3 _ hz).2.2
  have e0 := (hΘ3 _ hz0).2.2
  rw [qPart_slabPt, uPart_slabPt, map_smul, hv, smul_zero] at e1
  rw [qPart_slabPt, uPart_slabPt, map_zero] at e0
  have := hΘi hz.1 hz0.1 (e1.trans e0.symm)
  have hu : ε • v = 0 := congrArg SurgeryData.uPart this
  exact (smul_eq_zero.1 hu).resolve_left hε.ne'

theorem Wwin_subset_U1 (ca : ℕ) : Wwin ca ⊆ U1 ca := fun _ hu => ⟨hu.1.le, hu.2.le⟩

/-- Membership in `P*` does not depend on the vertical part in the window. -/
theorem slabPt_mem_Pstar_iff {q : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ)}
    {w w' : ℝ × (Fin D.ca → ℝ)} (hw : w ∈ Wwin D.ca) (hw' : w' ∈ Wwin D.ca) :
    slabPt D q w ∈ Pstar k D.q' D.ca D.β (-1 / 4) ↔
      slabPt D q w' ∈ Pstar k D.q' D.ca D.β (-1 / 4) := by
  have key : ∀ u ∈ Wwin D.ca, slabPt D q u ∈ Pstar k D.q' D.ca D.β (-1 / 4) ↔
      q.2.2 = 0 ∧ ((‖q.1‖ = 1 ∧ 1 ≤ ‖q.2.1‖) ∨ (‖q.1‖ ≤ 1 ∧ ‖q.2.1‖ = 1)) := fun u hu => by
    have h1 := abs_lt.1 hu.1
    exact mem_Pstar_iff (by norm_num) (by simp only [slabPt, Pt.s]; linarith)
      (by simp only [slabPt, Pt.s]; linarith) (by simp only [slabPt, Pt.a]; linarith [hu.2])
  rw [key w hw, key w' hw']

/-- `ψ(W) ⊆ U`. -/
theorem psi_Wwin_subset
    (hΘ3 : ∀ z ∈ modelSlab k D.q' D.ca D.β, ΘQ (SurgeryData.qPart z) ∈ Cube nr ∧
      ψ (SurgeryData.uPart z) ∈ D.U ∧ Θ z = (ΘQ (SurgeryData.qPart z), ψ (SurgeryData.uPart z)))
    {w : ℝ × (Fin D.ca → ℝ)} (hw : w ∈ Wwin D.ca) : ψ w ∈ D.U := by
  have hz := slabPt_mem (D := D) (q := 0) (u := w) (by simp)
    (by rw [abs_le]; constructor <;> linarith [(abs_lt.1 hw.1).1, (abs_lt.1 hw.1).2])
    (by linarith [hw.2])
  have := (hΘ3 _ hz).2.1
  rwa [uPart_slabPt] at this

section Vert

variable (hΘi : InjOn Θ (modelBox k D.q' D.ca D.β))
  (hΘ3 : ∀ z ∈ modelSlab k D.q' D.ca D.β, ΘQ (SurgeryData.qPart z) ∈ Cube nr ∧
      ψ (SurgeryData.uPart z) ∈ D.U ∧ Θ z = (ΘQ (SurgeryData.qPart z), ψ (SurgeryData.uPart z)))
  (hΘ4 : Disjoint (Θ '' (modelBox k D.q' D.ca D.β ∩ {z | 1 / 2 ≤ z.s}))
      (Cube nr ×ˢ (ψ '' U1 D.ca)))
include hΘi hΘ3 hΘ4

/-- **Slab capture**: a model point mapping over `Cube × ψ(W)` lies in the slab, with vertical
part read off by `ψ`. -/
theorem slab_capture {z : D.ModelPt} (hz : z ∈ modelBox k D.q' D.ca D.β) {p : Fin nr → ℝ}
    (hp : p ∈ Cube nr) {w : ℝ × (Fin D.ca → ℝ)} (hw : w ∈ Wwin D.ca) (hzp : Θ z = (p, ψ w)) :
    z ∈ modelSlab k D.q' D.ca D.β ∧ SurgeryData.uPart z = w ∧
      ΘQ (SurgeryData.qPart z) = p := by
  have hslab : z ∈ modelSlab k D.q' D.ca D.β := by
    refine ⟨hz, ?_⟩
    by_contra hs
    have hs' : 1 / 2 ≤ z.s := le_of_lt (not_le.1 hs)
    refine Set.disjoint_left.1 hΘ4 ⟨z, ⟨hz, hs'⟩, rfl⟩ ?_
    rw [hzp]
    exact ⟨hp, w, Wwin_subset_U1 _ hw, rfl⟩
  have e := (hΘ3 z hslab).2.2
  rw [hzp] at e
  exact ⟨hslab, psi_injective hΘi hΘ3 (congrArg Prod.snd e).symm, (congrArg Prod.fst e).symm⟩

/-- **Verticality of the new sheet's image over `ψ(W)`.** -/
theorem vert_transfer {p : Fin nr → ℝ} (hp : p ∈ Cube nr) {w₁ w₂ : ℝ × (Fin D.ca → ℝ)}
    (hw₁ : w₁ ∈ Wwin D.ca) (hw₂ : w₂ ∈ Wwin D.ca)
    (h : (p, ψ w₁) ∈ Θ '' (Pstar k D.q' D.ca D.β (-1 / 4) ∩ modelBox k D.q' D.ca D.β) ∪
      (D.fi '' Cube ni \ Θ '' modelBox k D.q' D.ca D.β)) :
    (p, ψ w₂) ∈ Θ '' (Pstar k D.q' D.ca D.β (-1 / 4) ∩ modelBox k D.q' D.ca D.β) ∪
      (D.fi '' Cube ni \ Θ '' modelBox k D.q' D.ca D.β) := by
  -- the shifted slab point
  have shift : ∀ z ∈ modelSlab k D.q' D.ca D.β, ∀ w ∈ Wwin D.ca,
      slabPt D (SurgeryData.qPart z) w ∈ modelSlab k D.q' D.ca D.β := fun z hz w hw => by
    obtain ⟨⟨-, -, h3, h4, -, h6⟩, -⟩ := hz
    exact slabPt_mem ⟨h3, h4, h6⟩ (by rw [abs_le]; constructor <;>
      linarith [(abs_lt.1 hw.1).1, (abs_lt.1 hw.1).2]) (by linarith [hw.2])
  rcases h with ⟨z, ⟨hzP, hzV⟩, hzp⟩ | ⟨hσ, hnot⟩
  · obtain ⟨hslab, hu, hq⟩ := slab_capture hΘi hΘ3 hΘ4 hzV hp hw₁ hzp
    left
    have hs' := shift z hslab w₂ hw₂
    refine ⟨slabPt D (SurgeryData.qPart z) w₂, ⟨?_, hs'.1⟩, ?_⟩
    · rw [← slabPt_mem_Pstar_iff hw₁ hw₂, ← hu, slabPt_qPart_uPart]; exact hzP
    · rw [(hΘ3 _ hs').2.2, qPart_slabPt, uPart_slabPt, hq]
  · right
    refine ⟨?_, ?_⟩
    · have h1 := (D.vert p hp _ (psi_Wwin_subset hΘ3 hw₁)).1 hσ
      exact (D.vert p hp _ (psi_Wwin_subset hΘ3 hw₂)).2 h1
    · rintro ⟨z, hzV, hzp⟩
      obtain ⟨hslab, -, hq⟩ := slab_capture hΘi hΘ3 hΘ4 hzV hp hw₂ hzp
      have hs' := shift z hslab w₁ hw₁
      refine hnot ⟨_, hs'.1, ?_⟩
      rw [(hΘ3 _ hs').2.2, qPart_slabPt, uPart_slabPt, hq]

end Vert

end TopComb.MW.LinearFrame
