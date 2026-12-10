module

public import AdmissiblePrescribable.PLTop.Surgery.SSetup
public import AdmissiblePrescribable.PLTop.Surgery.Par.S5Avoid
public import AdmissiblePrescribable.PLTop.Surgery.Par.S5Cone

@[expose] public section

/-!
# Avoidance and clause 5 against `Setup` (C1♭)

`body_off_G`, `sat_meet`, `clause5` for `S : Setup`, given the avoidance hypotheses
`S.S5Extra Lo Ly δ` (`Data.Avoid`, `Par/S5Avoid.lean`) and, for clause 5, the covering property of
`δ` (`S6Hyp.hcover`, `Par/S6Delta.lean`) and the continuity of `F'` on `b_F`.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable.SBox

namespace Setup

variable {k nN q d p : ℕ} (S : Setup k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- The avoidance hypotheses `Data.Avoid`, for `S`. -/
abbrev S5Extra (Lo Ly δ : ℝ) : Prop := Data.Avoid S.D S.tlo S.thi S.G S.bG Lo Ly δ

/-- The shifted chart base. -/
def Ws (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : Fin q → ℝ :=
  S.W t m + ((S.D.z0 t m ρ + S.D.dep t) / S.D.lam) • S.v

theorem chartHyp : Data.ChartHyp S.D S.tlo S.thi S.G S.bG S.Ws where
  hGW := S.hGWs
  hWbG t ht m hm ρ hρ := S.hWsbG t ht m hm ρ hρ
  hcollar t ht m hm ρ hρ z hz hz1 v hv := S.hcollar t ht m hm ρ hρ z hz hz1 v hv.1 hv.2

variable {S} {Lo Ly δ : ℝ}

/-- **The body misses `G(b_G)`.** -/
theorem body_off_G (hA : S.S5Extra Lo Ly δ) {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∀ x ∈ S.body ρ', ∀ v ∈ S.bG, S.G v ≠ S.D.Q x.1 x.2.1 x.2.2 :=
  Data.body_off_G (D := S.D) S.hD hA S.chartHyp hρ'

/-- **On the saturated part, `Q` meets `G(b_G)` exactly on the crossing set.** -/
theorem sat_meet (hA : S.S5Extra Lo Ly δ) (ρ' : ℝ) (x : X3) (hx : x ∈ S.satM ρ') :
    (∃ v ∈ S.bG, S.G v = S.D.Q x.1 x.2.1 x.2.2) ↔ x.2.2 = 0 ∧ S.D.z0 x.1 x.2.1 0 = 0 :=
  Data.sat_meet S.hD hA S.chartHyp hx

/-- On the whole box, `Q` meets `G(b_G)` exactly on the crossing set. -/
theorem meet_iff (hA : S.S5Extra Lo Ly δ) {x : X3} (hx : x ∈ Data.box S.tlo S.thi) :
    (∃ v ∈ S.bG, S.G v = S.D.Q x.1 x.2.1 x.2.2) ↔ x.2.2 = 0 ∧ S.D.z0 x.1 x.2.1 0 = 0 :=
  Data.meet_iff S.hD hA S.chartHyp hx

theorem isCompact_bF : IsCompact S.bF := by
  have hc : ContinuousOn (fun u => S.h (S.F u)) (unitCube p) :=
    S.hhpl.continuousOn.comp S.hFpl.continuousOn (mapsTo_univ _ _)
  exact (isCompact_unitCube p).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (isCompact_unitCube p).isClosed isClosed_Iic)
    fun u hu => hu.1

/-- **Clause 5**, for a `δ` with the covering property `hcover` (`S6Hyp.hcover`). -/
theorem clause5 (hA : S.S5Extra Lo Ly δ) (hF' : ContinuousOn S.F' S.bF)
    (δ' : (Fin k → ℝ) → Fin d → ℝ)
    (hcover : ∀ w ∈ interior (unitCube k), ∃ x : X3, x.2.2 = 0 ∧ S.D.z0 x.1 x.2.1 0 = 0 ∧
      δ' w = S.D.GWs x.1 x.2.1 0 ∧ ∀ᶠ x' in 𝓝 x, x' ∈ Data.box S.tlo S.thi ∧
        (x'.2.2 = 0 → S.D.z0 x'.1 x'.2.1 0 = 0 → S.D.GWs x'.1 x'.2.1 0 ∈ δ' '' unitCube k)) :
    ∀ z ∈ δ' '' interior (unitCube k) \ S.F' '' selfIntPts S.F' S.bF,
      ∀ᶠ w in 𝓝 z, w ∈ S.F' '' S.bF ∩ S.G '' S.bG → w ∈ δ' '' unitCube k :=
  Data.clause5 S.hD hA S.chartHyp S.hΨΨinv S.hΨinvΨ S.hΨinvpl.continuousOn S.isCompact_bF
    (fun x hx => ⟨(S.hΨbox x hx).1, interior_subset (S.hΨbox x hx).1, (S.hΨbox x hx).2.le⟩)
    hF' (fun w hw => by
      obtain ⟨x, h0, hz0, hδ, hev⟩ := hcover w hw
      refine ⟨x, h0, hz0, by rw [hδ, S.hGWs]; rfl, ?_⟩
      filter_upwards [hev] with x' ⟨hb, h'⟩
      exact ⟨hb, fun h0' hz0' => by have := h' h0' hz0'; rwa [S.hGWs] at this⟩)

end Setup

end AdmissiblePrescribable.SBox

namespace AdmissiblePrescribable.SBox.Data

open Set

variable {k nN d q : ℕ} {D : Data k nN d} {tlo thi : ℝ}

theorem polygon_a_image (hD : Good D tlo thi) :
    polygon D.Na D.ba D.Pa '' Icc 0 1 = (fun t => D.α t 0) '' Icc D.μ (1 - D.μ) := by
  have h := hD.one_sub_two_mu_pos
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨D.μ + u * (1 - 2 * D.μ), ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
    have hmem : D.μ + u * (1 - 2 * D.μ) ∈ Icc D.μ (1 - D.μ) :=
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    simp only
    rw [← hD.hαt _ hmem, uP]
    congr 1; rw [add_sub_cancel_left, mul_div_assoc, div_self h.ne', mul_one]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨D.uP t, uP_mem hD ht, hD.hαt t ht⟩

theorem polygon_b_image (hD : Good D tlo thi) :
    polygon D.Nb D.bb D.Pb '' Icc 0 1 = (fun t => D.βh t 0) '' Icc D.μ (1 - D.μ) := by
  have h := hD.one_sub_two_mu_pos
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    have hmem : D.μ + u * (1 - 2 * D.μ) ∈ Icc D.μ (1 - D.μ) :=
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ⟨D.μ + u * (1 - 2 * D.μ), hmem, ?_⟩
    simp only
    rw [← hD.hβt _ hmem, uP]
    congr 1; rw [add_sub_cancel_left, mul_div_assoc, div_self h.ne', mul_one]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨D.uP t, uP_mem hD ht, hD.hβt t ht⟩

/-- **The apex step for `q = d − 2` (given apex).** `Λ` is the Whitney circle, `K = G(b_G)`.
Under H′ (as in `SurgeryCone`), if the `α`-curve lies in `A ⊆ Λ` with `A ∩ K = ∅` (e.g.
`A = λ_F(0, 1)`, `S5.lineF_not_mem_G`) and **the pushed curve lies in `A` or in the original cone
off the circle** (`βh t 0 = x + r • (c − x)`, `x ∈ Λ`, `r ∈ (0, 1]`), then `coneSet` is at positive
distance from `K`. -/
theorem exists_cone_dist (hD : Good D tlo thi) {Λ A K : Set (Fin d → ℝ)}
    (hH : ∀ x ∈ Λ, ∀ r ∈ Ioc (0 : ℝ) 1, x + r • (D.c - x) ∉ K) (hAΛ : A ⊆ Λ)
    (hAK : Disjoint A K) (hα : ∀ t ∈ Icc D.μ (1 - D.μ), D.α t 0 ∈ A)
    (hβ : ∀ t ∈ Icc D.μ (1 - D.μ), D.βh t 0 ∈ A ∨
      ∃ x ∈ Λ, ∃ r ∈ Ioc (0 : ℝ) 1, D.βh t 0 = x + r • (D.c - x))
    (hc : IsCompact ((fun t => D.α t 0) '' Icc D.μ (1 - D.μ) ∪
      (fun t => D.βh t 0) '' Icc D.μ (1 - D.μ)))
    (hK : IsCompact K) : ∃ δ > 0, ∀ y ∈ D.coneSet, ∀ v ∈ K, δ ≤ dist y v := by
  have hlm : ∀ x : Fin d → ℝ, ∀ t : ℝ,
      AffineMap.lineMap D.c x t = x + (1 - t) • (D.c - x) := fun x t => by
    rw [AffineMap.lineMap_apply_module']; module
  have hH' : ∀ x ∈ Λ, ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap D.c x t ∉ K := by
    intro x hx t ht
    rw [hlm]; exact hH x hx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [coneSet, polygon_a_image hD, polygon_b_image hD]
  refine S5.exists_pos_dist_coneOver D.c hH' hAΛ hAK ?_ hc hK
  rintro y (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact Or.inl (hα t ht)
  · rcases hβ t ht with h | ⟨x, hx, r, hr, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, hx, 1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      show D.βh t 0 = _
      rw [h, hlm, sub_sub_cancel]

end AdmissiblePrescribable.SBox.Data
