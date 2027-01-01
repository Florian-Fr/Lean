module

public import TopComb.SpacesWithCenters.PathComparison
public import TopComb.SpacesWithCenters.Hausmann
import Mathlib.Tactic.Linarith

/-!
# Reconstruction of subsets of Euclidean space

Let `X` be a compact subset of a real normed space `E`, for instance of `ℝ^N`, whose length metric
`d_X^L` is finite, and regard `X` as the metric space `(X, d_X^L)` (`LengthSubspace X h`). Statement
numbers refer to R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces
with centers*, arXiv:2612.46767.

* `HasCenters.nonempty_homotopyEquiv_epsPathSpace` (Theorem 7.1): let `X` have `λ`-centers below
  `D₀`, let `S ⊆ E` have Hausdorff distance less than `ξ ε / 2` from `X`, and put
  `ν = ν^{ε'}_{β+ξε}(X)` with `ε' = (1 + ξ) ε / 2`. If
  `λ (β + ξ ε + ν) ≤ (1 - ξ) (β - ξ ε)` and `β + ξ ε + ν < D₀`, then `d_S^ε` is finite and
  `ℛ_β^ε(S) ≃ X`. `IsEuclideanModel` is this conclusion.
* `HasCenters.isEuclideanModel_half`, `HasCenters.isEuclideanModel_threeQuarters` (Corollary 7.2).
* `HasCenters.isEuclideanModel_and_nonempty_homotopyEquiv` and its two special cases
  `HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_half`,
  `HasCenters.nonempty_homotopyEquiv_of_hausdorffEDist_lt_threeQuarters` (Corollary 7.3).
* `HasCenters.isEuclideanModel_threeQuarters_of_le` (the constants of Examples 8.10 and 8.11).

For compact `X` the space `(X, d_X^L)` is complete, so the condition `ℛ_{t₀}(X) ≃ X` of the paper
holds by Theorem 5.5 and is not a hypothesis. The Hausdorff distance is the extended one of
Mathlib; for nonempty compact sets it is the usual one. The set `S` need not be compact.
-/

@[expose] public section

noncomputable section

open Set Metric AbstractSimplicialComplex TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.SpacesWithCenters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X S : Set E}
  {h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞} {lam D₀ ξ ε β : ℝ}

/-- The conclusion of Theorem 7.1 of arXiv:2612.46767: the `ε`-path metric of `S` is finite, and
the realization of the Vietoris–Rips complex `ℛ_β^ε(S)` of `(S, d_S^ε)` is homotopy equivalent to
`(X, d_X^L)`. -/
def IsEuclideanModel (X : Set E) (h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞) (S : Set E) (ε : ℝ)
    {β : ℝ} (hβ : 0 < β) : Prop :=
  ∃ hS : ∀ s t : S, epsPathEDist ε s t ≠ ∞, Nonempty (ContinuousMap.HomotopyEquiv
    (Realization (ripsComplex (EpsPathSpace ε S hS) hβ)) (LengthSubspace X h))

/-- The correspondence `{(x, s) ∈ X × S : ‖x - s‖ < r}` of Theorem 7.1 of arXiv:2612.46767. -/
def nearCorrespondence (h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞)
    (hS : ∀ s t : S, epsPathEDist ε s t ≠ ∞) (r : ℝ) :
    Set (LengthSubspace X h × EpsPathSpace ε S hS) :=
  {p | dist (LengthSubspace.of.symm p.1 : E) ((EpsPathSpace.of.symm p.2 : S) : E) < r}

omit [NormedSpace ℝ E] in
/-- If the Hausdorff distance of `S` and `X` is less than `r`, then `{(x, s) : ‖x - s‖ < r}` is a
correspondence. -/
theorem isCorrespondence_nearCorrespondence (hS : ∀ s t : S, epsPathEDist ε s t ≠ ∞) {r : ℝ}
    (hSX : hausdorffEDist S X < ENNReal.ofReal r) :
    IsCorrespondence (nearCorrespondence h hS r) := by
  have hr : 0 < r := ENNReal.ofReal_pos.1 (bot_le.trans_lt hSX)
  constructor
  · intro x
    obtain ⟨s, hs, hd⟩ := exists_edist_lt_of_hausdorffEDist_lt (LengthSubspace.of.symm x).2
      (hausdorffEDist_comm.trans_lt hSX)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hd
    exact ⟨EpsPathSpace.of ⟨s, hs⟩, hd⟩
  · intro s
    obtain ⟨x, hx, hd⟩ := exists_edist_lt_of_hausdorffEDist_lt (EpsPathSpace.of.symm s).2 hSX
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr, dist_comm] at hd
    exact ⟨LengthSubspace.of ⟨x, hx⟩, hd⟩

omit [NormedSpace ℝ E] in
/-- By Proposition 3.5, `d_S^ε` is finite if `d_X^L` is and `S` is close to `X`. -/
theorem epsPathEDist_ne_top (h : ∀ x ∈ X, ∀ y ∈ X, lengthEDist X x y ≠ ∞) (hξ : 0 < ξ)
    (hξ' : ξ < 1) (hε : 0 < ε) (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2)) (s t : S) :
    epsPathEDist ε s t ≠ ∞ := by
  have key : ∀ s : S, ∃ x ∈ X, dist x (s : E) < ξ * ε / 2 := fun s => by
    obtain ⟨x, hx, hd⟩ := exists_edist_lt_of_hausdorffEDist_lt s.2 hSX
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_comm] at hd
    exact ⟨x, hx, hd⟩
  obtain ⟨x, hx, hxs⟩ := key s
  obtain ⟨y, hy, hyt⟩ := key t
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (h x hx y hy) ?_,
    ENNReal.ofReal_ne_top⟩) (epsPathEDist_le_lengthEDist hξ hξ' hε hSX hxs hyt).2.1
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 hξ')).ne'

namespace HasCenters

/-- The estimates in the proof of Theorem 7.1 of arXiv:2612.46767: Theorem 6.1 applies to
`(X, d_X^L)`, `(S, d_S^ε)` and the correspondence `{(x, s) : ‖x - s‖ < ξ ε / 2}` with
`a = (1 - ξ) (β - ξ ε)` and `b = β + ξ ε + ν`. -/
theorem dist_le_of_mem_nearCorrespondence (hξ : 0 < ξ) (hξ' : ξ < 1) (hε : 0 < ε) (hβ : 0 < β)
    (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2))
    (hS : ∀ s t : S, epsPathEDist ε s t ≠ ∞)
    (hν : largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X ≠ ∞) :
    ∀ p ∈ nearCorrespondence h hS (ξ * ε / 2), ∀ q ∈ nearCorrespondence h hS (ξ * ε / 2),
      (dist p.1 q.1 ≤ (1 - ξ) * (β - ξ * ε) → dist p.2 q.2 ≤ β) ∧
      (dist p.2 q.2 ≤ β → dist p.1 q.1 ≤
        β + ξ * ε + (largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X).toReal) := by
  rintro ⟨x, s⟩ hxs ⟨y, t⟩ hyt
  obtain ⟨x, rfl⟩ := LengthSubspace.of.surjective x
  obtain ⟨y, rfl⟩ := LengthSubspace.of.surjective y
  obtain ⟨s, rfl⟩ := EpsPathSpace.of.surjective s
  obtain ⟨t, rfl⟩ := EpsPathSpace.of.surjective t
  change dist (x : E) (s : E) < _ at hxs
  change dist (y : E) (t : E) < _ at hyt
  have hξ1 : 0 < 1 - ξ := sub_pos.2 hξ'
  have hξε : 0 < ξ * ε := mul_pos hξ hε
  have hd := h x x.2 y y.2
  simp only [LengthSubspace.dist_of, EpsPathSpace.dist_of]
  constructor
  · intro hle
    have h1 := (epsPathEDist_le_lengthEDist hξ hξ' hε hSX hxs hyt).2.1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hd
      (ENNReal.ofReal_pos.2 hξ1).ne', ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (ENNReal.div_ne_top hd (ENNReal.ofReal_pos.2 hξ1).ne')
      ENNReal.ofReal_ne_top, ENNReal.toReal_div, ENNReal.toReal_ofReal hξ1.le,
      ENNReal.toReal_ofReal hξε.le] at h2
    have h3 : (lengthEDist X (x : E) y).toReal / (1 - ξ) ≤ β - ξ * ε :=
      (div_le_iff₀' hξ1).2 hle
    linarith
  · intro hle
    have hle' : epsPathEDist ε s t ≤ ENNReal.ofReal β :=
      (ENNReal.le_ofReal_iff_toReal_le (hS s t) hβ.le).2 hle
    have h2α : 2 * (ξ * ε / 2) = ξ * ε := by ring
    have hε' : ε / 2 + ξ * ε / 2 = (1 + ξ) / 2 * ε := by ring
    have h1 := lengthEDist_le_epsPathEDist (X := X) (S := S) (α := ξ * ε / 2) (R := β + ξ * ε) hε
      (fun s hs => by
        obtain ⟨x, hx, hd⟩ := exists_edist_lt_of_hausdorffEDist_lt hs hSX
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hd
        exact ⟨x, hx, hd⟩) x.2 y.2 hxs hyt (by
          rw [h2α, ENNReal.ofReal_add hβ.le hξε.le]
          gcongr)
    rw [h2α, hε'] at h1
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨hS s t, ENNReal.ofReal_ne_top⟩, hν⟩) h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hS s t, ENNReal.ofReal_ne_top⟩) hν,
      ENNReal.toReal_add (hS s t) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hξε.le] at h3
    linarith

/-- **Theorem 7.1 of arXiv:2612.46767 (Euclidean reconstruction).** Let `X` be a compact subset of
`E` with finite length metric `d_X^L`, such that `(X, d_X^L)` has `λ`-centers below `D₀`. Let
`0 < ξ < 1`, `ε, β > 0`, and let `S ⊆ E` have Hausdorff distance less than `ξ ε / 2` from `X`. Let
`ν ≥ ν^{ε'}_{β+ξε}(X)` with `ε' = (1 + ξ) ε / 2`. If `λ (β + ξ ε + ν) ≤ (1 - ξ) (β - ξ ε)` and
`β + ξ ε + ν < D₀`, then `d_S^ε` is finite and `ℛ_β^ε(S) ≃ X`. -/
theorem isEuclideanModel (hX : IsCompact X) (hc : HasCenters (LengthSubspace X h) lam D₀)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hε : 0 < ε) (hβ : 0 < β)
    (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2)) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν : largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X ≤ ENNReal.ofReal ν)
    (hab : lam * (β + ξ * ε + ν) ≤ (1 - ξ) * (β - ξ * ε)) (hbD : β + ξ * ε + ν < D₀) :
    IsEuclideanModel X h S ε hβ := by
  obtain ⟨c⟩ := id hc
  have hξε : 0 < ξ * ε := mul_pos hξ hε
  have hb : 0 < β + ξ * ε + ν := by positivity
  have hS := epsPathEDist_ne_top h hξ hξ' hε hSX
  have : CompleteSpace (LengthSubspace X h) := LengthSubspace.completeSpace hX h
  have hνt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν
  have hest := dist_le_of_mem_nearCorrespondence (h := h) hξ hξ' hε hβ hSX hS hνt
  refine ⟨hS, hc.nonempty_homotopyEquiv_of_correspondence hc.hasRipsModelBelow
    (isCorrespondence_nearCorrespondence hS hSX) ((mul_pos c.lam_pos hb).trans_le hab) hb hβ hab hbD
    (fun p hp q hq => (hest p hp q hq).1) fun p hp q hq hpq => ?_⟩
  refine ((hest p hp q hq).2 hpq).trans (add_le_add_right ?_ _)
  exact (ENNReal.le_ofReal_iff_toReal_le hνt hν0).1 hν

/-- **Theorem 7.1 of arXiv:2612.46767 (Euclidean reconstruction)**, as printed: with
`ν = ν^{ε'}_{β+ξε}(X)`, `ε' = (1 + ξ) ε / 2`, `a = (1 - ξ) (β - ξ ε)` and `b = β + ξ ε + ν`, if
`λ b ≤ a` and `b < D₀`, then `d_S^ε` is finite and `ℛ_β^ε(S) ≃ X`. The inequality `b < D₀` contains
that `ν` is finite. -/
theorem nonempty_homotopyEquiv_epsPathSpace (hX : IsCompact X)
    (hc : HasCenters (LengthSubspace X h) lam D₀) (hξ : 0 < ξ) (hξ' : ξ < 1) (hε : 0 < ε)
    (hβ : 0 < β) (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2))
    (hab : ENNReal.ofReal lam * (ENNReal.ofReal (β + ξ * ε) +
        largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X) ≤
      ENNReal.ofReal ((1 - ξ) * (β - ξ * ε)))
    (hbD : ENNReal.ofReal (β + ξ * ε) + largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X <
      ENNReal.ofReal D₀) :
    ∃ hS : ∀ s t : S, epsPathEDist ε s t ≠ ∞, Nonempty (ContinuousMap.HomotopyEquiv
      (Realization (ripsComplex (EpsPathSpace ε S hS) hβ)) (LengthSubspace X h)) := by
  obtain ⟨c⟩ := id hc
  have hξε : 0 < ξ * ε := mul_pos hξ hε
  have hs : 0 < β + ξ * ε := by positivity
  have hνt : largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X ≠ ∞ :=
    ne_top_of_le_ne_top (hbD.trans_le le_top).ne le_add_self
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ≥0, largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X = ν :=
    ⟨_, (ENNReal.coe_toNNReal hνt).symm⟩
  rw [hν, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hs.le ν.coe_nonneg] at hbD
  rw [hν, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hs.le ν.coe_nonneg,
    ← ENNReal.ofReal_mul c.lam_nonneg] at hab
  have hpos : 0 < lam * (β + ξ * ε + ν) :=
    mul_pos c.lam_pos (add_pos_of_pos_of_nonneg hs ν.coe_nonneg)
  refine hc.isEuclideanModel hX hξ hξ' hε hβ hSX ν.coe_nonneg (hν.trans_le ?_) ?_ ?_
  · rw [ENNReal.ofReal_coe_nnreal]
  · exact (ENNReal.ofReal_le_ofReal_iff'.1 hab).resolve_right fun h0 => hpos.not_ge h0
  · exact (ENNReal.ofReal_lt_ofReal_iff c.pos).1 hbD

/-- The reduction in the proof of Corollary 7.2 of arXiv:2612.46767: for `ε ≤ β` the number `ν` of
Theorem 7.1 is at most `ν^ε_{2β}(X)`. -/
theorem isEuclideanModel_of_largestShortcut_le (hX : IsCompact X)
    (hc : HasCenters (LengthSubspace X h) lam D₀) (hξ : 0 < ξ) (hξ' : ξ < 1) (hε : 0 < ε)
    (hεβ : ε ≤ β) (hβ : 0 < β) (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2)) {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν : largestShortcut ε (2 * β) X ≤ ENNReal.ofReal ν)
    (hab : lam * (β + ξ * ε + ν) ≤ (1 - ξ) * (β - ξ * ε)) (hbD : β + ξ * ε + ν < D₀) :
    IsEuclideanModel X h S ε hβ :=
  hc.isEuclideanModel hX hξ hξ' hε hβ hSX hν0
    ((largestShortcut_mono (by nlinarith) (by nlinarith)).trans hν) hab hbD

/-- **Corollary 7.2 (i) of arXiv:2612.46767.** For `λ = 1/2`: if `ε ≤ β`, `ξ ≤ 1/10`,
`ν^ε_{2β}(X) ≤ β/2` and `β < 5/8 · D₀`, then `ℛ_β^ε(S) ≃ X`. -/
theorem isEuclideanModel_half (hX : IsCompact X) (hc : HasCenters (LengthSubspace X h) (1 / 2) D₀)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 10) (hε : 0 < ε) (hεβ : ε ≤ β) (hβ : 0 < β)
    (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2))
    (hν : largestShortcut ε (2 * β) X ≤ ENNReal.ofReal (β / 2)) (hβD : β < 5 / 8 * D₀) :
    IsEuclideanModel X h S ε hβ := by
  have h1 : ξ * ε ≤ 1 / 10 * β := mul_le_mul hξ' hεβ hε.le (by norm_num)
  have h2 : 9 / 10 * (9 / 10 * β) ≤ (1 - ξ) * (β - ξ * ε) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  exact hc.isEuclideanModel_of_largestShortcut_le hX hξ (by linarith) hε hεβ hβ hSX (by positivity)
    hν (by linarith) (by linarith)

/-- **Corollary 7.2 (ii) of arXiv:2612.46767.** For `λ = 3/4`: if `ε ≤ β`, `ξ ≤ 1/20`,
`ν^ε_{2β}(X) ≤ β/7` and `β ≤ 5/6 · D₀`, then `ℛ_β^ε(S) ≃ X`. -/
theorem isEuclideanModel_threeQuarters (hX : IsCompact X)
    (hc : HasCenters (LengthSubspace X h) (3 / 4) D₀) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 20) (hε : 0 < ε)
    (hεβ : ε ≤ β) (hβ : 0 < β) (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2))
    (hν : largestShortcut ε (2 * β) X ≤ ENNReal.ofReal (β / 7)) (hβD : β ≤ 5 / 6 * D₀) :
    IsEuclideanModel X h S ε hβ := by
  have h1 : ξ * ε ≤ 1 / 20 * β := mul_le_mul hξ' hεβ hε.le (by norm_num)
  have h2 : 19 / 20 * (19 / 20 * β) ≤ (1 - ξ) * (β - ξ * ε) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  exact hc.isEuclideanModel_of_largestShortcut_le hX hξ (by linarith) hε hεβ hβ hSX (by positivity)
    hν (by linarith) (by linarith)

/-- The constants of Examples 8.10 and 8.11 of arXiv:2612.46767, for a space with `λ`-centers and
`λ ≤ 3/4`: if `ε ≤ β`, `ξ ≤ 1/14`, `ν^ε_{2β}(X) ≤ β/13` and `β ≤ 0.87 · D₀`, then
`ℛ_β^ε(S) ≃ X`. -/
theorem isEuclideanModel_threeQuarters_of_le (hX : IsCompact X)
    (hc : HasCenters (LengthSubspace X h) lam D₀) (hlam : lam ≤ 3 / 4) (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1 / 14) (hε : 0 < ε) (hεβ : ε ≤ β) (hβ : 0 < β)
    (hSX : hausdorffEDist S X < ENNReal.ofReal (ξ * ε / 2))
    (hν : largestShortcut ε (2 * β) X ≤ ENNReal.ofReal (β / 13)) (hβD : β ≤ 0.87 * D₀) :
    IsEuclideanModel X h S ε hβ := by
  have h1 : ξ * ε ≤ 1 / 14 * β := mul_le_mul hξ' hεβ hε.le (by norm_num)
  have h2 : 13 / 14 * (13 / 14 * β) ≤ (1 - ξ) * (β - ξ * ε) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h3 : lam * (β + ξ * ε + β / 13) ≤ 3 / 4 * (β + 1 / 14 * β + β / 13) :=
    mul_le_mul hlam (by linarith) (by positivity) (by norm_num)
  exact hc.isEuclideanModel_of_largestShortcut_le hX hξ (by linarith) hε hεβ hβ hSX (by positivity)
    hν (by linarith) (by linarith)

/-! ### Stability -/

variable {X' : Set E} {h' : ∀ x ∈ X', ∀ y ∈ X', lengthEDist X' x y ≠ ∞}

omit [NormedSpace ℝ E] in
/-- If `(X, d_X^L)` is compact, then it has the topology of the subspace `X` of `E`, and
`ℛ_β^ε(S) ≃ X` holds for this topology. -/
theorem _root_.TopComb.SpacesWithCenters.IsEuclideanModel.nonempty_homotopyEquiv_subspace
    {hβ : 0 < β} [CompactSpace (LengthSubspace X h)] (h₁ : IsEuclideanModel X h S ε hβ) :
    ∃ hS : ∀ s t : S, epsPathEDist ε s t ≠ ∞, Nonempty (ContinuousMap.HomotopyEquiv
      (Realization (ripsComplex (EpsPathSpace ε S hS) hβ)) X) := by
  obtain ⟨hS, ⟨e⟩⟩ := h₁
  exact ⟨hS, ⟨e.trans (LengthSubspace.homeomorph h).toHomotopyEquiv⟩⟩

omit [NormedSpace ℝ E] in
/-- Two compact sets with the same Euclidean model are homotopy equivalent. -/
theorem _root_.TopComb.SpacesWithCenters.IsEuclideanModel.nonempty_homotopyEquiv {hβ : 0 < β}
    (h₁ : IsEuclideanModel X h S ε hβ) (h₂ : IsEuclideanModel X' h' S ε hβ) :
    Nonempty (ContinuousMap.HomotopyEquiv (LengthSubspace X h) (LengthSubspace X' h')) := by
  obtain ⟨_, ⟨e⟩⟩ := h₁
  obtain ⟨_, ⟨e'⟩⟩ := h₂
  exact ⟨e.symm.trans e'⟩

/-- **Corollary 7.3 of arXiv:2612.46767 (Euclidean stability).** Let `X` and `X'` be compact with
finite length metrics that have `λ`-centers below `D₀`, for the same `λ` and `D₀`. Let `0 < ξ < 1`,
`ε, β > 0`, let the Hausdorff distance of `X` and `X'` be less than `ξ ε / 2`, and let `ν` bound
`ν^{ε'}_{β+ξε}(X)` and `ν^{ε'}_{β+ξε}(X')`, with `ε' = (1 + ξ) ε / 2`. If
`λ (β + ξ ε + ν) ≤ (1 - ξ) (β - ξ ε)` and `β + ξ ε + ν < D₀`, then `X ≃ ℛ_β^ε(X') ≃ X'`. -/
theorem isEuclideanModel_and_nonempty_homotopyEquiv (hX : IsCompact X) (hX' : IsCompact X')
    (hc : HasCenters (LengthSubspace X h) lam D₀) (hc' : HasCenters (LengthSubspace X' h') lam D₀)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hε : 0 < ε) (hβ : 0 < β)
    (hXX' : hausdorffEDist X X' < ENNReal.ofReal (ξ * ε / 2)) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν : max (largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X)
      (largestShortcut ((1 + ξ) / 2 * ε) (β + ξ * ε) X') ≤ ENNReal.ofReal ν)
    (hab : lam * (β + ξ * ε + ν) ≤ (1 - ξ) * (β - ξ * ε)) (hbD : β + ξ * ε + ν < D₀) :
    IsEuclideanModel X h X' ε hβ ∧ IsEuclideanModel X' h' X' ε hβ ∧
      Nonempty (ContinuousMap.HomotopyEquiv (LengthSubspace X h) (LengthSubspace X' h')) := by
  have h₁ : IsEuclideanModel X h X' ε hβ := hc.isEuclideanModel hX hξ hξ' hε hβ
    (hausdorffEDist_comm.trans_lt hXX') hν0 ((le_max_left _ _).trans hν) hab hbD
  have h₂ : IsEuclideanModel X' h' X' ε hβ := hc'.isEuclideanModel hX' hξ hξ' hε hβ
    (by rw [hausdorffEDist_self]; exact ENNReal.ofReal_pos.2 (by positivity)) hν0
    ((le_max_right _ _).trans hν) hab hbD
  exact ⟨h₁, h₂, h₁.nonempty_homotopyEquiv h₂⟩

/-- **Corollary 7.3 (i) of arXiv:2612.46767.** For `λ = 1/2`: `X ≃ X'` if the Hausdorff distance is
less than `β/20` for some `β < 5/8 · D₀` with `ν^β_{2β}(X), ν^β_{2β}(X') ≤ β/2`. -/
theorem nonempty_homotopyEquiv_of_hausdorffEDist_lt_half (hX : IsCompact X) (hX' : IsCompact X')
    (hc : HasCenters (LengthSubspace X h) (1 / 2) D₀)
    (hc' : HasCenters (LengthSubspace X' h') (1 / 2) D₀) (hβ : 0 < β)
    (hXX' : hausdorffEDist X X' < ENNReal.ofReal (β / 20)) (hβD : β < 5 / 8 * D₀)
    (hν : largestShortcut β (2 * β) X ≤ ENNReal.ofReal (β / 2))
    (hν' : largestShortcut β (2 * β) X' ≤ ENNReal.ofReal (β / 2)) :
    Nonempty (ContinuousMap.HomotopyEquiv (LengthSubspace X h) (LengthSubspace X' h')) := by
  have he : β / 20 = 1 / 10 * β / 2 := by ring
  rw [he] at hXX'
  refine (hc.isEuclideanModel_half hX (by norm_num) le_rfl hβ le_rfl hβ
    (hausdorffEDist_comm.trans_lt hXX') hν hβD).nonempty_homotopyEquiv
    (hc'.isEuclideanModel_half hX' (by norm_num) le_rfl hβ le_rfl hβ ?_ hν' hβD)
  rw [hausdorffEDist_self]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- **Corollary 7.3 (ii) of arXiv:2612.46767.** For `λ = 3/4`: `X ≃ X'` if the Hausdorff distance is
less than `β/40` for some `β ≤ 5/6 · D₀` with `ν^β_{2β}(X), ν^β_{2β}(X') ≤ β/7`. -/
theorem nonempty_homotopyEquiv_of_hausdorffEDist_lt_threeQuarters (hX : IsCompact X)
    (hX' : IsCompact X') (hc : HasCenters (LengthSubspace X h) (3 / 4) D₀)
    (hc' : HasCenters (LengthSubspace X' h') (3 / 4) D₀) (hβ : 0 < β)
    (hXX' : hausdorffEDist X X' < ENNReal.ofReal (β / 40)) (hβD : β ≤ 5 / 6 * D₀)
    (hν : largestShortcut β (2 * β) X ≤ ENNReal.ofReal (β / 7))
    (hν' : largestShortcut β (2 * β) X' ≤ ENNReal.ofReal (β / 7)) :
    Nonempty (ContinuousMap.HomotopyEquiv (LengthSubspace X h) (LengthSubspace X' h')) := by
  have he : β / 40 = 1 / 20 * β / 2 := by ring
  rw [he] at hXX'
  refine (hc.isEuclideanModel_threeQuarters hX (by norm_num) le_rfl hβ le_rfl hβ
    (hausdorffEDist_comm.trans_lt hXX') hν hβD).nonempty_homotopyEquiv
    (hc'.isEuclideanModel_threeQuarters hX' (by norm_num) le_rfl hβ le_rfl hβ ?_ hν' hβD)
  rw [hausdorffEDist_self]
  exact ENNReal.ofReal_pos.2 (by positivity)

end HasCenters

end TopComb.SpacesWithCenters
