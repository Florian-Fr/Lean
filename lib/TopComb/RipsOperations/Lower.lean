module

public import TopComb.RipsOperations.Transition
public import TopComb.RipsOperations.Radii

/-!
# The first square detects the projective space in persistent cohomology

Theorem D(2) of arXiv:2503.17130. A positive transition on the wedge is
zero in the image module, whereas the corresponding longer transition
on the projective space is nonzero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

variable {C : Type*} [Category C] [HasZeroMorphisms C] {V W : ℝ ⥤ C}

/-- A zero morphism over a strictly positive length already obstructs an
interleaving when the longer transition on the other side is nonzero. -/
theorem distance_lower_transitions
    (hz : ∀ ⦃s t : ℝ⦄, 0 < s → ∀ h : s < t, s < π / 2 → V.map (homOfLE h.le) = 0)
    (hl : ∀ ⦃s t : ℝ⦄, 0 < s → ∀ h : s ≤ t, t ≤ 2 * π / 3 → W.map (homOfLE h) ≠ 0) :
    ENNReal.ofReal (π / 3) ≤ dI V W := by
  rw [dI, interleavingDist_def]
  apply le_sInf
  rintro _ ⟨d, ⟨F⟩, rfl⟩
  have hcoe : ENNReal.ofReal (d : ℝ) = d := ENNReal.ofReal_eq_coe_nnreal d.2
  dsimp only
  rw [← hcoe]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hd
  let δ : ℝ := d
  have hp : 0 ≤ δ := d.2
  change Interleaving V W hp at F
  let s := (π / 3 - δ) / 2
  let t := π / 3
  have hs : 0 < s := by unfold s δ; linarith
  have h : s + δ < t := by unfold s t δ; linarith
  have he := F.naturality_φ h.le
  have hzero := hz (show 0 < s + δ by linarith) h (by unfold t at h; linarith [pi_pos])
  have ht : t + δ ≤ 2 * π / 3 := by unfold t δ; linarith
  apply hl hs (show s ≤ t + δ by linarith) ht
  have hh : s + δ + δ ≤ t + δ := by linarith
  have hx : W.map (homOfLE (show s ≤ s + δ + δ by linarith)) =
      F.ψ s ≫ F.φ (s + δ) := (F.ψ_φ s).symm
  have hy : F.φ (s + δ) ≫ W.map (homOfLE hh) = 0 :=
    he.symm.trans (by rw [hzero, zero_comp])
  rw [← homOfLE_comp (show s ≤ s + δ + δ by linarith) hh, W.map_comp, hx,
    Category.assoc, hy, comp_zero]

/-- Theorem D(2), with `k = 1` and target degree two for every `n > 1`. -/
theorem square_distance {n : ℕ} (hn : 2 ≤ n) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (P : Projective X n) (B : Bouquet n Y) :
    ENNReal.ofReal (π / 3) ≤ dI (squareImage X) (squareImage Y) := by
  rw [dI, interleavingDist_comm]
  exact distance_lower_transitions
    (fun _ _ hs h ha => (kills_iff Y h.le).mp (B.kills hs h ha))
    (fun _ _ hs h ht he => P.survives hn hs h ht ((kills_iff X h).mpr he))

end TopComb.RipsOperations
