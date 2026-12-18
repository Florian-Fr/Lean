module

public import TransversalEquipartitions.Proposition66
public import TransversalEquipartitions.TransverseHomotopyCutoff
public import TransversalEquipartitions.TransverseMapExtension

@[expose] public section

/-! # Proposition 6.7 with the extended map from Proposition 6.6 -/

noncomputable section

open Function Set TopComb.Dihedral
open scoped ContDiff

namespace TransversalEquipartitions

/-- In the setting of Proposition 6.7, the cut-off join of the smooth extension of the map
from Proposition 6.6 starts an everywhere-smooth transverse homotopy. The cutoff and the
extension preserve the zeros used in the paper's argument. -/
theorem proposition_6_7_of_proposition_6_6 {s m c e : ℕ}
    (hs : 1 ≤ s) (hm : m = 2 ^ s) (hc : c = 3 * 2 ^ (s - 1))
    {F : Pt (c + e) → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt (c + e) → Fin 2 → Fin e → ℝ}
    (hFG : IsD4Map F G) (hF : c + e + 1 < 2 * m + e ∨ IsShielded F)
    (hnz : ∀ x, x ∉ zeroSet F G) :
    ∃ (f : Amb c → Crd m 0) (H : ℝ × Amb (c + e) → Tgt m e),
      ContDiff ℝ ∞ f ∧
      IsTransverseJoinHomotopy
        (cutoffJoinMap (joinMap (productMapF (smoothExtendedMap f))
          (productMapG (smoothExtendedMap f)))) H ∧ ContDiff ℝ ∞ H := by
  obtain ⟨f, hf, he, _, hshield, hskel, _, htrans, _, _⟩ := proposition_6_6 hs hm hc
  let A : Amb (c + e) → Crd m e := smoothExtendedMap f
  have hAs : ContDiff ℝ ∞ A := contDiff_smoothExtendedMap hf
  have hD : IsD4Map (productMapF A) (productMapG A) :=
    isD4Map_productMaps hAs.continuous (equivariant_smoothExtendedMap hf.continuous he)
  have hAshield : IsShielded (productMapF A) := isShielded_smoothExtendedMap hshield
  have hskel' : ∀ z ∈ joinSkeleton c, smoothJoinMap f z ≠ 0 := by
    simpa only [joinMap_productMaps] using hskel
  have hbase z (hz : jn z = 1) (hzero : smoothJoinMap f z = 0) :
      Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap f w)) z) := by
    rw [← joinMap_productMaps]
    exact htrans z ⟨hz, joinMap_productMaps f ▸ hzero⟩
  have hAreg z (hz : jn z = 1) (hzero : joinMap (productMapF A) (productMapG A) z = 0) :
      Surjective (fderiv ℝ (fun w => (jn w - 1, joinMap (productMapF A) (productMapG A) w)) z) := by
    simp only [joinMap_productMaps] at hzero ⊢
    exact surjective_fderiv_smoothExtended_join_sub_one hf hbase hz hzero
  obtain ⟨H, hH, hHs⟩ := proposition_6_7_smooth (by rw [hm]; positivity) hD hFG
    (hF.imp id (fun h => ⟨hAshield, h⟩))
    (smoothExtended_notMem_zeroSet_of_diag hf he hskel') hnz
    (fun z hz => by
      rw [joinMap_productMaps]
      exact contDiffAt_smoothJoinMap hAs hz.1 hz.2) hAreg
  exact ⟨f, H, hf, hH, hHs⟩

end TransversalEquipartitions
