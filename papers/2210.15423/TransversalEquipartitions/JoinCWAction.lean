module

public import HyperplaneEOT.StrataModel
public import TopComb.Index.Dihedral.NonfreePart

@[expose] public section

/-! The two-factor join and its dihedral action in the signed-permutation model. -/

open Set TopComb.Dihedral TopComb.MassPartition
open TopComb.Hyperoctahedral (joinSphere joinNonFree jnK)

namespace TransversalEquipartitions

/-- The two-factor hyperoctahedral join is the sphere of the dihedral quadratic form. -/
theorem joinSphere_eq (n : ℕ) : joinSphere n 2 = {z : Amb n | jn z = 1} := by
  ext z
  simp [joinSphere, jnK, Fin.sum_univ_two, jn]

/-- The antipode of one sphere factor is the corresponding sign flip in `Wk 2`. -/
theorem wkAct_flip_eq_ambNeg {n : ℕ} (i : Fin 2) (z : Amb n) :
    wkAct (Wk.flip i) z = ambNeg n i z := by
  rw [wkAct_flip, ambNeg_apply]

/-- The transposition in `Wk 2` exchanges the two sphere factors. -/
theorem wkAct_swap_eq_ambSwap {n : ℕ} (z : Amb n) :
    wkAct (Wk.perm (Equiv.swap 0 1)) z = ambSwap n z := by
  rw [wkAct_perm, Equiv.symm_swap, ambSwap_apply]

/-- The non-free locus of the signed-permutation action restricted to the join sphere
is the dihedral non-free part. -/
theorem joinNonFree_eq (n : ℕ) : joinNonFree n 2 ∩ joinSphere n 2 = joinNonFreePart n := by
  ext z
  rw [joinSphere_eq]
  change ((∃ i : Fin 2, z i = 0) ∨ ∃ r s : Fin 2, r ≠ s ∧
    (z r = z s ∨ z r = -z s)) ∧ jn z = 1 ↔
      jn z = 1 ∧ (z 0 = 0 ∨ z 1 = 0 ∨ z 1 = z 0 ∨ z 1 = -z 0)
  constructor
  · rintro ⟨⟨i, hi⟩ | ⟨r, s, hrs, h⟩, hz⟩
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ⟨hz, Or.inl hi⟩
      · exact ⟨hz, Or.inr (Or.inl hi)⟩
    · refine ⟨hz, Or.inr (Or.inr ?_)⟩
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have hs : s = 1 := by omega
        subst s
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
      · have hs : s = 0 := by omega
        subst s
        exact h
  · rintro ⟨hz, h | h | h | h⟩
    · exact ⟨Or.inl ⟨0, h⟩, hz⟩
    · exact ⟨Or.inl ⟨1, h⟩, hz⟩
    · exact ⟨Or.inr ⟨1, 0, by decide, Or.inl h⟩, hz⟩
    · exact ⟨Or.inr ⟨1, 0, by decide, Or.inr h⟩, hz⟩

/-- A point of the join sphere lies in the non-free part precisely when a nonidentity
signed permutation fixes it. -/
theorem mem_joinNonFreePart_iff {n : ℕ} {z : Amb n} :
    z ∈ joinNonFreePart n ↔ jn z = 1 ∧ ∃ g : Wk 2, g ≠ 1 ∧ wkAct g z = z := by
  rw [← joinNonFree_eq, mem_inter_iff, HyperplaneEOT.Strata.mem_joinNonFree_iff,
    joinSphere_eq, mem_ofPred_eq, and_comm]

private theorem wkAct_mem_joinNonFreePart {n : ℕ} (g : Wk 2) {z : Amb n}
    (hz : z ∈ joinNonFreePart n) : wkAct g z ∈ joinNonFreePart n := by
  obtain ⟨hz, u, hu, hfix⟩ := mem_joinNonFreePart_iff.mp hz
  have hmem : z ∈ joinSphere n 2 := by rwa [joinSphere_eq]
  have hw := HyperplaneEOT.Strata.wkAct_mem_joinSphere g hmem
  rw [joinSphere_eq] at hw
  refine mem_joinNonFreePart_iff.mpr ⟨hw, g * u * g⁻¹, ?_, ?_⟩
  · intro h
    apply hu
    simpa [mul_assoc] using congrArg (fun v : Wk 2 => g⁻¹ * v * g) h
  · rw [isGroupAct_wkAct.mul, HyperplaneEOT.Strata.wkAct_inv_wkAct,
      isGroupAct_wkAct.mul, hfix]

/-- Signed permutations preserve the non-free part of the join. -/
theorem wkAct_image_joinNonFreePart (n : ℕ) (g : Wk 2) :
    wkAct g '' joinNonFreePart n = joinNonFreePart n := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact wkAct_mem_joinNonFreePart g hw
  · intro hz
    exact ⟨wkAct g⁻¹ z, wkAct_mem_joinNonFreePart g⁻¹ hz,
      HyperplaneEOT.Strata.wkAct_wkAct_inv g z⟩

end TransversalEquipartitions
