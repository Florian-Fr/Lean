module

public import TransversalEquipartitions.TransverseMap
public import TransversalEquipartitions.TransverseMapCount
public import TransversalEquipartitions.TransverseJoinCutoff

@[expose] public section

/-! # Proposition 6.6 and the count of its joined zeros -/

noncomputable section

open Function TopComb.Dihedral
open scoped ContDiff

namespace TransversalEquipartitions

variable {n m e : ℕ}

/-- The smooth representative of the joined map, unchanged near its zero set. -/
theorem contDiff_cutoffJoinMap_productMaps {f : Amb n → Crd m e} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cutoffJoinMap (joinMap (productMapF f) (productMapG f))) := by
  rw [joinMap_productMaps]
  refine contDiff_cutoffJoinMap (contDiff_joinConstraints n).snd ?_
  exact fun z h₀ h₁ => (contDiffAt_smoothJoinMap hf h₀ h₁).snd

/-- **Proposition 6.6** of arXiv:2210.15423. For `m = 2^s` and `c = 3 · 2^(s−1)` with `s ≥ 1`,
there is a smooth `D₄`-map `(S^c)² → U₂^{⊕m}` whose join is transverse to zero and nonzero on the
lower skeleton. The joined zero set is finite and has cardinality an odd multiple of eight. The
smooth ambient map `f` represents the map on the product in Walsh coordinates. -/
theorem proposition_6_6 {s c : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1)) :
    ∃ f : Amb c → Crd m 0, ContDiff ℝ ∞ f ∧
      (dihedralCrdAct c m 0).Equivariant (fun q : ℝ × Amb c => f q.2) ∧
      IsD4Map (productMapF f) (productMapG f) ∧ IsShielded (productMapF f) ∧
      (∀ z ∈ joinSkeleton c, joinMap (productMapF f) (productMapG f) z ≠ 0) ∧
      (∀ z, sphereConstraints c z = 0 → f z = 0 →
        Surjective (fderiv ℝ (fun w => (sphereConstraints c w, f w)) z)) ∧
      (∀ z ∈ joinZeros (productMapF f) (productMapG f),
        Surjective (fderiv ℝ (fun w => (jn w, joinMap (productMapF f) (productMapG f) w)) z)) ∧
      (joinZeros (productMapF f) (productMapG f)).Finite ∧
      ∃ k, Odd k ∧ (joinZeros (productMapF f) (productMapG f)).ncard = 8 * k := by
  obtain ⟨f, hf, hfe, hshield, hskel, hprod, hjoin⟩ :=
    exists_proposition_6_6_smooth_coordinates hs hm hc
  have hFG := isD4Map_productMaps hf.continuous hfe
  have hskel' : ∀ z ∈ joinSkeleton c, joinMap (productMapF f) (productMapG f) z ≠ 0 := by
    rw [joinMap_productMaps]
    exact hskel
  have htrans : ∀ z ∈ joinZeros (productMapF f) (productMapG f),
      Surjective (fderiv ℝ (fun w => (jn w, joinMap (productMapF f) (productMapG f) w)) z) := by
    intro z hz
    simpa only [joinMap_productMaps] using hjoin z hz.1 (by simpa [joinMap_productMaps] using hz.2)
  have hsmooth : ∀ z ∈ joinZeros (productMapF f) (productMapG f),
      ContDiffAt ℝ 1 (fun w => (jn w, joinMap (productMapF f) (productMapG f) w)) z := by
    intro z hz
    have hn : jn z = 1 := hz.1
    have hzero : smoothJoinMap f z = 0 := by simpa [joinMap_productMaps] using hz.2
    have he : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := congrArg Prod.fst hzero
    have hnz (i : Fin 2) : z i ≠ 0 := by
      intro hi
      fin_cases i
      · simp only [Fin.zero_eta] at hi
        simp [jn, hi] at hn he
        simp [he] at hn
      · simp only [Fin.mk_one] at hi
        simp [jn, hi] at hn he
        simp [he] at hn
    have hjn : ContDiff ℝ ∞ (jn (n := c)) := by
      simpa only [joinConstraints, sub_add_cancel] using
        (contDiff_joinConstraints c).fst.add (contDiff_const (c := (1 : ℝ)))
    rw [joinMap_productMaps]
    exact (hjn.contDiffAt.prodMk (contDiffAt_smoothJoinMap hf (hnz 0) (hnz 1))).of_le (by simp)
  have hdim : 2 * c = 3 * m + 2 * 0 := by
    have hs' : s = s - 1 + 1 := by omega
    conv_lhs => rw [hc]
    conv_rhs => rw [hm, hs', pow_succ]
    ring
  have hfin := (finite_joinZeros_and_isLocalHomeomorphOn_of_transverse hFG hdim hsmooth htrans).1
  refine ⟨f, hf, hfe, hFG, hshield, hskel', hprod, htrans, hfin, ?_⟩
  exact odd_ncard_joinZeros_of_transverse hs hm hc (Nat.add_zero c).symm hFG hshield hskel'
    hsmooth htrans

end TransversalEquipartitions
