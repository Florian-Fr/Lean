module

public import TopComb.MW.LML.TubeStableWallCoordinatesMargin
public import TopComb.MW.Main.LMLTubeBeltCoordinates

@[expose] public section

/-!
# The actual stabilized wall in graph-comparison coordinates

Decode the auxiliary coordinates into the vertical and graph factors used by
the two physical normal charts. Reassembling them by the external chart puts
the point exactly at its prescribed place on the cubical belt.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeStableWall

open Set Metric Filter Topology TauCeti Module

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {d ni nr k p v : ℕ}

/-- The extra normal coordinates coming from physical graph stabilization. -/
abbrev extraRank (v k : ℕ) := v+(k+2)

/-- Decode a packed wall input as the externally stabilized physical input. -/
def external (p v : ℕ) (t : ℝ) (z : V k × V ((p+1)+extraRank v k)) : LocalStableParam k p v :=
  let a := (auxiliary v k).symm (splitR (p+1) (extraRank v k) z.2)
  ((TubeWall.embed t (z.1,splitL (p+1) (extraRank v k) z.2),a.1),a.2)

theorem belt_external (t : ℝ) (z : V k × V ((p+1)+extraRank v k)) :
    localBeltCoordinates (source p v k) (external p v t z) = embed p (extraRank v k) t z := by
  rw [localBeltCoordinates_apply,embed_localPoint]
  change localPoint (TubeWall.embed t (z.1, splitL (p+1) (extraRank v k) z.2))
    (auxiliary v k ((auxiliary v k).symm _)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem external_belt {t : ℝ} (z : V k × V ((p+1)+extraRank v k)) :
    (localBeltCoordinates (source p v k)).symm (embed p (extraRank v k) t z) = external p v t z := by
  rw [← belt_external,ContinuousAffineEquiv.symm_apply_apply]

theorem localPoint_external (z : ((V (k+1)) × ℝ) × V p) (a : V (extraRank v k)) :
    localBeltCoordinates (source p v k) ((z,((auxiliary v k).symm a).1),((auxiliary v k).symm a).2) =
      localPoint z a := by
  rw [localBeltCoordinates_apply]
  change localPoint z (auxiliary v k ((auxiliary v k).symm a)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- The total graph rank agrees with the packed source rank. Use the same rank
on both sides of the stable comparison. -/
def globalNormalCoordinates (D : SurgeryData d ni nr k) (dim : 2*k+3 ≤ ni+nr-d) :
    (ℝ × V ni) ≃L[ℝ] V ((D.q'-1)+extraRank (d-nr) k) := ContinuousLinearEquiv.ofFinrankEq (by
  rw [finrank_prod,finrank_self,finrank_fin_fun,finrank_fin_fun]
  have rank := source_rank D dim
  dsimp [extraRank]
  omega)

/-- For a positive-dimensional surgery core, cancellation of the equator and
the marked-ray adjustment both apply in the exact physical normal rank. -/
theorem cancellationDimensions (D : SurgeryData d ni nr (k+1)) (dim : 2*(k+1)+3 ≤ ni+nr-d) :
    k+3 ≤ (D.q'-1)+1 ∧ 4 ≤ (D.q'-1)+1 ∧ 3 ≤ (D.q'-1)+extraRank (d-nr) (k+1) := by
  dsimp [SurgeryData.q',extraRank]
  omega

/-- A relative physical neighborhood of each original wall center contains the
decoded stable inputs on a complete disk, uniformly on nearby cut levels. -/
theorem exists_uniform_externalWall {t : ℝ} {K : Set (LocalStableParam k p v)}
    (near : ∀ x∈CubeBd k, K∈𝓝[unrestrictedLocal k p v] (externalZero p v (Fin.snoc x t,1))) :
    ∃ δ : ℝ, 0<δ ∧ δ<1 ∧ ∀ s ∈ Ioo (-1:ℝ) 1, |s-t|≤δ →
      ∀ x ∈ CubeBd k, ∀ w : V ((p+1)+extraRank v k), ‖w‖≤δ → external p v s (x,w) ∈ K := by
  let L := localBeltCoordinates (source p v k)
  have back (y : BeltParam k (p+extraRank v k)) (hy : y∈beltAngles k (p+extraRank v k)) :
      L.symm y ∈ unrestrictedLocal k p v := by
    have e := congrArg (fun u : BeltParam k (p+extraRank v k) => u.1.1) (L.apply_symm_apply y)
    change (localBeltCoordinates (source p v k) (L.symm y)).1.1=y.1.1 at e
    rw [localBeltCoordinates_apply] at e
    exact ⟨⟨⟨⟨e ▸ hy.1.1,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩,mem_univ _⟩
  have localAt (x) (hx : x∈CubeBd k) :
      L.symm ⁻¹' K ∈ 𝓝[beltAngles k (p+extraRank v k)] (((Fin.snoc x t : V (k+1)),0),0) := by
    let z := externalZero p v (Fin.snoc x t,1)
    have he : L z=(((Fin.snoc x t : V (k+1)),0),0) := by simp [L,z,localBelt_zero]
    rw [←he]
    have c : Tendsto L.symm (𝓝[beltAngles k (p+extraRank v k)] (L z))
        (𝓝[unrestrictedLocal k p v] (L.symm (L z))) := tendsto_nhdsWithin_iff.2
      ⟨L.symm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,mem_of_superset self_mem_nhdsWithin back⟩
    rw [L.symm_apply_apply] at c
    exact c (near x hx)
  obtain ⟨δ,hd,h1,all⟩ := exists_uniform_wall (p:=p) localAt
  exact ⟨δ,hd,h1,fun s hs h x hx w hw => (external_belt (t:=s) (p:=p) (v:=v) (x,w)) ▸ all s hs h x hx w hw⟩

end TopComb.MW.LinearFrame.LML.TubeStableWall
