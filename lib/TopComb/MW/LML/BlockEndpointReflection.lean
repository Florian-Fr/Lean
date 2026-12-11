module

public import TopComb.MW.LML.BlockEndpoints
public import TopComb.MW.PLB.Support

@[expose] public section

/-!
# Stabilizing a reflection at one pole

A normalized block change supported on the negative end of the zero-sphere
survives the prescribed radius change. After adjoining the longitudinal and
vertical coordinates it is conjugate, in the full disk, to a coordinate reflection.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {n : ℕ}

/-- Normalize a radius-two ribbon change that preserves the base and the zero
section. Returning to radius two recovers the original map on its domain. -/
theorem exists_block_of_ribbon {k n : ℕ} (b : RibbonChange k n)
    (hbase : ∀ u ∈ tubeDomain k n, (b.map u).1 = u.1)
    (hzero : ∀ x ∈ CubeBd (k+1), b.map (x,0) = (x,0)) :
    ∃ a : BlockRim k n, ∀ x : tubeDomain k n, a.radiusChange.map x = b.map x := by
  let d := rimDilation k n
  let e := (d.trans b.toEquiv).trans d.symm
  have hside : b.toEquiv.MapsPair (CubeBd (k+1) ×ˢ sphere 0 2) (CubeBd (k+1) ×ˢ sphere 0 2) := by
    intro u
    rw [b.toEquiv_apply]
    simp only [mem_prod,(b.bij.mapsTo u.2).1,u.2.1,true_and,mem_sphere_zero_iff_norm]
    exact b.boundary _ u.2
  have he1 (u : diskRim k n) : (e.toHomeomorph u).val.1 = u.val.1 := by
    change (b.toEquiv.toHomeomorph (d.toHomeomorph u)).val.1 = u.val.1
    rw [b.toEquiv_apply,hbase _ (d.toHomeomorph u).2]
    rfl
  have hz (x : CubeBd (k+1)) : e.toHomeomorph (zeroOfRim x n) = zeroOfRim x n := by
    apply d.toHomeomorph.injective
    change d.toHomeomorph (d.toHomeomorph.symm (b.toEquiv.toHomeomorph (d.toHomeomorph _))) = _
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    rw [b.toEquiv_apply]
    change b.map (x.val,(2:ℝ) • (0 : V n)) = (x.val,(2:ℝ) • (0 : V n))
    rw [smul_zero]; exact hzero _ x.2
  obtain ⟨K,hK⟩ := L4.isCompactPolyhedron_sphere (k+1)
  let a : BlockRim k n := ⟨e,⟨hz,((rimDilation_maps_corner k n).trans hside).trans
    (rimDilation_maps_corner k n).symm,K,hK,fun s _ u => by
      change ((e.toHomeomorph u).val.1 ∈ convexHull ℝ (s : Set (V (k+1))) ∧ _) ↔ _
      rw [he1]
      exact ⟨fun hh => ⟨hh.1,u.2.2⟩,fun hh => ⟨hh.1,(e.toHomeomorph u).2.2⟩⟩⟩⟩
  refine ⟨a,fun x => ?_⟩
  rw [a.radiusChange_apply]
  change (d.toHomeomorph (d.toHomeomorph.symm (b.toEquiv.toHomeomorph (d.toHomeomorph
    (d.toHomeomorph.symm x)))) : V (k+1) × V n) = b.map x
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,b.toEquiv_apply]

/-- Either leave both poles fixed or reflect just the negative pole, on the
actual radius-two ribbon used to stabilize the framing. -/
theorem exists_endpoint_block (i : Fin n) (flip : Bool) :
    ∃ a : BlockRim 0 n, ∀ x : tubeDomain 0 n, a.radiusChange.map x =
      (x.val.1,if flip = true ∧ x.val.1 0 < 0 then negCoord i x.val.2 else x.val.2) := by
  cases flip
  · let b : RibbonChange 0 n :=
      ⟨id,isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _,
        Set.bijOn_id _, fun _ _ => Iff.rfl⟩
    obtain ⟨a,ha⟩ := exists_block_of_ribbon b (fun _ _ => rfl) (fun _ _ => rfl)
    exact ⟨a,fun x => by rw [ha]; simp [b]⟩
  · obtain ⟨a,ha⟩ := exists_block_of_ribbon (RibbonChange.endpointReflection i)
      (fun _ _ => rfl) (fun x _ => RibbonChange.endpointReflection_zero i x)
    exact ⟨a,fun x => by rw [ha]; simp [RibbonChange.endpointReflection,endpointReflectMap]⟩

end TopComb.MW.LinearFrame.LML
