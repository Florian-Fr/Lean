module

public import TopComb.MW.LML.BlockCornerMotion
public import TopComb.MW.LML.BlockPrismLift
public import TopComb.MW.LML.BlockFacetRescale

@[expose] public section

/-! # Parametrized meridian correction on the original compact block rim -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry TauCeti
open TopComb.MW.LML.BlockHorn

local notation "V" => fun n : ℕ => Fin n → ℝ

/-- In the stable range, a single rim concordance produces a genuine block
change fixing the north section pointwise. Its bottom is the identity. -/
theorem exists_block_pole_correction {k m : ℕ} (hk : 0 < k) (hr : k+2 ≤ m) (δ : BlockRim k (m+1)) :
    ∃ (f : PLEquiv (diskRim k (m+1)) (diskRim k (m+1)))
      (U : PLEquiv (blockPrism (CubeBd (k+1)) (Cube (m+1))) (blockPrism (CubeBd (k+1)) (Cube (m+1)))),
      (∀ z : blockPrism (CubeBd (k+1)) (Cube (m+1)), z.val.1.2 = 0 → U.toHomeomorph z = z) ∧
      (∀ x : diskRim k (m+1), (U.toHomeomorph ⟨atPrismTop x.val,atPrismTop_mem x.2⟩).val =
        atPrismTop (f.toHomeomorph x).val) ∧ IsBlockRim (δ.val.trans f) ∧
      ∀ z : diskRim k (m+1), z.val.2 = northPole m → (δ.val.trans f).toHomeomorph z = z := by
  cases m with
  | zero => omega
  | succ n =>
    let P := CubeBd (k+1)
    let D := Cube (n+2)
    let S := CubeBd (n+2)
    let o : D := ⟨0,mem_closedBall_self zero_le_one⟩
    have bo : o.val ∉ plBoundary (n+2) D := by rw [plBoundary_closedBall];simp [o]
    have hp : northPole (n+1) ∈ S := mem_sphere_iff_exists.2
      ⟨mem_closedBall_iff_abs.1 (FacetRescale.north_mem_face _).1,Fin.last _,by rw [northPole,Fin.snoc_last,abs_one]⟩
    let p : S := ⟨northPole _,hp⟩
    obtain ⟨K,tri,bl⟩ := δ.property.blocks
    obtain ⟨γ,W,onpole,wm⟩ := exists_block_corner_motion (by omega) (by omega) δ p K tri bl
    have bdy : plBoundary (n+2) D = S := plBoundary_closedBall _
    have lift : ∀ w : SectionMotion P (plBoundary (n+2) D) (northPole (n+1)) γ,
        ∃ U : SectionMotion P D (northPole (n+1)) γ,
        U.map.MapsPair (blockPrism P (plBoundary (n+2) D)) (blockPrism P (plBoundary (n+2) D)) ∧
        (∀ z : blockPrism P D, z.val.1.2 = 1 → z.val.2 = o.val → U.map.toHomeomorph z = z) ∧
        ∀ A : Set (V (k+1)), w.map.MapsPair (blockPrism A (plBoundary (n+2) D)) (blockPrism A (plBoundary (n+2) D)) →
          U.map.MapsPair (blockPrism A D) (blockPrism A D) := fun w =>
      w.lift_to_disk (TopComb.MW.L4.isCompactPolyhedron_sphere _) (isPLBall_closedBall _) o bo
    rw [bdy] at lift
    obtain ⟨U,us,uz,um⟩ := lift W
    obtain ⟨f,ft⟩ := exists_block_top U.map U.top
    have side : f.MapsPair (P ×ˢ S) (P ×ˢ S) := by
      intro z
      have h := us ⟨atPrismTop z.val,atPrismTop_mem z.2⟩
      rw [ft z] at h
      have e (y : P ×ˢ D) : atPrismTop y.val ∈ blockPrism P S ↔ y.val ∈ P ×ˢ S :=
        ⟨fun hy => ⟨hy.1.1,hy.2⟩,atPrismTop_mem⟩
      exact (e _).symm.trans (h.trans (e _))
    have zero (x : P) : f.toHomeomorph (zeroOfRim x (n+2)) = zeroOfRim x (n+2) := by
      let z := zeroOfRim x (n+2)
      let a : blockPrism P D := ⟨atPrismTop z.val,atPrismTop_mem z.2⟩
      have e := (ft z).symm.trans (congrArg Subtype.val (uz a rfl rfl))
      exact Subtype.ext (congrArg (fun u => (u.1.1,u.2)) e)
    have block (σ : Finset (V (k+1))) (hσ : σ ∈ K.faces) :
        f.MapsPair (blockCell σ ×ˢ D) (blockCell σ ×ˢ D) := by
      intro z
      have h := (prism_maps_iff _ _).1 (um _ (wm σ hσ)) ⟨atPrismTop z.val,atPrismTop_mem z.2⟩
      rw [ft z] at h
      exact (and_iff_left (f.toHomeomorph z).2.2).trans (h.trans (and_iff_left z.2.2).symm)
    have bf : IsBlockRim (δ.val.trans f) := ⟨fun x => by
      change f.toHomeomorph (δ.val.toHomeomorph _) = _
      rw [δ.property.zero,zero],δ.property.side.trans side,K,tri,fun σ hσ => (bl σ hσ).trans (block σ hσ)⟩
    refine ⟨f,U.map,U.bottom,ft,bf,fun z hz => ?_⟩
    let x : P := ⟨z.val.1,z.2.1⟩
    let v := δ.val.toHomeomorph z
    have ze : z = ⟨(x.val,p.val),x.2,sphere_subset_closedBall p.2⟩ := Subtype.ext (Prod.ext rfl hz)
    have gv : γ x = v.val := (onpole x).trans (congrArg (fun z => (δ.val.toHomeomorph z).val) ze.symm)
    have e : (⟨atPrismTop v.val,atPrismTop_mem v.2⟩ : blockPrism P D) =
        ⟨atPrismTop (γ x),atPrismTop_mem (U.track x x.2)⟩ := Subtype.ext (congrArg atPrismTop gv.symm)
    have eq := (ft v).symm.trans ((congrArg (fun z => (U.map.toHomeomorph z).val) e).trans (U.section_top x x.2))
    exact Subtype.ext ((congrArg (fun u => (u.1.1,u.2)) eq).trans (congrArg Subtype.val ze.symm))

end TopComb.MW.LinearFrame.LML
