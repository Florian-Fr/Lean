module

public import TopComb.MW.LML.BlockEndpoints
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# Block automorphisms of the product over a zero-sphere

A PL automorphism fixing the two centers preserves each of the two connected
disk components. Its restriction to either ball preserves the ball boundary.
These two observations recover all the block conditions in surgery dimension zero.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

variable {p : ℕ}

theorem fixed_base_of_zero (δ : PLEquiv (diskRim 0 p) (diskRim 0 p))
    (zero : ∀ x : CubeBd 1, δ.toHomeomorph (zeroOfRim x p) = zeroOfRim x p) (u : diskRim 0 p) :
    (δ.toHomeomorph u).val.1 = u.val.1 := by
  let x : CubeBd 1 := ⟨u.val.1,u.property.1⟩
  let f (y : Cube p) : Fin 1 → ℝ := (δ.toHomeomorph ⟨(x.val,y.val),x.property,y.property⟩).val.1
  have hi : Continuous (fun y : Cube p => (⟨(x.val,y.val),x.property,y.property⟩ : diskRim 0 p)) :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _
  have hf : Continuous f := continuous_fst.comp (continuous_subtype_val.comp (δ.toHomeomorph.continuous.comp hi))
  let : PreconnectedSpace (Cube p) := isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : Fin p → ℝ) 1).isPreconnected
  have hfin : (range f).Finite := ZeroSphere.finite.subset (by rintro _ ⟨y,rfl⟩; exact (δ.toHomeomorph _).property.1)
  have h1 := (isPreconnected_range hf).isDiscrete_iff_subsingleton.1 hfin.isDiscrete
  have hz : f ⟨0,mem_closedBall_self zero_le_one⟩ = x.val := by
    change (δ.toHomeomorph (zeroOfRim x p)).val.1 = x.val
    rw [zero]
  exact (h1 (mem_range_self (⟨u.val.2,u.property.2⟩ : Cube p)) (mem_range_self (⟨0,mem_closedBall_self zero_le_one⟩ :
    Cube p))).trans hz

/-- In dimension zero the two specified centers suffice for all three block conditions. -/
theorem isBlockRim_of_zero (δ : PLEquiv (diskRim 0 p) (diskRim 0 p))
    (zero : ∀ x : CubeBd 1, δ.toHomeomorph (zeroOfRim x p) = zeroOfRim x p) : IsBlockRim δ := by
  have hb := fixed_base_of_zero δ zero
  have sets (A : Set (Fin 1 → ℝ)) : δ.MapsPair (A ×ˢ Cube p) (A ×ˢ Cube p) := fun u => by
    change ((δ.toHomeomorph u).val.1 ∈ A ∧ _) ↔ (u.val.1 ∈ A ∧ _)
    rw [hb u, and_iff_left (δ.toHomeomorph u).property.2, and_iff_left u.property.2]
  obtain ⟨K,hK⟩ := L4.isCompactPolyhedron_sphere 1
  refine ⟨zero,?_,K,hK,fun σ _ => sets _⟩
  intro u
  let x : CubeBd 1 := ⟨u.val.1,u.property.1⟩
  let a := endFiberEquiv x p
  let e := δ.restrictPair (endSub x p) (endSub x p) (sets {x.val})
  let b := (a.trans e).trans a.symm
  let y : Cube p := ⟨u.val.2,u.property.2⟩
  have he : (b.toHomeomorph y : Fin p → ℝ) = (δ.toHomeomorph u).val.2 :=
    congrArg Prod.snd (PLEquiv.restrictPair_apply δ (endSub x p) (endSub x p) (sets {x.val}) (a.toHomeomorph y))
  have hside := b.image_plBoundary (isPLBall_closedBall p) y
  rw [plBoundary_closedBall,he] at hside
  exact ⟨fun h => ⟨u.property.1,hside.1 h.2⟩, fun h => ⟨(δ.toHomeomorph u).property.1,hside.2 h.2⟩⟩

end TopComb.MW.LinearFrame.LML
