module

public import TopComb.MW.Main.LMLMarkedFaceCompress
public import TopComb.MW.Main.LMLMarkedFaceMotion

@[expose] public section

/-! # Matching full faces in the standard sphere pair -/

noncomputable section

open Set Metric

namespace TopComb.MW.LML.MarkedFace

open UKCollar

/-- Match any two full boundary faces disjoint from the coordinate subsphere.
The whole coordinate subsphere is fixed pointwise. -/
theorem compare_model_faces {m q : ℕ} (hq : q ≤ m+1) {F F' : Set (Fin (m+2) → ℝ)}
    (hF : IsPLBallE (m+1) F) (hF' : IsPLBallE (m+1) F')
    (hFS : F ⊆ crossSphere (m+2)) (hF'S : F' ⊆ crossSphere (m+2))
    (hdis : Disjoint (crossSphere (m+2) ∩ coordSub (m+2) q) (F ∪ F')) :
    ∃ g : PLEquiv (crossSphere (m+2)) (crossSphere (m+2)), g.MapsPair F F' ∧
      ∀ x : crossSphere (m+2), x.val ∈ coordSub (m+2) q → g.toHomeomorph x=x := by
  let S := crossSphere (m+2)
  let K := S ∩ coordSub (m+2) q
  have point {A : Set (Fin (m+2) → ℝ)} (hA : IsPLBallE (m+1) A) : ∃ x : A, x.val ∉ plBoundary (m+1) A := by
    obtain ⟨e,he⟩ := hA.exists_crossBall
    let o : crossBall (m+1) := ⟨0,zero_mem_crossBall' _⟩
    refine ⟨e.toHomeomorph o,fun h => ?_⟩
    have hb := mem_crossSphere.1 ((he o).1 h)
    change l1Norm (0 : Fin (m+1) → ℝ) = 1 at hb
    rw [l1Norm_zero] at hb; exact zero_ne_one hb
  obtain ⟨u,hu⟩ := point hF
  obtain ⟨v,hv⟩ := point hF'
  let p : S := ⟨u.val,hFS u.2⟩
  let z : S := ⟨v.val,hF'S v.2⟩
  have hp : p.val ∉ coordSub (m+2) q := fun h => disjoint_left.1 hdis ⟨p.2,h⟩ (Or.inl u.2)
  have hz : z.val ∉ coordSub (m+2) q := fun h => disjoint_left.1 hdis ⟨z.2,h⟩ (Or.inr v.2)
  obtain ⟨a,haz,af⟩ := move_off_coordSub hq p z hp hz
  let G := {y | ∃ w : S, w.val∈F ∧ y = (a.toHomeomorph w).val}
  have ag : a.MapsPair F G := a.mapsPair_image F
  have hGS : G⊆S := a.image_subset F
  let k := a.restrictPair hFS hGS ag
  have hk (x : F) : (k.toHomeomorph x).val = (a.toHomeomorph ⟨x,hFS x.2⟩).val := a.restrictPair_apply _ _ ag x
  have ev : (k.toHomeomorph u).val = z.val := (hk u).trans (congrArg Subtype.val haz)
  have hzu : z.val∈G \ plBoundary (m+1) G := by
    refine ⟨ev ▸ (k.toHomeomorph u).2,fun h => hu ((k.image_plBoundary hF u).1 (ev.symm ▸ h))⟩
  have hK : IsCompactPolyhedron K := by
    have hb := (isPLBall_crossBall_inter (show q ≤ m+2 by omega)).isCompactPolyhedron'
    simpa only [← inter_assoc,inter_eq_left.2 (crossSphere_subset_crossBall (q := m+2))] using
      (isCompactPolyhedron_crossSphere (m+1)).inter hb
  have hd : Disjoint K (G∪F') := by
    apply disjoint_left.2
    rintro w hw (hwG|hwF')
    · let wS : S := ⟨w,hw.1⟩
      have ew := af wS hw.2
      have hw' := (ag wS).1 (by rw [ew]; exact hwG)
      exact disjoint_left.1 hdis hw (Or.inl hw')
    · exact disjoint_left.1 hdis hw (Or.inr hwF')
  obtain ⟨b,hb,bf⟩ := compare_faces_at_point (isPLSphere_crossSphere (m+1)) (hF.of_plEquiv k) hF'
    hGS hF'S hK inter_subset_left hd hzu ⟨v.2,hv⟩
  refine ⟨a.trans b,ag.trans hb,fun x hx => ?_⟩
  change b.toHomeomorph (a.toHomeomorph x) = x
  rw [af x hx,bf x ⟨x.2,hx⟩]

end TopComb.MW.LML.MarkedFace
