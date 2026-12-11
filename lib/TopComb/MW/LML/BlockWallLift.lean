module

public import TopComb.MW.LML.BlockPrismHorn
public import TopComb.MW.LML.BlockHornMarked
public import TopComb.MW.Main.LMLMarkedFaceCenter

@[expose] public section

/-! # Extending a corner motion over the normal disk with center and block control -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TauCeti
open TopComb.MW.LML.BlockHorn

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} {B : Set E} {S : Set F}

/-- Extend a motion on the transverse boundary over the disk. It fixes the
prescribed center section at the top and keeps all original parameter blocks. -/
theorem exists_lift_transverse_wall (hB : IsPLBallE (d+1) B) (hs : IsCompactPolyhedron S)
    (o : B) (ho : o.val ∉ plBoundary (d+1) B)
    (W : PLEquiv (blockPrism (plBoundary (d+1) B) S) (blockPrism (plBoundary (d+1) B) S))
    (top : ∀ z : blockPrism (plBoundary (d+1) B) S, (W.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1)
    (bottom : ∀ z : blockPrism (plBoundary (d+1) B) S, z.val.1.2 = 0 → W.toHomeomorph z = z) :
    ∃ H : PLEquiv (blockPrism B S) (blockPrism B S),
      (∀ z : blockPrism B S, (H.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1) ∧
      (∀ z : blockPrism B S, z.val.1.2 = 0 → H.toHomeomorph z = z) ∧
      (∀ z : blockPrism (plBoundary (d+1) B) S,
        (H.toHomeomorph ⟨z.val,prism_subset (plBoundary_subset _ _) z.2⟩).val = (W.toHomeomorph z).val) ∧
      (∀ z : blockPrism B S, z.val.1 = (o.val,1) → H.toHomeomorph z = z) ∧
      ∀ A : Set F, (∀ z : blockPrism (plBoundary (d+1) B) S, (W.toHomeomorph z).val.2 ∈ A ↔ z.val.2 ∈ A) →
        ∀ z : blockPrism B S, (H.toHomeomorph z).val.2 ∈ A ↔ z.val.2 ∈ A := by
  obtain ⟨U,edge,ub,uw,marks⟩ := exists_horn_from_wall hB hs W top bottom
  obtain ⟨V,c,vt,vu,vm,hc,vc⟩ := TopComb.MW.LML.BlockHorn.extend_marked hB U edge o
    (fun s => ub _ ⟨⟨o.2,rfl⟩,s.2⟩)
  obtain ⟨j,jo,jb⟩ := TopComb.MW.LML.MarkedFace.move_ball_point hB ho hc
  obtain ⟨J,hJ⟩ := exists_product_map j (PLEquiv.refl times)
  obtain ⟨P,hP⟩ := exists_product_map J (PLEquiv.refl S)
  have form (z : blockPrism B S) : (P.toHomeomorph z).val =
      (((j.toHomeomorph ⟨z.val.1.1,z.2.1.1⟩).val,z.val.1.2),z.val.2) := by
    rw [hP,hJ];rfl
  let H := P.trans (V.trans P.symm)
  have hf (z : blockPrism B S) : P.toHomeomorph (H.toHomeomorph z) = V.toHomeomorph (P.toHomeomorph z) :=
    P.toHomeomorph.apply_symm_apply _
  have fixP (z : blockPrism B S) (h : z.val.1.1 ∈ plBoundary (d+1) B) : P.toHomeomorph z = z := by
    apply Subtype.ext
    rw [form,jb _ h]
  have pt (z : blockPrism B S) : (P.toHomeomorph z).val.1.2 = z.val.1.2 := congrArg (fun u => u.1.2) (form z)
  have ps (z : blockPrism B S) : (P.toHomeomorph z).val.2 = z.val.2  := by rw [form]
  have topV (z : blockPrism B S) : (V.toHomeomorph z).val.1.2 = 1 ↔ z.val.1.2 = 1 := by
    have eq (z : blockPrism B S) : z.val ∈ level B 1 ×ˢ S ↔ z.val.1.2 = 1 :=
      ⟨fun h => h.1.2,fun h => ⟨⟨z.2.1.1,h⟩,z.2.2⟩⟩
    exact (eq _).symm.trans ((vt _).trans (eq _))
  have botV (z : blockPrism B S) (hz : z.val.1.2 = 0) : V.toHomeomorph z = z := by
    let w : horn (d+1) B ×ˢ S := ⟨z.val,Or.inl ⟨z.2.1.1,hz⟩,z.2.2⟩
    exact Subtype.ext ((vu w).trans (congrArg Subtype.val (ub w ⟨⟨z.2.1.1,hz⟩,z.2.2⟩)))
  have side (z : blockPrism (plBoundary (d+1) B) S) :
      (V.toHomeomorph ⟨z.val,prism_subset (plBoundary_subset _ _) z.2⟩).val = (W.toHomeomorph z).val := by
    let w : horn (d+1) B ×ˢ S := ⟨z.val,Or.inr z.2.1,z.2.2⟩
    exact (vu w).trans (uw w z.2)
  refine ⟨H,fun z => ?_,fun z hz => ?_,fun z => ?_,fun z hz => ?_,fun A h z => ?_⟩
  · rw [← pt (H.toHomeomorph z),hf,topV,pt]
  · exact P.toHomeomorph.injective ((hf z).trans (botV _ ((pt z).trans hz)))
  · let y : blockPrism B S := ⟨z.val,prism_subset (plBoundary_subset _ _) z.2⟩
    let t : blockPrism B S := ⟨(W.toHomeomorph z).val,prism_subset (plBoundary_subset _ _) (W.toHomeomorph z).2⟩
    have e : V.toHomeomorph y = t := Subtype.ext (side z)
    apply congrArg Subtype.val (show H.toHomeomorph y = t from ?_)
    apply P.toHomeomorph.injective
    rw [hf,fixP y z.2.1.1,fixP t (W.toHomeomorph z).2.1.1,e]
  · apply P.toHomeomorph.injective
    rw [hf]
    apply vc
    have zo : (⟨z.val.1.1,z.2.1.1⟩ : B) = o := Subtype.ext (congrArg Prod.fst hz)
    exact Prod.ext ((congrArg (fun u => u.1.1) (form z)).trans (congrArg Subtype.val ((congrArg j.toHomeomorph zo).trans jo)))
      ((pt z).trans (show z.val.1.2 = 1 from congrArg (fun u : E × ℝ => u.2) hz))
  · rw [← ps (H.toHomeomorph z),hf,vm A (marks A h),ps]

end TopComb.MW.LinearFrame.LML
