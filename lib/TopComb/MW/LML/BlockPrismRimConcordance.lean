module

public import TopComb.MW.LML.BlockPrismHorn
public import TopComb.MW.LML.BlockConcordance

@[expose] public section

/-! # A prism motion gives a concordance in normalized rim coordinates -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set TauCeti UKCollar Model

variable {k n : ℕ}

/-- Time reverses when the prism is read as a concordance from its top to its bottom. -/
theorem exists_rimConcordance_of_prism
    (f : PLEquiv (diskRim k n) (diskRim k n))
    (V : PLEquiv (blockPrism (CubeBd (k+1)) (Cube n)) (blockPrism (CubeBd (k+1)) (Cube n)))
    (bottom : ∀ z : blockPrism (CubeBd (k+1)) (Cube n), z.val.1.2 = 0 → V.toHomeomorph z = z)
    (top : ∀ x : diskRim k n, (V.toHomeomorph ⟨atPrismTop x.val,atPrismTop_mem x.2⟩).val =
      atPrismTop (f.toHomeomorph x).val) : Nonempty (RimConcordance f) := by
  let P := blockPrism (CubeBd (k+1)) (Cube n)
  let C := rimCylinder k n
  let u (z : ℝ × (Fin (k+1) → ℝ) × (Fin n → ℝ)) := ((z.2.1,1-z.1),z.2.2)
  let v (z : ((Fin (k+1) → ℝ) × ℝ) × (Fin n → ℝ)) := (1-z.1.2,z.1.1,z.2)
  have hu : TauCeti.IsPLOn u C := by
    obtain ⟨t,xy⟩ := isPLOn_prod_iff.1 (isPLOn_id C)
    obtain ⟨x,y⟩ := isPLOn_prod_iff.1 xy
    exact (x.prodMk ((isPLOn_add (isPLOn_const' (1:ℝ) C) (isPLOn_neg t)).congr
      (fun _ _ => by simp only [sub_eq_add_neg];rfl))).prodMk y
  have hv : TauCeti.IsPLOn v P := by
    obtain ⟨xt,y⟩ := isPLOn_prod_iff.1 (isPLOn_id P)
    obtain ⟨x,t⟩ := isPLOn_prod_iff.1 xt
    exact ((isPLOn_add (isPLOn_const' (1:ℝ) P) (isPLOn_neg t)).congr
      (fun _ _ => by simp only [sub_eq_add_neg];rfl)).prodMk (x.prodMk y)
  have huP : MapsTo u C P := fun z h => ⟨⟨h.2.1,by dsimp [u];linarith [h.1.2],by dsimp [u];linarith [h.1.1]⟩,h.2.2⟩
  have hvC : MapsTo v P C := fun z h => ⟨⟨by dsimp [v];linarith [h.1.2.2],by dsimp [v];linarith [h.1.2.1]⟩,h.1.1,h.2⟩
  let e : PLEquiv C P := PLEquiv.ofInverse u v hu hv huP hvC
    (fun z _ => by simp [u,v]) (fun z _ => by simp [u,v])
  have eu (z : C) : (e.toHomeomorph z).val = u z.val := rfl
  have et (x : diskRim k n) : e.toHomeomorph (rimStart x) = ⟨atPrismTop x.val,atPrismTop_mem x.2⟩ :=
    Subtype.ext ((eu _).trans (by simp [u,atPrismTop]))
  refine ⟨⟨(e.trans V).trans e.symm,fun x => ?_,fun x => ?_⟩⟩
  · apply e.toHomeomorph.symm_apply_eq.2
    change V.toHomeomorph (e.toHomeomorph (rimStart x)) = e.toHomeomorph (rimStart (f.toHomeomorph x))
    rw [et,et]
    exact Subtype.ext (top x)
  · apply e.toHomeomorph.symm_apply_eq.2
    apply bottom
    change (1:ℝ) - 1 = 0
    norm_num

end TopComb.MW.LinearFrame.LML
