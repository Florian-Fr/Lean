import RandomThresholds.LowerCertificateAssembly
import RandomThresholds.TopologyCellWordMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds.TriComplex
variable {V E F W D H : Type} {X : TriComplex V E F} {Y : TriComplex W D H}
variable [Fintype W] [Fintype D] [Fintype H] [DecidableEq W] [DecidableEq D] [DecidableEq H]

/-- Actual null relations on a chart use only chart faces in their cellular
mod-two image. The proof tracks face coefficients through every generating
homotopy and does not assume chart injectivity or a disk drawing. -/
theorem CellMap.project_mod2_supported (g : X.CellMap Y) {a b : V}
    {u v : List (Dart E)} (h : X.PathRel a b u v) :
    ∃ z : H → ZMod 2,
      Y.boundary2 z = Y.mod2WordChain (u.map g.dart) - Y.mod2WordChain (v.map g.dart) ∧
      ∀ f ∉ Set.range g.face, z f=0 := by
  induction h with
  | refl h => exact ⟨0,by simp,fun _ _ => rfl⟩
  | spur d =>
    refine ⟨0,?_,fun _ _ => rfl⟩
    change Y.boundary2 0 = Y.mod2WordChain [g.dart d,(g.dart d).rev] - Y.mod2WordChain []
    simp [Y.mod2WordChain_spur]
  | triangle f =>
    refine ⟨Pi.single (g.face f) 1,?_,?_⟩
    · have hf : (X.faceWord f).map g.dart = Y.faceWord (g.face f) := by
        simp only [faceWord,List.map_cons,List.map_nil]
        exact congrArg₂ List.cons (g.boundary_comm f 0).symm
          (congrArg₂ List.cons (g.boundary_comm f 1).symm
            (congrArg₂ List.cons (g.boundary_comm f 2).symm rfl))
      rw [hf,List.map_nil,mod2WordChain_nil,sub_zero,mod2WordChain_face]
      change ∑ j : H, (Pi.single (g.face f) (1:ZMod 2) : H → ZMod 2) j • Y.faceChain j = _
      simp [Pi.single_apply,Finset.sum_ite_eq']
    · intro k hk
      exact Pi.single_eq_of_ne (fun h => hk ⟨f,h.symm⟩) _
  | symm h ih =>
    obtain ⟨z,hz,hs⟩ := ih
    refine ⟨-z,?_,?_⟩
    · rw [map_neg,hz,neg_sub]
    · intro f hf
      simp [hs f hf]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨z,hz,hs⟩ := ih₁
    obtain ⟨w,hw,ht⟩ := ih₂
    refine ⟨z+w,?_,?_⟩
    · rw [map_add,hz,hw,sub_add_sub_cancel]
    · intro f hf
      simp [hs f hf,ht f hf]
  | append h₁ h₂ ih₁ ih₂ =>
    obtain ⟨z,hz,hs⟩ := ih₁
    obtain ⟨w,hw,ht⟩ := ih₂
    refine ⟨z+w,?_,?_⟩
    · rw [map_add,hz,hw,List.map_append,List.map_append,mod2WordChain_append,mod2WordChain_append,add_sub_add_comm]
    · intro f hf
      simp [hs f hf,ht f hf]

/-- A projected actual null word in a finite chart yields a genuine
mod-two filling with at most the number of chart faces. -/
theorem CellMap.smallFill_of_chart_word [Fintype F] (g : X.CellMap Y) {m : ℕ}
    (C : Y.ActualCycle m) {a : V} {w : List (Dart E)}
    (hw : X.PathRel a a w [])
    (hproj : w.map g.dart = List.ofFn C.darts)
    {M : ℕ} (hM : Fintype.card F ≤ M) : C.SmallFill Y M := by
  obtain ⟨z,hz,hs⟩ := g.project_mod2_supported hw
  refine ⟨z,?_,?_⟩
  · simpa [hproj] using hz
  · have hsub : (univ.filter fun f => z f ≠ 0) ⊆ univ.image g.face := by
      intro f hf
      have hn := (mem_filter.mp hf).2
      rw [mem_image]
      by_contra! H
      exact hn (hs f (fun ⟨a,ha⟩ => H a (mem_univ _) ha))
    calc
      _ ≤ (univ.image g.face).card := card_le_card hsub
      _ ≤ (univ : Finset F).card := card_image_le
      _ ≤ M := by simpa using hM

end RandomThresholds.TriComplex
