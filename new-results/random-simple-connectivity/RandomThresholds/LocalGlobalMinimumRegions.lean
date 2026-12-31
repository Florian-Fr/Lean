import RandomThresholds.LocalGlobalReplacementDisk
import RandomThresholds.LocalGlobalCollarLoss

/-! Actual minimum drawn diagrams and exact region certificates. The
hole and hull diagrams are genuine minimum-area drawings, and the
two-triangles-per-rim-edge gluing loss is accounted for in both
area inequalities. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb
noncomputable section

/-- A weak drawn disk of globally minimum domain area for its own
cyclic image word, with arbitrary perimeter at least three. -/
structure MinimumWeakDiagram {ι : Type*} (K : AbstractSimplicialComplex ι) where
  b : ℕ
  circle : WeakDrawnCircle K b
  disk : WeakDrawnDisk circle
  minimum : disk.domain.area = circle.minimumArea

namespace MinimumWeakDiagram
variable {ι : Type*} {K : AbstractSimplicialComplex ι} (M : MinimumWeakDiagram K)

def area : ℕ := M.disk.domain.area
def perimeter : ℕ := M.disk.domain.perimeter

/-- Turn an actual weak drawing into a minimum-area drawing of that
same boundary word. -/
theorem exists_of_filling {b : ℕ} (γ : WeakDrawnCircle K b) (h : Nonempty (WeakDrawnDisk γ)) :
    ∃ P : MinimumWeakDiagram K, P.area=γ.minimumArea ∧ P.perimeter=b+3 := by
  obtain ⟨d,hd⟩ := γ.exists_minimum h
  exact ⟨⟨b,γ,d,hd⟩,hd,rfl⟩

/-- Every old capped bond produces a true minimum filling whose area
differs from its old face count by at most twice its perimeter. -/
theorem cappedBond_minimum {S : Finset (Finset (Fin (M.disk.domain.n+1)))}
    (hS : S ⊆ M.disk.domain.oldFaces)
    (hne : S.Nonempty) (hc : M.disk.domain.cappedIncidence.DualConnected S)
    (hco : M.disk.domain.cappedIncidence.DualConnected (M.disk.domain.cappedIncidence.faces \ S)) :
    ∃ P : MinimumWeakDiagram K, P.area ≤ S.card ∧ S.card ≤ P.area+2*P.perimeter ∧
      P.perimeter = M.disk.domain.cappedIncidence.perimeter S := by
  let D := M.disk.domain
  obtain ⟨c,d,ha,hp⟩ := D.actualSubdisk_of_cappedBond hS hne hc hco
  have hU := D.pullTriangles_subset S
  have hne' : (D.pullTriangles S).Nonempty := card_pos.mp (by rw [D.pullTriangles_card hS]; exact card_pos.mpr hne)
  have hmin := D.old_boundary_minimal_even hU ((D.pullTriangles_image hS).symm ▸ hc) (by rwa [D.pullTriangles_image hS])
  obtain ⟨P,hPa,hPp⟩ := exists_of_filling (d.subCircle M.disk) ⟨d.subDrawing M.disk⟩
  have hlo := d.subdisk_minimum_le_area M.disk
  have hhi := d.subdisk_minimum_comparison M.disk hU hne' (D.pullTriangles_dualConnected hS hc) hmin M.minimum
  rw [D.pullTriangles_card hS,← hPa] at hlo hhi
  exact ⟨P,hlo,by rw [hPp]; exact hhi, hPp.trans hp⟩

/-- Choose a list of minimum diagrams for any finite set of holes,
preserving the exact sum of perimeters and both area estimates. -/
theorem exists_hole_list {F : Type*} [DecidableEq F] (H : Finset F)
    (A L : F → ℕ)
    (h : ∀ U ∈ H, ∃ P : MinimumWeakDiagram K, P.area ≤ A U ∧ A U < M.area ∧
      A U ≤ P.area + 2*P.perimeter ∧ P.perimeter = L U) :
    ∃ holes : List (MinimumWeakDiagram K),
      (∀ P ∈ holes, P.area < M.area) ∧
      (holes.map perimeter).sum = ∑ U ∈ H, L U ∧
      (holes.map area).sum ≤ ∑ U ∈ H, A U ∧
      (∑ U ∈ H, A U) ≤ (holes.map area).sum + 2*(holes.map perimeter).sum := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert U H hU ih =>
    obtain ⟨P,hP₁,hP₂,hP₃,hP₄⟩ := h U (mem_insert_self _ _)
    obtain ⟨l,hl₁,hl₂,hl₃,hl₄⟩ := ih (fun V hV => h V (mem_insert_of_mem hV))
    refine ⟨P::l,?_,?_,?_,?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl|hQ
      · exact hP₁.trans_lt hP₂
      · exact hl₁ _ hQ
    · rw [List.map_cons,List.sum_cons,sum_insert hU,hP₄,hl₂]
    · rw [List.map_cons,List.sum_cons,sum_insert hU]
      omega
    · rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,sum_insert hU]
      omega

/-- Every actual connected old face region gives a complete
approximate hull certificate for a globally minimum original disk. -/
theorem exists_region_certificate {S : Finset (Finset (Fin (M.disk.domain.n+1)))}
    (hS : S ⊆ M.disk.domain.oldFaces)
    (hne : S.Nonempty) (hc : M.disk.domain.cappedIncidence.DualConnected S) :
    ∃ R : ApproxRegionHull (area (K:=K)) perimeter M 2,
      R.regionArea=S.card ∧ R.regionPerimeter=M.disk.domain.cappedIncidence.perimeter S := by
  let D := M.disk.domain
  let H := D.diskHull S hS hne hc
  have hUn : H.hull.Nonempty := by rw [H.hull_union]; exact hne.mono subset_union_left
  have hcomp : D.cappedIncidence.faces \ H.hull = H.outside := by
    rw [H.hull_eq,sdiff_sdiff_self_left,inter_eq_right.mpr]
    exact (D.cappedIncidence.components_subsets H.outside_mem).trans sdiff_subset
  obtain ⟨P,hP₁,hP₂,hP₃⟩ := M.cappedBond_minimum (D.diskHull_old hS hne hc)
    hUn H.hull_connected (hcomp.symm ▸ H.outside_connected)
  change P.area≤H.hull.card at hP₁
  change H.hull.card≤ P.area+2*P.perimeter at hP₂
  change P.perimeter=D.cappedIncidence.perimeter H.hull at hP₃
  have hholes (U : Finset (Finset (Fin (D.n+1)))) (hU : U∈H.holes) :
      ∃ P : MinimumWeakDiagram K, P.area ≤ U.card ∧ U.card < M.area ∧
        U.card≤P.area+2*P.perimeter ∧ P.perimeter=D.cappedIncidence.perimeter U := by
    have h := D.diskHull_hole_old_proper hS hne hc hU
    obtain ⟨Q,hQ₁,hQ₂,hQ₃⟩ := M.cappedBond_minimum h.1 (H.hole_nonempty U hU)
      (H.hole_connected U hU) (H.hole_complement_connected U hU)
    exact ⟨Q,hQ₁,h.2,hQ₂,hQ₃⟩
  obtain ⟨holes,hh₁,hh₂,hh₃,hh₄⟩ := M.exists_hole_list H.holes Finset.card D.cappedIncidence.perimeter hholes
  let R : ApproxRegionHull (area (K:=K)) perimeter M 2 :=
    ⟨S.card,D.cappedIncidence.perimeter S,holes,P,hh₁,?_,?_,?_,?_⟩
  · exact ⟨R,rfl,rfl⟩
  · rw [hh₂,H.perimeter_partition]
    omega
  · rw [hP₃,H.perimeter_partition]
    omega
  · have h : P.area ≤ S.card+(holes.map area).sum+2*(holes.map perimeter).sum := by
      rw [H.hull_area] at hP₁
      omega
    exact_mod_cast h
  · have h : S.card ≤ P.area+2*P.perimeter := by
      rw [H.hull_area] at hP₂
      omega
    exact_mod_cast h

end MinimumWeakDiagram
end
end RandomThresholds.LocalGlobal
