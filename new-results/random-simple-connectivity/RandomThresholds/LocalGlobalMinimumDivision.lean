import RandomThresholds.LocalGlobalMinimumRegions

/-! Assemble the actual recursively cut face regions into minimum
drawn-diagram hull certificates, preserving the exact face partition
and perimeter budget. This closes the actual local-to-global theorem. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb
noncomputable section

namespace FaceSplitTree
variable {F E : Type*} [DecidableEq F] [DecidableEq E] {D : TriangleIncidence F E}

theorem leaf_subset {S : Finset F} (t : FaceSplitTree D S) :
    ∀ A ∈ t.leaves, A⊆S := by
  induction t with
  | leaf S =>
    intro A h
    have heq : A=S := by simpa [leaves] using h
    exact heq ▸ subset_rfl
  | node _ _ _ l r ihl ihr =>
    intro A h
    rcases List.mem_append.mp h with h|h
    · exact (ihl A h).trans subset_union_left
    · exact (ihr A h).trans subset_union_right

end FaceSplitTree

namespace MinimumWeakDiagram
variable {ι : Type*} {K : AbstractSimplicialComplex ι} (M : MinimumWeakDiagram K)

abbrev Region := ApproxRegionHull (area (K:=K)) perimeter M 2

/-- Finite list of actual region certificates, with exact area and
perimeter sums over the specified finite regions. -/
theorem exists_region_list {F : Type*} [DecidableEq F] (H : Finset F)
    (A L : F → ℕ) (m : ℕ)
    (h : ∀ U ∈ H, ∃ R : M.Region, R.regionArea=A U ∧ R.regionPerimeter=L U ∧ A U≤m) :
    ∃ rs : List M.Region,
      (∀ R∈rs,R.regionArea≤m) ∧
      (rs.map ApproxRegionHull.regionArea).sum = ∑ U∈H,A U ∧
      (rs.map ApproxRegionHull.regionPerimeter).sum = ∑ U∈H,L U := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert U H hU ih =>
    obtain ⟨R,hA,hL,hm⟩ := h U (mem_insert_self _ _)
    obtain ⟨rs,hr,ha,hp⟩ := ih (fun V hV => h V (mem_insert_of_mem hV))
    refine ⟨R::rs,?_,?_,?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl|hQ
      · exact hA ▸ hm
      · exact hr Q hQ
    · rw [List.map_cons,List.sum_cons,sum_insert hU,hA,ha]
    · rw [List.map_cons,List.sum_cons,sum_insert hU,hL,hp]

/-- Refinement of a small face family into its nonempty dual-connected
components does not add perimeter cost. -/
theorem exists_component_certificates {S : Finset (Finset (Fin (M.disk.domain.n+1)))}
    (hS : S ⊆ M.disk.domain.oldFaces) (m : ℕ) (hm : S.card≤m) :
    ∃ rs : List M.Region,
      (∀ R∈rs, R.regionArea≤m) ∧
      (rs.map ApproxRegionHull.regionArea).sum=S.card ∧
      (rs.map ApproxRegionHull.regionPerimeter).sum=M.disk.domain.cappedIncidence.perimeter S := by
  let D := M.disk.domain
  have h (U : Finset (Finset (Fin (D.n+1)))) (hU : U∈D.cappedIncidence.components S) :
      ∃ R : M.Region, R.regionArea=U.card ∧ R.regionPerimeter=D.cappedIncidence.perimeter U ∧ U.card≤m := by
    have hs := D.cappedIncidence.components_subsets hU
    obtain ⟨R,hrA,hrL⟩ := M.exists_region_certificate (hs.trans hS)
      (D.cappedIncidence.components_nonempty hU) (D.cappedIncidence.components_connected hU)
    exact ⟨R,hrA,hrL,(card_le_card hs).trans hm⟩
  obtain ⟨rs,hr,ha,hp⟩ := M.exists_region_list (D.cappedIncidence.components S) Finset.card
    D.cappedIncidence.perimeter m h
  rw [D.cappedIncidence.components_card_sum] at ha
  rw [D.cappedIncidence.components_perimeter_sum (hS.trans D.oldFaces_subset_capped)] at hp
  exact ⟨rs,hr,ha,hp⟩

/-- Refine every small leaf of an actual face split tree into
connected region certificates, with exact sums of both quantities. -/
theorem exists_leaf_certificates (ls : List (Finset (Finset (Fin (M.disk.domain.n+1)))))
    (m : ℕ) (h : ∀ S∈ls, S⊆M.disk.domain.oldFaces ∧ S.card≤m) :
    ∃ rs : List M.Region,
      (∀ R∈rs,R.regionArea≤m) ∧
      (rs.map ApproxRegionHull.regionArea).sum=(ls.map Finset.card).sum ∧
      (rs.map ApproxRegionHull.regionPerimeter).sum=(ls.map M.disk.domain.cappedIncidence.perimeter).sum := by
  induction ls with
  | nil => exact ⟨[],by simp⟩
  | cons S ls ih =>
    obtain ⟨hs,hm⟩ := h S (List.mem_cons_self)
    obtain ⟨rs,hr,ha,hp⟩ := M.exists_component_certificates hs m hm
    obtain ⟨ts,ht,hb,hq⟩ := ih (fun T hT => h T (List.mem_cons_of_mem S hT))
    refine ⟨rs++ts,?_,?_,?_⟩
    · intro R hR
      rcases List.mem_append.mp hR with hR|hR
      · exact hr R hR
      · exact ht R hR
    · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,ha,hb]
    · simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,hp,hq]

/-- The actual original disk admits the required region division,
with the explicit separator constant and additive collar loss 2. -/
theorem exists_actual_region_division (m : ℕ) (hm : 72900≤m) (hlarge : m<M.area) :
    Nonempty (ApproxRegionDivision (area (K:=K)) perimeter M m 2
      (2160/Real.sqrt ((m:ℝ)/6))) := by
  let D := M.disk.domain
  obtain ⟨t,ht⟩ := D.exists_capped_balanced_tree m hm D.incidence.faces subset_rfl
  have htOld (S : Finset (Finset (Fin (D.n+1)))) (hS : S∈t.leaves) :
      S⊆D.oldFaces ∧ S.card≤m := ⟨t.leaf_subset S hS,ht.leaf_area S hS⟩
  obtain ⟨rs,hr,ha,hp⟩ := M.exists_leaf_certificates t.leaves m htOld
  rw [t.totalArea,card_image_of_injective _ D.liftFace_inj] at ha
  have hbig : m≤6*(D.incidence.faces.image D.liftFace).card := by
    rw [card_image_of_injective _ D.liftFace_inj]
    change m≤6*M.area
    omega
  have hper := ht.totalPerimeter_le (by omega : 0<m) (by norm_num : (0:ℝ)≤135) hbig
  have hP : D.cappedIncidence.perimeter (D.incidence.faces.image D.liftFace)=M.perimeter := by
    have he := congrArg Finset.card (D.capped_boundary_lift D.incidence.faces)
    rw [card_image_of_injective _ D.liftFace_inj] at he
    exact he.trans D.perimeter_eq_boundary.symm
  rw [← hp,hP,card_image_of_injective _ D.liftFace_inj] at hper
  refine ⟨⟨rs,hr,ha,?_⟩⟩
  change ((rs.map ApproxRegionHull.regionPerimeter).sum : ℝ) ≤ M.perimeter +
    2160/Real.sqrt ((m:ℝ)/6)*D.incidence.faces.card
  convert hper using 1
  ring

end MinimumWeakDiagram

/-- Actual local-to-global inequality on genuine minimum-area drawn
disks, including a fully constructed finite separator, hulls,
replacement disks, and the region division. No geometric input or
partition hypothesis remains. -/
theorem minimum_drawn_disk_local_to_global {ι : Type*} {K : AbstractSimplicialComplex ι}
    (m : ℕ) (c : ℝ) (hm : 72900≤m) (hc : 0<c)
    (hdelta : (c+2)*(2160/Real.sqrt ((m:ℝ)/6)) ≤ 1/2)
    (hlocal : ∀ D : MinimumWeakDiagram K, (D.area:ℝ)≤4*m → (D.area:ℝ)≤c*D.perimeter) :
    ∀ D : MinimumWeakDiagram K, (D.area:ℝ)≤(2*(c+2))*D.perimeter := by
  apply local_to_global_with_collar MinimumWeakDiagram.area MinimumWeakDiagram.perimeter m c
    (2*(c+2)) 2 (2160/Real.sqrt ((m:ℝ)/6)) hc (by norm_num) le_rfl hdelta _ _
  · intro D hD
    apply hlocal D
    apply hD.trans
    have hcl : 0<c+2 := by linarith
    have hdiv : (2*(c+2)+2)/(c+2) ≤ 3 := (div_le_iff₀ hcl).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg m : (0:ℝ)≤m)]
  · intro D hD
    exact D.exists_actual_region_division m hm hD

/-- The same actual theorem stated directly for the minimum area of
a particular fillable drawn boundary word. -/
theorem weak_minimum_local_to_global {ι : Type*} {K : AbstractSimplicialComplex ι}
    (m : ℕ) (c : ℝ) (hm : 72900≤m) (hc : 0<c)
    (hdelta : (c+2)*(2160/Real.sqrt ((m:ℝ)/6)) ≤ 1/2)
    (hlocal : ∀ b (γ : WeakDrawnCircle K b), Nonempty (WeakDrawnDisk γ) →
      (γ.minimumArea:ℝ)≤4*m → (γ.minimumArea:ℝ)≤c*(b+3))
    {b : ℕ} (γ : WeakDrawnCircle K b) (hγ : Nonempty (WeakDrawnDisk γ)) :
    (γ.minimumArea:ℝ)≤(2*(c+2))*(b+3) := by
  obtain ⟨D,hDa,hDp⟩ := MinimumWeakDiagram.exists_of_filling γ hγ
  have h := minimum_drawn_disk_local_to_global m c hm hc hdelta
    (fun D hD => by
      change (D.disk.domain.area:ℝ)≤c*((D.b+3:ℕ):ℝ)
      push_cast
      rw [D.minimum]
      exact hlocal D.b D.circle ⟨D.disk⟩ (by rw [← D.minimum]; exact hD)) D
  rwa [hDa,hDp,Nat.cast_add,Nat.cast_ofNat] at h

end
end RandomThresholds.LocalGlobal
