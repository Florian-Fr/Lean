module

public import TopComb.SkeletonConnectivity.EdgeCount

/-! # Reaching a vertex with few incident deleted edges -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

/-- Incidence counts on the ends of three edges at a common vertex. -/
theorem four_sets {α : Type*} {X Y Z W U : Set α} (hf : U.Finite)
    (hx : X ⊆ U) (hy : Y ⊆ U) (hz : Z ⊆ U) (hw : W ⊆ U)
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hxw : Disjoint X W)
    (hyz : (Y ∩ Z).ncard ≤ 1) (hyw : (Y ∩ W).ncard ≤ 1) (hzw : (Z ∩ W).ncard ≤ 1) :
    X.ncard + Y.ncard + Z.ncard + W.ncard ≤ U.ncard + 3 := by
  have h₁ := ncard_union_add_ncard_inter Y Z (hf.subset hy) (hf.subset hz)
  have h₂ := ncard_union_add_ncard_inter (Y ∪ Z) W
    (hf.subset (union_subset hy hz)) (hf.subset hw)
  rw [union_inter_distrib_right] at h₂
  have h₃ := ncard_union_le (Y ∩ W) (Z ∩ W)
  have h₄ := ncard_le_ncard
    (union_subset hx (union_subset (union_subset hy hz) hw)) hf
  rw [ncard_union_eq (hxy.union_right hxz |>.union_right hxw) (hf.subset hx)
    (hf.subset (union_subset (union_subset hy hz) hw))] at h₄
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A B : Set E} {x y z : E} {U : Set (Set E)} {d : ℕ}

/-- Two surviving edges at `x` lead to a third one if all their endpoints are bad.
The four endpoint counts would then exceed the deletion budget. -/
theorem low_extension (hP : IsPolytope P) (hd : faceRank P = d+1) (hd' : 3 ≤ d)
    (hu : U ⊆ layer P 2) (hs : U.ncard < bound d 1)
    (hx : x ∈ P.extremePoints ℝ) (hl : (incident U x).ncard < d-1)
    (ha : A ∈ layer P 2 \ U) (hxa : x ∈ A) :
    ∃ B ∈ layer P 2 \ U, ∃ y ∈ P.extremePoints ℝ, x ∈ B ∧ y ∈ B ∧ y ∉ bad P U d := by
  by_contra! hn
  have hU : U.ncard ≤ 2*d-3 := by unfold bound at hs; split at hs <;> omega
  have hf := (layer_fin hP _).subset hu
  let T := above P {x} 2 \ U
  have hT : d ≤ (incident U x).ncard + T.ncard := count_good_edges hP hd hx hu
  have hTA : A ∈ T := ⟨⟨ha.1, singleton_subset_iff.mpr hxa⟩, ha.2⟩
  have hbad (B) (hb : B ∈ T) (y) (hy : y ∈ P.extremePoints ℝ) (hyb : y ∈ B) :
      d < 2 * (incident U y).ncard :=
    (hn B ⟨hb.1.1, hb.2⟩ y hy (hb.1.2 rfl) hyb).2
  have h₀ := hbad A hTA x hx hxa
  obtain ⟨y, hy, hyx, hya⟩ := other_end hP ha.1 hx hxa
  have h₁ := hbad A hTA y hy hya
  obtain ⟨B, hb, hba⟩ : ∃ B ∈ T, B ≠ A := by
    by_contra! h
    have hle := ncard_le_ncard (show T ⊆ {A} from h) (finite_singleton A)
    rw [ncard_singleton] at hle
    omega
  have hxb : x ∈ B := hb.1.2 rfl
  obtain ⟨z, hz, hzx, hzb⟩ := other_end hP hb.1.1 hx hxb
  have hzy : z ≠ y := by
    rintro rfl
    exact hba (edge_unique hP hx hzx hb.1.1 ha.1 hxb hzb hxa hya)
  have h₂ := hbad B hb z hz hzb
  have hxy := disjoint_edge hP hu hx hyx ha hxa hya
  have hxz := disjoint_edge hP hu hx hzx (show B ∈ layer P 2 \ U from ⟨hb.1.1, hb.2⟩) hxb hzb
  have hyz := common_edge hP hu hy hzy
  have h₃ := ncard_le_ncard (union_subset (incident_sub U x)
    (union_subset (incident_sub U y) (incident_sub U z))) hf
  have hi (v) := hf.subset (incident_sub U v)
  rw [ncard_union_eq (hxy.union_right hxz) (hi x) ((hi y).union (hi z))] at h₃
  have h₄ := ncard_union_add_ncard_inter _ _ (hi y) (hi z)
  obtain ⟨C, hc, hca, hcb⟩ : ∃ C ∈ T, C ≠ A ∧ C ≠ B := by
    by_contra! h
    have hle := ncard_le_ncard (show T ⊆ {A,B} from fun c hc =>
      or_iff_not_imp_left.mpr (h c hc)) (finite_singleton B |>.insert A)
    rw [ncard_pair hba.symm] at hle
    omega
  have hxc : x ∈ C := hc.1.2 rfl
  obtain ⟨w, hw, hwx, hwc⟩ := other_end hP hc.1.1 hx hxc
  have hwy : w ≠ y := by
    rintro rfl
    exact hca (edge_unique hP hx hwx hc.1.1 ha.1 hxc hwc hxa hya)
  have hwz : w ≠ z := by
    rintro rfl
    exact hcb (edge_unique hP hx hwx hc.1.1 hb.1.1 hxc hwc hxb hzb)
  have hxw := disjoint_edge hP hu hx hwx (show C ∈ layer P 2 \ U from ⟨hc.1.1, hc.2⟩) hxc hwc
  have h₅ := four_sets hf (incident_sub U x) (incident_sub U y)
    (incident_sub U z) (incident_sub U w) hxy hxz hxw hyz
    (common_edge hP hu hy hwy) (common_edge hP hu hz hwz)
  have h₆ := hbad C hc w hw hwc
  omega

end TopComb.SkeletonConnectivity
