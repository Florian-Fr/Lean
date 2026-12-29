module

public import TopComb.SkeletonConnectivity.Count

/-! # Lifting edges through surviving faces -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P A B F H J : Set E} {r : ℕ} {U : Set (Set E)} {x y : E}

/-- The members of the deleted set incident to a vertex. -/
def incident (U : Set (Set E)) (x : E) : Set (Set E) := {A ∈ U | x ∈ A}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incident_sub (U : Set (Set E)) (x : E) : incident U x ⊆ U := fun _ h => h.1

/-- Budget along a single edge. Either a face through the edge survives, or a
covering face has two surviving facets at opposite ends. -/
def capacity (d r : ℕ) :=
  ((d + 1 - r) * (r - 2) + 1) + ((d + 1 - (r + 1)) * (r + 1 - 2) + 1)

/-- Lifting an edge by one or two surviving faces. -/
def Bridge (P : Set E) (r : ℕ) (U : Set (Set E)) (x y : E) : Prop :=
  ∃ A ∈ layer P r \ U, ∃ B ∈ layer P r \ U, x ∈ A ∧ y ∈ B ∧ Together P r A B

variable [FiniteDimensional ℝ E]

theorem bridge_single (hP : IsPolytope P) (hr : r < faceRank P) (ha : A ∈ layer P r \ U)
    (hx : x ∈ A) (hy : y ∈ A) : Bridge P r U x y := by
  obtain ⟨H, hH, hAH⟩ := above_nonempty hP ha.1.1 (r := r+1) (by rw [ha.1.2]; omega) hr
  exact ⟨A, ha, A, ha, hx, hy, H, hH, hAH, hAH⟩

theorem bridge_side (hP : IsPolytope P) (hH : H ∈ layer P (r+1)) (hx : x ∈ P.extremePoints ℝ)
    (he : x ∈ H) (hy : y ∈ H) (hne : y ≠ x) :
    ∃ A ∈ layer P r, A ⊆ H ∧ x ∈ A ∧ y ∉ A := by
  have hh := hP.of_isFace hH.1
  have hv := (mem_extremePoints_face hH.1).mpr ⟨hx, he⟩
  obtain ⟨A, ha, hs, hn⟩ := exists_isFacet_notMem hh ((isFace_singleton_iff hh).mpr hv)
    (singleton_nonempty _) hy hne
  have hr := (isFacet_iff_faceRank.mp ha).2.2
  rw [hH.2] at hr
  exact ⟨A, ⟨hH.1.trans hP ha.1, by omega⟩, ha.1.subset, hs rfl, hn⟩

/-- A rank-`r` face failing to contain the edge belongs to at most one rank-`r+1`
face through it. -/
theorem bridge (hP : IsPolytope P) {d : ℕ} (hd : faceRank P = d + 1)
    (hr : 2 ≤ r) (hr' : r ≤ d) (hu : U ⊆ layer P r) (hx : x ∈ P.extremePoints ℝ)
    (hy : y ∈ P.extremePoints ℝ) (hne : y ≠ x) (hf : F ∈ layer P 2) (hxf : x ∈ F)
    (hyf : y ∈ F) (hs : (incident U x ∪ incident U y).ncard < capacity d r) :
    Bridge P r U x y := by
  let S := incident U x ∪ incident U y
  let T := above P F r
  let C := above P F (r+1)
  have hsu : S ⊆ U := union_subset (incident_sub _ _) (incident_sub _ _)
  have hsf := (layer_fin hP _).subset (hsu.trans hu)
  by_cases htu : T ⊆ U
  · have hts : T ⊆ S := fun _ ht => Or.inl ⟨htu ht, ht.2 hxf⟩

    have hcf : C.Finite := above_fin hP _ _
    have hlt : (S \ T).ncard < C.ncard := by
      have ht := layer_count hP hf.1 (r := r) (by rw [hf.2]; omega) (by omega)
      have hc := layer_count hP hf.1 (r := r+1) (by rw [hf.2]; omega) (by omega)
      rw [hd, hf.2] at ht hc
      have he := ncard_sdiff_add_ncard_of_subset hts hsf
      unfold capacity at hs
      change S.ncard < _ at hs
      unfold C T at *
      omega
    obtain ⟨H, hH, hm⟩ : ∃ H ∈ C, ∀ J ∈ S \ T, ¬J ⊆ H := by
      by_contra! h
      have h₁ (H) (he : H ∈ C) : 1 ≤ {J ∈ S \ T | J ⊆ H}.ncard :=
        (ncard_pos (show {J ∈ S \ T | J ⊆ H}.Finite from
          hsf.sdiff.subset (fun _ h => h.1))).mpr (h H he)
      have h₂ (J) (hj : J ∈ S \ T) : {H ∈ C | J ⊆ H}.ncard ≤ 1 := by
        have hf : {H ∈ C | J ⊆ H}.Finite := hcf.subset (fun _ h => h.1)
        apply (ncard_le_one hf).mpr
        rintro H ⟨hH, h₁⟩ K ⟨hK, h₂⟩
        by_contra hn
        have hj' := hu (hsu hj.1)
        have he := cover_inter hP hj' ⟨hH.1, h₁⟩ ⟨hK.1, h₂⟩ hn
        exact hj.2 ⟨hj', (subset_inter hH.2 hK.2).trans he.subset⟩
      have := double_count hcf hsf.sdiff (fun H J => J ⊆ H) h₁ h₂
      omega
    obtain ⟨A, ha, haH, hxA, hyA⟩ := bridge_side hP hH.1 hx (hH.2 hxf) (hH.2 hyf) hne
    obtain ⟨B, hb, hbH, hyB, hxB⟩ := bridge_side hP hH.1 hy (hH.2 hyf) (hH.2 hxf) hne.symm
    exact ⟨A, ⟨ha, fun h => hm A ⟨Or.inl ⟨h, hxA⟩, fun he => hyA (he.2 hyf)⟩ haH⟩,
      B, ⟨hb, fun h => hm B ⟨Or.inr ⟨h, hyB⟩, fun he => hxB (he.2 hxf)⟩ hbH⟩,
      hxA, hyB, H, hH.1, haH, hbH⟩
  · obtain ⟨A, hA, hn⟩ := not_subset.mp htu
    exact bridge_single hP (by omega) ⟨hA.1, hn⟩ (hA.2 hxf) (hA.2 hyf)

end TopComb.SkeletonConnectivity
