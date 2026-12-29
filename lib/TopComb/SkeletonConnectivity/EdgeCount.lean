module

public import TopComb.SkeletonConnectivity.Vertices

/-! # Counting deleted edges at vertices -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P A B : Set E} {x y z w : E} {U : Set (Set E)} {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem isEdge_of_layer (ha : A ∈ layer P 2) : IsEdge P A := by
  have hn := nonempty_of_rank (show 0 < faceRank A by rw [ha.2]; decide)
  have he := ha.2
  rw [faceRank_of_nonempty hn] at he
  exact ⟨ha.1, hn, by omega⟩

theorem other_end (hP : IsPolytope P) (ha : A ∈ layer P 2)
    (hx : x ∈ P.extremePoints ℝ) (hxa : x ∈ A) :
    ∃ y ∈ P.extremePoints ℝ, y ≠ x ∧ y ∈ A := by
  obtain ⟨y, hy, he⟩ := exists_eq_segment hP hx (isEdge_of_layer ha) hxa
  exact ⟨y, hy.1, hy.2.1, he.symm ▸ right_mem_segment _ _ _⟩

theorem edge_unique (hP : IsPolytope P) (hx : x ∈ P.extremePoints ℝ) (hne : y ≠ x)
    (ha : A ∈ layer P 2) (hb : B ∈ layer P 2) (hxa : x ∈ A) (hya : y ∈ A)
    (hxb : x ∈ B) (hyb : y ∈ B) : A = B := by
  by_contra h
  have he := cover_inter hP (show {x} ∈ layer P 1 from
    ⟨(isFace_singleton_iff hP).mpr hx, faceRank_singleton _⟩)
    ⟨ha, singleton_subset_iff.mpr hxa⟩ ⟨hb, singleton_subset_iff.mpr hxb⟩ h
  exact hne (he.subset ⟨hya, hyb⟩)

theorem common_edge (hP : IsPolytope P) (hu : U ⊆ layer P 2) (hx : x ∈ P.extremePoints ℝ)
    (hne : y ≠ x) : (incident U x ∩ incident U y).ncard ≤ 1 := by
  have hf := (layer_fin hP _).subset ((incident_sub U x).trans hu)
  apply (ncard_le_one (hf.inter_of_left _)).mpr
  rintro A ⟨⟨ha, hxa⟩, _, hya⟩ B ⟨⟨hb, hxb⟩, _, hyb⟩
  exact edge_unique hP hx hne (hu ha) (hu hb) hxa hya hxb hyb

theorem disjoint_edge (hP : IsPolytope P) (hu : U ⊆ layer P 2) (hx : x ∈ P.extremePoints ℝ)
    (hne : y ≠ x) (ha : A ∈ layer P 2 \ U) (hxa : x ∈ A) (hya : y ∈ A) :
    Disjoint (incident U x) (incident U y) := by
  apply Set.disjoint_left.mpr
  rintro B ⟨hb, hxb⟩ ⟨_, hyb⟩
  exact ha.2 (edge_unique hP hx hne (hu hb) ha.1 hxb hyb hxa hya ▸ hb)

theorem count_good_edges (hP : IsPolytope P) (hd : faceRank P = d+1)
    (hx : x ∈ P.extremePoints ℝ) (hu : U ⊆ layer P 2) :
    d ≤ (incident U x).ncard + (above P {x} 2 \ U).ncard := by
  have h := covers hP ((isFace_singleton_iff hP).mpr hx)
  rw [hd, faceRank_singleton, show 1+1 = 2 from rfl] at h
  have hf := above_fin hP {x} 2
  have he := ncard_inter_add_ncard_sdiff_eq_ncard _ U hf
  have hsub : above P {x} 2 ∩ U ⊆ incident U x := fun _ e => ⟨e.2, e.1.2 rfl⟩
  have := ncard_le_ncard hsub ((layer_fin hP _).subset ((incident_sub U x).trans hu))
  omega

/-- Vertices incident with more than half the dimension in deleted edges. -/
def bad (P : Set E) (U : Set (Set E)) (d : ℕ) :=
  {x ∈ P.extremePoints ℝ | d < 2 * (incident U x).ncard}

theorem bad_count (hP : IsPolytope P) (hd : 3 ≤ d) (hu : U ⊆ layer P 2)
    (hs : U.ncard < bound d 1) : (bad P U d).ncard < d := by
  have hf := hP.extremePoints_finite.subset (show bad P U d ⊆ _ from fun _ h => h.1)
  have he (A) (ha : A ∈ U) : {x ∈ bad P U d | x ∈ A}.ncard ≤ 2 := by
    have hA := isEdge_of_layer (hu ha)
    have hp := hP.of_isFace hA.1
    have hl := isSimplex_of_affineDim_le_one hp hA.2.2.le
    have he := (isSimplex_iff_ncard_extremePoints hp).mp hl
    rw [← (hu ha).2, ← he]
    exact ncard_le_ncard (fun _ h => (mem_extremePoints_face hA.1).mpr ⟨h.1.1, h.2⟩)
      hp.extremePoints_finite
  have h₁ (x) (hx : x ∈ bad P U d) : d/2 + 1 ≤ (incident U x).ncard := by
    have := hx.2
    omega
  have h₂ := double_count hf ((layer_fin hP _).subset hu) (fun x A => x ∈ A) h₁ he
  by_contra! hn
  have h₃ := (Nat.mul_le_mul_right _ hn).trans h₂
  unfold bound at hs
  split at hs
  · rename_i h
    subst d
    omega
  by_cases h : d = 4
  · subst d
    omega
  have h₄ : d * (d+1) ≤ d * (d/2 + 1) * 2 := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have : U.ncard + 3 ≤ 2*d := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d by omega)
  nlinarith

end TopComb.SkeletonConnectivity
