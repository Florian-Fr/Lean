module

public import TopComb.SkeletonConnectivity.NormalDimension
public import TopComb.SkeletonConnectivity.Sharp

/-! # The dual graph of the skeleton of the normal fan -/

@[expose] public section

namespace TopComb.SkeletonConnectivity
open Set Convex Polytopes Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set E} {d k j : ℕ}

/-- Cones of dimension `j` in the normal fan. Dimension is relative to the
lineality space, the cone at `P` itself. -/
def normalLevel (hP : IsPolytope P) (j : ℕ) :=
  {N ∈ (normalFan hP).cones |
    finrank ℝ (dualSpan N) = finrank ℝ (dualSpan (normalCone P P)) + j}

/-- The dual graph of the `j`-skeleton of the normal fan. Distinct maximal cones
of the skeleton are adjacent if they share a cone of codimension one. -/
def normalDual (hP : IsPolytope P) (j : ℕ) : SimpleGraph (normalLevel hP j) where
  Adj A B := A ≠ B ∧ ∃ H ∈ normalLevel hP (j-1), H ≤ A.val ∧ H ≤ B.val
  symm := ⟨fun _ _ h => by
    obtain ⟨hne, H, hH, hA, hB⟩ := h
    exact ⟨hne.symm, H, hH, hB, hA⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem level_iff (hP : IsPolytope P) (hp : P.Nonempty)
    (h : affineDim P = k+j) {N : PointedCone ℝ (StrongDual ℝ E)} :
    N ∈ normalLevel hP j ↔ ∃ F ∈ layer P (k+1), normalCone P F = N := by
  have he := dimension_normal hP (isFace_self P) hp
  constructor
  · rintro ⟨⟨F, hF, hn, rfl⟩, hdim⟩
    have := dimension_normal hP hF hn
    exact ⟨F, ⟨hF, by rw [faceRank_of_nonempty hn]; omega⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    have hn := nonempty_of_rank (show 0 < faceRank F by rw [hF.2]; omega)
    have := dimension_normal hP hF.1 hn
    have hf := hF.2
    rw [faceRank_of_nonempty hn] at hf
    exact ⟨⟨F, hF.1, hn, rfl⟩, by omega⟩

/-- The normal-cone correspondence on the graph in the abstract of
arXiv:0801.0939. It reverses containment and interchanges a common cover
with a common face of codimension one. -/
theorem dual_iso (hP : IsPolytope P) (hd : affineDim P = d) (hk : k < d) :
    Nonempty (skeleton P k ≃g normalDual hP (d-k)) := by
  classical
  have hp : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
    omega
  have hn {r} {A} (ha : A ∈ layer P (r+1)) : A.Nonempty :=
    nonempty_of_rank (by rw [ha.2]; omega)
  have h : affineDim P = k+(d-k) := by omega
  let f : layer P (k+1) → normalLevel hP (d-k) :=
    fun A => ⟨normalCone P A.val, (level_iff hP hp h).mpr ⟨_, A.property, rfl⟩⟩
  have hi : Function.Injective f := by
    intro A B e
    have he : normalCone P A.val = normalCone P B.val := congrArg Subtype.val e
    exact Subtype.ext (Subset.antisymm
      ((normalCone_le_normalCone_iff A.2.1.subset B.2.1 (hn B.2)).mp he.ge)
      ((normalCone_le_normalCone_iff B.2.1.subset A.2.1 (hn A.2)).mp he.le))
  have hs : Function.Surjective f := by
    rintro ⟨N, hN⟩
    obtain ⟨F, hF, rfl⟩ := (level_iff hP hp h).mp hN
    exact ⟨⟨F, hF⟩, rfl⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hi, hs⟩, ?_⟩⟩
  intro A B
  change (f A ≠ f B ∧ ∃ H ∈ normalLevel hP (d-k-1),
    H ≤ normalCone P A.val ∧ H ≤ normalCone P B.val) ↔
    A ≠ B ∧ Together P (k+1) A.val B.val
  rw [hi.ne_iff]
  refine and_congr_right fun _ => ?_
  have hr : affineDim P = k+1+(d-k-1) := by omega
  constructor
  · rintro ⟨N, hN, hA, hB⟩
    obtain ⟨H, hH, rfl⟩ := (level_iff hP hp hr).mp hN
    exact ⟨H, hH, (normalCone_le_normalCone_iff A.2.1.subset hH.1 (hn hH)).mp hA,
      (normalCone_le_normalCone_iff B.2.1.subset hH.1 (hn hH)).mp hB⟩
  · rintro ⟨H, hH, hA, hB⟩
    exact ⟨normalCone P H, (level_iff hP hp hr).mpr ⟨_, hH, rfl⟩,
      normalCone_antitone hA, normalCone_antitone hB⟩

end TopComb.SkeletonConnectivity
