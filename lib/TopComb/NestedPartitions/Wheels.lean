module

public import TopComb.DissectedWheel.Prescribe
public import TopComb.WheelPartitions.Prescribe
public import TopComb.WheelPartitions.PrescribeCobweb

/-!
# Wheel families in the nested partition theorem

The two fully disproportionate constructions supply internal vertices
of arbitrary nested partitions. The cobweb construction supplies convex
partitions for the specified one-parameter family of mass vectors.
-/

@[expose] public section

open Set MeasureTheory TopComb.ManyMeasures

namespace TopComb.NestedPartitions

/-- Theorem 1.2 in the form needed to apply Theorem 1.5. -/
theorem full_wheels {m : ℕ} (hm : 2 ≤ m) :
    Full {C : WheelPartitions.Label m → Set Plane | WheelPartitions.IsWheel C} := by
  intro μ _ hμ hb a ha hs
  obtain ⟨C,hC,he⟩ := WheelPartitions.wheel_partition hμ hb hm a ⟨ha,hs⟩
  refine ⟨C,hC,⟨fun i => (hC.1 i).1,fun i => (hC.1 i).2,?_,hC.2.1,?_⟩,he⟩
  · exact fun i => interior_of_mass hμ (hC.1 i).2 ((he i).symm ▸ ha i)
  · intro i j hij
    exact disjoint_left.mpr fun _ hp hq =>
      (hC.2.2.1 i j hij ⟨interior_subset hp,interior_subset hq⟩).2 hp

/-- The three regions in each half-plane are labeled by the triangle,
the exterior region on the right and the exterior region on the left. -/
def dissected : Family DissectedWheel.Label :=
  {C | DissectedWheel.IsDissected (C (.inl 1)) (C (.inl 2)) (C (.inr 2)) (C (.inr 1))
    (C (.inl 0)) (C (.inr 0))}

/-- Theorem 1.3 in the form needed to apply Theorem 1.5. -/
theorem full_dissected : Full dissected := by
  intro μ _ hμ hb a ha hs
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three] at hs
  obtain ⟨R,L,D,G,T,U,hp,e₁,e₂,e₃,e₄,f₁,f₂⟩ := DissectedWheel.prescribe hμ hb
    (ha (.inl 1)) (ha (.inl 2)) (ha (.inr 2)) (ha (.inr 1)) (ha (.inl 0)) (ha (.inr 0))
    (by linarith)
  refine ⟨_,?_,hp.partition,?_⟩
  · exact hp
  · rintro (i|i) <;> fin_cases i
    · exact f₁
    · exact e₁
    · exact e₂
    · exact f₂
    · exact e₄
    · exact e₃

open WheelPartitions.Cobweb

/-- The eight pieces supplied by Theorem 1.4 form a convex partition. -/
theorem cobweb_convex {μ : Measure Plane} (hμ : μ ≪ volume)
    {T E : Idx → Set Plane} (h : IsCobweb T E)
    (ht : ∀ i, 0 < μ.real (T i)) (he : ∀ i, 0 < μ.real (E i)) :
    IsConvexPartition (Sum.elim T E) := by
  have cross {i j : Idx} (hij : i ≠ j) :
      Disjoint (interior (T i)) (interior (E j)) :=
    (h.separate hij).mono (interior_mono subset_union_left) (interior_mono subset_union_right)
  constructor
  · rintro (i|i)
    · exact (h.closed i).1
    · exact (h.closed i).2
  · rintro (i|i)
    · exact (h.convex i).1
    · exact (h.convex i).2
  · rintro (i|i)
    · exact interior_of_mass hμ (h.convex i).1 (ht i)
    · exact interior_of_mass hμ (h.convex i).2 (he i)
  · rw [← h.cover]
    ext p
    simp only [mem_iUnion,mem_union,Sum.exists,Sum.elim_inl,Sum.elim_inr,exists_or]
  · rintro (i|i) (j|j) hij
    · exact (h.separate (show i ≠ j from fun e => hij (congrArg Sum.inl e))).mono
        (interior_mono subset_union_left) (interior_mono subset_union_left)
    · rcases eq_or_ne i j with rfl|hne
      · exact h.split _
      · exact cross hne
    · rcases eq_or_ne i j with rfl|hne
      · exact (h.split _).symm
      · exact (cross hne.symm).symm
    · exact (h.separate (show i ≠ j from fun e => hij (congrArg Sum.inr e))).mono
        (interior_mono subset_union_right) (interior_mono subset_union_right)

end TopComb.NestedPartitions
