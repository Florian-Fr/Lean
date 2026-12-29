module

public import TopComb.RayCaratheodory.Geometry
public import TopComb.RayCaratheodory.Multiplicity
public import TopComb.RayCaratheodory.Plane

@[expose] public section

/-!
# Vertex sets of colourful simplices

For disjoint colour classes each labelled selection determines a set
meeting each colour exactly once, and this conversion preserves the
number of distinct covering selections.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

variable [Fintype ι]

/-- A set of vertices meeting each colour exactly once and covering zero. -/
def Colourful (A : ι → Finset E) (S : Finset E) : Prop :=
  S ⊆ univ.biUnion A ∧ (∀ i, #(S ∩ A i) = 1) ∧ (0 : E) ∈ convexHull ℝ (S : Set E)

/-- The class labels separate the points as sets. -/
def Separated (A : ι → Finset E) : Prop := Pairwise fun i j => Disjoint (A i) (A j)

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma Separated.one (dis : Separated A) {f : ι → E} (m : ∀ i, f i ∈ A i) (i : ι) :
    univ.image f ∩ A i = {f i} := by
  ext x
  rw [mem_inter, mem_image, mem_singleton]
  constructor
  · rintro ⟨⟨j, _, rfl⟩, h⟩
    by_cases e : j = i
    · rw [e]
    · exact (disjoint_left.mp (dis e) (m j) h).elim
  · rintro rfl
    exact ⟨⟨i, mem_univ _, rfl⟩, m i⟩

lemma Covers.colourful {f : ι → E} (h : Covers A f) (dis : Separated A) :
    Colourful A (univ.image f) := by
  refine ⟨?_, fun i => by rw [dis.one h.1 i, card_singleton], ?_⟩
  · intro x m
    obtain ⟨i, a, rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨i, a, h.1 i⟩
  · simpa using h.2

/-- Forgetting labels preserves the full number of solutions. -/
theorem Separated.card (dis : Separated A) :
    #((solutions A).image (fun f => univ.image f)) = #(solutions A) := by
  apply card_image_of_injOn
  intro f mf g mg eq
  have a : ∀ i, f i ∈ A i := Fintype.mem_piFinset.mp (mem_filter.mp mf).1
  have b : ∀ i, g i ∈ A i := Fintype.mem_piFinset.mp (mem_filter.mp mg).1
  ext i
  exact singleton_injective
    (((dis.one a i).symm.trans (congrArg (· ∩ A i) eq)).trans (dis.one b i))

variable [FiniteDimensional ℝ E]

/-- Theorem 1.3 for sets of vertices. -/
theorem ray_sets (count : Fintype.card ι = finrank ℝ E + 1)
    (ne : ∀ i, (A i).Nonempty) (dis : Separated A) (h : Rays A) :
    ∃ S, Colourful A S := by
  obtain ⟨_, f⟩ := ray_theorem count ne h
  exact ⟨_, f.colourful dis⟩

/-- Theorem 1.4 for sets of vertices. -/
theorem half_space_sets [Fintype κ] (count : Fintype.card ι = Fintype.card κ + 1)
    (ne : ∀ i, (A i).Nonempty) (dis : Separated A)
    (T : Face A κ) (hs : HalfSpace A κ) : ∃ S, Colourful A S := by
  obtain ⟨_, f⟩ := half_space ne count T hs
  exact ⟨_, f.colourful dis⟩

/-- Theorem 1.5 for sets of vertices. -/
theorem planar_sets {F : Fin 3 → Finset Plane.Point} (ne : ∀ i, (F i).Nonempty)
    (dis : Separated F) (gp : Plane.Noncollinear F) (line : Plane.Lines F) :
    ∃ S, Colourful F S := by
  obtain ⟨_, f⟩ := Plane.planar ne gp line
  exact ⟨_, f.colourful dis⟩

end TopComb.RayCaratheodory
