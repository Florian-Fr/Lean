module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Partition matroids

Let `f : E → κ` be a map. The fibers of `f` are the classes of a partition of `E`. The partition
matroid `TopComb.MatroidGeometry.partitionMatroid f` has the subsets of `E` with at most one element
in each class as independent sets.

If `f` is surjective, then the bases are the sets with exactly one element in each class
(`isBase_partitionMatroid_iff`), the rank is the number of classes (`eRank_partitionMatroid`), and
**the cocircuits are exactly the classes** (`isCocircuit_partitionMatroid_iff`).
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {E κ : Type*} {f : E → κ} {I B C : Set E}

/-- **The partition matroid** of the classes `f ⁻¹' {i}` of a map `f`: a set is independent if it
has at most one element in each class. -/
def partitionMatroid (f : E → κ) : Matroid E := (freeOn univ).comap f

theorem partitionMatroid_ground (f : E → κ) : (partitionMatroid f).E = univ := by
  simp [partitionMatroid]

theorem indep_partitionMatroid_iff_injOn : (partitionMatroid f).Indep I ↔ InjOn f I := by
  simp [partitionMatroid]

theorem indep_partitionMatroid_iff :
    (partitionMatroid f).Indep I ↔ ∀ i, (I ∩ f ⁻¹' {i}).encard ≤ 1 := by
  simp only [indep_partitionMatroid_iff_injOn, encard_le_one_iff, mem_inter_iff, mem_preimage,
    mem_singleton_iff]
  exact ⟨fun h i a b ha hb => h ha.1 hb.1 (ha.2.trans hb.2.symm),
    fun h a ha b hb hab => h (f b) a b ⟨ha, hab⟩ ⟨hb, rfl⟩⟩

/-- The range of a transversal of the classes is a base. -/
theorem isBase_partitionMatroid_range {g : κ → E} (hg : ∀ i, f (g i) = i) :
    (partitionMatroid f).IsBase (range g) := by
  refine (indep_partitionMatroid_iff_injOn.2 ?_).isBase_of_forall_insert fun e he h => ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [hg, hg] at hij
    rw [hij]
  · refine he.2 ⟨f e, ?_⟩
    exact indep_partitionMatroid_iff_injOn.1 h (.inr ⟨f e, rfl⟩) (mem_insert _ _) (hg _)

/-- A base of a partition matroid has an element in each class. -/
theorem exists_mem_eq_of_isBase_partitionMatroid (hf : f.Surjective)
    (hB : (partitionMatroid f).IsBase B) (i : κ) : ∃ b ∈ B, f b = i := by
  by_contra! hcon
  obtain ⟨e, rfl⟩ := hf i
  refine hcon e (hB.mem_of_insert_indep (indep_partitionMatroid_iff_injOn.2 ?_)) rfl
  exact (injOn_insert fun h => hcon e h rfl).2
    ⟨indep_partitionMatroid_iff_injOn.1 hB.indep, fun ⟨b, hb, h⟩ => hcon b hb h⟩

/-- The bases of a partition matroid are the transversals of the classes. -/
theorem isBase_partitionMatroid_iff_exists (hf : f.Surjective) :
    (partitionMatroid f).IsBase B ↔ ∃ g : κ → E, (∀ i, f (g i) = i) ∧ range g = B := by
  refine ⟨fun hB => ?_, fun ⟨g, hg, h⟩ => h ▸ isBase_partitionMatroid_range hg⟩
  choose g hgB hg using exists_mem_eq_of_isBase_partitionMatroid hf hB
  exact ⟨g, hg, (isBase_partitionMatroid_range hg).eq_of_subset_isBase hB
    (range_subset_iff.2 hgB)⟩

/-- The bases of a partition matroid are the sets with exactly one element in each class. -/
theorem isBase_partitionMatroid_iff (hf : f.Surjective) :
    (partitionMatroid f).IsBase B ↔ ∀ i, ∃! b, b ∈ B ∧ f b = i := by
  rw [isBase_partitionMatroid_iff_exists hf]
  constructor
  · rintro ⟨g, hg, rfl⟩ i
    refine ⟨g i, ⟨⟨i, rfl⟩, hg i⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, h⟩
    rw [← h, hg]
  · intro h
    choose g hg hg' using h
    refine ⟨g, fun i => (hg i).2, Subset.antisymm (range_subset_iff.2 fun i => (hg i).1) ?_⟩
    exact fun b hb => ⟨f b, (hg' _ b ⟨hb, rfl⟩).symm⟩

/-- The rank of a partition matroid is the number of classes. -/
theorem eRank_partitionMatroid (hf : f.Surjective) :
    (partitionMatroid f).eRank = ENat.card κ := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  rw [← (isBase_partitionMatroid_range hg).encard_eq_eRank, ← image_univ,
    hg.injective.encard_image, encard_univ]

/-- **The cocircuits of a partition matroid are the classes.** -/
theorem isCocircuit_partitionMatroid_iff (hf : f.Surjective) :
    (partitionMatroid f).IsCocircuit C ↔ ∃ i, f ⁻¹' {i} = C := by
  have h1 : ∀ i, ∀ B, (partitionMatroid f).IsBase B → (f ⁻¹' {i} ∩ B).Nonempty := fun i B hB => by
    obtain ⟨b, hb, h⟩ := exists_mem_eq_of_isBase_partitionMatroid hf hB i
    exact ⟨b, h, hb⟩
  have h2 : ∀ {C}, (∀ B, (partitionMatroid f).IsBase B → (C ∩ B).Nonempty) →
      ∃ i, f ⁻¹' {i} ⊆ C := fun {C} hC => by
    by_contra! hcon
    choose g hg hgC using fun i => not_subset.1 (hcon i)
    obtain ⟨_, hx, ⟨i, rfl⟩⟩ := hC _ (isBase_partitionMatroid_range hg)
    exact hgC i hx
  rw [isCocircuit_iff_minimal]
  constructor
  · intro hC
    obtain ⟨i, hi⟩ := h2 hC.prop
    exact ⟨i, hi.antisymm (hC.le_of_le (h1 i) hi)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨h1 i, fun K hK hKi => ?_⟩
    obtain ⟨j, hj⟩ := h2 hK
    obtain ⟨e, rfl⟩ := hf j
    have h3 : f e = i := hKi (hj rfl)
    exact h3 ▸ hj

end TopComb.MatroidGeometry
