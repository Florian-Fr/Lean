module

public import NeuralCodes.ChainTest
public import NeuralCodes.CellContraction
public import NeuralCodes.SkeletonCheck

/-!
# Certificates for integral chain splittings

The basis checks on rows include all faces, regardless of repetitions.
A pair of finite tables suffices to encode the relevant columns of two
linear maps, because the boundary of a simplex is supported on subfaces.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain Finsupp

/-- The family used for augmented simplicial chains. -/
def augmented (x : Rows) : Set (Finset ℕ) := {s | s = ∅ ∨ s ∈ listComplex x}

theorem augmented_down (x : Rows) :
    ∀ s ∈ augmented x, ∀ t ⊆ s, t ∈ augmented x := by
  rintro s (rfl | hs) t ht
  · exact Or.inl (Finset.subset_empty.mp ht)
  by_cases h : t = ∅
  · exact Or.inl h
  exact Or.inr (((listComplex x).isRelLowerSet_faces hs).2 ht
    (Finset.nonempty_iff_ne_empty.mpr h))

theorem augmented_eq (x : Rows) :
    (↑(wordSet ([] :: codeFaces x)) : Set (Finset ℕ)) = augmented x := by
  ext s
  simp only [Finset.mem_coe, wordSet, List.mem_toFinset, List.map_cons, List.mem_cons,
    List.mem_map, List.toFinset_nil]
  exact or_congr Iff.rfl mem_codeFaces_iff.symm

private theorem pass_iff (k : ℕ) (x : Rows) (t : Table × Table) :
    Pass k x t ↔ ∀ s ∈ faces (augmented x) (k + 1),
      supp ℤ (augmented x) (k + 2) (linear t.1 (single s 1)) ∧
      bd ℤ (linear t.1 (single s 1)) + linear t.2 (bd ℤ (single s 1)) = single s 1 := by
  simp only [Pass, augmented_eq, value_append, value_boundary, value_apply, value_cons,
    value_nil, add_zero, sign, ite_true]
  constructor
  · rintro h s ⟨he | hs, hc⟩
    · simp [he] at hc
    obtain ⟨l, hl, rfl⟩ := mem_codeFaces_iff.mp hs
    exact h l hl hc
  intro h s hs hc
  exact h s.toFinset ⟨Or.inr (mem_codeFaces_iff.mpr ⟨s, hs, rfl⟩), hc⟩

/-- A splitting exists precisely when a pair of finite tables passes the test. -/
theorem splitting_iff (k : ℕ) (x : Rows) :
    Splitting (augmented x) k ↔ ∃ t, Pass k x t := by
  constructor
  · rintro ⟨H, L, h⟩
    let S := wordSet ([] :: codeFaces x)
    obtain ⟨t, ht⟩ := linear_exists S H
    obtain ⟨u, hu⟩ := linear_exists S L
    have ha : (↑S : Set (Finset ℕ)) = augmented x := augmented_eq x
    refine ⟨(t, u), (pass_iff k x (t, u)).mpr ?_⟩
    intro s hs
    have hm : s ∈ S := by rw [← Finset.mem_coe, ha]; exact hs.1
    have e : linear u (bd ℤ (single s 1)) = L (bd ℤ (single s 1)) := by
      rw [bd_single_one, bdFace, map_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv : s.erase v ∈ S := by
        rw [← Finset.mem_coe, ha]
        exact augmented_down x s hs.1 _ (Finset.erase_subset _ _)
      rw [map_smul, map_smul, hu _ hv]
    dsimp only
    rw [ht _ hm, e]
    exact h _ hs
  rintro ⟨t, ht⟩
  exact ⟨_, _, (pass_iff k x t).mp ht⟩

end NeuralCodes.Cells
