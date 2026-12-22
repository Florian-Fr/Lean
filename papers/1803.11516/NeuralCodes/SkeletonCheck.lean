module

public import NeuralCodes.ChainLists

/-!
# Comparing the skeleta of complexes given by lists

A face of a generated complex is represented by a nonempty sublist of at least
one row. Two finite traversals thus suffice to compare the faces through any
fixed dimension. Repeated vertices do not affect the size test.
-/

@[expose] public section

namespace NeuralCodes.Cells

open Primrec

/-- A size bound on generators is inherited by every face. -/
theorem face_bound (y : Rows) (k : ℕ) (hy : sparseLists k y) (s : Finset ℕ)
    (hs : s ∈ listComplex y) : s.card ≤ k := by
  obtain ⟨_, t, ht, hst⟩ := mem_downClosure.mp hs
  exact (Finset.card_le_card hst).trans (hy t ht)

/-- Every list of generators gives a finite set of faces. -/
theorem faces_finite (y : Rows) : (listComplex y).faces.Finite := by
  refine (wordSet (codeFaces y)).finite_toSet.subset ?_
  intro s hs
  exact List.mem_toFinset.mpr (List.mem_map.mpr (mem_codeFaces_iff.mp hs))

private theorem included (k : ℕ) : PrimrecRel fun y x : Rows =>
    ∀ s : Finset ℕ, s.card ≤ k → s ∈ listComplex y → s ∈ listComplex x := by
  have hm : PrimrecRel (fun (t : List ℕ) (x : Rows) => t.toFinset ∈ listComplex x) :=
    (primrec_same.exists_mem_list.comp (primrec_codeFaces.comp snd) fst).primrecRel.of_eq
      fun _ _ => mem_codeFaces_iff.symm
  have hc : PrimrecRel (fun (t : List ℕ) (x : Rows) =>
      t.toFinset.card ≤ k → t.toFinset ∈ listComplex x) :=
    ((nat_le.comp (face_card_prim.comp fst) (const k)).not.or (hm.comp fst snd)).primrecRel.of_eq
      fun _ _ => imp_iff_not_or.symm
  refine (hc.forall_mem_list.comp (primrec_codeFaces.comp fst) snd).primrecRel.of_eq
    fun y x => ?_
  constructor
  · intro h s hk hs
    obtain ⟨t, ht, rfl⟩ := mem_codeFaces_iff.mp hs
    exact h t ht hk
  intro h t ht hk
  exact h _ hk (mem_codeFaces_iff.mpr ⟨t, ht, rfl⟩)

/-- Checking agreement through a fixed number of vertices per face is primitive recursive. -/
theorem skeleton_le_prim (k : ℕ) : PrimrecRel (fun y x : Rows =>
    ∀ s : Finset ℕ, s.card ≤ k → (s ∈ listComplex y ↔ s ∈ listComplex x)) := by
  have h := included k
  refine ((h.comp fst snd).and (h.comp snd fst)).primrecRel.of_eq fun y x => ?_
  exact ⟨fun ⟨ha, hb⟩ s hs => ⟨ha s hs, hb s hs⟩,
    fun he => ⟨fun s hs => (he s hs).mp, fun s hs => (he s hs).mpr⟩⟩

/-- Agreement of the two-dimensional skeleta. -/
theorem skeleton_prim : PrimrecRel (fun y x : Rows =>
    ∀ s : Finset ℕ, s.card ≤ 3 → (s ∈ listComplex y ↔ s ∈ listComplex x)) :=
  skeleton_le_prim 3

end NeuralCodes.Cells
