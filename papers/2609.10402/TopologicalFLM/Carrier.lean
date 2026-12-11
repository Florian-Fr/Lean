module

public import TopologicalFLM.Simplex
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

/-!
# A continuous equivariant carrier from a closed cover

Each active row at a point requires that the probability vector be supported
on columns with entry one. This pointwise condition has a continuous
equivariant solution by partitions of unity.
-/

noncomputable section
open Finset Set
namespace TopologicalFLM
open TopComb
variable {X I J : Type*} [TopologicalSpace X] [NormalSpace X] [Fintype I] [Fintype J]

/-- A continuous map to the paired region at threshold one. -/
theorem exists_carrier (A : PairedMatrix I J) (τ : C(X, X)) (hτ : Function.Involutive τ)
    (F : I → Set X) (hc : ∀ i, IsClosed (F i)) (hcover : ∀ x, ∃ i, x ∈ F i)
    (hperm : ∀ i x, x ∈ F i → τ x ∈ F (A.r i))
    (hv : ∀ x, ∃ j, ∀ i, x ∈ F i → A.B i j = 1) :
    ∃ u : C(X, A.region 1), ∀ x, u (τ x) = A.swap 1 (u x) := by
  classical
  let U (j : J) := {x | ∀ i, x ∈ F i → A.B i j = 1}
  have ho (j : J) : IsOpen (U j) := by
    have he : U j = ⋂ i, {x | x ∈ F i → A.B i j = 1} := by ext; simp [U]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    by_cases h : A.B i j = 1
    · simp [h]
    · simpa [h, Set.compl_def] using (hc i).isOpen_compl
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := Set.univ) isClosed_univ U ho (locallyFinite_of_finite _)
    (fun x _ => Set.mem_iUnion.mpr (hv x))
  have hf1 (x : X) : ∑ j, f j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (Set.mem_univ x)
  have hf0 (x : X) (i : I) (j : J) (hx : x ∈ F i) (h : A.B i j ≠ 1) : f j x = 0 := by
    by_contra hn
    exact h (hf j (subset_tsupport _ hn) i hx)
  let w (x : X) (j : J) := (f j x + f (A.s j) (τ x)) / 2
  have hw (x : X) : w x ∈ simplex J := by
    refine ⟨fun j => div_nonneg (add_nonneg (f.nonneg j x) (f.nonneg _ _)) zero_le_two, ?_⟩
    simp only [w, ← sum_div, sum_add_distrib]
    rw [Equiv.sum_comp A.s (fun j => f j (τ x)), hf1, hf1]
    norm_num
  have hscore (x : X) (i : I) (hx : x ∈ F i) : row A.B (w x) i = 1 := by
    rw [row, ← (hw x).2]
    apply sum_congr rfl
    intro j _
    by_cases h : A.B i j = 1
    · rw [h, one_mul]
    have hr : A.B (A.r i) (A.s j) ≠ 1 := by simpa only [A.neg_col, A.neg_row, neg_neg] using h
    simp [w, hf0 x i j hx h, hf0 (τ x) (A.r i) (A.s j) (hperm i x hx) hr]
  have hw' (x : X) : w x ∈ A.region 1 := by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨hw x, i, (hscore x i hi).ge⟩
  have hwc : Continuous w := by
    apply continuous_pi
    intro j
    exact ((f j).continuous.add ((f (A.s j)).continuous.comp τ.continuous)).div_const 2
  refine ⟨⟨fun x => ⟨w x, hw' x⟩, hwc.subtype_mk _⟩, fun x => Subtype.ext ?_⟩
  funext j
  change w (τ x) j = w x (A.s j)
  simp only [w, hτ x, A.ss j, add_comm]

end TopologicalFLM
