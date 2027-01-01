module

public import TopComb.LogPath.Columns
public import TopComb.LogPath.BasisChange

/-!
# Proposition 3 of arXiv:2512.08652v2

For every criticality at least two, a star forces quadratically many
entries in any path resolution. No homogeneous change of basis makes
the differential sparser.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution
open scoped Classical

namespace TopComb.LogPath.Star

variable {n : ℕ} (P : (star n).Selection)

theorem top_injective : Function.Injective (top (n := n)) := by
  intro i j h
  have he := congrArg birth h
  simp at he
  exact Fin.ext he.1

theorem link_injective : Function.Injective (link (n := n)) := by
  intro i j h
  have he := congrArg birth h
  simp at he
  exact Fin.ext he.1

theorem early_ne_late (i : Index n) : early i ≠ late i := by
  intro h
  have he := congrArg birth h
  simp [earlyGrade,lateGrade] at he
  omega

theorem support_top (i : Index n) :
    (matrix P (unit (top i))).support =
      insert (early i) (insert (late i) (Finset.univ.image link)) := by
  have he : early i ∉ Finset.univ.image link := by simp [early,link]
  have hl : late i ∉ Finset.univ.image link := by simp [late,link]
  have hn := early_ne_late i
  rw [matrix_top,← sum_unit_support (insert (early i) _),
    Finset.sum_insert (by simp [he,hn]),Finset.sum_insert hl,
    Finset.sum_image link_injective.injOn,add_assoc]

theorem column_size (i : Index n) : size (matrix P (unit (top i))) = n+3 := by
  have he : early i ∉ Finset.univ.image link := by simp [early,link]
  have hl : late i ∉ Finset.univ.image link := by simp [late,link]
  rw [size,support_top,Finset.card_insert_of_notMem (by simp [he,early_ne_late]),
    Finset.card_insert_of_notMem hl,Finset.card_image_of_injective _ link_injective]
  simp

theorem lower_bound :
    Nat.card (star n).shape.Gen * (n+2) ≤ 4 * entries (matrix P) := by
  have h : (n+2)*(n+3) ≤ entries (matrix P) := by
    unfold entries totalOf
    let : Fintype (Label n) := Fintype.ofFinite _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.image (top (n := n)))) (by intros; exact Nat.zero_le _))
    rw [Finset.sum_image top_injective.injOn]
    simp [column_size,Index]
  rw [input_size,mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ (by omega)) h)

/-- Pairwise incomparability of nonzero terms in a given column. -/
def Separate (v : Vec (Label n)) : Prop :=
  ∀ i ∈ v.support, ∀ j ∈ v.support, birth i ≤ birth j → i = j

theorem separate_pair (i j : Label n)
    (h : ¬ birth i ≤ birth j) (k : ¬ birth j ≤ birth i) :
    Separate (unit i + unit j) := by
  intro a ha b hb
  have ha' := Finsupp.support_add ha
  have hb' := Finsupp.support_add hb
  simp [unit] at ha' hb'
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all

theorem separate : ∀ a, Separate (matrix P (unit a)) := by
  apply label_cases
  · simp [Separate]
  · simp [Separate]
  · intro i
    rw [matrix_early]
    apply separate_pair <;> simp [hubGrade,leafGrade,gap,Prod.le_def]; omega
  · intro i
    rw [matrix_late]
    apply separate_pair <;> simp [hubGrade,leafGrade,gap,Prod.le_def] <;> omega
  · intro j
    rw [matrix_link]
    apply separate_pair <;> simp [hubGrade,gap,Prod.le_def] <;> split_ifs <;> omega
  · intro i
    have hd (a : Label n) (h : a ∈ (matrix P (unit (top i))).support) : deg a = 1 := by
      simp [support_top] at h
      rcases h with rfl | rfl | ⟨j,rfl⟩ <;> simp
    intro a ha b hb
    exact positive_antichain a b ((hd a ha).trans (hd b hb).symm) (by rw [hd a ha]; decide)

theorem sparsest (e : Vec (Label n) ≃ₗ[K] Vec (Label n))
    (he : Graded deg birth e) (hf : Graded deg birth e.symm) :
    entries (matrix P) ≤
      entries (e.symm.toLinearMap.comp ((matrix P).comp e.toLinearMap)) := by
  refine entries_change he hf birth_injective positive_antichain ?_ (separate P)
  apply label_cases <;> simp

/-- A family witnessing the lower bound, minimality and optimal sparsity
in Proposition 3. The hypothesis on the basis change requires the basis
and its inverse to respect homological degree and filtration. -/
theorem path_lower_bound :
    Critical (star n) (n+2) ∧ Nat.card (star n).shape.Gen = 4*(n+2) ∧
    P.augmentation.IsFreeResolution ∧ Fewest P.total (Nat.card (Label n)) ∧
    Nat.card (star n).shape.Gen * (n+2) ≤ 4 * entries (matrix P) ∧
    ∀ e : Vec (Label n) ≃ₗ[K] Vec (Label n), Graded deg birth e → Graded deg birth e.symm →
      entries (matrix P) ≤ entries (e.symm.toLinearMap.comp ((matrix P).comp e.toLinearMap)) :=
  ⟨critical n,input_size n,P.free_resolution,minimal P,lower_bound P,sparsest P⟩

end TopComb.LogPath.Star
