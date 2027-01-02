module

public import TopComb.Leray.LinkLerayDimension
public import TopComb.Leray.Wegner

/-!
# The dimension of a convex set and the link-Leray dimension

* `setDim A`: the dimension of the affine hull of a set `A` in a real vector space, with the value
  `-1` for the empty set. It is monotone (`setDim_mono`), and `n` affinely independent points give
  the lower bound `n - 1` (`card_sub_one_le_setDim`).
* `linkLerayDim_nerveFaces_le_setDim`: in the nerve of finitely many convex sets, the link-Leray
  dimension of a set `W` of indices is at most the dimension of the intersection of the sets `U i`
  with `i ∈ W`. The link of a face `W` is the nerve of the intersections of the other sets with
  `⋂ i ∈ W, U i`, a family of convex sets in the affine hull of this intersection.
-/

@[expose] public section

noncomputable section

open Module TopComb.Leray

namespace TopComb

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The dimension of a set `A`: the dimension of its affine hull, and `-1` for the empty set. -/
def setDim (A : Set E) : ℤ :=
  open Classical in if A.Nonempty then (finrank ℝ (vectorSpan ℝ A) : ℤ) else -1

theorem setDim_of_nonempty {A : Set E} (h : A.Nonempty) :
    setDim A = (finrank ℝ (vectorSpan ℝ A) : ℤ) := ite_eq_left h

@[simp] theorem setDim_empty : setDim (∅ : Set E) = -1 := ite_eq_right (by simp)

theorem setDim_nonneg {A : Set E} (h : A.Nonempty) : 0 ≤ setDim A := by
  rw [setDim_of_nonempty h]; exact Int.natCast_nonneg _

theorem neg_one_le_setDim (A : Set E) : -1 ≤ setDim A := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · exact setDim_empty.ge
  · exact (by norm_num : (-1 : ℤ) ≤ 0).trans (setDim_nonneg h)

theorem setDim_nonneg_iff {A : Set E} : 0 ≤ setDim A ↔ A.Nonempty := by
  refine ⟨fun h => ?_, setDim_nonneg⟩
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  rw [setDim_empty] at h
  norm_num at h

variable [FiniteDimensional ℝ E]

theorem setDim_mono {A B : Set E} (h : A ⊆ B) : setDim A ≤ setDim B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [setDim_empty]; exact neg_one_le_setDim B
  · rw [setDim_of_nonempty hA, setDim_of_nonempty (hA.mono h)]
    exact_mod_cast Submodule.finrank_mono (vectorSpan_mono ℝ h)

theorem setDim_le_finrank (A : Set E) : setDim A ≤ finrank ℝ E := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [setDim_empty]; omega
  · rw [setDim_of_nonempty hA]
    exact_mod_cast Submodule.finrank_le _

/-- A set that contains `n` affinely independent points has dimension at least `n - 1`. -/
theorem card_sub_one_le_setDim {A : Set E} {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    (h : (T : Set E) ⊆ A) : (T.card : ℤ) - 1 ≤ setDim A := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using neg_one_le_setDim A
  · have h1 := hT.finrank_vectorSpan (n := T.card - 1)
      (by rw [Fintype.card_coe]; have := hne.card_pos; omega)
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h1
    refine le_trans ?_ (setDim_mono h)
    rw [setDim_of_nonempty (Finset.coe_nonempty.2 hne), h1]
    omega

/-- **The dimension of an intersection of convex sets** is at least the link-Leray dimension of the
subfamily in the nerve of the family. -/
theorem linkLerayDim_nerveFaces_le_setDim (R : Type*) [CommRing R] {ι : Type*} [Finite ι]
    [LinearOrder ι] {U : ι → Set E} (hU : ∀ i, Convex ℝ (U i)) (W : Finset ι) :
    linkLerayDim R (nerveFaces U) W ≤ setDim (⋂ i ∈ W, U i) := by
  by_cases hW : W ∈ nerveFaces U
  swap
  · rw [linkLerayDim_of_notMem hW]; exact neg_one_le_setDim _
  obtain ⟨p, hp⟩ := mem_nerveFaces.1 hW
  set K : Set E := ⋂ i ∈ W, U i with hKdef
  have hK : Convex ℝ K := convex_iInter₂ fun i _ => hU i
  rw [setDim_of_nonempty ⟨p, hp⟩, linkLerayDim_le_iff hW]
  -- the intersections of the other sets with `K`, in the direction of the affine hull of `K`
  let T (i : ι) : Set (vectorSpan ℝ K) := {x | i ∉ W ∧ (x : E) + p ∈ U i ∩ K}
  have hT (i : ι) : Convex ℝ (T i) := by
    rintro x ⟨hi, hx⟩ y ⟨-, hy⟩ a b ha hb hab
    refine ⟨hi, ?_⟩
    have h := ((hU i).inter hK) hx hy ha hb hab
    have he : ((a • x + b • y : vectorSpan ℝ K) : E) + p =
        a • ((x : E) + p) + b • ((y : E) + p) := by
      have : p = (a + b) • p := by rw [hab, one_smul]
      nth_rw 1 [this]
      push_cast
      module
    rwa [he]
  have hlink : link (nerveFaces U) W = nerveFaces T := by
    ext s
    rw [mem_link, mem_nerveFaces, mem_nerveFaces]
    constructor
    · rintro ⟨hd, y, hy⟩
      rw [Set.mem_iInter₂] at hy
      have hyK : y ∈ K := Set.mem_iInter₂.2 fun i hi => hy i (Finset.mem_union_right _ hi)
      refine ⟨⟨y - p, vsub_mem_vectorSpan ℝ hyK hp⟩, Set.mem_iInter₂.2 fun i hi => ?_⟩
      refine ⟨Finset.disjoint_left.1 hd hi, ?_⟩
      rw [sub_add_cancel]
      exact ⟨hy i (Finset.mem_union_left _ hi), hyK⟩
    · rintro ⟨x, hx⟩
      rw [Set.mem_iInter₂] at hx
      refine ⟨Finset.disjoint_left.2 fun i hi => (hx i hi).1, ?_⟩
      rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · rw [Finset.empty_union]; exact ⟨p, hp⟩
      · refine ⟨(x : E) + p, Set.mem_iInter₂.2 fun i hi => ?_⟩
        rcases Finset.mem_union.1 hi with hi | hi
        · exact (hx i hi).2.1
        · exact Set.mem_iInter₂.1 (hx j hj).2.2 i hi
  rw [hlink]
  exact isLeray_nerveFaces_of_convex R hT

end TopComb
