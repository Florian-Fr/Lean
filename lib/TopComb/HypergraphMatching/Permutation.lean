module

public import TopComb.HypergraphMatching.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

/-! # Counting permuted blocks of a partition

The averaging argument in Lemma 3.1 of arXiv:1107.5544 uses permutations
of the ground set. Every subset of a given size occurs equally often.
-/

@[expose] public section
noncomputable section
namespace TopComb.HypergraphMatching

open Finset Equiv

variable {α : Type*} [DecidableEq α] {V A B : Finset α}

/-- The image of an edge under a permutation of the ground set. -/
def move (V : Finset α) (A : Finset α) (σ : Perm V) : Finset α :=
  A.map (Perm.ofSubtype σ).toEmbedding

theorem move_subset (h : A ⊆ V) (σ : Perm V) : move V A σ ⊆ V := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  change Perm.ofSubtype σ a ∈ V
  rw [Perm.ofSubtype_apply_of_mem σ (h ha)]
  exact Subtype.property _

private theorem move_mul (A : Finset α) (σ τ : Perm V) :
    move V A (σ * τ) = move V (move V A τ) σ := by
  rw [move,map_mul,move,move,map_map]
  rfl

private theorem transitive (ha : A ⊆ V) (hb : B ⊆ V) (he : #A = #B) :
    ∃ σ : Perm V, move V A σ = B := by
  let X := A.subtype (· ∈ V)
  let Y := B.subtype (· ∈ V)
  have hc : #X = #Y := by
    simp only [X,Y,card_subtype,filter_true_of_mem (fun _ h => ha h),
      filter_true_of_mem (fun _ h => hb h),he]
  let e : X ≃ Y := Fintype.equivOfCardEq (by simpa using hc)
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ (by rw [move,card_map,he])⟩
  intro x hx
  obtain ⟨a,ha',rfl⟩ := mem_map.mp hx
  change Perm.ofSubtype e.extendSubtype a ∈ B
  rw [Perm.ofSubtype_apply_of_mem _ (ha ha')]
  exact mem_subtype.mp (e.extendSubtype_mem ⟨a,ha ha'⟩ (mem_subtype.mpr ha'))

private theorem equal_fibers (ha : A ⊆ V) (hb : B ⊆ V) (he : #A = #B) :
    #{σ : Perm V | move V A σ = B} = #{σ : Perm V | move V A σ = A} := by
  obtain ⟨τ,hτ⟩ := transitive ha hb he
  symm
  apply card_bij' (fun σ _ => τ * σ) (fun σ _ => τ⁻¹ * σ)
  · intro σ hσ
    simp only [mem_filter,mem_univ,true_and] at hσ ⊢
    rw [move_mul,hσ,hτ]
  · intro σ hσ
    simp only [mem_filter,mem_univ,true_and] at hσ ⊢
    rw [move_mul,hσ,← hτ,← move_mul,inv_mul_cancel,move,map_one]
    ext x; simp; rfl
  · exact fun _ _ => inv_mul_cancel_left _ _
  exact fun _ _ => mul_inv_cancel_left _ _

theorem count_move {F : Finset (Finset α)} {k : ℕ}
    (ha : A ⊆ V) (hc : #A = k) (h : Uniform V k F) :
    #{σ : Perm V | move V A σ ∈ F} * (#V).choose k = #F * Fintype.card (Perm V) := by
  let c := #{σ : Perm V | move V A σ = A}
  have hcount (G : Finset (Finset α)) (hG : Uniform V k G) :
      #{σ : Perm V | move V A σ ∈ G} = #G * c := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat (fun b hb => equal_fibers ha (hG b hb).1 (hc.trans (hG b hb).2.symm))
  have hall : Fintype.card (Perm V) = (#V).choose k * c := by
    have he := hcount (V.powersetCard k) (fun _ h => mem_powersetCard.mp h)
    rw [filter_true_of_mem (fun σ _ => mem_powersetCard.mpr
      ⟨move_subset ha σ,(card_map _).trans hc⟩),card_univ,card_powersetCard] at he
    exact he
  rw [hcount F h,hall,mul_assoc,mul_comm c]

end TopComb.HypergraphMatching
