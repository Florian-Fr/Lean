module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# The index of a subgroup of `ℤ^ι` given by triangular congruences

Let `ι` be a finite set with a relation `r` which is triangular with respect to a function
`N : ι → ℕ`, let `w i > 0` be integers, and `S` a subgroup of `ℤ^ι`. Suppose that `w i` divides
`s i` if `s ∈ S` and `s j = 0` for all `j ≠ i` with `r i j`, and that for each `i` there is an
element `e ∈ S` with `e i = w i` and `e j = 0` unless `r j i`. Then `S` has index `∏ w i`
(`TopComb.index_eq_prod_of_triangular`). This is the algebraic part of T. tom Dieck,
*Transformation Groups*, Proposition II(4.18).
-/

@[expose] public section

open Finset

namespace TopComb

variable {ι : Type*}

/-- The functions which vanish on `T`. -/
def vanishingOn (T : Finset ι) : AddSubgroup (ι → ℤ) where
  carrier := {z | ∀ i ∈ T, z i = 0}
  zero_mem' _ _ := rfl
  add_mem' := fun {a b} ha hb i hi ↦ by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  neg_mem' := fun {a} ha i hi ↦ by rw [Pi.neg_apply, ha i hi, neg_zero]

/-- The index of a subgroup of `ℤ^ι` with triangular generators. -/
theorem index_eq_prod_of_triangular [Fintype ι] (S : AddSubgroup (ι → ℤ)) (w : ι → ℕ)
    (r : ι → ι → Prop) (N : ι → ℕ) (hr : ∀ i j, r i j → j = i ∨ N i < N j)
    (hdvd : ∀ s ∈ S, ∀ i, (∀ j, j ≠ i → r i j → s j = 0) → (w i : ℤ) ∣ s i)
    (hex : ∀ i, ∃ e ∈ S, e i = w i ∧ ∀ j, ¬ r j i → e j = 0) :
    S.index = ∏ i, w i := by
  classical
  suffices h : ∀ (k : ℕ) (T : Finset ι), #T = k → (∀ i ∈ T, ∀ j, r i j → j ∈ T) →
      (S ⊔ vanishingOn T).index = ∏ i ∈ T, w i by
    have h1 := h _ univ rfl fun _ _ _ _ ↦ mem_univ _
    rwa [show S ⊔ vanishingOn univ = S from sup_eq_left.2 fun z hz ↦ by
      rw [show z = 0 from funext fun i ↦ hz i (mem_univ i)]
      exact S.zero_mem] at h1
  intro k
  induction k with
  | zero =>
    intro T hT _
    obtain rfl := card_eq_zero.1 hT
    rw [prod_empty, AddSubgroup.index_eq_one, eq_top_iff]
    exact fun z _ ↦ le_sup_right (a := S) fun i hi ↦ absurd hi (notMem_empty i)
  | succ k ih =>
    intro T hT hup
    -- an element of `T` which is minimal with respect to `N`
    obtain ⟨i, hi, hmin⟩ := T.exists_min_image N (card_pos.1 (by omega))
    let T' := T.erase i
    have hT' : #T' = k := by rw [card_erase_of_mem hi, hT, Nat.add_sub_cancel]
    have hup' : ∀ a ∈ T', ∀ j, r a j → j ∈ T' := fun a ha j hj ↦ by
      refine mem_erase.2 ⟨?_, hup a (mem_of_mem_erase ha) j hj⟩
      rintro rfl
      rcases hr a j hj with h | h
      · exact (ne_of_mem_erase ha) h.symm
      · exact (hmin a (mem_of_mem_erase ha)).not_gt h
    have hle : S ⊔ vanishingOn T ≤ S ⊔ vanishingOn T' :=
      sup_le_sup_left (fun z hz j hj ↦ hz j (mem_of_mem_erase hj)) S
    have hsup : S ⊔ vanishingOn T' = (S ⊔ vanishingOn T) ⊔ vanishingOn T' := by
      refine le_antisymm (sup_le_sup_right le_sup_left _) (sup_le hle le_sup_right)
    obtain ⟨e, he, hei, hej⟩ := hex i
    have hev : e ∈ vanishingOn T' := fun j hj ↦ hej j fun h ↦ by
      rcases hr j i h with h' | h'
      · exact (ne_of_mem_erase hj) h'.symm
      · exact (hmin j (mem_of_mem_erase hj)).not_gt h'
    -- the evaluation at `i` on the functions vanishing on `T'`
    let ev : vanishingOn T' →+ ℤ := (Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) i).comp
      (vanishingOn T').subtype
    have hevs : Function.Surjective ev := fun a ↦
      ⟨⟨fun j ↦ if j = i then a else 0, fun j hj ↦ ite_eq_right (ne_of_mem_erase hj)⟩,
        ite_eq_left rfl⟩
    have hker : (S ⊔ vanishingOn T).addSubgroupOf (vanishingOn T') =
        (AddSubgroup.zmultiples (w i : ℤ)).comap ev := by
      ext ⟨v, hv⟩
      rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, Int.mem_zmultiples_iff]
      change v ∈ S ⊔ vanishingOn T ↔ (w i : ℤ) ∣ v i
      constructor
      · intro h
        obtain ⟨s, hs, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 h
        have hz0 : z i = 0 := hz i hi
        rw [Pi.add_apply, hz0, add_zero]
        refine hdvd s hs i fun j hj hij ↦ ?_
        have hjT := hup i hi j hij
        have h1 := hv j (mem_erase.2 ⟨hj, hjT⟩)
        rwa [Pi.add_apply, hz j hjT, add_zero] at h1
      · rintro ⟨c, hc⟩
        refine AddSubgroup.mem_sup.2 ⟨c • e, S.zsmul_mem he c, v - c • e, fun j hj ↦ ?_,
          add_sub_cancel _ _⟩
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji
          rw [hc, hei, mul_comm, sub_self]
        · have hj' := mem_erase.2 ⟨hji, hj⟩
          rw [hv j hj', hev j hj', mul_zero, sub_zero]
    have hrel : (S ⊔ vanishingOn T).relIndex (S ⊔ vanishingOn T') = w i := by
      rw [hsup, sup_comm (S ⊔ vanishingOn T), AddSubgroup.relIndex_sup_right,
        AddSubgroup.relIndex, hker, AddSubgroup.index_comap_of_surjective _ hevs,
        Int.index_zmultiples, Int.natAbs_natCast]
    rw [← AddSubgroup.relIndex_mul_index hle, hrel, ih T' hT' hup',
      mul_prod_erase T w hi]

end TopComb
