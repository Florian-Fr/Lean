module

public import TopComb.GroupTheory.AdamsBasis

/-!
# Coprime Adams operations permute the irreducibles

The character pairing is preserved by the Adams group. A nonzero coefficient
of the image of a basis vector forces the target weight to be at most the
source weight. The inverse isometry forces the reverse inequality, so the image
is a single basis vector up to sign. Evaluation at the identity fixes the sign.
This argument includes non-absolutely irreducible representations.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory
open scoped Classical

namespace TopComb.BorelSmith.Adams

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

lemma expansion (x : repRing k G) :
    ∑ i ∈ (simpleBasis.repr x).support, simpleBasis.repr x i • cls i = x := by
  have h := simpleBasis.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa only [simpleBasis_apply] using h

lemma pairing_repr (i : SimpleClass k G) (x : repRing k G) :
    pairing (cls i) x = (simpleBasis.repr x i : k) * weight i := by
  conv_lhs => rw [← expansion x]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_zsmul, zsmul_eq_mul, pairing_cls_self]
  · intro j _ hji
    rw [map_zsmul, pairing_cls_zero hji.symm, smul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul, map_zero]

lemma mem_support_iff_pairing_ne {i : SimpleClass k G} {x : repRing k G} :
    i ∈ (simpleBasis.repr x).support ↔ pairing (cls i) x ≠ 0 := by
  rw [Finsupp.mem_support_iff, pairing_repr, ← Int.cast_mul, Ne, Ne, Int.cast_eq_zero,
    mul_eq_zero, or_iff_left (weight_pos i).ne']

/-- The integral squared length in the irreducible basis. -/
def normSq (x : repRing k G) : ℤ :=
  ∑ i ∈ (simpleBasis.repr x).support, (simpleBasis.repr x i) ^ 2 * weight i

lemma pairing_self (x : repRing k G) : pairing x x = (normSq x : k) := by
  conv_lhs => arg 1; rw [← expansion x]
  rw [pairing_symm, map_sum, normSq, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, pairing_symm, pairing_repr, Int.cast_mul, Int.cast_pow,
    sq, mul_assoc]

lemma weight_le_term {i : SimpleClass k G} {x : repRing k G}
    (hi : i ∈ (simpleBasis.repr x).support) :
    weight i ≤ (simpleBasis.repr x i) ^ 2 * weight i :=
  le_mul_of_one_le_left (weight_pos i).le
    ((one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs (Finsupp.mem_support_iff.mp hi)))

lemma term_le_normSq {i : SimpleClass k G} {x : repRing k G}
    (hi : i ∈ (simpleBasis.repr x).support) :
    (simpleBasis.repr x i) ^ 2 * weight i ≤ normSq x :=
  Finset.single_le_sum (f := fun j => (simpleBasis.repr x j) ^ 2 * weight j)
    (fun j _ => mul_nonneg (sq_nonneg _) (weight_pos j).le) hi

lemma eq_or_neg_of_normSq_le {i : SimpleClass k G} {x : repRing k G}
    (hi : i ∈ (simpleBasis.repr x).support) (hx : normSq x ≤ weight i) :
    x = cls i ∨ x = -cls i := by
  have hc := Finsupp.mem_support_iff.mp hi
  have he := (term_le_normSq hi).trans hx
  have hs : (simpleBasis.repr x i) ^ 2 ≤ 1 :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact he) (weight_pos i)
  have hle := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hs)
  have hsgn : simpleBasis.repr x i = 1 ∨ simpleBasis.repr x i = -1 := by omega
  have ho : ∀ j ∈ (simpleBasis.repr x).support, j = i := by
    intro j hj
    by_contra hji
    have hmem := Finset.mem_erase.mpr ⟨hji, hj⟩
    have hlt := Finset.single_le_sum (f := fun t => (simpleBasis.repr x t) ^ 2 * weight t)
      (fun t _ => mul_nonneg (sq_nonneg _) (weight_pos t).le) hmem
    have hpos := lt_of_lt_of_le (weight_pos j) ((weight_le_term hj).trans hlt)
    rw [normSq, ← Finset.add_sum_erase _ _ hi] at hx
    exact (not_lt_of_ge hx) (lt_of_le_of_lt (weight_le_term hi) (lt_add_of_pos_right _ hpos))
  have heq := expansion x
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => False.elim (hji (ho j hj)))] at heq
  rcases hsgn with h | h
  · left
    simpa only [h, one_smul] using heq.symm
  · right
    simpa only [h, neg_smul, one_smul] using heq.symm

/-- Coprime power substitution is an isometry for the character pairing. -/
theorem pairing_adamsUnit (a : AdamsUnits G) (x y : repRing k G) :
    pairing (adamsUnit a x) (adamsUnit a y) = pairing x y := by
  change pairing (adams a.val.val x) (adams a.val.val y) = _
  apply congrArg ((Nat.card G : k)⁻¹ * ·)
  exact Fintype.sum_equiv (powCoprime (ZMod.val_coe_unit_coprime a).symm) _ _
    fun g => by rw [character_adams, character_adams, inv_pow, powCoprime_apply]

lemma normSq_adamsUnit_cls (a : AdamsUnits G) (i : SimpleClass k G) :
    normSq (adamsUnit a (cls i)) = weight i := by
  apply Int.cast_injective (α := k)
  rw [← pairing_self, pairing_adamsUnit, pairing_cls_self]

lemma support_adamsUnit_inv {a : AdamsUnits G} {i j : SimpleClass k G}
    (h : j ∈ (simpleBasis.repr (adamsUnit a (cls i))).support) :
    i ∈ (simpleBasis.repr (adamsUnit a⁻¹ (cls j))).support := by
  rw [mem_support_iff_pairing_ne, pairing_symm, ← pairing_adamsUnit a, ← adamsUnit_mul,
    mul_inv_cancel, adamsUnit_one]
  exact mem_support_iff_pairing_ne.mp h

/-- The image of a simple class is a simple class, over every field of characteristic zero. -/
theorem adamsUnit_simple (a : AdamsUnits G) (i : SimpleClass k G) :
    ∃ j : SimpleClass k G, adamsUnit a (cls i) = cls j := by
  have hne : (simpleBasis.repr (adamsUnit a (cls i))).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, LinearEquiv.map_ne_zero_iff]
    intro hz
    have h := normSq_adamsUnit_cls a i
    rw [hz, normSq, map_zero, Finsupp.support_zero, Finset.sum_empty] at h
    exact (weight_pos i).ne h
  obtain ⟨j, hj⟩ := hne
  have hi := support_adamsUnit_inv hj
  have hle := (weight_le_term hi).trans (term_le_normSq hi)
  rw [normSq_adamsUnit_cls] at hle
  refine ⟨j, ?_⟩
  rcases eq_or_neg_of_normSq_le hj (by rw [normSq_adamsUnit_cls]; exact hle) with h | h
  · exact h
  · obtain ⟨d, hd, hdi⟩ := exists_pos_degree i
    obtain ⟨e, he, hej⟩ := exists_pos_degree j
    have hv := congrArg (fun t => repRingCharacter k G t 1) h
    change repRingCharacter k G (adams a.val.val (cls i)) 1 =
      repRingCharacter k G (-cls j) 1 at hv
    rw [character_adams, one_pow, map_neg, Pi.neg_apply, hdi, hej] at hv
    have hz : ((d + e : ℕ) : k) = 0 := by rw [Nat.cast_add, hv, neg_add_cancel]
    exact False.elim ((Nat.cast_ne_zero.mpr (add_pos hd he).ne') hz)

end TopComb.BorelSmith.Adams
