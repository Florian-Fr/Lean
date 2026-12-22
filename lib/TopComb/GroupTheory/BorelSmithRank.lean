module

public import TopComb.GroupTheory.BorelSmith
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The rank of the Borel–Smith group

The plane relation recovers the value at every subgroup with noncyclic abelianization
from values at smaller subgroups. Conversely, for each subgroup T with cyclic abelianization
use the function taking value [G:K] if T ≤ K and zero otherwise. The image of T in every
plane quotient of K lies on a line. This gives the plane relation. Summing over conjugates
and multiplying by four gives a Borel–Smith function. The resulting evaluation matrix is
triangular with nonzero diagonal.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Subgroup
open scoped Classical Pointwise

variable {G : Type*} [Group G]

/-- Evaluation on a set of conjugacy classes. -/
def evaluate (M : Submodule ℤ (Subgroup G → ℤ)) (s : Set (OrbitType G)) :
    M →ₗ[ℤ] (s → ℤ) where
  toFun f o := f.val o.val.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Finite G]

/-- A triangular family of subgroup functions gives a lower bound for the rank. -/
theorem card_le_rank_of_triangular (M : Submodule ℤ (Subgroup G → ℤ))
    (s : Set (OrbitType G)) (v : s → M)
    (diag : ∀ i, (v i).val i.val.out ≠ 0)
    (support : ∀ i j : s, (v i).val j.val.out ≠ 0 → i.val ≤ j.val) :
    Nat.card s ≤ Module.finrank ℤ M := by
  let := Fintype.ofFinite (Subgroup G)
  have hlin : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    let t := Finset.univ.filter (fun j => g j ≠ 0)
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_minimal (s := t)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hz := congrFun (congrArg (evaluate M s) hg) j
    rw [map_sum, map_zero, Finset.sum_apply, Finset.sum_eq_single j] at hz
    · change g j • (v j).val j.val.out = (0 : ℤ) at hz
      exact mul_ne_zero (Finset.mem_filter.mp hj).2 (diag j) hz
    · intro k _ hkj
      change g k • (v k).val j.val.out = (0 : ℤ)
      by_cases hk : g k = 0
      · rw [hk, zero_smul]
      have he : (v k).val j.val.out = 0 := by
        by_contra h
        have hle : k ≤ j := support k j h
        exact hkj (le_antisymm hle (hjmin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) hle))
      rw [he, smul_zero]
    · simp
  rw [Nat.card_eq_fintype_card]
  exact hlin.fintype_card_le_finrank

variable {p : ℕ} [hp : Fact p.Prime] {K : Subgroup G} {π : K →* Plane p}

omit [Finite G] in
theorem pre_index (hπ : Function.Surjective π) (L : Subgroup (Plane p)) :
    (pre π L).index = L.index * K.index := by
  rw [pre, index_map_subtype, index_comap_of_surjective L hπ]

private theorem pre_lt (hπ : Function.Surjective π) {L : Subgroup (Plane p)}
    (hL : 1 < L.index) : pre π L < K := by
  refine lt_of_le_of_ne (map_subtype_le _) fun he => ?_
  have hind := pre_index hπ L
  rw [he, eq_comm, mul_eq_right₀ (Subgroup.index_ne_zero (H := K))] at hind
  exact hL.ne' hind

/-- A Borel–Smith function is determined on the classes with cyclic abelianization. -/
theorem evaluate_basic_injective :
    Function.Injective (evaluate (functions G) (basicClasses G)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  have h : IsBorelSmith f.val := f.property
  refine Subtype.ext (funext fun H => ?_)
  change f.val H = 0
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases hH : IsCyclic (Group.Abelianization H)
    · let o : basicClasses G := ⟨OrbitType.mk H, (mem_basicClasses H).mpr hH⟩
      exact (h.invariant (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out o.val).symm)).trans
        (congrFun hf o)
    obtain ⟨q, hq, φ, hφ⟩ := not_cyclic_abelianization_iff.mp hH
    have : Fact q.Prime := ⟨hq⟩
    have hbot : f.val (pre φ ⊥) = 0 := ih _ (pre_lt hφ (by
      rw [index_bot, card_plane]; exact one_lt_pow₀ hq.one_lt (by decide)))
    have hl (L : Line q) : f.val (pre φ L.val) = 0 :=
      ih _ (pre_lt hφ (by rw [line_index]; exact hq.one_lt))
    have e := h.plane H q φ hφ
    rw [hbot, zero_add, Finset.sum_eq_zero (fun L _ => hl L)] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hq.ne_zero)

omit [Finite G] in
private theorem le_pre_iff (T : Subgroup G) (π : K →* Plane p) (L : Subgroup (Plane p)) :
    T ≤ pre π L ↔ T ≤ K ∧ (T.subgroupOf K).map π ≤ L := by
  rw [pre, map_le_iff_le_comap]
  constructor
  · intro h
    refine ⟨h.trans (map_subtype_le _), ?_⟩
    change T.comap K.subtype ≤ _
    exact (comap_mono h).trans (comap_map_eq_self_of_injective K.subtype_injective _).le
  · rintro ⟨ht, h⟩
    exact (map_subgroupOf_eq_of_le ht).symm.le.trans (map_mono h)

omit [Finite G] in
def weight (T K : Subgroup G) : ℤ := if T ≤ K then K.index else 0

omit [Finite G] in
private theorem plane_weight (T : Subgroup G) (hc : IsCyclic (Group.Abelianization T)) :
    PlaneRelation (weight T) := by
  intro K q hq φ hφ
  by_cases ht : T ≤ K
  · let D := (T.subgroupOf K).map φ
    have hi (L : Subgroup (Plane q)) :
        weight T (pre φ L) = if D ≤ L then (L.index : ℤ) * K.index else 0 := by
      simp [weight, le_pre_iff, ht, D, pre_index hφ]
    rw [hi, show weight T K = K.index from ite_eq_left ht]
    simp_rw [hi, line_index]
    by_cases hd : D = ⊥
    · simp only [hd, bot_le, ↓reduceIte, Finset.sum_const, Finset.card_univ, card_line,
        nsmul_eq_mul, index_bot, card_plane]
      push_cast
      ring
    have hcyc : IsCyclic D := by
      let e := subgroupOfEquivOfLe ht
      have hd' := cyclic_abelianization_of_surjective e.symm.toMonoidHom e.symm.surjective hc
      let f := φ.subgroupMap (T.subgroupOf K)
      apply isCyclic_of_surjective (Group.Abelianization.lift f)
      intro y
      obtain ⟨x, rfl⟩ := φ.subgroupMap_surjective _ y
      exact ⟨Group.Abelianization.of x, Group.Abelianization.lift_apply_of f x⟩
    obtain ⟨x, hx⟩ := D.isCyclic_iff_exists_zpowers_eq.mp hcyc
    have hx1 : x ≠ 1 := fun h => hd (by rw [← hx, h, zpowers_one_eq_bot])
    obtain ⟨L, hL, huniq⟩ := unique_line hx1
    rw [ite_eq_right (mt le_bot_iff.mp hd), zero_add, Finset.sum_eq_single L, ← hx,
      zpowers_le, ite_eq_left hL]
    · exact fun J _ h => ite_eq_right fun he => h (huniq J (zpowers_le.mp (hx.le.trans he)))
    · simp
  · simp [weight, le_pre_iff, ht]


theorem index_of_isConjugate {H K : Subgroup G} (h : H.IsConjugate K) : H.index = K.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥H))
  rw [H.index_mul_card, h.card_eq, K.index_mul_card]

/-- A column of a triangular family on the basic classes. The sum is taken over all
group elements, so each conjugate is counted with multiplicity its normalizer order. -/
def column (T K : Subgroup G) : ℤ :=
  let := Fintype.ofFinite G
  4 * ∑ g : G, weight (MulAut.conj g • T) K

theorem column_mem (T : Subgroup G) (hc : IsCyclic (Group.Abelianization T)) :
    column T ∈ functions G := by
  let := Fintype.ofFinite G
  constructor
  · rintro H K ⟨x, rfl⟩
    dsimp only [column]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft x)
    intro g
    have hi := index_of_isConjugate (show H.IsConjugate (MulAut.conj x • H) from ⟨x, rfl⟩)
    simp only [weight, Equiv.coe_mulLeft, map_mul, mul_smul,
      pointwise_smul_le_pointwise_smul_iff, hi]
  · intro K p hp φ hφ
    unfold column
    have h (g : G) := plane_weight (MulAut.conj g • T)
      (cyclic_abelianization_of_surjective (Subgroup.equivSMul (MulAut.conj g) T).toMonoidHom
        (Subgroup.equivSMul (MulAut.conj g) T).surjective hc) K p φ hφ
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm (p : ℤ) 4, ← mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg (4 * ·) (Finset.sum_congr rfl fun g _ => h g)
  · intros
    unfold column
    rw [← mul_sub]
    exact dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 4) _
  · intros
    unfold column
    rw [← mul_sub]
    exact dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 4) _
  · intros
    unfold column
    rw [← mul_sub]
    exact dvd_mul_right _ _

theorem column_self (T : Subgroup G) : column T T ≠ 0 := by
  let := Fintype.ofFinite G
  apply mul_ne_zero (by decide : (4 : ℤ) ≠ 0)
  apply ne_of_gt
  refine Finset.sum_pos' (fun g _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
  · simp only [weight]
    split <;> positivity
  · simp only [weight, map_one, one_smul, le_refl, ↓reduceIte]
    exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero (H := T))

theorem column_support (T K : Subgroup G) (h : column T K ≠ 0) :
    OrbitType.mk T ≤ OrbitType.mk K := by
  let := Fintype.ofFinite G
  rw [OrbitType.mk_le_mk_iff]
  by_contra hn
  apply h
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ =>
    ite_eq_right fun he => hn ⟨g, he⟩)

/-- **Rank of the Borel–Smith group** (tom Dieck III(5.2)(i)). -/
theorem rank_functions :
    Module.finrank ℤ (functions G) = Nat.card (basicClasses G) := by
  apply le_antisymm
  · have h := LinearMap.finrank_le_finrank_of_injective (evaluate_basic_injective (G := G))
    rwa [Module.finrank_pi, ← Nat.card_eq_fintype_card] at h
  · apply card_le_rank_of_triangular (functions G) (basicClasses G)
      (fun i => ⟨column i.val.out, column_mem i.val.out i.property⟩) (fun i => column_self i.val.out)
    intro i j h
    simpa only [OrbitType.mk_out] using column_support i.val.out j.val.out h

end TopComb.BorelSmith
