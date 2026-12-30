module

public import TopComb.ShatterHelly.ExMV
public import TopComb.ShatterHelly.TopDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Betti numbers of unions and intersections of open sets

Let `U_1, …, U_n` be open subsets of a space, `U_S = ⋂_{i ∈ S} U_i` and `U^T = ⋃_{i ∈ T} U_i`.
Repeated application of the Mayer–Vietoris sequence gives, for homology over a field,

* `b_m(U^T) ≤ ∑_{∅ ≠ W ⊆ T, |W| ≤ m + 1} b_{m + 1 - |W|}(U_W)`,
* `b_q(U_S) ≤ ∑_{∅ ≠ T ⊆ S} b_{q + |T| - 1}(U^T)`,

with the finiteness of the left sides if the right sides are finite. The first inequality is the
bound given by the Čech spectral sequence of the cover of `U^T`, the second the one given by the
exact sequence of the small chains in the unions `U^T`, `T ⊆ S`.

## Main results

* `TopComb.ShatterHelly.betti_unionF_le`: the bound for unions.
* `TopComb.ShatterHelly.betti_inter_le_sum`: the bound for intersections.
-/

@[expose] public section

noncomputable section

open Finset Module

universe u

namespace TopComb.ShatterHelly

variable {X : Type u} {n : ℕ}

/-- The union `U^T` of the members of a family with indices in `T`. -/
def unionF (A : Fin n → Set X) (T : Finset (Fin n)) : Set X := ⋃ i ∈ T, A i

theorem mem_unionF {A : Fin n → Set X} {T : Finset (Fin n)} {x : X} :
    x ∈ unionF A T ↔ ∃ i ∈ T, x ∈ A i := by
  simp [unionF]

theorem isOpen_unionF [TopologicalSpace X] {A : Fin n → Set X} (hA : ∀ i, IsOpen (A i))
    (T : Finset (Fin n)) : IsOpen (unionF A T) :=
  isOpen_biUnion fun i _ => hA i

theorem isOpen_inter [TopologicalSpace X] {A : Fin n → Set X} (hA : ∀ i, IsOpen (A i))
    (S : Finset (Fin n)) : IsOpen (inter A S) := by
  rw [inter]
  exact isOpen_biInter_finset fun i _ => hA i

theorem unionF_insert (A : Fin n → Set X) (t : Fin n) (T : Finset (Fin n)) :
    unionF A (insert t T) = unionF A T ∪ A t := by
  ext x
  simp only [mem_unionF, mem_insert, Set.mem_union]
  constructor
  · rintro ⟨i, rfl | hi, hx⟩
    · exact Or.inr hx
    · exact Or.inl ⟨i, hi, hx⟩
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Or.inr hi, hx⟩
    · exact ⟨t, Or.inl rfl, hx⟩

theorem inter_insert' (A : Fin n → Set X) (t : Fin n) (T : Finset (Fin n)) :
    inter A (insert t T) = inter A T ∩ A t := by
  ext x
  simp only [mem_inter, mem_insert, Set.mem_inter_iff, forall_eq_or_imp]
  tauto

theorem unionF_singleton (A : Fin n → Set X) (t : Fin n) : unionF A {t} = A t := by
  ext x
  simp [mem_unionF]

theorem inter_singleton (A : Fin n → Set X) (t : Fin n) : inter A {t} = A t := by
  ext x
  simp [mem_inter]

theorem unionF_inter_eq (A : Fin n → Set X) (t : Fin n) (T : Finset (Fin n)) :
    unionF A T ∩ A t = unionF (fun i => A i ∩ A t) T := by
  ext x
  simp only [mem_unionF, Set.mem_inter_iff]
  tauto

theorem inter_union_eq (A : Fin n → Set X) (t : Fin n) (T : Finset (Fin n)) :
    inter A T ∪ A t = inter (fun i => A i ∪ A t) T := by
  ext x
  simp only [mem_inter, Set.mem_union]
  constructor
  · rintro (h | h) i hi
    · exact Or.inl (h i hi)
    · exact Or.inr h
  · intro h
    by_cases hx : x ∈ A t
    · exact Or.inr hx
    · exact Or.inl fun i hi => (h i hi).resolve_right hx

theorem inter_inter_eq (A : Fin n → Set X) (t : Fin n) {W : Finset (Fin n)}
    (hW : W.Nonempty) : inter (fun i => A i ∩ A t) W = inter A (insert t W) := by
  obtain ⟨w, hw⟩ := hW
  ext x
  simp only [mem_inter, Set.mem_inter_iff, mem_insert, forall_eq_or_imp]
  exact ⟨fun h => ⟨(h w hw).2, fun i hi => (h i hi).1⟩, fun h i hi => ⟨h.2 i hi, h.1⟩⟩

theorem unionF_union_eq (A : Fin n → Set X) (t : Fin n) {W : Finset (Fin n)}
    (hW : W.Nonempty) : unionF (fun i => A i ∪ A t) W = unionF A (insert t W) := by
  obtain ⟨w, hw⟩ := hW
  ext x
  simp only [mem_unionF, Set.mem_union, mem_insert]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact ⟨i, Or.inr hi, h⟩
    · exact ⟨t, Or.inl rfl, h⟩
  · rintro ⟨i, rfl | hi, h⟩
    · exact ⟨w, hw, Or.inr h⟩
    · exact ⟨i, hi, Or.inl h⟩

/-- Splitting a sum over the subsets of `insert t T` at `t`. -/
theorem sum_filter_powerset_insert {β : Type*} [AddCommMonoid β] {t : Fin n}
    {T : Finset (Fin n)} (ht : t ∉ T) (p : Finset (Fin n) → Prop) [DecidablePred p]
    (f : Finset (Fin n) → β) :
    ∑ W ∈ (insert t T).powerset with p W, f W =
      ∑ W ∈ T.powerset with p W, f W + ∑ W ∈ T.powerset with p (insert t W), f (insert t W) := by
  simp only [sum_filter]
  exact sum_powerset_insert ht _

/-- The sum over the subsets `W ⊆ T` of a term at `insert t W` splits off the term at `{t}`. -/
theorem sum_filter_insert_eq {β : Type*} [AddCommMonoid β] {t : Fin n} {T : Finset (Fin n)}
    (p : Finset (Fin n) → Prop) [DecidablePred p] (hp : p ∅) (f : Finset (Fin n) → β) :
    ∑ W ∈ T.powerset with p W, f (insert t W) =
      f {t} + ∑ W ∈ T.powerset with (W.Nonempty ∧ p W), f (insert t W) := by
  have hmem : ∅ ∈ T.powerset.filter p := mem_filter.2 ⟨empty_mem_powerset T, hp⟩
  rw [← add_sum_erase _ _ hmem]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext W
  simp only [mem_erase, mem_filter, mem_powerset, ne_eq, nonempty_iff_ne_empty]
  tauto

variable {K : Type u} [Field K] [TopologicalSpace X]

/-- **The bound for unions.** For open sets, `b_m(U^T) ≤ ∑_{∅ ≠ W ⊆ T, |W| ≤ m+1} b_{m+1-|W|}(U_W)`,
and `H_m(U^T)` is finite-dimensional if these `H_{m+1-|W|}(U_W)` are. -/
theorem betti_unionF_le (T : Finset (Fin n)) : ∀ (A : Fin n → Set X), (∀ i, IsOpen (A i)) →
    T.Nonempty → ∀ m : ℕ, (∀ W ⊆ T, W.Nonempty → W.card ≤ m + 1 →
      Module.Finite K (fieldHomology K (inter A W) (m + 1 - W.card))) →
    Module.Finite K (fieldHomology K (unionF A T) m) ∧
      betti K (unionF A T) m ≤ ∑ W ∈ T.powerset with (W.Nonempty ∧ W.card ≤ m + 1),
        betti K (inter A W) (m + 1 - W.card) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun _ _ h => absurd h (by simp)
  | insert t T ht ih =>
    intro A hA _ m hfin
    rw [sum_filter_powerset_insert ht]
    have hcard {W : Finset (Fin n)} (hW : W ⊆ T) : (insert t W).card = W.card + 1 :=
      card_insert_of_notMem fun h => ht (hW h)
    have hsplit := sum_filter_insert_eq (t := t) (T := T)
      (fun W => (insert t W).Nonempty ∧ (insert t W).card ≤ m + 1) ?_
      (fun W => betti K (inter A W) (m + 1 - W.card))
    swap
    · simp
    rw [hsplit]
    have hft : Module.Finite K (fieldHomology K (A t) m) := by
      have := hfin {t} (by simp) (by simp) (by simp)
      rwa [inter_singleton, card_singleton, Nat.add_sub_cancel] at this
    have hbt : betti K (inter A {t}) (m + 1 - ({t} : Finset (Fin n)).card) = betti K (A t) m := by
      rw [inter_singleton, card_singleton, Nat.add_sub_cancel]
    rw [hbt]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [show insert t (∅ : Finset (Fin n)) = {t} from rfl, unionF_singleton]
      refine ⟨hft, ?_⟩
      omega
    have hfinT : ∀ W ⊆ T, W.Nonempty → W.card ≤ m + 1 →
        Module.Finite K (fieldHomology K (inter A W) (m + 1 - W.card)) :=
      fun W hW => hfin W (hW.trans (subset_insert t T))
    obtain ⟨h1, h2⟩ := ih A hA hT m hfinT
    rw [unionF_insert]
    cases m with
    | zero =>
      obtain ⟨h3, h4⟩ := betti_union_le_zero (K := K) (isOpen_unionF hA T) (hA t)
      refine ⟨h3, h4.trans ?_⟩
      have : betti K (unionF A T) 0 + betti K (A t) 0 ≤ _ + (betti K (A t) 0 + 0) :=
        Nat.add_le_add h2 (Nat.le_add_right _ _)
      exact this.trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _)
    | succ m =>
      let A' : Fin n → Set X := fun i => A i ∩ A t
      have hA' : ∀ i, IsOpen (A' i) := fun i => (hA i).inter (hA t)
      have hfin' : ∀ W ⊆ T, W.Nonempty → W.card ≤ m + 1 →
          Module.Finite K (fieldHomology K (inter A' W) (m + 1 - W.card)) := by
        intro W hW hWne hWc
        have := hfin (insert t W) (insert_subset_insert t hW) (insert_nonempty t W)
          (by rw [hcard hW]; omega)
        rwa [hcard hW, show m + 1 + 1 - (W.card + 1) = m + 1 - W.card by omega,
          ← inter_inter_eq A t hWne] at this
      obtain ⟨h5, h6⟩ := ih A' hA' hT m hfin'
      have hset : unionF A T ∩ A t = unionF A' T := unionF_inter_eq A t T
      have : Module.Finite K (fieldHomology K ↥(unionF A T ∩ A t) m) := by
        rw [hset]
        exact h5
      obtain ⟨h7, h8⟩ := betti_union_le (K := K) (isOpen_unionF hA T) (hA t) m
      refine ⟨h7, h8.trans ?_⟩
      rw [hset]
      have hsum : ∑ W ∈ T.powerset with (W.Nonempty ∧ W.card ≤ m + 1),
            betti K (inter A' W) (m + 1 - W.card) ≤
          ∑ W ∈ T.powerset with (W.Nonempty ∧
              ((insert t W).Nonempty ∧ (insert t W).card ≤ m + 1 + 1)),
            betti K (inter A (insert t W)) (m + 1 + 1 - (insert t W).card) := by
        refine (sum_congr ?_ fun W hW => ?_).le
        · ext W
          simp only [mem_filter, mem_powerset, insert_nonempty, true_and]
          constructor
          · rintro ⟨hW, hne, hc⟩
            exact ⟨hW, hne, by rw [hcard hW]; omega⟩
          · rintro ⟨hW, hne, hc⟩
            exact ⟨hW, hne, by rw [hcard hW] at hc; omega⟩
        · have hW' := mem_filter.1 hW
          rw [inter_inter_eq A t hW'.2.1, hcard (mem_powerset.1 hW'.1)]
          congr 1
          omega
      omega

/-- **The bound for intersections.** For open sets, `b_q(U_S) ≤ ∑_{∅ ≠ T ⊆ S} b_{q+|T|-1}(U^T)`,
and `H_q(U_S)` is finite-dimensional if these `H_{q+|T|-1}(U^T)` are. -/
theorem betti_inter_le_sum (S : Finset (Fin n)) : ∀ (A : Fin n → Set X), (∀ i, IsOpen (A i)) →
    S.Nonempty → ∀ q : ℕ, (∀ T ⊆ S, T.Nonempty →
      Module.Finite K (fieldHomology K (unionF A T) (q + T.card - 1))) →
    Module.Finite K (fieldHomology K (inter A S) q) ∧
      betti K (inter A S) q ≤ ∑ T ∈ S.powerset with T.Nonempty,
        betti K (unionF A T) (q + T.card - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ _ h => absurd h (by simp)
  | insert s S hs ih =>
    intro A hA _ q hfin
    rw [sum_filter_powerset_insert hs]
    have hcard {T : Finset (Fin n)} (hT : T ⊆ S) : (insert s T).card = T.card + 1 :=
      card_insert_of_notMem fun h => hs (hT h)
    have hsplit := sum_filter_insert_eq (t := s) (T := S)
      (fun T => (insert s T).Nonempty) (by simp)
      (fun T => betti K (unionF A T) (q + T.card - 1))
    rw [hsplit]
    have hfs : Module.Finite K (fieldHomology K (A s) q) := by
      have := hfin {s} (by simp) (by simp)
      rwa [unionF_singleton, card_singleton, Nat.add_sub_cancel] at this
    have hbs : betti K (unionF A {s}) (q + ({s} : Finset (Fin n)).card - 1) = betti K (A s) q := by
      rw [unionF_singleton, card_singleton, Nat.add_sub_cancel]
    rw [hbs]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [show insert s (∅ : Finset (Fin n)) = {s} from rfl, inter_singleton]
      refine ⟨hfs, ?_⟩
      omega
    have hfinS : ∀ T ⊆ S, T.Nonempty →
        Module.Finite K (fieldHomology K (unionF A T) (q + T.card - 1)) :=
      fun T hT => hfin T (hT.trans (subset_insert s S))
    obtain ⟨h1, h2⟩ := ih A hA hS q hfinS
    let A' : Fin n → Set X := fun i => A i ∪ A s
    have hA' : ∀ i, IsOpen (A' i) := fun i => (hA i).union (hA s)
    have hfin' : ∀ T ⊆ S, T.Nonempty →
        Module.Finite K (fieldHomology K (unionF A' T) (q + 1 + T.card - 1)) := by
      intro T hT hTne
      have := hfin (insert s T) (insert_subset_insert s hT) (insert_nonempty s T)
      rwa [hcard hT, show q + (T.card + 1) - 1 = q + 1 + T.card - 1 by omega,
        ← unionF_union_eq A s hTne] at this
    obtain ⟨h5, h6⟩ := ih A' hA' hS (q + 1) hfin'
    have hset : inter A S ∪ A s = inter A' S := inter_union_eq A s S
    have : Module.Finite K (fieldHomology K ↥(inter A S ∪ A s) (q + 1)) := by
      rw [hset]
      exact h5
    rw [inter_insert']
    obtain ⟨h7, h8⟩ := betti_inter_le (K := K) (isOpen_inter hA S) (hA s) q
    refine ⟨h7, h8.trans ?_⟩
    rw [hset]
    have hsum : ∑ T ∈ S.powerset with T.Nonempty, betti K (unionF A' T) (q + 1 + T.card - 1) ≤
        ∑ T ∈ S.powerset with (T.Nonempty ∧ (insert s T).Nonempty),
          betti K (unionF A (insert s T)) (q + (insert s T).card - 1) := by
      refine (sum_congr ?_ fun T hT => ?_).le
      · ext T
        simp
      · have hT' := mem_filter.1 hT
        rw [unionF_union_eq A s hT'.2.1, hcard (mem_powerset.1 hT'.1)]
        congr 1
        omega
    omega

end TopComb.ShatterHelly
