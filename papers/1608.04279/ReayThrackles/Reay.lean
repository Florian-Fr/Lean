module

public import PaperLib.Geometry.Convex.Tverberg
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-!
# Reay numbers

The partition property and its least cardinality, as defined in Section 2 of arXiv:1608.04279.
Points are indexed and may coincide. A partition is a function to the set of part labels.
-/

noncomputable section

open Finset

namespace ReayThrackles

variable {d r k l m n : ℕ}

/-- Every subfamily of `k` parts has intersecting convex hulls. -/
def KGood (a : Fin n → Fin d → ℝ) (P : Fin n → Fin r) (k : ℕ) : Prop :=
  ∀ K : Finset (Fin r), #K = k →
    (⋂ j ∈ K, convexHull ℝ (a '' {i | P i = j})).Nonempty

/-- Every indexed family of `n` points admits a partition into `r` parts that is `k`-good. -/
def ReayProp (d r k n : ℕ) : Prop :=
  ∀ a : Fin n → Fin d → ℝ, ∃ P : Fin n → Fin r, KGood a P k

/-- The Reay number of Section 2 of arXiv:1608.04279. -/
def T (d r k : ℕ) : ℕ := sInf {n | ReayProp d r k n}

theorem KGood.mono {a : Fin n → Fin d → ℝ} {P : Fin n → Fin r}
    (h : KGood a P l) (hkl : k ≤ l) (hlr : l ≤ r) : KGood a P k := by
  classical
  intro K hK
  obtain ⟨L, hKL, -, hL⟩ :=
    exists_subsuperset_card_eq (subset_univ K) (hK ▸ hkl) (by simpa using hlr)
  obtain ⟨x, hx⟩ := h L hL
  refine ⟨x, Set.mem_iInter₂.mpr fun j hj => ?_⟩
  exact Set.mem_iInter₂.mp hx j (hKL hj)

theorem ReayProp.mono (h : ReayProp d r k m) (hr : 1 ≤ r) (hmn : m ≤ n) :
    ReayProp d r k n := by
  classical
  intro a
  obtain ⟨P, hP⟩ := h (fun i => a (Fin.castLE hmn i))
  let Q (i : Fin n) : Fin r := if hi : i.val < m then P ⟨i.val, hi⟩ else ⟨0, hr⟩
  refine ⟨Q, fun K hK => ?_⟩
  obtain ⟨x, hx⟩ := hP K hK
  refine ⟨x, Set.mem_iInter₂.mpr fun j hj => ?_⟩
  apply convexHull_mono _ (Set.mem_iInter₂.mp hx j hj)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨Fin.castLE hmn i, by simpa [Q] using hi, rfl⟩

/-- Tverberg's theorem supplies a `k`-good partition at its usual cardinality. -/
theorem reayProp_tverberg (hr : 1 ≤ r) :
    ReayProp d r k ((r - 1) * (d + 1) + 1) := by
  classical
  intro a
  obtain ⟨S, hdisj, -, hcover, x, hx⟩ := Convex.tverberg_partition hr (f := a) (by simp)
  have hpart (i : Fin ((r - 1) * (d + 1) + 1)) : ∃ j, i ∈ S j := by
    have hi : i ∈ ⋃ j, S j := by rw [hcover]; trivial
    exact Set.mem_iUnion.mp hi
  choose P hP using hpart
  refine ⟨P, fun K _ => ⟨x, Set.mem_iInter₂.mpr fun j _ => ?_⟩⟩
  apply convexHull_mono _ (Set.mem_iInter.mp hx j)
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i, ?_, rfl⟩
  by_contra hij
  exact Set.disjoint_left.mp (hdisj hij) (hP i) hi

/-- The defining set for `T` is nonempty when there is at least one part. -/
theorem reayProp_nonempty (hr : 1 ≤ r) : {n | ReayProp d r k n}.Nonempty :=
  ⟨_, reayProp_tverberg hr⟩

theorem reayProp_T (hr : 1 ≤ r) : ReayProp d r k (T d r k) :=
  csInf_mem (reayProp_nonempty hr)

theorem T_le_of_reayProp (h : ReayProp d r k n) : T d r k ≤ n := csInf_le' h

theorem reayProp_iff (hr : 1 ≤ r) : ReayProp d r k n ↔ T d r k ≤ n :=
  ⟨T_le_of_reayProp, fun h => (reayProp_T hr).mono hr h⟩

theorem T_le_tverberg (hr : 1 ≤ r) : T d r k ≤ (r - 1) * (d + 1) + 1 :=
  T_le_of_reayProp (reayProp_tverberg hr)

theorem T_mono_k (hr : 1 ≤ r) (hkl : k ≤ l) (hlr : l ≤ r) : T d r k ≤ T d r l := by
  apply T_le_of_reayProp
  intro a
  obtain ⟨P, hP⟩ := reayProp_T (d := d) (k := l) hr a
  exact ⟨P, hP.mono hkl hlr⟩

theorem T_pos (hk : 1 ≤ k) (hkr : k ≤ r) : 0 < T d r k := by
  classical
  have hr : 1 ≤ r := hk.trans hkr
  by_contra hn
  have hT : T d r k = 0 := by omega
  have hprop := reayProp_T (d := d) (k := k) hr
  rw [hT] at hprop
  obtain ⟨P, hP⟩ := hprop Fin.elim0
  obtain ⟨K, -, hK⟩ := exists_subset_card_eq (s := (univ : Finset (Fin r))) (by simpa using hkr)
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #K by omega)
  obtain ⟨x, hx⟩ := hP K hK
  have hxj := Set.mem_iInter₂.mp hx j hj
  obtain ⟨_, i, _, _⟩ := convexHull_nonempty_iff.mp ⟨x, hxj⟩
  exact i.elim0

/-- A configuration immediately below the Reay number has no `k`-good partition. -/
theorem exists_not_KGood (hk : 1 ≤ k) (hkr : k ≤ r) :
    ∃ a : Fin (T d r k - 1) → Fin d → ℝ, ∀ P : Fin (T d r k - 1) → Fin r, ¬ KGood a P k := by
  have h : ¬ ReayProp d r k (T d r k - 1) := by
    intro h
    have hle := T_le_of_reayProp h
    have hpos := T_pos (d := d) hk hkr
    omega
  simpa only [ReayProp, not_forall, not_exists] using h

end ReayThrackles
