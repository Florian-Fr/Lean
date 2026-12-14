module

public import NerveArcs.ClosedRealization
public import NerveArcs.FiniteModel

/-!
# Closed arc models with distinct endpoints

Subdivide every vertex of a finite witness cycle into a block of slots. Put each opening
endpoint in its own slot before the witness, and each closing endpoint in its own slot after
the witness. This preserves the nerve and separates all endpoints, supplying the reduction
asserted in the proof of Proposition 9.2 of arXiv:1410.4336.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve.Circular
open Fin.NatCast

namespace NerveArcs

/-- Place a slot inside one block of a subdivided finite cycle. -/
def blockPoint {m B : ℕ} (q : Fin m) (t : Fin B) : Fin (m * B) :=
  ⟨q.val * B + t.val, by
    have hq : q.val + 1 ≤ m := by omega
    have hmul := Nat.mul_le_mul_right B hq
    have ht := t.isLt
    nlinarith⟩

@[simp] theorem blockPoint_val {m B : ℕ} (q : Fin m) (t : Fin B) :
    (blockPoint q t).val = q.val * B + t.val := rfl

theorem blockPoint_lt_of_lt {m B : ℕ} {q r : Fin m} (h : q < r) (t u : Fin B) :
    blockPoint q t < blockPoint r u := by
  change q.val * B + t.val < r.val * B + u.val
  have hqr : q.val + 1 ≤ r.val := h
  have hmul := Nat.mul_le_mul_right B hqr
  have ht := t.isLt
  nlinarith

theorem blockPoint_coarse_le {m B : ℕ} {q r : Fin m} {t u : Fin B}
    (h : blockPoint q t ≤ blockPoint r u) : q ≤ r := by
  by_contra hn
  exact (not_lt_of_ge h) (blockPoint_lt_of_lt (lt_of_not_ge hn) u t)

theorem blockPoint_le_iff {m B : ℕ} (q r : Fin m) {t u : Fin B} (htu : t ≤ u) :
    blockPoint q t ≤ blockPoint r u ↔ q ≤ r := by
  constructor
  · exact blockPoint_coarse_le
  · intro h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (blockPoint_lt_of_lt h t u).le
    · change q.val * B + t.val ≤ q.val * B + u.val
      change t.val ≤ u.val at htu
      omega

theorem blockPoint_injective {m B : ℕ} {q r : Fin m} {t u : Fin B}
    (h : blockPoint q t = blockPoint r u) : q = r ∧ t = u := by
  have hqr := (blockPoint_coarse_le h.le).antisymm (blockPoint_coarse_le h.ge)
  subst r
  refine ⟨rfl, Fin.ext ?_⟩
  have hv := congrArg Fin.val h
  simp only [blockPoint_val] at hv
  omega

/-- A common middle slot preserves every incidence of the unrefined interval. -/
theorem blockPoint_mem_interval_iff {m B : ℕ} [NeZero m] [NeZero (m * B)]
    (q r x : Fin m) {t u v : Fin B} (htv : t ≤ v) (hvu : v ≤ u) :
    blockPoint x v ∈ cyclicInterval (m * B) (blockPoint q t)
      (blockPoint r u - blockPoint q t).val ↔ x ∈ cyclicInterval m q (r - q).val := by
  simp only [mem_cyclicInterval_endpoints,
    blockPoint_le_iff q r (htv.trans hvu), blockPoint_le_iff q x htv,
    blockPoint_le_iff x r hvu]

/-- Membership of any refined slot implies membership of its unrefined block. -/
theorem blockPoint_mem_interval_imp {m B : ℕ} [NeZero m] [NeZero (m * B)]
    (q r x : Fin m) {t u v : Fin B} (htu : t ≤ u)
    (h : blockPoint x v ∈ cyclicInterval (m * B) (blockPoint q t)
      (blockPoint r u - blockPoint q t).val) :
    x ∈ cyclicInterval m q (r - q).val := by
  simp only [mem_cyclicInterval_endpoints, blockPoint_le_iff q r htu] at h
  rw [mem_cyclicInterval_endpoints]
  split_ifs at h ⊢
  · exact ⟨blockPoint_coarse_le h.1, blockPoint_coarse_le h.2⟩
  · exact h.elim (fun h => Or.inl (blockPoint_coarse_le h))
      (fun h => Or.inr (blockPoint_coarse_le h))

/-- A finite family of discrete arcs can be refined to have pairwise distinct endpoints
without changing its nerve. The opening and closing slots lie on opposite sides of each
original witness point. -/
theorem exists_distinct_discrete_endpoints {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]
    (a : ι → Fin m) (k : ι → ℕ) (hk : ∀ i, k i < m) :
    ∃ M : ℕ, ∃ hM : NeZero M, ∃ s e : ι → Fin M,
      Function.Injective (Sum.elim s e) ∧
      discreteNerve a k = @discreteNerve ι M hM s (fun i => (e i - s i).val) := by
  classical
  let N := Fintype.card ι
  let B := 2 * N + 2
  let label := Fintype.equivFin ι
  let first : ι → Fin B := fun i => ⟨(label i).val, by
    have hi := (label i).isLt
    dsimp [B, N]
    omega⟩
  let middle : Fin B := ⟨N, by dsimp [B]; omega⟩
  let last : ι → Fin B := fun i => ⟨N + 1 + (label i).val, by
    have hi := (label i).isLt
    dsimp [B, N]
    omega⟩
  let endpoint : ι → Fin m := fun i => a i + (k i : Fin m)
  have hend : ∀ i, (endpoint i - a i).val = k i := by
    intro i
    dsimp [endpoint]
    rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (hk i)]
  have hfm : ∀ i, first i ≤ middle := by
    intro i
    change (label i).val ≤ N
    have hi := (label i).isLt
    exact Nat.le_of_lt hi
  have hml : ∀ i, middle ≤ last i := by
    intro i
    change N ≤ N + 1 + (label i).val
    omega
  have hfl : ∀ i, first i ≤ last i := fun i => (hfm i).trans (hml i)
  let s : ι → Fin (m * B) := fun i => blockPoint (a i) (first i)
  let e : ι → Fin (m * B) := fun i => blockPoint (endpoint i) (last i)
  let : NeZero (m * B) := ⟨Nat.mul_ne_zero (NeZero.ne m) (by dsimp [B]; omega)⟩
  have hsample (i : ι) (x : Fin m) :
      blockPoint x middle ∈ cyclicInterval (m * B) (s i) (e i - s i).val ↔
        x ∈ cyclicInterval m (a i) (k i) := by
    have h := blockPoint_mem_interval_iff (a i) (endpoint i) x (hfm i) (hml i)
    simpa only [hend] using h
  have hstart (i j : ι) (h : s j ∈ cyclicInterval (m * B) (s i) (e i - s i).val) :
      a j ∈ cyclicInterval m (a i) (k i) := by
    have h' := blockPoint_mem_interval_imp (a i) (endpoint i) (a j) (hfl i) h
    simpa only [hend] using h'
  have hinj : Function.Injective (Sum.elim s e) := by
    intro p q hpq
    rcases p with i | i <;> rcases q with j | j
    · have hv := congrArg Fin.val (blockPoint_injective hpq).2
      change (label i).val = (label j).val at hv
      exact congrArg Sum.inl (label.injective (Fin.ext hv))
    · have hv := congrArg Fin.val (blockPoint_injective hpq).2
      change (label i).val = N + 1 + (label j).val at hv
      have hi := (label i).isLt
      change (label i).val < N at hi
      omega
    · have hv := congrArg Fin.val (blockPoint_injective hpq).2
      change N + 1 + (label i).val = (label j).val at hv
      have hj := (label j).isLt
      change (label j).val < N at hj
      omega
    · have hv := congrArg Fin.val (blockPoint_injective hpq).2
      change N + 1 + (label i).val = N + 1 + (label j).val at hv
      exact congrArg Sum.inr (label.injective (Fin.ext (by omega)))
  refine ⟨m * B, inferInstance, s, e, hinj, SetLike.ext fun σ => ?_⟩
  rw [mem_discreteNerve, mem_discreteNerve]
  constructor
  · rintro ⟨hne, x, hx⟩
    exact ⟨hne, blockPoint x middle, fun i hi => (hsample i x).mpr (hx i hi)⟩
  · rintro ⟨hne, x, hx⟩
    obtain ⟨j, -, hj⟩ := exists_start_mem_intersection hne hx
    exact ⟨hne, a j, fun i hi => hstart i j (hj i hi)⟩

/-- Every finite family of discrete arcs is the nerve of closed circular arcs with all
opening and closing endpoints pairwise distinct. -/
theorem exists_closed_model_of_discrete {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]
    (a : ι → Fin m) (k : ι → ℕ) (hk : ∀ i, k i < m) :
    ∃ s e : ι → UnitAddCircle, Function.Injective (Sum.elim s e) ∧
      discreteNerve a k = closedArcNerve s e := by
  obtain ⟨M, hM, s, e, hinj, hmodel⟩ := exists_distinct_discrete_endpoints a k hk
  let := hM
  refine ⟨fun i => cyclePoint M (s i), fun i => cyclePoint M (e i), ?_, ?_⟩
  · intro p q hpq
    apply hinj
    apply cyclePoint_injective M
    cases p <;> cases q <;> exact hpq
  · rw [closedArcNerve_grid_eq, hmodel]

/-- **Reduction to closed arcs with distinct endpoints** in Proposition 9.2 of
arXiv:1410.4336. All `2 * card ι` endpoints are distinct, including the two endpoints
of each individual arc, and the nerve is unchanged on its original vertex type. -/
theorem exists_closed_distinct_model {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set UnitAddCircle) (hU : ∀ i, IsArc (U i)) :
    ∃ a b : ι → UnitAddCircle, Function.Injective (Sum.elim a b) ∧
      nerve U (fun i => (hU i).nonempty) = closedArcNerve a b := by
  obtain ⟨m, hm, a, k, hk, hmodel⟩ := exists_discrete_model U hU
  let := hm
  obtain ⟨s, e, hinj, heq⟩ := exists_closed_model_of_discrete a k hk
  exact ⟨s, e, hinj, hmodel.trans heq⟩

end NerveArcs
