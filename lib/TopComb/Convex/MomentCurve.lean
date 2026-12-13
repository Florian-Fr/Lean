module

public import TopComb.Convex.Kirchberger
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Intersecting convex hulls on the moment curve

`MomentCurve.point d s = (s, s², …, s^d) ∈ ℝ^d`, the moment curve parametrized by `s ∈ ℝ`.

* `MomentCurve.card_le_of_sum_eq_zero`: signed weights on a set `U` of parameters that annihilate
  every polynomial of degree at most `d` and are not all zero need `d + 2 ≤ |U|` (any `d + 1`
  points of the curve are affinely independent).
* `MomentCurve.mul_neg_of_consecutive`: on `d + 2` parameters such weights alternate in sign
  along the curve (the affine dependence of `d + 2` points of the moment curve, through the
  polynomial vanishing at the other `d` parameters).
* `MomentCurve.exists_alternating`: **Lemma 6.3 of arXiv:1607.01003** (Oppermann–Thomas,
  Lemma 2.7): if the convex hulls of two disjoint finite sets of points of the moment curve meet,
  they contain subsets of sizes `⌊d/2⌋ + 1` and `⌈d/2⌉ + 1` (in some order) whose convex hulls
  meet and whose points alternate along the curve. The proof reduces to `d + 2` points with the
  multipartite Kirchberger theorem (`exists_isTverbergTuple_card_le`) and reads off the
  alternation from the signs of the affine dependence; it replaces the continuity argument of
  the paper.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace TopComb.MomentCurve

/-- The point `(s, s², …, s^d)` of the moment curve in `ℝ^d`. -/
def point (d : ℕ) (s : ℝ) : Fin d → ℝ := fun i => s ^ (i.val + 1)

/-- Signed weights with total `0` whose weighted sum of moment-curve points vanishes annihilate
every polynomial of degree at most `d`. -/
theorem sum_mul_eval_eq_zero {d : ℕ} {U : Finset ℝ} {c : ℝ → ℝ} (h0 : ∑ s ∈ U, c s = 0)
    (h : ∑ s ∈ U, c s • point d s = 0) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    ∑ s ∈ U, c s * q.eval s = 0 := by
  have hp : ∀ p ∈ range (d + 1), ∑ s ∈ U, c s * s ^ p = 0 := by
    intro p hp
    rcases p with _ | p
    · simpa using h0
    · have hpd : p < d := by simp at hp; omega
      have := congrFun h ⟨p, hpd⟩
      simpa [Finset.sum_apply, point] using this
  calc ∑ s ∈ U, c s * q.eval s
      = ∑ s ∈ U, c s * ∑ p ∈ range (d + 1), q.coeff p * s ^ p := by
        refine sum_congr rfl fun s _ => ?_
        rw [eval_eq_sum_range' (n := d + 1) (by omega)]
    _ = ∑ p ∈ range (d + 1), q.coeff p * ∑ s ∈ U, c s * s ^ p := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => sum_congr rfl fun s _ => ?_
        ring
    _ = 0 := sum_eq_zero fun p hp' => by rw [hp p hp', mul_zero]

/-- The polynomial `∏_{s ∈ V} (X - s)`. -/
def vanishing (V : Finset ℝ) : ℝ[X] := ∏ s ∈ V, (X - C s)

theorem natDegree_vanishing_le (V : Finset ℝ) : (vanishing V).natDegree ≤ V.card := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  rw [sum_congr rfl fun s _ => natDegree_X_sub_C s]
  simp

theorem eval_vanishing (V : Finset ℝ) (x : ℝ) : (vanishing V).eval x = ∏ s ∈ V, (x - s) := by
  simp [vanishing, eval_prod]

theorem eval_vanishing_of_mem {V : Finset ℝ} {x : ℝ} (hx : x ∈ V) : (vanishing V).eval x = 0 := by
  rw [eval_vanishing]
  exact prod_eq_zero hx (sub_self x)

theorem eval_vanishing_ne_zero {V : Finset ℝ} {x : ℝ} (hx : x ∉ V) :
    (vanishing V).eval x ≠ 0 := by
  rw [eval_vanishing]
  exact prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr fun h => hx (h ▸ hs)

/-- **General position of the moment curve**: weights on `U` that annihilate every polynomial of
degree at most `d` and do not vanish at `a ∈ U` need at least `d + 2` points. -/
theorem card_le_of_sum_eq_zero {d : ℕ} {U : Finset ℝ} {c : ℝ → ℝ}
    (h : ∀ q : ℝ[X], q.natDegree ≤ d → ∑ s ∈ U, c s * q.eval s = 0)
    {a : ℝ} (ha : a ∈ U) (hca : c a ≠ 0) : d + 2 ≤ U.card := by
  by_contra hlt
  have hcard : (U.erase a).card ≤ d := by rw [card_erase_of_mem ha]; omega
  have h0 := h _ ((natDegree_vanishing_le _).trans hcard)
  rw [← add_sum_erase _ _ ha, sum_eq_zero fun s hs => by
    rw [eval_vanishing_of_mem hs, mul_zero], add_zero] at h0
  exact mul_ne_zero hca (eval_vanishing_ne_zero (notMem_erase a U)) h0

/-- On at most `d + 2` points, such weights vanish nowhere once they vanish somewhere not. -/
theorem ne_zero_of_sum_eq_zero {d : ℕ} {U : Finset ℝ} {c : ℝ → ℝ}
    (h : ∀ q : ℝ[X], q.natDegree ≤ d → ∑ s ∈ U, c s * q.eval s = 0) (hU : U.card ≤ d + 2)
    {a : ℝ} (ha : a ∈ U) (hca : c a ≠ 0) : ∀ s ∈ U, c s ≠ 0 := by
  classical
  set U' := U.filter fun s => c s ≠ 0 with hU'
  have h' : ∀ q : ℝ[X], q.natDegree ≤ d → ∑ s ∈ U', c s * q.eval s = 0 := by
    intro q hq
    rw [hU', sum_filter_of_ne fun s _ hs => left_ne_zero_of_mul hs]
    exact h q hq
  have hcard := card_le_of_sum_eq_zero h' (mem_filter.mpr ⟨ha, hca⟩) hca
  have heq : U' = U := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro s hs
  rw [← heq] at hs
  exact (mem_filter.mp hs).2

/-- **The affine dependence of `d + 2` points of the moment curve alternates in sign**: weights on
`d + 2` parameters that annihilate every polynomial of degree at most `d` have opposite signs at
consecutive parameters, if they vanish nowhere. -/
theorem mul_neg_of_consecutive {d : ℕ} {U : Finset ℝ} {c : ℝ → ℝ}
    (h : ∀ q : ℝ[X], q.natDegree ≤ d → ∑ s ∈ U, c s * q.eval s = 0) (hU : U.card = d + 2)
    (hc : ∀ s ∈ U, c s ≠ 0) {u v : ℝ} (hu : u ∈ U) (hv : v ∈ U) (huv : u < v)
    (hbetween : ∀ s ∈ U, ¬ (u < s ∧ s < v)) : c u * c v < 0 := by
  have hvu : v ∈ U.erase u := mem_erase.mpr ⟨huv.ne', hv⟩
  set V := (U.erase u).erase v with hV
  have hVcard : V.card = d := by
    rw [hV, card_erase_of_mem hvu, card_erase_of_mem hu, hU]; rfl
  have h0 := h (vanishing V) (by rw [← hVcard]; exact natDegree_vanishing_le V)
  rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ hvu, sum_eq_zero fun s hs => by
    rw [eval_vanishing_of_mem hs, mul_zero], add_zero] at h0
  have hpos : 0 < (vanishing V).eval u * (vanishing V).eval v := by
    rw [eval_vanishing, eval_vanishing, ← prod_mul_distrib]
    refine prod_pos fun s hs => ?_
    have hsU : s ∈ U := mem_of_mem_erase (mem_of_mem_erase hs)
    have hsv : s ≠ v := ne_of_mem_erase hs
    have hsu : s ≠ u := ne_of_mem_erase (mem_of_mem_erase hs)
    rcases lt_or_gt_of_ne hsu with hlt | hgt
    · exact mul_pos (by linarith) (by linarith)
    · have : v < s := by
        rcases lt_or_gt_of_ne hsv with h1 | h1
        · exact absurd ⟨hgt, h1⟩ (hbetween s hsU)
        · exact h1
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hqv : (vanishing V).eval v ≠ 0 := eval_vanishing_ne_zero (notMem_erase v _)
  have hcv := hc v hv
  have key : c u * c v * ((vanishing V).eval u * (vanishing V).eval v) =
      -(c v * (vanishing V).eval v) ^ 2 := by
    have : c u * (vanishing V).eval u = -(c v * (vanishing V).eval v) := by linarith
    calc c u * c v * ((vanishing V).eval u * (vanishing V).eval v)
        = (c u * (vanishing V).eval u) * (c v * (vanishing V).eval v) := by ring
      _ = -(c v * (vanishing V).eval v) ^ 2 := by rw [this]; ring
  have hsq : 0 < (c v * (vanishing V).eval v) ^ 2 := by
    have := mul_ne_zero hcv hqv
    positivity
  by_contra hnn
  push Not at hnn
  have := mul_nonneg hnn hpos.le
  linarith

/-- If between any two points of `S` there is a point of `T`, then `|S| ≤ |T| + 1`. -/
theorem card_le_card_add_one_of_between {S T : Finset ℝ}
    (h : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ < s₂ → ∃ t ∈ T, s₁ < t ∧ t < s₂) : S.card ≤ T.card + 1 := by
  classical
  suffices H : ∀ x ∈ S, (∀ s ∈ S, s ≤ x) → S.card ≤ (T.filter (· < x)).card + 1 by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact (H _ (S.max'_mem hne) fun s hs => S.le_max' s hs).trans
        (Nat.add_le_add_right (card_le_card (filter_subset _ _)) 1)
  induction S using Finset.induction_on_max with
  | empty => intro x hx; simp at hx
  | insert a s hlt ih =>
    intro x hx hmax
    have hxa : x = a := by
      rcases mem_insert.mp hx with rfl | hxs
      · rfl
      · exact absurd (hmax a (mem_insert_self a s)) (not_le.mpr (hlt x hxs))
    subst hxa
    have has : x ∉ s := fun h => (hlt x h).false
    rw [card_insert_of_notMem has]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · set b := s.max' hne
      have hb : b ∈ s := s.max'_mem hne
      obtain ⟨t, ht, hbt, htx⟩ := h b (mem_insert_of_mem hb) x (mem_insert_self x s) (hlt b hb)
      have ih' := ih (fun s₁ h₁ s₂ h₂ h₁₂ => h s₁ (mem_insert_of_mem h₁) s₂ (mem_insert_of_mem h₂)
        h₁₂) b hb fun s' hs' => s.le_max' s' hs'
      have hsub : insert t (T.filter (· < b)) ⊆ T.filter (· < x) := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨ht, htx⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.trans (hlt b hb)⟩
      have htn : t ∉ T.filter (· < b) := fun h => (lt_asymm hbt (mem_filter.mp h).2)
      have := card_le_card hsub
      rw [card_insert_of_notMem htn] at this
      omega

/-- **Lemma 6.3 of arXiv:1607.01003** (Oppermann–Thomas, Lemma 2.7): let `A` and `B` be
disjoint finite sets of parameters such that the convex hulls of the corresponding points of the
moment curve in `ℝ^d` meet. Then there are `A' ⊆ A` and `B' ⊆ B` of sizes `⌊d/2⌋ + 1` and
`⌈d/2⌉ + 1`, in some order, whose convex hulls meet and whose points alternate along the curve:
between any two points of `A'` lies a point of `B'`, and between any two points of `B'` lies a
point of `A'`. -/
theorem exists_alternating {d : ℕ} {A B : Finset ℝ} (hAB : Disjoint A B)
    (h : (convexHull ℝ (point d '' ↑A) ∩ convexHull ℝ (point d '' ↑B)).Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      ((A'.card = d / 2 + 1 ∧ B'.card = (d + 1) / 2 + 1) ∨
        (A'.card = (d + 1) / 2 + 1 ∧ B'.card = d / 2 + 1)) ∧
      (convexHull ℝ (point d '' ↑A') ∩ convexHull ℝ (point d '' ↑B')).Nonempty ∧
      (∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ < a₂ → ∃ b ∈ B', a₁ < b ∧ b < a₂) ∧
      (∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ < b₂ → ∃ a ∈ A', b₁ < a ∧ a < b₂) := by
  classical
  -- Reduction to at most `d + 2` points (multipartite Kirchberger, `r = 2`).
  have hT : IsTverbergTuple (point d) ![A, B] := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa using hAB |
        simpa using hAB.symm
    · obtain ⟨p, hpA, hpB⟩ := h
      exact ⟨p, Set.mem_iInter.mpr fun j => by fin_cases j <;> simpa⟩
  obtain ⟨S, hSsub, ⟨hSd, p, hp⟩, hScard⟩ := exists_isTverbergTuple_card_le _ hT
  rw [Module.finrank_fin_fun, Fin.sum_univ_two] at hScard
  norm_num at hScard
  set A' := S 0 with hA'
  set B' := S 1 with hB'
  have hA'A : A' ⊆ A := by simpa using hSsub 0
  have hB'B : B' ⊆ B := by simpa using hSsub 1
  have hdisj : Disjoint A' B' := hSd 0 1 (by decide)
  rw [Set.mem_iInter] at hp
  have hpA : p ∈ convexHull ℝ (point d '' ↑A') := hp 0
  have hpB : p ∈ convexHull ℝ (point d '' ↑B') := hp 1
  obtain ⟨w, hw0, hw1, hwp⟩ := Kirchberger.exists_weights (point d) A' hpA
  obtain ⟨v, hv0, hv1, hvp⟩ := Kirchberger.exists_weights (point d) B' hpB
  -- The signed weights of the affine dependence.
  set U := A' ∪ B' with hU
  let c : ℝ → ℝ := fun s => if s ∈ A' then w s else -v s
  have hcA : ∀ s ∈ A', c s = w s := fun s hs => by simp [c, hs]
  have hcB : ∀ s ∈ B', c s = -v s := fun s hs => by
    have hsA : s ∉ A' := fun h => disjoint_left.mp hdisj h hs
    simp [c, hsA]
  have hsum : ∀ g : ℝ → ℝ, ∑ s ∈ U, c s * g s = ∑ s ∈ A', w s * g s - ∑ s ∈ B', v s * g s := by
    intro g
    rw [hU, sum_union hdisj, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun s hs => by rw [hcA s hs]
    · exact sum_congr rfl fun s hs => by rw [hcB s hs]; ring
  have h0 : ∑ s ∈ U, c s = 0 := by
    have := hsum fun _ => 1
    simp only [mul_one] at this
    rw [this, hw1, hv1, sub_self]
  have hvec : ∑ s ∈ U, c s • point d s = 0 := by
    rw [hU, sum_union hdisj]
    rw [show ∑ s ∈ A', c s • point d s = ∑ s ∈ A', w s • point d s from
        sum_congr rfl fun s hs => by rw [hcA s hs],
      show ∑ s ∈ B', c s • point d s = -∑ s ∈ B', v s • point d s by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun s hs => by rw [hcB s hs, neg_smul],
      hwp, hvp, add_neg_cancel]
  have hpoly : ∀ q : ℝ[X], q.natDegree ≤ d → ∑ s ∈ U, c s * q.eval s = 0 :=
    fun q hq => sum_mul_eval_eq_zero h0 hvec hq
  -- Exactly `d + 2` points, and all weights are nonzero.
  obtain ⟨a, haA, hwa⟩ : ∃ a ∈ A', w a ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [sum_eq_zero hall] at hw1
    exact zero_ne_one hw1
  have haU : a ∈ U := mem_union_left _ haA
  have hca : c a ≠ 0 := by rw [hcA a haA]; exact hwa
  have hUcard : U.card = A'.card + B'.card := card_union_of_disjoint hdisj
  have hlow := card_le_of_sum_eq_zero hpoly haU hca
  have hU2 : U.card = d + 2 := by omega
  have hcne := ne_zero_of_sum_eq_zero hpoly hU2.le haU hca
  have hposA : ∀ s ∈ A', 0 < c s := fun s hs => by
    rw [hcA s hs]
    exact lt_of_le_of_ne (hw0 s) (by rw [← hcA s hs]; exact (hcne s (mem_union_left _ hs)).symm)
  have hnegB : ∀ s ∈ B', c s < 0 := fun s hs => by
    have h1 := hcne s (mem_union_right _ hs)
    rw [hcB s hs] at h1 ⊢
    exact neg_neg_of_pos (lt_of_le_of_ne (hv0 s) (fun h => h1 (by rw [← h, neg_zero])))
  -- The next point of `U` after a point of `U` has the opposite sign.
  have hnext : ∀ x ∈ U, ∀ y ∈ U, x < y → ∃ z ∈ U, x < z ∧ z ≤ y ∧ c x * c z < 0 := by
    intro x hx y hy hxy
    have hne : (U.filter (x < ·)).Nonempty := ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
    set z := (U.filter (x < ·)).min' hne
    have hz := mem_filter.mp ((U.filter (x < ·)).min'_mem hne)
    refine ⟨z, hz.1, hz.2, (U.filter (x < ·)).min'_le y (mem_filter.mpr ⟨hy, hxy⟩), ?_⟩
    refine mul_neg_of_consecutive hpoly hU2 hcne hx hz.1 hz.2 fun s hs ⟨h1, h2⟩ => ?_
    exact absurd ((U.filter (x < ·)).min'_le s (mem_filter.mpr ⟨hs, h1⟩)) (not_le.mpr h2)
  have haltA : ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ < a₂ → ∃ b ∈ B', a₁ < b ∧ b < a₂ := by
    intro a₁ h₁ a₂ h₂ h₁₂
    obtain ⟨z, hzU, h1, h2, hz⟩ := hnext a₁ (mem_union_left _ h₁) a₂ (mem_union_left _ h₂) h₁₂
    have hzneg : c z < 0 := by
      by_contra hnn
      push Not at hnn
      have := mul_nonneg (hposA a₁ h₁).le hnn
      linarith
    have hzA : z ∉ A' := fun h => absurd (hposA z h) (not_lt.mpr hzneg.le)
    have hzB : z ∈ B' := (mem_union.mp hzU).resolve_left hzA
    exact ⟨z, hzB, h1, lt_of_le_of_ne h2 fun h => hzA (h ▸ h₂)⟩
  have haltB : ∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ < b₂ → ∃ a ∈ A', b₁ < a ∧ a < b₂ := by
    intro b₁ h₁ b₂ h₂ h₁₂
    obtain ⟨z, hzU, h1, h2, hz⟩ := hnext b₁ (mem_union_right _ h₁) b₂ (mem_union_right _ h₂) h₁₂
    have hzpos : 0 < c z := by
      by_contra hnp
      push Not at hnp
      have := mul_nonneg_of_nonpos_of_nonpos (hnegB b₁ h₁).le hnp
      linarith
    have hzB : z ∉ B' := fun h => absurd (hnegB z h) (not_lt.mpr hzpos.le)
    have hzA : z ∈ A' := (mem_union.mp hzU).resolve_right hzB
    exact ⟨z, hzA, h1, lt_of_le_of_ne h2 fun h => hzB (h ▸ h₂)⟩
  have hc1 := card_le_card_add_one_of_between haltA
  have hc2 := card_le_card_add_one_of_between haltB
  refine ⟨A', hA'A, B', hB'B, by omega, ⟨p, hpA, hpB⟩, haltA, haltB⟩

end TopComb.MomentCurve
