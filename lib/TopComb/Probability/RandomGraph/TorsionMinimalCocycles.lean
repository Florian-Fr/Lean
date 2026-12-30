module

public import TopComb.Simplicial.Homology.SetChains
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.LinearCombination

/-!
# The coboundary of a cochain of minimal support

Cochains with coefficients in a commutative ring `R` are functions `Finset V → R`; in degree `k - 1`
only the values on the sets with `k` elements matter. The coboundary is dual to the boundary of
`TopComb.SetChain`.

* `coboundary`, `coboundary_coboundary`: the coboundary and `δ ∘ δ = 0`;
* `eq_coneAt_add_coboundary`: for a vertex `v` the cochain `x_v (r) = ± δx (v ∪ r)`, `v ∉ r`,
  differs from `x` by a coboundary of the full simplex;
* `mul_card_support_le`: if `x` has the smallest support among all cochains `x + δψ`, and this
  support has `s` elements, then `δx` is nonzero on at least `s n / (k + 1)` sets with `k + 1`
  elements. For coefficients in `ℤ/2` this is Proposition 3.1 of R. Meshulam and N. Wallach,
  *Homological connectivity of random k-dimensional complexes*; see also
  `TopComb.Expansion.isExpanding_complete`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.LinialMeshulam

variable {V : Type*} [LinearOrder V] {R : Type*} [CommRing R]

/-- The coboundary of a cochain with coefficients in `R`:
`(δx)(t) = ∑_{v ∈ t} ± x (t \ {v})`, with the signs of the boundary of the simplex `t`. -/
def coboundary (x : Finset V → R) (t : Finset V) : R := ∑ v ∈ t, sgn R t v * x (t.erase v)

theorem coboundary_eq_linearCombination (x : Finset V → R) (t : Finset V) :
    coboundary x t = Finsupp.linearCombination R x (bdFace R t) := by
  simp [coboundary, bdFace]

theorem linearCombination_bd (x : Finset V → R) (c : Finset V →₀ R) :
    Finsupp.linearCombination R x (bd R c) = Finsupp.linearCombination R (coboundary x) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s a =>
    rw [bd_single, map_smul, ← coboundary_eq_linearCombination, Finsupp.linearCombination_single]

/-- `δ ∘ δ = 0`. -/
theorem coboundary_coboundary (x : Finset V → R) (t : Finset V) :
    coboundary (coboundary x) t = 0 := by
  rw [coboundary_eq_linearCombination, ← linearCombination_bd, bd_bdFace, map_zero]

/-- The coboundary on a set with `k + 1` elements depends only on the values on sets with `k`
elements. -/
theorem coboundary_congr {k : ℕ} {x y : Finset V → R} (h : ∀ r, #r = k → x r = y r) {t : Finset V}
    (ht : #t = k + 1) : coboundary x t = coboundary y t := by
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [h _ (by rw [Finset.card_erase_of_mem hv, ht]; rfl)]

/-- The cochain `x_v` with `x_v (r) = ± δx (v ∪ r)` if `v ∉ r`, where the sign is that of the
orientation of `v ∪ r` with `v` in front, and `x_v (r) = 0` if `v ∈ r`. -/
def coneAt (v : V) (x : Finset V → R) (r : Finset V) : R :=
  if v ∈ r then 0 else sgn R (insert v r) v * coboundary x (insert v r)

/-- The cochain `r ↦ ± x (v ∪ r)` for `v ∉ r`. -/
def link (v : V) (x : Finset V → R) (r : Finset V) : R :=
  if v ∈ r then 0 else sgn R (insert v r) v * x (insert v r)

/-- The cone formula: `x = x_v + δy` with `y (r) = ± x (v ∪ r)`. -/
theorem eq_coneAt_add_coboundary (v : V) (x : Finset V → R) (r : Finset V) :
    x r = coneAt v x r + coboundary (link v x) r := by
  by_cases hv : v ∈ r
  · rw [coneAt, ite_eq_left hv, zero_add, coboundary, Finset.sum_eq_single_of_mem v hv]
    · rw [link, ite_eq_right (Finset.notMem_erase v r), Finset.insert_erase hv, ← mul_assoc,
        sgn_sq, one_mul]
    · intro w _ hw
      rw [link, ite_eq_left (Finset.mem_erase.2 ⟨hw.symm, hv⟩), mul_zero]
  · rw [coneAt, ite_eq_right hv, coboundary, coboundary, Finset.sum_insert hv,
      Finset.erase_insert hv, mul_add, ← mul_assoc, sgn_sq, one_mul, add_assoc, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro w hw
    have hwv : v ≠ w := fun h => hv (h ▸ hw)
    have h1 := sgn_mul_sgn_erase R (mem_insert_self v r) (mem_insert_of_mem hw) hwv
    rw [Finset.erase_insert hv] at h1
    have h2 := sgn_sq R (insert v r) w
    have h3 := sgn_sq R r w
    rw [link, ite_eq_right fun h => hv (Finset.mem_of_mem_erase h),
      ← Finset.erase_insert_of_ne hwv]
    generalize x ((insert v r).erase w) = y at *
    generalize sgn R (insert v r) v = a at *
    generalize sgn R (insert v r) w = b at *
    generalize sgn R r w = c at *
    generalize sgn R ((insert v r).erase w) v = e at *
    linear_combination y * b * c * h1 - y * a * b * h3 - y * c * e * h2

variable [Fintype V]

open scoped Classical in
/-- The sets with `k` elements on which a cochain is nonzero. -/
def cochainSupport (k : ℕ) (x : Finset V → R) : Finset (Finset V) :=
  (univ.powersetCard k).filter fun r => x r ≠ 0

omit [LinearOrder V] in
theorem mem_cochainSupport {k : ℕ} {x : Finset V → R} {r : Finset V} :
    r ∈ cochainSupport k x ↔ #r = k ∧ x r ≠ 0 := by
  simp [cochainSupport, Finset.mem_powersetCard]

/-- **The coboundary of a cochain of minimal support** (R. Meshulam and N. Wallach). Let `x` be a
cochain on the sets with `k` elements such that no cochain `x + δψ` has a smaller support. If the
support of `x` has `s` elements, then `n s ≤ (k + 1) m`, where `n` is the number of vertices and `m`
is the number of sets with `k + 1` elements on which `δx` is nonzero. In particular this holds for
a cocycle of a complex that has the smallest support in its cohomology class. -/
theorem mul_card_support_le {k : ℕ} {x : Finset V → R}
    (hmin : ∀ ψ : Finset V → R, #(cochainSupport k x) ≤
      #(cochainSupport k fun r => x r + coboundary ψ r)) :
    Fintype.card V * #(cochainSupport k x) ≤
      (k + 1) * #(cochainSupport (k + 1) (coboundary x)) := by
  classical
  have h1 (v : V) : #(cochainSupport k x) ≤
      #((cochainSupport (k + 1) (coboundary x)).filter (v ∈ ·)) := by
    refine (hmin fun r => -link v x r).trans ?_
    refine Finset.card_le_card_of_injOn (insert v) (fun r hr => ?_) fun r hr r' hr' h => ?_
    all_goals
      have hcone (r : Finset V) :
          x r + coboundary (fun r => -link v x r) r = coneAt v x r := by
        have h2 : coboundary (fun r => -link v x r) r = -coboundary (link v x) r := by
          simp [coboundary]
        rw [h2, eq_coneAt_add_coboundary v x r]
        ring
      simp only [hcone, Finset.mem_coe, mem_cochainSupport] at hr
      have hv : v ∉ r := fun hv => hr.2 (ite_eq_left hv)
    · refine Finset.mem_coe.2 (mem_filter.2 ⟨mem_cochainSupport.2 ⟨?_, fun h => hr.2 ?_⟩,
        mem_insert_self _ _⟩)
      · rw [Finset.card_insert_of_notMem hv, hr.1]
      · rw [coneAt, ite_eq_right hv, h, mul_zero]
    · simp only [hcone, Finset.mem_coe, mem_cochainSupport] at hr'
      have hv' : v ∉ r' := fun hv => hr'.2 (ite_eq_left hv)
      rw [← Finset.erase_insert hv, ← Finset.erase_insert hv']
      exact congrArg (Finset.erase · v) h
  calc Fintype.card V * #(cochainSupport k x)
      = ∑ _v : V, #(cochainSupport k x) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ v : V, #((cochainSupport (k + 1) (coboundary x)).filter (v ∈ ·)) :=
        Finset.sum_le_sum fun v _ => h1 v
    _ = ∑ t ∈ cochainSupport (k + 1) (coboundary x), #(univ.filter (· ∈ t)) :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v t => v ∈ t)
    _ = (k + 1) * #(cochainSupport (k + 1) (coboundary x)) := by
        rw [Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [Finset.filter_univ_mem, (mem_cochainSupport.1 ht).1]

end TopComb.LinialMeshulam
