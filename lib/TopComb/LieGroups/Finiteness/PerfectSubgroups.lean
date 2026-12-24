module

public import TopComb.GroupTheory.PerfectSubgroups
public import TopComb.LieGroups.Finiteness.ClosedDerivedSeries
public import TopComb.TransformationGroups.DenseChains
import Mathlib.Topology.Separation.Connected

/-!
# Perfect subgroups of extensions of a torus by a finite group

Let `T` be a normal torus of finite index in the Hausdorff topological group `G`. A closed subgroup
`P` is perfect if it is the closure of its commutator subgroup.

* If `G/C(T)` is solvable, then `G` has only finitely many perfect closed subgroups
  (`TopComb.finite_perfect_of_isSolvable`): all of them lie in the commutator subgroup of `C(T)`,
  which is finite.
* If `G/C(T)` is not solvable, then the orders of the finite perfect subgroups of `G` are not
  bounded (`TopComb.exists_perfect_card_ge_of_not_isSolvable`).
* Hence the number of conjugacy classes of perfect closed subgroups is finite if and only if
  `G/C(T)` is solvable (`TopComb.finite_perfect_orbitTypes_iff`).

Reference: T. tom Dieck, *Transformation Groups* (1987), IV (7.9), Exercise 1.
-/

@[expose] public section

open Set Topology
open scoped commutatorElement

namespace TopComb

/-- Every element of a torus has an `n`-th root for `n ≠ 0`. -/
theorem exists_pow_eq_pi_circle {ι : Type*} {n : ℕ} (hn : n ≠ 0) (z : ι → Circle) :
    ∃ w : ι → Circle, w ^ n = z := by
  refine ⟨fun i ↦ Circle.exp (Complex.arg (z i) / n), funext fun i ↦ ?_⟩
  have h : Circle.exp (Complex.arg (z i) / n) ^ n = Circle.exp (Complex.arg (z i)) := by
    refine Subtype.ext ?_
    rw [Circle.coe_pow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  exact h.trans (Circle.exp_arg _)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (T : Subgroup G) [T.Normal] [T.FiniteIndex] {k : ℕ}

omit [T.FiniteIndex] in
/-- If `G/C(T)` is solvable for a normal subgroup `T` of `G`, then a closed subgroup `P`
which is the closure of its commutator subgroup lies in `C(T)`. -/
theorem le_centralizer_of_perfect
    (hsol : Group.IsSolvable (G ⧸ Subgroup.centralizer (T : Set G))) {P : Subgroup G}
    (hP : ⁅P, P⁆.topologicalClosure = P) : P ≤ Subgroup.centralizer (T : Set G) := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 hsol
  have h1 : ∀ m, P ≤ (derivedIter P m).topologicalClosure := fun m ↦ by
    induction m with
    | zero => exact Subgroup.le_topologicalClosure _
    | succ m ih =>
      calc P = ⁅P, P⁆.topologicalClosure := hP.symm
        _ ≤ (⁅derivedIter P m, derivedIter P m⁆.topologicalClosure).topologicalClosure :=
          Subgroup.topologicalClosure_mono
            ((Subgroup.commutator_mono ih ih).trans (commutator_topologicalClosure_le _ _))
        _ = (derivedIter P (m + 1)).topologicalClosure :=
          le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl
            (Subgroup.isClosed_topologicalClosure _)) (Subgroup.le_topologicalClosure _)
  refine (h1 n).trans (Subgroup.topologicalClosure_minimal _ (fun g hg ↦ ?_)
    (Set.isClosed_centralizer (T : Set G)))
  have h2 : (g : G ⧸ Subgroup.centralizer (T : Set G)) ∈
      derivedIter (⊤ : Subgroup (G ⧸ Subgroup.centralizer (T : Set G))) n := by
    refine derivedIter_mono (H := P.map (QuotientGroup.mk' _)) le_top n ?_
    rw [derivedIter_map]
    exact ⟨g, hg, rfl⟩
  rw [derivedIter_top, hn, Subgroup.mem_bot] at h2
  exact (QuotientGroup.eq_one_iff g).1 h2

/-- Let `T` be a normal subgroup of finite index in `G`. If `G/C(T)` is solvable, then `G` has only
finitely many closed subgroups which are the closure of their commutator subgroup. -/
theorem finite_perfect_of_isSolvable
    (hsol : Group.IsSolvable (G ⧸ Subgroup.centralizer (T : Set G))) :
    {P : Subgroup G | IsClosed (P : Set G) ∧ ⁅P, P⁆.topologicalClosure = P}.Finite := by
  let D : Subgroup G :=
    ⁅Subgroup.centralizer (T : Set G), Subgroup.centralizer (T : Set G)⁆
  have hD : Finite D := finite_commutator_of_finiteIndex_central T _ fun t ht c hc ↦
    Subgroup.mem_centralizer_iff.1 hc t ht
  have hDf : (D : Set G).Finite := Set.toFinite _
  refine (hDf.finite_subsets.preimage SetLike.coe_injective.injOn).subset fun P hP ↦ ?_
  have h1 := le_centralizer_of_perfect T hsol hP.2
  have h2 : P ≤ D := hP.2.symm.le.trans (Subgroup.topologicalClosure_minimal _
    (Subgroup.commutator_mono h1 h1) hDf.isClosed)
  exact h2

/-- Let `T` be a normal torus of finite index in `G`. If `G/C(T)` is not solvable, then the orders
of the finite perfect subgroups of `G` are not bounded. -/
theorem exists_perfect_card_ge_of_not_isSolvable (e : T ≃ₜ* (Fin k → Circle))
    (hsol : ¬ Group.IsSolvable (G ⧸ Subgroup.centralizer (T : Set G))) (B : ℕ) :
    ∃ P : Subgroup G, Finite P ∧ ⁅P, P⁆ = P ∧ B ≤ Nat.card P := by
  refine exists_perfect_subgroup_card_ge T (fun a ha b hb ↦ ?_) (fun t ht ↦ ?_) (fun N hN ↦ ?_)
    hsol (fun q hq hf ↦ ?_) B
  · have h : (⟨a, ha⟩ * ⟨b, hb⟩ : T) = ⟨b, hb⟩ * ⟨a, ha⟩ := e.injective (by
      rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val h
  · obtain ⟨w, hw⟩ := exists_pow_eq_pi_circle (Subgroup.FiniteIndex.index_ne_zero (H := T))
      (e ⟨t, ht⟩)
    refine ⟨e.symm w, (e.symm w).2, ?_⟩
    have h : (e.symm w) ^ T.index = ⟨t, ht⟩ := e.injective (by
      rw [map_pow, e.apply_symm_apply, hw])
    exact congrArg Subtype.val h
  · refine ((finite_setOf_pow_eq_one_pi_circle (d := k) hN).image
      fun z ↦ ((e.symm z : T) : G)).subset fun t ht ↦ ?_
    refine ⟨e ⟨t, ht.1⟩, ?_, congrArg Subtype.val (e.symm_apply_apply ⟨t, ht.1⟩)⟩
    change e ⟨t, ht.1⟩ ^ N = 1
    rw [← map_pow, ← map_one e]
    exact congrArg e (Subtype.ext ht.2)
  · let f : (Fin k → Circle) → G := fun z ↦
      ((e.symm z : T) : G) * q * ((e.symm z : T) : G)⁻¹ * q⁻¹
    have hfc : Continuous f := by fun_prop
    have h1 : f '' {z | ∃ m : ℕ, orderOf z = 2 ^ m} ⊆
        (fun t ↦ t * q * t⁻¹ * q⁻¹) '' {t | t ∈ T ∧ IsOfFinOrder t} := by
      rintro _ ⟨z, ⟨m, hm⟩, rfl⟩
      refine ⟨((e.symm z : T) : G), ⟨(e.symm z).2, ?_⟩, rfl⟩
      have h2 : IsOfFinOrder z := orderOf_pos_iff.1 (hm ▸ pow_pos two_pos m)
      exact (T.subtype.comp e.symm.toMonoidHom).isOfFinOrder h2
    have h3 : (range f).Finite := by
      have h4 := image_closure_subset_closure_image
        (s := {z : Fin k → Circle | ∃ m : ℕ, orderOf z = 2 ^ m}) hfc
      rw [(Cech.dense_torus_orderOf_eq_prime_pow k Nat.prime_two).closure_eq, image_univ,
        (hf.subset h1).isClosed.closure_eq] at h4
      exact (hf.subset h1).subset h4
    refine hq (Subgroup.mem_centralizer_iff.2 fun t ht ↦ ?_)
    by_contra hne
    refine (isPreconnected_range hfc).infinite_of_nontrivial
      ⟨f (e ⟨t, ht⟩), mem_range_self _, f 1, mem_range_self _, fun h ↦ hne ?_⟩ h3
    have h5 : t * q * t⁻¹ * q⁻¹ = 1 := by
      have h6 : f 1 = 1 := by
        change ((e.symm 1 : T) : G) * q * ((e.symm 1 : T) : G)⁻¹ * q⁻¹ = 1
        rw [map_one, Subgroup.coe_one]
        group
      have h7 : f (e ⟨t, ht⟩) = t * q * t⁻¹ * q⁻¹ := by
        change ((e.symm (e ⟨t, ht⟩) : T) : G) * q * ((e.symm (e ⟨t, ht⟩) : T) : G)⁻¹ * q⁻¹ = _
        rw [e.symm_apply_apply]
      rw [← h7, h, h6]
    calc t * q = t * q * t⁻¹ * q⁻¹ * (q * t) := by group
      _ = q * t := by rw [h5, one_mul]

/-- **Conjugacy classes of perfect subgroups.** Let `T` be a normal torus of finite index in `G`.
The number of conjugacy classes of closed subgroups which are the closure of their commutator
subgroup is finite if and only if `G/C(T)` is solvable. -/
theorem finite_perfect_orbitTypes_iff (e : T ≃ₜ* (Fin k → Circle)) :
    (OrbitType.mk '' {P : Subgroup G | IsClosed (P : Set G) ∧
      ⁅P, P⁆.topologicalClosure = P}).Finite ↔
        Group.IsSolvable (G ⧸ Subgroup.centralizer (T : Set G)) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ (finite_perfect_of_isSolvable T h).image _⟩
  by_contra hsol
  obtain ⟨B, hB⟩ := (hf.image fun o ↦ Nat.card o.out).bddAbove
  obtain ⟨P, hPf, hPp, hPB⟩ := exists_perfect_card_ge_of_not_isSolvable T e hsol (B + 1)
  have hPc : IsClosed (P : Set G) := (Set.toFinite _).isClosed
  have h1 : ⁅P, P⁆.topologicalClosure = P := by
    rw [hPp]
    exact le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl hPc)
      (Subgroup.le_topologicalClosure _)
  have h2 : Nat.card (OrbitType.mk P).out ≤ B := hB ⟨_, ⟨P, ⟨hPc, h1⟩, rfl⟩, rfl⟩
  rw [(OrbitType.mk_eq_mk_iff.1 (OrbitType.mk_out (OrbitType.mk P))).card_eq] at h2
  omega

end TopComb
