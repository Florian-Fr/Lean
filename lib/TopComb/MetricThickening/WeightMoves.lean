module

public import TopComb.MetricThickening.Wasserstein

@[expose] public section

/-!
# Moving mass between two points

If a finite law `ν'` arises from `ν` by moving mass `c ≤ ν(a)` from a point `a` to a point `b`,
then `W₁(ν, ν') ≤ c · d(a, b)` (`TopComb.FiniteProbability.dist_le_of_weights_eq`): the coupling
that keeps the rest of `ν` in place and sends mass `c` from `a` to `b` has this cost. From the
formalization of arXiv:1706.04876 (the example for Lemma A.3).
-/

noncomputable section

namespace TopComb.FiniteProbability

/-- Moving mass `c` from `a` to `b`: if `ν'` arises from `ν` by moving mass `c ≤ ν(a)` from `a`
to `b`, then `W₁(ν, ν') ≤ c · d(a, b)`. -/
theorem dist_le_of_weights_eq {X : Type*} [MetricSpace X] {ν ν' : FiniteProbability X} {a b : X}
    {c : ℝ} (hc : 0 ≤ c) (hca : c ≤ ν.weights a)
    (h : ν'.weights = ν.weights - Finsupp.single a c + Finsupp.single b c) :
    dist ν ν' ≤ c * dist a b := by
  classical
  have hw0 : ∀ x, 0 ≤ (ν.weights - Finsupp.single a c) x := by
    intro x
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with hx
    · subst hx; linarith
    · simp
  let π : Coupling ν ν' :=
    { weights := (ν.weights - Finsupp.single a c).mapDomain (fun x => (x, x)) +
        Finsupp.single (a, b) c
      nonneg := fun p => add_nonneg (Finsupp.mapDomain_nonneg hw0 p)
        ((Finsupp.single_nonneg.mpr hc) p)
      fst_eq := by
        simp [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]
      snd_eq := by
        simp [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, h] }
  refine (dist_le_cost π).trans (le_of_eq ?_)
  change ((ν.weights - Finsupp.single a c).mapDomain (fun x => (x, x)) +
    Finsupp.single (a, b) c).sum (fun p t => t * dist p.1 p.2) = _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  simp

end TopComb.FiniteProbability
