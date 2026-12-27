module

public import TopComb.MassAssignments.Tower
public import TopComb.StiefelWhitney.Dual

/-!
# The numbers of a family of vector bundles

Let `E(1), …, E(k)` be vector bundles over `X`, given as families of projections of a space `V` of
finite dimension, of ranks `n₁, …, n_k`.

* `bundleIota`: the number `ι_k(E(1), …, E(k))`, the largest `j` such that the power `e_k^j` of the
  product of the `2^k - 1` nonzero linear forms in `x₁, …, x_k` is not in the ideal
  `(∑_s w_{n_r - s}(E(r)) x_r^s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`;
* `le_bundleIota_iff`: for `k ≥ 1`, bundles of positive ranks and nonempty `X` the maximum exists,
  and `j ≤ ι_k` if and only if `e_k^j` is not in the ideal;
* `bundleIota_mono`: subbundles have smaller numbers;
* `iota_le_bundleIota`: the inequality `ι_k(n₁, …, n_k) ≤ ι_k(E(1), …, E(k))`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.ProjectionBundle

namespace TopComb

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {n : ℕ}

/-- The polynomial `∑ w_{n-s}(E) T^s` divides a polynomial over `H*(X; 𝔽₂)` if and only if this
polynomial vanishes at the class `x` of `P(E)`. -/
theorem HasRank.swPoly_dvd_iff (hr : E.HasRank n) (q : Polynomial (HRing X)) :
    hr.swPoly ∣ q ↔ q.eval₂ (pullRing E.toBase) E.tautRing = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [Polynomial.eval₂_mul, hr.eval₂_swPoly, zero_mul]
  · intro h
    rcases subsingleton_or_nontrivial (HRing X) with hs | hs
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine (Polynomial.modByMonic_eq_zero_iff_dvd hr.monic_swPoly).1
      (hr.eq_zero_of_eval₂ (fun i hi => ?_) ?_)
    · refine Polynomial.coeff_eq_zero_of_degree_lt ?_
      refine (Polynomial.degree_modByMonic_lt _ hr.monic_swPoly).trans_le
        (Polynomial.degree_le_natDegree.trans ?_)
      exact_mod_cast hr.natDegree_swPoly_le.trans hi
    · have h1 := congrArg (Polynomial.eval₂ (pullRing E.toBase) E.tautRing)
        (Polynomial.modByMonic_add_div q hr.swPoly)
      rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hr.eval₂_swPoly, zero_mul, add_zero,
        h] at h1

/-- The polynomial of a subbundle divides the polynomial of the bundle. -/
theorem HasRank.swPoly_dvd_of_le {E' : ProjectionBundle X V} {n' : ℕ} (hr : E.HasRank n)
    (hr' : E'.HasRank n') (h : ∀ x, E'.fiber x ≤ E.fiber x) : hr'.swPoly ∣ hr.swPoly := by
  let φ : FiberMap (.id X) E' E := ⟨.const X (.id ℝ V), fun x _ hv => h x hv, fun _ _ _ h => h⟩
  rw [hr'.swPoly_dvd_iff]
  have h1 := φ.pullRing_eval₂ hr.swPoly
  rw [hr.eval₂_swPoly, map_zero] at h1
  rw [h1]
  congr 1
  exact (Polynomial.map_id.symm.trans (congrArg (fun f => hr.swPoly.map f)
    (RingHom.ext fun z => (pullRing_id z).symm)))

/-- Over a point the polynomial of a bundle of rank `n` is `T^n`. -/
theorem HasRank.map_swPoly_const (hr : E.HasRank n) (x : X) :
    hr.swPoly.map (pullRing (.const Unit x)) = Polynomial.X ^ n := by
  have hT : (trivial Unit (E.fiber x)).HasRank n := fun _ => by
    rw [fiber_trivial, finrank_top, hr x]
  let φ : FiberMap (.const Unit x) (trivial Unit (E.fiber x)) E :=
    ⟨.const Unit (E.fiber x).subtypeL, fun _ v _ => v.2, fun _ _ _ h => Subtype.ext h⟩
  rw [hT.map_swPoly hr φ, hT.swPoly_trivial]

end ProjectionBundle

namespace MassAssignments

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ} {E E' : Fin k → ProjectionBundle X V} {n n' : Fin k → ℕ}

/-- **The number** `ι_k(E(1), …, E(k))`: the largest `j` such that `e_k^j` is not in the ideal
`(∑_s w_{n_r - s}(E(r)) x_r^s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`. The maximum exists for
`k ≥ 1`, `n_r ≥ 1` and nonempty `X`; see `isGreatest_bundleIota`. -/
def bundleIota (hE : ∀ r, (E r).HasRank (n r)) : ℕ :=
  sSup {j | eulerForm k (HRing X) ^ j ∉ swIdeal hE}

variable (hE : ∀ r, (E r).HasRank (n r)) (hE' : ∀ r, (E' r).HasRank (n' r))

theorem eulerForm_pow_notMem_anti {i j : ℕ} (hij : i ≤ j)
    (h : eulerForm k (HRing X) ^ j ∉ swIdeal hE) : eulerForm k (HRing X) ^ i ∉ swIdeal hE :=
  fun hi => h (Ideal.mem_of_dvd _ (pow_dvd_pow _ hij) hi)

/-- The power `e_k^d` is in the ideal for `k ≥ 1` and `d = dim V`. -/
theorem eulerForm_pow_finrank_mem (hk : 0 < k) :
    eulerForm k (HRing X) ^ finrank ℝ V ∈ swIdeal hE := by
  rw [← nzProd_cl_pow_eq_zero_iff]
  have h1 : FibProj.cl E ⟨0, hk⟩ ∣ Dickson.nzProd (FibProj.cl E) := by
    refine Dvd.dvd.trans (Eq.dvd ?_) (Finset.dvd_prod_of_mem
      (fun S : Finset (Fin k) => ∑ l ∈ S, FibProj.cl E l) (a := {⟨0, hk⟩})
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _⟩))
    exact (Finset.sum_singleton _ _).symm
  refine zero_dvd_iff.1 (dvd_trans (Eq.dvd ?_) (pow_dvd_pow_of_dvd h1 _))
  rw [FibProj.cl, ← map_pow, tautRing, ← cls_mono, mono_taut_finrank, map_zero, map_zero]

omit [FiniteDimensional ℝ V] in
include hE in
/-- The fibre product of the projective bundles of bundles of positive ranks over a nonempty space
is not empty. -/
theorem nonempty_fibProj [Nonempty X] (hn : ∀ r, 0 < n r) : Nonempty (FibProj E) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h : ∀ r, ∃ l, (E r).toBase l = x := fun r =>
    HasRank.toBase_surjective (r := n r - 1)
      (by rw [Nat.sub_add_cancel (hn r)]; exact hE r) x
  choose l hl using h
  exact ⟨⟨(x, l), hl⟩⟩

/-- **Existence of the maximum.** For `k ≥ 1`, bundles of positive ranks and nonempty `X` there is a
largest `j` such that `e_k^j` is not in the ideal of the relations. -/
theorem isGreatest_bundleIota [Nonempty X] (hk : 0 < k) (hn : ∀ r, 0 < n r) :
    IsGreatest {j | eulerForm k (HRing X) ^ j ∉ swIdeal hE} (bundleIota hE) := by
  have hb : BddAbove {j | eulerForm k (HRing X) ^ j ∉ swIdeal hE} :=
    ⟨finrank ℝ V, fun j hj => le_of_not_gt fun h =>
      eulerForm_pow_notMem_anti hE h.le hj (eulerForm_pow_finrank_mem hE hk)⟩
  refine ⟨Nat.sSup_mem ⟨0, ?_⟩ hb, fun j hj => le_csSup hb hj⟩
  have := nonempty_fibProj hE hn
  have := nontrivial_hRing (X := FibProj E)
  rw [Set.mem_ofPred_eq, ← nzProd_cl_pow_eq_zero_iff, pow_zero]
  exact one_ne_zero

/-- For `k ≥ 1`, bundles of positive ranks and nonempty `X`: `j ≤ ι_k(E(1), …, E(k))` if and only if
`e_k^j` is not in the ideal of the relations. -/
theorem le_bundleIota_iff [Nonempty X] (hk : 0 < k) (hn : ∀ r, 0 < n r) {j : ℕ} :
    j ≤ bundleIota hE ↔ eulerForm k (HRing X) ^ j ∉ swIdeal hE :=
  ⟨fun h => eulerForm_pow_notMem_anti hE h (isGreatest_bundleIota hE hk hn).1,
    fun h => (isGreatest_bundleIota hE hk hn).2 h⟩

/-- The ideal of the relations is smaller for larger bundles. -/
theorem swIdeal_le_of_le (h : ∀ r x, (E' r).fiber x ≤ (E r).fiber x) :
    swIdeal hE ≤ swIdeal hE' := by
  rw [swIdeal_eq_relIdeal, swIdeal_eq_relIdeal]
  exact relIdeal_le_of_dvd fun r => (hE r).swPoly_dvd_of_le (hE' r) (h r)

/-- **Subbundles.** If `E'(r)` is a subbundle of `E(r)` for all `r`, then
`ι_k(E'(1), …, E'(k)) ≤ ι_k(E(1), …, E(k))`. -/
theorem bundleIota_mono [Nonempty X] (hk : 0 < k) (hn' : ∀ r, 0 < n' r)
    (h : ∀ r x, (E' r).fiber x ≤ (E r).fiber x) : bundleIota hE' ≤ bundleIota hE := by
  have hn : ∀ r, 0 < n r := fun r => by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (hn' r).trans_le (by rw [← hE' r x, ← hE r x]; exact Submodule.finrank_mono (h r x))
  rw [le_bundleIota_iff hE hk hn]
  exact fun h1 => (isGreatest_bundleIota hE' hk hn').1 (swIdeal_le_of_le hE hE' h h1)

/-- If `e_k^j` is not in the ideal `(x₁^{n₁}, …, x_k^{n_k})` of `𝔽₂[x₁, …, x_k]`, then it is not in
the ideal of the relations of bundles of ranks `n₁, …, n_k`. -/
theorem eulerForm_pow_notMem_of_eulerPowNotMem [Nonempty X] {j : ℕ} (h : EulerPowNotMem n j) :
    eulerForm k (HRing X) ^ j ∉ swIdeal hE := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := nontrivial_hRing (X := Unit)
  have : CharP (HRing Unit) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
    (one_add_one_eq_two.symm.trans (hRing_add_self 1))
  rw [swIdeal_eq_relIdeal]
  exact h.rel_of_map (pullRing (.const Unit x)) fun r => (hE r).map_swPoly_const x

/-- **Comparison with trivial bundles.** `ι_k(n₁, …, n_k) ≤ ι_k(E(1), …, E(k))` for bundles of
positive ranks `n₁, …, n_k` over a nonempty space, `k ≥ 1`. -/
theorem iota_le_bundleIota [Nonempty X] (hk : 0 < k) (hn : ∀ r, 0 < n r) :
    iota n ≤ bundleIota hE :=
  (le_bundleIota_iff hE hk hn).2
    (eulerForm_pow_notMem_of_eulerPowNotMem hE ((eulerPowNotMem_iff_le_iota hk hn).2 le_rfl))

end MassAssignments

end TopComb
