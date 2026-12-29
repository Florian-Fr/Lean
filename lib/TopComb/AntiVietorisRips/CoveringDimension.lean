module

public import TopComb.AntiVietorisRips.Strata
public import TopComb.Cech.TopDegreeBasic
public import TopComb.Dimension.ManifoldDimension
public import TopComb.Dimension.PaperLib

@[expose] public section

/-!
# The covering dimension of anti-Vietoris–Rips metric thickenings

Let `X` be a compact metric space of covering dimension at most `n`, let `r > 0`, and let `p` be
the packing number `pack X r`.

* `TopComb.AntiVietorisRips.hasCoveringDimLE_thickening`: the covering dimension of `AVR^m(X; r)`
  is at most `(n + 1)p - 1`.
* `TopComb.AntiVietorisRips.hasCoveringDimLE_thickening_of_chartedSpace`: the same for a compact
  metric space that is an `n`-manifold, for instance for a compact Riemannian `n`-manifold with its
  distance (Theorem 6.1 of H. Adams, A. Elchesen, S. Mallick, M. Moy, *Anti-Vietoris–Rips metric
  thickenings and Borsuk graphs*, arXiv:2503.08862).
* `TopComb.AntiVietorisRips.subsingleton_cohomology_thickening_of_chartedSpace`: the Čech cohomology
  of `AVR^m(X; r)` vanishes in all degrees `k ≥ (n + 1)p` (Corollary 6.2 there).

A law with `m` atoms is given by `m` points and by a point of the simplex of dimension `m - 1`; the
bound is `mn + (m - 1)` for `m ≤ p`.
-/

noncomputable section

open Set Topology TopologicalSpace TopComb.FiniteProbability

namespace TopComb.AntiVietorisRips

universe u v

variable {X : Type u} [MetricSpace X] {r : ℝ} {n : ℕ}

/-- The power `Xᵐ` of a separable metric space of dimension at most `n` has dimension at most `mn`.
-/
theorem hasCoveringDimLE_pi [SeparableSpace X] (hX : HasCoveringDimLE X n) (m : ℕ) :
    HasCoveringDimLE (Fin m → X) (m * n) := by
  induction m with
  | zero =>
    rw [zero_mul]
    exact hasCoveringDimLE_zero_of_subsingleton (X := Fin 0 → X)
  | succ m ih =>
    have h := hasCoveringDimLE_prod hX ih
    rw [show n + m * n = (m + 1) * n by ring] at h
    have hf : IsEmbedding fun y : Fin (m + 1) → X => (y 0, fun i : Fin m => y i.succ) :=
      Function.LeftInverse.isEmbedding (f := fun q : X × (Fin m → X) => Fin.cons q.1 q.2)
        (fun y => Fin.cons_self_tail y) (by fun_prop) (by fun_prop)
    exact hf.hasCoveringDimLE h

/-- The standard simplex with `m` vertices has dimension at most `m - 1`. -/
theorem hasCoveringDimLE_simplexWeights (m : ℕ) (hm : 1 ≤ m) :
    HasCoveringDimLE (simplexWeights m) (m - 1) := by
  classical
  refine hasCoveringDimLE_simplices (T := {Finset.univ.image fun i : Fin m => Pi.single i (1 : ℝ)})
    (Set.finite_singleton _) ?_ fun w hw => ?_
  · rintro _ rfl
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · refine mem_iUnion₂.2 ⟨_, rfl, ?_⟩
    have h : w = ∑ i, w i • (Pi.single i 1 : Fin m → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))

/-- The parameters of the laws with `m` atoms have dimension at most `mn + (m - 1)`. -/
theorem hasCoveringDimLE_params [SeparableSpace X] (hX : HasCoveringDimLE X n) {m : ℕ}
    (hm : 1 ≤ m) : HasCoveringDimLE (Params X r m) (m * n + (m - 1)) := by
  let f : Params X r m → (Fin m → X) × simplexWeights m := fun p => (p.pt, ⟨p.wt, p.wt_mem⟩)
  have hf : IsEmbedding f := by
    have h1 : Continuous f := Params.continuous_pt.prodMk (Params.continuous_wt.subtype_mk _)
    have h2 : Continuous (Prod.map id Subtype.val :
        (Fin m → X) × simplexWeights m → (Fin m → X) × (Fin m → ℝ)) :=
      continuous_id.prodMap continuous_subtype_val
    exact .of_comp h1 h2 (IsEmbedding.subtypeVal (p := fun p : (Fin m → X) × (Fin m → ℝ) =>
      p.2 ∈ simplexWeights m ∧ ∀ i j, i ≠ j → r ≤ dist (p.1 i) (p.1 j)))
  exact hf.hasCoveringDimLE
    (hasCoveringDimLE_prod (hasCoveringDimLE_pi hX m) (hasCoveringDimLE_simplexWeights m hm))

/-- **The covering dimension of `AVR^m(X; r)`** is at most `(n + 1)p - 1` for a compact metric space
`X` of covering dimension at most `n`, `r > 0`, and the packing number `p = pack X r`. -/
theorem hasCoveringDimLE_thickening [CompactSpace X] (hX : HasCoveringDimLE X n) (hr : 0 < r) :
    HasCoveringDimLE (Thickening X r) ((n + 1) * pack X r - 1) := by
  refine hasCoveringDimLE_of_params hr fun m hm hmp => (hasCoveringDimLE_params hX hm).mono ?_
  have h1 : (n + 1) * m ≤ (n + 1) * pack X r := Nat.mul_le_mul_left _ hmp
  have h2 : (n + 1) * m = m * n + m := by ring
  omega

/-- **Theorem 6.1 of arXiv:2503.08862**: let `M` be a compact manifold of dimension `n` with a
metric (for instance the distance of a Riemannian metric), let `r > 0` and `p = pack M r`. Then the
covering dimension of `AVR^m(M; r)` is at most `(n + 1)p - 1`. -/
theorem hasCoveringDimLE_thickening_of_chartedSpace {M : Type u} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hr : 0 < r) :
    HasCoveringDimLE (Thickening M r) ((n + 1) * pack M r - 1) := by
  refine hasCoveringDimLE_thickening (coveringDim_le_iff.1 ?_) hr
  refine coveringDim_le_of_forall_isLocallyEuclideanAt fun x => ⟨n, le_rfl, ?_⟩
  simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x

/-- **Corollary 6.2 of arXiv:2503.08862**: for a compact manifold `M` of dimension `n` with a
metric, `r > 0` and `p = pack M r`, the Čech cohomology of `AVR^m(M; r)` with coefficients in every
module vanishes in all degrees `k ≥ (n + 1)p`. -/
theorem subsingleton_cohomology_thickening_of_chartedSpace {M : Type u} [MetricSpace M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hr : 0 < r)
    {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R) {k : ℕ} (hk : (n + 1) * pack M r ≤ k) :
    Subsingleton (Cech.cohomology PUnit.{1} (Thickening M r) ∅ A k) := by
  refine Cech.subsingleton_cohomology_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2
    (hasCoveringDimLE_thickening_of_chartedSpace (n := n) hr)) _ A ?_
  have h1 : 1 ≤ pack M r := card_le_pack (T := {Classical.arbitrary M}) hr (by simp)
  have h2 : 1 * 1 ≤ (n + 1) * pack M r := Nat.mul_le_mul (Nat.le_add_left 1 n) h1
  omega

end TopComb.AntiVietorisRips
