module

public import TopComb.MetricThickening.Vietoris.Basic
public import TopComb.MetricThickening.Vietoris.Reweight
public import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Partitions of unity at the scales `2⁻ⁿ`

Let `X` be a metric space. A `TopComb.ScalePartition` of `X` consists of a locally finite partition
of unity for every `n`, whose functions are positive only on sets of diameter at most `2⁻ⁿ`, and of
a point for every function at which it is positive. It exists for every metric space
(`TopComb.ScalePartition.nonempty`).

For a finite set `A` of functions of the `n`th partition let `h = ∑ a ∈ A, λ_a`
(`TopComb.ScalePartition.bump`). The pair `(n, A)` is *good* for a finitely supported probability
measure `ν` with respect to a simplicial complex `K` (`TopComb.ScalePartition.IsGood`) if

* `n ≥ 1`, and every nonempty finite set of points at which `h` is positive is a face of `K`;
* the numbers `∫ λ_a dν` with `a ∈ A` are larger than those with `a ∉ A`;
* `∫ (1 - h(x)) (1 + d(x, x₀)) dν(x) < 2⁻ⁿ⁻¹`: little mass is lost outside the set where `h` is
  positive.

If `K` has open faces and the support of `ν` is a face of `K`, then for every large `n` there is a
set `A` such that `(n, A)` is good for `ν` (`eventually_exists_isGood`).

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Set Metric Filter Topology Function

universe u

namespace TopComb

open FiniteProbability

/-- A locally finite partition of unity on `X` for every `n`, whose functions are positive only on
sets of diameter at most `2⁻ⁿ`, with a point for every function at which it is positive. -/
structure ScalePartition (X : Type u) [MetricSpace X] where
  /-- The index set of the `n`th partition. -/
  Index : ℕ → Type u
  /-- The functions of the partitions. -/
  fn : ∀ n, Index n → X → ℝ
  continuous_fn : ∀ n a, Continuous (fn n a)
  fn_nonneg : ∀ n a x, 0 ≤ fn n a x
  locallyFinite_fn : ∀ n, LocallyFinite fun a => support (fn n a)
  finsum_fn : ∀ n x, ∑ᶠ a, fn n a x = 1
  dist_le : ∀ n a x y, 0 < fn n a x → 0 < fn n a y → dist x y ≤ (1 / 2) ^ n
  /-- A point at which the function with index `a` is positive. -/
  point : ∀ n, Index n → X
  fn_point_pos : ∀ n a, 0 < fn n a (point n a)

namespace ScalePartition

variable {X : Type u} [MetricSpace X]

/-- Every metric space has locally finite partitions of unity at all scales. -/
theorem nonempty (X : Type u) [MetricSpace X] : Nonempty (ScalePartition X) := by
  classical
  have h (n : ℕ) : ∃ f : PartitionOfUnity X X,
      f.IsSubordinate fun x => ball x ((1 / 2 : ℝ) ^ n / 2) :=
    PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun _ => isOpen_ball)
      fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (by positivity)⟩
  choose f hf using h
  refine ⟨{
    Index := fun n => {a : X // ∃ x, 0 < f n a x}
    fn := fun n a => f n a
    continuous_fn := fun n a => (f n a).continuous
    fn_nonneg := fun n a x => (f n).nonneg a x
    locallyFinite_fn := fun n =>
      (f n).locallyFinite.comp_injective Subtype.val_injective
    finsum_fn := fun n x => ?_
    dist_le := fun n a x y hx hy => ?_
    point := fun n a => a.2.choose
    fn_point_pos := fun n a => a.2.choose_spec }⟩
  · rw [← (f n).sum_eq_one (mem_univ x)]
    refine (finsum_subtype_eq_finsum_cond (f := fun a => f n a x)
      fun a => ∃ x, 0 < f n a x).trans (finsum_congr fun a => ?_)
    by_cases ha : ∃ x, 0 < f n a x
    · exact finsum_eq_if.trans (ite_eq_left ha)
    · exact (finsum_eq_if.trans (ite_eq_right ha)).trans
        (le_antisymm (not_lt.1 fun h => ha ⟨x, h⟩) ((f n).nonneg a x)).symm
  · have hx' := mem_ball.1 (hf n a (subset_closure hx.ne'))
    have hy' := mem_ball.1 (hf n a (subset_closure hy.ne'))
    linarith [dist_triangle_right x y a.1]

variable (P : ScalePartition X)

/-- The function `h = ∑ a ∈ A, λ_a` of a finite set `A` of indices. -/
def bump (n : ℕ) (A : Finset (P.Index n)) (x : X) : ℝ := ∑ a ∈ A, P.fn n a x

theorem continuous_bump (n : ℕ) (A : Finset (P.Index n)) : Continuous (P.bump n A) :=
  continuous_finsetSum _ fun a _ => P.continuous_fn n a

theorem bump_nonneg (n : ℕ) (A : Finset (P.Index n)) (x : X) : 0 ≤ P.bump n A x :=
  Finset.sum_nonneg fun a _ => P.fn_nonneg n a x

theorem bump_mono (n : ℕ) {A B : Finset (P.Index n)} (h : A ⊆ B) (x : X) :
    P.bump n A x ≤ P.bump n B x :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun a _ _ => P.fn_nonneg n a x

/-- The function of a set that contains all indices `a` with `λ_a(x) > 0` is one at `x`. -/
theorem bump_eq_one {n : ℕ} {A : Finset (P.Index n)} {x : X} (h : ∀ a, 0 < P.fn n a x → a ∈ A) :
    P.bump n A x = 1 := by
  rw [← P.finsum_fn n x]
  exact (finsum_eq_sum_of_support_subset _ fun a ha =>
    h a (lt_of_le_of_ne (P.fn_nonneg n a x) (Ne.symm ha))).symm

theorem bump_le_one (n : ℕ) (A : Finset (P.Index n)) (x : X) : P.bump n A x ≤ 1 := by
  classical
  have h := P.bump_eq_one (A := A ∪ ((P.locallyFinite_fn n).point_finite x).toFinset) (x := x)
    fun a ha => Finset.mem_union_right _ (by simpa using ha.ne')
  exact (P.bump_mono n Finset.subset_union_left x).trans_eq h

theorem fn_le_one (n : ℕ) (a : P.Index n) (x : X) : P.fn n a x ≤ 1 := by
  simpa [bump] using P.bump_le_one n {a} x

/-- The mass `c_a(ν) = ∫ λ_a dν`. -/
def mass (n : ℕ) (a : P.Index n) (ν : FiniteProbability X) : ℝ := linearExt (P.fn n a) ν

theorem mass_nonneg (n : ℕ) (a : P.Index n) (ν : FiniteProbability X) : 0 ≤ P.mass n a ν :=
  linearExt_nonneg ν fun x _ => P.fn_nonneg n a x

theorem mass_le_one (n : ℕ) (a : P.Index n) (ν : FiniteProbability X) : P.mass n a ν ≤ 1 :=
  (linearExt_mono ν fun x _ => P.fn_le_one n a x).trans_eq (linearExt_const 1 ν)

/-- The difference between the least mass `c_a(ν)` with `a ∈ A` and the supremum of the masses
`c_a(ν)` with `a ∉ A`. -/
def gap (n : ℕ) (A : Finset (P.Index n)) (ν : FiniteProbability X) : ℝ :=
  (⨅ a : {a // a ∈ A}, P.mass n a ν) - ⨆ a : {a // a ∉ A}, P.mass n a ν

/-- The weighted lost mass `∫ (1 - h(x)) (1 + d(x, x₀)) dν(x)`. -/
def loss (x₀ : X) (n : ℕ) (A : Finset (P.Index n)) (ν : FiniteProbability X) : ℝ :=
  linearExt (fun x => (1 - P.bump n A x) * radialWeight x₀ x) ν

theorem loss_nonneg (x₀ : X) (n : ℕ) (A : Finset (P.Index n)) (ν : FiniteProbability X) :
    0 ≤ P.loss x₀ n A ν :=
  linearExt_nonneg ν fun x _ =>
    mul_nonneg (sub_nonneg.2 (P.bump_le_one n A x)) (radialWeight_nonneg x₀ x)

/-- The pair `(n, A)` is admissible for `K`: `n ≥ 1`, `A` is not empty, and every nonempty finite
set of points at which `h_A` is positive is a face of `K`. -/
structure IsAdmissible (K : AbstractSimplicialComplex X) (n : ℕ) (A : Finset (P.Index n)) :
    Prop where
  one_le : 1 ≤ n
  nonempty : A.Nonempty
  mem : ∀ σ : Finset X, σ.Nonempty → (∀ x ∈ σ, 0 < P.bump n A x) → σ ∈ K

/-- The pair `(n, A)` is good for `ν`: it is admissible, the masses of the indices in `A` are larger
than the others, and the weighted lost mass is less than `2⁻ⁿ⁻¹`. -/
structure IsGood (K : AbstractSimplicialComplex X) (x₀ : X) (n : ℕ) (A : Finset (P.Index n))
    (ν : FiniteProbability X) : Prop extends P.IsAdmissible K n A where
  gap_pos : 0 < P.gap n A ν
  loss_lt : P.loss x₀ n A ν < (1 / 2) ^ (n + 1)

/-- **Good pairs at all small scales.** If `K` has open faces and the support of `ν` is a face of
`K`, then for every large `n` there is a set `A` such that `(n, A)` is good for `ν`. -/
theorem eventually_exists_isGood {K : AbstractSimplicialComplex X} (hK : HasOpenFaces K) (x₀ : X)
    {ν : FiniteProbability X} (hν : ν.weights.support ∈ K) :
    ∀ᶠ n in atTop, ∃ A, P.IsGood K x₀ n A ν := by
  classical
  obtain ⟨U, hUo, hνU, hU⟩ := hK _ hν
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x ∈ ν.weights.support, ball x ε ⊆ U := by
    choose! r hr hrU using fun x hx => Metric.isOpen_iff.1 hUo x (hνU hx)
    refine ⟨ν.weights.support.inf' ν.support_nonempty r, ?_, fun x hx =>
      (ball_subset_ball (Finset.inf'_le _ hx)).trans (hrU x hx)⟩
    exact (Finset.lt_inf'_iff _).2 hr
  have hlim : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < ε :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const hε
  filter_upwards [hlim, eventually_ge_atTop 1] with n hn hn1
  -- the indices of positive mass
  have hfin : {a | 0 < P.mass n a ν}.Finite := by
    refine (ν.weights.support.finite_toSet.biUnion fun x _ =>
      (P.locallyFinite_fn n).point_finite x).subset fun a ha => ?_
    obtain ⟨x, hx, hax⟩ := (linearExt_pos_iff (P.fn_nonneg n a) ν).1 ha
    exact mem_iUnion₂.2 ⟨x, hx, hax.ne'⟩
  have hmem {a} : a ∈ hfin.toFinset ↔ 0 < P.mass n a ν := by simp
  have hone : ∀ x ∈ ν.weights.support, P.bump n hfin.toFinset x = 1 := fun x hx =>
    P.bump_eq_one fun a ha => hmem.2 ((linearExt_pos_iff (P.fn_nonneg n a) ν).2 ⟨x, hx, ha⟩)
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := ν.support_nonempty
    by_contra h
    have := hone x hx
    simp [bump, Finset.not_nonempty_iff_eq_empty.1 h] at this
  refine ⟨hfin.toFinset, ⟨hn1, hne, fun σ hσ h => hU σ hσ fun x hx => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, ha, hax⟩ := Finset.exists_lt_of_sum_lt (s := hfin.toFinset) (f := fun _ => (0 : ℝ))
      (g := fun a => P.fn n a x) (by simpa [bump] using h x hx)
    obtain ⟨y, hy, hay⟩ := (linearExt_pos_iff (P.fn_nonneg n a) ν).1 (hmem.1 ha)
    exact hεU y hy (mem_ball.2 ((P.dist_le n a x y hax hay).trans_lt hn))
  · have h1 : 0 < ⨅ a : {a // a ∈ hfin.toFinset}, P.mass n a ν := by
      have : Nonempty {a // a ∈ hfin.toFinset} := hne.to_subtype
      obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := fun a : {a // a ∈ hfin.toFinset} =>
        P.mass n a ν)
      rw [← ha]
      exact hmem.1 a.2
    have h2 : (⨆ a : {a // a ∉ hfin.toFinset}, P.mass n a ν) ≤ 0 :=
      Real.iSup_nonpos fun a => not_lt.1 fun h => a.2 (hmem.2 h)
    rw [gap]
    linarith
  · rw [loss, linearExt_congr (g := fun _ => 0) ν fun x hx => by simp [hone x hx], linearExt_const]
    positivity

end ScalePartition

end TopComb
