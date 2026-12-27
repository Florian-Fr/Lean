module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TopComb.AbstractConvexity.Halfspace
public import TopComb.AbstractConvexity.Helly
public import TopComb.Piercing.WeakColorfulHelly

/-!
# Solution sets of polynomial inequalities

Let `𝓑_k^d` be the family of the solution sets in `ℝ^d` of systems of strict and nonstrict
polynomial inequalities of degree at most `k`. It is a convexity space, and for `k = 1` its members
are intersections of open and closed affine halfspaces. For `k ≥ 2` and `d ≥ 1` every intersection
pattern of a finite set system occurs in `𝓑_k^d`. In particular there are arbitrarily large
subfamilies in which all `t`-tuples and no `(t + 1)`-tuples have a common point. So `𝓑_k^d` does not
have the fractional Helly property for `t`-tuples, for any `t`. This answers a conjecture of
I. Bárány and G. Kalai in the negative.

* `TopComb.AbstractConvexity.polynomialConvexity`: the convexity space `𝓑_k^d`, for polynomials in
  variables indexed by `σ`.
* `TopComb.AbstractConvexity.polynomialSolutionSets`: the solution sets of finite systems. The
  systems in the definition of `𝓑_k^d` can be infinite, and for `k ≥ 2` all subsets of `ℝ^d` belong
  to it. The next statements are for finite systems.
* `TopComb.AbstractConvexity.setOf_apply_mem_finite_mem_solutionSets`: for a finite set `S ⊆ ℝ` the
  set `{x | x i ∈ S}` is the solution set of a finite system of degree at most 2.
* `TopComb.AbstractConvexity.exists_polynomialConvexity_same_intersections`: **all finite
  intersection patterns occur for finite systems** if `k ≥ 2` and `d ≥ 1`.
* `TopComb.AbstractConvexity.exists_polynomialConvexity_nonempty_iff_card_le`: `N` distinct solution
  sets in which exactly the subfamilies with at most `t` members have a common point.
* `TopComb.AbstractConvexity.fractionalHellyNumber_polynomialSolutionSets`: the fractional Helly
  number for finite systems is infinite.
* `TopComb.AbstractConvexity.fractionalHellyNumber_polynomialConvexity`,
  `TopComb.AbstractConvexity.hellyNumber_polynomialConvexity`,
  `TopComb.AbstractConvexity.radonNumber_polynomialConvexity`: the three numbers are infinite.

The solution sets of single inequalities are halfspaces of `𝓑_k^d`. They form a separating family,
and their dual VC dimension is at most the dimension of the space of polynomials of degree at most
`k`. So the condition on the Radon number cannot be omitted in
`TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparatingFamily`. For `k ≥ 2` the space
has further halfspaces, for example all finite subsets of the line, and the dual VC dimension of the
family of all halfspaces is infinite.

* `TopComb.AbstractConvexity.isSeparatingFamily_polynomialHalfspaces`,
  `TopComb.AbstractConvexity.dualVCDimLE_polynomialHalfspaces`.
* `TopComb.AbstractConvexity.not_dualVCDimLE_halfspaces_polynomialConvexity`.

## References

* I. Bárány, G. Kalai, *Helly-type problems*, Bull. Amer. Math. Soc. 59 (2022), 471–502,
  Conjecture 2.9.
* A. F. Holmsen, Z. Patáková, *The fractional Helly number for separable convexity spaces*,
  arXiv:2412.01445.
-/

@[expose] public section

open Finset MvPolynomial TopComb.Piercing

namespace TopComb.AbstractConvexity

variable {σ ι Y : Type*} {k : ℕ}

/-! ### The convexity space -/

variable (σ k) in
/-- The convexity space `𝓑_k^d` of the solution sets in `σ → ℝ` of systems of polynomial
inequalities `0 ≤ p x`, `p ∈ P`, and `0 < q x`, `q ∈ Q`, where all polynomials have degree at most
`k`. The systems can be infinite, so that the family is closed under intersections. For finite `σ`
and `k ≥ 2` it therefore contains every subset `A` of `σ → ℝ`, as the intersection of the sets
`{y | 0 < |y - x| ^ 2}`, `x ∉ A`. The solution sets of finite systems are `polynomialSolutionSets`.
-/
def polynomialConvexity : Convex.ClosureSpace (σ → ℝ) where
  sets := {A | ∃ P Q : Set (MvPolynomial σ ℝ), (∀ p ∈ P, p.totalDegree ≤ k) ∧
    (∀ q ∈ Q, q.totalDegree ≤ k) ∧
    A = {x | (∀ p ∈ P, 0 ≤ eval x p) ∧ ∀ q ∈ Q, 0 < eval x q}}
  empty_mem := ⟨∅, {0}, by simp, by simp, by ext; simp⟩
  univ_mem := ⟨∅, ∅, by simp, by simp, by ext; simp⟩
  sInter_mem D hD := by
    refine ⟨{p | p.totalDegree ≤ k ∧ ∀ x ∈ ⋂₀ D, 0 ≤ eval x p},
      {q | q.totalDegree ≤ k ∧ ∀ x ∈ ⋂₀ D, 0 < eval x q}, fun p hp => hp.1, fun q hq => hq.1, ?_⟩
    ext x
    refine ⟨fun hx => ⟨fun p hp => hp.2 x hx, fun q hq => hq.2 x hx⟩, fun hx A hA => ?_⟩
    obtain ⟨P, Q, hP, hQ, rfl⟩ := hD hA
    exact ⟨fun p hp => hx.1 p ⟨hP p hp, fun y hy => (hy _ hA).1 p hp⟩,
      fun q hq => hx.2 q ⟨hQ q hq, fun y hy => (hy _ hA).2 q hq⟩⟩

variable (σ k) in
/-- The solution sets of single polynomial inequalities `0 ≤ p x` and `0 < p x` of degree at most
`k`. -/
def polynomialHalfspaces : Set (Set (σ → ℝ)) :=
  {γ | ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ k ∧
    (γ = {x | 0 ≤ eval x p} ∨ γ = {x | 0 < eval x p})}

/-- The convex sets are the solution sets of systems of polynomial inequalities. -/
theorem mem_polynomialConvexity_sets {A : Set (σ → ℝ)} :
    A ∈ (polynomialConvexity σ k).sets ↔ ∃ P Q : Set (MvPolynomial σ ℝ),
      (∀ p ∈ P, p.totalDegree ≤ k) ∧ (∀ q ∈ Q, q.totalDegree ≤ k) ∧
      A = {x | (∀ p ∈ P, 0 ≤ eval x p) ∧ ∀ q ∈ Q, 0 < eval x q} := Iff.rfl

variable (σ k) in
/-- The solution sets in `σ → ℝ` of finite systems of polynomial inequalities `0 ≤ p x`, `p ∈ P`,
and `0 < q x`, `q ∈ Q`, where all polynomials have degree at most `k`. -/
def polynomialSolutionSets : Set (Set (σ → ℝ)) :=
  {A | ∃ P Q : Finset (MvPolynomial σ ℝ), (∀ p ∈ P, p.totalDegree ≤ k) ∧
    (∀ q ∈ Q, q.totalDegree ≤ k) ∧
    A = {x | (∀ p ∈ P, 0 ≤ eval x p) ∧ ∀ q ∈ Q, 0 < eval x q}}

/-- The solution sets of finite systems belong to `𝓑_k^d`. -/
theorem polynomialSolutionSets_subset_sets :
    polynomialSolutionSets σ k ⊆ (polynomialConvexity σ k).sets :=
  fun _ ⟨P, Q, hP, hQ, hA⟩ => ⟨P, Q, hP, hQ, by simpa using hA⟩

/-- The space `𝓑_k^d` is monotone in `k`. -/
theorem polynomialConvexity_sets_mono {l : ℕ} (hkl : k ≤ l) :
    (polynomialConvexity σ k).sets ⊆ (polynomialConvexity σ l).sets :=
  fun _ ⟨P, Q, hP, hQ, hA⟩ =>
    ⟨P, Q, fun p hp => (hP p hp).trans hkl, fun q hq => (hQ q hq).trans hkl, hA⟩

/-- The solution set of a single inequality belongs to `𝓑_k^d`. -/
theorem polynomialHalfspaces_subset_sets :
    polynomialHalfspaces σ k ⊆ (polynomialConvexity σ k).sets := by
  rintro γ ⟨p, hp, rfl | rfl⟩
  · exact ⟨{p}, ∅, by simpa using hp, by simp, by simp⟩
  · exact ⟨∅, {p}, by simp, by simpa using hp, by simp⟩

/-- The complement of the solution set of a single inequality is of the same form. -/
theorem compl_mem_polynomialHalfspaces {γ : Set (σ → ℝ)} (h : γ ∈ polynomialHalfspaces σ k) :
    γᶜ ∈ polynomialHalfspaces σ k := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨-p, by rwa [totalDegree_neg], ?_⟩
  rcases h with rfl | rfl
  · right
    ext x
    simp
  · left
    ext x
    simp

/-- The solution sets of single inequalities are halfspaces. -/
theorem polynomialHalfspaces_subset_halfspaces :
    polynomialHalfspaces σ k ⊆ halfspaces (polynomialConvexity σ k) := fun _ hγ =>
  ⟨polynomialHalfspaces_subset_sets hγ,
    polynomialHalfspaces_subset_sets (compl_mem_polynomialHalfspaces hγ)⟩

/-- A set belongs to `𝓑_k^d` if and only if every point of its complement is separated from it by a
single polynomial inequality of degree at most `k`. -/
theorem mem_polynomialConvexity_iff_exists_separating {A : Set (σ → ℝ)} :
    A ∈ (polynomialConvexity σ k).sets ↔
      ∀ x ∉ A, ∃ γ ∈ polynomialHalfspaces σ k, A ⊆ γ ∧ x ∉ γ := by
  constructor
  · rintro ⟨P, Q, hP, hQ, rfl⟩ x hx
    simp only [Set.mem_ofPred_eq, not_and_or, not_forall] at hx
    rcases hx with ⟨p, hp, hpx⟩ | ⟨q, hq, hqx⟩
    · exact ⟨_, ⟨p, hP p hp, Or.inl rfl⟩, fun y hy => hy.1 p hp, hpx⟩
    · exact ⟨_, ⟨q, hQ q hq, Or.inr rfl⟩, fun y hy => hy.2 q hq, hqx⟩
  · intro h
    have hA : A = ⋂₀ {γ ∈ polynomialHalfspaces σ k | A ⊆ γ} := by
      refine Set.Subset.antisymm (fun x hx γ hγ => hγ.2 hx) fun x hx => ?_
      by_contra hxA
      obtain ⟨γ, hγ, hAγ, hxγ⟩ := h x hxA
      exact hxγ (hx γ ⟨hγ, hAγ⟩)
    rw [hA]
    exact (polynomialConvexity σ k).sInter_mem fun γ hγ => polynomialHalfspaces_subset_sets hγ.1

variable (σ k) in
/-- The convexity space `𝓑_k^d` is separable (Section 1.3 of arXiv:2412.01445). -/
theorem isSeparable_polynomialConvexity : IsSeparable (polynomialConvexity σ k) :=
  fun _ hS x hx =>
    (mem_polynomialConvexity_iff_exists_separating.1 hS x hx).imp fun _ hγ =>
      ⟨polynomialHalfspaces_subset_halfspaces hγ.1, hγ.2⟩

variable (σ k) in
/-- The solution sets of single inequalities of degree at most `k` are a separating family of
`𝓑_k^d`. -/
theorem isSeparatingFamily_polynomialHalfspaces :
    IsSeparatingFamily (polynomialConvexity σ k) (polynomialHalfspaces σ k) where
  mem_sets _ hγ := polynomialHalfspaces_subset_sets hγ
  exists_separating S _ x hx := by
    obtain ⟨γ, hγ, hSγ, hxγ⟩ := mem_polynomialConvexity_iff_exists_separating.1
      ((polynomialConvexity σ k).hull_mem S) x hx
    exact ⟨γ, hγ, (Convex.ClosureSpace.subset_hull _ S).trans hSγ, hxγ⟩

variable (σ k) in
/-- The dual VC dimension of the solution sets in `ℝ^d` of single polynomial inequalities of degree
at most `k` is at most the dimension of the space of these polynomials. More polynomials `p i` than
this dimension satisfy a relation `∑ i, c i * p i = 0` with `c ≠ 0`. In one of the two regions of
the Venn diagram that are given by the signs of `c` and of `-c` all terms have the same weak sign,
and one term is nonzero. -/
theorem dualVCDimLE_polynomialHalfspaces [Finite σ] :
    DualVCDimLE (polynomialHalfspaces σ k) (Module.finrank ℝ (restrictTotalDegree σ ℝ k)) := by
  rintro ⟨γ, hγ, hT⟩
  choose p hp hγp using hγ
  let v (i) : restrictTotalDegree σ ℝ k := ⟨p i, (mem_restrictTotalDegree _ _ _).2 (hp i)⟩
  have hv : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hv
  have hsum (x : σ → ℝ) : ∑ i, c i * eval x (p i) = 0 := by
    have h1 := congrArg (fun q : restrictTotalDegree σ ℝ k => eval x (q : MvPolynomial σ ℝ)) hc
    simpa [v, smul_eval] using h1
  -- the region of the signs of a relation: all terms are nonnegative, so all terms vanish
  have key (c : _ → ℝ) (hsum : ∀ x, ∑ i, c i * eval x (p i) = 0) :
      ∃ x, (∀ i, x ∈ γ i ↔ 0 < c i) ∧ ∀ i, c i * eval x (p i) = 0 := by
    obtain ⟨x, hx⟩ := hT {i | 0 < c i}
    refine ⟨x, hx, fun i => (sum_eq_zero_iff_of_nonneg fun i _ => ?_).1 (hsum x) i (mem_univ i)⟩
    have hxi := hx i
    rcases lt_or_ge 0 (c i) with h | h
    · refine mul_nonneg h.le ?_
      rcases hγp i with h' | h' <;> rw [h'] at hxi
      · exact hxi.2 h
      · exact (show 0 < eval x (p i) from hxi.2 h).le
    · refine mul_nonneg_of_nonpos_of_nonpos h ?_
      have h1 := mt hxi.1 (not_lt.2 h)
      rcases hγp i with h' | h' <;> rw [h'] at h1
      · exact (not_le.1 h1).le
      · exact not_lt.1 h1
  obtain ⟨x, hx, hx0⟩ := key c hsum
  obtain ⟨y, hy, hy0⟩ := key (fun i => -c i) fun x => by simp [hsum x]
  have hxj : eval x (p j) = 0 := (mul_eq_zero.1 (hx0 j)).resolve_left hj
  have hyj : eval y (p j) = 0 := (mul_eq_zero.1 (hy0 j)).resolve_left (neg_ne_zero.2 hj)
  -- both points are zeros of `p j`, but exactly one of them belongs to `γ j`
  have hxy : x ∈ γ j ↔ y ∈ γ j := by
    rcases hγp j with h | h <;> rw [h] <;> simp [hxj, hyj]
  rw [hx j, hy j] at hxy
  rcases lt_or_gt_of_ne hj with h | h
  · exact absurd (hxy.2 (neg_pos.2 h)) (not_lt.2 h.le)
  · exact absurd (hxy.1 h) (not_lt.2 (neg_nonpos.2 h.le))

/-! ### Finite sets and intersection patterns -/

/-- **Finite sets of values of a coordinate** (proof of Proposition 3 of arXiv:2412.01445): for a
finite set `S` of real numbers and `k ≥ 2` the set `{x | x i ∈ S}` is the solution set of a finite
system of polynomial inequalities of degree at most `k`. The inequalities are
`0 ≤ (x i - a) (x i - b)` for all `a < b` in `S` without an element of `S` between them, and
`min S ≤ x i ≤ max S`. In particular all finite subsets of the real line are solution sets of
finite systems of quadratic inequalities. -/
theorem setOf_apply_mem_finite_mem_solutionSets (hk : 2 ≤ k) (i : σ) {S : Set ℝ}
    (hS : S.Finite) : {x : σ → ℝ | x i ∈ S} ∈ polynomialSolutionSets σ k := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, {0}, by simp, by simp, by ext; simp⟩
  obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image S id hS hne
  obtain ⟨b₀, hb₀, hmax⟩ := Set.exists_max_image S id hS hne
  have hd (a : ℝ) : (X i - C a : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans (totalDegree_X i).le
  let T := (hS.toFinset ×ˢ hS.toFinset).filter
    fun ab => ab.1 < ab.2 ∧ ∀ c ∈ S, c ≤ ab.1 ∨ ab.2 ≤ c
  refine ⟨{X i - C a₀, -(X i - C b₀)} ∪ T.image fun ab => (X i - C ab.1) * (X i - C ab.2), ∅,
    ?_, by simp, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hp
    rcases hp with (rfl | rfl) | ⟨ab, -, rfl⟩
    · exact (hd _).trans (by omega)
    · rw [totalDegree_neg]
      exact (hd _).trans (by omega)
    · exact (totalDegree_mul _ _).trans ((add_le_add (hd _) (hd _)).trans hk)
  ext y
  simp only [Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · intro hy p hp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hp
    rcases hp with (rfl | rfl) | ⟨ab, hab, rfl⟩
    · simpa using hmin _ hy
    · simpa using hmax _ hy
    · obtain ⟨-, hlt, h⟩ := Finset.mem_filter.1 hab
      simp only [map_mul, map_sub, eval_X, eval_C]
      rcases h _ hy with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (h.trans hlt.le))
      · exact mul_nonneg (sub_nonneg.2 (hlt.le.trans h)) (sub_nonneg.2 h)
  · intro h
    by_contra hy
    have h1 : a₀ ≤ y i := by
      have := h (X i - C a₀) (by simp)
      rwa [map_sub, eval_X, eval_C, sub_nonneg] at this
    have h2 : y i ≤ b₀ := by
      have := h (-(X i - C b₀)) (by simp)
      rwa [map_neg, map_sub, eval_X, eval_C, neg_nonneg, sub_nonpos] at this
    -- the neighbours of `y i` in `S`
    obtain ⟨a, ⟨haS, hay⟩, ha⟩ := Set.exists_max_image (S ∩ Set.Iic (y i)) id
      (hS.subset Set.inter_subset_left) ⟨a₀, ha₀, h1⟩
    obtain ⟨b, ⟨hbS, hby⟩, hb⟩ := Set.exists_min_image (S ∩ Set.Ici (y i)) id
      (hS.subset Set.inter_subset_left) ⟨b₀, hb₀, h2⟩
    have hay' : a < y i := lt_of_le_of_ne hay fun h => hy (h ▸ haS)
    have hby' : y i < b := lt_of_le_of_ne hby fun h => hy (h ▸ hbS)
    have h3 := h ((X i - C a) * (X i - C b)) (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(a, b), Finset.mem_filter.2 ⟨by simp [haS, hbS], hay'.trans hby', fun c hc =>
        (le_total c (y i)).imp (fun h => ha c ⟨hc, h⟩) fun h => hb c ⟨hc, h⟩⟩, rfl⟩))
    simp only [map_mul, map_sub, eval_X, eval_C] at h3
    exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg (sub_pos.2 hay') (sub_neg.2 hby')))

/-- For a finite set `S` of real numbers and `k ≥ 2` the set `{x | x i ∈ S}` belongs to `𝓑_k^d`. In
particular all finite subsets of the real line belong to `𝓑_2^1`. -/
theorem setOf_apply_mem_finite (hk : 2 ≤ k) (i : σ) {S : Set ℝ} (hS : S.Finite) :
    {x : σ → ℝ | x i ∈ S} ∈ (polynomialConvexity σ k).sets :=
  polynomialSolutionSets_subset_sets (setOf_apply_mem_finite_mem_solutionSets hk i hS)

/-- For a finite set `S` of real numbers and `k ≥ 2` the set `{x | x i ∈ S}` is a halfspace of
`𝓑_k^d`: its complement is the solution set of the inequalities `0 < (x i - a) ^ 2`, `a ∈ S`. -/
theorem setOf_apply_mem_finite_mem_halfspaces (hk : 2 ≤ k) (i : σ) {S : Set ℝ} (hS : S.Finite) :
    {x : σ → ℝ | x i ∈ S} ∈ halfspaces (polynomialConvexity σ k) := by
  refine ⟨setOf_apply_mem_finite hk i hS,
    mem_polynomialConvexity_iff_exists_separating.2 fun x hx => ?_⟩
  replace hx : x i ∈ S := by simpa using hx
  refine ⟨_, ⟨(X i - C (x i)) ^ 2, ?_, Or.inr rfl⟩, fun y hy => ?_, by simp⟩
  · refine (totalDegree_pow _ _).trans (le_trans ?_ hk)
    have := (totalDegree_sub_C_le (X i : MvPolynomial σ ℝ) (x i)).trans (totalDegree_X i).le
    omega
  · have h1 : y i ≠ x i := fun h => hy (show y i ∈ S from h ▸ hx)
    simpa using sq_pos_of_ne_zero (sub_ne_zero.2 h1)

/-- **All finite intersection patterns occur in `𝓑_k^d`** for `k ≥ 2` and `d ≥ 1` (Proposition 3 of
arXiv:2412.01445, where `k = 2` and `d = 1`). For every family of subsets `S i`, `i ∈ ι`, of a
finite nonempty set `Y` there are solution sets `B i` of finite systems of polynomial inequalities
of degree at most `k` such that `⋂ i ∈ I, S i` is nonempty if and only if `⋂ i ∈ I, B i` is
nonempty, for all `I ⊆ ι`. Moreover `B i = B j` holds only if `S i = S j`. -/
theorem exists_polynomialConvexity_same_intersections [Nonempty σ] (hk : 2 ≤ k) [Finite Y]
    [Nonempty Y] (S : ι → Set Y) :
    ∃ B : ι → Set (σ → ℝ), (∀ i, B i ∈ polynomialSolutionSets σ k) ∧
      (∀ i j, B i = B j ↔ S i = S j) ∧
      ∀ I : Set ι, (⋂ i ∈ I, S i).Nonempty ↔ (⋂ i ∈ I, B i).Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty σ›
  -- label the points of `Y` by distinct real numbers
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Y
  let f : Y → ℝ := fun y => ((e y : Fin n) : ℕ)
  have hf : Function.Injective f := fun y z h => e.injective (Fin.ext (Nat.cast_injective h))
  have hB (T : Set Y) (y : Y) : (fun _ : σ => f y) ∈ {x : σ → ℝ | x s ∈ f '' T} ↔ y ∈ T :=
    hf.mem_set_image
  refine ⟨fun i => {x | x s ∈ f '' S i}, fun i =>
    setOf_apply_mem_finite_mem_solutionSets hk s (Set.toFinite _),
    fun i j => ⟨fun h => ?_, fun h => by simp only [h]⟩, fun I => ⟨?_, ?_⟩⟩
  · ext y
    rw [← hB (S i), ← hB (S j)]
    exact Set.ext_iff.1 h _
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => f y, Set.mem_iInter₂.2 fun i hi => (hB _ _).2 (Set.mem_iInter₂.1 hy i hi)⟩
  · rintro ⟨x, hx⟩
    have hx' : ∀ i ∈ I, x s ∈ f '' S i := fun i hi => Set.mem_iInter₂.1 hx i hi
    by_cases h : ∃ y, f y = x s
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, Set.mem_iInter₂.2 fun i hi => hf.mem_set_image.1 (hy ▸ hx' i hi)⟩
    · refine ⟨Classical.arbitrary Y, Set.mem_iInter₂.2 fun i hi => ?_⟩
      obtain ⟨y, -, hy⟩ := hx' i hi
      exact (h ⟨y, hy⟩).elim

/-- For all `t` and `N`, `k ≥ 2` and `d ≥ 1` there are `N` solution sets of finite systems of
polynomial inequalities of degree at most `k` in which exactly the subfamilies with at most `t`
members have a common point. They are distinct if `t ≥ 1` (Section 1.3 of arXiv:2412.01445). -/
theorem exists_polynomialConvexity_nonempty_iff_card_le [Nonempty σ] (hk : 2 ≤ k) (t N : ℕ) :
    ∃ U : Fin N → Set (σ → ℝ), (∀ i, U i ∈ polynomialSolutionSets σ k) ∧
      (1 ≤ t → Function.Injective U) ∧
      ∀ s : Finset (Fin N), (⋂ i ∈ s, U i).Nonempty ↔ #s ≤ t := by
  -- the ground set consists of the subsets of `{0, …, N - 1}` with at most `t` elements
  let Y := {T : Finset (Fin N) // #T ≤ t}
  have : Nonempty Y := ⟨⟨∅, by simp⟩⟩
  obtain ⟨B, hB, hinj, h⟩ := exists_polynomialConvexity_same_intersections (σ := σ) hk
    fun i : Fin N => {T : Y | i ∈ T.1}
  refine ⟨B, hB, fun ht i j hij => ?_, fun s => (h s).symm.trans ⟨?_, fun hs => ?_⟩⟩
  · have h1 := Set.ext_iff.1 ((hinj i j).1 hij) ⟨{i}, by simpa using ht⟩
    simpa [eq_comm] using h1
  · rintro ⟨T, hT⟩
    exact (card_le_card fun i hi => Set.mem_iInter₂.1 hT i hi).trans T.2
  · exact ⟨⟨s, hs⟩, Set.mem_iInter₂.2 fun i hi => hi⟩

/-- **The solution sets of finite systems of polynomial inequalities** of degree at most `k` do not
have the fractional Helly property for `k ≥ 2` and `d ≥ 1`: their fractional Helly number is
infinite. For `d = 1` and `k = 2` this is stated in Section 1.3 of arXiv:2412.01445 as a
counterexample to Conjecture 2.9 of I. Bárány and G. Kalai, *Helly-type problems*. The same holds
for every larger family of sets, see `TopComb.Piercing.fractionalHellyNumber_mono`. -/
theorem fractionalHellyNumber_polynomialSolutionSets [Nonempty σ] (hk : 2 ≤ k) :
    fractionalHellyNumber (polynomialSolutionSets σ k) = ⊤ := by
  by_contra hne
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨β, hβ, h⟩ := fractionalHellyNumber_le_iff.1 ht.ge 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (t / β)
  obtain ⟨U, hU, -, hUs⟩ := exists_polynomialConvexity_nonempty_iff_card_le (σ := σ) hk t (N + t)
  obtain ⟨x, hx⟩ := h U hU (Nat.le_add_left t N) (by
    have h1 : {s : Finset (Fin (N + t)) | #s = t ∧ (⋂ i ∈ s, U i).Nonempty} =
        (powersetCard t univ : Finset (Finset (Fin (N + t)))) := by
      ext s
      simp only [Set.mem_ofPred_eq, hUs, mem_coe, mem_powersetCard, subset_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
    rw [h1, Set.ncard_coe_finset, card_powersetCard, card_univ, Fintype.card_fin, one_mul])
  classical
  have h2 : {i | x ∈ U i}.ncard ≤ t := by
    rw [Set.ncard_eq_toFinset_card']
    refine (hUs _).1 ⟨x, Set.mem_iInter₂.2 fun i hi => ?_⟩
    simpa using hi
  have h3 : β * (N + t : ℕ) ≤ t := hx.trans (Nat.cast_le.2 h2)
  rw [div_lt_iff₀ hβ] at hN
  push_cast at h3
  have h4 : 0 ≤ β * t := by positivity
  linarith

/-- **The space `𝓑_k^d` does not have the fractional Helly property** for `k ≥ 2` and `d ≥ 1`: its
fractional Helly number is infinite. -/
theorem fractionalHellyNumber_polynomialConvexity [Nonempty σ] (hk : 2 ≤ k) :
    fractionalHellyNumber (polynomialConvexity σ k).sets = ⊤ :=
  top_le_iff.1 ((fractionalHellyNumber_polynomialSolutionSets hk).ge.trans
    (fractionalHellyNumber_mono polynomialSolutionSets_subset_sets))

/-- For `k ≥ 2` and `d ≥ 1` the Helly number of `𝓑_k^d` is infinite (Section 1.3 of
arXiv:2412.01445). -/
theorem hellyNumber_polynomialConvexity [Nonempty σ] (hk : 2 ≤ k) :
    hellyNumber (polynomialConvexity σ k) = ⊤ := by
  by_contra hne
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 hne
  obtain ⟨U, hU, -, hUs⟩ := exists_polynomialConvexity_nonempty_iff_card_le (σ := σ) hk h (h + 1)
  have h1 := (hUs univ).1 ((hellyNumber_le_iff.1 hh.ge).biInter_nonempty (fun i _ =>
    polynomialSolutionSets_subset_sets (hU i))
    fun s _ hs => (hUs s).2 hs)
  simp at h1

/-- For `k ≥ 2` and `d ≥ 1` the Radon number of `𝓑_k^d` is infinite (Section 1.3 of
arXiv:2412.01445). -/
theorem radonNumber_polynomialConvexity [Nonempty σ] (hk : 2 ≤ k) :
    (polynomialConvexity σ k).radonNumber 2 = ⊤ := by
  have h := hellyNumber_add_one_le (polynomialConvexity σ k)
  rwa [hellyNumber_polynomialConvexity hk, top_add, top_le_iff] at h

/-- For `k ≥ 2` and `d ≥ 1` the dual VC dimension of the family of all halfspaces of `𝓑_k^d` is
infinite, since all sets `{x | x i ∈ S}` with finite `S ⊆ ℝ` are halfspaces. -/
theorem not_dualVCDimLE_halfspaces_polynomialConvexity [Nonempty σ] (hk : 2 ≤ k) (d : ℕ) :
    ¬ DualVCDimLE (halfspaces (polynomialConvexity σ k)) d := by
  obtain ⟨s⟩ := ‹Nonempty σ›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set (Fin (d + 1)))
  let f : Set (Fin (d + 1)) → ℝ := fun T => ((e T : Fin n) : ℕ)
  have hf : Function.Injective f := fun y z h => e.injective (Fin.ext (Nat.cast_injective h))
  exact fun h => h ⟨fun i => {x | x s ∈ f '' {T | i ∈ T}},
    fun i => setOf_apply_mem_finite_mem_halfspaces hk s (Set.toFinite _),
    fun T => ⟨fun _ => f T, fun i => hf.mem_set_image⟩⟩

end TopComb.AbstractConvexity
