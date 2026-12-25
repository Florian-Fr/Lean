module

public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Normality of products of metric spaces

A. H. Stone, *Paracompactness and product spaces*, Bull. Amer. Math. Soc. 54 (1948), 977-982.

* `not_normalSpace_pi_nat`: the product `ℕ^I` of uncountably many copies of the discrete space `ℕ`
  is not normal.
* `countable_of_normalSpace_pi`: if a product of nonempty `T₁` spaces is normal, all but countably
  many factors have no closed subspace homeomorphic to `ℕ`.
* `countable_not_countablyCompactSpace_of_normalSpace_pi`: so all but countably many of the factors
  of such a product are countably compact.
* `normalSpace_pi_iff`, `paracompactSpace_pi_iff`: a product of nonempty metric spaces is normal if
  and only if it is paracompact, if and only if all but countably many factors are compact.

For `ℕ^I`, let `Fₖ` be the set of points that take every value other than `k` at most once. The
sets `F₀` and `F₁` are closed, and disjoint as `I` is uncountable. Suppose that `U ⊇ F₀` and
`V ⊇ F₁` are disjoint open sets. Starting from the empty set, choose finite sets
`S₀ ⊆ S₁ ⊆ …` of coordinates and distinct values `c i ≥ 2` for `i ∈ ⋃ Sₘ` such that every point
that agrees on `Sₘ₊₁` with the point `xₘ ∈ F₀`, equal to `c` on `Sₘ` and to `0` elsewhere, lies in
`U`. The point `y ∈ F₁` equal to `c` on `⋃ Sₘ` and to `1` elsewhere has a neighborhood in
`V` that depends on finitely many coordinates `J`, and `J ∩ ⋃ Sₘ ⊆ Sₘ` for some `m`. The point
equal to `c` on `Sₘ`, to `0` on `Sₘ₊₁ \ Sₘ` and to `1` elsewhere lies in `U` and in `V`.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb

variable {I : Type*}

/-! ### Uncountable powers of the natural numbers -/

/-- The points of `ℕ^I` that take every value other than `k` at most once. -/
def almostInjective (I : Type*) (k : ℕ) : Set (I → ℕ) :=
  {x | ∀ i j, x i = x j → x i ≠ k → i = j}

theorem isClosed_almostInjective (I : Type*) (k : ℕ) : IsClosed (almostInjective I k) := by
  simp only [almostInjective, ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have h : IsClopen {x : I → ℕ | x i = x j → x i ≠ k → i = j} := by
    have : {x : I → ℕ | x i = x j → x i ≠ k → i = j} =
        (fun x : I → ℕ => (x i, x j)) ⁻¹' {p | p.1 = p.2 → p.1 ≠ k → i = j} := rfl
    rw [this]
    exact (isClopen_discrete _).preimage ((continuous_apply i).prodMk (continuous_apply j))
  exact h.isClosed

/-- For uncountable `I` no point of `ℕ^I` takes every value other than `0` at most once and every
value other than `1` at most once. -/
theorem disjoint_almostInjective [Uncountable I] :
    Disjoint (almostInjective I 0) (almostInjective I 1) := by
  rw [Set.disjoint_left]
  intro x h0 h1
  refine not_countable (α := I) (Function.Injective.countable (f := x) fun i j hij => ?_)
  by_cases h : x i = 0
  · exact h1 i j hij (by omega)
  · exact h0 i j hij h

/-- A neighborhood of a point of `ℕ^I` contains all points that agree with it on some finite set
of coordinates. -/
theorem exists_finset_of_isOpen {U : Set (I → ℕ)} (hU : IsOpen U) {x : I → ℕ} (hx : x ∈ U) :
    ∃ S : Finset I, ∀ y : I → ℕ, (∀ i ∈ S, y i = x i) → y ∈ U := by
  obtain ⟨S, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  exact ⟨S, fun y hy => hsub fun i hi => by rw [hy i hi]; exact (hu i hi).2⟩

/-- A finite partial function on `I` that is injective with values at least `2`. -/
structure PartialLabel (I : Type*) where
  /-- The domain. -/
  dom : Finset I
  /-- The values. -/
  val : I → ℕ
  injOn : Set.InjOn val dom
  two_le : ∀ i ∈ dom, 2 ≤ val i

namespace PartialLabel

open Classical in
/-- The point of `ℕ^I` equal to `p` on its domain and to `k` elsewhere. -/
noncomputable def point (p : PartialLabel I) (k : ℕ) (i : I) : ℕ :=
  if i ∈ p.dom then p.val i else k

theorem point_mem (p : PartialLabel I) (k : ℕ) : p.point k ∈ almostInjective I k := by
  intro i j hij hi
  unfold point at hij hi
  by_cases h1 : i ∈ p.dom
  · by_cases h2 : j ∈ p.dom
    · simp only [h1, h2, ite_true] at hij
      exact p.injOn h1 h2 hij
    · simp only [h1, h2, ite_true, ite_false] at hij hi
      exact absurd hij hi
  · simp [h1] at hi

/-- Every partial label extends to a prescribed larger finite domain. -/
theorem exists_extension (p : PartialLabel I) (S : Finset I) :
    ∃ q : PartialLabel I, p.dom ⊆ q.dom ∧ S ⊆ q.dom ∧ ∀ i ∈ p.dom, q.val i = p.val i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p, Finset.Subset.refl _, Finset.empty_subset _, fun _ _ => rfl⟩
  | @insert a S _ ih =>
    obtain ⟨q, hpq, hS, hval⟩ := ih
    by_cases ha : a ∈ q.dom
    · exact ⟨q, hpq, Finset.insert_subset ha hS, hval⟩
    · let m := q.dom.sup q.val + 2
      have hm : ∀ i ∈ q.dom, q.val i < m := fun i hi => by
        have := Finset.le_sup (f := q.val) hi
        omega
      have hne : ∀ i ∈ q.dom, i ≠ a := fun i hi h => ha (h ▸ hi)
      refine ⟨⟨insert a q.dom, Function.update q.val a m, ?_, ?_⟩,
        hpq.trans (Finset.subset_insert _ _), Finset.insert_subset_insert _ hS, fun i hi => ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using ha)]
        refine ⟨fun i hi j hj hij => ?_, ?_⟩
        · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)] at hij
          exact q.injOn hi hj hij
        · rintro ⟨i, hi, h⟩
          rw [Function.update_of_ne (hne i hi), Function.update_self] at h
          exact (hm i hi).ne h
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [Function.update_self]
          omega
        · rw [Function.update_of_ne (hne i hi)]
          exact q.two_le i hi
      · simp only
        rw [Function.update_of_ne (hne i (hpq hi)), hval i hi]

end PartialLabel

/-- **Uncountable powers of `ℕ` are not normal** (A. H. Stone, *Paracompactness and product
spaces*, Bull. Amer. Math. Soc. 54 (1948)). -/
theorem not_normalSpace_pi_nat [Uncountable I] : ¬ NormalSpace (I → ℕ) := by
  classical
  intro hnorm
  obtain ⟨U, V, hU, hV, hFU, hFV, hdisj⟩ := normal_separation (isClosed_almostInjective I 0)
    (isClosed_almostInjective I 1) disjoint_almostInjective
  have hstep : ∀ p : PartialLabel I, ∃ q : PartialLabel I, p.dom ⊆ q.dom ∧
      (∀ i ∈ p.dom, q.val i = p.val i) ∧
      ∀ y : I → ℕ, (∀ i ∈ q.dom, y i = p.point 0 i) → y ∈ U := by
    intro p
    obtain ⟨S, hS⟩ := exists_finset_of_isOpen hU (hFU (p.point_mem 0))
    obtain ⟨q, h1, h2, h3⟩ := p.exists_extension S
    exact ⟨q, h1, h3, fun y hy => hS y fun i hi => hy i (h2 hi)⟩
  choose next hnext1 hnext2 hnext3 using hstep
  let P : ℕ → PartialLabel I := fun n =>
    Nat.rec ⟨∅, fun _ => 0, by simp, by simp⟩ (fun _ p => next p) n
  have hmono : Monotone fun n => (P n).dom := monotone_nat_of_le_succ fun n => hnext1 (P n)
  have hval : ∀ m n, m ≤ n → ∀ i ∈ (P m).dom, (P n).val i = (P m).val i := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih => exact fun i hi => (hnext2 (P n) i (hmono hmn hi)).trans (ih i hi)
  let y : I → ℕ := fun i => if h : ∃ m, i ∈ (P m).dom then (P h.choose).val i else 1
  have hy : ∀ m, ∀ i ∈ (P m).dom, y i = (P m).val i := by
    intro m i hi
    have h : ∃ m, i ∈ (P m).dom := ⟨m, hi⟩
    simp only [y, h, dite_true]
    rcases le_total m h.choose with hle | hle
    · exact hval _ _ hle i hi
    · exact (hval _ _ hle i h.choose_spec).symm
  have hy1 : ∀ i, (¬ ∃ m, i ∈ (P m).dom) → y i = 1 := fun i h => dite_eq_right h
  have hyF : y ∈ almostInjective I 1 := by
    intro i j hij hi
    have h1 : ∃ m, i ∈ (P m).dom := by
      by_contra h
      exact hi (hy1 i h)
    have h2 : ∃ m, j ∈ (P m).dom := by
      by_contra h
      exact hi (hij.trans (hy1 j h))
    obtain ⟨m, hm⟩ := h1
    obtain ⟨n, hn⟩ := h2
    have hm' := hmono (le_max_left m n) hm
    have hn' := hmono (le_max_right m n) hn
    refine (P (max m n)).injOn hm' hn' ?_
    rw [← hy _ i hm', ← hy _ j hn', hij]
  obtain ⟨J, hJ⟩ := exists_finset_of_isOpen hV (hFV hyF)
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ J, (∃ n, i ∈ (P n).dom) → i ∈ (P m).dom := by
    clear hJ
    induction J using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a J _ ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases ha : ∃ n, a ∈ (P n).dom
      · obtain ⟨n, hn⟩ := ha
        refine ⟨max m n, fun i hi h => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hmono (le_max_right m n) hn
        · exact hmono (le_max_left m n) (hm i hi h)
      · refine ⟨m, fun i hi h => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact absurd h ha
        · exact hm i hi h
  let z : I → ℕ := fun i => if i ∈ (P (m + 1)).dom then (P m).point 0 i else 1
  have hzU : z ∈ U := hnext3 (P m) z fun i hi => ite_eq_left hi
  have hzV : z ∈ V := by
    refine hJ z fun i hi => ?_
    by_cases h : ∃ n, i ∈ (P n).dom
    · have him := hm i hi h
      have him' := hmono (Nat.le_succ m) him
      simp only [z, him', PartialLabel.point, him, ite_true]
      exact (hy m i him).symm
    · rw [hy1 i h]
      exact ite_eq_right fun h' : i ∈ (P (m + 1)).dom => h ⟨m + 1, h'⟩
  exact Set.disjoint_left.mp hdisj hzU hzV

/-! ### Products of spaces -/

/-- The product of the factors indexed by `J` is a closed subspace of the product of all
factors, for nonempty `T₁` spaces: fix a point in the other factors. -/
theorem isClosedEmbedding_extend {X : I → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
    (J : Set I) [DecidablePred (· ∈ J)] (b : ∀ i, X i) :
    IsClosedEmbedding fun (x : ∀ i : J, X i) i => if h : i ∈ J then x ⟨i, h⟩ else b i := by
  have hc : Continuous fun (x : ∀ i : J, X i) i => if h : i ∈ J then x ⟨i, h⟩ else b i := by
    refine continuous_pi fun i => ?_
    by_cases h : i ∈ J
    · simpa only [h, dite_true] using continuous_apply (⟨i, h⟩ : J)
    · simpa only [h, dite_false] using continuous_const
  have hr : Continuous fun (x : ∀ i, X i) (i : J) => x i :=
    continuous_pi fun i => continuous_apply _
  have hleft : Function.LeftInverse (fun (x : ∀ i, X i) (i : J) => x i)
      fun (x : ∀ i : J, X i) i => if h : i ∈ J then x ⟨i, h⟩ else b i := fun x => by
    funext i
    simp
  refine ⟨hleft.isEmbedding hr hc, ?_⟩
  have hrange : range (fun (x : ∀ i : J, X i) i => if h : i ∈ J then x ⟨i, h⟩ else b i) =
      ⋂ i ∈ Jᶜ, (fun x : ∀ i, X i => x i) ⁻¹' {b i} := by
    ext x
    simp only [mem_range, mem_iInter, mem_compl_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl⟩ i hi
      simp [hi]
    · intro h
      refine ⟨fun i => x i, funext fun i => ?_⟩
      by_cases hi : i ∈ J
      · simp [hi]
      · simp [hi, h i hi]
  rw [hrange]
  exact isClosed_biInter fun i _ => isClosed_singleton.preimage (continuous_apply i)

/-- **Normal products** (A. H. Stone). If a product of nonempty `T₁` spaces is normal, then only
countably many of the factors contain a closed subspace homeomorphic to the discrete space `ℕ`. -/
theorem countable_of_normalSpace_pi {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T1Space (X i)] [∀ i, Nonempty (X i)] [NormalSpace (∀ i, X i)] :
    {i | ∃ f : ℕ → X i, IsClosedEmbedding f}.Countable := by
  classical
  by_contra hunc
  set J := {i | ∃ f : ℕ → X i, IsClosedEmbedding f}
  have : Uncountable J := not_countable_iff.mp fun h => hunc (Set.countable_coe_iff.mp h)
  choose f hf using fun i : J => i.2
  have h1 : NormalSpace (∀ i : J, X i) :=
    (isClosedEmbedding_extend J fun i => Classical.arbitrary (X i)).normalSpace
  exact not_normalSpace_pi_nat (I := J) (IsClosedEmbedding.piMap hf).normalSpace

/-- A `T₁` space that is not countably compact contains a closed subspace homeomorphic to the
discrete space `ℕ`. -/
theorem exists_isClosedEmbedding_nat {X : Type*} [TopologicalSpace X] [T1Space X]
    (h : ¬ CountablyCompactSpace X) : ∃ f : ℕ → X, IsClosedEmbedding f := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ → X, ∀ a, ¬ MapClusterPt a atTop x := by
    rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt] at h
    simpa using h
  have hfin : ∀ a, ∃ N ∈ 𝓝 a, {n | x n ∈ N}.Finite := by
    intro a
    have h1 := hx a
    rw [mapClusterPt_iff_frequently] at h1
    push Not at h1
    obtain ⟨N, hN, h2⟩ := h1
    refine ⟨N, hN, ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.mp h2
    refine (Set.finite_lt_nat m).subset fun n hn => ?_
    by_contra hmn
    exact hm n (not_lt.mp hmn) hn
  have hinf : (range x).Infinite := by
    intro hf
    obtain ⟨a, ha⟩ : ∃ a, {n | x n = a}.Infinite := by
      by_contra hall
      push Not at hall
      refine Set.infinite_univ (α := ℕ) ((hf.biUnion fun a _ => hall a).subset fun n _ => ?_)
      exact mem_iUnion₂.mpr ⟨x n, mem_range_self n, rfl⟩
    obtain ⟨N, hN, h2⟩ := hfin a
    exact ha (h2.subset fun n (hn : x n = a) => by
      rw [mem_ofPred_eq, hn]
      exact mem_of_mem_nhds hN)
  let e := hinf.natEmbedding
  let f : ℕ → X := fun n => (e n : X)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hlf : LocallyFinite fun n => ({f n} : Set X) := by
    intro a
    obtain ⟨N, hN, h2⟩ := hfin a
    refine ⟨N, hN, ?_⟩
    refine Set.Finite.of_finite_image ((h2.image x).subset ?_) hf.injOn
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨m, hm⟩ := (e n).2
    obtain ⟨w, hw, hwN⟩ := hn
    rw [mem_singleton_iff.mp hw] at hwN
    exact ⟨m, by rw [mem_ofPred_eq, hm]; exact hwN, hm⟩
  refine ⟨f, .of_continuous_injective_isClosedMap continuous_of_discreteTopology hf fun S _ => ?_⟩
  have h3 : f '' S = ⋃ n : S, {f n} := by
    ext w
    simp [eq_comm]
  rw [h3]
  exact (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun n => isClosed_singleton

/-- A product of metric spaces, all but countably many of which are compact, is
paracompact. -/
theorem paracompactSpace_pi {X : I → Type*} [∀ i, MetricSpace (X i)]
    (h : {i | ¬ CompactSpace (X i)}.Countable) : ParacompactSpace (∀ i, X i) := by
  classical
  have h1 : Countable {i // ¬ CompactSpace (X i)} := Set.countable_coe_iff.mpr h
  have h2 : ∀ i : {i // ¬ ¬ CompactSpace (X i)}, CompactSpace (X i) := fun i => not_not.mp i.2
  let e := Homeomorph.piEquivPiSubtypeProd (fun i => ¬ CompactSpace (X i)) X
  let _ : MetricSpace (∀ i : {i // ¬ CompactSpace (X i)}, X i) :=
    TopologicalSpace.metrizableSpaceMetric _
  exact e.paracompactSpace_iff.mpr inferInstance

/-- **Normal products and countable compactness** (A. H. Stone). If a product of nonempty `T₁`
spaces is normal, then all but countably many of the factors are countably compact. -/
theorem countable_not_countablyCompactSpace_of_normalSpace_pi {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)] [∀ i, Nonempty (X i)]
    [NormalSpace (∀ i, X i)] : {i | ¬ CountablyCompactSpace (X i)}.Countable :=
  (countable_of_normalSpace_pi (X := X)).mono fun _ hi => exists_isClosedEmbedding_nat hi

/-- **Stone's theorem on products of metric spaces.** A product of nonempty metric spaces is
normal if and only if all but countably many of the factors are compact (A. H. Stone,
*Paracompactness and product spaces*, Bull. Amer. Math. Soc. 54 (1948)). -/
theorem normalSpace_pi_iff {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, Nonempty (X i)] :
    NormalSpace (∀ i, X i) ↔ {i | ¬ CompactSpace (X i)}.Countable := by
  constructor
  · intro h
    refine (countable_not_countablyCompactSpace_of_normalSpace_pi (X := X)).mono fun i hi => ?_
    refine fun hc : CountablyCompactSpace (X i) => (hi : ¬ CompactSpace (X i)) ?_
    rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact, ← isCountablyCompact_iff_isSeqCompact]
    exact isCountablyCompact_univ_iff.mpr hc
  · intro h
    have := paracompactSpace_pi h
    infer_instance

/-- A product of nonempty metric spaces is paracompact if and only if all but countably many of the
factors are compact (A. H. Stone). -/
theorem paracompactSpace_pi_iff {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, Nonempty (X i)] :
    ParacompactSpace (∀ i, X i) ↔ {i | ¬ CompactSpace (X i)}.Countable :=
  ⟨fun _ => normalSpace_pi_iff.mp inferInstance, paracompactSpace_pi⟩

end TopComb
