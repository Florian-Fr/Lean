module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TopComb.LinAlg.AlgebraicallyIndependentPoint
public import TopComb.Tverberg.PlusMinus.Sarkaria

/-!
# Tverberg plus minus for algebraically independent points

Let `a i`, `i ∈ ι`, be points of `ℝ^d` with algebraically independent coordinates, let `r ≥ 2`, and
let `c : ι → Fin r` be a coloring, which describes the partition into the classes `{a i | c i = j}`.
The partition is *proper* if every class is nonempty and has at most `d + 1` points
(`TopComb.PlusMinus.IsProper`). A point `z` with coefficients `α i` such that, for every class, the
coefficients have sum `1` and the combination of the points is `z` is a *common affine combination*
(`TopComb.PlusMinus.IsCommonAffineCombination`).

* `TopComb.PlusMinus.existsUnique_isCommonAffineCombination`: a proper partition of
  `(r - 1)(d + 1) + 1` points has exactly one common affine combination, and all its coefficients
  are nonzero. In particular the affine hulls of the classes have exactly one common point
  (`TopComb.PlusMinus.exists_iInter_affineSpan_eq_singleton`).
* `TopComb.PlusMinus.iInter_affineSpan_eq_empty`: for at most `(r - 1)(d + 1)` points the affine
  hulls of the classes of any partition have no common point.
* `TopComb.PlusMinus.exists_partition_neg_iff_mem_or`: **let `M` be a set of indices such that the
  convex hulls of the points with index in `M` and of the other points are disjoint. Then
  `(r - 1)(d + 1) + 1` points have a proper partition for which either exactly the coefficients with
  index in `M` are negative, or exactly the other coefficients are negative.**
* `TopComb.PlusMinus.exists_partition_neg_iff_mem`: the first alternative can be achieved if `M`
  has at most `r - 1` elements.
* `TopComb.PlusMinus.exists_partition_card_neg_eq`: for every `k ≤ r - 1` there is a proper
  partition for which exactly `k` coefficients are negative.
* `TopComb.PlusMinus.exists_partition_card_neg_eq_half`: if `r` and `d` are even, there is a proper
  partition for which exactly half of the coefficients are negative.

## References

* I. Bárány, P. Soberón, *Tverberg plus minus*, Discrete Comput. Geom. 60 (2018), 588–598,
  arXiv:1612.05630.
-/

@[expose] public section

noncomputable section

open Finset Module MvPolynomial

namespace TopComb.PlusMinus

variable {ι : Type*} [Fintype ι]

/-- A partition into classes, given by a coloring, is proper in dimension `d` if every class has at
least one and at most `d + 1` elements. -/
def IsProper {r : ℕ} (d : ℕ) (c : ι → Fin r) : Prop :=
  ∀ j, 1 ≤ #{i | c i = j} ∧ #{i | c i = j} ≤ d + 1

/-- The point `z` is, for every class of the partition, the combination of the points of the class
with the coefficients `α i`, and the coefficients of every class have sum `1`. -/
def IsCommonAffineCombination {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ι → E)
    (c : ι → Fin r) (z : E) (α : ι → ℝ) : Prop :=
  ∀ j, ∑ i with c i = j, α i = 1 ∧ ∑ i with c i = j, α i • a i = z

/-! ### Points in general position -/

section Generic

variable {r d : ℕ}

omit [Fintype ι] in
/-- Let the classes of `s` have at most `|X|` elements and let `|s| + |Y| ≤ r |X|`. The elements of
`s` can be labelled by elements of `X`, with different labels in every class, such that every
element of `Y` is missing among the labels of some class. -/
theorem exists_labels {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (s : Finset ι)
    (c : ι → Fin r) (hc : ∀ j, #{i ∈ s | c i = j} ≤ Fintype.card X) (Y : Finset X)
    (hs : #s + #Y ≤ r * Fintype.card X) :
    ∃ p : ι → X, (∀ j, Set.InjOn p ({i ∈ s | c i = j} : Finset ι)) ∧
      ∀ x ∈ Y, ∃ j, ∀ i ∈ s, c i = j → p i ≠ x := by
  let m : Fin r → ℕ := fun j => Fintype.card X - #{i ∈ s | c i = j}
  have h1 : Fintype.card Y ≤ Fintype.card (Σ j, Fin (m j)) := by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h2 : ∑ j, m j + #s = r * Fintype.card X := by
      rw [card_eq_sum_card_fiberwise fun i _ => mem_coe.2 (mem_univ (c i)), ← sum_add_distrib,
        sum_congr rfl fun j _ => Nat.sub_add_cancel (hc j)]
      simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h1
  let B : Fin r → Finset X := fun j =>
    (univ.filter fun x : Y => (e x).1 = j).map ⟨_, Subtype.val_injective⟩
  have hB : ∀ j, #(B j) ≤ Fintype.card X - #{i ∈ s | c i = j} := by
    intro j
    change _ ≤ m j
    rw [card_map]
    calc #{x : Y | (e x).1 = j} ≤ #((univ : Finset (Fin (m j))).map
          (Function.Embedding.sigmaMk (β := fun j => Fin (m j)) j)) := by
          refine card_le_card_of_injOn e (fun x hx => ?_) e.injective.injOn
          have hx' : (e x).1 = j := (mem_filter.1 (mem_coe.1 hx)).2
          refine mem_coe.2 (mem_map.2 ⟨hx' ▸ (e x).2, mem_univ _, ?_⟩)
          subst hx'
          rfl
      _ = m j := by rw [card_map, card_univ, Fintype.card_fin]
  have h2 : ∀ j, ∃ p : ι → X, (({i ∈ s | c i = j} : Finset ι) : Set ι) ⊆
      p ⁻¹' (((B j)ᶜ : Finset X) : Set X) ∧ Set.InjOn p ({i ∈ s | c i = j} : Finset ι) := by
    intro j
    refine (finite_toSet _).exists_injOn_of_encard_le ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, card_compl]
    have := hB j
    have := hc j
    exact Nat.cast_le.2 (by omega)
  choose p hp hinj using h2
  refine ⟨fun i => p (c i) i, fun j i hi k hk hik => ?_, fun x hx => ⟨(e ⟨x, hx⟩).1,
    fun i hi hij hix => ?_⟩⟩
  · have hi' := (mem_filter.1 (mem_coe.1 hi)).2
    have hk' := (mem_filter.1 (mem_coe.1 hk)).2
    dsimp only at hik
    rw [hi', hk'] at hik
    exact hinj j hi hk hik
  · dsimp only at hix
    rw [hij] at hix
    refine mem_compl.1 (mem_coe.1 (hp _ (mem_coe.2 (mem_filter.2 ⟨hi, hij⟩)))) ?_
    rw [hix]
    exact mem_map.2 ⟨⟨x, hx⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩

omit [Fintype ι] in
/-- The combinations of the classes agree only if all coefficients vanish, for a set `s` of
algebraically independent points with classes of at most `d + 1` points: if `s` has at most
`(r - 1)(d + 1)` points, and also if `s` has one more point and the sums of the coefficients of the
classes are zero. -/
theorem eq_zero_of_sum_eq {a : ι → Fin d → ℝ}
    (ha : AlgebraicIndependent ℚ fun p : ι × Fin d => a p.1 p.2) (hr : 1 ≤ r) (s : Finset ι)
    (c : ι → Fin r) (hc : ∀ j, #{i ∈ s | c i = j} ≤ d + 1) {α : ι → ℝ} {z : Fin d → ℝ} {γ : ℝ}
    (hs : #s ≤ (r - 1) * (d + 1) ∨ #s ≤ (r - 1) * (d + 1) + 1 ∧ γ = 0)
    (h1 : ∀ j, ∑ i ∈ s with c i = j, α i = γ) (h2 : ∀ j, ∑ i ∈ s with c i = j, α i • a i = z) :
    ∀ i ∈ s, α i = 0 := by
  -- the second case has the additional equation `γ = 0`
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℚ, ε * γ = 0 ∧
      (#s ≤ (r - 1) * (d + 1) ∨ #s ≤ (r - 1) * (d + 1) + 1 ∧ ε = 1) := by
    rcases hs with hs | ⟨hs, hγ⟩
    exacts [⟨0, by simp, .inl hs⟩, ⟨1, by simp [hγ], .inr ⟨hs, rfl⟩⟩]
  let u : Option (Fin d) → ι → MvPolynomial (ι × Fin d) ℚ := fun x i =>
    x.elim 1 fun l => MvPolynomial.X (i, l)
  let A : ((Fin r × Fin r × Option (Fin d)) ⊕ Fin r) → s → MvPolynomial (ι × Fin d) ℚ :=
    Sum.elim (fun q i => (if c i.1 = q.1 then u q.2.2 i.1 else 0) -
      if c i.1 = q.2.1 then u q.2.2 i.1 else 0) fun j i => if c i.1 = j then C ε else 0
  have hA : ∀ (y : ι × Fin d → ℝ) (v : s → ℝ), (∀ q, ∑ i, v i * aeval y (A q i) = 0) ↔
      (∀ j j' x, ∑ i : {i // i ∈ s} with c i.1 = j, v i * aeval y (u x i.1) =
        ∑ i : {i // i ∈ s} with c i.1 = j', v i * aeval y (u x i.1)) ∧
      ∀ j, (ε : ℝ) * ∑ i : {i // i ∈ s} with c i.1 = j, v i = 0 := by
    intro y v
    rw [Sum.forall]
    refine and_congr ?_ (forall_congr' fun j => ?_)
    · simp only [Prod.forall]
      refine forall_congr' fun j => forall_congr' fun j' => forall_congr' fun x => ?_
      rw [sum_filter, sum_filter]
      conv_rhs => rw [← sub_eq_zero, ← sum_sub_distrib]
      refine iff_of_eq (congrArg (· = 0) (sum_congr rfl fun i _ => ?_))
      simp only [A, Sum.elim_inl, map_sub, apply_ite (aeval y), map_zero, mul_sub, mul_ite,
        mul_zero]
    · rw [mul_sum, sum_filter]
      refine iff_of_eq (congrArg (· = 0) (sum_congr rfl fun i _ => ?_))
      simp only [A, Sum.elim_inr, apply_ite (aeval y), map_zero, mul_ite, mul_zero, algHom_C,
        eq_ratCast, mul_comm]
  -- the special points: unit vectors and zero
  let Y : Finset (Option (Fin d)) := if ε = 1 then univ.erase none else univ
  have hY : #s + #Y ≤ r * Fintype.card (Option (Fin d)) := by
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Fintype.card_option, Fintype.card_fin, add_mul, one_mul]
    rw [Nat.add_sub_cancel] at hεs
    have h3 : #Y ≤ d + 1 := (card_le_univ Y).trans (by simp)
    rcases hεs with h | ⟨h, h'⟩
    · omega
    · have h4 : #Y = d := by simp [Y, h', card_erase_of_mem]
      omega
  obtain ⟨p, hp, hpY⟩ := exists_labels s c (fun j => (hc j).trans (by simp)) Y hY
  let y : ι × Fin d → ℝ := fun q => if p q.1 = some q.2 then 1 else 0
  have hy : ∀ v : s → ℝ, (∀ q, ∑ i, v i * aeval y (A q i) = 0) → v = 0 := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := (hA y v).1 hv
    -- the sum of the coefficients of a class with a given label
    let t : Fin r → Option (Fin d) → ℝ := fun j x =>
      ∑ i : {i // i ∈ s} with c i.1 = j ∧ p i.1 = x, v i
    have ht : ∀ j l, ∑ i : {i // i ∈ s} with c i.1 = j, v i * aeval y (u (some l) i.1) =
        t j (some l) := by
      intro j l
      change _ = ∑ i : {i // i ∈ s} with (c i.1 = j ∧ p i.1 = some l), v i
      rw [← filter_filter, sum_filter (fun i : {i // i ∈ s} => p i.1 = some l)]
      refine sum_congr rfl fun i _ => ?_
      simp only [u, Option.elim_some, aeval_X, y, mul_ite, mul_one, mul_zero]
    have hγ : ∀ j, ∑ i : {i // i ∈ s} with c i.1 = j, v i * aeval y (u none i.1) = ∑ x, t j x := by
      intro j
      rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun i : {i // i ∈ s} => p i.1)
        fun _ _ => mem_univ _]
      refine sum_congr rfl fun x _ => ?_
      rw [filter_filter]
      exact sum_congr rfl fun i _ => by simp [u]
    have ht0 : ∀ j j' x, t j x = t j' x := by
      intro j j' x
      rcases x with - | l
      · have h3 := hv1 j j' none
        rw [hγ, hγ, Fintype.sum_option, Fintype.sum_option] at h3
        have h4 : ∀ l, t j (some l) = t j' (some l) := fun l => by
          rw [← ht, ← ht]
          exact hv1 j j' (some l)
        rw [sum_congr rfl fun l _ => h4 l] at h3
        linarith
      · rw [← ht, ← ht]
        exact hv1 j j' (some l)
    have ht1 : ∀ x ∈ Y, ∀ j, t j x = 0 := by
      intro x hx j
      obtain ⟨j', hj'⟩ := hpY x hx
      rw [ht0 j j']
      exact sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2.2 (hj' i i.2 (mem_filter.1 hi).2.1)
    have ht2 : ∀ j x, t j x = 0 := by
      intro j x
      by_cases hx : x ∈ Y
      · exact ht1 x hx j
      have hε1 : ε = 1 := by
        by_contra h
        exact hx (by simp [Y, h])
      have hxn : x = none := by
        by_contra h
        exact hx (by simp [Y, hε1, h])
      have h3 : ∑ x, t j x = 0 := by
        rw [← hγ]
        have h4 := hv2 j
        rw [hε1, Rat.cast_one, one_mul] at h4
        simpa [u] using h4
      rw [Fintype.sum_option, sum_eq_zero fun l _ => ht1 (some l) (by simp [Y, hε1]) j,
        add_zero] at h3
      rw [hxn, h3]
    funext i
    have h3 := ht2 (c i) (p i)
    have h4 : ({k : {i // i ∈ s} | c k.1 = c i.1 ∧ p k.1 = p i.1} : Finset {i // i ∈ s}) = {i} := by
      ext k
      rw [mem_filter, mem_singleton]
      refine ⟨fun h => Subtype.ext (hp (c i) (mem_coe.2 (mem_filter.2 ⟨k.2, h.2.1⟩))
        (mem_coe.2 (mem_filter.2 ⟨i.2, rfl⟩)) h.2.2), ?_⟩
      rintro rfl
      exact ⟨mem_univ _, rfl, rfl⟩
    simp only [t] at h3
    rwa [h4, sum_singleton] at h3
  have hsum : ∀ (j : Fin r) (f : ι → ℝ), ∑ i : {i // i ∈ s} with c i.1 = j, f i.1 =
      ∑ i ∈ s with c i = j, f i := by
    intro j f
    rw [sum_filter, sum_filter, ← sum_coe_sort s]
  have h3 := eq_zero_of_algebraicIndependent A ha y hy (v := fun i => α i) ((hA _ _).2
    ⟨fun j j' x => ?_, fun j => ?_⟩)
  · exact fun i hi => congrFun h3 ⟨i, hi⟩
  · rw [hsum j fun i => α i * aeval _ (u x i), hsum j' fun i => α i * aeval _ (u x i)]
    rcases x with - | l
    · simp only [u, Option.elim_none, map_one, mul_one, h1]
    · have h4 : ∀ j, ∑ i ∈ s with c i = j, α i * a i l = z l := fun j => by
        rw [← h2 j, Finset.sum_apply]
        rfl
      simp only [u, Option.elim_some, aeval_X, h4]
  · rw [hsum j α, h1 j, hε]

end Generic

/-! ### Common affine combinations -/

section Combination

variable {r d : ℕ}

/-- For more than `(r - 1)(d + 1)` points some combinations of the classes with coefficients that
are not all zero agree and have the same sum of coefficients. -/
theorem exists_ne_zero_sum_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hr : 1 ≤ r) (hι : (r - 1) * (finrank ℝ E + 1) < Fintype.card ι) (a : ι → E) (c : ι → Fin r) :
    ∃ (α : ι → ℝ) (z : E) (γ : ℝ), α ≠ 0 ∧ (∀ j, ∑ i with c i = j, α i = γ) ∧
      ∀ j, ∑ i with c i = j, α i • a i = z := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let L := Fintype.linearCombination ℝ fun i => classLift (m := m) (a i, (1 : ℝ)) (c i)
  have hL : LinearMap.ker L ≠ ⊥ := L.ker_ne_bot_of_finrank_lt (by
    simpa [finrank_pi_fintype] using hι)
  obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).1 hL
  have h1 := (sum_smul_classLift_eq_zero_iff (fun i => (a i, (1 : ℝ))) c α).1
    (LinearMap.mem_ker.1 hα)
  refine ⟨α, ∑ i with c i = 0, α i • a i, ∑ i with c i = 0, α i, hα0, fun j => ?_, fun j => ?_⟩
  · simpa [Prod.snd_sum] using congrArg Prod.snd (h1 j)
  · simpa [Prod.fst_sum] using congrArg Prod.fst (h1 j)

/-- The points of the affine hull of a class are the affine combinations of its points. -/
theorem mem_affineSpan_image_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ι → E}
    {c : ι → Fin r} {j : Fin r} {z : E} : z ∈ affineSpan ℝ (a '' {i | c i = j}) ↔
      ∃ α : ι → ℝ, ∑ i with c i = j, α i = 1 ∧ ∑ i with c i = j, α i • a i = z := by
  constructor
  · intro hz
    rw [Set.image_eq_range] at hz
    obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hz
    have h1 : ∀ i : {i // c i = j}, (if h : c i.1 = j then w ⟨i.1, h⟩ else 0) = w i :=
      fun i => dite_eq_left i.2
    refine ⟨fun i => if h : c i = j then w ⟨i, h⟩ else 0, ?_, ?_⟩
    · rw [← hw, sum_subtype _ (p := fun i => c i = j) fun i => by simp]
      exact sum_congr rfl fun i _ => h1 i
    · rw [affineCombination_eq_linear_combination _ _ _ hw,
        sum_subtype _ (p := fun i => c i = j) fun i => by simp]
      exact sum_congr rfl fun i _ => congrArg (· • a i.1) (h1 i)
  · rintro ⟨α, h1, rfl⟩
    rw [← affineCombination_eq_linear_combination _ _ _ h1]
    exact affineCombination_mem_affineSpan_image h1
      (fun i hi hi' => absurd (mem_filter.1 hi).2 hi') a

/-- A point lies in the affine hulls of all classes if and only if it is a common affine
combination. -/
theorem mem_iInter_affineSpan_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ι → E}
    {c : ι → Fin r} {z : E} : z ∈ ⋂ j, (affineSpan ℝ (a '' {i | c i = j}) : Set E) ↔
      ∃ α, IsCommonAffineCombination a c z α := by
  simp only [Set.mem_iInter, SetLike.mem_coe, mem_affineSpan_image_iff]
  constructor
  · intro h
    choose α h1 h2 using h
    refine ⟨fun i => α (c i) i, fun j => ⟨?_, ?_⟩⟩
    · rw [← h1 j]
      exact sum_congr rfl fun i hi => congrArg (α · i) (mem_filter.1 hi).2
    · rw [← h2 j]
      exact sum_congr rfl fun i hi => congrArg (α · i • a i) (mem_filter.1 hi).2
  · exact fun ⟨α, hα⟩ j => ⟨α, hα j⟩

/-- Every class has a positive coefficient, thus at most `n - r` of the `n` coefficients of a common
affine combination for `r` classes are negative. -/
theorem IsCommonAffineCombination.card_neg_add_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ι → E} {c : ι → Fin r} {z : E} {α : ι → ℝ} (h : IsCommonAffineCombination a c z α) :
    #{i | α i < 0} + r ≤ Fintype.card ι := by
  have h1 : ∀ j, ∃ i, c i = j ∧ 0 < α i := fun j => by
    by_contra! h1
    refine absurd (h j).1 (ne_of_lt (lt_of_le_of_lt (sum_nonpos fun i hi => ?_) one_pos))
    exact h1 i (mem_filter.1 hi).2
  choose f hf hpos using h1
  have h2 : r ≤ #{i | ¬ α i < 0} := by
    calc r = #(univ : Finset (Fin r)) := by simp
      _ ≤ _ := card_le_card_of_injOn f
        (fun j _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, not_lt.2 (hpos j).le⟩))
        fun j _ k _ hjk => by rw [← hf j, ← hf k, hjk]
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => α i < 0)
  rw [card_univ] at h3
  omega

variable {a : ι → Fin d → ℝ} (ha : AlgebraicIndependent ℚ fun p : ι × Fin d => a p.1 p.2)
include ha

/-- For a proper partition of `(r - 1)(d + 1) + 1` algebraically independent points, combinations of
the classes with coefficients that are not all zero agree only if the sum of the coefficients of a
class is nonzero. -/
theorem sum_ne_zero_of_sum_eq (hr : 1 ≤ r) (hι : Fintype.card ι = (r - 1) * (d + 1) + 1)
    {c : ι → Fin r} (hc : IsProper d c) {α : ι → ℝ} {z : Fin d → ℝ} {γ : ℝ} (hα : α ≠ 0)
    (h1 : ∀ j, ∑ i with c i = j, α i = γ) (h2 : ∀ j, ∑ i with c i = j, α i • a i = z) :
    γ ≠ 0 := by
  classical
  intro hγ
  refine hα (funext fun i => ?_)
  exact eq_zero_of_sum_eq ha hr univ c (fun j => (hc j).2) (.inr ⟨hι.le, hγ⟩) h1 h2 i (mem_univ i)

/-- **All coefficients are nonzero** in a common affine combination for a proper partition of
`(r - 1)(d + 1) + 1` algebraically independent points. -/
theorem IsCommonAffineCombination.ne_zero (hr : 1 ≤ r)
    (hι : Fintype.card ι = (r - 1) * (d + 1) + 1) {c : ι → Fin r} (hc : IsProper d c)
    {z : Fin d → ℝ} {α : ι → ℝ} (h : IsCommonAffineCombination a c z α) (i₀ : ι) : α i₀ ≠ 0 := by
  classical
  intro h0
  have h1 : ∀ (j : Fin r) {W : Type} [AddCommGroup W] [Module ℝ W] (f : ι → W),
      ∑ i ∈ univ.erase i₀ with c i = j, α i • f i = ∑ i with c i = j, α i • f i := by
    intro j W _ _ f
    refine sum_subset (filter_subset_filter _ (erase_subset _ _)) fun i hi hi' => ?_
    have h2 : i = i₀ := by
      by_contra h2
      exact hi' (mem_filter.2 ⟨mem_erase.2 ⟨h2, mem_univ i⟩, (mem_filter.1 hi).2⟩)
    rw [h2, h0, zero_smul]
  have h2 := eq_zero_of_sum_eq ha hr (univ.erase i₀) c (α := α) (z := z) (γ := 1)
    (fun j => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hc j).2)
    (.inl (by rw [card_erase_of_mem (mem_univ _), card_univ, hι, Nat.add_sub_cancel]))
    (fun j => by simpa [(h j).1] using h1 j fun _ => (1 : ℝ)) fun j => (h1 j a).trans (h j).2
  refine one_ne_zero (α := ℝ) ((h (c i₀)).1.symm.trans (sum_eq_zero fun i _ => ?_))
  by_cases hi : i = i₀
  exacts [hi ▸ h0, h2 i (mem_erase.2 ⟨hi, mem_univ i⟩)]

/-- **The common affine combination of a proper partition** (Proposition 1.1 of I. Bárány, P.
Soberón, *Tverberg plus minus*, arXiv:1612.05630, first part). Let `(r - 1)(d + 1) + 1` points of
`ℝ^d` with algebraically independent coordinates be partitioned into `r` classes with at least `1`
and at most `d + 1` points. There are exactly one point `z` and exactly one family of coefficients
that represent `z` as an affine combination of the points of every class. -/
theorem existsUnique_isCommonAffineCombination (hr : 1 ≤ r)
    (hι : Fintype.card ι = (r - 1) * (d + 1) + 1) {c : ι → Fin r} (hc : IsProper d c) :
    ∃! q : (Fin d → ℝ) × (ι → ℝ), IsCommonAffineCombination a c q.1 q.2 := by
  classical
  obtain ⟨α, z, γ, hα, h1, h2⟩ := exists_ne_zero_sum_eq hr (by simp [hι]) a c
  have hγ := sum_ne_zero_of_sum_eq ha hr hι hc hα h1 h2
  have hex : IsCommonAffineCombination a c (γ⁻¹ • z) fun i => γ⁻¹ * α i := fun j => by
    refine ⟨by rw [← mul_sum, h1, inv_mul_cancel₀ hγ], ?_⟩
    simp only [mul_smul]
    rw [← smul_sum, h2]
  have hun : ∀ {z z' α α'}, IsCommonAffineCombination a c z α →
      IsCommonAffineCombination a c z' α' → α = α' := by
    intro z z' α α' h h'
    refine sub_eq_zero.1 (funext fun i => ?_)
    refine eq_zero_of_sum_eq ha hr univ c (fun j => (hc j).2) (z := z - z') (γ := 0)
      (.inr ⟨hι.le, rfl⟩) (fun j => ?_) (fun j => ?_) i (mem_univ i)
    · simp only [Pi.sub_apply, sum_sub_distrib, (h j).1, (h' j).1, sub_self]
    · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, (h j).2, (h' j).2]
  refine ⟨(_, _), hex, fun q hq => ?_⟩
  have h3 := hun hq hex
  refine Prod.ext ?_ h3
  rw [← (hq ⟨0, hr⟩).2, h3]
  exact (hex ⟨0, hr⟩).2

/-- **The affine hulls of the classes of a proper partition have exactly one common point**
(Proposition 1.1 of I. Bárány, P. Soberón, *Tverberg plus minus*, arXiv:1612.05630, first part). -/
theorem exists_iInter_affineSpan_eq_singleton (hr : 1 ≤ r)
    (hι : Fintype.card ι = (r - 1) * (d + 1) + 1) {c : ι → Fin r} (hc : IsProper d c) :
    ∃ z, ⋂ j, (affineSpan ℝ (a '' {i | c i = j}) : Set (Fin d → ℝ)) = {z} := by
  obtain ⟨⟨z, α⟩, h, hun⟩ := existsUnique_isCommonAffineCombination ha hr hι hc
  refine ⟨z, Set.Subset.antisymm (fun z' hz' => ?_) (Set.singleton_subset_iff.2
    (mem_iInter_affineSpan_iff.2 ⟨α, h⟩))⟩
  obtain ⟨α', hα'⟩ := mem_iInter_affineSpan_iff.1 hz'
  exact congrArg Prod.fst (hun (z', α') hα')

/-- **At most `(r - 1)(d + 1)` algebraically independent points have no partition into `r` classes
whose affine hulls have a common point** (Proposition 1.1 of I. Bárány, P. Soberón, *Tverberg plus
minus*, arXiv:1612.05630, second part). The classes may be empty or have any number of points. -/
theorem iInter_affineSpan_eq_empty (hr : 1 ≤ r) (hι : Fintype.card ι ≤ (r - 1) * (d + 1))
    (c : ι → Fin r) :
    ⋂ j, (affineSpan ℝ (a '' {i | c i = j}) : Set (Fin d → ℝ)) = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨β, hβ⟩ := mem_iInter_affineSpan_iff.1 hz
  -- in every class at most `d + 1` points are needed
  have h1 : ∀ j, ∃ (B : Finset ι) (α : ι → ℝ), (∀ i ∈ B, c i = j) ∧ #B ≤ d + 1 ∧
      ∑ i ∈ B, α i = 1 ∧ ∑ i ∈ B, α i • a i = z := by
    intro j
    let v : ι → (Fin d → ℝ) × ℝ := fun i => (a i, 1)
    obtain ⟨b, hbj, -, hspan, hind⟩ := exists_linearIndepOn_extension (K := ℝ) (v := v)
      (linearIndepOn_empty ℝ v) (Set.empty_subset {i | c i = j})
    have hz' : (z, (1 : ℝ)) ∈ Submodule.span ℝ (v '' (b.toFinset : Set ι)) := by
      rw [Set.coe_toFinset]
      have h2 : (z, (1 : ℝ)) = ∑ i with c i = j, β i • v i := by
        refine Prod.ext ?_ ?_
        · simp [v, Prod.fst_sum, (hβ j).2]
        · simp [v, Prod.snd_sum, (hβ j).1]
      rw [h2]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (hspan ⟨i, (mem_filter.1 hi).2, rfl⟩)
    obtain ⟨α, hα⟩ := Submodule.mem_span_image_finset_iff_exists_fun' ℝ |>.1 hz'
    refine ⟨b.toFinset, α, fun i hi => hbj (Set.mem_toFinset.1 hi), ?_, ?_, ?_⟩
    · have := hind.linearIndependent.fintype_card_le_finrank
      rw [Set.toFinset_card]
      simpa using this
    · simpa [v, Prod.snd_sum] using congrArg Prod.snd hα
    · simpa [v, Prod.fst_sum] using congrArg Prod.fst hα
  choose B α hB hBd h1 h2 using h1
  have h3 : ∀ j, {i ∈ univ.biUnion B | c i = j} = B j := by
    intro j
    ext i
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    refine ⟨?_, fun hi => ⟨⟨j, hi⟩, hB j i hi⟩⟩
    rintro ⟨⟨k, hk⟩, rfl⟩
    rwa [hB k i hk]
  have h4 := eq_zero_of_sum_eq ha hr (univ.biUnion B) c (α := fun i => α (c i) i) (z := z) (γ := 1)
    (fun j => by rw [h3]; exact hBd j) (.inl ((card_le_univ _).trans hι))
    (fun j => by
      rw [h3, ← h1 j]
      exact sum_congr rfl fun i hi => by rw [hB j i hi])
    fun j => by
      rw [h3, ← h2 j]
      exact sum_congr rfl fun i hi => by rw [hB j i hi]
  let j₀ : Fin r := ⟨0, hr⟩
  refine one_ne_zero (α := ℝ) ((h1 j₀).symm.trans (sum_eq_zero fun i hi => ?_))
  have h5 := h4 i (mem_biUnion.2 ⟨j₀, mem_univ _, hi⟩)
  rwa [hB j₀ i hi] at h5

/-! ### Prescribed signs -/

/-- **Tverberg plus minus with a prescribed set of negative coefficients.** Let `r ≥ 2`, let `(r -
1)(d + 1) + 1` points of `ℝ^d` have algebraically independent coordinates, and let `M` be a set of
indices such that the convex hulls of the points with index in `M` and of the other points are
disjoint. There is a partition into `r` classes with at least `1` and at most `d + 1` points such
that in the common affine combination either `α i < 0` if and only if `i ∈ M`, or `α i < 0` if and
only if `i ∉ M`. This is Theorem 3.1 of I. Bárány, P. Soberón, *Tverberg plus minus*,
arXiv:1612.05630. -/
theorem exists_partition_neg_iff_mem_or [DecidableEq ι] (hr : 2 ≤ r)
    (hι : Fintype.card ι = (r - 1) * (d + 1) + 1) (M : Finset ι)
    (hM : Disjoint (convexHull ℝ (a '' (M : Set ι))) (convexHull ℝ (a '' ((Mᶜ : Finset ι) :
      Set ι)))) :
    ∃ c : ι → Fin r, IsProper d c ∧ ∃ z α, IsCommonAffineCombination a c z α ∧
      ((∀ i, α i < 0 ↔ i ∈ M) ∨ ∀ i, α i < 0 ↔ i ∉ M) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨c, α, z, γ, hc, hz, h1, h2, hneg, hpos⟩ := exists_signed_partition (m := m) (by omega)
    (by simpa using hι) a M hM
  have hc' : IsProper d c := fun j => by simpa using hc j
  have hα : α ≠ 0 := by
    rintro rfl
    refine hz (Prod.ext ?_ ?_)
    · simpa using (h2 0).symm
    · simpa using (h1 0).symm
  have hγ := sum_ne_zero_of_sum_eq ha (by omega) hι hc' hα h1 h2
  have hcomb : IsCommonAffineCombination a c (γ⁻¹ • z) fun i => γ⁻¹ * α i := fun j => by
    refine ⟨by rw [← mul_sum, h1, inv_mul_cancel₀ hγ], ?_⟩
    simp only [mul_smul]
    rw [← smul_sum, h2]
  have hne : ∀ i, α i ≠ 0 := fun i => right_ne_zero_of_mul (hcomb.ne_zero ha (by omega) hι hc' i)
  have hsign : ∀ i, α i < 0 ↔ i ∈ M := fun i =>
    ⟨fun h => by_contra fun hi => absurd h (not_lt.2 (hpos i hi)),
      fun hi => lt_of_le_of_ne (hneg i hi) (hne i)⟩
  refine ⟨c, hc', _, _, hcomb, ?_⟩
  rcases lt_or_gt_of_ne hγ with h | h
  · right
    intro i
    rw [← hsign i, mul_neg_iff, not_lt]
    have h3 := inv_neg''.2 h
    constructor
    · rintro (h4 | h4)
      exacts [absurd h4.1 h3.not_gt, h4.2.le]
    · exact fun h4 => .inr ⟨h3, lt_of_le_of_ne h4 (hne i).symm⟩
  · left
    intro i
    rw [← hsign i]
    exact ⟨fun h4 => neg_of_mul_neg_right h4 (inv_pos.2 h).le, fun h4 =>
      mul_neg_of_pos_of_neg (inv_pos.2 h) h4⟩

/-- **Tverberg plus minus with a prescribed small set of negative coefficients.** Let `r ≥ 2`, let
`(r - 1)(d + 1) + 1` points of `ℝ^d` have algebraically independent coordinates, and let `M` be a
set of at most `r - 1` indices such that the convex hulls of the points with index in `M` and of the
other points are disjoint. There is a partition into `r` classes with at least `1` and at most `d +
1` points such that in the common affine combination `α i < 0` if and only if `i ∈ M`. This is
Theorem 1.3 of I. Bárány, P. Soberón, *Tverberg plus minus*, arXiv:1612.05630. -/
theorem exists_partition_neg_iff_mem [DecidableEq ι] (hr : 2 ≤ r)
    (hι : Fintype.card ι = (r - 1) * (d + 1) + 1) (M : Finset ι) (hMr : #M ≤ r - 1)
    (hM : Disjoint (convexHull ℝ (a '' (M : Set ι))) (convexHull ℝ (a '' ((Mᶜ : Finset ι) :
      Set ι)))) :
    ∃ c : ι → Fin r, IsProper d c ∧ ∃ z α, IsCommonAffineCombination a c z α ∧
      ∀ i, α i < 0 ↔ i ∈ M := by
  obtain ⟨c, hc, z, α, h, hs | hs⟩ := exists_partition_neg_iff_mem_or ha hr hι M hM
  · exact ⟨c, hc, z, α, h, hs⟩
  -- some class contains no point of `M`
  exfalso
  obtain ⟨j, hj⟩ : ∃ j, j ∉ M.image c := by
    by_contra! h1
    have h2 := card_le_card (fun j _ => h1 j : (univ : Finset (Fin r)) ⊆ M.image c)
    have h3 := card_image_le (s := M) (f := c)
    rw [card_univ, Fintype.card_fin] at h2
    omega
  refine absurd (h j).1 (ne_of_lt (lt_of_le_of_lt (sum_nonpos fun i hi => ?_) one_pos))
  exact ((hs i).2 fun hi' => hj (mem_image.2 ⟨i, hi', (mem_filter.1 hi).2⟩)).le

/-- Algebraically independent points have a subset of every size that is separated from the other
points by a hyperplane. -/
theorem exists_card_eq_and_disjoint_convexHull [DecidableEq ι] (hd : 1 ≤ d) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : ∃ M : Finset ι, #M = k ∧
      Disjoint (convexHull ℝ (a '' (M : Set ι))) (convexHull ℝ (a '' ((Mᶜ : Finset ι) :
        Set ι))) := by
  let f : ι → ℝ := fun i => a i ⟨0, hd⟩
  have hf : Function.Injective f := fun i j hij =>
    congrArg Prod.fst (ha.injective (a₁ := (i, ⟨0, hd⟩)) (a₂ := (j, ⟨0, hd⟩)) hij)
  obtain ⟨M, hMk, hM⟩ : ∃ M : Finset ι, #M = k ∧ ∀ i ∈ M, ∀ j ∉ M, f i < f j := by
    induction k with
    | zero => exact ⟨∅, card_empty, by simp⟩
    | succ k ih =>
      obtain ⟨M, hMk, hM⟩ := ih (by omega)
      have hne : (Mᶜ).Nonempty := card_pos.1 (by rw [card_compl]; omega)
      obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image Mᶜ f hne
      refine ⟨insert i₀ M, by rw [card_insert_of_notMem (mem_compl.1 hi₀), hMk],
        fun i hi j hj => ?_⟩
      rw [mem_insert, not_or] at hj
      rcases mem_insert.1 hi with rfl | hi
      · exact lt_of_le_of_ne (hmin j (mem_compl.2 hj.2)) fun h => hj.1 (hf h).symm
      · exact hM i hi j hj.2
  refine ⟨M, hMk, Set.disjoint_left.2 fun x hx hx' => ?_⟩
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ⟨0, hd⟩
  have h1 : ∀ j ∉ M, ℓ x < f j := by
    intro j hj
    refine convexHull_min ?_ (convex_halfSpace_lt ℓ.isLinear (f j)) hx
    rintro _ ⟨i, hi, rfl⟩
    exact hM i hi j hj
  have h2 : ℓ x < ℓ x := by
    refine convexHull_min ?_ (convex_halfSpace_gt ℓ.isLinear (ℓ x)) hx'
    rintro _ ⟨j, hj, rfl⟩
    exact h1 j (mem_compl.1 hj)
  exact lt_irrefl _ h2

/-- **Tverberg plus minus.** Let `r ≥ 2`, `d ≥ 1` and `k ≤ r - 1`, and let `(r - 1)(d + 1) + 1`
points of `ℝ^d` have algebraically independent coordinates. There is a partition into `r` classes
with at least `1` and at most `d + 1` points such that exactly `k` coefficients in the common affine
combination are negative. This is Theorem 1.2 of I. Bárány, P. Soberón, *Tverberg plus minus*,
arXiv:1612.05630. The case `k = 0` is Tverberg's theorem. -/
theorem exists_partition_card_neg_eq (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hι : Fintype.card ι = (r - 1) * (d + 1) + 1) {k : ℕ} (hk : k ≤ r - 1) :
    ∃ c : ι → Fin r, IsProper d c ∧ ∃ z α, IsCommonAffineCombination a c z α ∧
      #{i | α i < 0} = k := by
  classical
  obtain ⟨M, hMk, hM⟩ := exists_card_eq_and_disjoint_convexHull ha hd (k := k) (by
    rw [hι, mul_add, mul_one]
    omega)
  obtain ⟨c, hc, z, α, h, hs⟩ := exists_partition_neg_iff_mem ha hr hι M (hMk.trans_le hk) hM
  refine ⟨c, hc, z, α, h, ?_⟩
  simp only [hs, filter_univ_mem]
  exact hMk

/-- **Partitions with as many negative as positive coefficients.** Let `r` and `d` be even and
positive, and let `(r - 1)(d + 1) + 1` points of `ℝ^d` have algebraically independent coordinates.
There is a partition into `r` classes with at least `1` and at most `d + 1` points such that exactly
half of the coefficients in the common affine combination are negative. This is Corollary 3.1 of I.
Bárány, P. Soberón, *Tverberg plus minus*, arXiv:1612.05630. -/
theorem exists_partition_card_neg_eq_half (hr : Even r) (hr0 : 0 < r) (hd : Even d) (hd0 : 0 < d)
    (hι : Fintype.card ι = (r - 1) * (d + 1) + 1) :
    ∃ c : ι → Fin r, IsProper d c ∧ ∃ z α, IsCommonAffineCombination a c z α ∧
      2 * #{i | α i < 0} = (r - 1) * (d + 1) + 1 := by
  classical
  obtain ⟨k, hk⟩ : Even ((r - 1) * (d + 1) + 1) :=
    ((Nat.Even.sub_odd hr0 hr odd_one).mul hd.add_one).add_one
  obtain ⟨M, hMk, hM⟩ := exists_card_eq_and_disjoint_convexHull ha hd0 (k := k) (by omega)
  have hr2 : 2 ≤ r := by
    obtain ⟨l, rfl⟩ := hr
    omega
  obtain ⟨c, hc, z, α, h, hs⟩ := exists_partition_neg_iff_mem_or ha hr2 hι M hM
  refine ⟨c, hc, z, α, h, ?_⟩
  rcases hs with hs | hs
  · simp only [hs, filter_univ_mem]
    omega
  · simp only [hs]
    have h1 : ({i | i ∉ M} : Finset ι) = Mᶜ := by
      ext i
      simp
    rw [h1, card_compl]
    omega

end Combination

end TopComb.PlusMinus
