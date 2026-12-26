module

public import TopComb.BorsukUlamForms.LovaszFunctor
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Lovász complex of a complete graph is a sphere

In the complete graph with the vertices `0, …, k` the common neighbors of a set of vertices are the
vertices outside the set. So the closed sets are the nonempty proper subsets of the set of the
vertices, the involution is the complement, and the Lovász complex is the barycentric subdivision of
the boundary of the simplex of dimension `k`. This file gives a homeomorphism of its realization to
the sphere `Sᵏ⁻¹` that carries the involution to the antipodal map.

A point `x` of the realization is a chain of sets with weights. Let `f(a)` be the sum of the weights
of the sets that contain the vertex `a`. The values of `f` have the maximum `1` and the minimum `0`,
the chain and the weights are determined by `f`, and every function with these two properties
occurs. The involution takes `f` to `1 - f`. The homeomorphism sends `x` to the vector
`(f(0) - f(k), …, f(k - 1) - f(k))` divided by its norm.

* `exists_chain_of_nonneg`: a nonnegative function on a finite set is the sum of the indicator
  functions of a chain of sets with nonnegative weights.
* `closedOrderIso`: the closed sets of a complete graph.
* `sphereHomeomorph`: the homeomorphism, and `sphereHomeomorph_neg_one_smul`: it commutes with the
  involutions.
* `exists_equivariantMap_sphere_of_colorable`: a coloring of a graph with `k + 1` colors gives an
  equivariant map from the Lovász complex to the sphere `Sᵏ⁻¹`.

## References

* J. W. Walker, *From graphs to ortholattices and equivariant maps*, J. Combin. Theory Ser. B 35
  (1983), 171–192.
* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 4.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Lovasz

namespace TopComb.BorsukUlamForms

/-! ### Chains of sets with given sums of weights -/

/-- **Functions as weighted chains**: for a function `f ≥ 0` on a finite set there is a chain of
nonempty sets with nonnegative weights such that `f(a)` is the sum of the weights of the sets that
contain `a`. By `TopComb.chain_weights_unique` the weights are unique. -/
theorem exists_chain_of_nonneg {W : Type*} [Fintype W] [DecidableEq W] (f : W → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∃ c : Finset W → ℝ, (∀ A, 0 ≤ c A) ∧ c ∅ = 0 ∧
      (∀ A B, c A ≠ 0 → c B ≠ 0 → A ⊆ B ∨ B ⊆ A) ∧ ∀ a, ∑ A with a ∈ A, c A = f a := by
  induction hn : (univ.filter fun a => f a ≠ 0).card using Nat.strong_induction_on
    generalizing f with
  | _ n ih =>
    subst hn
    set S := univ.filter fun a => f a ≠ 0 with hS
    have hmS (a) : a ∈ S ↔ f a ≠ 0 := by simp [hS]
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨fun _ => 0, fun _ => le_rfl, rfl, fun _ _ h => absurd rfl h, fun a => ?_⟩
      rw [sum_const_zero]
      by_contra h'
      exact notMem_empty a (h ▸ (hmS a).2 (Ne.symm h'))
    · obtain ⟨m, hm, hmin⟩ := S.exists_min_image f h
      have hm0 : 0 < f m := (hf m).lt_of_ne' ((hmS m).1 hm)
      let f' : W → ℝ := fun a => if a ∈ S then f a - f m else 0
      have hf' (a) : 0 ≤ f' a := by
        simp only [f']
        split_ifs with ha
        exacts [sub_nonneg.2 (hmin a ha), le_rfl]
      have hlt : (univ.filter fun a => f' a ≠ 0).card < S.card := by
        refine card_lt_card (ssubset_of_subset_not_subset (fun a ha => ?_) fun h' => ?_)
        · by_contra haS
          exact (mem_filter.1 ha).2 (ite_eq_right haS)
        · exact (mem_filter.1 (h' hm)).2 (by simp [f', hm])
      obtain ⟨c, h0, he, hc, hs⟩ := ih _ hlt f' hf' rfl
      have hcS (A) (hA : c A ≠ 0) : A ⊆ S := by
        intro a ha
        by_contra haS
        have h1 : c A ≤ f' a := hs a ▸ single_le_sum (f := c) (fun B _ => h0 B)
          (mem_filter.2 ⟨mem_univ A, ha⟩)
        rw [show f' a = 0 from ite_eq_right haS] at h1
        exact hA (le_antisymm h1 (h0 A))
      refine ⟨fun A => c A + if A = S then f m else 0, fun A => ?_, ?_, fun A B hA hB => ?_,
        fun a => ?_⟩
      · refine add_nonneg (h0 A) ?_
        split_ifs
        exacts [hm0.le, le_rfl]
      · dsimp only
        rw [he, ite_eq_right (fun h' : ∅ = S => h.ne_empty h'.symm), add_zero]
      · have key (A) (hA : (c A + if A = S then f m else 0) ≠ 0) : c A ≠ 0 ∨ A = S := by
          by_contra! h'
          exact hA (by rw [h'.1, ite_eq_right h'.2, add_zero])
        rcases key A hA with h1 | rfl <;> rcases key B hB with h2 | h2
        exacts [hc A B h1 h2, .inl (h2 ▸ hcS A h1), .inr (hcS B h2), .inl h2.superset]
      · rw [sum_add_distrib, hs a, sum_filter, sum_congr rfl (g := fun A =>
          if A = S then if a ∈ S then f m else 0 else 0) fun A _ => by
            by_cases h1 : A = S <;> simp [h1], sum_ite_eq' univ S, ite_eq_left (mem_univ S)]
        simp only [f']
        split_ifs with ha
        · ring
        · rw [add_zero]
          by_contra h'
          exact ha ((hmS a).2 (Ne.symm h'))

/-! ### The closed sets of a complete graph -/

-- The finiteness of the set of the closed sets comes from the general case of a finite graph.
attribute [-instance] Nat.decidableExistsFin

variable {k : ℕ}

/-- The complete graph on `k + 1` vertices. -/
abbrev completeG (k : ℕ) : SimpleGraph (Fin (k + 1)) := ⊤

/-- The set of vertices of a closed set. -/
def closedSet (A : Closed (completeG k)) : Finset (Fin (k + 1)) :=
  A.1.map (Function.Embedding.subtype _)

theorem mem_closedSet {A : Closed (completeG k)} {a : Fin (k + 1)} :
    a ∈ closedSet A ↔ ∃ h, (⟨a, h⟩ : Vert (completeG k)) ∈ A.1 := by
  simp [closedSet]

theorem closedSet_subset_iff {A B : Closed (completeG k)} : closedSet A ⊆ closedSet B ↔ A ≤ B :=
  map_subset_map

theorem closedSet_injective : Function.Injective (closedSet (k := k)) := fun _ _ h =>
  Subtype.ext (map_injective _ h)

/-- The common neighbors of a closed set are the vertices outside. -/
theorem closedSet_cnClosed (A : Closed (completeG k)) :
    closedSet (cnClosed A) = (closedSet A)ᶜ := by
  obtain ⟨b, hb⟩ := A.2.1
  obtain ⟨c, hc⟩ := A.2.2.1
  have hbc : (b : Fin (k + 1)) ≠ c := mem_cn.1 hc b hb
  ext a
  rw [mem_closedSet, mem_compl, mem_closedSet]
  constructor
  · rintro ⟨h, h1⟩ ⟨h', h2⟩
    exact mem_cn.1 h1 _ h2 rfl
  · intro h
    have ha : ∃ w, (completeG k).Adj a w := by
      by_cases hab : a = b
      · exact ⟨c, hab ▸ hbc⟩
      · exact ⟨b, hab⟩
    exact ⟨ha, mem_cn.2 fun v hv hva => h ⟨ha, by
      rwa [show (⟨a, ha⟩ : Vert (completeG k)) = v from Subtype.ext hva.symm]⟩⟩

theorem closedSet_nonempty (A : Closed (completeG k)) : (closedSet A).Nonempty := A.2.1.map

theorem closedSet_ne_univ (A : Closed (completeG k)) : closedSet A ≠ univ := fun h => by
  have h1 := closedSet_nonempty (cnClosed A)
  rw [closedSet_cnClosed, h, compl_univ] at h1
  exact not_nonempty_empty h1

theorem exists_closedSet_eq {S : Finset (Fin (k + 1))} (h : S.Nonempty) (h' : S ≠ univ) :
    ∃ A : Closed (completeG k), closedSet A = S := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, c ∉ S := by
    by_contra! h1
    exact h' (eq_univ_iff_forall.2 h1)
  have hbc : b ≠ c := fun h => hc (h ▸ hb)
  have hV (a) : ∃ w, (completeG k).Adj a w := by
    by_cases hab : a = b
    · exact ⟨c, hab ▸ hbc⟩
    · exact ⟨b, hab⟩
  let A : Finset (Vert (completeG k)) := univ.filter fun v => (v : Fin (k + 1)) ∈ S
  have hA (v) : v ∈ A ↔ (v : Fin (k + 1)) ∈ S := by simp [A]
  have hcn (v) : v ∈ cn (completeG k) A ↔ (v : Fin (k + 1)) ∉ S := by
    rw [mem_cn]
    refine ⟨fun h hv => h v ((hA v).2 hv) rfl, fun h a ha hav => h ?_⟩
    rw [← hav]
    exact (hA a).1 ha
  refine ⟨⟨A, ⟨⟨b, hV b⟩, (hA _).2 hb⟩, ⟨⟨c, hV c⟩, (hcn _).2 hc⟩, ?_⟩, ?_⟩
  · ext v
    rw [mem_cn, hA]
    refine ⟨fun h => ?_, fun hv a ha hav => (hcn a).1 ha ?_⟩
    · by_contra hv
      exact h v ((hcn v).2 hv) rfl
    · rw [hav]
      exact hv
  · ext a
    rw [mem_closedSet]
    exact ⟨fun ⟨h, h1⟩ => (hA _).1 h1, fun h => ⟨hV a, (hA _).2 h⟩⟩

/-- **The closed sets of a complete graph** are the nonempty proper subsets of the set of the
vertices: the Lovász complex is the order complex of the proper part of a Boolean lattice, the
barycentric subdivision of the boundary of a simplex. -/
def closedOrderIso (k : ℕ) :
    Closed (completeG k) ≃o {S : Finset (Fin (k + 1)) // S.Nonempty ∧ S ≠ univ} where
  toEquiv := .ofBijective (fun A => ⟨closedSet A, closedSet_nonempty A, closedSet_ne_univ A⟩)
    ⟨fun _ _ h => closedSet_injective (congrArg Subtype.val h), fun S =>
      (exists_closedSet_eq S.2.1 S.2.2).imp fun _ h => Subtype.ext h⟩
  map_rel_iff' := closedSet_subset_iff

@[simp] theorem closedOrderIso_apply (A : Closed (completeG k)) :
    (closedOrderIso k A : Finset (Fin (k + 1))) = closedSet A := rfl

/-! ### The sums of the weights -/

/-- The sum of the weights of the sets that contain the vertex `a`. -/
def level (x : (lovaszComplex (completeG k)).Realization) (a : Fin (k + 1)) : ℝ :=
  ∑ A with a ∈ closedSet A, x.1 A

variable (x y : (lovaszComplex (completeG k)).Realization)

theorem continuous_level (a : Fin (k + 1)) :
    Continuous fun x : (lovaszComplex (completeG k)).Realization => level x a :=
  continuous_finsetSum _ fun A _ => (continuous_apply A).comp (continuous_realization_coe _)

theorem level_neg_one_smul (a : Fin (k + 1)) : level ((-1 : ℤˣ) • x) a = 1 - level x a := by
  have h : ∑ A with a ∉ closedSet A, x.1 A = 1 - level x a := by
    rw [← sum_coord x, ← sum_filter_add_sum_filter_not univ (fun A => a ∈ closedSet A), level,
      add_sub_cancel_left]
  rw [← h, level, sum_filter, sum_filter]
  refine Fintype.sum_equiv cnClosed_involutive.toPerm _ _ fun A => ?_
  rw [neg_coord]
  change _ = if a ∉ closedSet (cnClosed A) then x.1 (cnClosed A) else 0
  simp only [closedSet_cnClosed, mem_compl, not_not]

theorem level_le_one (a : Fin (k + 1)) : level x a ≤ 1 := by
  rw [← sum_coord x]
  exact sum_le_univ_sum_of_nonneg (coord_nonneg x)

theorem level_nonneg (a : Fin (k + 1)) : 0 ≤ level x a := sum_nonneg fun A _ => coord_nonneg x A

/-- The value `1` occurs at the vertices of the smallest set of the chain. -/
theorem exists_level_eq_one : ∃ a, level x a = 1 := by
  obtain ⟨C, hC⟩ := exists_coord_ne_zero x
  obtain ⟨M, hM⟩ := (univ.filter fun A => x.1 A ≠ 0).exists_minimal
    ⟨C, mem_filter.2 ⟨mem_univ C, hC⟩⟩
  obtain ⟨a, ha⟩ := closedSet_nonempty M
  refine ⟨a, ?_⟩
  rw [← sum_coord x, level, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : x.1 A = 0
  · rw [hA, ite_self]
  · refine ite_eq_left (closedSet_subset_iff.2 ?_ ha)
    rcases coord_chain x (mem_filter.1 hM.1).2 hA with h | h
    · exact h
    · exact hM.2 (mem_filter.2 ⟨mem_univ A, hA⟩) h

theorem exists_level_eq_zero : ∃ a, level x a = 0 := by
  obtain ⟨a, ha⟩ := exists_level_eq_one ((-1 : ℤˣ) • x)
  rw [level_neg_one_smul] at ha
  exact ⟨a, by linarith⟩

variable {x y}

/-- The weights are determined by the sums. -/
theorem ext_of_level (h : ∀ a, level x a = level y a) : x = y := by
  let c : (lovaszComplex (completeG k)).Realization → Finset (Fin (k + 1)) → ℝ := fun x S =>
    ∑ A with closedSet A = S, x.1 A
  have h0 (x) (S) : 0 ≤ c x S := sum_nonneg fun A _ => coord_nonneg x A
  have hne (x) (S) (hS : c x S ≠ 0) : ∃ A, x.1 A ≠ 0 ∧ closedSet A = S := by
    obtain ⟨A, hA, h1⟩ := exists_ne_zero_of_sum_ne_zero hS
    exact ⟨A, h1, (mem_filter.1 hA).2⟩
  have he (x) : c x ∅ = 0 := by
    by_contra h1
    obtain ⟨A, -, hA⟩ := hne x _ h1
    exact (closedSet_nonempty A).ne_empty hA
  have hc (x) (S T) (hS : c x S ≠ 0) (hT : c x T ≠ 0) : S ⊆ T ∨ T ⊆ S := by
    obtain ⟨A, hA, rfl⟩ := hne x S hS
    obtain ⟨B, hB, rfl⟩ := hne x T hT
    exact (coord_chain x hA hB).imp closedSet_subset_iff.2 closedSet_subset_iff.2
  have hl (x) (a) : ∑ S with a ∈ S, c x S = level x a := by
    have h1 (S : Finset (Fin (k + 1))) : (if a ∈ S then c x S else 0) =
        ∑ A, if closedSet A = S then (if a ∈ S then x.1 A else 0) else 0 := by
      split_ifs with h
      · rw [← sum_filter]
      · simp
    rw [sum_filter, sum_congr rfl fun S _ => h1 S, sum_comm, level, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have hcx (x) (A) : c x (closedSet A) = x.1 A := by
    simp only [c, closedSet_injective.eq_iff, filter_eq', mem_univ, ite_true, sum_singleton]
  refine Subtype.ext (Finsupp.ext fun A => ?_)
  rw [← hcx x, ← hcx y]
  exact chain_weights_unique (h0 x) (h0 y) (he x) (he y) (hc x) (hc y)
    (fun a => by rw [hl, hl, h]) _

/-- Every function with the maximum `1` and the minimum `0` occurs. -/
theorem exists_level_eq {f : Fin (k + 1) → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1)
    (h0' : ∃ a, f a = 0) (h1' : ∃ a, f a = 1) :
    ∃ x : (lovaszComplex (completeG k)).Realization, ∀ a, level x a = f a := by
  obtain ⟨a₀, ha₀⟩ := h0'
  obtain ⟨a₁, ha₁⟩ := h1'
  obtain ⟨c, hc0, hce, hc, hcf⟩ := exists_chain_of_nonneg f h0
  have hS (S) (hS : c S ≠ 0) : S.Nonempty ∧ S ≠ univ ∧ a₁ ∈ S := by
    have h2 : S.Nonempty := nonempty_iff_ne_empty.2 fun h => hS (h ▸ hce)
    refine ⟨h2, fun h => hS ?_, ?_⟩
    · have h3 := (sum_eq_zero_iff_of_nonneg fun A _ => hc0 A).1 ((hcf a₀).trans ha₀)
      exact h3 S (mem_filter.2 ⟨mem_univ _, h ▸ mem_univ _⟩)
    · by_contra h3
      obtain ⟨b, hb⟩ := h2
      have h4 := sum_lt_sum_of_chain hc0 hc hS hb h3
      rw [hcf, hcf, ha₁] at h4
      exact not_lt.2 (h1 b) h4
  have hsum (p : Finset (Fin (k + 1)) → Prop) [DecidablePred p] :
      ∑ A with p (closedSet A), c (closedSet A) = ∑ S with p S, c S := by
    rw [sum_filter, sum_filter]
    refine sum_of_injOn (closedSet (k := k)) closedSet_injective.injOn (fun _ _ => mem_univ _)
      (fun S _ hS' => ?_) fun _ _ => rfl
    by_contra h2
    have h3 : c S ≠ 0 := fun h => h2 (by rw [h, ite_self])
    obtain ⟨A, hA⟩ := exists_closedSet_eq (hS S h3).1 (hS S h3).2.1
    exact hS' ⟨A, mem_univ _, hA⟩
  have htot : ∑ A : Closed (completeG k), c (closedSet A) = 1 := by
    have h2 := hsum fun _ => True
    rw [filter_true, filter_true] at h2
    rw [h2, ← ha₁, ← hcf a₁, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases h3 : c S = 0
    · rw [h3, ite_self]
    · rw [ite_eq_left (hS S h3).2.2]
  refine ⟨Nerve.realizationMk (Finsupp.equivFunOnFinite.symm fun A => c (closedSet A))
    (univ.filter fun A => c (closedSet A) ≠ 0) (mem_orderComplex_iff.2 ⟨?_, fun A hA B hB _ => ?_⟩)
    (fun A => hc0 _) ?_ (fun A hA => mem_filter.2 ⟨mem_univ _, Finsupp.mem_support_iff.1 hA⟩),
    fun a => ?_⟩
  · by_contra h2
    rw [not_nonempty_iff_eq_empty] at h2
    rw [sum_eq_zero fun A _ => ?_] at htot
    · exact zero_ne_one htot
    · by_contra h3
      exact notMem_empty A (h2 ▸ mem_filter.2 ⟨mem_univ A, h3⟩)
  · exact (hc _ _ (mem_filter.1 (mem_coe.1 hA)).2 (mem_filter.1 (mem_coe.1 hB)).2).imp
      closedSet_subset_iff.1 closedSet_subset_iff.1
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact htot
  · exact (hsum fun S => a ∈ S).trans (hcf a)

/-! ### The sphere -/

variable (x) in
/-- The vector of the differences `f(i) - f(k)` of the sums of the weights. -/
def levelVector : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => level x i.castSucc - level x (Fin.last k)

theorem levelVector_apply (i : Fin k) :
    levelVector x i = level x i.castSucc - level x (Fin.last k) := rfl

theorem levelVector_ne_zero : levelVector x ≠ 0 := by
  intro h
  have h1 (a) : level x a = level x (Fin.last k) := by
    refine Fin.lastCases rfl (fun i => ?_) a
    have := congrArg (fun v : EuclideanSpace ℝ (Fin k) => v i) h
    exact sub_eq_zero.1 this
  obtain ⟨a, ha⟩ := exists_level_eq_one x
  obtain ⟨b, hb⟩ := exists_level_eq_zero x
  rw [h1] at ha hb
  exact zero_ne_one (hb.symm.trans ha)

theorem levelVector_neg_one_smul : levelVector ((-1 : ℤˣ) • x) = -levelVector x := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.neg_apply, levelVector_apply, levelVector_apply, level_neg_one_smul, level_neg_one_smul]
  ring

theorem continuous_levelVector : Continuous (levelVector (k := k)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (continuous_level _).sub (continuous_level _))

/-- Proportional vectors belong to the same point. -/
theorem eq_of_levelVector_eq_smul {r : ℝ} (hr : 0 < r) (h : levelVector x = r • levelVector y) :
    x = y := by
  have h1 (a) : level x a - level x (Fin.last k) = r * (level y a - level y (Fin.last k)) := by
    refine Fin.lastCases (by simp) (fun i => ?_) a
    exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v i) h
  obtain ⟨a, ha⟩ := exists_level_eq_one x
  obtain ⟨b, hb⟩ := exists_level_eq_zero x
  obtain ⟨c, hc⟩ := exists_level_eq_one y
  obtain ⟨d, hd⟩ := exists_level_eq_zero y
  have e1 := h1 a
  have e2 := h1 b
  have e3 := h1 c
  have e4 := h1 d
  have hr1 : r = 1 := by
    apply le_antisymm
    · nlinarith [level_le_one x c, level_nonneg x d]
    · nlinarith [level_le_one y a, level_nonneg y b]
  subst hr1
  refine ext_of_level fun e => ?_
  have e5 := h1 e
  linarith [level_le_one y a, level_nonneg y b, level_le_one x c, level_nonneg x d]

theorem exists_smul_levelVector_eq {u : EuclideanSpace ℝ (Fin k)} (hu : u ≠ 0) :
    ∃ (x : (lovaszComplex (completeG k)).Realization) (r : ℝ), 0 < r ∧ levelVector x = r • u := by
  let t : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) u.ofLp 0
  obtain ⟨a, ha⟩ := Finite.exists_max t
  obtain ⟨b, hb⟩ := Finite.exists_min t
  have hab : t b < t a := by
    by_contra h
    refine hu (PiLp.ext fun i => ?_)
    have h1 : t i.castSucc = u i := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
    have h2 : t (Fin.last k) = 0 := Fin.snoc_last (α := fun _ => ℝ) _ _
    change u i = 0
    linarith [ha i.castSucc, hb i.castSucc, ha (Fin.last k), hb (Fin.last k)]
  have hd : 0 < t a - t b := sub_pos.2 hab
  obtain ⟨x, hx⟩ := exists_level_eq (f := fun e => (t e - t b) / (t a - t b))
    (fun e => div_nonneg (sub_nonneg.2 (hb e)) hd.le)
    (fun e => (div_le_one hd).2 (sub_le_sub_right (ha e) _)) ⟨b, by simp⟩ ⟨a, div_self hd.ne'⟩
  refine ⟨x, (t a - t b)⁻¹, inv_pos.2 hd, PiLp.ext fun i => ?_⟩
  rw [levelVector_apply, hx, hx, PiLp.smul_apply, smul_eq_mul,
    show t i.castSucc = u i from Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i,
    show t (Fin.last k) = 0 from Fin.snoc_last (α := fun _ => ℝ) _ _]
  ring

variable (x) in
/-- The direction of the vector of the differences. -/
def levelDirection : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  ⟨‖levelVector x‖⁻¹ • levelVector x, by
    simp [norm_smul, levelVector_ne_zero]⟩

theorem continuous_levelDirection : Continuous (levelDirection (k := k)) :=
  ((continuous_levelVector.norm.inv₀ fun _ => norm_ne_zero_iff.2 levelVector_ne_zero).smul
    continuous_levelVector).subtype_mk _

theorem bijective_levelDirection : Function.Bijective (levelDirection (k := k)) := by
  constructor
  · intro x y h
    have hx := norm_pos_iff.2 (levelVector_ne_zero (x := x))
    have hy := norm_pos_iff.2 (levelVector_ne_zero (x := y))
    refine eq_of_levelVector_eq_smul (r := ‖levelVector x‖ * ‖levelVector y‖⁻¹) (by positivity) ?_
    have h1 : ‖levelVector x‖⁻¹ • levelVector x = ‖levelVector y‖⁻¹ • levelVector y :=
      congrArg Subtype.val h
    rw [mul_smul, ← h1, smul_inv_smul₀ hx.ne']
  · intro u
    have hu := mem_sphere_zero_iff_norm.1 u.2
    obtain ⟨x, r, hr, hx⟩ := exists_smul_levelVector_eq (u := u.1)
      (norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero))
    refine ⟨x, Subtype.ext ?_⟩
    change ‖levelVector x‖⁻¹ • levelVector x = u
    rw [hx, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']

/-- **The Lovász complex of the complete graph on `k + 1` vertices is the sphere `Sᵏ⁻¹`** (J. W.
Walker; Björner, *Topological methods*, Section 4). -/
def sphereHomeomorph (k : ℕ) : (lovaszComplex (completeG k)).Realization ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  have : CompactSpace (lovaszComplex (completeG k)).Realization :=
    (lovaszComplex (completeG k)).compactSpace_realization_iff_finite.2 inferInstance
  continuous_levelDirection.homeoOfEquivCompactToT2
    (f := .ofBijective levelDirection bijective_levelDirection)

theorem sphereHomeomorph_apply : sphereHomeomorph k x = levelDirection x := rfl

/-- The homeomorphism carries the involution of the Lovász complex to the antipodal map. -/
theorem sphereHomeomorph_neg_one_smul :
    sphereHomeomorph k ((-1 : ℤˣ) • x) = -sphereHomeomorph k x := by
  refine Subtype.ext ?_
  change ‖levelVector _‖⁻¹ • levelVector _ = -(‖levelVector x‖⁻¹ • levelVector x)
  rw [levelVector_neg_one_smul, norm_neg, smul_neg]

/-- **Colorings and equivariant maps to spheres** (J. W. Walker): a coloring of a finite graph `G`
with `k + 1` colors gives an equivariant map from the Lovász complex to the sphere `Sᵏ⁻¹`. -/
theorem exists_equivariantMap_sphere_of_colorable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.Colorable (k + 1)) :
    ∃ φ : C((lovaszComplex G).Realization, Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1),
      ∀ x, φ ((-1 : ℤˣ) • x) = -φ x := by
  obtain ⟨c⟩ := h
  refine ⟨(sphereHomeomorph k : C(_, _)).comp (inducedMap (H := completeG k) c).toContinuousMap,
    fun x => ?_⟩
  change sphereHomeomorph k (inducedMap (H := completeG k) c ((-1 : ℤˣ) • x)) = _
  rw [EquivariantMap.map_smul, sphereHomeomorph_neg_one_smul]
  rfl

end TopComb.BorsukUlamForms
