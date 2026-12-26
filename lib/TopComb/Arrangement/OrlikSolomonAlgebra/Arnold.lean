module

public import TopComb.Arrangement.OrlikSolomonAlgebra.DeletionRestriction
public import TopComb.Arrangement.OrlikSolomonAlgebra.Invariance
public import TopComb.ConfigurationBundle.EquivariantStiefel

/-!
# The cohomology ring of the ordered configuration space of the plane

V. I. Arnold described the cohomology ring of the space `F(ℂ, n)` of the ordered configurations of
`n` points of the plane: it is the quotient of the exterior algebra on classes `ω_{ab}`, `a < b`, of
degree one by the relations

`ω_{ab} ω_{bc} + ω_{bc} ω_{ac} + ω_{ac} ω_{ab} = 0` for `a < b < c`.

The space `F(ℂ, n)` is the complement of the braid arrangement. This module contains the algebraic
part of the proof, for every commutative ring: the algebra with this presentation is the
Orlik–Solomon algebra of the braid arrangement. In other words, the relations of the triangles
generate all relations of the Orlik–Solomon algebra.

## Main definitions and results

* `ArnoldAlgebra R n`: the algebra with the generators `ω_{ab}` and the relations of Arnold.
* `braidForm n p`: the linear form `x_a - x_b`.
* `arnoldElementEquiv`: the algebra is the Orlik–Solomon algebra of the braid arrangement.
* `isNBC_braid`: a set of pairs with distinct greater indices contains no broken circuit.

The statement on the cohomology ring is `TopComb.OrlikSolomon.arnoldRingEquiv` in the module
`TopComb.Arrangement.OrlikSolomonAlgebra.Configuration`.

## Method

Order the pairs by the greater index, and then by the smaller one. The products of generators for
sets of pairs with distinct greater indices span the algebra of Arnold, because the relation of a
triangle replaces two pairs with the same greater index by pairs with a smaller sum of the greater
indices. These sets of pairs are forests, and they contain no broken circuit. Hence the products are
linearly independent in the Orlik–Solomon algebra.

## References

* V. I. Arnold, *The cohomology ring of the colored braid group*, Mat. Zametki 5 (1969), 227–231.
* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math. 56
  (1980), 167–189.
-/

@[expose] public section

noncomputable section

open Set Matroid Module TopComb.PolyhedralProducts

namespace TopComb.OrlikSolomon

/-! ### A criterion for linear independence -/

section Criterion

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite] {R : Type*} [CommRing R]

/-- The products of generators for lists of elements that form different nbc sets are linearly
independent. The order of the elements in the lists is arbitrary. -/
theorem linearIndependent_mono_of_isNBC [M.Loopless] {B : Type*} {L : B → List α}
    (hL : ∀ b, (L b).Nodup) (h : ∀ b, IsNBC M {x | x ∈ L b})
    (hinj : ∀ b c, (∀ x, x ∈ L b ↔ x ∈ L c) → b = c) :
    LinearIndependent R fun b => mono M R (L b) := by
  classical
  have h1 : LinearIndependent R fun b => nbcMono M R (L b).toFinset :=
    (linearIndependent_nbcMono (M := M) R).comp (fun b => (⟨(L b).toFinset, mem_nbcSets.2 (by
      rw [List.coe_toFinset]
      exact h b)⟩ : nbcSets M)) fun b c hbc => hinj b c fun x => by
        have h2 := Finset.ext_iff.1 (congrArg (fun S : nbcSets M => S.1) hbc) x
        simpa using h2
  have h2 : ∀ b, ∃ u : Rˣ, mono M R (L b) = u • nbcMono M R (L b).toFinset := fun b => by
    have hp : (L b).Perm ((L b).toFinset.sort) :=
      (List.perm_ext_iff_of_nodup (hL b) (Finset.sort_nodup _ _)).2 fun x => by simp
    rcases mono_perm (M := M) (R := R) hp with h | h
    · exact ⟨1, by rw [one_smul]; exact h⟩
    · exact ⟨-1, by rw [Units.neg_smul, one_smul]; exact h⟩
  choose u hu using h2
  convert h1.units_smul u using 1
  funext b
  exact hu b

/-- A linear map is injective if it maps a spanning family to a linearly independent family. -/
theorem injective_of_span_of_linearIndependent {A B W : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup W] [Module R W] (f : A →ₗ[R] W) {v : B → A} (hv : ⊤ ≤ Submodule.span R (range v))
    (h : LinearIndependent R fun b => f (v b)) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (hv (Submodule.mem_top (x := a)))
  have h1 : c = 0 := by
    refine h ?_
    rw [map_zero, Finsupp.linearCombination_apply, ← ha, map_finsuppSum]
    exact Finsupp.sum_congr fun b _ => (map_smul f _ _).symm
  rw [h1, Finsupp.sum_zero_index]

end Criterion

/-! ### The algebra of Arnold -/

/-- The pairs `a < b` of indices. -/
abbrev IndexPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

section Algebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The relation of Arnold for `a < b < c`. -/
def arnoldRelation {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    ExteriorAlgebra R (IndexPair n →₀ R) :=
  wedgeList R [⟨(a, b), hab⟩, ⟨(b, c), hbc⟩] +
    wedgeList R [⟨(b, c), hbc⟩, ⟨(a, c), hab.trans hbc⟩] +
    wedgeList R [⟨(a, c), hab.trans hbc⟩, ⟨(a, b), hab⟩]

/-- The ideal of the relations of Arnold. -/
def arnoldIdeal : Ideal (ExteriorAlgebra R (IndexPair n →₀ R)) :=
  Ideal.span {a | ∃ (i j k : Fin n) (hij : i < j) (hjk : j < k), arnoldRelation R hij hjk = a}

/-- The ideal of the relations of Arnold is two-sided, because the relations are homogeneous. -/
instance : (arnoldIdeal R n).IsTwoSided :=
  isTwoSided_span_of_homogeneous R (by
    rintro _ ⟨i, j, k, hij, hjk, rfl⟩
    exact ⟨2, add_mem (add_mem (wedgeList_mem R [_, _]) (wedgeList_mem R [_, _]))
      (wedgeList_mem R [_, _])⟩)

/-- **The algebra of Arnold**: generators `ω_{ab}` for `a < b`, and the relations
`ω_{ab} ω_{bc} + ω_{bc} ω_{ac} + ω_{ac} ω_{ab} = 0` for `a < b < c`. -/
abbrev ArnoldAlgebra : Type _ := ExteriorAlgebra R (IndexPair n →₀ R) ⧸ arnoldIdeal R n

variable {n}

/-- The class of a product of generators in the algebra of Arnold. -/
def arnoldMono (l : List (IndexPair n)) : ArnoldAlgebra R n :=
  Ideal.Quotient.mkₐ R (arnoldIdeal R n) (wedgeList R l)

theorem arnoldMono_cons (p : IndexPair n) (l : List (IndexPair n)) :
    arnoldMono R (p :: l) = arnoldMono R [p] * arnoldMono R l := by
  rw [arnoldMono, arnoldMono, arnoldMono, ← map_mul, wedgeList_cons, wedgeList_cons, wedgeList_nil,
    mul_one]

theorem arnoldMono_perm {l l' : List (IndexPair n)} (h : l.Perm l') :
    arnoldMono R l = arnoldMono R l' ∨ arnoldMono R l = -arnoldMono R l' :=
  (wedgeList_perm R h).imp (congrArg (Ideal.Quotient.mkₐ R (arnoldIdeal R n))) fun h' =>
    (congrArg (Ideal.Quotient.mkₐ R (arnoldIdeal R n)) h').trans (map_neg _ _)

theorem arnoldMono_eq_zero {l : List (IndexPair n)} (h : ¬ l.Nodup) : arnoldMono R l = 0 := by
  rw [arnoldMono, wedgeList_eq_zero R h, map_zero]

/-- The relation of Arnold in the algebra. -/
theorem arnoldMono_relation {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    arnoldMono R [⟨(a, b), hab⟩, ⟨(b, c), hbc⟩] +
      arnoldMono R [⟨(b, c), hbc⟩, ⟨(a, c), hab.trans hbc⟩] +
        arnoldMono R [⟨(a, c), hab.trans hbc⟩, ⟨(a, b), hab⟩] = 0 := by
  rw [arnoldMono, arnoldMono, arnoldMono, ← map_add, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, b, c, hab, hbc, rfl⟩)

/-- The relation of Arnold replaces two pairs with the same greater index. -/
theorem arnoldMono_cons_cons {a b c : Fin n} (hab : a < b) (hbc : b < c) (l : List (IndexPair n)) :
    arnoldMono R (⟨(a, c), hab.trans hbc⟩ :: ⟨(b, c), hbc⟩ :: l) =
      arnoldMono R (⟨(a, b), hab⟩ :: ⟨(b, c), hbc⟩ :: l) +
        arnoldMono R (⟨(a, c), hab.trans hbc⟩ :: ⟨(a, b), hab⟩ :: l) := by
  have h := arnoldMono_relation R hab hbc
  have h1 : ∀ p q : IndexPair n, arnoldMono R [p, q] = -arnoldMono R [q, p] := fun p q => by
    have h2 := congrArg (Ideal.Quotient.mkₐ R (arnoldIdeal R n)) (ExteriorAlgebra.ι_add_mul_swap
      (R := R) (Finsupp.single p 1) (Finsupp.single q (1 : R)))
    rw [map_add, map_zero] at h2
    refine eq_neg_of_add_eq_zero_left ?_
    simpa only [arnoldMono, wedgeList_cons, wedgeList_nil, mul_one] using h2
  have h3 : ∀ p q : IndexPair n,
      arnoldMono R (p :: q :: l) = arnoldMono R [p, q] * arnoldMono R l := fun p q => by
    rw [arnoldMono_cons, arnoldMono_cons R q, arnoldMono_cons R p [q], mul_assoc]
  rw [h3, h3, h3, ← add_mul, h1 ⟨(a, c), _⟩ ⟨(b, c), _⟩]
  congr 1
  rw [neg_eq_iff_add_eq_zero, ← h]
  abel

end Algebra

/-- If a function takes a value twice on a list, then the list has a permutation that begins with
two such elements. -/
theorem exists_perm_cons_cons {α β : Type*} (f : α → β) {l : List α} (h : ¬ (l.map f).Nodup) :
    ∃ p q m, l.Perm (p :: q :: m) ∧ f p = f q := by
  classical
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨q, hq, hqx⟩ := List.mem_map.1 h
      exact ⟨x, q, l.erase q, (List.perm_cons_erase hq).cons x, hqx.symm⟩
    · obtain ⟨p, q, m, hm, hpq⟩ := ih h
      exact ⟨p, q, x :: m, (hm.cons x).trans ((List.Perm.swap p x _).trans
        ((List.Perm.swap q x _).cons p)), hpq⟩

section Span

variable (R : Type*) [CommRing R] {n : ℕ}

/-- **The products for sets of pairs with distinct greater indices span the algebra of Arnold.** -/
theorem arnoldMono_mem_span (l : List (IndexPair n)) : arnoldMono R l ∈
    Submodule.span R (arnoldMono R '' {l | (l.map fun p : IndexPair n => p.1.2).Nodup}) := by
  induction hw : (l.map fun p : IndexPair n => (p.1.2 : ℕ)).sum using Nat.strong_induction_on
    generalizing l with
  | _ w ih =>
  by_cases h : (l.map fun p : IndexPair n => p.1.2).Nodup
  · exact Submodule.subset_span ⟨l, h, rfl⟩
  obtain ⟨p, q, m, hm, hpq⟩ := exists_perm_cons_cons _ h
  -- the statement for two pairs with the same greater index, in one order
  have key : ∀ (a b c : Fin n) (hab : a < b) (hbc : b < c),
      l.Perm (⟨(a, c), hab.trans hbc⟩ :: ⟨(b, c), hbc⟩ :: m) → arnoldMono R l ∈
        Submodule.span R (arnoldMono R '' {l | (l.map fun p : IndexPair n => p.1.2).Nodup}) := by
    intro a b c hab hbc hp
    have hs := (hp.map fun p : IndexPair n => (p.1.2 : ℕ)).sum_eq
    simp only [List.map_cons, List.sum_cons] at hs
    have hbc' : (b : ℕ) < c := hbc
    have h1 := add_mem (ih _ (by simp only [List.map_cons, List.sum_cons]; omega)
        (⟨(a, b), hab⟩ :: ⟨(b, c), hbc⟩ :: m) rfl)
      (ih _ (by simp only [List.map_cons, List.sum_cons]; omega)
        (⟨(a, c), hab.trans hbc⟩ :: ⟨(a, b), hab⟩ :: m) rfl)
    rw [← arnoldMono_cons_cons] at h1
    rcases arnoldMono_perm R hp with h2 | h2
    · rwa [h2]
    · rw [h2]
      exact neg_mem h1
  obtain ⟨⟨a, c⟩, hac⟩ := p
  obtain ⟨⟨b, c'⟩, hbc⟩ := q
  obtain rfl : c = c' := hpq
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact key a b c hab hbc hm
  · rw [arnoldMono_eq_zero R fun h => by simpa using hm.nodup_iff.1 h]
    exact zero_mem _
  · exact key b a c hab hac (hm.trans (List.Perm.swap _ _ _))

theorem top_le_span_arnoldMono : ⊤ ≤ Submodule.span R (range fun l : {l : List (IndexPair n) //
    (l.map fun p : IndexPair n => p.1.2).Nodup ∧ l.Pairwise fun p q => p.1.2 < q.1.2} =>
      arnoldMono R l.1) := by
  classical
  have h1 : ∀ l : List (IndexPair n), (l.map fun p : IndexPair n => p.1.2).Nodup →
      arnoldMono R l ∈ Submodule.span R (range fun l : {l : List (IndexPair n) //
        (l.map fun p : IndexPair n => p.1.2).Nodup ∧ l.Pairwise fun p q => p.1.2 < q.1.2} =>
          arnoldMono R l.1) := fun l hl => by
    let r : IndexPair n → IndexPair n → Prop := fun p q => p.1.2 ≤ q.1.2
    have hp : l.Perm (l.insertionSort r) := (List.perm_insertionSort r l).symm
    have hl' := (hp.map fun p : IndexPair n => p.1.2).nodup_iff.1 hl
    have hs : (l.insertionSort r).Pairwise r := by
      have : Std.Total r := ⟨fun p q => le_total p.1.2 q.1.2⟩
      have : IsTrans (IndexPair n) r := ⟨fun p q s => le_trans⟩
      exact List.pairwise_insertionSort r l
    have hlt : (l.insertionSort r).Pairwise fun p q => p.1.2 < q.1.2 :=
      (hs.and (List.pairwise_map.1 hl')).imp fun h => lt_of_le_of_ne h.1 h.2
    have h2 : arnoldMono R (l.insertionSort r) ∈ Submodule.span R (range fun l :
        {l : List (IndexPair n) // (l.map fun p : IndexPair n => p.1.2).Nodup ∧
          l.Pairwise fun p q => p.1.2 < q.1.2} => arnoldMono R l.1) :=
      Submodule.subset_span ⟨⟨_, hl', hlt⟩, rfl⟩
    rcases arnoldMono_perm R hp with h | h
    · rwa [h]
    · rw [h]
      exact neg_mem h2
  rintro a -
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hb : b ∈ Submodule.span R (range (wedgeList R)) := by
    rw [span_range_wedgeList]
    exact Submodule.mem_top
  have h2 : (Submodule.span R (range (wedgeList R))).map
      (Ideal.Quotient.mkₐ R (arnoldIdeal R n)).toLinearMap ≤ _ :=
    (Submodule.map_span_le _ _ _).2 (by
      rintro _ ⟨l, rfl⟩
      exact Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h1 l hl) (arnoldMono_mem_span R l))
  exact h2 ⟨b, hb, rfl⟩

end Span

/-! ### The matroid of the braid arrangement -/

section Matroid

variable (K : Type*) [Field K] {n : ℕ}

/-- The linear form `x_a - x_b` for a pair `a < b`. -/
def braidForm (p : IndexPair n) : (Fin n → K) →ₗ[K] K :=
  LinearMap.proj (R := K) (φ := fun _ => K) p.1.1 - LinearMap.proj p.1.2

@[simp] theorem braidForm_apply (p : IndexPair n) (x : Fin n → K) :
    braidForm K p x = x p.1.1 - x p.1.2 := rfl

theorem ker_braidForm (p : IndexPair n) :
    LinearMap.ker (braidForm K p) = braidArrangement K (Fin n) p := by
  ext x
  exact sub_eq_zero

theorem braidForm_ne_zero (p : IndexPair n) : braidForm K p ≠ 0 := fun h => by
  have h1 := LinearMap.congr_fun h (Pi.single p.1.1 1)
  simp [p.2.ne'] at h1

omit [Field K] in
/-- A vector with given coordinates up to the index `c` satisfies a set of equations `x_a = x_b`
with distinct greater indices `b > c`, for suitable coordinates with an index greater than `c`. -/
theorem exists_vector {T : Set (IndexPair n)} {c : Fin n} (hc : ∀ p ∈ T, c < p.1.2)
    (hT : ∀ p ∈ T, ∀ q ∈ T, p.1.2 = q.1.2 → p = q) (u : Fin n → K) :
    ∃ x : Fin n → K, (∀ i ≤ c, x i = u i) ∧ ∀ p ∈ T, x p.1.1 = x p.1.2 := by
  classical
  suffices h : ∀ m : ℕ, ∃ x : Fin n → K, (∀ i ≤ c, x i = u i) ∧
      ∀ p ∈ T, (p.1.2 : ℕ) < m → x p.1.1 = x p.1.2 by
    obtain ⟨x, hx, h⟩ := h n
    exact ⟨x, hx, fun p hp => h p hp p.1.2.2⟩
  intro m
  induction m with
  | zero => exact ⟨u, fun _ _ => rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨x, hx, h⟩ := ih
    by_cases hm : ∃ p ∈ T, (p.1.2 : ℕ) = m
    · obtain ⟨p, hp, hpm⟩ := hm
      refine ⟨Function.update x p.1.2 (x p.1.1), fun i hi => ?_, fun q hq hqm => ?_⟩
      · rw [Function.update_of_ne (hi.trans_lt (hc p hp)).ne, hx i hi]
      · rcases (Nat.lt_succ_iff.1 hqm).lt_or_eq with h1 | h1
        · have h2 : q.1.2 ≠ p.1.2 := fun h => by rw [h] at h1; omega
          have h3 : q.1.1 ≠ p.1.2 := fun h => by
            have h4 : (q.1.1 : ℕ) < q.1.2 := q.2
            rw [h] at h4
            omega
          rw [Function.update_of_ne h2, Function.update_of_ne h3, h q hq h1]
        · obtain rfl := hT p hp q hq (Fin.ext (hpm.trans h1.symm))
          rw [Function.update_self, Function.update_of_ne p.2.ne]
    · exact ⟨x, hx, fun p hp hpm => h p hp (lt_of_le_of_ne (Nat.lt_succ_iff.1 hpm)
        fun h => hm ⟨p, hp, h⟩)⟩

/-- **A set of pairs with distinct greater indices contains no broken circuit** in the matroid of
the braid arrangement, if the pairs are ordered by the greater index and then by the smaller one. -/
theorem isNBC_braid {o : LinearOrder (IndexPair n)} (ho : ∀ p q : IndexPair n, o.lt p q →
      p.1.2 < q.1.2 ∨ p.1.2 = q.1.2 ∧ p.1.1 < q.1.1) {S : Set (IndexPair n)}
    (hS : ∀ p ∈ S, ∀ q ∈ S, p.1.2 = q.1.2 → p = q) :
    IsNBC (linearMatroid (k := K) (braidForm K)) S := by
  classical
  refine isNBC_iff_forall_notMem_closure.2 ⟨subset_univ _, fun y hy => ?_⟩
  rw [mem_closure_linearMatroid_iff] at hy
  -- the coordinate at `y.1.1` is one, and the other coordinates up to `y.1.2` vanish
  obtain ⟨x, hx, h⟩ := exists_vector K (T := S ∩ {p | y.1.2 < p.1.2}) (c := y.1.2)
    (fun p hp => hp.2) (fun p hp q hq => hS p hp.1 q hq.1) (Pi.single y.1.1 1)
  have h0 : ∀ f ∈ Submodule.span K (braidForm K '' (S ∩ @Ioi _ o.toPreorder y)), f x = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨p, ⟨hp, hyp⟩, rfl⟩ := hf
      rw [braidForm_apply, sub_eq_zero]
      rcases ho y p hyp with h1 | ⟨h1, h2⟩
      · exact h p ⟨hp, h1⟩
      · have h3 : p.1.1 ≤ y.1.2 := h1 ▸ p.2.le
        rw [hx _ h3, hx _ h1.symm.le, Pi.single_eq_of_ne h2.ne', Pi.single_eq_of_ne]
        exact (h2.trans p.2).ne'
    | zero => rfl
    | add f g _ _ hf hg => rw [LinearMap.add_apply, hf, hg, add_zero]
    | smul r f _ hf => rw [LinearMap.smul_apply, hf, smul_zero]
  have h1 := h0 _ hy
  rw [braidForm_apply, hx _ y.2.le, hx _ le_rfl, Pi.single_eq_same, Pi.single_eq_of_ne y.2.ne',
    sub_zero] at h1
  exact one_ne_zero h1

end Matroid

/-! ### The comparison -/

section Comparison

variable (K : Type*) [Field K] (R : Type*) [CommRing R] (n : ℕ)

/-- The homomorphism from the algebra of Arnold to the Orlik–Solomon algebra of the braid
arrangement. -/
def arnoldElementHom :
    ArnoldAlgebra R n →ₐ[R] ElementAlgebra (linearMatroid (k := K) (braidForm K (n := n))) R :=
  Ideal.Quotient.liftₐ _ (toElementAlgebra _ R) fun a ha => by
    change a ∈ RingHom.ker (toElementAlgebra _ R)
    refine (Ideal.span_le.2 ?_) ha
    rintro _ ⟨a, b, c, hab, hbc, rfl⟩
    have h := toElementAlgebra_exteriorBoundary_of_not_indep (R := R)
      (M := linearMatroid (k := K) (braidForm K (n := n)))
      (l := [⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, ⟨(a, c), hab.trans hbc⟩]) (subset_univ _) (by
        intro h
        have h1 := h.notMem_closure_sdiff_of_mem (e := ⟨(a, c), hab.trans hbc⟩) (by simp)
        refine h1 (mem_closure_linearMatroid_iff.2 ?_)
        have h2 : braidForm K ⟨(a, c), hab.trans hbc⟩ =
            braidForm K ⟨(a, b), hab⟩ + braidForm K ⟨(b, c), hbc⟩ := by
          ext x
          simp
        rw [h2]
        refine add_mem (Submodule.subset_span ⟨_, ⟨by simp, ?_⟩, rfl⟩)
          (Submodule.subset_span ⟨_, ⟨by simp, ?_⟩, rfl⟩)
        · simp [hbc.ne]
        · simp [hab.ne'])
    rw [exteriorBoundary_wedgeList_cons, exteriorBoundary_wedgeList_cons,
      exteriorBoundary_wedgeList_cons, wedgeList_nil, exteriorBoundary_one] at h
    change toElementAlgebra _ R (arnoldRelation R hab hbc) = 0
    rw [← h]
    congr 1
    have h3 := ExteriorAlgebra.ι_add_mul_swap (R := R)
      (Finsupp.single (⟨(a, c), hab.trans hbc⟩ : IndexPair n) 1)
      (Finsupp.single (⟨(a, b), hab⟩ : IndexPair n) (1 : R))
    simp only [arnoldRelation, wedgeList_cons, wedgeList_nil, mul_one, mul_zero, sub_zero, mul_sub]
    rw [eq_neg_of_add_eq_zero_left h3]
    abel

variable {n}

theorem arnoldElementHom_arnoldMono (l : List (IndexPair n)) :
    arnoldElementHom K R n (arnoldMono R l) = mono _ R l := rfl

/-- **The relations of the triangles generate all relations** of the Orlik–Solomon algebra of the
braid arrangement. -/
theorem bijective_arnoldElementHom : Function.Bijective (arnoldElementHom K R n) := by
  constructor
  · let f : IndexPair n → Fin n ×ₗ Fin n := fun p => toLex (p.1.2, p.1.1)
    have hf : Function.Injective f := fun p q h => by
      have h1 := congrArg ofLex h
      exact Subtype.ext (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1))
    let o : LinearOrder (IndexPair n) := LinearOrder.lift' f hf
    have ho : ∀ p q : IndexPair n, o.lt p q → p.1.2 < q.1.2 ∨ p.1.2 = q.1.2 ∧ p.1.1 < q.1.1 :=
      fun p q h => (Prod.Lex.toLex_lt_toLex.1 (show f p < f q from h))
    have := loopless_linearMatroid (k := K) (braidForm_ne_zero K (n := n))
    refine injective_of_span_of_linearIndependent (arnoldElementHom K R n).toLinearMap
      (top_le_span_arnoldMono R) ?_
    refine linearIndependent_mono_of_isNBC (fun l => l.2.1.of_map _) (fun l => ?_) fun l m h => ?_
    · refine isNBC_braid K ho fun p hp q hq hpq => ?_
      exact List.inj_on_of_nodup_map l.2.1 hp hq hpq
    · refine Subtype.ext (List.Perm.eq_of_pairwise (le := fun p q => p.1.2 < q.1.2) ?_ l.2.2 m.2.2
        ((List.perm_ext_iff_of_nodup (l.2.1.of_map _) (m.2.1.of_map _)).2 h))
      exact fun p q _ _ h1 h2 => (lt_asymm h1 h2).elim
  · intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨Ideal.Quotient.mk _ b, rfl⟩

variable (n) in
/-- **The algebra of Arnold is the Orlik–Solomon algebra of the braid arrangement.** -/
def arnoldElementEquiv : ArnoldAlgebra R n ≃ₐ[R]
    ElementAlgebra (linearMatroid (k := K) (braidForm K (n := n))) R :=
  AlgEquiv.ofBijective _ (bijective_arnoldElementHom K R)

end Comparison

end TopComb.OrlikSolomon
