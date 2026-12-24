module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.SpectralSequence.Pivot

/-!
# The Möbius function and pivot functions

Let `K` be a finite acyclic category with an initial object `s` and a terminal object `t`, and let
`w` be a pivot function on `K` with `w s = w t = 0`. The chains of arrows from `s` to `t` are
divided according to their pivot `a`: a chain with the pivot `a` consists of a chain from `s` to `a`
and a chain from `a` to `t` in the full subcategory `S_a ∪ {a}` of `a` and the objects of smaller
weight. This gives a formula for the value of the Möbius function of `K` at the arrow `s ⟶ t`.

* `TopComb.AcyclicCat.homInduction`: induction over the arrows of a finite acyclic category.
* `TopComb.AcyclicCat.altChainSum_fullSubcategory`: alternating sums over the chains of a full
  subcategory.
* `TopComb.AcyclicCat.moebius_eq_altChainSum`: the Möbius function at the only arrow `x ⟶ y` as an
  alternating sum over chains.
* `TopComb.PivotFunction.moebius_eq_add_sum`: the formula
  `μ_K(s ⟶ t) = μ_{K ∖ J}(s ⟶ t) + ∑ μ_{S_a ∪ {a}}(s ⟶ a) · μ_{S_a ∪ {a}}(a ⟶ t)`, with the sum over
  the set `J` of the objects of positive weight.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.4.1.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace TopComb

namespace AcyclicCat

variable {C : Type u} [Category.{v} C] [IsAcyclicCat C]

/-- **Induction over the arrows** of a finite acyclic category: a statement holds for all objects if
it holds for an object `x` as soon as it holds for all `y ≠ x` with an arrow `x ⟶ y`. -/
theorem homInduction [Finite C] {p : C → Prop} (h : ∀ x, (∀ y, (x ⟶ y) → x ≠ y → p y) → p x)
    (x : C) : p x := by
  let r (y x : C) : Prop := Nonempty (x ⟶ y) ∧ x ≠ y
  have : IsTrans C r := ⟨fun _ _ _ ⟨⟨f⟩, hf⟩ ⟨⟨g⟩, _⟩ ↦
    ⟨⟨g ≫ f⟩, fun e ↦ hf (IsAcyclicCat.obj_eq f (eqToHom e.symm ≫ g))⟩⟩
  have : Std.Irrefl r := ⟨fun _ h ↦ h.2 rfl⟩
  exact (Finite.wellFounded_of_trans_of_irrefl r).induction x fun x hx ↦
    h x fun y f hy ↦ hx y ⟨⟨f⟩, hy⟩

variable [Finite C] [∀ x y : C, Finite (x ⟶ y)]

omit [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
theorem numArrows_eq_zero {x y : C} (h : (x ⟶ y) → x = y) : numArrows x y = 0 := by
  have : IsEmpty {_f : x ⟶ y // x ≠ y} := ⟨fun f ↦ f.2 (h f.1)⟩
  rw [numArrows, Nat.card_of_isEmpty, Nat.cast_zero]

/-- The alternating sum over the chains that start at `x` depends only on the data of the objects
`y` with an arrow `x ⟶ y`. -/
theorem altChainSum_congr {a a' w w' : C → ℤ} {x : C} (h : ∀ y, (x ⟶ y) → a y = a' y ∧ w y = w' y) :
    altChainSum a w x = altChainSum a' w' x := by
  have := Fintype.ofFinite C
  induction x using homInduction with | h x ih
  rw [altChainSum_eq, altChainSum_eq, (h x (𝟙 x)).1, (h x (𝟙 x)).2]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∃ _ : x ⟶ y, x ≠ y
  · obtain ⟨f, hy⟩ := hy
    rw [ih y f hy fun z g ↦ h z (f ≫ g)]
  · rw [numArrows_eq_zero fun f ↦ by_contra fun e ↦ hy ⟨f, e⟩, zero_mul, zero_mul]

theorem altChainSum_ite_of_not {p : C → Prop} [DecidablePred p] {w : C → ℤ} {x : C} (h : ¬ p x) :
    altChainSum (fun y ↦ if p y then 1 else 0) w x = 0 := by
  have := Fintype.ofFinite C
  rw [altChainSum_eq, ite_eq_right h, zero_mul]

/-- The alternating sum over the chains from `x` vanishes if the weights of all objects `y` with an
arrow `x ⟶ y` vanish. -/
theorem altChainSum_eq_zero {a w : C → ℤ} {x : C} (h : ∀ y, (x ⟶ y) → w y = 0) :
    altChainSum a w x = 0 := by
  have := Fintype.ofFinite C
  induction x using homInduction with | h x ih
  rw [altChainSum_eq, h x (𝟙 x), Finset.sum_eq_zero, sub_zero, mul_zero]
  intro y _
  by_cases hy : ∃ _ : x ⟶ y, x ≠ y
  · obtain ⟨f, hy⟩ := hy
    rw [ih y f hy fun z g ↦ h z (f ≫ g), mul_zero]
  · rw [numArrows_eq_zero fun f ↦ by_contra fun e ↦ hy ⟨f, e⟩, zero_mul]

instance finite_fullSubcategory (p : ObjectProperty C) : Finite p.FullSubcategory :=
  Finite.of_injective (fun a ↦ a.obj) fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h

omit [IsAcyclicCat C] [Finite C] in
instance finite_fullSubcategory_hom (p : ObjectProperty C) (x y : p.FullSubcategory) :
    Finite (x ⟶ y) :=
  Finite.of_injective (fun f ↦ f.hom) fun _ _ h ↦ ObjectProperty.hom_ext _ h

open Classical in
/-- **Chains of a full subcategory**: the alternating sum over the chains of a full subcategory is
the alternating sum over the chains of the category, with the factor `0` for the objects outside the
subcategory. -/
theorem altChainSum_fullSubcategory (p : ObjectProperty C) (w : C → ℤ) (x : p.FullSubcategory) :
    altChainSum (fun _ ↦ 1) (fun y : p.FullSubcategory ↦ w y.obj) x =
      altChainSum (fun y ↦ if p y then 1 else 0) w x.obj := by
  have := Fintype.ofFinite C
  have := Fintype.ofFinite p.FullSubcategory
  induction x using homInduction with | h x ih
  rw [altChainSum_eq, altChainSum_eq, ite_eq_left x.property]
  congr 2
  let e : p.FullSubcategory ≃ {y : C // p y} :=
    ⟨fun y ↦ ⟨y.obj, y.property⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Finset.sum_filter_of_ne (p := p)]
  · refine (Fintype.sum_equiv e _ (fun y ↦ numArrows x.obj y.1 *
      altChainSum (fun y ↦ if p y then 1 else 0) w y.1) fun y ↦ ?_).trans
        (Finset.sum_subtype (Finset.univ.filter p)
          (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
          fun y ↦ numArrows x.obj y * altChainSum (fun y ↦ if p y then 1 else 0) w y).symm
    have hn : numArrows x y = numArrows x.obj y.obj := congrArg Nat.cast (Nat.card_congr
      { toFun := fun f ↦ ⟨f.1.hom, fun h ↦ f.2 (ObjectProperty.FullSubcategory.ext h)⟩
        invFun := fun f ↦ ⟨ObjectProperty.homMk f.1, fun h ↦ f.2 (congrArg (fun z ↦ z.obj) h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    by_cases hy : ∃ _ : x ⟶ y, x ≠ y
    · obtain ⟨f, hy⟩ := hy
      rw [ih y f hy, hn]
      rfl
    · have h₀ := numArrows_eq_zero fun f ↦ by_contra fun e ↦ hy ⟨f, e⟩
      have h₁ : numArrows x.obj (e y).1 = 0 := hn.symm.trans h₀
      rw [h₀, h₁, zero_mul, zero_mul]
  · intro y _ hy
    by_contra h
    exact hy (by rw [altChainSum_ite_of_not h, mul_zero])

open Classical in
/-- **The Möbius function at the only arrow `x ⟶ y`** is the alternating sum over the chains from
`x` to `y`. -/
theorem moebius_eq_altChainSum {x y : C} (m : x ⟶ y) (hm : ∀ m' : x ⟶ y, m' = m) :
    moebius ℤ C m = altChainSum (fun _ ↦ 1) (fun z ↦ if z = y then 1 else 0) x := by
  have h := finsum_moebius_mul (fun z ↦ if z = y then 1 else 0) x
  rw [finsum_eq_single _ (Under.mk m)] at h
  · rw [altChainSum_eq_finsum]
    simpa using h
  · intro u hu
    rw [ite_eq_right, mul_zero]
    obtain ⟨⟨⟨⟩⟩, z, f⟩ := u
    rintro rfl
    exact hu (congrArg _ (hm f))

end AcyclicCat

namespace PivotFunction

open AcyclicCat

variable {K : Type u} [Category.{v} K] [IsAcyclicCat K] [Finite K] [∀ x y : K, Finite (x ⟶ y)]
  (w : PivotFunction K)

open Classical in
/-- Chains with greatest weight `i ≥ 1` are divided by their pivot. -/
theorem altChainSum_weight_le [Fintype K] {i : ℕ} (hi : i ≠ 0) (g : K → ℤ) (x : K) :
    altChainSum (fun y ↦ if w.weight y ≤ i then 1 else 0) g x =
      altChainSum (fun y ↦ if w.weight y < i then 1 else 0) g x +
        ∑ a with w.weight a = i,
          altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0)
            (fun z ↦ if z = a then 1 else 0) x *
          altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0) g a := by
  induction x using homInduction with | h x ih
  rcases lt_trichotomy (w.weight x) i with hx | hx | hx
  · rw [altChainSum_eq, altChainSum_eq (fun y ↦ if w.weight y < i then 1 else 0),
      ite_eq_left hx.le, ite_eq_left hx, one_mul, one_mul]
    have h₁ : ∑ y, numArrows x y * altChainSum (fun y ↦ if w.weight y ≤ i then 1 else 0) g y =
        ∑ y, numArrows x y * (altChainSum (fun y ↦ if w.weight y < i then 1 else 0) g y +
          ∑ a with w.weight a = i,
            altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0)
              (fun z ↦ if z = a then 1 else 0) y *
            altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0) g a) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : ∃ _ : x ⟶ y, x ≠ y
      · obtain ⟨f, hy⟩ := hy
        rw [ih y f hy]
      · rw [numArrows_eq_zero fun f ↦ by_contra fun e ↦ hy ⟨f, e⟩, zero_mul, zero_mul]
    have h₂ (a : K) (ha : w.weight a = i) :
        altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0)
          (fun z ↦ if z = a then 1 else 0) x = - ∑ y, numArrows x y *
            altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0)
              (fun z ↦ if z = a then 1 else 0) y := by
      rw [altChainSum_eq, ite_eq_left (Or.inr (ha ▸ hx)), one_mul,
        ite_eq_right (show x ≠ a by rintro rfl; exact hx.ne ha), zero_sub]
    have h₃ := Finset.sum_congr (s₁ := Finset.univ.filter fun a ↦ w.weight a = i) rfl fun a ha ↦
      congrArg (· * altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0) g a)
        (h₂ a (Finset.mem_filter.1 ha).2)
    refine Eq.trans ?_ (congrArg _ h₃).symm
    rw [h₁]
    simp only [mul_add, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    ring
  · rw [altChainSum_ite_of_not (p := fun y ↦ w.weight y < i) hx.not_lt, zero_add,
      Finset.sum_eq_single x]
    · rw [altChainSum_eq _ (fun z ↦ if z = x then 1 else 0), ite_eq_left (Or.inl rfl),
        ite_eq_left rfl, one_mul, Finset.sum_eq_zero, sub_zero, one_mul]
      · refine altChainSum_congr fun y f ↦ ⟨if_congr ?_ rfl rfl, rfl⟩
        rw [hx, le_iff_eq_or_lt]
        refine or_congr_left ⟨fun h ↦ ?_, fun h ↦ h ▸ hx⟩
        exact (w.eq_of_hom f (hx.trans h.symm) (hx ▸ hi)).symm
      · intro y _
        by_cases hy : ∃ _ : x ⟶ y, x ≠ y
        · obtain ⟨f, hy⟩ := hy
          rw [altChainSum_eq_zero, mul_zero]
          refine fun z g ↦ ite_eq_right ?_
          rintro rfl
          exact hy (IsAcyclicCat.obj_eq f g)
        · rw [numArrows_eq_zero fun f ↦ by_contra fun e ↦ hy ⟨f, e⟩, zero_mul]
    · intro a ha hax
      rw [altChainSum_ite_of_not, zero_mul]
      rw [(Finset.mem_filter.1 ha).2, hx]
      exact fun h ↦ h.elim hax.symm (lt_irrefl i)
    · exact fun h ↦ (h (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)).elim
  · rw [altChainSum_ite_of_not (p := fun y ↦ w.weight y ≤ i) hx.not_ge,
      altChainSum_ite_of_not (p := fun y ↦ w.weight y < i) hx.not_gt, zero_add, Finset.sum_eq_zero]
    intro a ha
    rw [altChainSum_ite_of_not, zero_mul]
    rw [(Finset.mem_filter.1 ha).2]
    rintro (rfl | h)
    · exact hx.ne' (Finset.mem_filter.1 ha).2
    · exact hx.not_gt h

open Classical in
/-- Chains are divided by their pivot. -/
theorem altChainSum_eq_add_sum [Fintype K] (g : K → ℤ) (x : K) :
    altChainSum (fun _ ↦ 1) g x =
      altChainSum (fun y ↦ if w.weight y = 0 then 1 else 0) g x +
        ∑ a with w.weight a ≠ 0,
          altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0)
            (fun z ↦ if z = a then 1 else 0) x *
          altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0) g a := by
  have key (i : ℕ) : altChainSum (fun y ↦ if w.weight y ≤ i then 1 else 0) g x =
      altChainSum (fun y ↦ if w.weight y = 0 then 1 else 0) g x +
        ∑ a with w.weight a ≠ 0 ∧ w.weight a ≤ i,
          altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0)
            (fun z ↦ if z = a then 1 else 0) x *
          altChainSum (fun y ↦ if y = a ∨ w.weight y < w.weight a then 1 else 0) g a := by
    induction i with
    | zero =>
      rw [Finset.filter_false_of_mem (by lia), Finset.sum_empty, add_zero]
      simp only [Nat.le_zero]
    | succ i ih =>
      rw [w.altChainSum_weight_le i.succ_ne_zero]
      simp only [Nat.lt_succ_iff]
      rw [ih, add_assoc, ← Finset.sum_union]
      · congr 2
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        lia
      · refine Finset.disjoint_filter.2 fun a _ ha ↦ ?_
        lia
  obtain ⟨t, ht⟩ := (Set.finite_range w.weight).bddAbove
  have ht' (a : K) : w.weight a ≤ t := ht ⟨a, rfl⟩
  have h := key t
  simp only [ht', and_true, ite_true] at h
  exact h

/-- **The Möbius function and pivots.** Let `K` be a finite acyclic category with an initial object
`s` and a terminal object `t` of weight `0`. The value of the Möbius function of `K` at `s ⟶ t` is
its value for `K ∖ J` plus the sum of the products `μ(s ⟶ a) · μ(a ⟶ t)` in the categories
`S_a ∪ {a}`, over the set `J` of the objects `a` of positive weight. -/
theorem moebius_eq_add_sum [Fintype w.support] {s t : K} (hs : Limits.IsInitial s)
    (ht : Limits.IsTerminal t) (hs₀ : w.weight s = 0) (ht₀ : w.weight t = 0) :
    moebius ℤ K (ht.from s) =
      moebius ℤ (Deletion K w.support) (ObjectProperty.homMk (ht.from s) :
        (⟨s, not_not.2 hs₀⟩ : Deletion K w.support) ⟶ ⟨t, not_not.2 ht₀⟩) +
      ∑ a : w.support,
        moebius ℤ (w.Stage a.1) (ObjectProperty.homMk (hs.to a.1) :
          (⟨s, Or.inr (hs₀ ▸ Nat.pos_of_ne_zero a.2)⟩ : w.Stage a.1) ⟶ w.apex a.1) *
        moebius ℤ (w.Stage a.1) (ObjectProperty.homMk (ht.from a.1) :
          w.apex a.1 ⟶ (⟨t, Or.inr (ht₀ ▸ Nat.pos_of_ne_zero a.2)⟩ : w.Stage a.1)) := by
  classical
  have := Fintype.ofFinite K
  have hsub (p : ObjectProperty K) {x y : p.FullSubcategory} (m : x ⟶ y)
      (hm : ∀ m' : x ⟶ y, m' = m) : moebius ℤ p.FullSubcategory m =
        altChainSum (fun y ↦ if p y then 1 else 0) (fun z ↦ if z = y.obj then 1 else 0) x.obj := by
    rw [moebius_eq_altChainSum m hm, ← altChainSum_fullSubcategory]
    congr 1
    funext z
    exact if_congr ⟨fun h ↦ congrArg (fun a ↦ a.obj) h, ObjectProperty.FullSubcategory.ext⟩ rfl rfl
  rw [moebius_eq_altChainSum _ fun _ ↦ ht.hom_ext _ _, w.altChainSum_eq_add_sum,
    hsub _ _ fun _ ↦ ObjectProperty.hom_ext _ (ht.hom_ext _ _)]
  congr 1
  · congr 1
    funext y
    by_cases hy : w.weight y = 0
    · exact (ite_eq_left hy).trans (ite_eq_left (not_not.2 hy)).symm
    · exact (ite_eq_right hy).trans (ite_eq_right (not_not.2 hy)).symm
  · refine (Finset.sum_subtype (F := inferInstanceAs (Fintype w.support)) _ (fun a ↦
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ a))) _).trans ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsub _ _ fun _ ↦ ObjectProperty.hom_ext _ (hs.hom_ext _ _),
      hsub _ _ fun _ ↦ ObjectProperty.hom_ext _ (ht.hom_ext _ _)]
    congr!

end PivotFunction

end TopComb
