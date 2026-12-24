module

public import TopComb.HomPlus.Filtration

/-!
# Cochains with a fixed support

Let `V` and `W` be linearly ordered, `V` finite, and let `L` be a complex of joins of simplices with
factors indexed by `V` and vertices in `W`. For a set `S ⊆ V` the graded piece of the cochains of
`L` that belongs to `S` consists of the functions on the cells with support `S`. This file treats
these functions as functions on all `η : V → Finset W` that vanish outside of the cells with support
`S`; no degree occurs in the statements.

* `JoinComplex.totalCob`: the coboundary on all functions `(V → Finset W) → M`, with the signs of
  the lexicographic orientation; `JoinComplex.totalCob_totalCob`.
* `JoinComplex.cut L S f`: the function `f` on the cells of `L` with support `S`, and `0` elsewhere;
  `JoinComplex.Supported L S`: the functions that vanish elsewhere; `JoinComplex.suppCob L S`: the
  coboundary followed by `cut L S`.
* `exists_sub_eq_zero_of_matching`, `eq_zero_of_matching`: elimination along a matching. If for each
  lower element `a` the value of `D c` at the partner `up a` is `± c a` for all `c` that vanish on
  the elements that are not lower and on the lower elements of smaller rank, then every `c` can be
  changed by an element `D g` to vanish on the partners.
* `JoinComplex.insertAt`: the function on the cells with support `S ∪ {v}` given by a function on
  the cells with support `S` and by a condition on the factor `v`; `JoinComplex.suppCob_insertAt`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2,
  pp. 356–357.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

universe u

/-! ### Elimination along a matching -/

section Matching

variable {I M : Type*} [AddCommGroup M]

/-- **Elimination along a matching**, first part: every `c` can be changed by an element `D g`,
where `g` vanishes on the elements that are not lower, to a function that vanishes on the partners
of the lower elements. -/
theorem exists_sub_eq_zero_of_matching (D : (I → M) →+ (I → M)) (Low : I → Prop) (up : I → I)
    (rk : I → ℕ) (e : I → ℤ) (he : ∀ a, e a * e a = 1)
    (h : ∀ a, Low a → ∀ c : I → M, (∀ j, (¬ Low j ∨ rk j < rk a) → c j = 0) →
      D c (up a) = e a • c a) (c : I → M) :
    ∃ g : I → M, (∀ j, ¬ Low j → g j = 0) ∧ ∀ a, Low a → (c - D g) (up a) = 0 := by
  classical
  let F : ∀ a, (∀ j, rk j < rk a → M) → M := fun a g =>
    if Low a then e a • (c (up a) - D (fun j => if hj : rk j < rk a then g j hj else 0) (up a))
    else 0
  let wf : WellFounded (InvImage (· < ·) rk) := InvImage.wf rk wellFounded_lt
  let g : I → M := wf.fix F
  have hg : ∀ a, g a = F a fun j _ => g j := fun a => wf.fix_eq F a
  have hg₀ : ∀ j, ¬ Low j → g j = 0 := fun j hj => by
    rw [hg]
    exact ite_eq_right hj
  refine ⟨g, hg₀, fun a ha => ?_⟩
  let g' : I → M := fun j => if rk j < rk a then g j else 0
  have h₁ : D (g - g') (up a) = e a • (g - g') a := h a ha _ fun j hj => by
    by_cases hr : rk j < rk a
    · simp [g', hr]
    · simp [g', hr, hg₀ j (hj.resolve_right hr)]
  have h₂ : (g - g') a = g a := by simp [g']
  have h₃ : g a = e a • (c (up a) - D g' (up a)) := by
    rw [hg]
    exact (ite_eq_left ha).trans (by simp only [g', dite_eq_ite])
  rw [h₂, h₃, smul_smul, he, one_smul, map_sub, Pi.sub_apply] at h₁
  rw [Pi.sub_apply, sub_eq_zero]
  exact (sub_left_inj.1 h₁).symm

/-- **Elimination along a matching**, second part: a function `c` that vanishes on the elements that
are not lower is zero if `D c` vanishes on the partners of the lower elements. -/
theorem eq_zero_of_matching (D : (I → M) →+ (I → M)) (Low : I → Prop) (up : I → I)
    (rk : I → ℕ) (e : I → ℤ) (he : ∀ a, e a * e a = 1)
    (h : ∀ a, Low a → ∀ c : I → M, (∀ j, (¬ Low j ∨ rk j < rk a) → c j = 0) →
      D c (up a) = e a • c a) {c : I → M} (hc : ∀ j, ¬ Low j → c j = 0)
    (hD : ∀ a, Low a → D c (up a) = 0) : c = 0 := by
  have key : ∀ n a, rk a = n → c a = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      by_cases hl : Low a
      · have := h a hl c fun j hj => hj.elim (hc j) fun hj => ih _ (ha ▸ hj) j rfl
        rw [hD a hl] at this
        rw [← one_smul ℤ (c a), ← he a, mul_smul, ← this, smul_zero]
      · exact hc a hl
  exact funext fun a => key _ a rfl

end Matching

namespace JoinComplex

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]

/-! ### The coboundary on all functions -/

variable (V W M) in
/-- The coboundary on all functions on `V → Finset W`:
`(δ f) η = ∑_v ∑_{w ∈ η v} ± f (η without w in the factor v)`. -/
def totalCob : ((V → Finset W) → M) →+ ((V → Finset W) → M) where
  toFun f η := ∑ v, ∑ w ∈ η v, joinSign η v w • f (eraseAt η v w)
  map_zero' := by
    funext η
    simp
  map_add' f g := by
    funext η
    simp only [Pi.add_apply, smul_add, sum_add_distrib]

theorem totalCob_apply (f : (V → Finset W) → M) (η : V → Finset W) :
    totalCob V W M f η = ∑ v, ∑ w ∈ η v, joinSign η v w • f (eraseAt η v w) := rfl

/-- The coboundary as a sum over the vertices of the simplex in the lexicographic order. -/
theorem totalCob_eq_sum (f : (V → Finset W) → M) (η : V → Finset W) :
    totalCob V W M f η = ∑ p ∈ lexGraph η, (-1 : ℤ) ^ #{q ∈ lexGraph η | q < p} •
      f (eraseAt η (ofLex p).1 (ofLex p).2) := by
  rw [totalCob_apply, ← sum_sigma univ η fun p : Σ _ : V, W =>
    joinSign η p.1 p.2 • f (eraseAt η p.1 p.2)]
  refine sum_bij (fun p _ => toLex (p.1, p.2)) ?_ ?_ ?_ ?_
  · exact fun p hp => mem_lexGraph.2 (mem_sigma.1 hp).2
  · rintro ⟨v, w⟩ - ⟨v', w'⟩ - h
    simpa using h
  · exact fun p hp => ⟨⟨(ofLex p).1, (ofLex p).2⟩, mem_sigma.2 ⟨mem_univ _, mem_lexGraph.1 hp⟩, rfl⟩
  · rintro ⟨v, w⟩ -
    dsimp only
    rw [joinSign, joinExponent_eq]
    rfl

/-- The square of the coboundary is zero. -/
theorem totalCob_totalCob (f : (V → Finset W) → M) :
    totalCob V W M (totalCob V W M f) = 0 := by
  funext η
  rw [totalCob_eq_sum, Pi.zero_apply]
  simp only [totalCob_eq_sum, smul_sum, smul_smul, lexGraph_eraseAt, Prod.mk.eta, toLex_ofLex]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ h
    obtain ⟨hp, hq⟩ := mem_sigma.1 h
    have hqp : q ≠ p := ne_of_mem_erase hq
    have hq' : q ∈ lexGraph η := mem_of_mem_erase hq
    dsimp only
    have he : eraseAt (eraseAt η (ofLex p).1 (ofLex p).2) (ofLex q).1 (ofLex q).2 =
        eraseAt (eraseAt η (ofLex q).1 (ofLex q).2) (ofLex p).1 (ofLex p).2 := by
      apply lexGraph_injective
      simp only [lexGraph_eraseAt, Prod.mk.eta, toLex_ofLex]
      exact erase_right_comm
    rw [he, ← add_smul]
    have key : ∀ p q : V ×ₗ W, p ∈ lexGraph η → p < q →
        #{x ∈ (lexGraph η).erase p | x < q} + 1 = #{x ∈ lexGraph η | x < q} ∧
          #{x ∈ (lexGraph η).erase q | x < p} = #{x ∈ lexGraph η | x < p} := by
      intro p q hp hpq
      constructor
      · rw [filter_erase]
        exact card_erase_add_one (mem_filter.2 ⟨hp, hpq⟩)
      · have hq : q ∉ {x ∈ lexGraph η | x < p} := fun h => lt_asymm (mem_filter.1 h).2 hpq
        rw [filter_erase, erase_eq_of_notMem hq]
    have h0 : (-1 : ℤ) ^ #{x ∈ lexGraph η | x < p} * (-1) ^ #{x ∈ (lexGraph η).erase p | x < q} +
        (-1) ^ #{x ∈ lexGraph η | x < q} * (-1) ^ #{x ∈ (lexGraph η).erase q | x < p} = 0 := by
      rcases lt_or_gt_of_ne hqp with h | h
      · obtain ⟨h₁, h₂⟩ := key q p hq' h
        rw [← h₁, h₂]
        ring
      · obtain ⟨h₁, h₂⟩ := key p q hp h
        rw [← h₁, h₂]
        ring
    rw [h0, zero_smul]
  · rintro ⟨p, q⟩ h - h'
    obtain ⟨hp, hq⟩ := mem_sigma.1 h
    exact ne_of_mem_erase hq (congrArg Sigma.fst h')
  · rintro ⟨p, q⟩ h
    obtain ⟨hp, hq⟩ := mem_sigma.1 h
    exact mem_sigma.2 ⟨mem_of_mem_erase hq, mem_erase.2 ⟨(ne_of_mem_erase hq).symm, hp⟩⟩
  · exact fun _ _ => rfl

/-! ### Functions on the cells with a fixed support -/

variable {L L' : JoinComplex V W} {S : Finset V} {f g : (V → Finset W) → M} {η : V → Finset W}

variable (L S) in
open scoped Classical in
/-- The function `f` on the cells of `L` with support `S`, extended by `0`. -/
def cut : ((V → Finset W) → M) →+ ((V → Finset W) → M) where
  toFun f η := if η ∈ L ∧ supp η = S then f η else 0
  map_zero' := by
    funext η
    simp
  map_add' f g := by
    funext η
    dsimp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]

omit [LinearOrder W] in
theorem cut_of_mem (h : η ∈ L) (hS : supp η = S) (f : (V → Finset W) → M) :
    cut L S f η = f η := ite_eq_left ⟨h, hS⟩

omit [LinearOrder W] in
theorem cut_of_not (h : ¬ (η ∈ L ∧ supp η = S)) (f : (V → Finset W) → M) :
    cut L S f η = 0 := ite_eq_right h

variable (L S) in
/-- A function is supported on the cells of `L` with support `S` if it vanishes elsewhere. -/
def Supported (f : (V → Finset W) → M) : Prop := ∀ η, ¬ (η ∈ L ∧ supp η = S) → f η = 0

omit [LinearOrder W] in
theorem supported_cut (f : (V → Finset W) → M) : Supported L S (cut L S f) :=
  fun _ h => cut_of_not h f

omit [LinearOrder V] [LinearOrder W] in
theorem Supported.add (hf : Supported L S f) (hg : Supported L S g) : Supported L S (f + g) :=
  fun η h => by rw [Pi.add_apply, hf η h, hg η h, add_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem Supported.neg (hf : Supported L S f) : Supported L S (-f) :=
  fun η h => by rw [Pi.neg_apply, hf η h, neg_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem Supported.sub (hf : Supported L S f) (hg : Supported L S g) : Supported L S (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

omit [LinearOrder V] [LinearOrder W] in
theorem supported_zero : Supported L S (0 : (V → Finset W) → M) := fun _ _ => rfl

omit [LinearOrder V] [LinearOrder W] in
theorem Supported.zsmul (hf : Supported L S f) (a : ℤ) : Supported L S (a • f) :=
  fun η h => by rw [Pi.smul_apply, hf η h, smul_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem supported_sum {ι : Type*} {s : Finset ι} {F : ι → (V → Finset W) → M}
    (h : ∀ i ∈ s, Supported L S (F i)) : Supported L S (∑ i ∈ s, F i) :=
  fun η hη => by
    rw [Finset.sum_apply]
    exact sum_eq_zero fun i hi => h i hi η hη

omit [LinearOrder W] in
theorem cut_eq_self (hf : Supported L S f) : cut L S f = f := by
  funext η
  by_cases h : η ∈ L ∧ supp η = S
  · exact cut_of_mem h.1 h.2 f
  · rw [cut_of_not h, hf η h]

omit [LinearOrder V] [LinearOrder W] in
theorem Supported.congr (h : ∀ η, supp η = S → (η ∈ L ↔ η ∈ L')) (hf : Supported L S f) :
    Supported L' S f := fun η hη => hf η fun h' => hη ⟨(h η h'.2).1 h'.1, h'.2⟩

omit [LinearOrder W] in
theorem cut_congr (h : ∀ η, supp η = S → (η ∈ L ↔ η ∈ L')) :
    (cut L S : ((V → Finset W) → M) →+ _) = cut L' S := by
  ext f η
  by_cases h' : η ∈ L ∧ supp η = S
  · rw [cut_of_mem h'.1 h'.2, cut_of_mem ((h η h'.2).1 h'.1) h'.2]
  · rw [cut_of_not h', cut_of_not fun h'' => h' ⟨(h η h''.2).2 h''.1, h''.2⟩]

variable (L S) in
/-- The coboundary on the functions on the cells of `L` with support `S`. -/
def suppCob : ((V → Finset W) → M) →+ ((V → Finset W) → M) := (cut L S).comp (totalCob V W M)

theorem supported_suppCob (f : (V → Finset W) → M) : Supported L S (suppCob L S f) :=
  supported_cut _

theorem suppCob_apply (h : η ∈ L) (hS : supp η = S) (f : (V → Finset W) → M) :
    suppCob L S f η = ∑ v, ∑ w ∈ η v, joinSign η v w • f (eraseAt η v w) := cut_of_mem h hS _

theorem suppCob_of_not (h : ¬ (η ∈ L ∧ supp η = S)) (f : (V → Finset W) → M) :
    suppCob L S f η = 0 := cut_of_not h _

theorem suppCob_congr (h : ∀ η, supp η = S → (η ∈ L ↔ η ∈ L')) :
    (suppCob L S : ((V → Finset W) → M) →+ _) = suppCob L' S := by
  rw [suppCob, suppCob, cut_congr h]

omit [LinearOrder W] in
theorem supp_eraseAt_subset [LinearOrder W] (η : V → Finset W) (v : V) (w : W) :
    supp (eraseAt η v w) ⊆ supp η := supp_mono (eraseAt_le η v w)

/-- The square of the coboundary is zero on the functions on the cells with support `S`. -/
theorem suppCob_suppCob (hf : Supported L S f) : suppCob L S (suppCob L S f) = 0 := by
  funext η
  by_cases h : η ∈ L ∧ supp η = S
  · have h₀ := congrFun (totalCob_totalCob f) η
    rw [totalCob_apply] at h₀
    rw [suppCob_apply h.1 h.2]
    refine (sum_congr rfl fun v _ => sum_congr rfl fun w _ => congrArg _ ?_).trans h₀
    have hL : eraseAt η v w ∈ L := L.lower (eraseAt_le η v w) h.1
    by_cases hS : supp (eraseAt η v w) = S
    · exact cut_of_mem hL hS _
    · rw [suppCob_of_not fun h' => hS h'.2, totalCob_apply]
      refine (sum_eq_zero fun u _ => sum_eq_zero fun x _ => ?_).symm
      rw [hf _ fun h' => hS ?_, smul_zero]
      exact subset_antisymm (h.2 ▸ supp_eraseAt_subset η v w)
        (h'.2 ▸ supp_eraseAt_subset (eraseAt η v w) u x)
  · exact suppCob_of_not h _

/-! ### Insertion of a factor -/

section InsertAt

variable {v : V}

/-- The number of vertices in the factors before `v`. -/
def sizeBefore (η : V → Finset W) (v : V) : ℕ := ∑ u with u < v, #(η u)

theorem joinSign_eq (η : V → Finset W) (v : V) (w : W) :
    joinSign η v w = (-1) ^ #{x ∈ η v | x < w} * (-1) ^ sizeBefore η v := pow_add _ _ _

/-- The function `η` with the factor `v` replaced by the empty set. -/
def clear (η : V → Finset W) (v : V) : V → Finset W := Function.update η v ∅

omit [Fintype V] [LinearOrder W] in
@[simp] theorem clear_self (η : V → Finset W) (v : V) : clear η v v = ∅ := Function.update_self ..

omit [Fintype V] [LinearOrder W] in
theorem clear_of_ne {u : V} (h : u ≠ v) : clear η v u = η u := Function.update_of_ne h ..

omit [Fintype V] [LinearOrder W] in
theorem clear_le (η : V → Finset W) (v : V) : clear η v ≤ η := by
  intro u
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [clear_of_ne h]

omit [LinearOrder W] in
theorem supp_clear (η : V → Finset W) (v : V) : supp (clear η v) = (supp η).erase v := by
  ext u
  rw [mem_supp, mem_erase, mem_supp]
  rcases eq_or_ne u v with rfl | h
  · simp
  · simp [clear_of_ne h, h]

omit [Fintype V] in
theorem clear_eraseAt {u : V} (h : u ≠ v) (w : W) :
    clear (eraseAt η u w) v = eraseAt (clear η v) u w := by
  rw [clear, clear, eraseAt, eraseAt, Function.update_comm h, Function.update_of_ne h]

omit [Fintype V] in
theorem clear_eraseAt_self (η : V → Finset W) (w : W) : clear (eraseAt η v w) v = clear η v := by
  rw [clear, clear, eraseAt, Function.update_idem]

theorem sizeBefore_eraseAt_self (η : V → Finset W) (w : W) :
    sizeBefore (eraseAt η v w) v = sizeBefore η v :=
  sum_congr rfl fun u hu => by rw [eraseAt_of_ne (mem_filter.1 hu).2.ne]

theorem sizeBefore_eraseAt {u : V} {w : W} (h : w ∈ η u) (hu : u < v) :
    sizeBefore (eraseAt η u w) v + 1 = sizeBefore η v := by
  have hm : u ∈ ({x | x < v} : Finset V) := by simpa using hu
  rw [sizeBefore, sizeBefore, ← add_sum_erase _ _ hm, ← add_sum_erase _ (fun x => #(η x)) hm,
    sum_congr rfl fun x hx => by rw [eraseAt_of_ne (ne_of_mem_erase hx)], eraseAt_self,
    add_right_comm, card_erase_add_one h]

theorem sizeBefore_eraseAt_of_gt {u : V} (w : W) (hu : v < u) :
    sizeBefore (eraseAt η u w) v = sizeBefore η v :=
  sum_congr rfl fun x hx => by rw [eraseAt_of_ne ((mem_filter.1 hx).2.trans hu).ne]

omit [LinearOrder W] in
theorem sizeBefore_clear_of_lt {u : V} (hu : u < v) :
    sizeBefore (clear η v) u = sizeBefore η u :=
  sum_congr rfl fun x hx => by rw [clear_of_ne ((mem_filter.1 hx).2.trans hu).ne]

omit [LinearOrder W] in
theorem sizeBefore_clear_of_gt {u : V} (hu : v < u) :
    sizeBefore (clear η v) u + #(η v) = sizeBefore η u := by
  have hm : v ∈ ({x | x < u} : Finset V) := by simpa using hu
  rw [sizeBefore, sizeBefore, ← add_sum_erase _ _ hm, ← add_sum_erase _ (fun x => #(η x)) hm,
    sum_congr rfl fun x hx => by rw [clear_of_ne (ne_of_mem_erase hx)], clear_self, card_empty,
    zero_add, add_comm]

open scoped Classical in
/-- The formula for `insertAt`, without the restriction to the cells of a complex. -/
def insertFun (v : V) (P : Finset W → Prop) (e : ℕ) (z : (V → Finset W) → M) :
    (V → Finset W) → M :=
  fun η => if P (η v) then (-1 : ℤ) ^ (e * sizeBefore η v) • z (clear η v) else 0

variable (L S v) in
/-- The function on the cells `η` of `L` with support `S`, `v ∈ S`, such that `η v` satisfies `P`,
given by the value of `z` on `η` without the factor `v` and the sign `(-1)^{e k}`, where `k` is the
number of vertices before the factor `v`. -/
def insertAt (P : Finset W → Prop) (e : ℕ) : ((V → Finset W) → M) →+ ((V → Finset W) → M) where
  toFun z := cut L S (insertFun v P e z)
  map_zero' := by
    refine (congrArg _ (funext fun η => ?_)).trans (map_zero (cut L S))
    simp [insertFun]
  map_add' z z' := by
    refine Eq.trans (congrArg _ (funext fun η => ?_)) (map_add (cut L S) _ _)
    dsimp only [Pi.add_apply, insertFun]
    split_ifs
    · rw [smul_add]
    · rw [add_zero]

omit [LinearOrder W] in
theorem supported_insertAt (P : Finset W → Prop) (e : ℕ) (z : (V → Finset W) → M) :
    Supported L S (insertAt L S v P e z) := supported_cut _

omit [LinearOrder W] in
theorem insertAt_apply {P : Finset W → Prop} {e : ℕ} (z : (V → Finset W) → M) (h : η ∈ L)
    (hS : supp η = S) (hP : P (η v)) :
    insertAt L S v P e z η = (-1 : ℤ) ^ (e * sizeBefore η v) • z (clear η v) :=
  (cut_of_mem h hS (insertFun v P e z)).trans (ite_eq_left hP)

omit [LinearOrder W] in
theorem insertAt_of_not {P : Finset W → Prop} {e : ℕ} (z : (V → Finset W) → M)
    (hP : ¬ P (η v)) : insertAt L S v P e z η = 0 := by
  by_cases h : η ∈ L ∧ supp η = S
  · exact (cut_of_mem h.1 h.2 (insertFun v P e z)).trans (ite_eq_right hP)
  · exact cut_of_not h (insertFun v P e z)

/-- **The coboundary of a function given by insertion of a factor.** The condition `P` holds only
for sets whose number of elements has the parity of `e`, and the sum of the terms of the factor `v`
is zero. -/
theorem suppCob_insertAt {P : Finset W → Prop} {e : ℕ} [DecidablePred P] (hP₀ : ¬ P ∅)
    (hP : ∀ B, P B → (-1 : ℤ) ^ #B = (-1) ^ e) (hv : v ∈ S)
    (hL : ∀ η ∈ L, supp η = S → clear η v ∈ L')
    (hT : ∀ η ∈ L, supp η = S → ∑ w ∈ η v, (-1 : ℤ) ^ #{x ∈ η v | x < w} *
      (if P ((η v).erase w) then 1 else 0) = 0)
    {z : (V → Finset W) → M} (hz : Supported L' (S.erase v) z) :
    suppCob L S (insertAt L S v P e z) =
      (-1 : ℤ) ^ e • insertAt L S v P e (suppCob L' (S.erase v) z) := by
  funext η
  rw [Pi.smul_apply]
  by_cases h : η ∈ L ∧ supp η = S
  swap
  · rw [suppCob_of_not h, supported_insertAt P e _ η h, smul_zero]
  rw [suppCob_apply h.1 h.2, ← add_sum_erase _ _ (mem_univ v)]
  have hE : ∀ u w, eraseAt η u w ∈ L := fun u w => L.lower (eraseAt_le η u w) h.1
  have h₁ : ∑ w ∈ η v, joinSign η v w • insertAt L S v P e z (eraseAt η v w) = 0 := by
    have : ∀ w ∈ η v, joinSign η v w • insertAt L S v P e z (eraseAt η v w) =
        ((-1 : ℤ) ^ #{x ∈ η v | x < w} * (if P ((η v).erase w) then 1 else 0)) •
          ((-1 : ℤ) ^ sizeBefore η v * (-1) ^ (e * sizeBefore η v)) • z (clear η v) := by
      intro w hw
      by_cases hPw : P ((η v).erase w)
      · have hs : supp (eraseAt η v w) = S := by
          rw [← h.2]
          refine subset_antisymm (supp_eraseAt_subset _ _ _) fun u hu => ?_
          rcases eq_or_ne u v with rfl | hne
          · rw [mem_supp, eraseAt_self, nonempty_iff_ne_empty]
            exact fun h => hP₀ (h ▸ hPw)
          · rwa [mem_supp, eraseAt_of_ne hne, ← mem_supp]
        rw [insertAt_apply z (hE v w) hs (by rwa [eraseAt_self]), clear_eraseAt_self,
          sizeBefore_eraseAt_self, ite_eq_left hPw, joinSign_eq, smul_smul, smul_smul]
        congr 1
        ring
      · rw [insertAt_of_not z (by rwa [eraseAt_self]), ite_eq_right hPw, smul_zero, mul_zero,
          zero_smul]
    rw [sum_congr rfl this, ← sum_smul, hT η h.1 h.2, zero_smul]
  rw [h₁, zero_add]
  have hc := hL η h.1 h.2
  have hcs : supp (clear η v) = S.erase v := by rw [supp_clear, h.2]
  by_cases hPv : P (η v)
  swap
  · rw [insertAt_of_not _ hPv, smul_zero]
    refine sum_eq_zero fun u hu => sum_eq_zero fun w _ => ?_
    rw [insertAt_of_not, smul_zero]
    rwa [eraseAt_of_ne (ne_of_mem_erase hu).symm]
  rw [insertAt_apply _ h.1 h.2 hPv, suppCob_apply hc hcs, ← add_sum_erase _ _ (mem_univ v),
    clear_self, sum_empty, zero_add, smul_sum, smul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hne : u ≠ v := ne_of_mem_erase hu
  rw [clear_of_ne hne, smul_sum, smul_sum]
  refine sum_congr rfl fun w hw => ?_
  have h₂ : insertAt L S v P e z (eraseAt η u w) =
      (-1 : ℤ) ^ (e * sizeBefore (eraseAt η u w) v) • z (eraseAt (clear η v) u w) := by
    have hPu : P (eraseAt η u w v) := by rwa [eraseAt_of_ne hne.symm]
    by_cases hs : supp (eraseAt η u w) = S
    · rw [insertAt_apply z (hE u w) hs hPu, clear_eraseAt hne]
    · rw [supported_insertAt P e z _ fun h' => hs h'.2, hz, smul_zero]
      rintro ⟨-, h'⟩
      refine hs ?_
      rw [← clear_eraseAt hne, supp_clear] at h'
      have hvs : v ∈ supp (eraseAt η u w) := by
        rw [mem_supp, eraseAt_of_ne hne.symm, ← mem_supp, h.2]
        exact hv
      rw [← insert_erase hvs, h', insert_erase hv]
  rw [h₂, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [joinSign_eq, joinSign_eq, clear_of_ne hne]
  have he : ((-1 : ℤ) ^ e) * (-1) ^ e = 1 := by rw [← mul_pow]; simp
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [sizeBefore_clear_of_lt hlt, ← sizeBefore_eraseAt hw hlt, mul_add, mul_one, pow_add]
    linear_combination (-1 : ℤ) ^ #{x ∈ η u | x < w} * (-1) ^ sizeBefore η u *
      (-1) ^ (e * sizeBefore (eraseAt η u w) v) * (-he)
  · rw [sizeBefore_eraseAt_of_gt w hlt, ← sizeBefore_clear_of_gt hlt, pow_add, hP _ hPv]
    ring

end InsertAt

end JoinComplex

end TopComb
