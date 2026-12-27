module

public import TopComb.PosetHomology.MultilinearLie

/-!
# Products of classes along words

Let `A` be a ring with elements `α i j` for the pairs of elements of a set `ι`, a partition `π` of
`ι` and a sign `ε`, such that

* `α i j * α k l = ε • (α k l * α i j)` and `α j i = -(ε • α i j)`,
* `α x a * α x b = α x a * α a b + ε • (α x b * α b a)` for distinct elements `x`, `a`, `b` in one
  block of `π` (the relation of V. I. Arnold).

The classes of pairs in the cohomology of the configuration space of `ℝ^d` satisfy these relations
with `ε = (-1)^(d-1)`. This module treats the products `α w₀ w₁ * α w₁ w₂ * ⋯` along the words `w`.

## Main definitions and results

* `IsArnoldSystem ε π α`: the relations.
* `pathProd α x l`: the product along the word `x, l₀, l₁, …`.
* `pathProd_mul_pathProd`: the product of two paths that begin at the same element is a sum over the
  shuffles of the two words.
* `wordProd_reverse_append`: the product along a word that contains `x`, as a combination of the
  products along words that begin with `x`.
* `wordCoeff_leftBracket_eq`: the same coefficients occur in the expansion of an iterated bracket in
  the free associative algebra.

## References

* V. I. Arnold, *The cohomology ring of the colored braid group*, Mat. Zametki 5 (1969), 227–231.
* C. Reutenauer, *Free Lie algebras*, Oxford University Press, 1993.
-/

@[expose] public section

noncomputable section

namespace TopComb.PartitionRep

variable {ι A : Type*} [Ring A]

/-- The relations of the classes of pairs in the cohomology of a configuration space, with a sign
`ε`, for the pairs in the blocks of a partition `π`. -/
structure IsArnoldSystem (ε : ℤˣ) (π : Setoid ι) (α : ι → ι → A) : Prop where
  comm : ∀ i j k l, α i j * α k l = ε • (α k l * α i j)
  symm : ∀ i j, α j i = -(ε • α i j)
  arnold : ∀ {x a b}, π x a → π x b → x ≠ a → x ≠ b → a ≠ b →
    α x a * α x b = α x a * α a b + ε • (α x b * α b a)

/-- The product `α x l₀ * α l₀ l₁ * ⋯` along the word `x, l₀, l₁, …`. -/
def pathProd (α : ι → ι → A) : ι → List ι → A
  | _, [] => 1
  | x, a :: l => α x a * pathProd α a l

/-- The product `α l₀ l₁ * α l₁ l₂ * ⋯` along a word. -/
def wordProd (α : ι → ι → A) : List ι → A
  | [] => 1
  | x :: l => pathProd α x l

section Signs

variable (ε : ℤˣ) (k : ι → ℕ)

/-- The product of the signs `ε` over the inversions of a word, for the order that is given by the
function `k`. -/
def ordSign : List ι → ℤˣ
  | [] => 1
  | a :: l => ε ^ (l.countP fun b => k b < k a) * ordSign l

variable {ε k}

theorem ordSign_append_cons (p : List ι) {l : List ι} {b : ι} (q : List ι)
    (h : ∀ a ∈ l, k a ≠ k b) :
    ordSign ε k (p ++ (l ++ b :: q)) = ε ^ l.length * ordSign ε k (p ++ b :: (l ++ q)) := by
  induction p with
  | nil =>
    simp only [List.nil_append]
    induction l with
    | nil => simp
    | cons a l ih =>
      have ih := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      have hab := h a List.mem_cons_self
      simp only [List.cons_append, ordSign, List.countP_append, List.countP_cons,
        List.length_cons, ih]
      rcases lt_or_gt_of_ne hab with h' | h'
      · simp only [h', h'.not_gt, decide_true, decide_false, ite_true, Bool.false_eq_true,
          ite_false, pow_add, pow_one, add_zero]
        have h₂ (a b c d e f : ℤˣ) : a * (b * (c * (d * (e * f)))) =
            c * (ε * (d * (e * (ε * (a * (b * f)))))) := by
          rw [show c * (ε * (d * (e * (ε * (a * (b * f)))))) =
            ε * ε * (a * (b * (c * (d * (e * f))))) by ac_rfl, Int.units_mul_self, one_mul]
        simpa only [mul_assoc] using h₂ _ _ _ _ _ _
      · simp only [h', h'.not_gt, decide_true, decide_false, ite_true, Bool.false_eq_true,
          ite_false, pow_add, pow_one, add_zero]
        have h₂ (a b c d e f : ℤˣ) : a * (b * (ε * (c * (d * (e * f))))) =
            c * (ε * (d * (e * (a * (b * f))))) := by ac_rfl
        simpa only [mul_assoc] using h₂ _ _ _ _ _ _
  | cons c p ih =>
    simp only [List.cons_append, ordSign, ih]
    rw [mul_left_comm]
    congr 3
    refine List.Perm.countP_eq _ (List.Perm.append_left p ?_)
    exact List.perm_middle

end Signs

/-! ### Products of paths -/

section Paths

variable {ε : ℤˣ} {π : Setoid ι} {α : ι → ι → A}

namespace IsArnoldSystem

theorem mul_pathProd (h : IsArnoldSystem ε π α) (i j : ι) (l : List ι) : ∀ x : ι,
    pathProd α x l * α i j = ε ^ l.length • (α i j * pathProd α x l) := by
  induction l with
  | nil => intro x; simp [pathProd]
  | cons a l ih =>
    intro x
    rw [pathProd, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h.comm x a, smul_mul_assoc, smul_smul,
      List.length_cons, pow_succ, mul_assoc]

/-- Two paths that begin at `x` with the elements `a` and `b`. -/
theorem pathProd_cons_mul_pathProd_cons (h : IsArnoldSystem ε π α) {x a b : ι} (l l' : List ι)
    (ha : π x a) (hb : π x b) (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    pathProd α x (a :: l) * pathProd α x (b :: l') =
      α x a * (pathProd α a l * pathProd α a (b :: l')) +
        ε ^ (l.length + 1) • (α x b * (pathProd α b (a :: l) * pathProd α b l')) := by
  have h₁ : pathProd α x (a :: l) * pathProd α x (b :: l') =
      ε ^ l.length • (α x a * α x b * (pathProd α a l * pathProd α b l')) := by
    simp only [pathProd]
    rw [mul_assoc, ← mul_assoc (pathProd α a l), h.mul_pathProd, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  have h₂ : pathProd α a l * pathProd α a (b :: l') =
      ε ^ l.length • (α a b * (pathProd α a l * pathProd α b l')) := by
    simp only [pathProd]
    rw [← mul_assoc, h.mul_pathProd, smul_mul_assoc, mul_assoc]
  rw [h₁, h₂, h.arnold ha hb hxa hxb hab, add_mul, smul_add, mul_smul_comm, smul_mul_assoc,
    smul_smul, ← pow_succ]
  simp only [pathProd, mul_assoc]

end IsArnoldSystem

/-- The shuffles of two words. -/
def shuffles : List ι → List ι → List (List ι)
  | [], l' => [l']
  | a :: l, [] => [a :: l]
  | a :: l, b :: l' =>
    (shuffles l (b :: l')).map (a :: ·) ++ (shuffles (a :: l) l').map (b :: ·)

theorem shuffles_nil_right (l : List ι) : shuffles l [] = [l] := by cases l <;> simp [shuffles]

theorem perm_of_mem_shuffles {l l' : List ι} : ∀ {w}, w ∈ shuffles l l' → w.Perm (l ++ l') := by
  induction l, l' using shuffles.induct with
  | case1 l' => intro w hw; simp_all [shuffles]
  | case2 a l => intro w hw; simp_all [shuffles]
  | case3 a l b l' ih₁ ih₂ =>
    intro w hw
    simp only [shuffles, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact (ih₁ hw).cons a
    · exact ((ih₂ hw).cons b).trans List.perm_middle.symm

/-- **The product of two paths that begin at the same element** is the sum of the paths along the
shuffles, with signs. -/
theorem IsArnoldSystem.pathProd_mul_pathProd (h : IsArnoldSystem ε π α) {k : ι → ℕ}
    (hk : Function.Injective k) (l l' : List ι) : ∀ (p : List ι) (x : ι), (x :: (l ++ l')).Nodup →
    (∀ y ∈ l ++ l', π x y) →
    ordSign ε k (p ++ x :: (l ++ l')) • (pathProd α x l * pathProd α x l') =
      ((shuffles l l').map fun w => ordSign ε k (p ++ x :: w) • pathProd α x w).sum := by
  induction l, l' using shuffles.induct with
  | case1 l' => intro p x _ _; simp [shuffles, pathProd]
  | case2 a l => intro p x _ _; simp [shuffles, pathProd]
  | case3 a l b l' ih₁ ih₂ =>
    intro p x hn hπ
    have hxa : x ≠ a := fun e => by simp [e] at hn
    have hxb : x ≠ b := fun e => by simp [e] at hn
    have hab : a ≠ b := fun e => by simp [e] at hn
    have ha : π x a := hπ a (by simp)
    have hb : π x b := hπ b (by simp)
    have hal : ∀ c ∈ a :: l, k c ≠ k b := fun c hc e => by
      have := hk e
      subst this
      simp only [List.nodup_cons, List.cons_append] at hn
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hab rfl
      · exact (List.disjoint_of_nodup_append hn.2.2) hc List.mem_cons_self
    have hs : ordSign ε k (p ++ x :: (a :: l ++ b :: l')) =
        ε ^ (l.length + 1) * ordSign ε k ((p ++ [x]) ++ b :: (a :: l ++ l')) := by
      have := ordSign_append_cons (ε := ε) (p ++ [x]) l' hal
      simpa using this
    have hpow : ε ^ (l.length + 1) * ε ^ (l.length + 1) = 1 := Int.units_mul_self _
    rw [h.pathProd_cons_mul_pathProd_cons l l' ha hb hxa hxb hab, shuffles, List.map_append,
      List.sum_append, List.map_map, List.map_map, smul_add]
    congr 1
    · have := ih₁ (p ++ [x]) a (List.nodup_cons.1 hn).2 fun y hy =>
        π.trans (π.symm ha) (hπ y (List.mem_cons_of_mem _ hy))
      rw [← mul_smul_comm]
      rw [show p ++ x :: (a :: l ++ b :: l') = p ++ [x] ++ a :: (l ++ b :: l') by simp, this,
        ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      simp [pathProd, mul_smul_comm]
    · have hperm : (a :: l ++ b :: l').Perm (b :: (a :: l ++ l')) := List.perm_middle
      have := ih₂ (p ++ [x]) b (hperm.nodup_iff.1 (List.nodup_cons.1 hn).2) fun y hy =>
        π.trans (π.symm hb) (hπ y (hperm.mem_iff.2 (List.mem_cons_of_mem _ hy)))
      rw [hs, smul_smul, mul_right_comm, hpow, one_mul, ← mul_smul_comm, this,
        ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      simp [pathProd, mul_smul_comm]

/-- The product along a word that contains `x` is, up to a sign, the product of the two paths that
begin at `x`. -/
theorem IsArnoldSystem.wordProd_reverse_append_eq (h : IsArnoldSystem ε π α) {k : ι → ℕ}
    (hk : Function.Injective k) (l : List ι) : ∀ (x : ι) (l' : List ι), (x :: (l ++ l')).Nodup →
    ordSign ε k (l.reverse ++ x :: l') • wordProd α (l.reverse ++ x :: l') =
      (-1 : ℤˣ) ^ l.length •
        ordSign ε k (x :: (l ++ l')) • (pathProd α x l * pathProd α x l') := by
  induction l with
  | nil => intro x l' _; simp [wordProd, pathProd]
  | cons a l ih =>
    intro x l' hn
    have hperm : (a :: (l ++ x :: l')).Perm (x :: (a :: l ++ l')) :=
      (List.perm_middle (l₁ := a :: l))
    have hal : ∀ c ∈ a :: l, k c ≠ k x := fun c hc e => by
      have := hk e
      subst this
      exact (List.nodup_cons.1 hn).1 (List.mem_append_left _ hc)
    have hs := ordSign_append_cons (ε := ε) (k := k) [] l' hal
    simp only [List.nil_append, List.length_cons, List.cons_append] at hs
    have hpow (n : ℕ) : ε ^ n * ε ^ n = 1 := Int.units_mul_self _
    have h₁ : pathProd α a l * pathProd α a (x :: l') =
        -(ε ^ (l.length + 1) • (pathProd α x (a :: l) * pathProd α x l')) := by
      simp only [pathProd]
      rw [← mul_assoc, h.mul_pathProd, h.symm x a, neg_mul, smul_neg, neg_mul, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_smul, ← pow_succ]
    have := ih a (x :: l') (hperm.nodup_iff.2 hn)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, this, h₁, hs, List.length_cons,
      pow_succ, List.cons_append, smul_neg, smul_smul, mul_right_comm, ← pow_succ, hpow,
      one_mul, pow_succ, mul_neg_one, Units.neg_smul, smul_neg]

/-- **The product along a word that contains `x`** as a combination of the products along the words
that begin with `x`. -/
theorem IsArnoldSystem.wordProd_reverse_append (h : IsArnoldSystem ε π α) {k : ι → ℕ}
    (hk : Function.Injective k) (l l' : List ι) (x : ι) (hn : (x :: (l ++ l')).Nodup)
    (hπ : ∀ y ∈ l ++ l', π x y) :
    ordSign ε k (l.reverse ++ x :: l') • wordProd α (l.reverse ++ x :: l') =
      (-1 : ℤˣ) ^ l.length • ((shuffles l l').map fun w =>
        ordSign ε k (x :: w) • wordProd α (x :: w)).sum := by
  rw [h.wordProd_reverse_append_eq hk l x l' hn]
  congr 1
  exact h.pathProd_mul_pathProd hk l l' [] x hn hπ

end Paths

/-! ### Shuffles and brackets -/

section Brackets

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem nodup_shuffles {l l' : List ι} (h : (l ++ l').Nodup) : (shuffles l l').Nodup := by
  induction l, l' using shuffles.induct with
  | case1 l' => simp [shuffles]
  | case2 a l => simp [shuffles]
  | case3 a l b l' ih₁ ih₂ =>
    have hperm : (a :: l ++ b :: l').Perm (b :: (a :: l ++ l')) := List.perm_middle
    have hab : a ≠ b := fun e => by simp [e] at h
    rw [shuffles]
    refine List.Nodup.append ((ih₁ (List.nodup_cons.1 h).2).map (List.cons_injective))
      ((ih₂ (List.nodup_cons.1 (hperm.nodup_iff.1 h)).2).map (List.cons_injective)) ?_
    intro w hw hw'
    obtain ⟨w₁, -, rfl⟩ := List.mem_map.1 hw
    obtain ⟨w₂, -, h₂⟩ := List.mem_map.1 hw'
    exact hab (List.cons.inj h₂).1.symm

/-- The shuffles of two words without common letters are the words that restrict to the two
words. -/
theorem mem_shuffles_iff {l l' : List ι} (h : (l ++ l').Nodup) : ∀ {w : List ι},
    w ∈ shuffles l l' ↔ w.filter (· ∈ l) = l ∧ w.filter (· ∉ l) = l' := by
  induction l, l' using shuffles.induct with
  | case1 l' => intro w; simp [shuffles]
  | case2 a l =>
    intro w
    rw [shuffles, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨List.filter_eq_self.2 fun x hx => decide_eq_true hx,
        List.filter_eq_nil_iff.2 fun x hx => by rwa [decide_eq_true_iff, not_not]⟩
    · rintro ⟨h₁, h₂⟩
      rw [← h₁]
      refine (List.filter_eq_self.2 fun x hx => ?_).symm
      have := List.filter_eq_nil_iff.1 h₂ x hx
      rw [decide_eq_true_iff, not_not] at this
      exact decide_eq_true this
  | case3 a l b l' ih₁ ih₂ =>
    intro w
    have hperm : (a :: l ++ b :: l').Perm (b :: (a :: l ++ l')) := List.perm_middle
    have h₁ : (l ++ b :: l').Nodup := (List.nodup_cons.1 h).2
    have h₂ : (a :: l ++ l').Nodup := (List.nodup_cons.1 (hperm.nodup_iff.1 h)).2
    have hal : a ∉ l ++ b :: l' := (List.nodup_cons.1 h).1
    have hb : b ∉ a :: l := fun e =>
      (List.nodup_cons.1 (hperm.nodup_iff.1 h)).1 (List.mem_append_left _ e)
    rw [shuffles, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hw' := (ih₁ h₁).1 hw
        have haw : a ∉ w := fun e => hal ((perm_of_mem_shuffles hw).mem_iff.1 e)
        have e₁ : w.filter (· ∈ a :: l) = w.filter (· ∈ l) := List.filter_congr fun x hx => by
          simp [show x ≠ a from fun e => haw (e ▸ hx)]
        have e₂ : w.filter (· ∉ a :: l) = w.filter (· ∉ l) := List.filter_congr fun x hx => by
          simp [show x ≠ a from fun e => haw (e ▸ hx)]
        constructor
        · rw [List.filter_cons_of_pos (by simp), e₁, hw'.1]
        · rw [List.filter_cons_of_neg (by simp), e₂, hw'.2]
      · have hw' := (ih₂ h₂).1 hw
        constructor
        · rw [List.filter_cons_of_neg (by rwa [decide_eq_true_iff]), hw'.1]
        · rw [List.filter_cons_of_pos (by rwa [decide_eq_true_iff]), hw'.2]
    · rintro ⟨h₃, h₄⟩
      cases w with
      | nil => simp at h₃
      | cons c w =>
        by_cases hc : c ∈ a :: l
        · rw [List.filter_cons_of_pos (by rwa [decide_eq_true_iff])] at h₃
          rw [List.filter_cons_of_neg (by rwa [decide_eq_true_iff, not_not])] at h₄
          obtain ⟨rfl, h₃⟩ := List.cons.inj h₃
          have haw : c ∉ w := fun e => by
            have : c ∈ w.filter (· ∈ c :: l) := List.mem_filter.2 ⟨e, by simp⟩
            rw [h₃] at this
            exact hal (List.mem_append_left _ this)
          have e₁ : w.filter (· ∈ c :: l) = w.filter (· ∈ l) := List.filter_congr fun x hx => by
            simp [show x ≠ c from fun e => haw (e ▸ hx)]
          have e₂ : w.filter (· ∉ c :: l) = w.filter (· ∉ l) := List.filter_congr fun x hx => by
            simp [show x ≠ c from fun e => haw (e ▸ hx)]
          exact .inl ⟨w, (ih₁ h₁).2 ⟨e₁ ▸ h₃, e₂ ▸ h₄⟩, rfl⟩
        · rw [List.filter_cons_of_neg (by rwa [decide_eq_true_iff])] at h₃
          rw [List.filter_cons_of_pos (by rwa [decide_eq_true_iff])] at h₄
          obtain ⟨rfl, h₅⟩ := List.cons.inj h₄
          exact .inr ⟨w, (ih₂ h₂).2 ⟨h₃, h₅⟩, rfl⟩

/-- The last letter of a shuffle is the last letter of one of the two words. -/
theorem concat_mem_shuffles_iff {l l' : List ι} (h : (l ++ l').Nodup) {w : List ι} {y : ι} :
    w ++ [y] ∈ shuffles l l' ↔ (∃ l₁, l = l₁ ++ [y] ∧ w ∈ shuffles l₁ l') ∨
      ∃ l₁, l' = l₁ ++ [y] ∧ w ∈ shuffles l l₁ := by
  have key {l₁ : List ι} (h : (l₁ ++ [y] ++ l').Nodup) (hy : y ∉ w) :
      w.filter (· ∈ l₁ ++ [y]) = w.filter (· ∈ l₁) ∧
        w.filter (· ∉ l₁ ++ [y]) = w.filter (· ∉ l₁) := by
    constructor <;>
    · refine List.filter_congr fun x hx => ?_
      simp [show x ≠ y from fun e => hy (e ▸ hx)]
  constructor
  · intro hw
    have hp := perm_of_mem_shuffles hw
    have hyw : y ∉ w := fun e =>
      List.disjoint_of_nodup_append (hp.nodup_iff.2 h) e (List.mem_singleton_self y)
    obtain ⟨h₁, h₂⟩ := (mem_shuffles_iff h).1 hw
    rw [List.filter_append] at h₁ h₂
    by_cases hy : y ∈ l
    · rw [List.filter_cons_of_pos (by rwa [decide_eq_true_iff]), List.filter_nil] at h₁
      rw [List.filter_cons_of_neg (by rwa [decide_eq_true_iff, not_not]), List.filter_nil,
        List.append_nil] at h₂
      refine .inl ⟨w.filter (· ∈ l), h₁.symm, ?_⟩
      generalize w.filter (· ∈ l) = l₁ at h₁
      subst h₁
      have hn : (l₁ ++ l').Nodup :=
        h.sublist (((List.sublist_append_left l₁ [y])).append_right l')
      refine (mem_shuffles_iff hn).2 ?_
      rw [← (key h hyw).1, ← (key h hyw).2]
      refine ⟨?_, h₂⟩
      have := ((mem_shuffles_iff h).1 hw).1
      rw [List.filter_append, List.filter_cons_of_pos (by simp), List.filter_nil] at this
      exact List.append_cancel_right this
    · rw [List.filter_cons_of_neg (by rwa [decide_eq_true_iff]), List.filter_nil,
        List.append_nil] at h₁
      rw [List.filter_cons_of_pos (by rwa [decide_eq_true_iff]), List.filter_nil] at h₂
      refine .inr ⟨w.filter (· ∉ l), h₂.symm, ?_⟩
      have hn : (l ++ w.filter (· ∉ l)).Nodup := by
        rw [← h₂] at h
        exact h.sublist ((List.sublist_append_left _ [y]).append_left l)
      exact (mem_shuffles_iff hn).2 ⟨h₁, rfl⟩
  · rintro (⟨l₁, rfl, hw⟩ | ⟨l₁, rfl, hw⟩)
    · have hn : (l₁ ++ l').Nodup :=
        h.sublist (((List.sublist_append_left l₁ [y])).append_right l')
      have hyw : y ∉ w := fun e => by
        have := (perm_of_mem_shuffles hw).mem_iff.1 e
        have hp : (l₁ ++ [y] ++ l').Perm (y :: (l₁ ++ l')) := by
          rw [List.append_assoc]
          exact List.perm_middle
        exact (List.nodup_cons.1 (hp.nodup_iff.1 h)).1 this
      obtain ⟨h₁, h₂⟩ := (mem_shuffles_iff hn).1 hw
      refine (mem_shuffles_iff h).2 ?_
      rw [List.filter_append, List.filter_append, (key h hyw).1, (key h hyw).2, h₁, h₂]
      simp
    · have hn : (l ++ l₁).Nodup :=
        h.sublist ((List.sublist_append_left l₁ [y]).append_left l)
      have hy : y ∉ l := fun e =>
        List.disjoint_of_nodup_append h e (List.mem_append_right _ (List.mem_singleton_self y))
      obtain ⟨h₁, h₂⟩ := (mem_shuffles_iff hn).1 hw
      refine (mem_shuffles_iff h).2 ?_
      rw [List.filter_append, List.filter_append, h₁, h₂]
      simp [hy]

/-- **The coefficients of an iterated bracket**: the coefficient of `⁅⋯⁅⁅x, w₀⁆, w₁⁆, ⋯⁆` at a word
with the letter `x`, the reversed word `l` before `x` and the word `l'` after `x` is `(-1)^|l|` if
`w` is a shuffle of `l` and `l'`, and `0` otherwise. -/
theorem wordCoeff_leftBracket_eq (R : Type*) [CommRing R] {x : ι} (w : List ι) :
    ∀ {l l' : List ι}, (x :: (l ++ l')).Nodup → x ∉ w →
    wordCoeff R (l.reverse ++ x :: l') (leftBracket R x w) =
      if w ∈ shuffles l l' then (-1) ^ l.length else 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    intro l l' hn _
    rw [leftBracket_nil, wordCoeff_of]
    have h₀ : l.reverse ++ x :: l' = [x] ↔ [] = l ∧ [] = l' := by
      constructor
      · intro h
        have := congrArg List.length h
        simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
          at this
        exact ⟨(List.length_eq_zero_iff.1 (by omega)).symm,
          (List.length_eq_zero_iff.1 (by omega)).symm⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    have h₁ : [] ∈ shuffles l l' ↔ [] = l ∧ [] = l' := mem_shuffles_iff (List.nodup_cons.1 hn).2
    by_cases h : [] = l ∧ [] = l'
    · rw [ite_eq_left (h₀.2 h), ite_eq_left (h₁.2 h), ← h.1, List.length_nil, pow_zero]
    · rw [ite_eq_right (h₀.not.2 h), ite_eq_right (h₁.not.2 h)]
  | append_singleton w y ih =>
    intro l l' hn hx
    have hw : x ∉ w := fun h => hx (List.mem_append_left _ h)
    have hyx : x ≠ y := fun h => hx (by simp [h])
    have hn' := (List.nodup_cons.1 hn).2
    rw [leftBracket_concat]
    have hsub {l₁ l₂ : List ι} (hs : (l₁ ++ l₂).Sublist (l ++ l')) : (x :: (l₁ ++ l₂)).Nodup :=
      hn.sublist (hs.cons_cons x)
    rcases List.eq_nil_or_concat l with rfl | ⟨l₁, c, rfl⟩ <;>
    rcases List.eq_nil_or_concat l' with rfl | ⟨l₂, z, rfl⟩
    · rw [wordCoeff_lie_of _ y (l := [].reverse ++ [x]) (l₁ := []) (l₂ := []) (x₁ := x) (x₂ := x)
        rfl rfl]
      simp [hyx, shuffles]
    · have h₁ := ih (l := []) (l' := l₂) (hsub (by simp)) hw
      rw [List.concat_eq_append, wordCoeff_lie_of _ y (l := [].reverse ++ x :: (l₂ ++ [z]))
        (l₁ := [].reverse ++ x :: l₂) (l₂ := l₂ ++ [z]) (x₁ := z) (x₂ := x) (by simp) (by simp), h₁]
      by_cases hz : z = y
      · simp [hyx, hz, shuffles]
      · simp [hyx, hz, Ne.symm hz, shuffles]
    · simp only [List.concat_eq_append] at hsub hn' ⊢
      have h₁ := ih (l := l₁) (l' := []) (hsub (by simp)) hw
      rw [wordCoeff_lie_of _ y (l := (l₁ ++ [c]).reverse ++ x :: [])
        (l₁ := (l₁ ++ [c]).reverse) (l₂ := l₁.reverse ++ x :: []) (x₁ := x) (x₂ := c)
        (by simp) (by simp), h₁, ite_eq_right hyx, zero_sub]
      by_cases hz : c = y
      · by_cases h : w = l₁ <;> simp [hz, h, shuffles_nil_right, pow_succ]
      · simp [hz, Ne.symm hz, shuffles_nil_right]
    · simp only [List.concat_eq_append] at hsub hn' ⊢
      have hcz : c ≠ z := fun e => List.disjoint_of_nodup_append hn'
        (a := c) (by simp) (by simp [e])
      have h₁ := ih (l := l₁ ++ [c]) (l' := l₂) (hsub (by simp)) hw
      have h₂ := ih (l := l₁) (l' := l₂ ++ [z]) (hsub (by simp)) hw
      rw [wordCoeff_lie_of _ y (l := (l₁ ++ [c]).reverse ++ x :: (l₂ ++ [z]))
        (l₁ := (l₁ ++ [c]).reverse ++ x :: l₂) (l₂ := l₁.reverse ++ x :: (l₂ ++ [z]))
        (x₁ := z) (x₂ := c) (by simp) (by simp), h₁, h₂]
      have hiff := concat_mem_shuffles_iff hn' (w := w) (y := y)
      have hc (l₃ : List ι) : l₁ ++ [c] = l₃ ++ [y] ↔ l₁ = l₃ ∧ c = y := by simp
      have hz (l₃ : List ι) : l₂ ++ [z] = l₃ ++ [y] ↔ l₂ = l₃ ∧ z = y := by simp
      simp only [hc, hz] at hiff
      by_cases hc' : c = y
      · have hz' : z ≠ y := fun e => hcz (hc'.trans e.symm)
        have : w ++ [y] ∈ shuffles (l₁ ++ [c]) (l₂ ++ [z]) ↔ w ∈ shuffles l₁ (l₂ ++ [z]) := by
          rw [hiff]
          simp [hc', hz']
        rw [ite_eq_right hz', ite_eq_left hc', zero_sub]
        by_cases h : w ∈ shuffles l₁ (l₂ ++ [z])
        · rw [ite_eq_left h, ite_eq_left (this.2 h)]
          simp [pow_succ]
        · rw [ite_eq_right h, ite_eq_right (this.not.2 h), neg_zero]
      · by_cases hz' : z = y
        · have : w ++ [y] ∈ shuffles (l₁ ++ [c]) (l₂ ++ [z]) ↔ w ∈ shuffles (l₁ ++ [c]) l₂ := by
            rw [hiff]
            simp [hc', hz']
          rw [ite_eq_left hz', ite_eq_right hc', sub_zero]
          exact if_congr this.symm rfl rfl
        · have : w ++ [y] ∉ shuffles (l₁ ++ [c]) (l₂ ++ [z]) := by
            rw [hiff]
            simp [hc', hz']
          rw [ite_eq_right this, ite_eq_right hc', ite_eq_right hz', sub_zero]

end Brackets

end TopComb.PartitionRep
