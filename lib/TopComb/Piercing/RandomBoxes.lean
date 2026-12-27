module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import TopComb.Piercing.DisjointBoxes
public import TopComb.Piercing.RandomFunctions

@[expose] public section

/-!
# Independent draws from a finite probability space and random boxes

Let `p` be a probability vector on a finite type `α`. The functions `f : ι → α` with the weights
`∏ i, p (f i)` describe independent draws with law `p`.

* `TopComb.Piercing.productWeight p f`: the weight `∏ i, p (f i)`.
* `TopComb.Piercing.sum_productWeight_mul_comp`: the draws with labels in a part of `ι` are again
  independent draws with law `p`.
* `TopComb.Piercing.pointMass p z S`: the total weight of the points `z a` in the set `S`.
* `TopComb.Piercing.one_div_sixty_le_sum_pointMass_box`: the box of two independent draws of points
  in the plane has mass at least `1 / 60` with probability at least `1 / 60`. Among five points of
  the plane one lies in the box of two others.
* `TopComb.Piercing.sum_productWeight_disjoint_boxes_le`: the boxes of `s` independent pairs of
  points are pairwise disjoint with probability at most `18 ^ s * s! / (2 s)!`.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000, the lemma on
  random samples.
-/

noncomputable section

open Finset
open scoped Nat

namespace TopComb.Piercing

variable {ι κ α X : Type*} [Fintype ι] [Fintype κ]

/-! ### Independent draws -/

/-- The probability `∏ i, p (f i)` of the result `f` of independent draws with law `p`. -/
def productWeight (p : α → ℝ) (f : ι → α) : ℝ :=
  ∏ i, p (f i)

theorem productWeight_nonneg {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : ι → α) :
    0 ≤ productWeight p f :=
  prod_nonneg fun _ _ => hp _

theorem productWeight_comp_equiv (p : α → ℝ) (f : ι → α) (e : κ ≃ ι) :
    productWeight p (f ∘ e) = productWeight p f :=
  Fintype.prod_equiv e _ _ fun _ => rfl

variable [Fintype α]

/-- The expectation of a product of functions of the single draws. -/
theorem sum_productWeight_mul_prod [DecidableEq ι] (p : α → ℝ) (g : ι → α → ℝ) :
    ∑ f : ι → α, productWeight p f * ∏ i, g i (f i) = ∏ i, ∑ a, p a * g i a := by
  rw [← sum_prod_apply]
  exact sum_congr rfl fun f _ => prod_mul_distrib.symm

theorem sum_productWeight [DecidableEq ι] {p : α → ℝ} (hp : ∑ a, p a = 1) :
    ∑ f : ι → α, productWeight p f = 1 := by
  simpa [hp] using sum_productWeight_mul_prod (ι := ι) p fun _ _ => 1

/-- The draws with labels `g k`, for an injective map `g`, are independent draws with the same
law. -/
theorem sum_productWeight_mul_comp [DecidableEq ι] [DecidableEq κ] {p : α → ℝ} (hp : ∑ a, p a = 1)
    {g : κ → ι} (hg : g.Injective) (F : (κ → α) → ℝ) :
    ∑ f : ι → α, productWeight p f * F (f ∘ g) = ∑ h : κ → α, productWeight p h * F h := by
  classical
  let e : κ ⊕ ↥(Set.range g)ᶜ ≃ ι :=
    ((Equiv.ofInjective g hg).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range g))
  have he (k : κ) : e (.inl k) = g k := rfl
  let E : (ι → α) ≃ (κ → α) × (↥(Set.range g)ᶜ → α) :=
    (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h1 (f : ι → α) : (E f).1 = f ∘ g := rfl
  have h2 (f : ι → α) : (E f).2 = f ∘ e ∘ Sum.inr := rfl
  have h3 (f : ι → α) : productWeight p f = productWeight p (E f).1 * productWeight p (E f).2 := by
    rw [← productWeight_comp_equiv p f e, productWeight, Fintype.prod_sum_type, h1, h2]
    rfl
  calc ∑ f : ι → α, productWeight p f * F (f ∘ g)
      = ∑ x : (κ → α) × (↥(Set.range g)ᶜ → α),
          productWeight p x.1 * productWeight p x.2 * F x.1 :=
        Fintype.sum_equiv E _ _ fun f => by rw [h3, h1]
    _ = ∑ h : κ → α, productWeight p h * F h := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun h _ => ?_
        dsimp only
        rw [← sum_mul, ← mul_sum, sum_productWeight hp, mul_one]

/-! ### Boxes of two points -/

open scoped Classical in
/-- The total weight of the points `z a` in the set `S`. -/
def pointMass (p : α → ℝ) (z : α → X) (S : Set X) : ℝ :=
  ∑ a with z a ∈ S, p a

theorem pointMass_nonneg {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (z : α → X) (S : Set X) :
    0 ≤ pointMass p z S :=
  sum_nonneg fun _ _ => hp _

theorem pointMass_le_sum {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (z : α → X) (S : Set X) :
    pointMass p z S ≤ ∑ a, p a :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hp _

/-- Among five real numbers there are three in monotone order. -/
theorem exists_mem_uIcc_of_fin_five (y : Fin 5 → ℝ) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧ y j ∈ Set.uIcc (y i) (y k) := by
  by_contra! h
  have h1 := h 0 1 2 (by decide) (by decide)
  have h2 := h 0 1 3 (by decide) (by decide)
  have h3 := h 0 1 4 (by decide) (by decide)
  have h4 := h 1 2 3 (by decide) (by decide)
  have h5 := h 1 3 4 (by decide) (by decide)
  have h6 := h 2 3 4 (by decide) (by decide)
  simp only [Set.mem_uIcc, not_or, not_and, not_le] at h1 h2 h3 h4 h5 h6
  rcases le_total (y 0) (y 1) with h7 | h7 <;> grind

/-- Among five points in the plane one lies in the box of two others. -/
theorem exists_mem_box_of_fin_five (z : Fin 5 → ℝ × ℝ) :
    ∃ t : Fin 3 → Fin 5, (t.Injective ∧ t 0 < t 1) ∧ z (t 2) ∈ Set.uIcc (z (t 0)) (z (t 1)) := by
  let σ := Tuple.sort fun i => (z i).1
  have hσ : Monotone ((fun i => (z i).1) ∘ σ) := Tuple.monotone_sort _
  obtain ⟨i, j, k, hij, hjk, h⟩ := exists_mem_uIcc_of_fin_five fun i => (z (σ i)).2
  have h1 : z (σ j) ∈ Set.uIcc (z (σ i)) (z (σ k)) := by
    rw [Set.uIcc_prod_eq]
    exact ⟨Set.mem_uIcc.2 (Or.inl ⟨hσ hij.le, hσ hjk.le⟩), h⟩
  have h2 : σ i ≠ σ j := σ.injective.ne hij.ne
  have h3 : σ j ≠ σ k := σ.injective.ne hjk.ne
  have h4 : σ i ≠ σ k := σ.injective.ne (hij.trans hjk).ne
  rcases h4.lt_or_gt with h5 | h5
  · refine ⟨![σ i, σ k, σ j], ⟨fun a b hab => ?_, h5⟩, h1⟩
    fin_cases a <;> fin_cases b <;> simp_all
  · refine ⟨![σ k, σ i, σ j], ⟨fun a b hab => ?_, h5⟩, by rw [Set.uIcc_comm]; exact h1⟩
    fin_cases a <;> fin_cases b <;> simp_all

/-- Sums over the results of three draws. -/
theorem sum_fin_three (G : (Fin 3 → α) → ℝ) :
    ∑ h, G h = ∑ u, ∑ v, ∑ w, G ![u, v, w] := by
  let E : (Fin 3 → α) ≃ α × α × α :=
    { toFun h := (h 0, h 1, h 2)
      invFun x := ![x.1, x.2.1, x.2.2]
      left_inv h := by ext i; fin_cases i <;> rfl
      right_inv x := rfl }
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => Fintype.sum_prod_type _

open scoped Classical in
/-- The box of two independent draws has expected mass at least `1 / 30`. -/
theorem one_div_thirty_le_sum_pointMass_box {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    (z : α → ℝ × ℝ) :
    1 / 30 ≤ ∑ u, ∑ v, p u * p v * pointMass p z (Set.uIcc (z u) (z v)) := by
  let F : (Fin 3 → α) → ℝ := fun h => if z (h 2) ∈ Set.uIcc (z (h 0)) (z (h 1)) then 1 else 0
  have hF0 (h) : 0 ≤ F h := by
    simp only [F]
    split_ifs <;> simp
  have h1 : ∑ h : Fin 3 → α, productWeight p h * F h =
      ∑ u, ∑ v, p u * p v * pointMass p z (Set.uIcc (z u) (z v)) := by
    rw [sum_fin_three]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [pointMass, sum_filter, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [F, productWeight, Fin.prod_univ_three]
    split_ifs with h <;> simp_all
  let T : Finset (Fin 3 → Fin 5) := {t | t.Injective ∧ t 0 < t 1}
  have hT : #T = 30 := by
    have h := (by decide +kernel : #({t | (∀ a b, t a = t b → a = b) ∧ t 0 < t 1} :
      Finset (Fin 3 → Fin 5)) = 30)
    rw [← h]
    exact congrArg card (filter_congr fun t _ => Iff.rfl)
  have h2 : (1 : ℝ) ≤ ∑ t ∈ T, ∑ f : Fin 5 → α, productWeight p f * F (f ∘ t) := by
    rw [sum_comm, ← sum_productWeight (ι := Fin 5) hp]
    refine sum_le_sum fun f _ => ?_
    rw [← mul_sum]
    refine le_mul_of_one_le_right (productWeight_nonneg hp0 f) ?_
    obtain ⟨t, ht, h⟩ := exists_mem_box_of_fin_five (z ∘ f)
    refine le_trans (le_of_eq ?_)
      (single_le_sum (fun t _ => hF0 (f ∘ t)) (mem_filter.2 ⟨mem_univ t, ht⟩))
    exact (ite_eq_left h).symm
  rw [sum_congr rfl fun t ht => sum_productWeight_mul_comp hp (mem_filter.1 ht).2.1 F, sum_const,
    hT, h1, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

open scoped Classical in
/-- The box of two independent draws from a finitely supported probability measure in the plane has
mass at least `1 / 60` with probability at least `1 / 60`. -/
theorem one_div_sixty_le_sum_pointMass_box {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    (z : α → ℝ × ℝ) :
    1 / 60 ≤ ∑ x : α × α with 1 / 60 ≤ pointMass p z (Set.uIcc (z x.1) (z x.2)),
      p x.1 * p x.2 := by
  have h1 := one_div_thirty_le_sum_pointMass_box hp0 hp z
  have h2 : ∑ u, ∑ v, p u * p v * pointMass p z (Set.uIcc (z u) (z v)) ≤
      ∑ x : α × α, (p x.1 * p x.2 * (1 / 60) +
        if 1 / 60 ≤ pointMass p z (Set.uIcc (z x.1) (z x.2)) then p x.1 * p x.2 else 0) := by
    rw [← Fintype.sum_prod_type (f := fun x : α × α =>
      p x.1 * p x.2 * pointMass p z (Set.uIcc (z x.1) (z x.2)))]
    refine sum_le_sum fun x _ => ?_
    have h3 : 0 ≤ p x.1 * p x.2 := mul_nonneg (hp0 _) (hp0 _)
    have h4 := pointMass_le_sum hp0 z (Set.uIcc (z x.1) (z x.2))
    rw [hp] at h4
    split_ifs with h
    · nlinarith
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (not_le.1 h).le h3
  have h5 : ∑ x : α × α, p x.1 * p x.2 = 1 := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hp, one_mul]
  rw [sum_add_distrib, ← sum_mul, h5, ← sum_filter] at h2
  linarith

open scoped Classical in
/-- The form of `one_div_sixty_le_sum_pointMass_box` for a measure restricted to a rectangle `R` of
mass at least `β`: two draws lie in `R` and have a box of mass at least `β / 60` with probability at
least `β ^ 2 / 60`. -/
theorem sq_div_sixty_le_sum {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (z : α → ℝ × ℝ) {R : Set (ℝ × ℝ)}
    (hR : ∀ u ∈ R, ∀ v ∈ R, Set.uIcc u v ⊆ R) {β : ℝ} (hβ : 0 < β) (h : β ≤ pointMass p z R) :
    β ^ 2 / 60 ≤ ∑ x : α × α with (z x.1 ∈ R ∧ z x.2 ∈ R) ∧
      β / 60 ≤ pointMass p z (Set.uIcc (z x.1) (z x.2)), p x.1 * p x.2 := by
  set M := pointMass p z R with hM
  have hM0 : 0 < M := hβ.trans_le h
  let q : α → ℝ := fun a => if z a ∈ R then p a / M else 0
  have hq0 (a) : 0 ≤ q a := by
    simp only [q]
    split_ifs
    · exact div_nonneg (hp0 a) hM0.le
    · exact le_rfl
  have hq : ∑ a, q a = 1 := by
    simp only [q]
    rw [← sum_filter, ← sum_div]
    exact div_self hM0.ne'
  have h1 := one_div_sixty_le_sum_pointMass_box hq0 hq z
  have h2 : ∑ x : α × α with 1 / 60 ≤ pointMass q z (Set.uIcc (z x.1) (z x.2)), q x.1 * q x.2 ≤
      (∑ x : α × α with (z x.1 ∈ R ∧ z x.2 ∈ R) ∧
        β / 60 ≤ pointMass p z (Set.uIcc (z x.1) (z x.2)), p x.1 * p x.2) / M ^ 2 := by
    rw [sum_filter, sum_filter, sum_div]
    refine sum_le_sum fun x _ => ?_
    have h3 : 0 ≤ p x.1 * p x.2 := mul_nonneg (hp0 _) (hp0 _)
    by_cases hx : z x.1 ∈ R ∧ z x.2 ∈ R
    · have h4 : pointMass q z (Set.uIcc (z x.1) (z x.2)) =
          pointMass p z (Set.uIcc (z x.1) (z x.2)) / M := by
        rw [pointMass, pointMass, sum_div]
        exact sum_congr rfl fun a ha =>
          ite_eq_left (hR _ hx.1 _ hx.2 (mem_filter.1 ha).2)
      by_cases h5 : 1 / 60 ≤ pointMass q z (Set.uIcc (z x.1) (z x.2))
      · have h6 : β / 60 ≤ pointMass p z (Set.uIcc (z x.1) (z x.2)) := by
          rw [h4, le_div_iff₀ hM0] at h5
          linarith
        rw [ite_eq_left h5, ite_eq_left ⟨hx, h6⟩]
        simp only [q, ite_eq_left hx.1, ite_eq_left hx.2]
        exact le_of_eq (by ring)
      · rw [ite_eq_right h5]
        split_ifs <;> positivity
    · have h4 : q x.1 * q x.2 = 0 := by
        rw [not_and_or] at hx
        rcases hx with hx | hx <;> simp [q, hx]
      rw [h4]
      split_ifs <;> positivity
  have h3 := h1.trans h2
  rw [le_div_iff₀ (by positivity)] at h3
  nlinarith [mul_self_le_mul_self hβ.le h]

/-! ### Disjoint boxes of random pairs -/

section

variable [DecidableEq κ]

/-- Independent pairs of draws are independent draws of twice the number of points. -/
theorem sum_productWeight_prod (p : α → ℝ) (F : (κ → α × α) → ℝ) :
    ∑ c : κ → α × α, productWeight (fun x : α × α => p x.1 * p x.2) c * F c =
      ∑ d : κ ⊕ κ → α, productWeight p d * F fun i => (d (.inl i), d (.inr i)) := by
  let E : (κ ⊕ κ → α) ≃ (κ → α × α) :=
    (Equiv.sumArrowEquivProdArrow κ κ α).trans
      (Equiv.arrowProdEquivProdArrow κ (fun _ => α) fun _ => α).symm
  refine (Fintype.sum_equiv E _ _ fun d => ?_).symm
  have h : E d = fun i => (d (.inl i), d (.inr i)) := rfl
  rw [h, productWeight, productWeight, Fintype.prod_sum_type, prod_mul_distrib]

open scoped Classical in
/-- **Random boxes are seldom disjoint.** The boxes of `s` independent pairs of points are pairwise
disjoint with probability at most `18 ^ s * s! / (2 s)!`. -/
theorem sum_productWeight_disjoint_boxes_le {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    (z : α → ℝ × ℝ) :
    (∑ c : κ → α × α with Pairwise fun i j => Disjoint (Set.uIcc (z (c i).1) (z (c i).2))
        (Set.uIcc (z (c j).1) (z (c j).2)), productWeight (fun x : α × α => p x.1 * p x.2) c) *
      (2 * Fintype.card κ)! ≤ 18 ^ Fintype.card κ * (Fintype.card κ)! := by
  let G : (κ → α × α) → ℝ := fun c => if Pairwise fun i j =>
    Disjoint (Set.uIcc (z (c i).1) (z (c i).2)) (Set.uIcc (z (c j).1) (z (c j).2)) then 1 else 0
  let H : (κ ⊕ κ → α) → ℝ := fun d => G fun i => (d (.inl i), d (.inr i))
  have h1 : (∑ c : κ → α × α with Pairwise fun i j => Disjoint (Set.uIcc (z (c i).1) (z (c i).2))
      (Set.uIcc (z (c j).1) (z (c j).2)), productWeight (fun x : α × α => p x.1 * p x.2) c) =
      ∑ d : κ ⊕ κ → α, productWeight p d * H d := by
    rw [sum_filter, ← sum_productWeight_prod p G]
    refine sum_congr rfl fun c _ => ?_
    simp only [G]
    split_ifs <;> simp
  have h2 (σ : Equiv.Perm (κ ⊕ κ)) : ∑ d : κ ⊕ κ → α, productWeight p d * H (d ∘ σ) =
      ∑ d : κ ⊕ κ → α, productWeight p d * H d :=
    sum_productWeight_mul_comp hp σ.injective H
  have h3 : (Fintype.card (Equiv.Perm (κ ⊕ κ)) : ℝ) = (2 * Fintype.card κ)! := by
    rw [Fintype.card_perm, Fintype.card_sum, two_mul]
  rw [h1, ← h3, mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl fun σ _ => h2 σ,
    sum_comm, ← one_mul (_ * _ : ℝ), ← sum_productWeight (ι := κ ⊕ κ) hp, sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (productWeight_nonneg hp0 d)
  have h4 := card_perm_disjoint_boxes_le fun x => z (d x)
  simp only [H, G, sum_boole, Function.comp_apply]
  rw [← mul_assoc, ← mul_pow] at h4
  exact_mod_cast h4

end

end TopComb.Piercing
