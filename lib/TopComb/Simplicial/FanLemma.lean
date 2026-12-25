module

public import TopComb.Simplicial.DegreeModTwo
public import TopComb.Simplicial.VertexComponents
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Ky Fan's combinatorial lemma for symmetric triangulations of spheres

K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*, Ann. of
Math. 56 (1952), 431–437, for every centrally symmetric triangulation `T` of `Sᵈ`
(`TopComb.CSTriangulation`). Let the vertices have nonzero integer labels such that antipodal
vertices have opposite labels and no edge has two opposite labels. A set of labels is *positive
alternating* if it is `{k₀, -k₁, k₂, …, (-1)ⁿ kₙ}` with `0 < k₀ < k₁ < ⋯ < kₙ`, and *negative
alternating* if the opposite set is positive alternating (`TopComb.Fan.PosAlternating`).

* `TopComb.CSTriangulation.odd_ncard_posAlternating`: the number of `d`-simplices of `T` with
  positive alternating labels is odd;
* `TopComb.CSTriangulation.ncard_negAlternating_eq`: it equals the number of `d`-simplices with
  negative alternating labels;
* `TopComb.CSTriangulation.succ_le_of_labels`: if the labels are among `±1, …, ±m`, then
  `m ≥ d + 1`;
* `TopComb.CSTriangulation.exists_complementary_edge`: Tucker's lemma, for labels among
  `±1, …, ±d`.

T. Prescott and F. E. Su, *A constructive proof of Ky Fan's generalization of Tucker's lemma*,
J. Combin. Theory Ser. A 111 (2005), 257–265, arXiv:math/0310444, Theorems 1 and 2, prove these
statements for triangulations aligned with a flag of hemispheres, with a path-following procedure
that locates an alternating simplex.

The proof works with chains over `ℤ/2`. In a set of labels without opposite pairs the number of
positive alternating facets has the parity of the number of signs for which the set itself is
alternating (`TopComb.Fan.altCount_bdFace`), so the count `φ` of positive alternating simplices
satisfies `φ(∂c) = φ(c + νc)` for the antipodal chain map `ν`. The sum of all `d`-simplices is
`E + νE`, its boundary part `∂E` is again `E' + νE'`, and so on; if the count were `0` modulo `2`,
the vanishing of the lower homology of the sphere would make `E` symmetric
(`TopComb.Fan.count_or_exists`).
-/

@[expose] public section

noncomputable section

open Finset Function AbstractSimplicialComplex Metric TopComb.Examples TopComb.SetChain
  TopComb.SphereCycles

namespace TopComb

/-! ### Alternating sets of labels -/

namespace Fan

/-- The set `s` of labels is `{k₀, -k₁, k₂, …, (-1)ⁿ⁻¹ kₙ₋₁}` with `0 < k₀ < k₁ < ⋯ < kₙ₋₁`. -/
def PosForm (n : ℕ) (s : Finset ℤ) : Prop :=
  ∃ k : Fin n → ℤ, StrictMono k ∧ (∀ i, 0 < k i) ∧
    s = univ.image fun i : Fin n => (-1) ^ (i : ℕ) * k i

/-- The simplex `σ` with `n + 1` vertices has the labels `{k₀, -k₁, k₂, …, (-1)ⁿ kₙ}` for some
`0 < k₀ < k₁ < ⋯ < kₙ`. The simplex is *negative alternating* if this holds for the labeling
`-l`. -/
def PosAlternating {V : Type*} (l : V → ℤ) (σ : Finset V) : Prop := PosForm #σ (σ.image l)

/-- The number of elements of `s` of smaller absolute value than `a`. -/
def rank (s : Finset ℤ) (a : ℤ) : ℕ := #{x ∈ s | |x| < |a|}

/-- The order-free form of `PosForm`: an element of `s` is positive exactly if an even number
of elements of `s` have smaller absolute value. -/
def Alt (s : Finset ℤ) : Prop := ∀ a ∈ s, 0 < (-1) ^ rank s a * a

theorem PosForm.abs_eq {n : ℕ} {k : Fin n → ℤ} (h0 : ∀ i, 0 < k i) (j : Fin n) :
    |(-1) ^ (j : ℕ) * k j| = k j := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (h0 j)]

theorem PosForm.injective {n : ℕ} {k : Fin n → ℤ} (hk : StrictMono k) (h0 : ∀ i, 0 < k i) :
    Injective fun j : Fin n => (-1) ^ (j : ℕ) * k j := fun a b hab => by
  have := congrArg abs hab
  simp only [PosForm.abs_eq h0] at this
  exact hk.injective this

theorem PosForm.card_eq {n : ℕ} {s : Finset ℤ} (h : PosForm n s) : #s = n := by
  obtain ⟨k, hk, h0, rfl⟩ := h
  rw [Finset.card_image_of_injective _ (PosForm.injective hk h0), Finset.card_univ,
    Fintype.card_fin]

theorem PosForm.alt {n : ℕ} {s : Finset ℤ} (h : PosForm n s) : Alt s := by
  obtain ⟨k, hk, h0, hs⟩ := h
  have habs := PosForm.abs_eq h0
  have hinj := PosForm.injective hk h0
  intro a ha
  rw [hs] at ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  have hr : rank s ((-1) ^ (i : ℕ) * k i) = i := by
    unfold rank
    have : {x ∈ s | |x| < |(-1) ^ (i : ℕ) * k i|} =
        (Finset.Iio i).image fun j : Fin n => (-1) ^ (j : ℕ) * k j := by
      ext x
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hx, hlt⟩
        rw [hs] at hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        rw [habs, habs] at hlt
        exact ⟨j, Finset.mem_Iio.2 (hk.lt_iff_lt.1 hlt), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, by rw [habs, habs]; exact hk (Finset.mem_Iio.1 hj)⟩
        rw [hs]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [this, Finset.card_image_of_injective _ hinj, Fin.card_Iio]
  rw [hr, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  exact h0 i

theorem Alt.abs_injOn {s : Finset ℤ} (h : Alt s) : Set.InjOn abs (s : Set ℤ) := by
  intro a ha b hb hab
  have h1 := h a ha
  have h2 := h b hb
  have hr : rank s a = rank s b := by unfold rank; rw [hab]
  rw [hr] at h1
  rcases abs_eq_abs.1 hab with h3 | h3
  · exact h3
  · rw [h3] at h1
    linarith

theorem Alt.posForm {s : Finset ℤ} (h : Alt s) : PosForm #s s := by
  have hc : #(s.image abs) = #s := Finset.card_image_of_injOn h.abs_injOn
  let k := (s.image abs).orderEmbOfFin hc
  have hks : ∀ i, k i ∈ s.image abs := fun i => Finset.orderEmbOfFin_mem _ hc i
  have hmem : ∀ i : Fin #s, (-1) ^ (i : ℕ) * k i ∈ s ∧ 0 < k i := by
    intro i
    obtain ⟨a, ha, hak⟩ := Finset.mem_image.1 (hks i)
    have hr : rank s a = i := by
      have h1 : #({x ∈ s | |x| < |a|}.image abs) = rank s a :=
        Finset.card_image_of_injOn fun x hx y hy hxy =>
          h.abs_injOn (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 hxy
      have h2 : {x ∈ s | |x| < |a|}.image abs = (Finset.Iio i).image k := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Iio]
        constructor
        · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
          have : |x| ∈ Set.range k := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
          obtain ⟨j, hj⟩ := this
          exact ⟨j, k.lt_iff_lt.1 (by rw [hj, ← hak]; exact hlt), hj⟩
        · rintro ⟨j, hj, rfl⟩
          obtain ⟨x, hx, hxk⟩ := Finset.mem_image.1 (hks j)
          exact ⟨x, ⟨hx, by rw [hxk, hak]; exact k.lt_iff_lt.2 hj⟩, hxk⟩
      rw [← h1, h2, Finset.card_image_of_injective _ k.injective, Fin.card_Iio]
    have h0 := h a ha
    rw [hr] at h0
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at h0
    refine ⟨?_, by rw [← hak]; exact abs_pos.2 ha0⟩
    rw [← hak]
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h3 | h3 <;> rw [h3] at h0 ⊢
    · rw [one_mul] at h0 ⊢
      rwa [abs_of_pos h0]
    · rw [abs_of_neg (by linarith)]
      simpa using ha
  refine ⟨k, k.strictMono, fun i => (hmem i).2, ?_⟩
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hmem i).1
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    exact PosForm.injective k.strictMono (fun i => (hmem i).2) hij

theorem posAlternating_iff {V : Type*} {l : V → ℤ} {σ : Finset V} :
    PosAlternating l σ ↔ Set.InjOn l ↑σ ∧ Alt (σ.image l) := by
  constructor
  · intro h
    exact ⟨Finset.card_image_iff.1 h.card_eq, h.alt⟩
  · rintro ⟨h1, h2⟩
    have := h2.posForm
    rwa [Finset.card_image_of_injOn h1] at this

theorem rank_image_neg (s : Finset ℤ) (a : ℤ) : rank (s.image Neg.neg) (-a) = rank s a := by
  unfold rank
  rw [Finset.filter_image, Finset.card_image_of_injective _ neg_injective]
  simp

theorem alt_image_neg {s : Finset ℤ} :
    Alt (s.image Neg.neg) ↔ ∀ a ∈ s, (-1) ^ rank s a * a < 0 := by
  simp only [Alt, Finset.forall_mem_image, rank_image_neg, mul_neg, neg_pos]

theorem rank_insert_self {a : ℤ} {t : Finset ℤ} (h : ∀ x ∈ t, |a| < |x|) :
    rank (insert a t) a = 0 := by
  unfold rank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact lt_irrefl _
  · exact (h x hx).not_gt

theorem rank_insert_of_mem {a b : ℤ} {t : Finset ℤ} (h : ∀ x ∈ t, |a| < |x|) (hb : b ∈ t) :
    rank (insert a t) b = rank t b + 1 := by
  unfold rank
  rw [Finset.filter_insert, ite_eq_left (h b hb), Finset.card_insert_of_notMem]
  intro ha
  exact lt_irrefl _ (h a (Finset.mem_filter.1 ha).1)

theorem alt_insert {a : ℤ} {t : Finset ℤ} (h : ∀ x ∈ t, |a| < |x|) :
    Alt (insert a t) ↔ 0 < a ∧ Alt (t.image Neg.neg) := by
  rw [alt_image_neg]
  constructor
  · intro hA
    refine ⟨?_, fun b hb => ?_⟩
    · have := hA a (Finset.mem_insert_self _ _)
      rwa [rank_insert_self h, pow_zero, one_mul] at this
    · have := hA b (Finset.mem_insert_of_mem hb)
      rw [rank_insert_of_mem h hb, pow_succ] at this
      linarith
  · rintro ⟨h0, hA⟩ b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rwa [rank_insert_self h, pow_zero, one_mul]
    · rw [rank_insert_of_mem h hb, pow_succ]
      linarith [hA b hb]

theorem image_neg_neg (s : Finset ℤ) : (s.image Neg.neg).image Neg.neg = s := by
  rw [Finset.image_image, show (Neg.neg ∘ Neg.neg : ℤ → ℤ) = id from funext neg_neg,
    Finset.image_id]

theorem alt_insert_image_neg {a : ℤ} {t : Finset ℤ} (h : ∀ x ∈ t, |a| < |x|) :
    Alt ((insert a t).image Neg.neg) ↔ a < 0 ∧ Alt t := by
  rw [Finset.image_insert, alt_insert, image_neg_neg, neg_pos]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  rw [abs_neg, abs_neg]
  exact h y hy

open Classical in
/-- The indicator modulo `2` of the positive alternating sets. -/
def ind (s : Finset ℤ) : ZMod 2 := if Alt s then 1 else 0

theorem ind_empty : ind ∅ = 1 := by
  rw [ind, ite_eq_left]
  exact fun a ha => absurd ha (Finset.notMem_empty a)

/-- **The parity count of alternating facets.** For a set `s` of labels without opposite pairs, the
number of positive alternating facets has the parity of the number of signs for which `s` is
alternating. -/
theorem sum_ind_erase (s : Finset ℤ) (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ≠ 0) :
    ∑ a ∈ s, ind (s.erase a) = ind s + ind (s.image Neg.neg) := by
  classical
  induction hn : #s generalizing s with
  | zero =>
    rw [Finset.card_eq_zero] at hn
    subst hn
    simp only [Finset.sum_empty, Finset.image_empty]
    rw [ind_empty]
    decide
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s abs hne
    set t := s.erase a with ht
    have hins : insert a t = s := Finset.insert_erase ha
    have hlt : ∀ x ∈ t, |a| < |x| := fun x hx => by
      have hx' := Finset.mem_erase.1 hx
      refine lt_of_le_of_ne (hmin x hx'.2) fun he => ?_
      rcases abs_eq_abs.1 he with h | h
      · exact hx'.1 h.symm
      · exact hs a ha x hx'.2 (by rw [h]; ring)
    have hat : a ∉ t := Finset.notMem_erase a s
    have hct : #t = n := by rw [ht, Finset.card_erase_of_mem ha, hn, Nat.add_sub_cancel]
    have hneg := ih (t.image Neg.neg) (by
      simp only [Finset.forall_mem_image]
      intro x hx y hy h
      exact hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) (by linarith))
      (by rw [Finset.card_image_of_injective _ neg_injective, hct])
    rw [image_neg_neg, Finset.sum_image neg_injective.injOn] at hneg
    have hfac : ∀ x ∈ t, ind (s.erase x) =
        if 0 < a then ind ((t.image Neg.neg).erase (-x)) else 0 := by
      intro x hx
      have hxa : a ≠ x := fun h => hat (h ▸ hx)
      rw [← hins, Finset.erase_insert_of_ne hxa, ← Finset.image_erase neg_injective]
      have := alt_insert (a := a) (t := t.erase x) fun y hy => hlt y (Finset.mem_of_mem_erase hy)
      unfold ind
      by_cases h0 : 0 < a
      · simp only [this, h0, true_and, ↓reduceIte]
      · simp only [this, h0, false_and, ↓reduceIte]
    rw [← hins, Finset.sum_insert hat, Finset.erase_insert hat, hins,
      Finset.sum_congr rfl hfac, ← hins]
    have e1 := alt_insert hlt
    have e2 := alt_insert_image_neg hlt
    have ha0 : a ≠ 0 := fun h => hs a ha a ha (by rw [h]; rfl)
    rcases lt_or_gt_of_ne ha0 with h0 | h0
    · simp only [not_lt.2 h0.le, ↓reduceIte, Finset.sum_const_zero, add_zero]
      simp only [ind, e1, e2, h0, not_lt.2 h0.le, false_and, true_and, ↓reduceIte, zero_add]
    · simp only [h0, ↓reduceIte]
      rw [hneg]
      simp only [ind, e1, e2, h0, not_lt.2 h0.le, false_and, true_and, ↓reduceIte, add_zero]
      by_cases h1 : Alt t <;> by_cases h2 : Alt (t.image Neg.neg) <;> simp [h1, h2] <;> decide

/-- The number modulo `2` of positive alternating sets in a chain of sets of labels. -/
def altCount : (Finset ℤ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 := Finsupp.linearCombination (ZMod 2) ind

theorem altCount_single (s : Finset ℤ) : altCount (Finsupp.single s 1) = ind s := by
  rw [altCount, Finsupp.linearCombination_single, one_smul]

theorem altCount_bdFace {s : Finset ℤ} (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ≠ 0) :
    altCount (bdFace (ZMod 2) s) = ind s + ind (s.image Neg.neg) := by
  rw [bdFace_zmodTwo, map_sum, ← sum_ind_erase s hs]
  exact Finset.sum_congr rfl fun a _ => altCount_single _

/-! ### Labelings of vertices -/

section Labeling

variable {W : Type*} [LinearOrder W] {S : Set (Finset W)} {ν : W → W} {l : W → ℤ}

/-- The number modulo `2` of the simplices in a chain with positive alternating labels. -/
def count (l : W → ℤ) : (Finset W →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 := altCount ∘ₗ pushTwo l

theorem count_bd (hl : ∀ w, l (ν w) = -l w) (hc : ∀ s ∈ S, ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0)
    {c : Finset W →₀ ZMod 2} (hcS : ∀ s, c s ≠ 0 → s ∈ S) :
    count l (bd (ZMod 2) c) = count l (c + pushTwo ν c) := by
  classical
  have hlin : ∀ s ∈ S, count l (bd (ZMod 2) (Finsupp.single s 1)) =
      count l (Finsupp.single s 1 + pushTwo ν (Finsupp.single s 1)) := by
    intro s hs
    have hcomp : l ∘ ν = Neg.neg ∘ l := funext hl
    simp only [count, LinearMap.comp_apply, map_add]
    rw [← bd_pushTwo, pushTwo_comp, hcomp, ← pushTwo_comp, pushTwo_single, one_smul]
    by_cases hinj : Set.InjOn l ↑s
    · rw [pushFace_of_injOn hinj, bd_single_one, altCount_bdFace, altCount_single, pushTwo_single,
        pushFace_of_injOn neg_injective.injOn, one_smul, altCount_single]
      simp only [Finset.forall_mem_image]
      exact fun v hv w hw => hc s hs v hv w hw
    · rw [pushFace_of_not_injOn hinj]
      simp
  rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : c s = 1 := by
    have := Finsupp.mem_support_iff.1 hs
    generalize c s = a at this
    revert a
    decide
  rw [h1, ← map_add]
  exact hlin s (hcS s (Finsupp.mem_support_iff.1 hs))

/-! ### The descent through the dimensions -/

/-- If `E + νE` is a cycle, `∂E` is invariant. -/
theorem pushTwo_bd_eq {E : Finset W →₀ ZMod 2} (hcyc : bd (ZMod 2) (E + pushTwo ν E) = 0) :
    pushTwo ν (bd (ZMod 2) E) = bd (ZMod 2) E := by
  rw [← bd_pushTwo]
  rw [map_add] at hcyc
  calc bd (ZMod 2) (pushTwo ν E) = bd (ZMod 2) E + bd (ZMod 2) (pushTwo ν E) +
        bd (ZMod 2) E := by
          rw [add_right_comm, DegreeModTwo.add_self_chain, zero_add]
    _ = _ := by rw [hcyc, zero_add]

variable (hν : ∀ w, ν (ν w) = w) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
  (hfix : ∀ s ∈ S, s.Nonempty → s.image ν ≠ s) (hνS : ∀ s ∈ S, s.image ν ∈ S)

include hν hνS in
theorem supp_pushTwo_inv {j : ℕ} {c : Finset W →₀ ZMod 2} (hc : supp (ZMod 2) S j c) :
    supp (ZMod 2) S j (pushTwo ν c) := by
  have hinj : Injective ν := fun a b h => by rw [← hν a, ← hν b, h]
  rw [supp_iff] at hc ⊢
  intro s hs
  rw [DegreeModTwo.pushTwo_apply_inv hν] at hs
  obtain ⟨h1, h2⟩ := hc _ hs
  refine ⟨?_, by rwa [Finset.card_image_of_injective _ hinj] at h2⟩
  have := hνS _ h1
  rwa [DegreeModTwo.image_image_nu hν] at this

include hν hS hfix hνS in
/-- **The descent.** Suppose that the reduced homology of `S` over `ℤ/2` vanishes in the degrees
below `d`. If `E` is a chain of `j`-simplices with `E + νE` a cycle, `j < d`, then the count of
positive alternating simplices in `E + νE` is `1`, or `E + νE = ∂(F + νF)` for some `F`. -/
theorem count_or_exists (hl : ∀ w, l (ν w) = -l w)
    (hc : ∀ s ∈ S, ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0) {d : ℕ}
    (hH : ∀ j < d, HZero (ZMod 2) S j) (j : ℕ) (hj : j < d) (E : Finset W →₀ ZMod 2)
    (hE : supp (ZMod 2) S (j + 1) E) (hcyc : bd (ZMod 2) (E + pushTwo ν E) = 0) :
    count l (E + pushTwo ν E) = 1 ∨ ∃ F, supp (ZMod 2) S (j + 2) F ∧
      E + pushTwo ν E = bd (ZMod 2) (F + pushTwo ν F) := by
  induction j generalizing E with
  | zero =>
    have hES : ∀ s, E s ≠ 0 → s ∈ S := fun s hs => ((supp_iff _).1 hE s hs).1
    have hbS := (supp_iff _).1 (supp_bd (ZMod 2) hS hE)
    have hb : bd (ZMod 2) E = Finsupp.single ∅ (bd (ZMod 2) E ∅) := by
      ext s
      rw [Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · by_contra hne
        exact h (Finset.card_eq_zero.1 (hbS s hne).2).symm
    have hcases : bd (ZMod 2) E ∅ = 0 ∨ bd (ZMod 2) E ∅ = 1 := by
      generalize bd (ZMod 2) E ∅ = a
      revert a
      decide
    rcases hcases with h0 | h1
    · right
      obtain ⟨F, hF, hFE⟩ := hH 0 hj E hE (by rw [hb, h0, Finsupp.single_zero])
      exact ⟨F, hF, by rw [map_add, bd_pushTwo, hFE]⟩
    · left
      rw [← count_bd hl hc hES, hb, h1, count, LinearMap.comp_apply, pushTwo_single,
        pushFace_of_injOn (by simp), one_smul, Finset.image_empty, altCount_single, ind_empty]
  | succ j ih =>
    have hES : ∀ s, E s ≠ 0 → s ∈ S := fun s hs => ((supp_iff _).1 hE s hs).1
    have hbsupp := supp_bd (ZMod 2) hS hE
    have hinv := pushTwo_bd_eq hcyc
    obtain ⟨E', hEE', hE'⟩ := DegreeModTwo.exists_split hν hinv fun s hs => by
      obtain ⟨h1, h2⟩ := (supp_iff _).1 hbsupp s hs
      exact hfix s h1 (Finset.card_pos.1 (by omega))
    have hE's : supp (ZMod 2) S (j + 1) E' :=
      (supp_iff _).2 fun s hs => (supp_iff _).1 hbsupp s (hE' s hs)
    rcases ih (by omega) E' hE's (by rw [← hEE', bd_bd]) with h1 | ⟨F, hF, hFE⟩
    · left
      rw [← count_bd hl hc hES, hEE', h1]
    · right
      have hF' : supp (ZMod 2) S (j + 2) (pushTwo ν F) := supp_pushTwo_inv hν hνS hF
      obtain ⟨G, hG, hGE⟩ := hH (j + 1) hj (E + (F + pushTwo ν F))
        (Submodule.add_mem _ hE (Submodule.add_mem _ hF hF')) (by
          rw [map_add, ← hFE, ← hEE', DegreeModTwo.add_self_chain])
      refine ⟨G, hG, ?_⟩
      rw [map_add, bd_pushTwo, hGE, map_add, map_add, DegreeModTwo.pushTwo_pushTwo hν]
      have h2 := DegreeModTwo.add_self_chain (F + pushTwo ν F)
      calc E + pushTwo ν E = E + pushTwo ν E + ((F + pushTwo ν F) + (F + pushTwo ν F)) := by
            rw [h2, add_zero]
        _ = _ := by abel

end Labeling

/-! ### The lower homology of a triangulated sphere -/

section LowerHomology

variable {W : Type*} [LinearOrder W] {K : AbstractSimplicialComplex W}

/-- The reduced homology in degree `0` of a complex with connected realization vanishes. -/
theorem hZero_zero [Finite W] [PreconnectedSpace K.Realization] :
    HZero (ZMod 2) (DegreeModTwo.cx K) 0 := by
  classical
  have := Fintype.ofFinite W
  intro z hz hbd
  have hzc := (supp_iff _).1 hz
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [supp], by simp [hz0]⟩
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hz0
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (hzc t ht).2
  clear ht
  -- every vertex is homologous to `a`
  have key : ∀ v, ∃ y, supp (ZMod 2) (DegreeModTwo.cx K) 2 y ∧
      bd (ZMod 2) y = Finsupp.single {v} 1 + Finsupp.single {a} 1 := by
    intro v
    have hva : VertexComponents.ofVertex K v = VertexComponents.ofVertex K a := by
      rw [← VertexComponents.component_on_star K (VertexComponents.vertex_mem_star K v),
        ← VertexComponents.component_on_star K (VertexComponents.vertex_mem_star K a)]
      exact (VertexComponents.component_locally_constant K).apply_eq_of_preconnectedSpace _ _
    have hgen := Quot.eqvGen_exact hva
    clear hva
    induction hgen with
    | rel v w h =>
      by_cases hvw : v = w
      · refine ⟨0, by simp [supp], ?_⟩
        rw [hvw, DegreeModTwo.add_self_chain, map_zero]
      · refine ⟨Finsupp.single {v, w} 1, (supp_iff _).2 fun s hs => ?_, ?_⟩
        · rw [Finsupp.single_apply] at hs
          split_ifs at hs with h'
          · rw [← h']
            exact ⟨Or.inr h, Finset.card_pair hvw⟩
          · exact absurd rfl hs
        · rw [bd_single_one, bdFace_zmodTwo, Finset.sum_pair hvw]
          have e1 : ({v, w} : Finset W).erase v = {w} := by
            rw [Finset.erase_insert (by simpa using hvw)]
          have e2 : ({v, w} : Finset W).erase w = {v} := by
            rw [Finset.pair_comm, Finset.erase_insert (by simpa using Ne.symm hvw)]
          rw [e1, e2, add_comm]
    | refl v => exact ⟨0, by simp [supp], by rw [DegreeModTwo.add_self_chain, map_zero]⟩
    | symm v w _ ih =>
      obtain ⟨y, hy, h⟩ := ih
      exact ⟨y, hy, by rw [h, add_comm]⟩
    | trans u v w _ _ ih₁ ih₂ =>
      obtain ⟨y₁, hy₁, h₁⟩ := ih₁
      obtain ⟨y₂, hy₂, h₂⟩ := ih₂
      refine ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, ?_⟩
      have := DegreeModTwo.add_self_chain (Finsupp.single ({v} : Finset W) (1 : ZMod 2))
      calc bd (ZMod 2) (y₁ + y₂) = Finsupp.single {u} 1 + Finsupp.single {w} 1 +
            (Finsupp.single {v} 1 + Finsupp.single {v} 1) := by rw [map_add, h₁, h₂]; abel
        _ = _ := by rw [this, add_zero]
  choose y hy hyb using key
  have h0 : ∑ v, z {v} = 0 := by
    have := congrArg (fun c => c ∅) hbd
    simpa [BallCycles.bd_apply_zmodTwo] using this
  refine ⟨∑ v, z {v} • y v, Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hy v), ?_⟩
  rw [map_sum]
  simp only [map_smul, hyb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h0, zero_smul,
    add_zero]
  ext s
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : #s = 1
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hs
    simp
  · have hzs : z s = 0 := by
      by_contra h
      exact hs (hzc s h).2
    rw [hzs]
    refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
    rintro rfl
    exact hs (Finset.card_singleton v)

variable [Fintype W] {m : ℕ} (h : K.Realization ≃ₜ Sphere (m + 1))

include h in
/-- The reduced homology of a triangulated sphere vanishes below the dimension. -/
theorem hZero_of_lt {j : ℕ} (hj : j < m + 1) : HZero (ZMod 2) (DegreeModTwo.cx K) j := by
  rcases j with _ | j
  · have : PreconnectedSpace K.Realization :=
      h.symm.surjective.denseRange.preconnectedSpace h.symm.continuous
    exact hZero_zero
  classical
  set S := K.toPreAbstractSimplicialComplex
  let e := (vertEmb S).toEmbedding
  have hinj : Function.Injective (Finset.map e) := Finset.map_injective e
  have hz₀ : HZero (ZMod 2) (cxFaces (onVerts S)) (j + 1) := by
    rw [← isZero_singularHomology_iff_hZero]
    let h' := (onVertsHomeomorph (A := K) (S := S) le_rfl).trans ((supportSelfHomeomorph K).trans h)
    refine ((TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne
      (ModuleCat.of (ZMod 2) (ZMod 2)) (E := EuclideanSpace ℝ (Fin (m + 2))) (n := m + 1)
      (k := j + 1) finrank_euclideanSpace_fin (by omega)).of_iso
      ((TauCeti.reducedSingularHomologySuccIso _ j).app _).symm).of_iso ?_
    exact ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (j + 1)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso (TopCat.isoOfHomeo h')
  intro z hz hbd
  have hrange : ↑z.support ⊆ Set.range (Finset.map e) := fun u hu => by
    obtain ⟨hu, -⟩ := (supp_iff _).1 hz u (Finsupp.mem_support_iff.1 hu)
    rcases hu with rfl | hu
    · exact ⟨∅, Finset.map_empty _⟩
    · exact exists_map_eq (S := S) hu
  set z' := Finsupp.comapDomain (Finset.map e) z hinj.injOn
  have hzz : cmap (ZMod 2) (vertEmb S) z' = z := Finsupp.mapDomain_comapDomain _ hinj z hrange
  obtain ⟨y, hy, hyz⟩ := hz₀ z' (by
    rw [supp_iff]
    intro s hs
    obtain ⟨hsS, hsc⟩ := (supp_iff _).1 hz _ hs
    refine ⟨?_, by simpa [e] using hsc⟩
    rcases hsS with h0 | h1
    · exact Or.inl (Finset.map_eq_empty.1 h0)
    · exact Or.inr (mem_onVerts.2 h1)) (by
    apply Finsupp.mapDomain_injective hinj
    change cmap (ZMod 2) (vertEmb S) (bd (ZMod 2) z') = cmap (ZMod 2) (vertEmb S) 0
    rw [← bd_cmap, hzz, hbd, map_zero])
  refine ⟨cmap (ZMod 2) (vertEmb S) y, ?_, by rw [bd_cmap, hyz, hzz]⟩
  rw [supp_iff] at hy ⊢
  intro u hu
  obtain ⟨s, hs, rfl⟩ := exists_of_cmap_ne_zero hu
  obtain ⟨h1, h2⟩ := hy s hs
  refine ⟨?_, by rwa [Finset.card_map]⟩
  rcases h1 with rfl | h1
  · exact Or.inl (Finset.map_empty _)
  · exact Or.inr (mem_onVerts.1 h1)

include h in
/-- A triangulated `S^{m+1}` has a face with `m + 2` vertices. -/
theorem topChain_ne_zero : topChain K (m + 2) ≠ 0 := by
  classical
  set S := K.toPreAbstractSimplicialComplex
  let h' := (onVertsHomeomorph (A := K) (S := S) le_rfl).trans ((supportSelfHomeomorph K).trans h)
  have hH := mt (isZero_singularHomology_iff_hZero (R := ZMod 2) (K := onVerts S) m).2
    (not_isZero h')
  simp only [HZero, not_forall] at hH
  obtain ⟨z, hz, hbd, hnot⟩ := hH
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hnot ⟨0, by simp [supp], by simp⟩
  have hz1 := eq_topChain_of_ne_zero h' hz hbd hz0
  rw [topChain_eq_faceChain]
  change faceChain S (m + 2) ≠ 0
  rw [← cmap_topChain, ← hz1]
  exact fun h0 => hz0 (Finsupp.mapDomain_injective (Finset.map_injective _)
    (h0.trans Finsupp.mapDomain_zero.symm))

end LowerHomology

end Fan

/-! ### Fan's lemma -/

open Fan

/-- The parity of the positive alternating top simplices, for chains. -/
theorem SphereTriangulation.count_topChain {W : Type*} [LinearOrder W] [Fintype W] {d : ℕ}
    (L : SphereTriangulation (d + 1) W) (l : W → ℤ) (hl : ∀ v, l (L.ν v) = -l v)
    (hc : ∀ s ∈ L.K, ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0) :
    count l (topChain L.K (d + 1)) = 1 := by
  classical
  have hν : ∀ w, L.ν (L.ν w) = w := L.nu_nu
  have hinj : Injective L.ν := fun a b h => by rw [← hν a, ← hν b, h]
  have hK : ∀ s ∈ L.K, s.image L.ν ∈ L.K := fun s hs => by convert L.map_faces s hs
  have hfix : ∀ s ∈ DegreeModTwo.cx L.K, s.Nonempty → s.image L.ν ≠ s := by
    rintro s (rfl | hs) hne
    · exact absurd hne (by simp)
    · exact L.image_nu_ne hs hne
  have hνS : ∀ s ∈ DegreeModTwo.cx L.K, s.image L.ν ∈ DegreeModTwo.cx L.K := by
    rintro s (rfl | hs)
    · exact Or.inl (Finset.image_empty _)
    · exact Or.inr (hK s hs)
  have hcS : ∀ s ∈ DegreeModTwo.cx L.K, ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0 := by
    rintro s (rfl | hs)
    · simp
    · exact hc s hs
  have hinv : pushTwo L.ν (topChain L.K (d + 1)) = topChain L.K (d + 1) := by
    ext s
    have hiff : s.image L.ν ∈ L.K ↔ s ∈ L.K :=
      ⟨fun hs => DegreeModTwo.image_image_nu hν s ▸ hK _ hs, hK s⟩
    rw [DegreeModTwo.pushTwo_apply_inv hν, topChain_apply, topChain_apply,
      Finset.card_image_of_injective _ hinj]
    simp only [hiff]
  have hsupp : supp (ZMod 2) (DegreeModTwo.cx L.K) (d + 1) (topChain L.K (d + 1)) := by
    rw [supp_iff]
    intro s hs
    rw [topChain_apply] at hs
    split_ifs at hs with h
    · exact ⟨Or.inr h.1, h.2⟩
    · exact absurd rfl hs
  rcases d with _ | m
  · -- `S⁰`: the complex has the two vertices `v` and `ν v`
    obtain ⟨p⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    have hne : (L.h.symm p).1.support.Nonempty :=
      (L.K.isRelLowerSet_faces (support_mem L.K (L.h.symm p))).1
    obtain ⟨v, -⟩ := hne
    have hvv : v ≠ L.ν v := (L.nu_ne v).symm
    have huniv : ∀ x, x = v ∨ x = L.ν v := fun x => by
      have hsub : ({v, L.ν v} : Finset W) = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
          rw [Finset.card_pair hvv]
          exact DegreeModTwo.card_le_two L))
      have hx := Finset.mem_univ x
      rw [← hsub] at hx
      simpa using hx
    have hz : topChain L.K (0 + 1) =
        Finsupp.single {v} 1 + pushTwo L.ν (Finsupp.single {v} 1) := by
      rw [pushTwo_single, pushFace_of_injOn (by simp), one_smul, Finset.image_singleton]
      ext s
      rw [topChain_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hs : #s = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hs
        rcases huniv x with rfl | rfl
        · simp [L.nu_ne, show {x} ∈ L.K from L.K.singleton_mem x]
        · simp [hvv, show {L.ν v} ∈ L.K from L.K.singleton_mem _]
      · have h1 : ({v} : Finset W) ≠ s := by rintro rfl; simp at hs
        have h2 : ({L.ν v} : Finset W) ≠ s := by rintro rfl; simp at hs
        simp [hs, h1, h2]
    rw [hz, ← count_bd (S := DegreeModTwo.cx L.K) hl hcS, bd_single_one, bdFace_zmodTwo,
      Finset.sum_singleton, Finset.erase_singleton, count, LinearMap.comp_apply, pushTwo_single,
      pushFace_of_injOn (by simp), one_smul, Finset.image_empty, altCount_single, ind_empty]
    intro s hs
    rw [Finsupp.single_apply] at hs
    split_ifs at hs with h
    · exact h ▸ Or.inr (L.K.singleton_mem v)
    · exact absurd rfl hs
  obtain ⟨E, hE, hEs⟩ := DegreeModTwo.exists_split hν hinv fun s hs => by
    obtain ⟨h1, h2⟩ := (supp_iff _).1 hsupp s hs
    exact hfix s h1 (Finset.card_pos.1 (by omega))
  have hEsupp : supp (ZMod 2) (DegreeModTwo.cx L.K) (m + 2) E :=
    (supp_iff _).2 fun s hs => (supp_iff _).1 hsupp s (hEs s hs)
  have hES : ∀ s, E s ≠ 0 → s ∈ DegreeModTwo.cx L.K :=
    fun s hs => ((supp_iff _).1 hEsupp s hs).1
  have hcx := DegreeModTwo.cx_down L.K
  have hbsupp := supp_bd (ZMod 2) hcx hEsupp
  have hcyc : bd (ZMod 2) (E + pushTwo L.ν E) = 0 := by
    rw [← hE]
    exact bd_topChain L.h
  have hbinv := pushTwo_bd_eq hcyc
  obtain ⟨E', hEE', hE'⟩ := DegreeModTwo.exists_split hν hbinv fun s hs => by
    obtain ⟨h1, h2⟩ := (supp_iff _).1 hbsupp s hs
    exact hfix s h1 (Finset.card_pos.1 (by omega))
  have hE's : supp (ZMod 2) (DegreeModTwo.cx L.K) (m + 1) E' :=
    (supp_iff _).2 fun s hs => (supp_iff _).1 hbsupp s (hE' s hs)
  rcases count_or_exists hν hcx hfix hνS hl hcS (fun j hj => hZero_of_lt L.h hj) m
    (Nat.lt_succ_self m) E' hE's (by rw [← hEE', bd_bd]) with h1 | ⟨F, hF, hFE⟩
  · rw [hE, ← count_bd hl hcS hES, hEE', h1]
  exfalso
  have hZs : supp (ZMod 2) (DegreeModTwo.cx L.K) (m + 2) (E + (F + pushTwo L.ν F)) :=
    Submodule.add_mem _ hEsupp (Submodule.add_mem _ hF (supp_pushTwo_inv hν hνS hF))
  have hZ : pushTwo L.ν (E + (F + pushTwo L.ν F)) = E + (F + pushTwo L.ν F) := by
    rcases eq_zero_or_eq_topChain L.h ((supp_iff _).2 fun s hs => by
        obtain ⟨h1, h2⟩ := (supp_iff _).1 hZs s hs
        rcases h1 with h1 | h1
        · simp [h1] at h2
        · exact ⟨h1, h2⟩) (by
        rw [map_add, ← hFE, ← hEE', DegreeModTwo.add_self_chain]) with h0 | h1
    · rw [h0, map_zero]
    · rw [h1]
      exact hinv
  have hEinv : pushTwo L.ν E = E := by
    rw [map_add, map_add, DegreeModTwo.pushTwo_pushTwo hν, add_comm (pushTwo L.ν F) F] at hZ
    exact add_right_cancel hZ
  refine topChain_ne_zero L.h ?_
  rw [hE, hEinv, DegreeModTwo.add_self_chain]

namespace CSTriangulation

variable {d : ℕ} {V : Type*} (T : CSTriangulation d V) (l : V → ℤ)

/-- **Ky Fan's combinatorial lemma** (K. Fan, *A generalization of Tucker's combinatorial lemma with
topological applications*, Ann. of Math. 56 (1952), 431–437; T. Prescott and F. E. Su,
arXiv:math/0310444, Theorem 1) for every centrally symmetric triangulation of `Sᵈ`: if the vertices
have nonzero integer labels, opposite at antipodal vertices, and no edge has opposite labels, then
the number of `d`-simplices with labels `{k₀, -k₁, k₂, …, (-1)ᵈ k_d}`, `0 < k₀ < ⋯ < k_d`, is odd.
Fan states this for barycentric subdivisions of the octahedral triangulation, Prescott and Su for
triangulations aligned with a flag of hemispheres. -/
theorem odd_ncard_posAlternating [DecidableEq V] (hl : ∀ v, l (T.ι v) = -l v) (h0 : ∀ v, l v ≠ 0)
    (hc : ∀ v w, v ≠ w → {v, w} ∈ T.K → l v + l w ≠ 0) :
    Odd {σ | σ ∈ T.K ∧ #σ = d + 1 ∧ PosAlternating l σ}.ncard := by
  classical
  have := T.finite_vertices
  let := Fintype.ofFinite V
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hc' : ∀ s ∈ T.K, ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0 := by
    intro s hs v hv w hw
    by_cases hvw : v = w
    · rw [← hvw]
      have := h0 v
      omega
    · refine hc v w hvw ((T.K.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _))
      exact Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)
  have key := (SphereTriangulation.ofCSTriangulation T).count_topChain l hl hc'
  refine ZMod.natCast_eq_one_iff_odd.1 ?_
  rw [← key]
  have hset : {σ | σ ∈ T.K ∧ #σ = d + 1 ∧ PosAlternating l σ} =
      ↑((topChain T.K (d + 1)).support.filter fun s => PosAlternating l s) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finsupp.mem_support_iff, topChain_apply,
      ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, and_assoc]
  change _ = count l (topChain T.K (d + 1))
  rw [hset, Set.ncard_coe_finset]
  conv_rhs => rw [← Finsupp.sum_single (topChain T.K (d + 1))]
  rw [Finsupp.sum, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : topChain T.K (d + 1) s = 1 := by
    rw [Finsupp.mem_support_iff, topChain_apply] at hs
    rw [topChain_apply]
    split_ifs at hs ⊢
    · rfl
    · exact absurd rfl hs
  rw [h1, count, LinearMap.comp_apply, pushTwo_single, one_smul]
  by_cases hinj : Set.InjOn l ↑s
  · rw [pushFace_of_injOn hinj, altCount_single, ind]
    simp [posAlternating_iff, hinj]
  · rw [pushFace_of_not_injOn hinj, map_zero]
    simp [posAlternating_iff, hinj]

/-- As many `d`-simplices have positive alternating as have negative alternating labels. -/
theorem ncard_negAlternating_eq (hl : ∀ v, l (T.ι v) = -l v) :
    {σ | σ ∈ T.K ∧ #σ = d + 1 ∧ PosAlternating (fun v => -l v) σ}.ncard =
      {σ | σ ∈ T.K ∧ #σ = d + 1 ∧ PosAlternating l σ}.ncard := by
  classical
  let L := SphereTriangulation.ofCSTriangulation T
  have hν : ∀ w, L.ν (L.ν w) = w := L.nu_nu
  have hinj : Injective L.ν := fun a b h => by rw [← hν a, ← hν b, h]
  have hK : ∀ s ∈ T.K, s.image L.ν ∈ T.K := fun s hs =>
    (by convert L.map_faces s hs : s.image L.ν ∈ L.K)
  have himg : ∀ (l' : V → ℤ), (∀ v, l' (L.ν v) = -l' v) → ∀ s : Finset V,
      PosAlternating l' s → PosAlternating (fun v => -l' v) (s.image L.ν) := by
    intro l' hl' s hs
    unfold PosAlternating at hs ⊢
    rw [Finset.card_image_of_injective _ hinj, Finset.image_image]
    have : (fun v => -l' v) ∘ L.ν = l' := funext fun v => by simp [hl']
    rwa [this]
  refine Set.ncard_congr (fun s _ => s.image L.ν) ?_ ?_ ?_
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨hK s h1, by rwa [Finset.card_image_of_injective _ hinj], ?_⟩
    have := himg (fun v => -l v) (fun v => by rw [show l (L.ν v) = -l v from hl v]) s h3
    simpa using this
  · intro s t _ _ h
    exact Finset.image_injective hinj h
  · rintro s ⟨h1, h2, h3⟩
    refine ⟨s.image L.ν, ⟨hK s h1, by rwa [Finset.card_image_of_injective _ hinj],
      himg l hl s h3⟩, ?_⟩
    rw [Finset.image_image, show L.ν ∘ L.ν = id from funext hν, Finset.image_id]

/-- **Ky Fan's combinatorial lemma**, the bound on the number of labels: a centrally symmetric
triangulation of `Sᵈ` with labels among `±1, …, ±m`, opposite at antipodal vertices and without an
edge with opposite labels, has `m ≥ d + 1`. -/
theorem succ_le_of_labels [DecidableEq V] {m : ℕ} (hl : ∀ v, l (T.ι v) = -l v)
    (h0 : ∀ v, l v ≠ 0) (hm : ∀ v, |l v| ≤ m)
    (hc : ∀ v w, v ≠ w → {v, w} ∈ T.K → l v + l w ≠ 0) : d + 1 ≤ m := by
  obtain ⟨σ, -, hσ, k, hk, hpos, hkσ⟩ := Set.nonempty_of_ncard_ne_zero
    (T.odd_ncard_posAlternating l hl h0 hc).pos.ne'
  have hle : ∀ i, k i ∈ Finset.Icc (1 : ℤ) m := fun i => by
    have h1 : (-1) ^ (i : ℕ) * k i ∈ σ.image l := by
      rw [hkσ]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h1
    have h2 := hm v
    rw [hv, PosForm.abs_eq hpos] at h2
    exact Finset.mem_Icc.2 ⟨hpos i, h2⟩
  have := Finset.card_le_card_of_injOn (s := Finset.univ) k (fun i _ => hle i) hk.injective.injOn
  simpa [hσ] using this

/-- **Tucker's lemma** for every centrally symmetric triangulation of `Sᵈ` (T. Prescott and
F. E. Su, arXiv:math/0310444, Theorem 2, for triangulations aligned with a flag of hemispheres): if
the vertices have labels among `±1, …, ±d`, opposite at antipodal vertices, then some edge has
opposite labels. -/
theorem exists_complementary_edge [DecidableEq V] (hl : ∀ v, l (T.ι v) = -l v)
    (h0 : ∀ v, l v ≠ 0) (hd : ∀ v, |l v| ≤ d) :
    ∃ v w, v ≠ w ∧ {v, w} ∈ T.K ∧ l v + l w = 0 := by
  by_contra! hno
  have := T.succ_le_of_labels l hl h0 hd hno
  omega

end CSTriangulation

end TopComb
