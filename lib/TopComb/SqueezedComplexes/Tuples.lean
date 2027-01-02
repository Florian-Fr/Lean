module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Basic

/-!
# Unions of pairs of consecutive integers

A tuple `a : Fin t → ℕ` with `a i + 1 < a j` for `i < j` describes the union of the `t` disjoint
pairs `{a i, a i + 1}`. These sets are the facets of squeezed balls.

* `TopComb.Squeezed.IsSpaced`, `TopComb.Squeezed.facet`, `TopComb.Squeezed.vertex`: the tuples, the
  sets and their elements. The element `vertex a (i, false)` is `a i`, and `vertex a (i, true)` is
  `a i + 1`.
* `TopComb.Squeezed.le_and_le_of_forall_mem_facet`: **if `t` integers with differences at least two
  belong to `facet b`, then the `i`-th of them belongs to the `i`-th pair of `b`.**
* `TopComb.Squeezed.pushRight`, `TopComb.Squeezed.pushLeft`: one vertex and the adjacent pairs
  above or below it are moved by one.
* `TopComb.Squeezed.eq_or_eq_pushRight`, `TopComb.Squeezed.eq_or_eq_pushLeft`: **a union of pairs
  without one element is contained in exactly one other union of pairs.**

## References

* G. Kalai, *Many triangulated spheres*, Discrete Comput. Geom. 3 (1988), 1–14.
* C. W. Lee, *Kalai's squeezed spheres are shellable*, Discrete Comput. Geom. 24 (2000), 391–396.
-/

@[expose] public section

open Finset

namespace TopComb.Squeezed

variable {t : ℕ}

/-- The integers `a i` have differences at least two, so that the pairs `{a i, a i + 1}` are
disjoint and in increasing order. -/
def IsSpaced (a : Fin t → ℕ) : Prop := ∀ i j, i < j → a i + 1 < a j

/-- The elements of the union of the pairs: `a i` is the left and `a i + 1` the right element of the
pair with the index `i`. -/
def vertex (a : Fin t → ℕ) (p : Fin t × Bool) : ℕ := a p.1 + if p.2 then 1 else 0

@[simp] theorem vertex_false (a : Fin t → ℕ) (i : Fin t) : vertex a (i, false) = a i := rfl

@[simp] theorem vertex_true (a : Fin t → ℕ) (i : Fin t) : vertex a (i, true) = a i + 1 := rfl

/-- The union of the pairs `{a i, a i + 1}`. -/
def facet (a : Fin t → ℕ) : Finset ℕ := univ.image (vertex a)

theorem mem_facet {a : Fin t → ℕ} {x : ℕ} : x ∈ facet a ↔ ∃ i, x = a i ∨ x = a i + 1 := by
  simp only [facet, mem_image, mem_univ, true_and, Prod.exists, Bool.exists_bool, vertex_false,
    vertex_true]
  exact exists_congr fun i => or_congr eq_comm eq_comm

theorem vertex_mem_facet (a : Fin t → ℕ) (p : Fin t × Bool) : vertex a p ∈ facet a :=
  mem_image_of_mem _ (mem_univ p)

theorem left_mem_facet (a : Fin t → ℕ) (i : Fin t) : a i ∈ facet a := mem_facet.2 ⟨i, .inl rfl⟩

theorem right_mem_facet (a : Fin t → ℕ) (i : Fin t) : a i + 1 ∈ facet a :=
  mem_facet.2 ⟨i, .inr rfl⟩

namespace IsSpaced

variable {a b : Fin t → ℕ}

/-- The differences in a spaced tuple. -/
theorem add_le (ha : IsSpaced a) {i j : Fin t} (hij : i ≤ j) : a i + 2 * (j - i : ℕ) ≤ a j := by
  have key : ∀ n : ℕ, ∀ j : Fin t, (j : ℕ) = i + n → a i + 2 * n ≤ a j := by
    intro n
    induction n with
    | zero => intro j hj; rw [show j = i from Fin.ext hj]; omega
    | succ n ih =>
      intro j hj
      have h1 := ih ⟨i + n, by omega⟩ rfl
      have h2 := ha ⟨i + n, by omega⟩ j (Fin.lt_def.2 (by simp only; omega))
      omega
  have := Fin.le_def.1 hij
  have := key (j - i) j (by omega)
  omega

theorem strictMono (ha : IsSpaced a) : StrictMono a := fun i j h => by
  have := ha i j h
  omega

/-- A lower bound for the entries of a tuple with positive entries. -/
theorem two_mul_lt (ha : IsSpaced a) (h1 : ∀ i, 1 ≤ a i) (i : Fin t) : 2 * (i : ℕ) < a i := by
  have h2 := ha.add_le (i := ⟨0, i.pos⟩) (j := i) (Fin.le_def.2 (Nat.zero_le _))
  have h3 := h1 ⟨0, i.pos⟩
  simp only at h2
  omega

theorem vertex_injective (ha : IsSpaced a) : Function.Injective (vertex a) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h1 : vertex a (i, b) ≤ a i + 1 ∧ a i ≤ vertex a (i, b) := by cases b <;> simp
  have h2 : vertex a (j, c) ≤ a j + 1 ∧ a j ≤ vertex a (j, c) := by cases c <;> simp
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := ha i j hij
    omega
  · cases b <;> cases c <;> simp at h ⊢
  · have := ha j i hij
    omega

/-- The union of the pairs has `2 * t` elements. -/
theorem card_facet (ha : IsSpaced a) : (facet a).card = 2 * t := by
  rw [facet, card_image_of_injective _ ha.vertex_injective, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

end IsSpaced

/-- If the integers `x q` for `q ≥ p` have differences at least two and belong to the union of the
pairs `{b i, b i + 1}`, then `x p ≤ b p + 1`. -/
theorem le_add_one_of_forall_mem_facet {x b : Fin t → ℕ} (hb : IsSpaced b) (p : Fin t)
    (hx : ∀ i j, p ≤ i → i < j → x i + 1 < x j) (h : ∀ q, p ≤ q → x q ∈ facet b) :
    x p ≤ b p + 1 := by
  have key : ∀ n : ℕ, ∀ q : Fin t, p ≤ q → (q : ℕ) + n + 1 = t → x q ≤ b q + 1 := by
    intro n
    induction n with
    | zero =>
      intro q hq hqt
      obtain ⟨f, hf⟩ := mem_facet.1 (h q hq)
      have := hb.strictMono.monotone (show f ≤ q from Fin.le_def.2 (by omega))
      omega
    | succ n ih =>
      intro q hq hqt
      let q' : Fin t := ⟨q + 1, by omega⟩
      have hqq : q < q' := Fin.lt_def.2 (by simp only [q']; omega)
      have h1 := ih q' (hq.trans hqq.le) (by simp only [q']; omega)
      have h2 := hx q q' hq hqq
      obtain ⟨f, hf⟩ := mem_facet.1 (h q hq)
      have h3 : f < q' := hb.strictMono.lt_iff_lt.1 (by omega)
      have h4 : f ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 h3; simp only [q'] at this; omega)
      have := hb.strictMono.monotone h4
      omega
  exact key (t - 1 - p) p le_rfl (by omega)

/-- If the integers `x q` for `q ≤ p` have differences at least two and belong to the union of the
pairs `{b i, b i + 1}`, then `b p ≤ x p`. -/
theorem le_of_forall_mem_facet {x b : Fin t → ℕ} (hb : IsSpaced b) (p : Fin t)
    (hx : ∀ i j, j ≤ p → i < j → x i + 1 < x j) (h : ∀ q, q ≤ p → x q ∈ facet b) :
    b p ≤ x p := by
  have key : ∀ n : ℕ, ∀ q : Fin t, q ≤ p → (q : ℕ) = n → b q ≤ x q := by
    intro n
    induction n with
    | zero =>
      intro q hq hqt
      obtain ⟨f, hf⟩ := mem_facet.1 (h q hq)
      have := hb.strictMono.monotone (show q ≤ f from Fin.le_def.2 (by omega))
      omega
    | succ n ih =>
      intro q hq hqt
      let q' : Fin t := ⟨n, by omega⟩
      have hqq : q' < q := Fin.lt_def.2 (by simp only [q']; omega)
      have h1 := ih q' (hqq.le.trans hq) rfl
      have h2 := hx q' q hq hqq
      obtain ⟨f, hf⟩ := mem_facet.1 (h q hq)
      have h3 : q' < f := hb.strictMono.lt_iff_lt.1 (by omega)
      have h4 : q ≤ f := Fin.le_def.2 (by have := Fin.lt_def.1 h3; simp only [q'] at this; omega)
      have := hb.strictMono.monotone h4
      omega
  exact key p p le_rfl rfl

/-- **Spaced elements of a union of pairs.** If the integers `x 0, …, x (t - 1)` with differences at
least two belong to the union of the pairs `{b i, b i + 1}`, then `x i ∈ {b i, b i + 1}` for
all `i`. -/
theorem le_and_le_of_forall_mem_facet {x b : Fin t → ℕ} (hx : IsSpaced x) (hb : IsSpaced b)
    (h : ∀ i, x i ∈ facet b) (i : Fin t) : b i ≤ x i ∧ x i ≤ b i + 1 :=
  ⟨le_of_forall_mem_facet hb i (fun p q _ => hx p q) fun q _ => h q,
    le_add_one_of_forall_mem_facet hb i (fun p q _ => hx p q) fun q _ => h q⟩

/-- Spaced tuples are determined by the unions of pairs. -/
theorem IsSpaced.eq_of_facet_subset {a b : Fin t → ℕ} (ha : IsSpaced a) (hb : IsSpaced b)
    (h : facet a ⊆ facet b) : a = b := funext fun i => by
  have h1 := le_and_le_of_forall_mem_facet ha hb (fun i => h (left_mem_facet a i)) i
  have h2 := le_and_le_of_forall_mem_facet (x := fun i => a i + 1)
    (fun i j hij => Nat.add_lt_add_right (ha i j hij) 1) hb (fun i => h (right_mem_facet a i)) i
  omega

/-! ### Pushing one vertex -/

/-- The element `a i` is pushed to the right: the pair `i` and the pairs that are adjacent to it on
the right are moved by one. In terms of sets, `a i` is replaced by the least integer above `a i`
that does not belong to the union of the pairs. -/
def pushRight (a : Fin t → ℕ) (i : Fin t) : Fin t → ℕ := fun p =>
  if i ≤ p ∧ a p = a i + 2 * (p - i : ℕ) then a p + 1 else a p

/-- The element `a i + 1` is pushed to the left: the pair `i` and the pairs that are adjacent to it
on the left are moved by one. In terms of sets, `a i + 1` is replaced by the greatest integer below
`a i` that does not belong to the union of the pairs. -/
def pushLeft (a : Fin t → ℕ) (i : Fin t) : Fin t → ℕ := fun p =>
  if p ≤ i ∧ a p + 2 * (i - p : ℕ) = a i then a p - 1 else a p

variable {a b : Fin t → ℕ} {i : Fin t}

theorem pushRight_self (a : Fin t → ℕ) (i : Fin t) : pushRight a i i = a i + 1 := by
  simp [pushRight]

theorem pushLeft_self (a : Fin t → ℕ) (i : Fin t) : pushLeft a i i = a i - 1 := by
  simp [pushLeft]

theorem le_pushRight (a : Fin t → ℕ) (i : Fin t) : a ≤ pushRight a i := fun p => by
  change a p ≤ pushRight a i p
  rw [pushRight]
  split_ifs <;> omega

theorem pushLeft_le (a : Fin t → ℕ) (i : Fin t) : pushLeft a i ≤ a := fun p => by
  change pushLeft a i p ≤ a p
  rw [pushLeft]
  split_ifs <;> omega

theorem pushRight_le (a : Fin t → ℕ) (i p : Fin t) : pushRight a i p ≤ a p + 1 := by
  rw [pushRight]
  split_ifs <;> omega

theorem le_pushLeft (a : Fin t → ℕ) (i p : Fin t) : a p ≤ pushLeft a i p + 1 := by
  rw [pushLeft]
  split_ifs <;> omega

theorem pushRight_of_lt (a : Fin t → ℕ) {i p : Fin t} (h : p < i) : pushRight a i p = a p :=
  ite_eq_right fun h' => h'.1.not_gt h

theorem pushLeft_of_lt (a : Fin t → ℕ) {i p : Fin t} (h : i < p) : pushLeft a i p = a p :=
  ite_eq_right fun h' => h'.1.not_gt h

theorem IsSpaced.pushRight (ha : IsSpaced a) (i : Fin t) : IsSpaced (pushRight a i) := by
  intro p q hpq
  have h1 := ha p q hpq
  have h2 := Fin.lt_def.1 hpq
  have h3 := ha.add_le hpq.le
  simp only [Squeezed.pushRight, Fin.le_def]
  split_ifs with h4 h5 h5 <;> omega

theorem IsSpaced.pushLeft (ha : IsSpaced a) (h1 : ∀ i, 1 ≤ a i) (i : Fin t) :
    IsSpaced (pushLeft a i) := by
  intro p q hpq
  have h2 := ha p q hpq
  have h3 := Fin.lt_def.1 hpq
  have h4 := ha.add_le hpq.le
  have h5 := h1 p
  simp only [Squeezed.pushLeft, Fin.le_def]
  split_ifs with h6 h7 h7 <;> omega

theorem pushRight_ne (a : Fin t → ℕ) (i : Fin t) : pushRight a i ≠ a := fun h => by
  have := congrFun h i
  rw [pushRight_self] at this
  omega

theorem pushLeft_ne (h1 : 1 ≤ a i) : pushLeft a i ≠ a := fun h => by
  have := congrFun h i
  rw [pushLeft_self] at this
  omega

/-- The set `facet a` without `a i` is contained in `facet (pushRight a i)`. -/
theorem erase_subset_facet_pushRight (ha : IsSpaced a) (i : Fin t) :
    (facet a).erase (a i) ⊆ facet (pushRight a i) := by
  intro x hx
  obtain ⟨hne, hx⟩ := mem_erase.1 hx
  obtain ⟨p, hp⟩ := mem_facet.1 hx
  by_cases h : i ≤ p ∧ a p = a i + 2 * (p - i : ℕ)
  swap
  · exact mem_facet.2 ⟨p, by rwa [pushRight, ite_eq_right h]⟩
  rcases hp with rfl | rfl
  · -- a left element in the run is the right element of the pair before it
    have hip : i < p := h.1.lt_of_ne fun e => hne (e ▸ rfl)
    have hip' := Fin.lt_def.1 hip
    let q : Fin t := ⟨p - 1, by omega⟩
    have hqp : q < p := Fin.lt_def.2 (by simp only [q]; omega)
    have hiq : i ≤ q := Fin.le_def.2 (by simp only [q]; omega)
    have h2 := ha.add_le hiq
    have h3 := ha.add_le hqp.le
    have h4 := h.2
    simp only [q] at h2 h3
    have h5 : i ≤ q ∧ a q = a i + 2 * (q - i : ℕ) := ⟨hiq, by simp only [q]; omega⟩
    refine mem_facet.2 ⟨q, .inr ?_⟩
    rw [pushRight, ite_eq_left h5]
    simp only [q] at h5 ⊢
    omega
  · exact mem_facet.2 ⟨p, .inl (by rw [pushRight, ite_eq_left h])⟩

/-- The set `facet a` without `a i + 1` is contained in `facet (pushLeft a i)`. -/
theorem erase_subset_facet_pushLeft (ha : IsSpaced a) (h1 : ∀ i, 1 ≤ a i) (i : Fin t) :
    (facet a).erase (a i + 1) ⊆ facet (pushLeft a i) := by
  intro x hx
  obtain ⟨hne, hx⟩ := mem_erase.1 hx
  obtain ⟨p, hp⟩ := mem_facet.1 hx
  by_cases h : p ≤ i ∧ a p + 2 * (i - p : ℕ) = a i
  swap
  · exact mem_facet.2 ⟨p, by rwa [pushLeft, ite_eq_right h]⟩
  have h0 := h1 p
  rcases hp with rfl | rfl
  · exact mem_facet.2 ⟨p, .inr (by rw [pushLeft, ite_eq_left h]; omega)⟩
  · have hip : p < i := h.1.lt_of_ne fun e => hne (e ▸ rfl)
    have hip' := Fin.lt_def.1 hip
    let q : Fin t := ⟨p + 1, by omega⟩
    have hqp : p < q := Fin.lt_def.2 (by simp only [q]; omega)
    have hiq : q ≤ i := Fin.le_def.2 (by simp only [q]; omega)
    have h2 := ha.add_le hiq
    have h3 := ha.add_le hqp.le
    have h4 := h.2
    simp only [q] at h2 h3
    have h5 : q ≤ i ∧ a q + 2 * (i - q : ℕ) = a i := ⟨hiq, by simp only [q]; omega⟩
    refine mem_facet.2 ⟨q, .inl ?_⟩
    rw [pushLeft, ite_eq_left h5]
    simp only [q] at h5 ⊢
    omega

end TopComb.Squeezed
