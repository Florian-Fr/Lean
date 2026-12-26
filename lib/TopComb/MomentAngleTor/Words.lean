module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# Words in letters that commute up to homotopy

Let `T` be a differential graded algebra with elements `u i` of degree one and `v i = d (u i)` of
degree two, such that the letters commute up to sign and up to homotopies `hvv`, `huv`, `hvu`, `huu`
(for singular cochains these are cup-one products). For a list `L` of distinct indices and a set `ρ`
let `word L ρ` be the ordered product of the letters `v i` for `i ∈ ρ` and `u i` for `i ∉ ρ`, with
the sign of the permutation that sorts the letters `u i`. The differential of the words of `L` is
given by a formula that depends only on the set of the elements of `L`, and the words of two lists
with the same elements are homotopic.

## Main definitions and statements

* `TopComb.MomentAngleTor.low x S`: the sign `(-1)^k`, where `k` is the number of `j ∈ S`, `j < x`.
* `TopComb.MomentAngleTor.LetterSystem`: the letters and the homotopies.
* `TopComb.MomentAngleTor.LetterSystem.d_word`: the differential of the words.
* `TopComb.MomentAngleTor.LetterSystem.exists_homotopy_of_perm`: independence of the order.
* `TopComb.MomentAngleTor.LetterSystem.word_append`: products of words.
-/

@[expose] public section

namespace TopComb.MomentAngleTor

open Finset

variable {ι : Type*} [LinearOrder ι] (R : Type*) [CommRing R]

/-! ### Signs -/

/-- The sign `(-1)^k`, where `k` is the number of the elements of `S` that are smaller than `x`. -/
def low (x : ι) (S : Finset ι) : R := (-1) ^ #{j ∈ S | j < x}

theorem low_empty (x : ι) : low R x ∅ = 1 := by simp [low]

theorem low_mul_self (x : ι) (S : Finset ι) : low R x S * low R x S = 1 := by
  rw [low, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

theorem low_union (x : ι) {S S' : Finset ι} (h : Disjoint S S') :
    low R x (S ∪ S') = low R x S * low R x S' := by
  rw [low, low, low, ← pow_add, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem low_insert (x : ι) {y : ι} {S : Finset ι} (h : y ∉ S) :
    low R x (insert y S) = (if y < x then -1 else 1) * low R x S := by
  rw [low, low, filter_insert]
  split_ifs with hy
  · rw [card_insert_of_notMem fun h' => h (mem_filter.mp h').1, pow_succ']
  · rw [one_mul]

/-- The two orders of removing two elements give opposite signs. -/
theorem low_mul_low {x y : ι} (hxy : x ≠ y) {S : Finset ι} (hx : x ∉ S) (hy : y ∉ S) :
    low R x (insert y S) * low R y S = -(low R y (insert x S) * low R x S) := by
  rw [low_insert R x hy, low_insert R y hx]
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [ite_eq_right h.asymm, ite_eq_left h]
    ring
  · rw [ite_eq_left h, ite_eq_right h.asymm]
    ring

/-- The sign for moving the letters of `B` in front of the letters of `A`. -/
def swapSign (A B : Finset ι) : R := ∏ i ∈ A, low R i B

theorem swapSign_insert {x : ι} {A : Finset ι} (hx : x ∉ A) (B : Finset ι) :
    swapSign R (insert x A) B = low R x B * swapSign R A B := prod_insert hx

/-! ### The differential on families -/

section Families

variable {R} {T : Type*} [AddCommGroup T] [Module R T]

variable (R) in
/-- The combinatorial differential of a family `E` of elements that is indexed by the finite sets:
the sum of the `± E (ρ ∪ {i})` over `i ∈ J ∖ ρ`. -/
def famDiff (J : Finset ι) (E : Finset ι → T) (ρ : Finset ι) : T :=
  ∑ i ∈ J \ ρ, low R i (J \ ρ) • E (insert i ρ)

variable (R) in
/-- The family with the values `P ρ` if `x ∈ ρ` and `± Q ρ` if `x ∉ ρ`. -/
def consFam (x : ι) (M : Finset ι) (P Q : Finset ι → T) (ρ : Finset ι) : T :=
  if x ∈ ρ then P ρ else low R x (M \ ρ) • Q ρ

theorem consFam_of_mem {x : ι} (M : Finset ι) (P Q : Finset ι → T) {ρ : Finset ι} (h : x ∈ ρ) :
    consFam R x M P Q ρ = P ρ := ite_eq_left h

theorem consFam_of_notMem {x : ι} (M : Finset ι) (P Q : Finset ι → T) {ρ : Finset ι}
    (h : x ∉ ρ) : consFam R x M P Q ρ = low R x (M \ ρ) • Q ρ := ite_eq_right h

theorem consFam_insert {x y : ι} (hxy : y ≠ x) {M : Finset ι} (hy : y ∉ M) {P Q : Finset ι → T}
    (hP : ∀ ρ, P (insert y ρ) = P ρ) (hQ : ∀ ρ, Q (insert y ρ) = Q ρ) (ρ : Finset ι) :
    consFam R x M P Q (insert y ρ) = consFam R x M P Q ρ := by
  have h : x ∈ insert y ρ ↔ x ∈ ρ := by simp [hxy.symm]
  have h' : M \ insert y ρ = M \ ρ := by
    ext i
    simp only [mem_sdiff, mem_insert, not_or]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hy (e ▸ h.1), h.2⟩⟩
  rw [consFam, consFam, h', hP, hQ]
  exact if_congr h rfl rfl

theorem famDiff_mul_left {A : Type*} [Ring A] [Algebra R A] (J : Finset ι) (a : A)
    (E : Finset ι → A) (ρ : Finset ι) :
    famDiff R J (fun ρ => a * E ρ) ρ = a * famDiff R J E ρ := by
  simp only [famDiff, Finset.mul_sum, mul_smul_comm]

theorem famDiff_neg (J : Finset ι) (E : Finset ι → T) (ρ : Finset ι) :
    famDiff R J (fun ρ => -E ρ) ρ = -famDiff R J E ρ := by
  simp only [famDiff, smul_neg, sum_neg_distrib]

theorem famDiff_add (J : Finset ι) (E E' : Finset ι → T) (ρ : Finset ι) :
    famDiff R J (fun ρ => E ρ + E' ρ) ρ = famDiff R J E ρ + famDiff R J E' ρ := by
  simp only [famDiff, smul_add, sum_add_distrib]

/-- **The combinatorial differential, one element after the other.** -/
theorem famDiff_consFam {x : ι} {M : Finset ι} (hx : x ∉ M) {P : Finset ι → T}
    (Q : Finset ι → T) (hP : ∀ ρ, P (insert x ρ) = P ρ) (ρ : Finset ι) :
    famDiff R (insert x M) (consFam R x M P Q) ρ =
      consFam R x M (famDiff R M P) (fun ρ => P ρ - famDiff R M Q ρ) ρ := by
  by_cases hρ : x ∈ ρ
  · rw [consFam_of_mem _ _ _ hρ, famDiff, insert_sdiff_of_mem _ hρ, famDiff]
    exact sum_congr rfl fun i _ => by rw [consFam_of_mem _ _ _ (mem_insert_of_mem hρ)]
  · have hx' : x ∉ M \ ρ := fun h => hx (mem_sdiff.mp h).1
    rw [consFam_of_notMem _ _ _ hρ, famDiff, insert_sdiff_of_notMem _ hρ, sum_insert hx',
      consFam_of_mem _ _ _ (mem_insert_self x ρ), hP, smul_sub, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [low_insert R x hx', ite_eq_right (lt_irrefl x), one_mul]
    · rw [famDiff, Finset.smul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hix : x ≠ i := fun h => hx' (h ▸ hi)
      have hi' : x ∉ insert i ρ := by simp [hix, hρ]
      have hM : M \ ρ = insert i (M \ insert i ρ) := by
        ext j
        simp only [mem_sdiff, mem_insert, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_cases hj : j = i
          · exact Or.inl hj
          · exact Or.inr ⟨h.1, hj, h.2⟩
        · rcases h with rfl | h
          · exact mem_sdiff.mp hi
          · exact ⟨h.1, h.2.2⟩
      have hn : i ∉ M \ insert i ρ := by simp
      have hn' : x ∉ M \ insert i ρ := fun h => hx (mem_sdiff.mp h).1
      rw [consFam_of_notMem _ _ _ hi', smul_smul, smul_smul, ← neg_smul]
      congr 1
      have h₁ := low_mul_low R hix hn' hn
      have h₂ : low R i (insert x (M \ ρ)) = low R i (insert x (M \ insert i ρ)) := by
        rw [hM, Finset.insert_comm, low_insert R i (by simp [hix.symm]), ite_eq_right (lt_irrefl i),
          one_mul]
      have h₃ : low R i (M \ ρ) = low R i (M \ insert i ρ) := by
        conv_lhs => rw [hM, low_insert R i hn, ite_eq_right (lt_irrefl i), one_mul]
      rw [h₂, h₃]
      conv_rhs => rw [hM]
      linear_combination h₁

end Families

/-! ### Letters and words -/

variable (ι) in
/-- Letters `u i` and `v i = d (u i)` in a differential graded algebra that commute up to sign and
up to homotopies. The map `ε` is the sign of the degree. The ring maps `π i` vanish on the letter
`v i` and on the homotopies for `v i`. -/
structure LetterSystem (T : Type*) [Ring T] [Algebra R T] (S : ι → Type*) [∀ i, Ring (S i)] where
  /-- the differential -/
  d : T →ₗ[R] T
  /-- the sign of the degree -/
  ε : T →ₐ[R] T
  /-- the letters of degree one -/
  u : ι → T
  /-- the letters of degree two -/
  v : ι → T
  /-- the homotopy for two letters of degree two -/
  hvv : ι → ι → T
  /-- the homotopy for a letter of degree one and a letter of degree two -/
  huv : ι → ι → T
  /-- the homotopy for a letter of degree two and a letter of degree one -/
  hvu : ι → ι → T
  /-- the homotopy for two letters of degree one -/
  huu : ι → ι → T
  /-- the restrictions -/
  π : ∀ i, T →+* S i
  d_mul : ∀ a b, d (a * b) = d a * b + ε a * d b
  d_u : ∀ i, d (u i) = v i
  d_v : ∀ i, d (v i) = 0
  ε_u : ∀ i, ε (u i) = -u i
  ε_v : ∀ i, ε (v i) = v i
  ε_hvv : ∀ i j, ε (hvv i j) = -hvv i j
  ε_huv : ∀ i j, ε (huv i j) = huv i j
  ε_hvu : ∀ i j, ε (hvu i j) = hvu i j
  ε_huu : ∀ i j, ε (huu i j) = -huu i j
  v_mul_v : ∀ i j, v i * v j - v j * v i = -d (hvv i j)
  u_mul_v : ∀ i j, u i * v j - v j * u i = -d (huv i j) - hvv i j
  v_mul_u : ∀ i j, v i * u j - u j * v i = -d (hvu i j) - hvv i j
  u_mul_u : ∀ i j, u i * u j + u j * u i = -d (huu i j) - hvu i j + huv i j
  π_v : ∀ i, π i (v i) = 0
  π_hvv : ∀ i j, π i (hvv i j) = 0 ∧ π i (hvv j i) = 0
  π_huv : ∀ i j, π i (huv j i) = 0
  π_hvu : ∀ i j, π i (hvu i j) = 0

namespace LetterSystem

variable {R} {T : Type*} [Ring T] [Algebra R T] {S : ι → Type*} [∀ i, Ring (S i)]
  (A : LetterSystem ι R T S)

/-- The word of a list: the ordered product of the letters `v i` for `i ∈ ρ` and `u i` for `i ∉ ρ`,
with the sign that sorts the letters `u i`. -/
def word : List ι → Finset ι → T
  | [], _ => 1
  | x :: L, ρ => consFam R x L.toFinset (fun ρ => A.v x * word L ρ) (fun ρ => A.u x * word L ρ) ρ

theorem word_nil (ρ : Finset ι) : A.word [] ρ = 1 := rfl

theorem word_cons (x : ι) (L : List ι) (ρ : Finset ι) : A.word (x :: L) ρ =
    consFam R x L.toFinset (fun ρ => A.v x * A.word L ρ) (fun ρ => A.u x * A.word L ρ) ρ := rfl

/-- The word depends only on the elements of the list. -/
theorem word_insert {y : ι} {L : List ι} (hy : y ∉ L) (ρ : Finset ι) :
    A.word L (insert y ρ) = A.word L ρ := by
  induction L generalizing ρ with
  | nil => rfl
  | cons x L ih =>
    have h := List.ne_and_not_mem_of_not_mem_cons hy
    refine consFam_insert h.1 (by simpa using h.2) (fun ρ => ?_) (fun ρ => ?_) ρ <;>
      simp only [ih h.2]

omit [LinearOrder ι] in
theorem d_v_mul (x : ι) (a : T) : A.d (A.v x * a) = A.v x * A.d a := by
  rw [A.d_mul, A.d_v, zero_mul, zero_add, A.ε_v]

omit [LinearOrder ι] in
theorem d_u_mul (x : ι) (a : T) : A.d (A.u x * a) = A.v x * a - A.u x * A.d a := by
  rw [A.d_mul, A.d_u, A.ε_u, neg_mul, sub_eq_add_neg]

/-- **The differential of the words.** -/
theorem d_word {L : List ι} (hL : L.Nodup) (ρ : Finset ι) :
    A.d (A.word L ρ) = famDiff R L.toFinset (A.word L) ρ := by
  induction L generalizing ρ with
  | nil =>
    have h : A.d 1 = 0 := by
      have := A.d_mul 1 1
      rw [map_one A.ε, one_mul, mul_one, one_mul] at this
      exact left_eq_add.mp this
    simp [word_nil, famDiff, h]
  | cons x L ih =>
    have h := List.nodup_cons.mp hL
    have hx : x ∉ L.toFinset := by simpa using h.1
    have hw : A.word (x :: L) = consFam R x L.toFinset (fun ρ => A.v x * A.word L ρ)
      (fun ρ => A.u x * A.word L ρ) := rfl
    rw [List.toFinset_cons, hw, famDiff_consFam hx _ (fun ρ => by rw [A.word_insert h.1])]
    by_cases hρ : x ∈ ρ
    · rw [consFam_of_mem _ _ _ hρ, consFam_of_mem _ _ _ hρ, d_v_mul, ih h.2, famDiff_mul_left]
    · rw [consFam_of_notMem _ _ _ hρ, consFam_of_notMem _ _ _ hρ, map_smul, d_u_mul, ih h.2,
        famDiff_mul_left]

/-- The restriction `π i` vanishes on the words that contain the letter `v i`. -/
theorem π_word {L : List ι} {i : ι} (hi : i ∈ L) {ρ : Finset ι} (hρ : i ∈ ρ) :
    A.π i (A.word L ρ) = 0 := by
  induction L with
  | nil => simp at hi
  | cons x L ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [word_cons, consFam_of_mem _ _ _ hρ, map_mul, A.π_v, zero_mul]
    · rw [word_cons]
      by_cases hxρ : x ∈ ρ
      · rw [consFam_of_mem _ _ _ hxρ, map_mul, ih hi, mul_zero]
      · rw [consFam_of_notMem _ _ _ hxρ, Algebra.smul_def, map_mul, map_mul, ih hi, mul_zero,
          mul_zero]

/-- **The words of two lists with the same elements are homotopic.** The homotopy depends only on
the elements of the list, and it is killed by `π i` for `i ∈ ρ`. -/
theorem exists_homotopy_of_perm {L L' : List ι} (hLL' : L.Perm L') (hL : L.Nodup) :
    ∃ h : Finset ι → T, (∀ ρ, A.word L ρ - A.word L' ρ = A.d (h ρ) + famDiff R L.toFinset h ρ) ∧
      (∀ y ∉ L, ∀ ρ, h (insert y ρ) = h ρ) ∧ ∀ i ∈ L, ∀ ρ, i ∈ ρ → A.π i (h ρ) = 0 := by
  induction hLL' with
  | nil => exact ⟨fun _ => 0, by simp [famDiff], by simp, by simp⟩
  | @cons x L L' hp ih =>
    have hn := List.nodup_cons.mp hL
    have hx : x ∉ L.toFinset := by simpa using hn.1
    have hL' : L'.toFinset = L.toFinset := List.toFinset_eq_of_perm _ _ hp.symm
    obtain ⟨h, h₁, h₂, h₃⟩ := ih hn.2
    refine ⟨consFam R x L.toFinset (fun ρ => A.v x * h ρ) (fun ρ => -(A.u x * h ρ)), fun ρ => ?_,
      fun y hy ρ => ?_, fun i hi ρ hρ => ?_⟩
    · rw [List.toFinset_cons, famDiff_consFam hx _ (fun ρ => by rw [h₂ x hn.1]), word_cons,
        word_cons, hL']
      by_cases hρ : x ∈ ρ
      · simp only [consFam_of_mem _ _ _ hρ]
        rw [d_v_mul, famDiff_mul_left, ← mul_add, ← h₁, mul_sub]
      · simp only [consFam_of_notMem _ _ _ hρ]
        rw [famDiff_neg, famDiff_mul_left, map_smul, map_neg, d_u_mul, ← smul_sub, ← mul_sub, h₁,
          ← smul_add]
        congr 1
        noncomm_ring
    · have hy' := List.ne_and_not_mem_of_not_mem_cons hy
      refine consFam_insert hy'.1 (by simpa using hy'.2) (fun ρ => ?_) (fun ρ => ?_) ρ <;>
        simp only [h₂ y hy'.2]
    · have hsm : ∀ (c : R) (t : T), A.π i t = 0 → A.π i (c • t) = 0 := fun c t ht => by
        rw [Algebra.smul_def, map_mul, ht, mul_zero]
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [consFam_of_mem _ _ _ hρ, map_mul, A.π_v, zero_mul]
      · by_cases hxρ : x ∈ ρ
        · rw [consFam_of_mem _ _ _ hxρ, map_mul, h₃ i hi ρ hρ, mul_zero]
        · rw [consFam_of_notMem _ _ _ hxρ]
          exact hsm _ _ (by rw [map_neg, map_mul, h₃ i hi ρ hρ, mul_zero, neg_zero])
  | swap b a L =>
    -- the lists are `a :: b :: L` and `b :: a :: L`
    have hn := List.nodup_cons.mp hL
    have hn' := List.nodup_cons.mp hn.2
    have hab : a ≠ b := fun h => hn.1 (h ▸ List.mem_cons_self)
    have haL : a ∉ L := fun h => hn.1 (List.mem_cons_of_mem _ h)
    have ha : a ∉ insert b L.toFinset := by simp [hab, haL]
    have ha' : a ∉ L.toFinset := by simpa using haL
    have hb : b ∉ L.toFinset := by simpa using hn'.1
    let w := A.word L
    have hwa : ∀ ρ, w (insert a ρ) = w ρ := A.word_insert haL
    have hwb : ∀ ρ, w (insert b ρ) = w ρ := A.word_insert hn'.1
    have hdw : ∀ ρ, A.d (w ρ) = famDiff R L.toFinset w ρ := A.d_word hn'.2
    have k₁ : ∀ ρ, famDiff R (insert b L.toFinset) (consFam R b L.toFinset
        (fun ρ => -A.hvv a b * w ρ) (fun ρ => -A.hvu a b * w ρ)) ρ = _ :=
      famDiff_consFam hb _ (fun ρ => by rw [hwb])
    have k₂ : ∀ ρ, famDiff R (insert b L.toFinset) (consFam R b L.toFinset
        (fun ρ => -A.huv a b * w ρ) (fun ρ => -A.huu a b * w ρ)) ρ = _ :=
      famDiff_consFam hb _ (fun ρ => by rw [hwb])
    refine ⟨consFam R a (insert b L.toFinset)
      (consFam R b L.toFinset (fun ρ => -A.hvv a b * w ρ) (fun ρ => -A.hvu a b * w ρ))
      (consFam R b L.toFinset (fun ρ => -A.huv a b * w ρ) (fun ρ => -A.huu a b * w ρ)),
      fun ρ => ?_, fun y hy ρ => ?_, fun i hi ρ hρ => ?_⟩
    · rw [List.toFinset_cons, List.toFinset_cons, famDiff_consFam ha _ (fun ρ =>
        consFam_insert hab ha' (fun ρ => by rw [hwa]) (fun ρ => by rw [hwa]) ρ), word_cons,
        word_cons, List.toFinset_cons, List.toFinset_cons]
      have e₁ := A.v_mul_v a b
      have e₂ := A.u_mul_v a b
      have e₃ := A.v_mul_u a b
      have e₄ := A.u_mul_u a b
      by_cases haρ : a ∈ ρ <;> by_cases hbρ : b ∈ ρ
      · simp only [consFam_of_mem _ _ _ haρ, consFam_of_mem _ _ _ hbρ, word_cons,
          k₁, k₂]
        rw [famDiff_mul_left, A.d_mul, hdw, map_neg, map_neg, A.ε_hvv, ← mul_assoc, ← mul_assoc,
          ← sub_mul, e₁]
        noncomm_ring
      · simp only [consFam_of_mem _ _ _ haρ, consFam_of_notMem _ _ _ hbρ, word_cons,
          k₁, k₂, insert_sdiff_of_mem _ haρ]
        rw [famDiff_mul_left, map_smul, A.d_mul, hdw, map_neg, map_neg, A.ε_hvu, mul_smul_comm,
          ← mul_assoc, ← mul_assoc, ← smul_sub, ← sub_mul, e₃, ← smul_add]
        congr 1
        noncomm_ring
      · simp only [consFam_of_notMem _ _ _ haρ, consFam_of_mem _ _ _ hbρ, word_cons,
          k₂, insert_sdiff_of_mem _ hbρ]
        rw [famDiff_mul_left, map_smul, A.d_mul, hdw, map_neg, map_neg, A.ε_huv, mul_smul_comm,
          ← mul_assoc, ← mul_assoc, ← smul_sub, ← sub_mul, e₂, ← smul_add]
        congr 1
        noncomm_ring
      · have hs : low R b (insert a L.toFinset \ ρ) * low R a (L.toFinset \ ρ) =
            -(low R a (insert b L.toFinset \ ρ) * low R b (L.toFinset \ ρ)) := by
          rw [insert_sdiff_of_notMem _ haρ, insert_sdiff_of_notMem _ hbρ]
          exact low_mul_low R hab.symm (fun h => hb (mem_sdiff.mp h).1)
            (fun h => ha' (mem_sdiff.mp h).1)
        simp only [consFam_of_notMem _ _ _ haρ, consFam_of_notMem _ _ _ hbρ, word_cons,
          k₂]
        rw [famDiff_mul_left, map_smul, map_smul, A.d_mul, hdw, map_neg, map_neg, A.ε_huu,
          mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul, hs, ← smul_sub,
          smul_smul, neg_smul, sub_neg_eq_add, ← smul_add, ← smul_add, ← mul_assoc, ← mul_assoc,
          ← add_mul, e₄]
        congr 1
        noncomm_ring
    · have hy' := List.ne_and_not_mem_of_not_mem_cons hy
      have hy'' := List.ne_and_not_mem_of_not_mem_cons hy'.2
      have hyw : ∀ ρ, w (insert y ρ) = w ρ := A.word_insert hy''.2
      have hyL : y ∉ L.toFinset := by simpa using hy''.2
      refine consFam_insert hy'.1 (by simp [hy''.1, hy''.2])
        (fun ρ => consFam_insert hy''.1 hyL (fun ρ => ?_) (fun ρ => ?_) ρ)
        (fun ρ => consFam_insert hy''.1 hyL (fun ρ => ?_) (fun ρ => ?_) ρ) ρ <;>
      simp only [hyw]
    · have hsm : ∀ (c : R) (t : T), A.π i t = 0 → A.π i (c • t) = 0 := fun c t ht => by
        rw [Algebra.smul_def, map_mul, ht, mul_zero]
      have key : ∀ (t s₁ s₂ : T), A.π i t = 0 → A.π i (-t * s₁) = 0 := fun t s₁ _ ht => by
        rw [map_mul, map_neg, ht, neg_zero, zero_mul]
      have hw : i ∈ L → ∀ t : T, A.π i (-t * w ρ) = 0 := fun h t => by
        rw [map_mul, A.π_word h hρ, mul_zero]
      by_cases haρ : a ∈ ρ <;> by_cases hbρ : b ∈ ρ <;>
        simp only [consFam, haρ, hbρ, ↓reduceIte] <;>
        (try refine hsm _ _ ?_) <;> (try refine hsm _ _ ?_) <;>
        rcases List.mem_cons.mp hi with rfl | hi
      all_goals try exact absurd hρ haρ
      all_goals first
        | exact key _ _ 0 (A.π_hvv _ _).1
        | exact key _ _ 0 (A.π_hvu _ _)
        | rcases List.mem_cons.mp hi with rfl | hi
      all_goals first
        | exact absurd hρ hbρ
        | exact hw hi _
        | exact key _ _ 0 (A.π_hvv _ _).2
        | exact key _ _ 0 (A.π_huv _ _)
  | trans p q ih₁ ih₂ =>
    obtain ⟨h, h₁, h₂, h₃⟩ := ih₁ hL
    obtain ⟨g, g₁, g₂, g₃⟩ := ih₂ (p.nodup_iff.mp hL)
    refine ⟨fun ρ => h ρ + g ρ, fun ρ => ?_, fun y hy ρ => ?_, fun i hi ρ hρ => ?_⟩
    · rw [famDiff_add, map_add, add_add_add_comm, ← h₁]
      have := g₁ ρ
      rw [← List.toFinset_eq_of_perm _ _ p] at this
      rw [← this, sub_add_sub_cancel]
    · dsimp only
      rw [h₂ y hy, g₂ y fun h' => hy (p.mem_iff.mpr h')]
    · rw [map_add, h₃ i hi ρ hρ, g₃ i (p.mem_iff.mp hi) ρ hρ, add_zero]

/-- **Products of words.** -/
theorem word_append {L M : List ι} (hL : (L ++ M).Nodup) (ρ : Finset ι) :
    A.word (L ++ M) ρ =
      swapSign R (L.toFinset \ ρ) (M.toFinset \ ρ) • (A.word L ρ * A.word M ρ) := by
  induction L with
  | nil => simp [word_nil, swapSign]
  | cons x L ih =>
    have hn := List.nodup_cons.mp (show (x :: (L ++ M)).Nodup from hL)
    have hx : x ∉ L.toFinset \ ρ := fun h => hn.1 (by
      simpa using Or.inl (List.mem_toFinset.mp (mem_sdiff.mp h).1))
    have hd : Disjoint (L.toFinset \ ρ) (M.toFinset \ ρ) := by
      refine Finset.disjoint_left.mpr fun i hi hi' => ?_
      exact (List.nodup_append.mp hn.2).2.2 i (List.mem_toFinset.mp (mem_sdiff.mp hi).1) i
        (List.mem_toFinset.mp (mem_sdiff.mp hi').1) rfl
    rw [List.cons_append, word_cons, word_cons, List.toFinset_cons]
    by_cases hρ : x ∈ ρ
    · rw [consFam_of_mem _ _ _ hρ, consFam_of_mem _ _ _ hρ, insert_sdiff_of_mem _ hρ, ih hn.2,
        mul_smul_comm, mul_assoc]
    · rw [consFam_of_notMem _ _ _ hρ, consFam_of_notMem _ _ _ hρ, insert_sdiff_of_notMem _ hρ,
        ih hn.2, List.toFinset_append, union_sdiff_distrib, low_union R x hd,
        swapSign_insert R hx, mul_smul_comm, smul_smul, smul_mul_assoc, smul_smul, mul_assoc,
        mul_assoc (A.u x)]
      congr 1
      ring

end LetterSystem

end TopComb.MomentAngleTor
