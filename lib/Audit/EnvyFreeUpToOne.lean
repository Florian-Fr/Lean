module

import TopComb.FairDivision.EnvyFreeUpToOne
import TopComb.FairDivision.FlippingSequences
import TopComb.Necklace.NumberOfCuts
import TopComb.Necklace.SampledRounding
import TopComb.Necklace.FairRounding

/-! # Statements and axioms: envy-freeness up to one element

The statements of the principal results on envy-freeness up to one element, flipping sequences and
fair roundings of partitions of a necklace, the definitions in them, and the axioms of each. From
the formalization of arXiv:2612.09956. -/

/--
info: def TopComb.FairDivision.maxValue.{u_1} : {X : Type u_1} → (X → ℝ) → Finset X → ℝ :=
fun {X : Type u_1} (v : X → ℝ) (B : Finset X) => if h : B.Nonempty then B.sup' h v else 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.maxValue

/--
info: 'TopComb.FairDivision.maxValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.maxValue

/--
info: def TopComb.FairDivision.lowValue.{u_1} : {X : Type u_1} → (X → ℝ) → Finset X → ℝ :=
fun {X : Type u_1} (v : X → ℝ) (B : Finset X) => ∑ x ∈ B, v x - TopComb.FairDivision.maxValue v B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.lowValue

/--
info: 'TopComb.FairDivision.lowValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.lowValue

/--
info: def TopComb.FairDivision.IsEF1.{u_1, u_2} : {X : Type u_1} → {ι : Type u_2} → (X → ℝ) → (ι
    → Finset X) → Prop :=
fun {X : Type u_1} {ι : Type u_2} (v : X → ℝ) (B : ι → Finset X) =>
  ∀ (i j : ι), TopComb.FairDivision.lowValue v (B j) ≤ ∑ x ∈ B i, v x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.IsEF1

/--
info: 'TopComb.FairDivision.IsEF1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsEF1

/--
info: TopComb.FairDivision.isEF1_iff_exists_mem.{u_1, u_2} {X : Type u_1} {ι : Type u_2} {v : X →
    ℝ} [Finite ι] [Nonempty ι]
  (B : ι → Finset X) :
  TopComb.FairDivision.IsEF1 v B ↔
    ∃ (q : ℝ), ∀ (i : ι), q ∈ Set.Icc (TopComb.FairDivision.lowValue v (B i)) (∑ x ∈ B i, v x)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.isEF1_iff_exists_mem

/--
info: 'TopComb.FairDivision.isEF1_iff_exists_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.isEF1_iff_exists_mem

/--
info: TopComb.FairDivision.sum_mem_Icc_insert.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X]
    (hv : 0 ≤ v) {D : Finset X}
  {x : X} (hx : x ∉ D) : ∑ y ∈ D, v y ∈ Set.Icc (TopComb.FairDivision.lowValue v (insert x D)) (∑
    y ∈ insert x D, v y)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.sum_mem_Icc_insert

/--
info: 'TopComb.FairDivision.sum_mem_Icc_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.sum_mem_Icc_insert

/--
info: TopComb.FairDivision.lowValue_insert_le_lowValue_insert.{u_1} {X : Type u_1} {v : X → ℝ}
    [DecidableEq X] {D : Finset X}
  {x y : X} (hx : x ∉ D) (hy : y ∉ D) (hv : 0 ≤ v) (hxy : v x ≤ v y) :
  TopComb.FairDivision.lowValue v (insert x D) ≤ TopComb.FairDivision.lowValue v (insert y D)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.lowValue_insert_le_lowValue_insert

/--
info: 'TopComb.FairDivision.lowValue_insert_le_lowValue_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.lowValue_insert_le_lowValue_insert

/--
info: TopComb.FairDivision.isEF1_or_isEF1_of_exchange.{u_1} {X : Type u_1} {v : X → ℝ}
    [DecidableEq X] (hv : 0 ≤ v)
  {P Q : Finset X} {a b : X} (haP : a ∉ P) (hbP : b ∉ P) (haQ : a ∉ Q) (hbQ : b ∉ Q)
  (h : ∑ x ∈ insert a P, v x ≤ ∑ x ∈ insert b Q, v x) (h' : ∑ x ∈ insert a Q, v x ≤ ∑ x ∈ insert
    b P, v x) :
  TopComb.FairDivision.IsEF1 v ![insert a P, insert b Q] ∨ TopComb.FairDivision.IsEF1 v ![insert
    b P, insert a Q]
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.isEF1_or_isEF1_of_exchange

/--
info: 'TopComb.FairDivision.isEF1_or_isEF1_of_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.isEF1_or_isEF1_of_exchange

/--
info: TopComb.FairDivision.exists_isEF1_of_dvd.{u_1, u_3} {X : Type u_1} {κ : Type u_3} {v : X →
    ℝ} [Fintype X]
  [DecidableEq X] [DecidableEq κ] (hv : 0 ≤ v) {t : ℕ} (ht : 0 < t) (b : X → κ)
  (hb : ∀ (c : κ), t ∣ {x : X | b x = c}.card) :
  ∃ (p : X → Fin t),
    (∀ (c : κ) (i j : Fin t), {x : X | p x = i ∧ b x = c}.card = {x : X | p x = j ∧ b x =
    c}.card) ∧
      TopComb.FairDivision.IsEF1 v fun (i : Fin t) => {x : X | p x = i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.exists_isEF1_of_dvd

/--
info: 'TopComb.FairDivision.exists_isEF1_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_isEF1_of_dvd

/--
info: def TopComb.FairDivision.IsFlip.{u_1} : {X : Type u_1} →
  [DecidableEq X] → Finset X → Finset X → Finset X → Finset X → Prop :=
fun {X : Type u_1} [DecidableEq X] (A B A' B' : Finset X) =>
  ∃ (P : Finset X) (Q : Finset X) (a : X) (b : X),
    a ∉ P ∧ b ∉ P ∧ a ∉ Q ∧ b ∉ Q ∧ A = insert a P ∧ B = insert b Q ∧ A' = insert b P ∧ B' =
    insert a Q
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.IsFlip

/--
info: 'TopComb.FairDivision.IsFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsFlip

/--
info: TopComb.FairDivision.IsFlip.isEF1_or_isEF1.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X]
    (hv : 0 ≤ v)
  {A B A' B' : Finset X} (hf : TopComb.FairDivision.IsFlip A B A' B') (h : ∑ x ∈ A, v x ≤ ∑ x ∈
    B, v x)
  (h' : ∑ x ∈ B', v x ≤ ∑ x ∈ A', v x) : TopComb.FairDivision.IsEF1 v ![A, B] ∨
    TopComb.FairDivision.IsEF1 v ![A', B']
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.IsFlip.isEF1_or_isEF1

/--
info: 'TopComb.FairDivision.IsFlip.isEF1_or_isEF1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsFlip.isEF1_or_isEF1

/--
info: TopComb.FairDivision.exists_isEF1_of_walk.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X]
    (hv : 0 ≤ v) {m : ℕ}
  {A B : ℕ → Finset X} (hf : ∀ i < m, TopComb.FairDivision.IsFlip (A i) (B i) (A (i + 1)) (B (i +
    1))) (hA : A m = B 0)
  (hB : B m = A 0) : ∃ i ≤ m, TopComb.FairDivision.IsEF1 v ![A i, B i]
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.exists_isEF1_of_walk

/--
info: 'TopComb.FairDivision.exists_isEF1_of_walk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.exists_isEF1_of_walk

/--
info: structure TopComb.FairDivision.IsFlipMatching.{u_1} {X : Type u_1} (m : ℕ) (a b : ℕ → X) :
    Prop
number of parameters: 4
fields:
  TopComb.FairDivision.IsFlipMatching.left : Set.InjOn a (Set.Iio m)
  TopComb.FairDivision.IsFlipMatching.right : Set.InjOn b (Set.Iio m)
  TopComb.FairDivision.IsFlipMatching.ne : ∀ i < m, ∀ j < m, a i ≠ b j
constructor:
  TopComb.FairDivision.IsFlipMatching.mk.{u_1} {X : Type u_1} {m : ℕ} {a b : ℕ → X} (left :
    Set.InjOn a (Set.Iio m))
    (right : Set.InjOn b (Set.Iio m)) (ne : ∀ i < m, ∀ j < m, a i ≠ b j) :
    TopComb.FairDivision.IsFlipMatching m a b
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.IsFlipMatching

/--
info: 'TopComb.FairDivision.IsFlipMatching' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsFlipMatching

/--
info: def TopComb.FairDivision.flipSet.{u_1} : {X : Type u_1} → [DecidableEq X] → ℕ → (ℕ → X) →
    (ℕ → X) → ℕ → Finset X :=
fun {X : Type u_1} [DecidableEq X] (m : ℕ) (a b : ℕ → X) (i : ℕ) =>
  Finset.image b (Finset.range i) ∪ Finset.image a (Finset.Ico i m)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.FairDivision.flipSet

/--
info: 'TopComb.FairDivision.flipSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.flipSet

/--
info: TopComb.FairDivision.IsFlipMatching.isFlip.{u_1} {X : Type u_1} [DecidableEq X] {m i : ℕ}
    {a b : ℕ → X}
  (h : TopComb.FairDivision.IsFlipMatching m a b) (hi : i < m) :
  TopComb.FairDivision.IsFlip (TopComb.FairDivision.flipSet m a b i)
    (TopComb.FairDivision.flipSet m b a i)
    (TopComb.FairDivision.flipSet m a b (i + 1)) (TopComb.FairDivision.flipSet m b a (i + 1))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.IsFlipMatching.isFlip

/--
info: 'TopComb.FairDivision.IsFlipMatching.isFlip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsFlipMatching.isFlip

/--
info: TopComb.FairDivision.IsFlipMatching.exists_isEF1.{u_1} {X : Type u_1} [DecidableEq X] {v :
    X → ℝ} {m : ℕ} {a b : ℕ → X}
  (h : TopComb.FairDivision.IsFlipMatching m a b) (hv : 0 ≤ v) :
  ∃ i ≤ m, TopComb.FairDivision.IsEF1 v ![TopComb.FairDivision.flipSet m a b i,
    TopComb.FairDivision.flipSet m b a i]
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.IsFlipMatching.exists_isEF1

/--
info: 'TopComb.FairDivision.IsFlipMatching.exists_isEF1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsFlipMatching.exists_isEF1

/--
info: TopComb.FairDivision.IsFlipMatching.exists_mem_Icc.{u_1} {X : Type u_1} [DecidableEq X] {v
    : X → ℝ} {m : ℕ}
  {a b : ℕ → X} (h : TopComb.FairDivision.IsFlipMatching m a b) (hv : 0 ≤ v) {q : ℝ}
  (h0 :
    ∃ i ≤ m,
      TopComb.FairDivision.lowValue v (TopComb.FairDivision.flipSet m a b i) ≤ q ∧
        TopComb.FairDivision.lowValue v (TopComb.FairDivision.flipSet m b a i) ≤ q)
  (h1 :
    ∃ i ≤ m,
      q ≤ ∑ x ∈ TopComb.FairDivision.flipSet m a b i, v x ∧ q ≤ ∑ x ∈
    TopComb.FairDivision.flipSet m b a i, v x) :
  ∃ i ≤ m,
    q ∈
        Set.Icc (TopComb.FairDivision.lowValue v (TopComb.FairDivision.flipSet m a b i))
          (∑ x ∈ TopComb.FairDivision.flipSet m a b i, v x) ∧
      q ∈
        Set.Icc (TopComb.FairDivision.lowValue v (TopComb.FairDivision.flipSet m b a i))
          (∑ x ∈ TopComb.FairDivision.flipSet m b a i, v x)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.FairDivision.IsFlipMatching.exists_mem_Icc

/--
info: 'TopComb.FairDivision.IsFlipMatching.exists_mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FairDivision.IsFlipMatching.exists_mem_Icc

/--
info: def TopComb.Necklace.numCuts.{u_1} : {n : ℕ} → {α : Type u_1} → (Fin n → α) → ℕ :=
fun {n : ℕ} {α : Type u_1} (p : Fin n → α) => {i : Fin n | ∃ (h : ↑i + 1 < n), p i ≠ p ⟨↑i + 1,
    h⟩}.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Necklace.numCuts

/--
info: 'TopComb.Necklace.numCuts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.numCuts

/--
info: TopComb.Necklace.numCuts_eq_card.{u_1} {n : ℕ} {α : Type u_1} [DecidableEq α] (p : Fin (n +
    1) → α) :
  TopComb.Necklace.numCuts p = {i : Fin n | p i.castSucc ≠ p i.succ}.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Necklace.numCuts_eq_card

/--
info: 'TopComb.Necklace.numCuts_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.numCuts_eq_card

/--
info: TopComb.Necklace.numCuts_le_of_forall.{u_1} {n : ℕ} {α : Type u_1} {p : Fin n → α} (C :
    Finset ℕ)
  (h : ∀ (i : ℕ) (hi : i + 1 < n), i + 1 ∉ C → p ⟨i, ⋯⟩ = p ⟨i + 1, hi⟩) :
    TopComb.Necklace.numCuts p ≤ C.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Necklace.numCuts_le_of_forall

/--
info: 'TopComb.Necklace.numCuts_le_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.numCuts_le_of_forall

/--
info: TopComb.Necklace.numCuts_le_of_monotone.{u_1} {n : ℕ} {α : Type u_1} {p : Fin n → α} {h :
    Fin n → ℕ} (hh : Monotone h)
  {N : ℕ} (hN : ∀ (i : Fin n), h i ≤ N) (hp : ∀ (i j : Fin n), h i = h j → p i = p j) :
    TopComb.Necklace.numCuts p ≤ N
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Necklace.numCuts_le_of_monotone

/--
info: 'TopComb.Necklace.numCuts_le_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.numCuts_le_of_monotone

/--
info: TopComb.Necklace.le_numCuts_of_ordConnected {n q k : ℕ} (b : Fin n → Fin q)
  (hb : ∀ (i : Fin q), {m : Fin n | b m = i}.OrdConnected) (p : Fin n → Fin k)
  (h : ∀ (j : Fin k) (i : Fin q), ∃ (m : Fin n), p m = j ∧ b m = i) : q * (k - 1) ≤
    TopComb.Necklace.numCuts p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Necklace.le_numCuts_of_ordConnected

/--
info: 'TopComb.Necklace.le_numCuts_of_ordConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.le_numCuts_of_ordConnected

/--
info: TopComb.Necklace.exists_shares {n k : ℕ} (f : Fin k → Fin n → ℝ) :
  ∃ (s : Fin n → ℝ),
    (∀ (i : Fin n), |s i| ≤ 1) ∧
      (∀ (j : Fin k), ∑ i : Fin n, f j i * s i = 0) ∧
        ∀ (β : Fin n → Bool),
          (∀ (i : Fin n), s i = 1 → β i = true) →
            (∀ (i : Fin n), s i = -1 → β i = false) → TopComb.Necklace.numCuts β ≤ k
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Necklace.exists_shares

/--
info: 'TopComb.Necklace.exists_shares' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_shares

/--
info: structure TopComb.Necklace.IsFairRounding.{u_1, u_2} {X : Type u_1} {κ : Type u_2} [Fintype
    X] [DecidableEq κ]
  (b : X → κ) (s : X → ℝ) (A : Finset X) : Prop
number of parameters: 7
fields:
  TopComb.Necklace.IsFairRounding.mem : ∀ (x : X), s x = 1 → x ∈ A
  TopComb.Necklace.IsFairRounding.notMem : ∀ (x : X), s x = -1 → x ∉ A
  TopComb.Necklace.IsFairRounding.fair : ∀ (c : κ), 2 * {x ∈ A | b x = c}.card = {x : X | b x =
    c}.card
constructor:
  TopComb.Necklace.IsFairRounding.mk.{u_1, u_2} {X : Type u_1} {κ : Type u_2} [Fintype X]
    [DecidableEq κ] {b : X → κ}
    {s : X → ℝ} {A : Finset X} (mem : ∀ (x : X), s x = 1 → x ∈ A) (notMem : ∀ (x : X), s x = -1 →
    x ∉ A)
    (fair : ∀ (c : κ), 2 * {x ∈ A | b x = c}.card = {x : X | b x = c}.card) :
    TopComb.Necklace.IsFairRounding b s A
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Necklace.IsFairRounding

/--
info: 'TopComb.Necklace.IsFairRounding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.IsFairRounding

/--
info: def TopComb.Necklace.valueDiff.{u_1} : {X : Type u_1} → [Fintype X] → [DecidableEq X] → (X
    → ℝ) → Finset X → ℝ :=
fun {X : Type u_1} [Fintype X] [DecidableEq X] (v : X → ℝ) (A : Finset X) => ∑ x ∈ A, v x - ∑ x ∈
    Aᶜ, v x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Necklace.valueDiff

/--
info: 'TopComb.Necklace.valueDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.valueDiff

/--
info: TopComb.Necklace.exists_isFairRounding.{u_1, u_2} {X : Type u_1} {κ : Type u_2} [Fintype X]
    [DecidableEq X]
  [DecidableEq κ] {b : X → κ} {s : X → ℝ} (hs : ∀ (x : X), |s x| ≤ 1) (hsum : ∀ (c : κ), ∑ x : X
    with b x = c, s x = 0)
  (heven : ∀ (c : κ), Even {x : X | b x = c}.card) : ∃ (A : Finset X),
    TopComb.Necklace.IsFairRounding b s A
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Necklace.exists_isFairRounding

/--
info: 'TopComb.Necklace.exists_isFairRounding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_isFairRounding

/--
info: TopComb.Necklace.exists_fair_rounding.{u_1, u_2} {X : Type u_1} {κ : Type u_2} [Fintype X]
    [DecidableEq X]
  [DecidableEq κ] {b : X → κ} {v s : X → ℝ} [Nonempty X] (hv : 0 ≤ v) (hs : ∀ (x : X), |s x| ≤ 1)
  (hsum : ∀ (c : κ), ∑ x : X with b x = c, s x = 0) (hval : ∑ x : X, s x * v x = 0)
  (heven : ∀ (c : κ), Even {x : X | b x = c}.card) :
  ∃ (A : Finset X),
    TopComb.Necklace.IsFairRounding b s A ∧
      ((∃ x ∈ A, ∃ y ∉ A, b x = b y ∧ 0 ≤ TopComb.Necklace.valueDiff v A ∧
    TopComb.Necklace.valueDiff v A ≤ v x - v y) ∨
        ∃ x ∉ A, ∃ y ∈ A, b x = b y ∧ 0 ≤ TopComb.Necklace.valueDiff v Aᶜ ∧
    TopComb.Necklace.valueDiff v Aᶜ ≤ v x - v y)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Necklace.exists_fair_rounding

/--
info: 'TopComb.Necklace.exists_fair_rounding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Necklace.exists_fair_rounding
