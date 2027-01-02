module

import ValuedNecklaces.Defs
import ValuedNecklaces.TwoThieves
import TopComb.HobbyRice.Theorem
import ValuedNecklaces.LowerBound
import ValuedNecklaces.Intervals
import ValuedNecklaces.Windows
import ValuedNecklaces.Circle
import ValuedNecklaces.ThreeThieves
import ValuedNecklaces.Universal
import ValuedNecklaces.Bracelets
import ValuedNecklaces.Gauss
import ValuedNecklaces.Example
import ValuedNecklaces.Appending

/-! # Statements and axioms for arXiv:2612.09956

The statement of every formalized result, with a guard on the axioms of each, and the definitions
in the statements. -/

/--
info: def ValuedNecklaces.bundle.{u_1} : {n : ℕ} → {ι : Type u_1} → [DecidableEq ι] → (Fin n → ι)
    → ι → Finset (Fin n) :=
fun {n : ℕ} {ι : Type u_1} [DecidableEq ι] (p : Fin n → ι) (i : ι) => {m : Fin n | p m = i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.bundle

/--
info: 'ValuedNecklaces.bundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.bundle

/--
info: def ValuedNecklaces.IsFair.{u_1, u_2} : {n : ℕ} →
  {ι : Type u_1} → {κ : Type u_2} → [DecidableEq ι] → [DecidableEq κ] → (Fin n → κ) → (Fin n → ι)
    → Prop :=
fun {n : ℕ} {ι : Type u_1} {κ : Type u_2} [DecidableEq ι] [DecidableEq κ] (b : Fin n → κ) (p :
    Fin n → ι) =>
  ∀ (c : κ) (i j : ι), {m ∈ ValuedNecklaces.bundle p i | b m = c}.card = {m ∈
    ValuedNecklaces.bundle p j | b m = c}.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.IsFair

/--
info: 'ValuedNecklaces.IsFair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsFair

/--
info: ValuedNecklaces.IsFair.card_mul.{u_1, u_2} {n : ℕ} {ι : Type u_1} {κ : Type u_2}
    [DecidableEq ι] [DecidableEq κ]
  [Fintype ι] {b : Fin n → κ} {p : Fin n → ι} (h : ValuedNecklaces.IsFair b p) (c : κ) (i : ι) :
  Fintype.card ι * {m ∈ ValuedNecklaces.bundle p i | b m = c}.card = {m : Fin n | b m = c}.card
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.IsFair.card_mul

/--
info: 'ValuedNecklaces.IsFair.card_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsFair.card_mul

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
info: ValuedNecklaces.exists_isFair_isEF1.{u_2} {n t : ℕ} {κ : Type u_2} [DecidableEq κ] (ht : 0
    < t) (b : Fin n → κ)
  (hb : ∀ (c : κ), t ∣ {m : Fin n | b m = c}.card) (v : Fin n → ℝ) (hv : 0 ≤ v) :
  ∃ (p : Fin n → Fin t), ValuedNecklaces.IsFair b p ∧ TopComb.FairDivision.IsEF1 v
    (ValuedNecklaces.bundle p)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.exists_isFair_isEF1

/--
info: 'ValuedNecklaces.exists_isFair_isEF1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.exists_isFair_isEF1

/--
info: def ValuedNecklaces.maxDiff.{u_1} : {n : ℕ} → {κ : Type u_1} → (Fin n → κ) → (Fin n → ℝ) →
    ℝ :=
fun {n : ℕ} {κ : Type u_1} (b : Fin n → κ) (v : Fin n → ℝ) =>
  ⨆ (q : { q : Fin n × Fin n // b q.1 = b q.2 }), v (↑q).1 - v (↑q).2
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.maxDiff

/--
info: 'ValuedNecklaces.maxDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.maxDiff

/--
info: ValuedNecklaces.isGreatest_maxDiff.{u_1} {n : ℕ} {κ : Type u_1} (hn : 0 < n) (b : Fin n →
    κ) (v : Fin n → ℝ) :
  IsGreatest {d : ℝ | ∃ (x : Fin n) (y : Fin n), b x = b y ∧ d = v x - v y}
    (ValuedNecklaces.maxDiff b v)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.isGreatest_maxDiff

/--
info: 'ValuedNecklaces.isGreatest_maxDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.isGreatest_maxDiff

/--
info: ValuedNecklaces.theorem_2_1 {n k : ℕ} (hn : 0 < n) (b : Fin n → Fin k)
  (hb : ∀ (c : Fin k), Even {m : Fin n | b m = c}.card) (v : Fin n → ℝ) (hv : 0 ≤ v) :
  ∃ (p : Fin n → Fin 2),
    ValuedNecklaces.IsFair b p ∧
      TopComb.Necklace.numCuts p ≤ k + 1 ∧
        (∃ x ∈ ValuedNecklaces.bundle p 0,
            ∃ y ∈ ValuedNecklaces.bundle p 1,
              b x = b y ∧
                0 ≤ ∑ m ∈ ValuedNecklaces.bundle p 0, v m - ∑ m ∈ ValuedNecklaces.bundle p 1, v m
    ∧
                  ∑ m ∈ ValuedNecklaces.bundle p 0, v m - ∑ m ∈ ValuedNecklaces.bundle p 1, v m ≤
    v x - v y) ∧
          TopComb.FairDivision.IsEF1 v (ValuedNecklaces.bundle p) ∧
            |∑ m ∈ ValuedNecklaces.bundle p 0, v m - ∑ m ∈ ValuedNecklaces.bundle p 1, v m| ≤
              ValuedNecklaces.maxDiff b v
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.theorem_2_1

/--
info: 'ValuedNecklaces.theorem_2_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.theorem_2_1

/--
info: ValuedNecklaces.exists_isFair_isEF1_two {n k : ℕ} (b : Fin n → Fin k)
  (hb : ∀ (c : Fin k), Even {m : Fin n | b m = c}.card) (v : Fin n → ℝ) (hv : 0 ≤ v) :
  ∃ (p : Fin n → Fin 2),
    ValuedNecklaces.IsFair b p ∧
      TopComb.Necklace.numCuts p ≤ k + 1 ∧ TopComb.FairDivision.IsEF1 v (ValuedNecklaces.bundle p)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.exists_isFair_isEF1_two

/--
info: 'ValuedNecklaces.exists_isFair_isEF1_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.exists_isFair_isEF1_two

/--
info: ValuedNecklaces.corollary_2_5 (m : ℕ) (v : Fin (2 * m) → ℝ) (hv : 0 ≤ v) :
  ∃ (p : Fin (2 * m) → Fin 2),
    (∀ (i : Fin 2), (ValuedNecklaces.bundle p i).card = m) ∧
      TopComb.Necklace.numCuts p ≤ 2 ∧ TopComb.FairDivision.IsEF1 v (ValuedNecklaces.bundle p)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.corollary_2_5

/--
info: 'ValuedNecklaces.corollary_2_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.corollary_2_5

/--
info: ValuedNecklaces.corollary_2_6 {n k : ℕ} (b : Fin n → Fin k) (hb : ∀ (c : Fin k), Even {m :
    Fin n | b m = c}.card)
  (u : Fin n → ℝ) (hu : 0 ≤ u) (w : Finset (Fin n) → ℝ) :
  ∃ (p : Fin n → Fin 2),
    ValuedNecklaces.IsFair b p ∧
      TopComb.Necklace.numCuts p ≤ k + 1 ∧
        ∃ (i : Fin 2) (j : Fin 2),
          i ≠ j ∧
            ∑ m ∈ ValuedNecklaces.bundle p j, u m - TopComb.FairDivision.maxValue u
    (ValuedNecklaces.bundle p j) ≤
                ∑ m ∈ ValuedNecklaces.bundle p i, u m ∧
              w (ValuedNecklaces.bundle p i) ≤ w (ValuedNecklaces.bundle p j)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.corollary_2_6

/--
info: 'ValuedNecklaces.corollary_2_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.corollary_2_6

/--
info: TopComb.hobby_rice (n : ℕ) (f : Fin n → ℝ → ℝ) (hf : ∀ (j : Fin n), IntervalIntegrable (f
    j) MeasureTheory.volume 0 1) :
  ∃ (g : ℝ → ℕ),
    MonotoneOn g (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc 0 1, g x ≤ n) ∧ ∀ (j : Fin n), ∫ (x : ℝ) in 0..1,
    f j x * (-1) ^ g x = 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.hobby_rice

/--
info: 'TopComb.hobby_rice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hobby_rice

/--
info: def ValuedNecklaces.topValue.{u_1} : {X : Type u_1} → (X → ℝ) → ℕ → Finset X → ℝ :=
fun {X : Type u_1} (v : X → ℝ) (c : ℕ) (B : Finset X) =>
  {S ∈ B.powerset | S.card ≤ c}.sup' ⋯ fun (S : Finset X) => ∑ x ∈ S, v x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.topValue

/--
info: 'ValuedNecklaces.topValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.topValue

/--
info: def ValuedNecklaces.IsEFc.{u_1, u_2} : {X : Type u_1} → {ι : Type u_2} → (X → ℝ) → ℕ → (ι →
    Finset X) → Prop :=
fun {X : Type u_1} {ι : Type u_2} (v : X → ℝ) (c : ℕ) (B : ι → Finset X) =>
  ∀ (i j : ι), ∑ x ∈ B j, v x - ValuedNecklaces.topValue v c (B j) ≤ ∑ x ∈ B i, v x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.IsEFc

/--
info: 'ValuedNecklaces.IsEFc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsEFc

/--
info: ValuedNecklaces.isEFc_one.{u_1, u_2} {X : Type u_1} {ι : Type u_2} {v : X → ℝ} (hv : 0 ≤ v)
    (B : ι → Finset X) :
  ValuedNecklaces.IsEFc v 1 B ↔ TopComb.FairDivision.IsEF1 v B
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.isEFc_one

/--
info: 'ValuedNecklaces.isEFc_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.isEFc_one

/--
info: def ValuedNecklaces.lowerColor : (t k m : ℕ) → 1 ≤ k → Fin (t * (k - 1) + t * m) → Fin k :=
fun (t k m : ℕ) (hk : 1 ≤ k) (i : Fin (t * (k - 1) + t * m)) => ⟨min (↑i / t) (k - 1), ⋯⟩
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.lowerColor

/--
info: 'ValuedNecklaces.lowerColor' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lowerColor

/--
info: def ValuedNecklaces.lowerValue : (t k m : ℕ) → Fin (t * (k - 1) + t * m) → ℝ :=
fun (t k m : ℕ) (i : Fin (t * (k - 1) + t * m)) => if t * (k - 1) + t * m ≤ ↑i + m then 1 else 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.lowerValue

/--
info: 'ValuedNecklaces.lowerValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lowerValue

/--
info: ValuedNecklaces.card_lowerColor {t k m : ℕ} (ht : 0 < t) (hk : 1 ≤ k) (c : Fin k) :
  {i : Fin (t * (k - 1) + t * m) | ValuedNecklaces.lowerColor t k m hk i = c}.card = if ↑c < k -
    1 then t else t * m
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.card_lowerColor

/--
info: 'ValuedNecklaces.card_lowerColor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.card_lowerColor

/--
info: ValuedNecklaces.theorem_1_4 {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) :
  ∃ (n : ℕ) (b : Fin n → Fin k) (v : Fin n → ℝ),
    (∀ (c : Fin k), 0 < {i : Fin n | b i = c}.card ∧ t ∣ {i : Fin n | b i = c}.card) ∧
      (∀ (i : Fin n), v i = 0 ∨ v i = 1) ∧
        ∀ (p : Fin n → Fin t),
          ValuedNecklaces.IsFair b p →
            TopComb.FairDivision.IsEF1 v (ValuedNecklaces.bundle p) → (t - 1) * (k + 1) ≤
    TopComb.Necklace.numCuts p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.theorem_1_4

/--
info: 'ValuedNecklaces.theorem_1_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.theorem_1_4

/--
info: ValuedNecklaces.theorem_3_3 {t k : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) (p : Fin (t * (k - 1) + t *
    t) → Fin t)
  (hfair : ValuedNecklaces.IsFair (ValuedNecklaces.lowerColor t k t hk) p)
  (hEF : TopComb.FairDivision.IsEF1 (ValuedNecklaces.lowerValue t k t) (ValuedNecklaces.bundle
    p)) :
  (t - 1) * (k + 1) ≤ TopComb.Necklace.numCuts p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.theorem_3_3

/--
info: 'ValuedNecklaces.theorem_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.theorem_3_3

/--
info: ValuedNecklaces.remark_3_4 {t k m : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) {c : ℕ} (hm : (t - 1) * c
    < m)
  (p : Fin (t * (k - 1) + t * m) → Fin t) (hfair : ValuedNecklaces.IsFair
    (ValuedNecklaces.lowerColor t k m hk) p)
  (hEF : ValuedNecklaces.IsEFc (ValuedNecklaces.lowerValue t k m) c (ValuedNecklaces.bundle p)) :
  (t - 1) * (k + 1) ≤ TopComb.Necklace.numCuts p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.remark_3_4

/--
info: 'ValuedNecklaces.remark_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.remark_3_4

/--
info: ValuedNecklaces.isEF1_bisection_iff.{u_1} {X : Type u_1} {v : X → ℝ} (hv : 0 ≤ v) {A B :
    Finset X} (hA : A.Nonempty)
  (h : ∑ x ∈ B, v x ≤ ∑ x ∈ A, v x) : TopComb.FairDivision.IsEF1 v ![A, B] ↔ ∃ x ∈ A, ∑ x ∈ A, v
    x - ∑ x ∈ B, v x ≤ v x
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.isEF1_bisection_iff

/--
info: 'ValuedNecklaces.isEF1_bisection_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.isEF1_bisection_iff

/--
info: ValuedNecklaces.lemma_3_1_a.{u_1} {X : Type u_1} {v : X → ℝ} {t : ℕ} (ht : 0 < t) (B : Fin
    t → Finset X) :
  TopComb.FairDivision.IsEF1 v B ↔
    (⋂ (i : Fin t), Set.Icc (TopComb.FairDivision.lowValue v (B i)) (∑ x ∈ B i, v x)).Nonempty
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_3_1_a

/--
info: 'ValuedNecklaces.lemma_3_1_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_3_1_a

/--
info: ValuedNecklaces.lemma_3_1_b.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X] (hv : 0 ≤ v)
    {D : Finset X} {x : X}
  (hx : x ∉ D) : ∑ y ∈ D, v y ∈ Set.Icc (TopComb.FairDivision.lowValue v (insert x D)) (∑ y ∈
    insert x D, v y)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_3_1_b

/--
info: 'ValuedNecklaces.lemma_3_1_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_3_1_b

/--
info: ValuedNecklaces.lemma_3_1_c.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X] (hv : 0 ≤ v)
    {D : Finset X} {x y : X}
  (hx : x ∉ D) (hy : y ∉ D) (hxy : v x ≤ v y) :
  ∑ z ∈ insert x D, v z ≤ ∑ z ∈ insert y D, v z ∧
    TopComb.FairDivision.lowValue v (insert x D) ≤ TopComb.FairDivision.lowValue v (insert y D)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_3_1_c

/--
info: 'ValuedNecklaces.lemma_3_1_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_3_1_c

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
info: ValuedNecklaces.lemma_3_2.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X] (hv : 0 ≤ v) {A
    B A' B' : Finset X}
  (hf : TopComb.FairDivision.IsFlip A B A' B') (h : ∑ x ∈ A, v x ≤ ∑ x ∈ B, v x) (h' : ∑ x ∈ B',
    v x ≤ ∑ x ∈ A', v x) :
  TopComb.FairDivision.IsEF1 v ![A, B] ∨ TopComb.FairDivision.IsEF1 v ![A', B']
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_3_2

/--
info: 'ValuedNecklaces.lemma_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_3_2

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
info: ValuedNecklaces.lemma_4_1.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X] (hv : 0 ≤ v) {m
    : ℕ} {a b : ℕ → X}
  (h : TopComb.FairDivision.IsFlipMatching m a b) :
  ∃ i ≤ m, TopComb.FairDivision.IsEF1 v ![TopComb.FairDivision.flipSet m a b i,
    TopComb.FairDivision.flipSet m b a i]
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_4_1

/--
info: 'ValuedNecklaces.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_4_1

/--
info: def ValuedNecklaces.lowLevel.{u_1} : {X : Type u_1} → (X → ℝ) → ℕ → (ℕ → Finset X) → (ℕ →
    Finset X) → ℝ :=
fun {X : Type u_1} (v : X → ℝ) (m : ℕ) (A B : ℕ → Finset X) =>
  (Finset.range (m + 1)).inf' ⋯ fun (i : ℕ) =>
    max (TopComb.FairDivision.lowValue v (A i)) (TopComb.FairDivision.lowValue v (B i))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.lowLevel

/--
info: 'ValuedNecklaces.lowLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lowLevel

/--
info: def ValuedNecklaces.highLevel.{u_1} : {X : Type u_1} → (X → ℝ) → ℕ → (ℕ → Finset X) → (ℕ →
    Finset X) → ℝ :=
fun {X : Type u_1} (v : X → ℝ) (m : ℕ) (A B : ℕ → Finset X) =>
  (Finset.range (m + 1)).sup' ⋯ fun (i : ℕ) => min (∑ x ∈ A i, v x) (∑ x ∈ B i, v x)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.highLevel

/--
info: 'ValuedNecklaces.highLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.highLevel

/--
info: ValuedNecklaces.lemma_4_4_a.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X] (hv : 0 ≤ v)
    {m : ℕ} {a b : ℕ → X}
  (h : TopComb.FairDivision.IsFlipMatching m a b) :
  (∃ i ≤ m,
      max (TopComb.FairDivision.lowValue v (TopComb.FairDivision.flipSet m a b i))
          (TopComb.FairDivision.lowValue v (TopComb.FairDivision.flipSet m b a i)) ≤
        min (∑ x ∈ TopComb.FairDivision.flipSet m a b i, v x) (∑ x ∈ TopComb.FairDivision.flipSet
    m b a i, v x)) ∧
    ValuedNecklaces.lowLevel v m (TopComb.FairDivision.flipSet m a b)
    (TopComb.FairDivision.flipSet m b a) ≤
      ValuedNecklaces.highLevel v m (TopComb.FairDivision.flipSet m a b)
    (TopComb.FairDivision.flipSet m b a)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_4_4_a

/--
info: 'ValuedNecklaces.lemma_4_4_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_4_4_a

/--
info: ValuedNecklaces.lemma_4_4_b.{u_1} {X : Type u_1} {v : X → ℝ} [DecidableEq X] (hv : 0 ≤ v)
    {m : ℕ} {a b : ℕ → X}
  (h : TopComb.FairDivision.IsFlipMatching m a b) {q : ℝ}
  (hq :
    q ∈
      Set.Icc (ValuedNecklaces.lowLevel v m (TopComb.FairDivision.flipSet m a b)
    (TopComb.FairDivision.flipSet m b a))
        (ValuedNecklaces.highLevel v m (TopComb.FairDivision.flipSet m a b)
    (TopComb.FairDivision.flipSet m b a))) :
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
#check ValuedNecklaces.lemma_4_4_b

/--
info: 'ValuedNecklaces.lemma_4_4_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_4_4_b

/--
info: def ValuedNecklaces.window : ℕ → ℕ → Finset ℕ :=
fun (m p : ℕ) => Finset.Ico p (p + m)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.window

/--
info: 'ValuedNecklaces.window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.window

/--
info: def ValuedNecklaces.windowCompl : ℕ → ℕ → ℕ → Finset ℕ :=
fun (m p g : ℕ) => Finset.Ico p (p + 2 * m) \ ValuedNecklaces.window m (p + g)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.windowCompl

/--
info: 'ValuedNecklaces.windowCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.windowCompl

/--
info: ValuedNecklaces.flipSet_window {m p g : ℕ} (hg : g ≤ m) :
  TopComb.FairDivision.flipSet m (fun (i : ℕ) => p + i) (fun (i : ℕ) => p + m + i) g =
    ValuedNecklaces.window m (p + g)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.flipSet_window

/--
info: 'ValuedNecklaces.flipSet_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.flipSet_window

/--
info: ValuedNecklaces.flipSet_windowCompl {m p g : ℕ} (hg : g ≤ m) :
  TopComb.FairDivision.flipSet m (fun (i : ℕ) => p + m + i) (fun (i : ℕ) => p + i) g =
    ValuedNecklaces.windowCompl m p g
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.flipSet_windowCompl

/--
info: 'ValuedNecklaces.flipSet_windowCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.flipSet_windowCompl

/--
info: def ValuedNecklaces.segHigh : (ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (c : ℕ → ℝ) (m p : ℕ) =>
  ValuedNecklaces.highLevel c m (fun (g : ℕ) => ValuedNecklaces.window m (p + g))
    (ValuedNecklaces.windowCompl m p)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.segHigh

/--
info: 'ValuedNecklaces.segHigh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.segHigh

/--
info: def ValuedNecklaces.segLow : (ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (c : ℕ → ℝ) (m p : ℕ) =>
  ValuedNecklaces.lowLevel c m (fun (g : ℕ) => ValuedNecklaces.window m (p + g))
    (ValuedNecklaces.windowCompl m p)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.segLow

/--
info: 'ValuedNecklaces.segLow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.segLow

/--
info: ValuedNecklaces.corollary_5_3_a {c : ℕ → ℝ} (hc : 0 ≤ c) (m p : ℕ) :
  ValuedNecklaces.segLow c m p ≤ ValuedNecklaces.segHigh c m p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.corollary_5_3_a

/--
info: 'ValuedNecklaces.corollary_5_3_a' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.corollary_5_3_a

/--
info: ValuedNecklaces.corollary_5_3_b {m p : ℕ} {c : ℕ → ℝ} (hc : 0 ≤ c) {q : ℝ}
  (hq : q ∈ Set.Icc (ValuedNecklaces.segLow c m p) (ValuedNecklaces.segHigh c m p)) :
  ∃ g ≤ m,
    q ∈
        Set.Icc (TopComb.FairDivision.lowValue c (ValuedNecklaces.window m (p + g)))
          (∑ i ∈ ValuedNecklaces.window m (p + g), c i) ∧
      q ∈
        Set.Icc (TopComb.FairDivision.lowValue c (ValuedNecklaces.windowCompl m p g))
          (∑ i ∈ ValuedNecklaces.windowCompl m p g, c i)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.corollary_5_3_b

/--
info: 'ValuedNecklaces.corollary_5_3_b' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.corollary_5_3_b

/--
info: ValuedNecklaces.lemma_5_4 {m : ℕ} {c : ℕ → ℝ} (hc : 0 ≤ c) (hm : 1 ≤ m) (p : ℕ) :
  ValuedNecklaces.segLow c m (p + 1) ≤ ValuedNecklaces.segHigh c m p ∧
    ValuedNecklaces.segLow c m p ≤ ValuedNecklaces.segHigh c m (p + 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_5_4

/--
info: 'ValuedNecklaces.lemma_5_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_5_4

/--
info: ValuedNecklaces.corollary_4_2 (m : ℕ) (a : Fin (2 * m) → ℝ) (ha : 0 ≤ a) :
  ∃ g ≤ m,
    ∃ (P : Fin (2 * m) → Fin 2),
      (∀ (x : Fin (2 * m)), P x = 0 ↔ ↑x ∈ Finset.Ico g (g + m)) ∧
        (∀ (i : Fin 2), (ValuedNecklaces.bundle P i).card = m) ∧
          TopComb.FairDivision.IsEF1 a (ValuedNecklaces.bundle P) ∧ TopComb.Necklace.numCuts P ≤ 2
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.corollary_4_2

/--
info: 'ValuedNecklaces.corollary_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.corollary_4_2

/--
info: def ValuedNecklaces.IsTooLarge : (ℕ → ℝ) → ℕ → ℕ → Prop :=
fun (c : ℕ → ℝ) (m p : ℕ) =>
  ValuedNecklaces.segHigh c m (p + m) < TopComb.FairDivision.lowValue c (ValuedNecklaces.window m
    p)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.IsTooLarge

/--
info: 'ValuedNecklaces.IsTooLarge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsTooLarge

/--
info: def ValuedNecklaces.IsTooSmall : (ℕ → ℝ) → ℕ → ℕ → Prop :=
fun (c : ℕ → ℝ) (m p : ℕ) => ∑ i ∈ ValuedNecklaces.window m p, c i < ValuedNecklaces.segLow c m
    (p + m)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.IsTooSmall

/--
info: 'ValuedNecklaces.IsTooSmall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsTooSmall

/--
info: def ValuedNecklaces.IsGood : (ℕ → ℝ) → ℕ → ℕ → Prop :=
fun (c : ℕ → ℝ) (m p : ℕ) => ¬ValuedNecklaces.IsTooLarge c m p ∧ ¬ValuedNecklaces.IsTooSmall c m p
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.IsGood

/--
info: 'ValuedNecklaces.IsGood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsGood

/--
info: ValuedNecklaces.lemma_5_6 {m p : ℕ} {c : ℕ → ℝ} (hc : 0 ≤ c) (hp : ValuedNecklaces.IsGood c
    m p) :
  ∃ g ≤ m,
    TopComb.FairDivision.IsEF1 c
      ![ValuedNecklaces.window m p, ValuedNecklaces.window m (p + m + g),
    ValuedNecklaces.windowCompl m (p + m) g]
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_5_6

/--
info: 'ValuedNecklaces.lemma_5_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_5_6

/--
info: ValuedNecklaces.lemma_5_7 {m : ℕ} {c : ℕ → ℝ} (hc : 0 ≤ c) (hper : ∀ (i : ℕ), c (i + 3 * m)
    = c i) (p : ℕ) :
  (∃ j < 3, ¬ValuedNecklaces.IsTooLarge c m (p + j * m)) ∧ ∃ j < 3, ¬ValuedNecklaces.IsTooSmall c
    m (p + j * m)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_5_7

/--
info: 'ValuedNecklaces.lemma_5_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_5_7

/--
info: ValuedNecklaces.lemma_5_8 {m : ℕ} {c : ℕ → ℝ} (hc : 0 ≤ c) (hm : 1 ≤ m) (p : ℕ) :
  ¬(ValuedNecklaces.IsTooLarge c m p ∧ ValuedNecklaces.IsTooSmall c m (p + 1)) ∧
    ¬(ValuedNecklaces.IsTooSmall c m p ∧ ValuedNecklaces.IsTooLarge c m (p + 1))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.lemma_5_8

/--
info: 'ValuedNecklaces.lemma_5_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.lemma_5_8

/--
info: ValuedNecklaces.theorem_5_1 {m : ℕ} (hm : 1 ≤ m) (a : Fin (3 * m) → ℝ) (ha : 0 ≤ a) :
  ∃ (p : Fin (3 * m) → Fin 3),
    (∀ (i : Fin 3), (ValuedNecklaces.bundle p i).card = m) ∧
      TopComb.FairDivision.IsEF1 a (ValuedNecklaces.bundle p) ∧ TopComb.Necklace.numCuts p ≤ 4
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.theorem_5_1

/--
info: 'ValuedNecklaces.theorem_5_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.theorem_5_1

/--
info: ValuedNecklaces.theorem_1_5 {m t : ℕ} (ht : t = 2 ∨ t = 3) (hm : 1 ≤ m) (a : Fin (t * m) →
    ℝ) (ha : 0 ≤ a) :
  ∃ (p : Fin (t * m) → Fin t),
    (∀ (i : Fin t), (ValuedNecklaces.bundle p i).card = m) ∧
      TopComb.FairDivision.IsEF1 a (ValuedNecklaces.bundle p) ∧ TopComb.Necklace.numCuts p ≤ 2 *
    (t - 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.theorem_1_5

/--
info: 'ValuedNecklaces.theorem_1_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.theorem_1_5

/--
info: def ValuedNecklaces.side : {n : ℕ} → Finset (Fin n) → Fin n → Fin 2 :=
fun {n : ℕ} (A : Finset (Fin n)) (e : Fin n) => if e ∈ A then 0 else 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.side

/--
info: 'ValuedNecklaces.side' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.side

/--
info: ValuedNecklaces.forall_isFair_iff.{u_1} {n m : ℕ} {κ : Type u_1} [DecidableEq κ] {b : Fin n
    → κ} {x y : ℕ → Fin n}
  (h : TopComb.FairDivision.IsFlipMatching m x y) (hn : n = 2 * m) :
  (∀ i ≤ m, ValuedNecklaces.IsFair b (ValuedNecklaces.side (TopComb.FairDivision.flipSet m x y
    i))) ↔
    ∀ i < m, b (x i) = b (y i)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.forall_isFair_iff

/--
info: 'ValuedNecklaces.forall_isFair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.forall_isFair_iff

/--
info: structure ValuedNecklaces.IsFairFlippingSequence.{u_1} {n : ℕ} {κ : Type u_1} [DecidableEq
    κ] (b : Fin n → κ) (r m : ℕ)
  (x y : ℕ → Fin n) : Prop
number of parameters: 8
fields:
  ValuedNecklaces.IsFairFlippingSequence.matching : TopComb.FairDivision.IsFlipMatching m x y
  ValuedNecklaces.IsFairFlippingSequence.card : n = 2 * m
  ValuedNecklaces.IsFairFlippingSequence.fair : ∀ i ≤ m,
      ValuedNecklaces.IsFair b (ValuedNecklaces.side (TopComb.FairDivision.flipSet m x y i))
  ValuedNecklaces.IsFairFlippingSequence.cuts : ∀ i ≤ m,
      TopComb.Necklace.numCuts (ValuedNecklaces.side (TopComb.FairDivision.flipSet m x y i)) ≤ r
constructor:
  ValuedNecklaces.IsFairFlippingSequence.mk.{u_1} {n : ℕ} {κ : Type u_1} [DecidableEq κ] {b : Fin
    n → κ} {r m : ℕ}
    {x y : ℕ → Fin n} (matching : TopComb.FairDivision.IsFlipMatching m x y) (card : n = 2 * m)
    (fair : ∀ i ≤ m, ValuedNecklaces.IsFair b (ValuedNecklaces.side (TopComb.FairDivision.flipSet
    m x y i)))
    (cuts : ∀ i ≤ m, TopComb.Necklace.numCuts (ValuedNecklaces.side (TopComb.FairDivision.flipSet
    m x y i)) ≤ r) :
    ValuedNecklaces.IsFairFlippingSequence b r m x y
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.IsFairFlippingSequence

/--
info: 'ValuedNecklaces.IsFairFlippingSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsFairFlippingSequence

/--
info: def ValuedNecklaces.cutNumber.{u_1} : {n : ℕ} → {κ : Type u_1} → [DecidableEq κ] → (Fin n →
    κ) → ℕ :=
fun {n : ℕ} {κ : Type u_1} [DecidableEq κ] (b : Fin n → κ) =>
  sInf {r : ℕ | ∃ (m : ℕ) (x : ℕ → Fin n) (y : ℕ → Fin n), ValuedNecklaces.IsFairFlippingSequence
    b r m x y}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.cutNumber

/--
info: 'ValuedNecklaces.cutNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.cutNumber

/--
info: ValuedNecklaces.cutNumber_le_iff.{u_1} {n r : ℕ} {κ : Type u_1} [DecidableEq κ] {b : Fin n
    → κ} (hn : 0 < n)
  (hb : ∀ (c : κ), 2 ∣ {e : Fin n | b e = c}.card) :
  ValuedNecklaces.cutNumber b ≤ r ↔
    ∃ (m : ℕ) (x : ℕ → Fin n) (y : ℕ → Fin n), ValuedNecklaces.IsFairFlippingSequence b r m x y
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.cutNumber_le_iff

/--
info: 'ValuedNecklaces.cutNumber_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.cutNumber_le_iff

/--
info: ValuedNecklaces.IsFairFlippingSequence.exists_isEF1.{u_1} {n m r : ℕ} {κ : Type u_1}
    [DecidableEq κ] {b : Fin n → κ}
  {x y : ℕ → Fin n} (h : ValuedNecklaces.IsFairFlippingSequence b r m x y) {v : Fin n → ℝ} (hv :
    0 ≤ v) :
  ∃ i ≤ m,
    TopComb.FairDivision.IsEF1 v (ValuedNecklaces.bundle (ValuedNecklaces.side
    (TopComb.FairDivision.flipSet m x y i)))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.IsFairFlippingSequence.exists_isEF1

/--
info: 'ValuedNecklaces.IsFairFlippingSequence.exists_isEF1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsFairFlippingSequence.exists_isEF1

/--
info: ValuedNecklaces.exists_isFairFlippingSequence.{u_1} {n : ℕ} {κ : Type u_1} [DecidableEq κ]
    {b : Fin n → κ} (hn : 0 < n)
  (hb : ∀ (c : κ), 2 ∣ {e : Fin n | b e = c}.card) :
  ∃ (m : ℕ) (x : ℕ → Fin n) (y : ℕ → Fin n), ValuedNecklaces.IsFairFlippingSequence b n m x y
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.exists_isFairFlippingSequence

/--
info: 'ValuedNecklaces.exists_isFairFlippingSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.exists_isFairFlippingSequence

/--
info: def ValuedNecklaces.flipGraph.{u_1} : {n : ℕ} →
  {κ : Type u_1} →
    [inst : DecidableEq κ] →
      (b : Fin n → κ) →
        (r : ℕ) → SimpleGraph { p : Fin n → Fin 2 // ValuedNecklaces.IsFair b p ∧
    TopComb.Necklace.numCuts p ≤ r } :=
fun {n : ℕ} {κ : Type u_1} [DecidableEq κ] (b : Fin n → κ) (r : ℕ) =>
  {
    Adj := fun (p q : { p : Fin n → Fin 2 // ValuedNecklaces.IsFair b p ∧
    TopComb.Necklace.numCuts p ≤ r }) =>
      ∃ (e₁ : Fin n) (e₂ : Fin n), b e₁ = b e₂ ∧ ↑p e₁ ≠ ↑p e₂ ∧ ↑q = ↑p ∘ ⇑(Equiv.swap e₁ e₂),
    symm := ⋯, loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.flipGraph

/--
info: 'ValuedNecklaces.flipGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.flipGraph

/--
info: ValuedNecklaces.proposition_4_12.{u_1} {n r : ℕ} {κ : Type u_1} [DecidableEq κ] {b : Fin n
    → κ}
  {p q : { p : Fin n → Fin 2 // ValuedNecklaces.IsFair b p ∧ TopComb.Necklace.numCuts p ≤ r }}
  (w : (ValuedNecklaces.flipGraph b r).Walk p q) (h0 : ValuedNecklaces.bundle (↑q) 0 =
    ValuedNecklaces.bundle (↑p) 1)
  (h1 : ValuedNecklaces.bundle (↑q) 1 = ValuedNecklaces.bundle (↑p) 0) {v : Fin n → ℝ} (hv : 0 ≤
    v) :
  ∃ (s : Fin n → Fin 2),
    ValuedNecklaces.IsFair b s ∧
      TopComb.Necklace.numCuts s ≤ r ∧ TopComb.FairDivision.IsEF1 v (ValuedNecklaces.bundle s)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.proposition_4_12

/--
info: 'ValuedNecklaces.proposition_4_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.proposition_4_12

/--
info: def ValuedNecklaces.IsPart.{u_1} : {n : ℕ} →
  {κ : Type u_1} → [DecidableEq κ] → (Fin n → κ) → ℕ → Finset (Fin n) → Prop :=
fun {n : ℕ} {κ : Type u_1} [DecidableEq κ] (b : Fin n → κ) (r : ℕ) (A : Finset (Fin n)) =>
  ∃ (p : Fin n → Fin 2),
    ValuedNecklaces.IsFair b p ∧ TopComb.Necklace.numCuts p ≤ r ∧ ∃ (i : Fin 2),
    ValuedNecklaces.bundle p i = A
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.IsPart

/--
info: 'ValuedNecklaces.IsPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.IsPart

/--
info: ValuedNecklaces.proposition_4_6.{u_1} {n m r : ℕ} {κ : Type u_1} [DecidableEq κ] {b : Fin n
    → κ} (hm : 0 < m)
  (hn : n = 2 * m) (hb : ∀ (c : κ), 2 ∣ {e : Fin n | b e = c}.card) :
  ValuedNecklaces.cutNumber b ≤ r ↔
    ∃ (z : ℕ → Fin n),
      (∀ (j : ℕ), z (j + 2 * m) = z j) ∧
        Set.InjOn z (Set.Iio (2 * m)) ∧ ∀ (j : ℕ), ValuedNecklaces.IsPart b r (Finset.image z
    (Finset.Ico j (j + m)))
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.proposition_4_6

/--
info: 'ValuedNecklaces.proposition_4_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.proposition_4_6

/--
info: ValuedNecklaces.theorem_4_7.{u_2} {κ : Type u_2} [DecidableEq κ] {n : ℕ} [Fintype κ] (b :
    Fin n → κ)
  (hb : ∀ (c : κ), {e : Fin n | b e = c}.card = 2) : ValuedNecklaces.cutNumber b ≤ Fintype.card κ
    + 1
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.theorem_4_7

/--
info: 'ValuedNecklaces.theorem_4_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.theorem_4_7

/--
info: ValuedNecklaces.theorem_4_7_exists.{u_2} {κ : Type u_2} [DecidableEq κ] {n : ℕ} [Fintype κ]
  (hn : 0 < n) (b : Fin n → κ) (hb : ∀ (c : κ), {e : Fin n | b e = c}.card = 2) :
  ∃ (m : ℕ) (x : ℕ → Fin n) (y : ℕ → Fin n),
    ValuedNecklaces.IsFairFlippingSequence b (Fintype.card κ + 1) m x y
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.theorem_4_7_exists

/--
info: 'ValuedNecklaces.theorem_4_7_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.theorem_4_7_exists

/--
info: def ValuedNecklaces.sixTwoTwo : Fin 10 → Fin 2 :=
![0, 0, 0, 0, 0, 0, 1, 1, 0, 0]
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.sixTwoTwo

/--
info: 'ValuedNecklaces.sixTwoTwo' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.sixTwoTwo

/--
info: def ValuedNecklaces.tableLeft : ℕ → Fin 10 :=
fun (j : ℕ) => [0, 1, 2, 3, 6].getD j 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.tableLeft

/--
info: 'ValuedNecklaces.tableLeft' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.tableLeft

/--
info: def ValuedNecklaces.tableRight : ℕ → Fin 10 :=
fun (j : ℕ) => [4, 5, 8, 9, 7].getD j 0
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.tableRight

/--
info: 'ValuedNecklaces.tableRight' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.tableRight

/--
info: ValuedNecklaces.isFairFlippingSequence_table :
  ValuedNecklaces.IsFairFlippingSequence ValuedNecklaces.sixTwoTwo 4 5 ValuedNecklaces.tableLeft
    ValuedNecklaces.tableRight
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.isFairFlippingSequence_table

/--
info: 'ValuedNecklaces.isFairFlippingSequence_table' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.isFairFlippingSequence_table

/--
info: ValuedNecklaces.proposition_4_9 : ValuedNecklaces.cutNumber ValuedNecklaces.sixTwoTwo = 4
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.proposition_4_9

/--
info: 'ValuedNecklaces.proposition_4_9' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.proposition_4_9

/--
info: def ValuedNecklaces.appendPair.{u_1} : {n : ℕ} → {κ : Type u_1} → (Fin n → κ) → Fin (n + 2)
    → Option κ :=
fun {n : ℕ} {κ : Type u_1} (b : Fin n → κ) (e : Fin (n + 2)) => if h : ↑e < n then some (b ⟨↑e,
    h⟩) else none
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print ValuedNecklaces.appendPair

/--
info: 'ValuedNecklaces.appendPair' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.appendPair

/--
info: ValuedNecklaces.proposition_4_10.{u_1} {n : ℕ} {κ : Type u_1} [DecidableEq κ] {b : Fin n →
    κ} (hn : 0 < n)
  (hb : ∀ (c : κ), 2 ∣ {e : Fin n | b e = c}.card) :
  ValuedNecklaces.cutNumber b + 1 ≤ ValuedNecklaces.cutNumber (ValuedNecklaces.appendPair b)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.proposition_4_10

/--
info: 'ValuedNecklaces.proposition_4_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.proposition_4_10

/--
info: ValuedNecklaces.cutNumber_comp.{u_1, u_2} {n : ℕ} {κ : Type u_1} {κ' : Type u_2}
    [DecidableEq κ] [DecidableEq κ']
  {b : Fin n → κ} {g : κ → κ'} (hg : Function.Injective g) :
  ValuedNecklaces.cutNumber (g ∘ b) = ValuedNecklaces.cutNumber b
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.cutNumber_comp

/--
info: 'ValuedNecklaces.cutNumber_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.cutNumber_comp

/--
info: ValuedNecklaces.proposition_4_10_exists {k : ℕ} (hk : 2 ≤ k) :
  ∃ (n : ℕ) (b : Fin n → Fin k),
    (∀ (c : Fin k), 2 ∣ {e : Fin n | b e = c}.card) ∧ Function.Surjective b ∧ k + 2 ≤
    ValuedNecklaces.cutNumber b
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check ValuedNecklaces.proposition_4_10_exists

/--
info: 'ValuedNecklaces.proposition_4_10_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ValuedNecklaces.proposition_4_10_exists
