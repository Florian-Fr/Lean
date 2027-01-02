module

import KneserBoxicity.Preliminaries
import KneserBoxicity.UpperBound
import KneserBoxicity.LowerBound
import KneserBoxicity.Main

/-! The statements of the results of arXiv:2611.17183, the definitions in them, and the axioms. -/
open KneserBoxicity TopComb

/--
info: def SimpleGraph.kneserGraph.{u_4} : (V : Type u_4) → (r : ℕ) → SimpleGraph { s // s.card =
    r } :=
fun V r => { Adj := fun s t => s ≠ t ∧ Disjoint ↑s ↑t, symm := ⋯, loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print SimpleGraph.kneserGraph

/--
info: 'SimpleGraph.kneserGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SimpleGraph.kneserGraph

/--
info: @[reducible] def KneserBoxicity.K : (n k : ℕ) → SimpleGraph { A // A.card = k } :=
fun n k => SimpleGraph.kneserGraph (Fin n) k
-/
#guard_msgs (whitespace := lax) in
#print KneserBoxicity.K

/--
info: 'KneserBoxicity.K' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.K

/--
info: def TopComb.Boxicity.intersectionDim.{u} : {V : Type u} → Set (SimpleGraph V) → SimpleGraph
    V → ℕ :=
fun {V : Type u} (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) =>
  sInf {ℓ : ℕ | ∃ (H : Fin ℓ → SimpleGraph V), (∀ (i : Fin ℓ), H i ∈ 𝒜) ∧ G = ⨅ (i : Fin ℓ),
    H i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.intersectionDim

/--
info: def TopComb.Boxicity.coveringNumber.{u} : {V : Type u} → Set (SimpleGraph V) → SimpleGraph V
    → ℕ :=
fun {V : Type u} (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) =>
  sInf {ℓ : ℕ | ∃ (H : Fin ℓ → SimpleGraph V), (∀ (i : Fin ℓ), H i ∈ 𝒜) ∧ G = ⨆ (i : Fin ℓ),
    H i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.coveringNumber

/--
info: def TopComb.Boxicity.boxicity.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  sInf {d : ℕ | ∃ (a : V → Fin d → ℝ) (b : V → Fin d → ℝ), Boxicity.IsBoxRepresentation G a b}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.boxicity

/--
info: def TopComb.Boxicity.IsBoxRepresentation.{u_1} : {V : Type u_1} →
  {d : ℕ} → SimpleGraph V → (V → Fin d → ℝ) → (V → Fin d → ℝ) → Prop :=
fun {V : Type u_1} {d : ℕ} (G : SimpleGraph V) (a b : V → Fin d → ℝ) =>
  (∀ (v : V), a v ≤ b v) ∧ ∀ (u v : V), u ≠ v → (G.Adj u v ↔ (Set.Icc (a u) (b u) ∩ Set.Icc (a v)
    (b v)).Nonempty)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.IsBoxRepresentation

/--
info: def TopComb.Boxicity.IsIntervalGraph.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  ∃ (a : V → ℝ) (b : V → ℝ),
    (∀ (v : V), a v ≤ b v) ∧ ∀ (u v : V), u ≠ v → (G.Adj u v ↔ (Set.Icc (a u) (b u) ∩ Set.Icc (a
    v) (b v)).Nonempty)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.IsIntervalGraph

/--
info: def TopComb.Boxicity.IsC4Free.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V} G => ¬(SimpleGraph.cycleGraph 4).IsIndContained G
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Boxicity.IsC4Free

/--
info: def TopComb.Boxicity.IsTwoK2Free.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V} G => ¬Boxicity.twoK2.IsIndContained G
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Boxicity.IsTwoK2Free

/--
info: @[reducible] def TopComb.Boxicity.twoK2 : SimpleGraph (Fin 2 ⊕ Fin 2) :=
SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 2)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Boxicity.twoK2

/--
info: KneserBoxicity.K_adj {n k : ℕ} (hk : 1 ≤ k) {A B : { A // A.card = k }} : (K n k).Adj A B ↔
    Disjoint ↑A ↑B
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.K_adj

/--
info: 'KneserBoxicity.K_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.K_adj

/--
info: KneserBoxicity.compl_K_adj {n k : ℕ} (hk : 1 ≤ k) {A B : { A // A.card = k }} :
  (K n k)ᶜ.Adj A B ↔ A ≠ B ∧ ¬Disjoint ↑A ↑B
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.compl_K_adj

/--
info: 'KneserBoxicity.compl_K_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.compl_K_adj

/--
info: KneserBoxicity.boxicity_eq.{u} {V : Type u} (G : SimpleGraph V) :
  Boxicity.boxicity G = Boxicity.intersectionDim {H | Boxicity.IsIntervalGraph H} G
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.boxicity_eq

/--
info: 'KneserBoxicity.boxicity_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.boxicity_eq

/--
info: KneserBoxicity.coveringNumber_eq.{u} {V : Type u} (𝒜 : Set (SimpleGraph V)) (G :
    SimpleGraph V) :
  Boxicity.coveringNumber 𝒜 G = Boxicity.intersectionDim {H | Hᶜ ∈ 𝒜} Gᶜ
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.coveringNumber_eq

/--
info: 'KneserBoxicity.coveringNumber_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.coveringNumber_eq

/--
info: KneserBoxicity.observation_2_2.{u} {V W : Type u} [Finite V] (𝒜 : (V : Type u) → Set
    (SimpleGraph V))
  (h𝒜 : ∀ (V : Type u) (u v : V), ⊤ \ SimpleGraph.edge u v ∈ 𝒜 V)
  (hdel : ∀ (V W : Type u) (f : W ↪ V), ∀ H ∈ 𝒜 V, SimpleGraph.comap (⇑f) H ∈ 𝒜 W) {G :
    SimpleGraph V}
  {H : SimpleGraph W} (hH : H.IsIndContained G) : Boxicity.intersectionDim (𝒜 W) H ≤
    Boxicity.intersectionDim (𝒜 V) G
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.observation_2_2

/--
info: 'KneserBoxicity.observation_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.observation_2_2

/--
info: KneserBoxicity.theorem_3_2 {d : ℕ} (hd : (1 : ℕ) ≤ d)
  (C : Fin d → Set ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ)))
  (hC : ∀ (i : Fin d), IsOpen (C i) ∨ IsClosed (C i)) (hcov : ⋃ i, C i = Set.univ) : ∃ j, ∃ x ∈ C
    j, -x ∈ C j
-/
#guard_msgs (whitespace := lax) in
set_option pp.numericTypes true in
#check KneserBoxicity.theorem_3_2

/--
info: 'KneserBoxicity.theorem_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.theorem_3_2

/--
info: KneserBoxicity.lemma_3_3 {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
  ∃ x, ∀ (a : EuclideanSpace ℝ (Fin d)), a ≠ 0 → {i | inner ℝ a ↑(x i) = 0}.card < d
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.lemma_3_3

/--
info: 'KneserBoxicity.lemma_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.lemma_3_3

/--
info: def KneserBoxicity.HasIndex : (n : ℕ) → ℕ → ℕ → Finset (Fin n) → Prop :=
fun n k j S => (∀ x ∈ S, j ≤ ↑x) ∧ (j = n - 2 * k - 1 ∨ ∃ x ∈ S, ↑x = j)
-/
#guard_msgs (whitespace := lax) in
#print KneserBoxicity.HasIndex

/--
info: 'KneserBoxicity.HasIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.HasIndex

/--
info: def KneserBoxicity.indexGraph : (n k : ℕ) → ℕ → SimpleGraph { A // A.card = k } :=
fun n k j => { Adj := fun A B => A ≠ B ∧ ¬Disjoint ↑A ↑B ∧ HasIndex n k j (↑A ∪ ↑B), symm := ⋯,
    loopless := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print KneserBoxicity.indexGraph

/--
info: 'KneserBoxicity.indexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.indexGraph

/--
info: KneserBoxicity.isTwoK2Free_indexGraph {n k : ℕ} (hn : 2 * k + 1 ≤ n) (j : ℕ) :
    Boxicity.IsTwoK2Free (indexGraph n k j)
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.isTwoK2Free_indexGraph

/--
info: 'KneserBoxicity.isTwoK2Free_indexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.isTwoK2Free_indexGraph

/--
info: KneserBoxicity.compl_K_eq_iSup {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) : (K n k)ᶜ = ⨆
    j, indexGraph n k ↑j
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.compl_K_eq_iSup

/--
info: 'KneserBoxicity.compl_K_eq_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.compl_K_eq_iSup

/--
info: KneserBoxicity.lemma_3_1 {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
  Boxicity.coveringNumber {H | Boxicity.IsTwoK2Free H} (K n k)ᶜ ≤ n - 2 * k
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.lemma_3_1

/--
info: 'KneserBoxicity.lemma_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.lemma_3_1

/--
info: KneserBoxicity.le_of_compl_K_eq_iSup {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) {ℓ : ℕ}
  (H : Fin ℓ → SimpleGraph { A // A.card = k }) (hH : ∀ (i : Fin ℓ), Boxicity.IsTwoK2Free (H i))
  (hG : (K n k)ᶜ = ⨆ i, H i) : n - 2 * k ≤ ℓ
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.le_of_compl_K_eq_iSup

/--
info: 'KneserBoxicity.le_of_compl_K_eq_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.le_of_compl_K_eq_iSup

/--
info: KneserBoxicity.lemma_3_4 {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
  n - 2 * k ≤ Boxicity.coveringNumber {H | Boxicity.IsTwoK2Free H} (K n k)ᶜ
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.lemma_3_4

/--
info: 'KneserBoxicity.lemma_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.lemma_3_4

/--
info: KneserBoxicity.theorem_1_2 {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
  Boxicity.intersectionDim {H | Boxicity.IsC4Free H} (K n k) = n - 2 * k
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.theorem_1_2

/--
info: 'KneserBoxicity.theorem_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.theorem_1_2

/--
info: KneserBoxicity.theorem_1_2_of_subset {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
  {𝒜 : Set (SimpleGraph { A // A.card = k })} (h : ∀ H ∈ 𝒜, Boxicity.IsC4Free H)
  (h𝒜 : ∀ (A B : { A // A.card = k }), ⊤ \ SimpleGraph.edge A B ∈ 𝒜) : n - 2 * k ≤
    Boxicity.intersectionDim 𝒜 (K n k)
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.theorem_1_2_of_subset

/--
info: 'KneserBoxicity.theorem_1_2_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.theorem_1_2_of_subset

/--
info: KneserBoxicity.corollary_1_3 {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) : n - 2 * k ≤
    Boxicity.boxicity (K n k)
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.corollary_1_3

/--
info: 'KneserBoxicity.corollary_1_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.corollary_1_3

/--
info: KneserBoxicity.corollary_1_3_of_isBoxRepresentation {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1
    ≤ n) {d : ℕ}
  {a b : { A // A.card = k } → Fin d → ℝ} (h : Boxicity.IsBoxRepresentation (K n k) a b) : n - 2
    * k ≤ d
-/
#guard_msgs (whitespace := lax) in
#check KneserBoxicity.corollary_1_3_of_isBoxRepresentation

/--
info: 'KneserBoxicity.corollary_1_3_of_isBoxRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KneserBoxicity.corollary_1_3_of_isBoxRepresentation
