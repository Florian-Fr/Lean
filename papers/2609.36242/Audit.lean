module

import DimensionalHelly.Defs
import DimensionalHelly.Preliminaries
import DimensionalHelly.TopDimensional
import DimensionalHelly.Colorful
import DimensionalHelly.Retaining
import DimensionalHelly.GoodColors
import DimensionalHelly.Geometric
import DimensionalHelly.GeometricMain
import DimensionalHelly.Certificates
import DimensionalHelly.KimLew
import DimensionalHelly.PositiveCases
import DimensionalHelly.SkeletonJoin
import DimensionalHelly.Sharpness

/-! The statements of the results of arXiv:2609.36242, the definitions in them, and the axioms. -/
open DimensionalHelly TopComb TopComb.Leray Finset

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.pos.{u_1} : {α : Type u_1} → [LinearOrder α] → Finset α → α → ℕ :=
fun {α : Type u_1} [LinearOrder α] (s : Finset α) (v : α) => #({x ∈ s | x < v})
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.pos

/--
info: 'TopComb.SetChain.pos' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.pos

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.sgn.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Finset α → α → R :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (s : Finset α) (v : α) => (-1) ^
    SetChain.pos s v
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.sgn

/--
info: 'TopComb.SetChain.sgn' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.sgn

/--
info: def TopComb.SetChain.bdFace.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → Finset α → Finset α →₀ R :=
fun {α} [LinearOrder α] R [CommRing R] s => ∑ v ∈ s, SetChain.sgn R s v • Finsupp.single (s.erase
    v) 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.bdFace

/--
info: 'TopComb.SetChain.bdFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bdFace

/--
info: def TopComb.SetChain.bd.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [inst : CommRing R] → (Finset α →₀ R) →ₗ[R] Finset α →₀ R :=
fun {α} [LinearOrder α] R [CommRing R] => Finsupp.linearCombination R (SetChain.bdFace R)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.bd

/--
info: 'TopComb.SetChain.bd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.bd

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.supp.{u_1, u_2} : {α : Type u_1} →
  (R : Type u_2) → [inst : CommRing R] → Set (Finset α) → ℕ → (Finset α →₀ R) → Prop :=
fun {α : Type u_1} (R : Type u_2) [CommRing R] (S : Set (Finset α)) (n : ℕ) (c : Finset α →₀ R) =>
  c ∈ Finsupp.supported R R (SetChain.faces S n)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.supp

/--
info: 'TopComb.SetChain.supp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.supp

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.HZero.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → ℕ → Prop :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) (k : ℕ) =>
  ∀ (z : Finset α →₀ R),
    SetChain.supp R S (k + 1) z →
      (SetChain.bd R) z = 0 → ∃ (y : Finset α →₀ R), SetChain.supp R S (k + 2) y ∧ (SetChain.bd
    R) y = z
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.HZero

/--
info: 'TopComb.SetChain.HZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.HZero

set_option pp.funBinderTypes true in
/--
info: def TopComb.SetChain.Acyc.{u_2, u_3} : (R : Type u_2) →
  [CommRing R] → {β : Type u_3} → [LinearOrder β] → Set (Finset β) → ℕ → Prop :=
fun (R : Type u_2) [CommRing R] {β : Type u_3} [LinearOrder β] (S : Set (Finset β)) (j : ℕ) =>
  ∀ (z : Finset β →₀ R),
    SetChain.supp R S j z →
      (SetChain.bd R) z = 0 → ∃ (y : Finset β →₀ R), SetChain.supp R S (j + 1) y ∧ (SetChain.bd
    R) y = z
-/
#guard_msgs (whitespace := lax) in
#print TopComb.SetChain.Acyc

/--
info: 'TopComb.SetChain.Acyc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.Acyc

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.induced.{u_1} : {α : Type u_1} → Set (Finset α) → Finset α → Set (Finset
    α) :=
fun {α : Type u_1} (S : Set (Finset α)) (W : Finset α) => {s : Finset α | s ∈ S ∧ s ⊆ W}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.induced

/--
info: 'TopComb.Leray.induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.induced

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.link.{u_1} : {α : Type u_1} → [DecidableEq α] → Set (Finset α) → Finset α
    → Set (Finset α) :=
fun {α : Type u_1} [DecidableEq α] (S : Set (Finset α)) (σ : Finset α) => {s : Finset α |
    Disjoint s σ ∧ s ∪ σ ∈ S}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.link

/--
info: 'TopComb.Leray.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.link

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.IsLeray.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → ℕ → Set (Finset α) → Prop :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (d : ℕ) (S : Set (Finset α)) =>
  ∀ (W : Finset α) (i : ℕ), d ≤ i → SetChain.HZero R (induced S W) i
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.IsLeray

/--
info: 'TopComb.Leray.IsLeray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.lerayNumber.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → ℕ∞ :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (S : Set (Finset α)) =>
  ⨅ (d : ℕ), ⨅ (_ : IsLeray R d S), ↑d
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.lerayNumber

/--
info: 'TopComb.Leray.lerayNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.linkLerayDim.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → Finset α → ℤ :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (X : Set (Finset α)) (W : Finset
    α) =>
  if W ∈ X then ↑(lerayNumber R (link X W)).toNat else -1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.linkLerayDim

/--
info: 'TopComb.Leray.linkLerayDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.linkLerayDim

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.homologyBound.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → Finset α → ℤ :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (X : Set (Finset α)) (σ : Finset
    α) =>
  ↑(sInf {n : ℕ | ∀ (j : ℕ), n ≤ j → SetChain.Acyc R (link X σ) j}) - 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.homologyBound

/--
info: 'TopComb.Leray.homologyBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.homologyBound

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.outside.{u_1} : {α : Type u_1} → [Fintype α] → Matroid α → Finset α →
    Finset α :=
fun {α : Type u_1} [Fintype α] (M : Matroid α) (A : Finset α) => {v : α | v ∉ M.closure ↑A}
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.outside

/--
info: 'DimensionalHelly.outside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.outside

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.nerveFaces.{u_1, u_2} : {X : Type u_1} → {ι : Type u_2} → (ι → Set X) →
    Set (Finset ι) :=
fun {X : Type u_1} {ι : Type u_2} (U : ι → Set X) => {s : Finset ι | (⋂ i ∈ s, U i).Nonempty}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.nerveFaces

/--
info: 'TopComb.Leray.nerveFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.nerveFaces

set_option pp.funBinderTypes true in
/--
info: def TopComb.setDim.{u_1} : {E : Type u_1} → [inst : AddCommGroup E] → [Module ℝ E] → Set E
    → ℤ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (A : Set E) =>
  if A.Nonempty then ↑(Module.finrank ℝ ↥(vectorSpan ℝ A)) else -1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.setDim

/--
info: 'TopComb.setDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setDim

set_option pp.funBinderTypes true in
/--
info: def TopComb.Leray.toleranceMatroid.{u_1} : {α : Type u_1} → (M : Matroid α) → [hM :
    M.Finite] → ℕ → Matroid α :=
fun {α : Type u_1} (M : Matroid α) [M.Finite] (t : ℕ) =>
  (IndepMatroid.ofFinite ⋯ (fun (I : Set α) => I ⊆ M.E ∧ I.encard ≤ M.eRk I + ↑t) ⋯ ⋯ ⋯ ⋯).matroid
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.toleranceMatroid

/--
info: 'TopComb.Leray.toleranceMatroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.toleranceMatroid

/--
info: DimensionalHelly.lemma_3_1.{u_1} {α : Type u_1} [LinearOrder α] (X : Set (Finset α)) {σ τ :
    Finset α} (h : σ ⊆ τ) :
  link X τ = link (link X σ) (τ \ σ)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_3_1

/--
info: 'DimensionalHelly.lemma_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_3_1

/--
info: DimensionalHelly.lemma_3_2.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R : Type
    u_2} [CommRing R]
  {X : Set (Finset α)} (hX : IsLowerSet X) {σ τ : Finset α} (h : σ ⊆ τ) (hτ : τ ∈ X) :
  linkLerayDim R X τ ≤ linkLerayDim R X σ ∧ homologyBound R X τ ≤ linkLerayDim R X τ
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_3_2

/--
info: 'DimensionalHelly.lemma_3_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_3_2

/--
info: DimensionalHelly.lemma_3_3.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type u_2}
    [CommRing R] {X : Set (Finset α)}
  {d : ℕ} [Nontrivial R] (hd : IsLeray R d X) {U : Finset α} (h : ∀ s ⊆ U, #s ≤ d + 1 → s ∈ X) :
    U ∈ X
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_3_3

/--
info: 'DimensionalHelly.lemma_3_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_3_3

/--
info: DimensionalHelly.lemma_3_4.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type u_2}
    [CommRing R] {X : Set (Finset α)}
  {d : ℕ} [Nontrivial R] (hX : IsLowerSet X) (hd : IsLeray R d X) {A U : Finset α} (hA : #A = d +
    1) (hAX : A ∉ X)
  (hU : ∀ (v : α), v ∈ U ↔ v ∉ A ∧ ∀ σ ∈ powersetCard d A, σ ∪ {v} ∈ X) (hne : U.Nonempty) {a :
    α} (ha : a ∈ A) :
  U ∪ A.erase a ∈ X
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_3_4

/--
info: 'DimensionalHelly.lemma_3_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_3_4

/--
info: DimensionalHelly.observation_3_5.{u_1, u_3, u_4} {α : Type u_1} [LinearOrder α] (R : Type
    u_3) [CommRing R] [Finite α]
  {E : Type u_4} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {F : α → Set E} (hF : ∀ (i
    : α), Convex ℝ (F i))
  (F' : Finset α) : linkLerayDim R (nerveFaces F) F' ≤ setDim (⋂ i ∈ F', F i)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.observation_3_5

/--
info: 'DimensionalHelly.observation_3_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.observation_3_5

/--
info: DimensionalHelly.proposition_3_7.{u_1} {α : Type u_1} [Fintype α] (M : Matroid α) (hE : M.E
    = Set.univ) (t : ℕ) :
  (∀ (σ : Set α), (toleranceMatroid M t).Indep σ ↔ σ.encard ≤ M.eRk σ + ↑t) ∧
    ∀ (A : Set α), (toleranceMatroid M t).eRk A = min A.encard (M.eRk A + ↑t)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.proposition_3_7

/--
info: 'DimensionalHelly.proposition_3_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.proposition_3_7

/--
info: DimensionalHelly.lemma_3_8.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R : Type
    u_2} [CommRing R]
  {X : Set (Finset α)} [IsDomain R] (hX : IsLowerSet X) (M : Matroid α) (hE : M.E = Set.univ)
  (h : ∀ σ ∈ X, ∀ (n : ℕ), M.eRk (↑σ)ᶜ = ↑n → homologyBound R X σ + 1 ≤ ↑n) : ∃ s, M.Indep ↑s ∧ s
    ∉ X
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_3_8

/--
info: 'DimensionalHelly.lemma_3_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_3_8

/--
info: DimensionalHelly.theorem_2_2.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] (R :
    Type u_2) [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {d : ℕ} (hX : IsLowerSet X) (hd : IsLeray R d X) (M : Matroid
    α)
  (hE : M.E = Set.univ) (hM : ∀ (s : Finset α), M.Indep ↑s → s ∈ X) : ∃ τ ∈ X, M.eRk (↑τ)ᶜ ≤ ↑d
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_2_2

/--
info: 'DimensionalHelly.theorem_2_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_2_2

/--
info: DimensionalHelly.theorem_2_4.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] (R :
    Type u_2) [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {d r : ℕ} (hrd : d + 1 ≤ r) (hX : IsLowerSet X) (hd : IsLeray
    R d X) (M : Matroid α)
  (hE : M.E = Set.univ) (hr : M.eRank = ↑r) (hM : ∀ (s : Finset α), M.Indep ↑s → s ∈ X) :
  ∃ B, M.IsBase ↑B ∧ 0 ≤ ∑ v ∈ B, linkLerayDim R X (outside M (B.erase v))
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_2_4

/--
info: 'DimensionalHelly.theorem_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_2_4

/--
info: DimensionalHelly.corollary_2_5.{u_1, u_2, u_3} {α : Type u_1} [LinearOrder α] [Fintype α]
    (R : Type u_2) [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {d : ℕ} {κ : Type u_3} [Fintype κ] [DecidableEq κ] (hκ : d +
    1 ≤ Fintype.card κ)
  (hX : IsLowerSet X) (hd : IsLeray R d X) (c : α → κ) (h : ∀ (s : Finset α), Set.InjOn c ↑s → s
    ∈ X) :
  0 ≤ ∑ j, linkLerayDim R X {v | c v = j}
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.corollary_2_5

/--
info: 'DimensionalHelly.corollary_2_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.corollary_2_5

/--
info: DimensionalHelly.theorem_1_1.{u_1, u_2, u_3} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
  {κ : Type u_2} [Fintype κ] {ι : κ → Type u_3} [∀ (k : κ), Finite (ι k)] (hκ : Fintype.card κ =
    Module.finrank ℝ E + 1)
  {C : (k : κ) → ι k → Set E} (hC : ∀ (k : κ) (i : ι k), Convex ℝ (C k i))
  (h : ∀ (f : (k : κ) → ι k), (⋂ k, C k (f k)).Nonempty) : ∃ k, (⋂ i, C k i).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_1_1

/--
info: 'DimensionalHelly.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_1_1

/--
info: DimensionalHelly.theorem_1_5.{u_1, u_2, u_3} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
  {κ : Type u_2} [Fintype κ] {ι : κ → Type u_3} [∀ (k : κ), Finite (ι k)] (hκ : Fintype.card κ =
    Module.finrank ℝ E + 1)
  {C : (k : κ) → ι k → Set E} (hC : ∀ (k : κ) (i : ι k), Convex ℝ (C k i))
  (h : ∀ (f : (k : κ) → ι k), (⋂ k, C k (f k)).Nonempty) : 0 ≤ ∑ k, setDim (⋂ i, C k i)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_1_5

/--
info: 'DimensionalHelly.theorem_1_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_1_5

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.IsSemiIntersecting.{u_1, u_2} : {E : Type u_1} →
  {ι : Type u_2} → [DecidableEq ι] → (ι → Set E) → ℕ → Finset ι → Prop :=
fun {E : Type u_1} {ι : Type u_2} [DecidableEq ι] (U : ι → Set E) (d : ℕ) (G : Finset ι) =>
  d + 1 ≤ #G ∧ ∀ A ⊆ G, A ≠ G → #A = d → ∃ i ∈ G \ A, (⋂ j ∈ insert i A, U j).Nonempty
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.IsSemiIntersecting

/--
info: 'DimensionalHelly.IsSemiIntersecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.IsSemiIntersecting

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.commonInter.{u_1, u_2, u_3} : {E : Type u_1} →
  {ι : Type u_2} → {κ : Type u_3} → (ι → Set E) → (ι → κ) → Finset κ → Set E :=
fun {E : Type u_1} {ι : Type u_2} {κ : Type u_3} (U : ι → Set E) (c : ι → κ) (I : Finset κ) =>
  ⋂ (i : ι), ⋂ (_ : c i ∈ I), U i
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.commonInter

/--
info: 'DimensionalHelly.commonInter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.commonInter

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.colored.{u_2, u_3} : {ι : Type u_2} →
  {κ : Type u_3} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → Finset κ → Finset ι :=
fun {ι : Type u_2} {κ : Type u_3} [Fintype ι] [DecidableEq κ] (c : ι → κ) (R : Finset κ) => {i :
    ι | c i ∈ R}
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.colored

/--
info: 'DimensionalHelly.colored' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.colored

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.IsRequired.{u_2, u_3} : {ι : Type u_2} →
  {κ : Type u_3} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → ℕ → ℕ → ℕ → Finset κ → Finset ι →
    Finset ι → Prop :=
fun {ι : Type u_2} {κ : Type u_3} [Fintype ι] [DecidableEq κ] (c : ι → κ) (d m k : ℕ) (R : Finset
    κ) (G A : Finset ι) =>
  (A ⊆ G ∧ A ≠ G ∧ #A = d) ∧
    (G ⊆ colored c R ∧ #G = d + m ∧ k ≤ #(image c G) ∨ G = colored c R ∧ #(colored c R) < d + m)
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.IsRequired

/--
info: 'DimensionalHelly.IsRequired' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.IsRequired

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.Retains.{u_1, u_2, u_3} : {E : Type u_1} →
  {ι : Type u_2} →
    {κ : Type u_3} →
      [Fintype ι] → [DecidableEq ι] → [DecidableEq κ] → (ι → Set E) → (ι → κ) → ℕ → ℕ → ℕ →
    Finset κ → Set E → Prop :=
fun {E : Type u_1} {ι : Type u_2} {κ : Type u_3} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (U :
    ι → Set E) (c : ι → κ)
    (d m k : ℕ) (R : Finset κ) (Q : Set E) =>
  ∀ (G A : Finset ι), IsRequired c d m k R G A → ∃ i ∈ G \ A, (Q ∩ ⋂ j ∈ insert i A, U j).Nonempty
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.Retains

/--
info: 'DimensionalHelly.Retains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.Retains

/--
info: def DimensionalHelly.IsMinimalRetaining.{u_1, u_2, u_3} : {E : Type u_1} →
  {ι : Type u_2} →
    {κ : Type u_3} →
      [Fintype ι] →
        [DecidableEq ι] →
          [DecidableEq κ] →
            [inst : NormedAddCommGroup E] →
              [NormedSpace ℝ E] → (ι → Set E) → (ι → κ) → ℕ → ℕ → ℕ → Finset κ → Set E → Prop :=
fun {E} {ι} {κ} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ
    E] U c d m k R Q =>
  Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧ Retains U c d m k R Q) Q
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.IsMinimalRetaining

/--
info: 'DimensionalHelly.IsMinimalRetaining' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.IsMinimalRetaining

/--
info: DimensionalHelly.lemma_4_2.{u_1, u_2, u_3} {E : Type u_1} {ι : Type u_2} {κ : Type u_3}
    [Fintype ι] [DecidableEq ι]
  [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → Set E} {c : ι → κ} {d m k :
    ℕ} {R : Finset κ}
  (hU : ∀ (i : ι), IsClosed (U i)) (hc : Function.Surjective c) (hd : d + 1 ≤ #R) (hm : 1 ≤ m)
    (hkm : k ≤ m + d)
  (hkR : k ≤ #R) {Q₀ : Set E} (hQ₀ : IsCompact Q₀) (hQ₀' : Convex ℝ Q₀) (h : Retains U c d m k R
    Q₀) :
  ∃ Q ⊆ Q₀, IsMinimalRetaining U c d m k R Q ∧ Q.Nonempty ∧ ∃ F, F.Finite ∧ Q = (convexHull ℝ) F
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_4_2

/--
info: 'DimensionalHelly.lemma_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_4_2

/--
info: DimensionalHelly.lemma_4_2_exists.{u_1, u_2, u_3} {E : Type u_1} {ι : Type u_2} {κ : Type
    u_3} [Fintype ι]
  [DecidableEq ι] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → Set E}
    {c : ι → κ} {d m k : ℕ}
  [Fintype κ] (hU : ∀ (i : ι), IsClosed (U i)) (hc : Function.Surjective c) (hr : d + 1 ≤
    Fintype.card κ) (hm : 1 ≤ m)
  (hk : k ≤ min (m + d) (Fintype.card κ))
  (h : ∀ (G : Finset ι), #G = d + m → k ≤ #(image c G) → IsSemiIntersecting U d G)
  (h' : Fintype.card ι < d + m → IsSemiIntersecting U d univ) :
  ∃ (Q : Set E), IsMinimalRetaining U c d m k univ Q ∧ Q.Nonempty ∧ ∃ (F : Set E), F.Finite
    ∧ Q = (convexHull ℝ) F
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check DimensionalHelly.lemma_4_2_exists

/--
info: 'DimensionalHelly.lemma_4_2_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_4_2_exists

/--
info: TopComb.Leray.isGreatest_homologyBound.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type
    u_2} [CommRing R]
  {X : Set (Finset α)} [Finite α] [Nontrivial R] (hX : IsLowerSet X) (hne : X.Nonempty) :
  IsGreatest (homologyBound R X '' X) ↑(lerayNumber R X).toNat
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#check TopComb.Leray.isGreatest_homologyBound

/--
info: 'TopComb.Leray.isGreatest_homologyBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isGreatest_homologyBound

/--
info: DimensionalHelly.lemma_4_2_vertex.{u_1, u_2, u_3} {E : Type u_1} {ι : Type u_2} {κ : Type
    u_3} [Fintype ι]
  [DecidableEq ι] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → Set E} {c : ι
    → κ} {d m k : ℕ}
  {R : Finset κ} {Q : Set E} (hQ : IsMinimalRetaining U c d m k R Q) {v : E} (hv : v ∈
    Set.extremePoints ℝ Q) :
  ∃ G A, IsRequired c d m k R G A ∧ ∀ i ∈ G \ A, Q ∩ ⋂ j ∈ insert i A, U j ⊆ {v}
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_4_2_vertex

/--
info: 'DimensionalHelly.lemma_4_2_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_4_2_vertex

/--
info: DimensionalHelly.lemma_4_1.{u_1, u_2} {E : Type u_1} {ι : Type u_2} [DecidableEq ι] {d : ℕ}
    [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : Convex ℝ Q) (hd : Module.finrank ℝ
    ↥(vectorSpan ℝ Q) ≤ d)
  {v : E} (hv : v ∈ Set.extremePoints ℝ Q) {D : ι → Set E} (hD : ∀ (i : ι), Convex ℝ (D i)) {T :
    Finset ι}
  (hT : #T = d + 1) (h : Q ∩ ⋂ i ∈ T, D i = {v}) : ∃ T' ⊆ T, #T' = d ∧ Q ∩ ⋂ i ∈ T', D i = {v}
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_4_1

/--
info: 'DimensionalHelly.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_4_1

/--
info: DimensionalHelly.lemma_4_3.{u_1, u_2, u_3} {E : Type u_1} {ι : Type u_2} {κ : Type u_3}
    [Fintype ι] [DecidableEq ι]
  [DecidableEq κ] {U : ι → Set E} {c : ι → κ} {d m k : ℕ} {R : Finset κ} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (hU : ∀ (i : ι), Convex ℝ (U i)) (hm : 1 ≤ m) (hmk : m ≤ k) (hkR : k ≤
    #R) {Q : Set E}
  (hQ₀ : IsMinimalRetaining U c d m k R Q) (hd : Module.finrank ℝ ↥(vectorSpan ℝ Q) ≤ d) {v : E}
  (hv : v ∈ Set.extremePoints ℝ Q) : ∃ I ⊆ R, #I = #R - k + 1 ∧ v ∈ commonInter U c I
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_4_3

/--
info: 'DimensionalHelly.lemma_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_4_3

/--
info: DimensionalHelly.lemma_4_5_admissible {d r m k d' j : ℕ} (hr : d + 1 ≤ r) (hm : 1 ≤ m) (hk
    : 1 ≤ k) (hkr : k ≤ r)
  (hd' : d' < d) (hjd : j ≤ d - d') (hjk : j ≤ k - 1) (h : k - j ≤ min m (k - j) + d') :
  d' + 1 ≤ r - j ∧
    1 ≤ min m (k - j) ∧ min m (k - j) ≤ r - j ∧ min m (k - j) ≤ k - j ∧ k - j ≤ min (min m (k -
    j) + d') (r - j)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_4_5_admissible

/--
info: 'DimensionalHelly.lemma_4_5_admissible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_4_5_admissible

/--
info: DimensionalHelly.lemma_4_5.{u_1, u_2, u_3} {E : Type u_1} {ι : Type u_2} {κ : Type u_3}
    [Fintype ι] [DecidableEq ι]
  [DecidableEq κ] {U : ι → Set E} {c : ι → κ} {d m k : ℕ} {R : Finset κ} (hc :
    Function.Surjective c) {R₀ : Finset κ}
  (hR : R ⊆ R₀) (hd₀ : d + 1 ≤ #R₀) (hm : 1 ≤ m) {d' j : ℕ} (hd' : d' < d) (hj : #R + j = #R₀)
    (hjd : j ≤ d - d')
  (hjk : j ≤ k - 1) (hk : k ≤ #R₀) {Q : Set E} (hret : Retains U c d m k R₀ Q) :
  Retains U c d' (min m (k - j)) (k - j) R Q
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_4_5

/--
info: 'DimensionalHelly.lemma_4_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_4_5

/--
info: DimensionalHelly.exists_sets_of_retains.{u_1, u_2, u_3} {E : Type u_1} {ι : Type u_2} {κ :
    Type u_3} [Fintype ι]
  [DecidableEq ι] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ
    E] {U : ι → Set E}
  {c : ι → κ} (hU : ∀ (i : ι), IsCompact (U i)) (hU' : ∀ (i : ι), Convex ℝ (U i)) (hc :
    Function.Surjective c)
  (d m k : ℕ) (R : Finset κ) (Q₀ : Set E) :
  d + 1 ≤ #R →
    1 ≤ m →
      m ≤ k →
        k ≤ m + d →
          k ≤ #R →
            IsCompact Q₀ →
              Convex ℝ Q₀ →
                Module.finrank ℝ ↥(vectorSpan ℝ Q₀) ≤ d →
                  Retains U c d m k R Q₀ →
                    ∃ 𝓘 ⊆ powersetCard (#R - k + 1) R,
                      (#𝓘 = if k = 1 then 1 else d + 1) ∧ 0 ≤ ∑ I ∈ 𝓘, setDim (Q₀ ∩ commonInter U
    c I)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.exists_sets_of_retains

/--
info: 'DimensionalHelly.exists_sets_of_retains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.exists_sets_of_retains

/--
info: DimensionalHelly.theorem_1_2.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
    [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {c : ι → κ} {d k : ℕ} {E : Type u_3} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
  {U : ι → Set E} (hU : ∀ (i : ι), Convex ℝ (U i)) (hc : Function.Surjective c) (hd :
    Module.finrank ℝ E = d)
  (hr : Fintype.card κ = d + 1) (hk1 : 1 ≤ k) (hk : k ≤ d + 1)
  (h : ∀ (G : Finset ι), #G = d + 1 → k ≤ #(image c G) → (⋂ i ∈ G, U i).Nonempty) :
  ∃ I, #I = d + 2 - k ∧ (commonInter U c I).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_1_2

/--
info: 'DimensionalHelly.theorem_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_1_2

/--
info: DimensionalHelly.theorem_1_3.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
    [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {c : ι → κ} {d : ℕ} {E : Type u_3} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
  {U : ι → Set E} (hU : ∀ (i : ι), Convex ℝ (U i)) (hc : Function.Surjective c) (hd :
    Module.finrank ℝ E = d)
  (hr : Fintype.card κ = d + 2)
  (h :
    ∀ (f : κ → ι),
      (∀ (j : κ), c (f j) = j) →
        ∀ (j j' : κ), j ≠ j' → (⋂ a ∈ univ.erase j, U (f a)).Nonempty ∨ (⋂ a ∈ univ.erase j', U
    (f a)).Nonempty) :
  ∃ j, (commonInter U c {j}).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_1_3

/--
info: 'DimensionalHelly.theorem_1_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_1_3

/--
info: DimensionalHelly.theorem_1_4.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
    [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {c : ι → κ} {d m k : ℕ} {E : Type u_3} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
  {U : ι → Set E} (hU : ∀ (i : ι), Convex ℝ (U i)) (hc : Function.Surjective c) (hd :
    Module.finrank ℝ E = d)
  (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ min (m + d) (Fintype.card κ))
  (hι : m + d ≤ Fintype.card ι)
  (h :
    ∀ (A B : Finset ι),
      Disjoint A B → #A = d → #B = m → k ≤ #(image c (A ∪ B)) → ∃ i ∈ B, (⋂ j ∈ insert i A, U
    j).Nonempty) :
  ∃ I, #I = Fintype.card κ - k + 1 ∧ (commonInter U c I).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_1_4

/--
info: 'DimensionalHelly.theorem_1_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_1_4

/--
info: DimensionalHelly.theorem_1_7.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
    [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {c : ι → κ} {d m k : ℕ} {E : Type u_3} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
  {U : ι → Set E} (hU : ∀ (i : ι), Convex ℝ (U i)) (hc : Function.Surjective c) (hd :
    Module.finrank ℝ E = d)
  (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ min (m + d) (Fintype.card κ))
  (h : ∀ (G : Finset ι), #G = d + m → k ≤ #(image c G) → IsSemiIntersecting U d G)
  (h' : Fintype.card ι < d + m → IsSemiIntersecting U d univ) :
  ∃ 𝓘 ⊆ powersetCard (Fintype.card κ - k + 1) univ,
    (#𝓘 = if k = 1 then 1 else d + 1) ∧ 0 ≤ ∑ I ∈ 𝓘, setDim (commonInter U c I)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_1_7

/--
info: 'DimensionalHelly.theorem_1_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_1_7

/--
info: DimensionalHelly.theorem_4_4.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
    [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {c : ι → κ} {d m k : ℕ} {E : Type u_3} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
  {U : ι → Set E} (hU : ∀ (i : ι), Convex ℝ (U i)) (hc : Function.Surjective c) (hd :
    Module.finrank ℝ E = d)
  (hr : d + 1 ≤ Fintype.card κ) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ min (m + d) (Fintype.card κ))
  (h : ∀ (G : Finset ι), #G = d + m → k ≤ #(image c G) → IsSemiIntersecting U d G)
  (h' : Fintype.card ι < d + m → IsSemiIntersecting U d univ) :
  ∃ I, #I = Fintype.card κ - k + 1 ∧ (commonInter U c I).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_4_4

/--
info: 'DimensionalHelly.theorem_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_4_4

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.HasCertificate.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → Matroid α → ℕ → ℕ → ℕ → ℕ →
    Prop :=
fun {α : Type u_1} [LinearOrder α] (R : Type u_2) [CommRing R] (X : Set (Finset α)) (M : Matroid
    α) (d r k q : ℕ) =>
  ∃ τ ∈ X, ∃ (ρ₀ : ℕ), M.eRk (↑τ)ᶜ = ↑ρ₀ ∧ ρ₀ ≤ k - 1 ∧ ↑d + 1 ≤ (linkLerayDim R X τ + 1) * ↑((r
    - ρ₀).choose q)
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.HasCertificate

/--
info: 'DimensionalHelly.HasCertificate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.HasCertificate

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.HasSets.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → [Fintype α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → Matroid α → ℕ
    → ℕ → Prop :=
fun {α : Type u_1} [LinearOrder α] [Fintype α] (R : Type u_2) [CommRing R] (X : Set (Finset α))
    (M : Matroid α)
    (q p : ℕ) =>
  ∃ (B : Finset α), M.IsBase ↑B ∧ ∃ 𝓘 ⊆ powersetCard q B, #𝓘 = p ∧ 0 ≤ ∑ I ∈ 𝓘, linkLerayDim R X
    (outside M (B \ I))
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.HasSets

/--
info: 'DimensionalHelly.HasSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.HasSets

/--
info: DimensionalHelly.lemma_6_1.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R : Type
    u_2} [CommRing R]
  {X : Set (Finset α)} {M : Matroid α} {d r k q : ℕ} (hrd : d + 1 ≤ r) (hk : 2 ≤ k) (hkr : k ≤ r)
    (hq : 1 ≤ q)
  (hqr : q ≤ r - k + 1) (hX : IsLowerSet X) (hE : M.E = Set.univ) (hr : M.eRank = ↑r)
  (h : HasCertificate R X M d r k q) : HasSets R X M q (d + 1)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_6_1

/--
info: 'DimensionalHelly.lemma_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_6_1

/--
info: DimensionalHelly.lemma_6_2.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R : Type
    u_2} [CommRing R]
  {X : Set (Finset α)} {M : Matroid α} {d r k q : ℕ} [IsDomain R] (hrd : d + 1 ≤ r) (hk : 2 ≤ k)
    (hkd : k ≤ d + 1)
  (hX : IsLowerSet X) (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = ↑r)
  (h : ∀ (U : Finset α), #U = d + 1 → ↑k ≤ M.eRk ↑U → U ∈ X) (hq : 1 ≤ q) (hqr : q ≤ r - k + 1) :
  HasCertificate R X M d r k q
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_6_2

/--
info: 'DimensionalHelly.lemma_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_6_2

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.KimLewCondition.{u_1} : {α : Type u_1} →
  [LinearOrder α] → Set (Finset α) → Matroid α → ℕ → ℕ → ℕ → Prop :=
fun {α : Type u_1} [LinearOrder α] (X : Set (Finset α)) (M : Matroid α) (d m k : ℕ) =>
  ∀ (A B : Finset α),
    #A = d + 1 → #B + 1 = m → Disjoint A B → ↑k ≤ M.eRk ↑(A ∪ B) → A ∈ X ∨ ∃ v ∈ B, ∀ σ ⊂ A,
    insert v σ ∈ X
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.KimLewCondition

/--
info: 'DimensionalHelly.KimLewCondition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.KimLewCondition

/--
info: DimensionalHelly.theorem_2_3.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R :
    Type u_2} [CommRing R]
  {X : Set (Finset α)} {M : Matroid α} {d r m k : ℕ} [IsDomain R] (hm : 1 ≤ m) (hmk : m ≤ k) (hk
    : k ≤ min (m + d) r)
  (hV : m + d ≤ Fintype.card α) (hX : IsLowerSet X) (hd : IsLeray R d X) (hE : M.E = Set.univ)
    (hr : M.eRank = ↑r)
  (h : KimLewCondition X M d m k) : ∃ τ ∈ X, M.eRk (↑τ)ᶜ ≤ ↑(k - 1)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_2_3

/--
info: 'DimensionalHelly.theorem_2_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_2_3

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.KimLewConclusion.{u_1, u_2} : {α : Type u_1} →
  [LinearOrder α] → [Fintype α] → (R : Type u_2) → [CommRing R] → Set (Finset α) → Matroid α → ℕ
    → ℕ → ℕ → Prop :=
fun {α : Type u_1} [LinearOrder α] [Fintype α] (R : Type u_2) [CommRing R] (X : Set (Finset α))
    (M : Matroid α)
    (d r k : ℕ) =>
  ∃ (B : Finset α),
    M.IsBase ↑B ∧
      ∃ 𝓘 ⊆ powersetCard (r - k + 1) B,
        (#𝓘 = if k = 1 then 1 else d + 1) ∧ 0 ≤ ∑ I ∈ 𝓘, linkLerayDim R X (outside M (B \ I))
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.KimLewConclusion

/--
info: 'DimensionalHelly.KimLewConclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.KimLewConclusion

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.Conjecture_2_6_for.{u_3} : (R : Type u_3) → [CommRing R] → ℕ → ℕ → ℕ →
    ℕ → Prop :=
fun (R : Type u_3) [CommRing R] (d r m k : ℕ) =>
  ∀ (α : Type) [inst_1 : LinearOrder α] [inst_2 : Fintype α] (X : Set (Finset α)) (M : Matroid α),
    max (m + d) r ≤ Fintype.card α →
      IsLowerSet X →
        (∀ (v : α), {v} ∈ X) →
          IsLeray R d X →
            M.E = Set.univ →
              (∀ (v : α), M.Indep {v}) → M.eRank = ↑r → KimLewCondition X M d m k →
    KimLewConclusion R X M d r k
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.Conjecture_2_6_for

/--
info: 'DimensionalHelly.Conjecture_2_6_for' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.Conjecture_2_6_for

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.Conjecture_2_6.{u_3} : (R : Type u_3) → [CommRing R] → Prop :=
fun (R : Type u_3) [CommRing R] =>
  ∀ (d r m k : ℕ), 1 ≤ d → d + 1 ≤ r → 1 ≤ m → m ≤ r → m ≤ k → k ≤ min (m + d) r →
    Conjecture_2_6_for R d r m k
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.Conjecture_2_6

/--
info: 'DimensionalHelly.Conjecture_2_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.Conjecture_2_6

/--
info: DimensionalHelly.proposition_6_3.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R :
    Type u_2} [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {M : Matroid α} {d r k q : ℕ} (hrd : d + 1 ≤ r) (hk : 1 ≤ k)
    (hkd : k ≤ d + 1)
  (hX : IsLowerSet X) (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = ↑r)
  (h : ∀ (U : Finset α), #U = d + 1 → ↑k ≤ M.eRk ↑U → U ∈ X) (hq : 1 ≤ q) (hqr : q ≤ r - k + 1) :
  HasSets R X M q (if k = 1 ∧ q = r then 1 else d + 1)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.proposition_6_3

/--
info: 'DimensionalHelly.proposition_6_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.proposition_6_3

/--
info: DimensionalHelly.proposition_6_4.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R :
    Type u_2} [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {M : Matroid α} {d r m k q : ℕ} (hd1 : 1 ≤ d) (hrd : d + 1 ≤
    r) (hm : 1 ≤ m)
  (hk : k = m + d - 1) (hkr : k ≤ r) (hV : m + d ≤ Fintype.card α) (hX : IsLowerSet X) (hd :
    IsLeray R d X)
  (hE : M.E = Set.univ) (hr : M.eRank = ↑r) (h : KimLewCondition X M d m k) (hq : 1 ≤ q) (hqr : q
    ≤ r - k + 1) :
  HasSets R X M q (if k = 1 ∧ q = r then 1 else d + 1)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.proposition_6_4

/--
info: 'DimensionalHelly.proposition_6_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.proposition_6_4

/--
info: DimensionalHelly.lemma_6_5.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R : Type
    u_2} [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {M : Matroid α} {d r m q : ℕ} (hd1 : 1 ≤ d) (hm : 1 ≤ m) (hkr
    : m + d ≤ r)
  (hX : IsLowerSet X) (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = ↑r)
  (h : KimLewCondition X M d m (m + d)) (hq : 1 ≤ q) (hqr : q ≤ r - (m + d) + 1) : HasCertificate
    R X M d r (m + d) q
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.lemma_6_5

/--
info: 'DimensionalHelly.lemma_6_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.lemma_6_5

/--
info: DimensionalHelly.proposition_6_6.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R :
    Type u_2} [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {M : Matroid α} {d r m : ℕ} (hd1 : 1 ≤ d) (hm : 1 ≤ m) (hkr :
    m + d ≤ r)
  (hX : IsLowerSet X) (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = ↑r)
  (h : KimLewCondition X M d m (m + d)) : HasSets R X M (r - (m + d) + 1) (d + 1)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.proposition_6_6

/--
info: 'DimensionalHelly.proposition_6_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.proposition_6_6

/--
info: DimensionalHelly.theorem_2_7.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α] {R :
    Type u_2} [CommRing R]
  [IsDomain R] {X : Set (Finset α)} {M : Matroid α} {d r m k : ℕ} (hd1 : 1 ≤ d) (hrd : d + 1 ≤ r)
    (hm : 1 ≤ m)
  (hmk : m ≤ k) (hk : k ≤ min (m + d) r) (hV : m + d ≤ Fintype.card α) (hX : IsLowerSet X) (hd :
    IsLeray R d X)
  (hE : M.E = Set.univ) (hr : M.eRank = ↑r) (h : KimLewCondition X M d m k) (hcase : m = 1 ∨ m +
    d - 1 ≤ k) :
  KimLewConclusion R X M d r k
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_2_7

/--
info: 'DimensionalHelly.theorem_2_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_2_7

/--
info: DimensionalHelly.conjecture_2_6_for_of_le.{u_3} {d r m k : ℕ} (R : Type u_3) [CommRing R]
    [IsDomain R] (hd1 : 1 ≤ d)
  (hrd : d + 1 ≤ r) (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ min (m + d) r) (hcase : m = 1 ∨ m + d -
    1 ≤ k) :
  Conjecture_2_6_for R d r m k
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.conjecture_2_6_for_of_le

/--
info: 'DimensionalHelly.conjecture_2_6_for_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.conjecture_2_6_for_of_le

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.skeletonJoin.{u_1} : {α : Type u_1} → [LinearOrder α] → ℕ → Finset α →
    Set (Finset α) :=
fun {α : Type u_1} [LinearOrder α] (d : ℕ) (E : Finset α) => {S : Finset α | #(S ∩ E) ≤ d}
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.skeletonJoin

/--
info: 'DimensionalHelly.skeletonJoin' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.skeletonJoin

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.skeleton.{u_1} : {α : Type u_1} → ℕ → Finset α → Set (Finset α) :=
fun {α : Type u_1} (d : ℕ) (E : Finset α) => {S : Finset α | S ⊆ E ∧ #S ≤ d}
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.skeleton

/--
info: 'DimensionalHelly.skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.skeleton

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.uniformMatroid.{u_1} : {α : Type u_1} → ℕ → Finset α → Matroid α :=
fun {α : Type u_1} (a : ℕ) (E : Finset α) => toleranceMatroid (Matroid.loopyOn ↑E) a
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.uniformMatroid

/--
info: 'DimensionalHelly.uniformMatroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.uniformMatroid

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.sumMatroid.{u_1} : {α : Type u_1} → [LinearOrder α] → [Fintype α] → ℕ
    → Finset α → Matroid α :=
fun {α : Type u_1} [LinearOrder α] [Fintype α] (a : ℕ) (E : Finset α) =>
  (uniformMatroid a E).disjointSum (uniformMatroid (#Eᶜ) Eᶜ) ⋯
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.sumMatroid

/--
info: 'DimensionalHelly.sumMatroid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.sumMatroid

/--
info: DimensionalHelly.uniformMatroid_indep_iff.{u_1} {α : Type u_1} {a : ℕ} {E S : Finset α} :
  (uniformMatroid a E).Indep ↑S ↔ S ⊆ E ∧ #S ≤ a
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.uniformMatroid_indep_iff

/--
info: 'DimensionalHelly.uniformMatroid_indep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.uniformMatroid_indep_iff

/--
info: DimensionalHelly.sumMatroid_ground.{u_1} {α : Type u_1} [LinearOrder α] [Fintype α] {a : ℕ}
    {E : Finset α} :
  (sumMatroid a E).E = Set.univ
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.sumMatroid_ground

/--
info: 'DimensionalHelly.sumMatroid_ground' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.sumMatroid_ground

/--
info: DimensionalHelly.sumMatroid_indep_iff.{u_1} {α : Type u_1} [LinearOrder α] [Fintype α] {a :
    ℕ} {E S : Finset α} :
  (sumMatroid a E).Indep ↑S ↔ #(S ∩ E) ≤ a
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.sumMatroid_indep_iff

/--
info: 'DimensionalHelly.sumMatroid_indep_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.sumMatroid_indep_iff

/--
info: DimensionalHelly.observation_7_1_i.{u_1, u_3} {α : Type u_1} [LinearOrder α] [Fintype α] (R
    : Type u_3) [CommRing R]
  (d : ℕ) (E : Finset α) : IsLeray R d (skeletonJoin d E)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.observation_7_1_i

/--
info: 'DimensionalHelly.observation_7_1_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.observation_7_1_i

/--
info: DimensionalHelly.observation_7_1_i_skeleton.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R :
    Type u_2} [CommRing R]
  {d : ℕ} {E : Finset α} [Nontrivial R] (hE : d + 1 ≤ #E) : lerayNumber R (skeleton d E) = ↑d
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.observation_7_1_i_skeleton

/--
info: 'DimensionalHelly.observation_7_1_i_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.observation_7_1_i_skeleton

/--
info: DimensionalHelly.observation_7_1_ii_isBase.{u_1} {α : Type u_1} [LinearOrder α] [Fintype α]
    {a : ℕ} {E : Finset α}
  (ha : a ≤ #E) {B : Finset α} : (sumMatroid a E).IsBase ↑B ↔ ∃ D ∈ powersetCard a E, B = D ∪ Eᶜ
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.observation_7_1_ii_isBase

/--
info: 'DimensionalHelly.observation_7_1_ii_isBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.observation_7_1_ii_isBase

/--
info: DimensionalHelly.observation_7_1_ii_outside.{u_1} {α : Type u_1} [LinearOrder α] [Fintype
    α] {a : ℕ} {E : Finset α}
  (ha : a ≤ #E) {B I : Finset α} (hB : (sumMatroid a E).IsBase ↑B) (hI : I ⊆ B) :
  outside (sumMatroid a E) (B \ I) = if Disjoint I E then I else E \ (B \ I) ∪ I \ E
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.observation_7_1_ii_outside

/--
info: 'DimensionalHelly.observation_7_1_ii_outside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.observation_7_1_ii_outside

/--
info: DimensionalHelly.observation_7_1_iii.{u_1, u_2} {α : Type u_1} [LinearOrder α] [Fintype α]
    {R : Type u_2} [CommRing R]
  {d a : ℕ} {E : Finset α} [Nontrivial R] (ha : 1 ≤ a) (hE : #E = d + a) {B I : Finset α}
  (hB : (sumMatroid a E).IsBase ↑B) (hI : I ⊆ B) (hIc : #I = #Eᶜ) :
  linkLerayDim R (skeletonJoin d E) (outside (sumMatroid a E) (B \ I)) = if I = Eᶜ then ↑d else -1
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.observation_7_1_iii

/--
info: 'DimensionalHelly.observation_7_1_iii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.observation_7_1_iii

/--
info: DimensionalHelly.kimLewCondition_skeletonJoin.{u_1} {α : Type u_1} [LinearOrder α] [Fintype
    α] {d a : ℕ} {E : Finset α}
  (m : ℕ) : KimLewCondition (skeletonJoin d E) (sumMatroid a E) d m (a + 1)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.kimLewCondition_skeletonJoin

/--
info: 'DimensionalHelly.kimLewCondition_skeletonJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.kimLewCondition_skeletonJoin

set_option pp.funBinderTypes true in
/--
info: def DimensionalHelly.StrengthenedKimLewCondition.{u_1} : {α : Type u_1} →
  Set (Finset α) → Matroid α → ℕ → ℕ → ℕ → Prop :=
fun {α : Type u_1} (X : Set (Finset α)) (M : Matroid α) (d m k : ℕ) =>
  ∀ (U : Finset α), #U = d + m → ↑k ≤ M.eRk ↑U → #({A ∈ powersetCard (d + 1) U | A ∉ X}) ≤ m - 1
-/
#guard_msgs (whitespace := lax) in
#print DimensionalHelly.StrengthenedKimLewCondition

/--
info: 'DimensionalHelly.StrengthenedKimLewCondition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.StrengthenedKimLewCondition

/--
info: DimensionalHelly.StrengthenedKimLewCondition.kimLewCondition.{u_1} {α : Type u_1}
    [LinearOrder α] {X : Set (Finset α)}
  {M : Matroid α} {d m k : ℕ} (hX : IsLowerSet X) (hm : 1 ≤ m) (h : StrengthenedKimLewCondition X
    M d m k) :
  KimLewCondition X M d m k
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.StrengthenedKimLewCondition.kimLewCondition

/--
info: 'DimensionalHelly.StrengthenedKimLewCondition.kimLewCondition' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.StrengthenedKimLewCondition.kimLewCondition

/--
info: DimensionalHelly.theorem_2_8_i.{u_1} (R : Type u_1) [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
  ∃ X M,
    IsLowerSet X ∧
      (∀ (v : Fin (d + 2)), {v} ∈ X) ∧
        IsLeray R d X ∧
          M.E = Set.univ ∧
            (∀ (v : Fin (d + 2)), M.Indep {v}) ∧
              M.eRank = ↑(d + 1) ∧
                StrengthenedKimLewCondition X M d 2 2 ∧
                  ∀ (B : Finset (Fin (d + 2))),
                    M.IsBase ↑B → ∑ I ∈ powersetCard d B, linkLerayDim R X (outside M (B \ I)) =
    -1
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_2_8_i

/--
info: 'DimensionalHelly.theorem_2_8_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_2_8_i

/--
info: DimensionalHelly.not_conjecture_2_6_for.{u_1} (R : Type u_1) [CommRing R] {d : ℕ} (hd : 2 ≤
    d) :
  ¬Conjecture_2_6_for R d (d + 1) 2 2
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.not_conjecture_2_6_for

/--
info: 'DimensionalHelly.not_conjecture_2_6_for' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.not_conjecture_2_6_for

/--
info: DimensionalHelly.not_conjecture_2_6.{u_1} (R : Type u_1) [CommRing R] : ¬Conjecture_2_6 R
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.not_conjecture_2_6

/--
info: 'DimensionalHelly.not_conjecture_2_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.not_conjecture_2_6

/--
info: DimensionalHelly.theorem_2_8_ii.{u_1} (R : Type u_1) [CommRing R] [Nontrivial R] {d r k :
    ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
  (hkr : k ≤ r) :
  ∃ X M,
    IsLowerSet X ∧
      (∀ (v : Fin (d + r)), {v} ∈ X) ∧
        IsLeray R d X ∧
          M.E = Set.univ ∧
            (∀ (v : Fin (d + r)), M.Indep {v}) ∧
              M.eRank = ↑r ∧
                (∀ (m : ℕ), KimLewCondition X M d m k) ∧
                  ∀ (B : Finset (Fin (d + r))),
                    M.IsBase ↑B →
                      ∀ (ℓ : ℕ),
                        1 ≤ ℓ →
                          ℓ ≤ r.choose (r - k + 1) →
                            IsGreatest
                              {x |
                                ∃ 𝓘 ⊆ powersetCard (r - k + 1) B,
                                  #𝓘 = ℓ ∧ x = ∑ I ∈ 𝓘, linkLerayDim R X (outside M (B \ I))}
                              (↑d + 1 - ↑ℓ)
-/
#guard_msgs (whitespace := lax) in
#check DimensionalHelly.theorem_2_8_ii

/--
info: 'DimensionalHelly.theorem_2_8_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DimensionalHelly.theorem_2_8_ii
