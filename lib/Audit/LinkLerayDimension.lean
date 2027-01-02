module

import TopComb.Leray.FractionField
import TopComb.Leray.LinkLerayDimension
import TopComb.Leray.LinkLerayMatroid
import TopComb.ColorfulHelly.SetDimension
import TopComb.ColorfulHelly.MinimalConvexSet

/-! Guards the definitions of the link-Leray dimension and of the dimension of a set, and the
them, on coefficients and on minimal convex sets. -/
open TopComb TopComb.Leray TopComb.SetChain

/--
info: TopComb.Leray.acyc_of_isFractionRing.{u_1, u_2, u_3} {α : Type u_1} [LinearOrder α] {R :
    Type u_2} [CommRing R]
  {K : Type u_3} [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K] {S : Set (Finset α)}
    {n : ℕ}
  (h : Acyc R S n) : Acyc K S n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.acyc_of_isFractionRing

/--
info: 'TopComb.Leray.acyc_of_isFractionRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.acyc_of_isFractionRing

/--
info: TopComb.Leray.IsLeray.of_isFractionRing.{u_1, u_2, u_3} {α : Type u_1} [LinearOrder α] {R :
    Type u_2} [CommRing R]
  (K : Type u_3) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K] {S : Set (Finset α)}
    {d : ℕ}
  (h : IsLeray R d S) : IsLeray K d S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsLeray.of_isFractionRing

/--
info: 'TopComb.Leray.IsLeray.of_isFractionRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.of_isFractionRing

/--
info: TopComb.Leray.lerayNumber_le_of_isFractionRing.{u_1, u_2, u_3} {α : Type u_1} [LinearOrder
    α] (R : Type u_2)
  [CommRing R] (K : Type u_3) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K] (S : Set
    (Finset α)) :
  lerayNumber K S ≤ lerayNumber R S
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.lerayNumber_le_of_isFractionRing

/--
info: 'TopComb.Leray.lerayNumber_le_of_isFractionRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.lerayNumber_le_of_isFractionRing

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
  ↑(sInf {n : ℕ | ∀ (j : ℕ), n ≤ j → Acyc R (link X σ) j}) - 1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Leray.homologyBound

/--
info: 'TopComb.Leray.homologyBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.homologyBound

/--
info: TopComb.Leray.linkLerayDim_le_iff.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type u_2}
    [CommRing R]
  {X : Set (Finset α)} {W : Finset α} {n : ℕ} [Finite α] (h : W ∈ X) : linkLerayDim R X W ≤ ↑n ↔
    IsLeray R n (link X W)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.linkLerayDim_le_iff

/--
info: 'TopComb.Leray.linkLerayDim_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.linkLerayDim_le_iff

/--
info: TopComb.Leray.IsLeray.linkLerayDim_le.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type
    u_2} [CommRing R]
  {X : Set (Finset α)} {d : ℕ} [Finite α] (hX : IsLowerSet X) (h : IsLeray R d X) (W : Finset α) :
  linkLerayDim R X W ≤ ↑d
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsLeray.linkLerayDim_le

/--
info: 'TopComb.Leray.IsLeray.linkLerayDim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.linkLerayDim_le

/--
info: TopComb.Leray.link_link_sdiff.{u_1} {α : Type u_1} [LinearOrder α] {σ τ : Finset α} (X :
    Set (Finset α)) (h : σ ⊆ τ) :
  link (link X σ) (τ \ σ) = link X τ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.link_link_sdiff

/--
info: 'TopComb.Leray.link_link_sdiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.link_link_sdiff

/--
info: TopComb.Leray.linkLerayDim_anti.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type u_2}
    [CommRing R]
  {X : Set (Finset α)} {σ τ : Finset α} [Finite α] (hX : IsLowerSet X) (h : σ ⊆ τ) (hτ : τ ∈ X) :
  linkLerayDim R X τ ≤ linkLerayDim R X σ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.linkLerayDim_anti

/--
info: 'TopComb.Leray.linkLerayDim_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.linkLerayDim_anti

/--
info: TopComb.Leray.le_linkLerayDim_of_not_acyc.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R :
    Type u_2} [CommRing R]
  {X : Set (Finset α)} {τ : Finset α} {n : ℕ} [Finite α] (hτ : τ ∈ X) (h : ¬Acyc R (link X τ) n) :
  ↑n ≤ linkLerayDim R X τ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.le_linkLerayDim_of_not_acyc

/--
info: 'TopComb.Leray.le_linkLerayDim_of_not_acyc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.le_linkLerayDim_of_not_acyc

/--
info: TopComb.Leray.homologyBound_lt_iff.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type u_2}
    [CommRing R]
  {X : Set (Finset α)} {σ : Finset α} {n : ℕ} [Finite α] :
  homologyBound R X σ < ↑n ↔ ∀ (j : ℕ), n ≤ j → Acyc R (link X σ) j
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.homologyBound_lt_iff

/--
info: 'TopComb.Leray.homologyBound_lt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.homologyBound_lt_iff

/--
info: TopComb.Leray.homologyBound_le_linkLerayDim.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R :
    Type u_2} [CommRing R]
  {X : Set (Finset α)} {σ : Finset α} [Finite α] (hσ : σ ∈ X) : homologyBound R X σ ≤
    linkLerayDim R X σ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.homologyBound_le_linkLerayDim

/--
info: 'TopComb.Leray.homologyBound_le_linkLerayDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.homologyBound_le_linkLerayDim

/--
info: TopComb.Leray.linkLerayDim_eq_zero_of_maximal.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R
    : Type u_2} [CommRing R]
  {X : Set (Finset α)} {σ : Finset α} [Finite α] (hσ : σ ∈ X) (h : ∀ τ ∈ X, σ ⊆ τ → τ = σ) :
    linkLerayDim R X σ = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.linkLerayDim_eq_zero_of_maximal

/--
info: 'TopComb.Leray.linkLerayDim_eq_zero_of_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.linkLerayDim_eq_zero_of_maximal

/--
info: TopComb.Leray.isGreatest_homologyBound.{u_1, u_2} {α : Type u_1} [LinearOrder α] {R : Type
    u_2} [CommRing R]
  {X : Set (Finset α)} [Finite α] [Nontrivial R] (hX : IsLowerSet X) (hne : X.Nonempty) :
  IsGreatest (homologyBound R X '' X) ↑(lerayNumber R X).toNat
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.isGreatest_homologyBound

/--
info: 'TopComb.Leray.isGreatest_homologyBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isGreatest_homologyBound

/--
info: TopComb.Leray.linkLerayDim_le_of_isFractionRing.{u_1, u_2, u_3} {α : Type u_1} [LinearOrder
    α] (R : Type u_2)
  [CommRing R] [Finite α] [IsDomain R] (K : Type u_3) [Field K] [Algebra R K] [IsFractionRing R
    K] (X : Set (Finset α))
  (W : Finset α) : linkLerayDim K X W ≤ linkLerayDim R X W
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.linkLerayDim_le_of_isFractionRing

/--
info: 'TopComb.Leray.linkLerayDim_le_of_isFractionRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.linkLerayDim_le_of_isFractionRing

/--
info: TopComb.Leray.exists_eRk_compl_le_linkLerayDim.{u_1, u_2} {α : Type u_1} [LinearOrder α]
    [Finite α] (R : Type u_2)
  [CommRing R] [IsDomain R] {X : Set (Finset α)} (hX : IsLowerSet X) (M : Matroid α) (hE : M.E =
    Set.univ)
  (hM : ∀ (s : Finset α), M.Indep ↑s → s ∈ X) : ∃ τ ∈ X, ∃ n, M.eRk (↑τ)ᶜ ≤ ↑n ∧ ↑n ≤
    linkLerayDim R X τ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.exists_eRk_compl_le_linkLerayDim

/--
info: 'TopComb.Leray.exists_eRk_compl_le_linkLerayDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_eRk_compl_le_linkLerayDim

/--
info: TopComb.Leray.exists_indep_notMem_of_homologyBound_lt.{u_1, u_2} {α : Type u_1}
    [LinearOrder α] [Finite α]
  {R : Type u_2} [CommRing R] [IsDomain R] {X : Set (Finset α)} (hX : IsLowerSet X) (M : Matroid
    α)
  (hE : M.E = Set.univ) (hV : ∀ σ ∈ X, ↑σ ≠ Set.univ)
  (h : ∀ σ ∈ X, ¬M.Indep (↑σ)ᶜ → ∀ (n : ℕ), M.eRk (↑σ)ᶜ = ↑n → homologyBound R X σ + 1 ≤ ↑n) : ∃
    s, M.Indep ↑s ∧ s ∉ X
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.exists_indep_notMem_of_homologyBound_lt

/--
info: 'TopComb.Leray.exists_indep_notMem_of_homologyBound_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.exists_indep_notMem_of_homologyBound_lt

/--
info: TopComb.Leray.IsLeray.exists_indep_card_eq_notMem.{u_1, u_2} {α : Type u_1} [LinearOrder α]
    [Finite α] {R : Type u_2}
  [CommRing R] [IsDomain R] {X : Set (Finset α)} {d : ℕ} (hd : IsLeray R d X) (hX : IsLowerSet X)
    (M : Matroid α)
  (hr : ↑(d + 1) ≤ M.eRank) {s : Finset α} (hs : M.Indep ↑s) (hsX : s ∉ X) : ∃ A, M.Indep ↑A ∧
    A.card = d + 1 ∧ A ∉ X
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Leray.IsLeray.exists_indep_card_eq_notMem

/--
info: 'TopComb.Leray.IsLeray.exists_indep_card_eq_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsLeray.exists_indep_card_eq_notMem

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

/--
info: TopComb.setDim_mono.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ
    E] {A B : Set E}
  (h : A ⊆ B) : setDim A ≤ setDim B
-/
#guard_msgs (whitespace := lax) in
#check TopComb.setDim_mono

/--
info: 'TopComb.setDim_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setDim_mono

/--
info: TopComb.setDim_nonneg_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] {A : Set E} :
    0 ≤ setDim A ↔ A.Nonempty
-/
#guard_msgs (whitespace := lax) in
#check TopComb.setDim_nonneg_iff

/--
info: 'TopComb.setDim_nonneg_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setDim_nonneg_iff

/--
info: TopComb.card_sub_one_le_setDim.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A : Set E}
  {T : Finset E} (hT : AffineIndependent ℝ Subtype.val) (h : ↑T ⊆ A) : ↑T.card - 1 ≤ setDim A
-/
#guard_msgs (whitespace := lax) in
#check TopComb.card_sub_one_le_setDim

/--
info: 'TopComb.card_sub_one_le_setDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_sub_one_le_setDim

/--
info: TopComb.linkLerayDim_nerveFaces_le_setDim.{u_1, u_2, u_3} {E : Type u_1} [AddCommGroup E]
    [Module ℝ E]
  [FiniteDimensional ℝ E] (R : Type u_2) [CommRing R] {ι : Type u_3} [Finite ι] [LinearOrder ι]
    {U : ι → Set E}
  (hU : ∀ (i : ι), Convex ℝ (U i)) (W : Finset ι) : linkLerayDim R (nerveFaces U) W ≤ setDim (⋂ i
    ∈ W, U i)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.linkLerayDim_nerveFaces_le_setDim

/--
info: 'TopComb.linkLerayDim_nerveFaces_le_setDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linkLerayDim_nerveFaces_le_setDim

/--
info: TopComb.exists_minimal_convex_meeting.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : Type u_2}
  {W : ρ → Set E} (hW : ∀ (r : ρ), IsClosed (W r)) {Q₀ : Set E} (hc : IsCompact Q₀) (hQ₀ : Convex
    ℝ Q₀)
  (h : ∀ (r : ρ), (Q₀ ∩ W r).Nonempty) :
  ∃ Q ⊆ Q₀, Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧ ∀ (r : ρ), (Q ∩ W r).Nonempty) Q
-/
#guard_msgs (whitespace := lax) in
#check TopComb.exists_minimal_convex_meeting

/--
info: 'TopComb.exists_minimal_convex_meeting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_minimal_convex_meeting

/--
info: TopComb.exists_eq_convexHull_of_minimal.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  {ρ : Type u_2} {W : ρ → Set E} [Finite ρ] {Q : Set E}
  (hQ : Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧ ∀ (r : ρ), (Q ∩ W r).Nonempty) Q) :
  ∃ F, F.Finite ∧ Q = (convexHull ℝ) F
-/
#guard_msgs (whitespace := lax) in
#check TopComb.exists_eq_convexHull_of_minimal

/--
info: 'TopComb.exists_eq_convexHull_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_convexHull_of_minimal

/--
info: TopComb.exists_inter_subset_singleton_of_minimal.{u_1, u_2} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Type u_2} {W : ρ → Set E} [Finite ρ] {Q : Set E}
  (hQ : Minimal (fun Q => IsCompact Q ∧ Convex ℝ Q ∧ ∀ (r : ρ), (Q ∩ W r).Nonempty) Q) {v : E}
  (hv : v ∈ Set.extremePoints ℝ Q) : ∃ r, Q ∩ W r ⊆ {v}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.exists_inter_subset_singleton_of_minimal

/--
info: 'TopComb.exists_inter_subset_singleton_of_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_inter_subset_singleton_of_minimal

/--
info: TopComb.exists_erase_eq_singleton.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type u_2} [DecidableEq ι] {Q : Set E} (hQ : Convex ℝ Q) {d : ℕ}
  (hd : Module.finrank ℝ ↥(vectorSpan ℝ Q) ≤ d) {v : E} (hv : v ∈ Set.extremePoints ℝ Q) {D : ι →
    Set E}
  (hD : ∀ (i : ι), Convex ℝ (D i)) {T : Finset ι} (hT : T.card = d + 1) (h : Q ∩ ⋂ i ∈ T, D i =
    {v}) :
  ∃ i ∈ T, Q ∩ ⋂ j ∈ T.erase i, D j = {v}
-/
#guard_msgs (whitespace := lax) in
#check TopComb.exists_erase_eq_singleton

/--
info: 'TopComb.exists_erase_eq_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_erase_eq_singleton

/--
info: TopComb.exists_affineIndependent_extremePoints.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Set E} (hc : IsCompact Q) (hQ : Convex ℝ Q) (hne : Q.Nonempty) {d
    : ℕ}
  (hd : Module.finrank ℝ ↥(vectorSpan ℝ Q) = d) :
  ∃ T, ↑T ⊆ Set.extremePoints ℝ Q ∧ T.card = d + 1 ∧ AffineIndependent ℝ Subtype.val
-/
#guard_msgs (whitespace := lax) in
#check TopComb.exists_affineIndependent_extremePoints

/--
info: 'TopComb.exists_affineIndependent_extremePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_affineIndependent_extremePoints
