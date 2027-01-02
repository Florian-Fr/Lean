module

import TopComb.Index.Products.StiefelConstrained
import TopComb.MassPartition.WeakContinuity
import TopComb.MassPartition.CommonLevel

/-! Guards the Borsuk–Ulam theorem for frames with linear conditions, the continuity of masses
of moving sets and the theorem on common levels. -/
open TopComb

/--
info: def TopComb.Z2.Stiefel.reindex : {k n : ℕ} → Equiv.Perm (Fin k) → Z2.Stiefel k n →
    Z2.Stiefel k n :=
fun {k n} e f => ⟨fun i => f.vec (e i), ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Z2.Stiefel.reindex

/--
info: 'TopComb.Z2.Stiefel.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.Stiefel.reindex

/--
info: TopComb.Products.exists_zero_stiefel_perm {k n : ℕ} (e : Equiv.Perm (Fin k)) (c : Fin k → ℕ)
  (hc : ∀ (j : Fin k), c j + ↑(e j) + 1 ≤ n) (F : Z2.Stiefel k n → (j : Fin k) × Fin (c j) → ℝ)
    (hF : Continuous F)
  (heq :
    ∀ (f : Z2.Stiefel k n) (i : Fin k) (p : (j : Fin k) × Fin (c j)),
      F (Z2.Stiefel.negAt i f) p = (if i = p.fst then -1 else 1) * F f p) :
  ∃ f, F f = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Products.exists_zero_stiefel_perm

/--
info: 'TopComb.Products.exists_zero_stiefel_perm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_stiefel_perm

/--
info: TopComb.Products.exists_zero_stiefel_orthogonal {k n : ℕ} (e : Equiv.Perm (Fin k)) (c : Fin
    k → ℕ)
  (hc : ∀ (j : Fin k), c j + ↑(e j) + 1 ≤ n) (i₀ : Fin k) (a : (i : Fin k) → Fin (c i) → Fin n →
    ℝ)
  {s : Set (Z2.Stiefel k n)} (hs : IsClosed s) (hinv : ∀ f ∈ s, ∀ (i : Fin k), Z2.Stiefel.negAt i
    f ∈ s)
  (ha : ∀ (f : Z2.Stiefel k n), (∀ (i : Fin k), i ≠ i₀ → ∀ (l : Fin (c i)), f.vec i ⬝ᵥ a i l = 0)
    → f ∈ s)
  (F : ↑s → Fin (c i₀) → ℝ) (hF : Continuous F)
  (heq : ∀ (f : ↑s) (i : Fin k) (j : Fin (c i₀)), F ⟨Z2.Stiefel.negAt i ↑f, ⋯⟩ j = (if i = i₀
    then -1 else 1) * F f j) :
  ∃ f, F f = 0 ∧ ∀ (i : Fin k), i ≠ i₀ → ∀ (l : Fin (c i)), (↑f).vec i ⬝ᵥ a i l = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Products.exists_zero_stiefel_orthogonal

/--
info: 'TopComb.Products.exists_zero_stiefel_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Products.exists_zero_stiefel_orthogonal

/--
info: def TopComb.MassPartition.signedMass.{u_2} : {Ω : Type u_2} →
  [inst : MeasurableSpace Ω] → MeasureTheory.Measure Ω → (Ω → ℝ) → ℝ :=
fun {Ω} [MeasurableSpace Ω] μ g => μ.real {x | 0 < g x} - μ.real {x | g x < 0}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MassPartition.signedMass

/--
info: 'TopComb.MassPartition.signedMass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.signedMass

/--
info: TopComb.MassPartition.eventually_measureReal_setOf_nonneg_lt.{u_1, u_2} {T : Type u_1} {Ω :
    Type u_2}
  [TopologicalSpace T] [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω]
  [FirstCountableTopology T] {μ : T → MeasureTheory.FiniteMeasure Ω} (hμ : Continuous μ) {g : T →
    Ω → ℝ}
  (hg : Continuous (Function.uncurry g)) (t₀ : T) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (t : T) in nhds t₀, (↑(μ t)).real {x | 0 ≤ g t x} < (↑(μ t₀)).real {x | 0 ≤ g t₀ x} + ε
-/
#guard_msgs (whitespace := lax) in
#check TopComb.MassPartition.eventually_measureReal_setOf_nonneg_lt

/--
info: 'TopComb.MassPartition.eventually_measureReal_setOf_nonneg_lt' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.eventually_measureReal_setOf_nonneg_lt

/--
info: TopComb.MassPartition.measureReal_pos_add_neg.{u_2} {Ω : Type u_2} [TopologicalSpace Ω]
    [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] {g : Ω
    → ℝ}
  (hg : Continuous g) (h0 : μ {x | g x = 0} = 0) : μ.real {x | 0 < g x} + μ.real {x | g x < 0} =
    μ.real Set.univ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.MassPartition.measureReal_pos_add_neg

/--
info: 'TopComb.MassPartition.measureReal_pos_add_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measureReal_pos_add_neg

/--
info: TopComb.MassPartition.measureReal_eq_half_of_signedMass_eq_zero.{u_2} {Ω : Type u_2}
    [TopologicalSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ]
  {g : Ω → ℝ} (hg : Continuous g) (h0 : μ {x | g x = 0} = 0) (h : MassPartition.signedMass μ g =
    0) :
  μ.real {x | 0 < g x} = μ.real Set.univ / 2 ∧ μ.real {x | g x < 0} = μ.real Set.univ / 2
-/
#guard_msgs (whitespace := lax) in
#check TopComb.MassPartition.measureReal_eq_half_of_signedMass_eq_zero

/--
info: 'TopComb.MassPartition.measureReal_eq_half_of_signedMass_eq_zero' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measureReal_eq_half_of_signedMass_eq_zero

/--
info: TopComb.MassPartition.measureReal_univ_eq_zero_of_signedMass_nonpos.{u_2} {Ω : Type u_2}
    [TopologicalSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ]
  {φ : Ω → ℝ} (hφ : Continuous φ) (h0 : ∀ (b : ℝ), μ {x | b - φ x = 0} = 0)
  (h : ∀ (b : ℝ), (MassPartition.signedMass μ fun x => b - φ x) ≤ 0) : μ.real Set.univ = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.MassPartition.measureReal_univ_eq_zero_of_signedMass_nonpos

/--
info: 'TopComb.MassPartition.measureReal_univ_eq_zero_of_signedMass_nonpos' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.measureReal_univ_eq_zero_of_signedMass_nonpos

/--
info: TopComb.MassPartition.continuous_signedMass.{u_1, u_2} {T : Type u_1} {Ω : Type u_2}
    [TopologicalSpace T]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    [FirstCountableTopology T]
  {μ : T → MeasureTheory.FiniteMeasure Ω} (hμ : Continuous μ) {g : T → Ω → ℝ} (hg : Continuous
    (Function.uncurry g))
  (h0 : ∀ (t : T), ↑(μ t) {x | g t x = 0} = 0) : Continuous fun t => MassPartition.signedMass
    (↑(μ t)) (g t)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.MassPartition.continuous_signedMass

/--
info: 'TopComb.MassPartition.continuous_signedMass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.continuous_signedMass

/--
info: TopComb.MassPartition.exists_continuous_zero.{u_1} {P : Type u_1} [TopologicalSpace P] {G :
    P → ℝ → ℝ}
  (hG : Continuous (Function.uncurry G)) (hmono : ∀ (p : P), StrictMono (G p)) (hz : ∀ (p : P), ∃
    b, G p b = 0) :
  ∃ a, Continuous a ∧ ∀ (p : P), G p (a p) = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.MassPartition.exists_continuous_zero

/--
info: 'TopComb.MassPartition.exists_continuous_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_continuous_zero

/--
info: TopComb.MassPartition.exists_common_level.{u_1, u_2} {P : Type u_1} [TopologicalSpace P]
    [CompactSpace P] {n : ℕ}
  {J : Type u_2} (τ : J → P → P) (ε : J → ℝ) {Q : Set P} (hQ : IsClosed Q)
  (hzero : ∀ (f : P → Fin n → ℝ), Continuous f → (∀ (j : J) (p : P), f (τ j p) = ε j • f p) → ∃ p
    ∈ Q, f p = 0)
  (D : Fin (n + 1) → P → ℝ → ℝ) (hD : ∀ (i : Fin (n + 1)), Continuous (Function.uncurry (D i)))
  (hmono : ∀ (i : Fin (n + 1)) (p : P), Monotone (D i p))
  (hsymm : ∀ (i : Fin (n + 1)) (j : J) (p : P) (b : ℝ), D i (τ j p) (ε j * b) = ε j * D i p b) :
  ∃ p ∈ Q,
    (∃ b, ∀ (i : Fin (n + 1)), D i p b = 0) ∨
      (∀ (i : Fin (n + 1)) (b : ℝ), D i p b ≤ 0) ∨ ∀ (i : Fin (n + 1)) (b : ℝ), 0 ≤ D i p b
-/
#guard_msgs (whitespace := lax) in
#check TopComb.MassPartition.exists_common_level

/--
info: 'TopComb.MassPartition.exists_common_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.exists_common_level
