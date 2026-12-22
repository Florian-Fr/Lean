module

public import Mathlib.Algebra.Colimit.Module
public import TopComb.Cohomology.BorelCyclicDegrees
public import TopComb.Cohomology.BorelLocalizationCyclic
public import TopComb.Cohomology.BorelTrivialAction

/-!
# High-degree localization and restriction to fixed points

For `G = ℤ/p`, `K = 𝔽_p`, `0 ≠ t ∈ H²(BG; K)` and `S` the powers of `t`, we model degree `r`
of `S⁻¹H*_G(X; K)` by the direct limit of `Hʳ⁺²ʲ_G(X; K)` under cupping with `t`. The localization
map from `Hʳ_G(X; K)` is surjective from degree `n` on and bijective above it, when `Hⁱ(X; K)`
vanishes for `i > n`. The same conclusions hold for restriction to the fixed point set if it is
taut and its complement has finite `S`-type. Here the Künneth theorem for the trivial action gives
injectivity of cupping with powers of `t` on the target in every degree.

These are the absolute forms of tom Dieck, *Transformation Groups* (1987), III.(4.8)–(4.9),
p. 199, for cyclic groups of prime order.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh cup bijective_cup_of_ne_zero_two)

section DirectLimit

variable {k : Type} [Field k] (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
  (f : ∀ i, M i →ₗ[k] M (i + 1))

/-- The linear transition maps for a sequence of modules. -/
def transition (i j : ℕ) (h : i ≤ j) : M i →ₗ[k] M j :=
  Nat.leRecOn (motive := fun n => M i →ₗ[k] M n) h (fun {n} a => (f n).comp a) LinearMap.id

lemma transition_self (i : ℕ) : transition M f i i le_rfl = LinearMap.id :=
  Nat.leRecOn_self _

lemma transition_succ (i j : ℕ) (h : i ≤ j) :
    transition M f i (j + 1) (Nat.le_succ_of_le h) = (f j).comp (transition M f i j h) :=
  Nat.leRecOn_succ h _

instance : DirectedSystem M (transition M f · · ·) where
  map_self i x := by rw [transition_self]; rfl
  map_map l j i hij hjl x := by
    induction l, hjl using Nat.le_induction with
    | base => rw [transition_self]; rfl
    | succ l hjl ih =>
      rw [transition_succ _ _ _ _ hjl, transition_succ _ _ _ _ (hij.trans hjl),
        LinearMap.comp_apply, LinearMap.comp_apply, ih]

/-- The zeroth stage maps onto the direct limit when all steps are surjective. -/
lemma surjective_stage_zero (h : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (Module.DirectLimit.of k ℕ M (transition M f) 0) := by
  intro y
  obtain ⟨j, x, rfl⟩ := Module.DirectLimit.exists_of y
  have hj : Function.Surjective (transition M f 0 j (Nat.zero_le j)) := by
    clear x
    induction j with
    | zero => rw [transition_self]; exact Function.surjective_id
    | succ j ih =>
      rw [transition_succ _ _ _ _ (Nat.zero_le j)]
      exact (h j).comp ih
  obtain ⟨z, rfl⟩ := hj x
  exact ⟨z, Module.DirectLimit.of_f.symm⟩

/-- The zeroth stage embeds into the direct limit when all steps are injective. -/
lemma injective_stage_zero (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (Module.DirectLimit.of k ℕ M (transition M f) 0) := by
  intro x y hxy
  obtain ⟨j, hj, hxy⟩ := Module.DirectLimit.exists_eq_of_of_eq hxy
  have hi : Function.Injective (transition M f 0 j (Nat.zero_le j)) := by
    clear hj hxy
    induction j with
    | zero => rw [transition_self]; exact Function.injective_id
    | succ j ih =>
      rw [transition_succ _ _ _ _ (Nat.zero_le j)]
      exact (h j).comp ih
  exact hi hxy

end DirectLimit

section Localization

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- Classes with denominator `tʲ` and total degree `r` have numerators of degree `r + 2j`. -/
abbrev stage (r j : ℕ) : Type := H p (Base p X) (r + 2 * j)

/-- The degree-`r` part of Borel cohomology localized at powers of `t`. -/
abbrev Localized (t : Coh p 2) (r : ℕ) : Type :=
  Module.DirectLimit (stage p X r) (transition (stage p X r) (k := ZMod p)
    (fun i => mult p X t (r + 2 * i)))

/-- The localization map in degree `r`, `x ↦ x/1`. -/
def toLocalized (t : Coh p 2) (r : ℕ) :
    H p (Base p X) r →ₗ[ZMod p] Localized p X t r :=
  Module.DirectLimit.of (ZMod p) ℕ (stage p X r) (transition (stage p X r) (k := ZMod p)
    (fun i => mult p X t (r + 2 * i))) 0

variable [ContinuousConstSMul (Cg p) X]

/-- **tom Dieck III.(4.8)** for the cyclic group of prime order. -/
theorem high_degree_localization {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    {t : Coh p 2} (ht : t ≠ 0) (r : ℕ) :
    (n < r → Function.Bijective (toLocalized p X t r)) ∧
      (n ≤ r → Function.Surjective (toLocalized p X t r)) := by
  let f : ∀ i, stage p X r i →ₗ[ZMod p] stage p X r (i + 1) := fun i => mult p X t (r + 2 * i)
  have hs : n ≤ r → Function.Surjective (toLocalized p X t r) := fun hr =>
    surjective_stage_zero (stage p X r) f fun i => (high_degree p X hX ht _).2 (by omega)
  exact ⟨fun hr => ⟨injective_stage_zero (stage p X r) f fun i =>
    ((high_degree p X hX ht _).1 (by omega)).1, hs hr.le⟩, hs⟩

end Localization

section Powers

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- The action of a homogeneous class from `BG` on the Borel construction. -/
abbrev action {d : ℕ} (u : Coh p d) (i j : ℕ) (h : d + i = j) :
    H p (Base p X) i →ₗ[ZMod p] H p (Base p X) j :=
  (Base p X).singularCup (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom d i j h
    (TopCat.singularCohomologyMap (projB p X) d u)

lemma action_one (i : ℕ) :
    action p X ((BG p).singularCohomologyZeroOne) i i (zero_add i) = LinearMap.id := by
  ext x
  unfold action
  rw [singularCohomologyMap_singularCohomologyZeroOne]
  exact (Base p X).singularCup_singularCohomologyZeroOne_left _ x

lemma action_mul {a b c i j : ℕ} (hab : a + b = c) (hi : c + i = j)
    (x : Coh p a) (y : Coh p b) :
    action p X (cup p a b c hab x y) i j hi =
      (action p X x (b + i) j (by omega)).comp (action p X y i (b + i) rfl) := by
  ext z
  unfold action cup
  rw [LinearMap.comp_apply, ← TopCat.singularCup_naturality]
  exact (Base p X).singularCup_assoc_unit (ZMod p) hab hi rfl (by omega) _ _ _

variable [ContinuousConstSMul (Cg p) X]

/-- The same bounds as in (4.7) hold for action by every power of `t`. -/
theorem high_degree_powers {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    {t : Coh p 2} (ht : t ≠ 0) {s : BorelClass (Cg p) (ZMod p)}
    (hs : BorelClass.Powers ⟨2, t⟩ s) :
    ∀ i j (h : s.1 + i = j), (n < i → Function.Bijective (action p X s.2 i j h)) ∧
      (n ≤ i → Function.Surjective (action p X s.2 i j h)) := by
  induction hs with
  | one =>
    intro i j h
    obtain rfl : i = j := by simpa using h
    change (n < i → Function.Bijective (action p X (BG p).singularCohomologyZeroOne i i (zero_add i))) ∧
      (n ≤ i → Function.Surjective (action p X (BG p).singularCohomologyZeroOne i i (zero_add i)))
    rw [action_one]
    exact ⟨fun _ => Function.bijective_id, fun _ => Function.surjective_id⟩
  | self =>
    intro i j h
    obtain rfl : j = i + 2 := (h.symm.trans (add_comm _ _))
    exact high_degree p X hX ht i
  | mul a b c hab _ _ iha ihb =>
    intro i j h
    change c + i = j at h
    have he := action_mul p X hab h a.2 b.2
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · change Function.Bijective (action p X (cup p _ _ c hab a.2 b.2) i j h)
      rw [he]
      exact ((iha (b.1 + i) j (by omega)).1 (by omega)).comp ((ihb i _ rfl).1 hi)
    · change Function.Surjective (action p X (cup p _ _ c hab a.2 b.2) i j h)
      rw [he]
      exact ((iha (b.1 + i) j (by omega)).2 (by omega)).comp ((ihb i _ rfl).2 hi)

end Powers

section Fixed

variable (p : ℕ) [Fact p.Prime]

/-- Künneth gives injectivity of multiplication by every power of `t` in every degree for a
trivial action, even when the space has classes in arbitrarily high degrees. -/
theorem injective_action_trivial {F : Type} [TopologicalSpace F] [MulAction (Cg p) F]
    (hF : ∀ (g : Cg p) (x : F), g • x = x) {t : Coh p 2} (ht : t ≠ 0)
    {s : BorelClass (Cg p) (ZMod p)} (hs : BorelClass.Powers ⟨2, t⟩ s)
    (i j : ℕ) (h : s.1 + i = j) : Function.Injective (action p F s.2 i j h) := by
  let f := (borelTrivialIso hF).hom
  have hf : ∀ q, Function.Bijective (TopCat.singularCohomologyMap (R := Fp p)
      (k := ZMod p) (M := Fp p) f q) := by
    intro q
    have : IsIso (TopCat.singularCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p) f q) :=
      (borelTrivialHomeomorph hF).toHomotopyEquiv.isIso_singularCohomologyMap
        (Fp p) (ZMod p) (Fp p) q
    exact ConcreteCategory.bijective_of_isIso _
  have hp : f ≫ fst (BG p) (TopCat.of F) = projB p F := by
    refine TopCat.ext fun z => ?_
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    exact (borelBaseProj_mk e x).symm
  have hs' := injective_cup_of_powers p
    (t := ⟨2, t⟩) (fun _ _ h' => (bijective_cup_of_ne_zero_two p ht h').1) hs
  have key := Volovikov.injective_singularCup_singularCohomologyMap (ZMod p) f hf
    (TopCat.singularCohomologyMap (fst (BG p) (TopCat.of F)) s.1 s.2)
    (Volovikov.injective_singularCup_fst (ZMod p) (BG p) (TopCat.of F)
      (Volovikov.finite_singularHomology_classifyingSpace (ZMod p) (Cg p)) s.2 hs') i j h
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hp] at key
  exact key

variable (X : Type) [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  [T2Space X]

/-- Restriction of cohomology to the fixed point subspace. -/
abbrev fixedRestriction (i : ℕ) :=
  (borelCohomologyMap (R := Fp p) (k := ZMod p) (M := Fp p)
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) i).hom

/-- **tom Dieck III.(4.9)** for `G = ℤ/p`. The localization theorem controls the kernel and
cokernel of restriction. Powers of `t` can be cancelled on the source above degree `n` and on
the target in all degrees. Surjectivity uses divisibility on the source from degree `n` on. -/
theorem high_degree_fixed {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    {t : Coh p 2} (ht : t ≠ 0) (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) (r : ℕ) :
    (n < r → Function.Bijective (fixedRestriction p X r)) ∧
      (n ≤ r → Function.Surjective (fixedRestriction p X r)) := by
  have loc := borelLocalization_fixedPoints_zmod p (Fp p) htaut hfin
  have hF : ∀ (g : Cg p) (x : fixedSetSubMulAction (Cg p) X), g • x = x :=
    fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g)
  have hs : n ≤ r → Function.Surjective (fixedRestriction p X r) := by
    intro hr y
    obtain ⟨s, hs, x, hx⟩ := loc.2 r y
    obtain ⟨z, hz⟩ := (high_degree_powers p X hX ht hs r _ rfl).2 hr x
    refine ⟨z, injective_action_trivial p hF ht hs r _ rfl ?_⟩
    exact (borelCupAction_borelCohomologyMap (ZMod p) (Fp p)
      (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) s.1 r _ rfl s.2 z).trans
        ((congrArg (fixedRestriction p X (s.1 + r)) hz).trans hx)
  refine ⟨fun hr => ⟨(injective_iff_map_eq_zero _).mpr ?_, hs hr.le⟩, hs⟩
  intro x hx
  obtain ⟨s, hs, h⟩ := loc.1 r x hx
  exact ((high_degree_powers p X hX ht hs r _ rfl).1 hr).1 (h.trans (map_zero _).symm)

end Fixed

end TopComb.BorelCyclicDegrees
