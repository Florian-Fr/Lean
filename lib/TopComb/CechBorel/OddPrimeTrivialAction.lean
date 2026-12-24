module

public import TopComb.CechBorel.OddPrimeLength
public import TopComb.CechBorel.OddPrimeStep
public import TopComb.Cech.Bockstein
public import TopComb.CechBorel.DualitySocle

@[expose] public section

/-!
# The rank inequality for actions that are trivial on integral cohomology

Let `G` be a group of prime order `p` that acts on a finitistic paracompact Hausdorff space `X` with
fixed set `F`, let `A ⊆ X` be closed and invariant, and let `G` act trivially on `Ȟ^*(X, A; ℤ)`.
Then for each `k`

`∑_{i ≥ 0} rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑_{i ≥ 0} rk Ȟ^{k+2i}(X, A; ℤ_p)`

(`CechBorel.tsum_rank_fixed_le_of_trivial_int`; Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.2.2, p. 376, where `X` is finite-dimensional; the statement for finitistic
spaces is mentioned on p. 378).

**Proof.** Let `M^q = Ȟ^q_G(X, A; ℤ)` and `L^q = Ȟ^q_G(X, A; I)`, and consider the sequence
`M^k → L^{k+1} → M^{k+2} → ⋯` of the connecting maps `D` of the integral Gysin sequences. For a
class of degree `q` the restriction to the fibre has values in `H^q = Ȟ^q(X, A; ℤ)`, and by
`CechBorel.altFibre_altCofibre_false` and `CechBorel.altFibre_altCofibre_true` the composites
`H^q → M^q → H^q` and `H^q → L^q → H^q` are `p` and `0`. So the terms of the bound of
`TopComb.relLength_kernelChain_le` are at most the lengths of `H^q / p` for `q − k` even and of
`{h ∈ H^q | p h = 0}` for `q − k` odd, and two consecutive terms have the sum
`rk Ȟ^q(X, A; ℤ_p)` by the universal coefficient sequence (`CechBorel.rankENat_eq_relLength`). For
the fixed set all these relations are equalities. If the sum for `X` is finite, the localization
`CechBorel.exists_altSteps_eq_altMap` shows that the restriction to the fixed set maps the image of
`D` for `X` onto the image of `D` for `F` in large degrees, and the lengths can be compared.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb

universe u

namespace CechBorel

section Coefficients

variable (p : ℕ) [Fact p.Prime] {X : Type u} [TopologicalSpace X] (A : Set X)

omit [TopologicalSpace X] in
/-- The rank of a vector space over `ℤ_p` is its length as an abelian group. -/
theorem length_int_eq_rankENat (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    (i : Module ℤ V) : @Module.length ℤ V _ _ i = rankENat (ZMod p) V := by
  rw [Subsingleton.elim i (AddCommGroup.toIntModule V)]
  let _ : Algebra ℤ (ZMod p) := Ring.toIntAlgebra _
  have h : IsScalarTower ℤ (ZMod p) V := ⟨fun z a x => by
    rw [Algebra.smul_def, mul_smul]
    exact Int.cast_smul_eq_zsmul _ z _⟩
  exact (@Module.length_eq_of_surjective (ZMod p) V _ _ _ ℤ _ (Ring.toIntAlgebra _)
    (AddCommGroup.toIntModule V) h ZMod.intCast_surjective).trans (Module.length_eq_rank _ _)

/-- **The multiplication with `p`** on `Ȟⁿ(X, A; ℤ)`. -/
def primeMul (n : ℕ) : Cech.cohomology PUnit.{1} X A intCoeff.{u} n →ₗ[ℤ]
    Cech.cohomology PUnit.{1} X A intCoeff.{u} n :=
  p • LinearMap.id

omit [Fact p.Prime] in
theorem primeMul_apply (n : ℕ) (x : Cech.cohomology PUnit.{1} X A intCoeff.{u} n) :
    primeMul p A n x = p • x :=
  rfl

/-- **The rank of `Ȟⁿ(X, A; ℤ_p)`** is the sum of the lengths of `Ȟⁿ(X, A; ℤ) / p` and of the
kernel of `p` on `Ȟⁿ⁺¹(X, A; ℤ)`. -/
theorem rankENat_eq_relLength (n : ℕ) :
    rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) n) =
      relLength (LinearMap.range (primeMul p A n)) ⊤ +
      relLength ⊥ (LinearMap.ker (primeMul p A (n + 1))) := by
  have h : ∀ n, (coefficientMap (G := PUnit.{1}) .rel A (p • 𝟙 intCoeff.{u}) n).hom =
      primeMul p A n := fun n => LinearMap.ext (coefficientMap_mul_apply p .rel A n)
  refine (length_int_eq_rankENat p _ _).symm.trans
    ((modCohomologyIso (G := PUnit.{1}) p .rel A n).toLinearEquiv.length_eq.trans ?_)
  refine length_eq_relLength_add (r := (coefficientMap (G := PUnit.{1}) .rel A
    (reductionCoeff p) n).hom) (β := (Cech.bockstein (G := PUnit.{1}) p .rel A n).hom) ?_
    (exact_coefficientMap_reduction_bockstein p .rel A n) ?_
  · rw [← h]
    exact exact_coefficientMap_mul_reduction p .rel A n
  · rw [← h]
    exact exact_bockstein_coefficientMap_mul p .rel A n

/-- **The bounds of the terms** in the length estimate: the length of `Ȟⁿ(X, A; ℤ) / p` for `false`
and of the kernel of `p` on `Ȟⁿ(X, A; ℤ)` for `true`. -/
def altBound : Bool → ℕ → ℕ∞
  | false, n => relLength (LinearMap.range (primeMul p A n)) ⊤
  | true, n => relLength ⊥ (LinearMap.ker (primeMul p A n))

end Coefficients

/-- The alternating sequence `false, true, false, …`. -/
def altParity : ℕ → Bool
  | 0 => false
  | n + 1 => !(altParity n)

theorem altParity_two_mul (n : ℕ) : altParity (2 * n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (!(!(altParity (2 * n)))) = false
    rw [ih]
    rfl

/-- The sum of the bounds over `2 M` consecutive degrees is a sum of ranks. -/
theorem sum_altBound (p : ℕ) [Fact p.Prime] {X : Type u} [TopologicalSpace X] (A : Set X)
    (k M : ℕ) : ∑ i ∈ Finset.range (2 * M), altBound p A (altParity i) (k + i) =
      ∑ i ∈ Finset.range M, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p)
        (k + 2 * i)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc, rankENat_eq_relLength]
    have h : altParity (2 * M + 1) = true := congrArg (!·) (altParity_two_mul M)
    rw [h, altParity_two_mul]
    rfl

section Action

variable {p : ℕ} {G : Type} [Group G] [Finite G] (hG : Nat.card G = p) {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hT : ∀ (g : G) n, smulCohomologyMap intCoeff.{u} n hA g = 𝟙 _)

include hG hT

/-- For an action that is trivial on integral cohomology the transfer followed by the restriction to
the fibre is the multiplication with `p`. -/
theorem altFibre_altCofibre_of_trivial (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A intCoeff.{u} n) :
    (altFibre ℤ G hA false n).hom ((altCofibre ℤ hg hA false n).hom x) = p • x := by
  let _ := Fintype.ofFinite G
  refine (altFibre_altCofibre_false ℤ hg hA n x).trans ((Finset.sum_congr rfl fun h _ =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hT h n)) x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hG]
  rfl

omit hG in
theorem altFibre_altCofibre_true_of_trivial (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A intCoeff.{u} n) :
    (altFibre ℤ G hA true n).hom ((altCofibre ℤ hg hA true n).hom x) = 0 := by
  rw [altFibre_altCofibre_true ℤ hg hA n x, hT g n]
  exact sub_self x

/-- **The terms of the length estimate** for an action that is trivial on integral cohomology. -/
theorem relLength_altFibre_le (b : Bool) (n : ℕ) :
    relLength (LinearMap.range ((altFibre ℤ G hA b n).hom ∘ₗ (altCofibre ℤ hg hA b n).hom))
      (LinearMap.range (altFibre ℤ G hA b n).hom) ≤ altBound p A b n := by
  cases b with
  | false =>
    have h : (altFibre ℤ G hA false n).hom ∘ₗ (altCofibre ℤ hg hA false n).hom =
        primeMul p A n :=
      LinearMap.ext fun x => altFibre_altCofibre_of_trivial hG hg hA hT n x
    refine (relLength_mono_right (LinearMap.range_comp_le_range _ _) le_top).trans ?_
    rw [h]
    exact le_rfl
  | true =>
    have h : (altFibre ℤ G hA true n).hom ∘ₗ (altCofibre ℤ hg hA true n).hom = 0 :=
      LinearMap.ext fun x => altFibre_altCofibre_true_of_trivial hg hA hT n x
    rw [h, LinearMap.range_zero]
    refine relLength_mono_right bot_le ?_
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, primeMul_apply, ← altFibre_altCofibre_of_trivial hG hg hA hT]
    exact (congrArg _ ((exact_altFibre_altCofibre ℤ hg hA false n).apply_apply_eq_zero x)).trans
      (map_zero _)

end Action

section Bounds

variable {p : ℕ} {G : Type} [Group G] [Finite G] {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A)

variable (p) in
/-- **The bounds of the length estimate**: for every `n` the images of `Ȟⁿ_G(X, A; ℤ)` and of the
cohomology with coefficients in the augmentation ideal in `Ȟⁿ(X, A; ℤ)`, modulo the images of
`∑_h h^*` and of `g^* - 1`, have at most the lengths of `Ȟⁿ(X, A; ℤ) / p` and of the kernel of `p`
on `Ȟⁿ(X, A; ℤ)`. -/
def HasTateBounds : Prop :=
  ∀ b n, relLength (LinearMap.range ((altFibre ℤ G hA b n).hom ∘ₗ (altCofibre ℤ hg hA b n).hom))
    (LinearMap.range (altFibre ℤ G hA b n).hom) ≤ altBound p A b n

variable {hg hA} (hB : HasTateBounds p hg hA)

include hB

theorem HasTateBounds.exists_eq {b : Bool} {n : ℕ} (h : altBound p A b n = 0)
    (y : AltGroup ℤ G A b n) : ∃ x, (altFibre ℤ G hA b n).hom ((altCofibre ℤ hg hA b n).hom x) =
      (altFibre ℤ G hA b n).hom y :=
  le_of_relLength_eq_zero (le_antisymm ((hB b n).trans h.le) bot_le) ⟨y, rfl⟩

/-- **Classes of high degree come from the lowest degree and the transfer**, if `Ȟ^*(X, A; ℤ) / p`
and the kernel of `p` vanish in the degrees that occur. -/
theorem HasTateBounds.exists_eq_altSteps_add {n : ℕ} (h₀ : ∀ r, altBound p A false (n + 2 * r) = 0)
    (h₁ : ∀ r, altBound p A true (n + 2 * r + 1) = 0) (r : ℕ)
    (y : AltGroup ℤ G A false (n + 2 * r)) :
    ∃ (x : AltGroup ℤ G A false n) (h : Cech.cohomology PUnit.{1} X A intCoeff.{u} (n + 2 * r)),
      y = altSteps ℤ hg hA n r x + (altCofibre ℤ hg hA false (n + 2 * r)).hom h := by
  induction r with
  | zero => exact ⟨y, 0, by rw [map_zero, add_zero]; rfl⟩
  | succ r ih =>
    obtain ⟨h, hh⟩ := hB.exists_eq (h₀ (r + 1)) y
    obtain ⟨l, hl⟩ := (exact_altConnecting_altFibre ℤ hg hA true (n + 2 * r + 1)
      (y - (altCofibre ℤ hg hA false (n + 2 * (r + 1))).hom h)).1
        ((map_sub (altFibre ℤ G hA false (n + 2 * (r + 1))).hom _ _).trans
          (sub_eq_zero.2 hh.symm))
    obtain ⟨h', hh'⟩ := hB.exists_eq (h₁ r) l
    obtain ⟨y', hy'⟩ := (exact_altConnecting_altFibre ℤ hg hA false (n + 2 * r)
      (l - (altCofibre ℤ hg hA true (n + 2 * r + 1)).hom h')).1
        ((map_sub (altFibre ℤ G hA true (n + 2 * r + 1)).hom _ _).trans
          (sub_eq_zero.2 hh'.symm))
    obtain ⟨x, h'', hx⟩ := ih y'
    refine ⟨x, h, ?_⟩
    rw [← sub_eq_iff_eq_add]
    have e₁ : (altConnecting ℤ hg hA true (n + 2 * r + 1)).hom l =
        (altConnecting ℤ hg hA true (n + 2 * r + 1)).hom
          ((altConnecting ℤ hg hA false (n + 2 * r)).hom y') := by
      rw [hy', map_sub, (exact_altCofibre_altConnecting ℤ hg hA true _).apply_apply_eq_zero,
        sub_zero]
    refine hl.symm.trans (e₁.trans (congrArg _ ?_))
    rw [hx, map_add, (exact_altCofibre_altConnecting ℤ hg hA false _).apply_apply_eq_zero,
      add_zero]

end Bounds

section Trivial

variable {p : ℕ} {G : Type} [Group G] [Finite G] (hG : Nat.card G = p) {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hX : ∀ (g : G) (x : X), g • x = x)

include hG hX in
/-- **The terms of the length estimate for a trivial action.** -/
theorem relLength_altFibre_eq (b : Bool) (n : ℕ) :
    relLength (LinearMap.range ((altFibre ℤ G hA b n).hom ∘ₗ (altCofibre ℤ hg hA b n).hom))
      (LinearMap.range (altFibre ℤ G hA b n).hom) = altBound p A b n := by
  have h₁ : ∀ x, (altCofibre ℤ hg hA false n).hom x = (altBase ℤ A hX n).hom (p • x) :=
    fun x => by rw [altCofibre_false_eq ℤ hg hA hX, hG]
  cases b with
  | false =>
    have h : (altFibre ℤ G hA false n).hom ∘ₗ (altCofibre ℤ hg hA false n).hom =
        primeMul p A n := LinearMap.ext fun x =>
      (congrArg _ (h₁ x)).trans (altFibre_altBase ℤ hA hX n _)
    rw [h, LinearMap.range_eq_top.2 fun x => ⟨_, altFibre_altBase ℤ hA hX n x⟩]
    rfl
  | true =>
    have h : (altFibre ℤ G hA true n).hom ∘ₗ (altCofibre ℤ hg hA true n).hom = 0 :=
      LinearMap.ext fun x => (congrArg (altFibre ℤ G hA true n).hom
        (altCofibre_true_eq_zero ℤ hg hA hX n x)).trans (map_zero _)
    have e : LinearMap.range (altFibre ℤ G hA true n).hom =
        LinearMap.ker (altCofibre ℤ hg hA false n).hom :=
      (exact_altFibre_altCofibre ℤ hg hA false n).linearMap_ker_eq.symm
    rw [h, LinearMap.range_zero, e]
    refine congrArg (relLength ⊥) (Submodule.ext fun x => ?_)
    rw [LinearMap.mem_ker, LinearMap.mem_ker, primeMul_apply, h₁]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    rw [← altFibre_altBase ℤ hA hX n (p • x), h, map_zero]

include hX in
/-- For a trivial action the connecting map does not vanish on iterated connecting maps of classes
on which it does not vanish. -/
theorem altConnecting_eq_zero_of_altSteps (n r : ℕ) (x : AltGroup ℤ G A false n)
    (h : (altConnecting ℤ hg hA false (n + 2 * r)).hom (altSteps ℤ hg hA n r x) = 0) :
    (altConnecting ℤ hg hA false n).hom x = 0 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    exact ih (altConnecting_injective_of_trivial ℤ hg hA hX false _ _
      (altConnecting_injective_of_trivial ℤ hg hA hX true _ _ h))

end Trivial

section Inequality

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {A : Set X} (hA' : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) (hX : Cech.Finitistic X)

include hG hA' hX in
/-- **The image of the connecting map for the fixed set** in large degrees comes from the space. -/
theorem exists_altConnecting_altFixed [Finite G] {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hB : HasTateBounds p hg hA) {n : ℕ} (h₀ : ∀ r, altBound p A false (n + 2 * r) = 0)
    (h₁ : ∀ r, altBound p A true (n + 2 * r + 1) = 0) {b : Bool} (hb : b = false)
    (z : AltGroup ℤ G (Subtype.val ⁻¹' A : Set (fixedSub G X)) b n) :
    ∃ x : AltGroup ℤ G A b n,
      (altConnecting ℤ hg (smul_preimage_fixedSub hA) b n).hom ((altFixed ℤ A b n).hom x) =
        (altConnecting ℤ hg (smul_preimage_fixedSub hA) b n).hom z := by
  subst hb
  have : ContinuousConstSMul G (fixedSub G X) := continuousConstSMul_of_trivial fixedSub_smul
  obtain ⟨r, y, hy⟩ := exists_altSteps_eq_altMap ℤ hg hG hA' hA hX n z
  obtain ⟨x, h, rfl⟩ := hB.exists_eq_altSteps_add h₀ h₁ r y
  refine ⟨x, (sub_eq_zero.1 ?_).symm⟩
  rw [← map_sub]
  refine altConnecting_eq_zero_of_altSteps hg (smul_preimage_fixedSub hA) fixedSub_smul n r _ ?_
  have e : altSteps ℤ hg (smul_preimage_fixedSub hA) n r (z - (altFixed ℤ A false n).hom x) =
      (altFixed ℤ A false (n + 2 * r)).hom ((altCofibre ℤ hg hA false (n + 2 * r)).hom h) := by
    rw [map_sub, hy, map_add, sub_eq_iff_eq_add', altMap_altSteps ℤ hg (smul_preimage_fixedSub hA)
      hA]
  rw [e, ← altMap_connecting ℤ hg (smul_preimage_fixedSub hA) hA,
    (exact_altCofibre_altConnecting ℤ hg hA false _).apply_apply_eq_zero, map_zero]

include hG hA' hX in
/-- **The rank inequality in degrees of one parity.** Let `G` be a group of prime order `p` with
generator `g` that acts on the finitistic space `X`, let `A ⊆ X` be closed and invariant, and let
the bounds `HasTateBounds` hold for the action on `Ȟ^*(X, A; ℤ)`. Then for each `k`
`∑_{i ≥ 0} rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑_{i ≥ 0} rk Ȟ^{k+2i}(X, A; ℤ_p)`. -/
theorem HasTateBounds.tsum_rank_fixed_le [Finite G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hB : HasTateBounds p hg hA) (k : ℕ) :
    ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) ≤
      ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (k + 2 * i)) := by
  have : ContinuousConstSMul G (fixedSub G X) := continuousConstSMul_of_trivial fixedSub_smul
  have hF := smul_preimage_fixedSub hA
  let f : ℕ → ℕ∞ := fun i =>
    rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (k + 2 * i))
  by_cases hfin : ∑' i, f i = ⊤
  · exact le_top.trans hfin.ge
  obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero_of_tsum_Ici_lt_top (f := f) (n := 0) (by
    rw [tsum_subtype_eq_of_support_subset fun j _ => Set.mem_Ici.mpr (Nat.zero_le j)]
    exact lt_top_iff_ne_top.2 hfin)
  have hbound : ∀ i ≥ N, altBound p A false (k + 2 * i) = 0 ∧
      altBound p A true (k + 2 * i + 1) = 0 := fun i hi => by
    have h := hN i hi
    rw [show f i = _ from rankENat_eq_relLength p A (k + 2 * i)] at h
    exact add_eq_zero.1 h
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  obtain ⟨M, hM, hM'⟩ : ∃ M, s ⊆ Finset.range M ∧ N ≤ M := by
    refine ⟨s.sup id + 1 + N, fun i hi => Finset.mem_range.2 ?_, by omega⟩
    have := Finset.le_sup (f := id) hi
    rw [id] at this
    omega
  -- the two sequences of connecting maps, starting in degree `k`
  let D := fun i => (altConnecting ℤ hg hA (altParity i) (k + i)).hom
  let ρ := fun i => (altFibre ℤ G hA (altParity i) (k + i)).hom
  let σ := fun i => (altCofibre ℤ hg hA (altParity i) (k + i)).hom
  let D' := fun i => (altConnecting ℤ hg hF (altParity i) (k + i)).hom
  let ρ' := fun i => (altFibre ℤ G hF (altParity i) (k + i)).hom
  let σ' := fun i => (altCofibre ℤ hg hF (altParity i) (k + i)).hom
  let j := fun i => (altFixed (G := G) ℤ A (altParity i) (k + i)).hom
  have h₁ := relLength_kernelChain_le (A := fun i => AltGroup ℤ G A (altParity i) (k + i)) D ρ σ
    (fun i => exact_altCofibre_altConnecting ℤ hg hA _ _)
    (fun i => exact_altConnecting_altFibre ℤ hg hA _ _) (2 * M)
  have h₂ := relLength_kernelChain_eq
    (A := fun i => AltGroup ℤ G (Subtype.val ⁻¹' A : Set (fixedSub G X)) (altParity i) (k + i))
    D' ρ' σ' (fun i => exact_altCofibre_altConnecting ℤ hg hF _ _)
    (fun i => exact_altConnecting_altFibre ℤ hg hF _ _)
    (fun i x => altConnecting_injective_of_trivial ℤ hg hF fixedSub_smul _ _ x) (2 * M)
  have h₃ := relLength_kernelChain_mono (A := fun i => AltGroup ℤ G A (altParity i) (k + i))
    (A' := fun i => AltGroup ℤ G (Subtype.val ⁻¹' A : Set (fixedSub G X)) (altParity i) (k + i))
    D ρ D' ρ' j (fun i x => altMap_connecting ℤ hg hF hA _ _ _ _ _ x)
    (fun x hx => by
      refine (altMap_fibre_false ℤ hF hA _ _ _ k x).trans ?_
      rw [show (altFibre ℤ G hA false k).hom x = 0 from hx, map_zero]) (2 * M)
    (exists_altConnecting_altFixed hG hA' hA hX hg hB (fun r => by
      have := (hbound (M + r) (by omega)).1
      rwa [show k + 2 * (M + r) = k + 2 * M + 2 * r by ring] at this) (fun r => by
      have := (hbound (M + r) (by omega)).2
      rwa [show k + 2 * (M + r) = k + 2 * M + 2 * r by ring] at this) (altParity_two_mul M))
  have h₄ : ∑ i ∈ Finset.range (2 * M + 1),
      altBound p (Subtype.val ⁻¹' A : Set (fixedSub G X)) (altParity i) (k + i) ≤
        ∑ i ∈ Finset.range (2 * M + 1), altBound p A (altParity i) (k + i) := by
    refine (Finset.sum_congr rfl fun i _ =>
      (relLength_altFibre_eq hG hg hF fixedSub_smul _ _).symm).le.trans ?_
    refine h₂.ge.trans (h₃.trans (h₁.trans (Finset.sum_le_sum fun i _ => ?_)))
    exact hB _ _
  calc ∑ i ∈ s, rankENat (ZMod p) (Cech.cohomology PUnit.{1}
        (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i))
      ≤ ∑ i ∈ Finset.range M, rankENat (ZMod p) (Cech.cohomology PUnit.{1}
        (fixedSub G X) (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) :=
        Finset.sum_le_sum_of_subset hM
    _ ≤ ∑ i ∈ Finset.range (2 * M + 1),
        altBound p (Subtype.val ⁻¹' A : Set (fixedSub G X)) (altParity i) (k + i) := by
        rw [← sum_altBound]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _))
    _ ≤ ∑ i ∈ Finset.range (2 * (M + 1)), altBound p A (altParity i) (k + i) :=
        h₄.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    _ = ∑ i ∈ Finset.range (M + 1), f i := sum_altBound p A k (M + 1)
    _ ≤ ∑' i, f i := sum_le_tsum _

include hG hA' hX in
/-- **The rank inequality for actions that are trivial on integral cohomology** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.2.2, p. 376). Let `G` be a group of
prime order `p` that acts on the finitistic space `X`, let `A ⊆ X` be closed and invariant, and let
`G` act trivially on `Ȟ^*(X, A; ℤ)`. Then for each `k`
`∑_{i ≥ 0} rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑_{i ≥ 0} rk Ȟ^{k+2i}(X, A; ℤ_p)`. -/
theorem tsum_rank_fixed_le_of_trivial_int
    (hT : ∀ (g : G) n, smulCohomologyMap intCoeff.{u} n hA g = 𝟙 _) (k : ℕ) :
    ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) ≤
      ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (k + 2 * i)) := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact HasTateBounds.tsum_rank_fixed_le hG hA' hA hX hg
    (relLength_altFibre_le hG hg hA hT) k

end Inequality

end CechBorel

end TopComb
