module

public import TopComb.Cech.FloydPGroup
public import TopComb.CechBorel.DualityRanks
public import TopComb.CechBorel.LensSpaceActions.LensComponents
public import TopComb.CechBorel.LensSpaceActions.ModBockstein
public import TopComb.CechBorel.OddPrimeEvaluation
public import TopComb.CechBorel.ProjectiveGenerator

/-!
# Actions of `ℤ_p` on spaces with the cohomology ring of a lens space

Let `p` be an odd prime and let a group of order `p` act on a finitistic space `X` whose cohomology
ring mod `p` is `ℤ_p[a, b]/(a², b^r, a b^s)`, where `deg a = 1` and `b = β(a)` for the Bockstein
operation `β`.

* `CechBorel.exists_lift_degree_one`: if there is a fixed point, `a` is the restriction of an
  equivariant class.
* `CechBorel.totallyNonhomologous_of_isLensPair`: then the same holds for `b = β(a)`, so `X` is
  totally nonhomologous to zero.
* `CechBorel.exists_lens_fixedPoints`: the fixed point set has at most `p` components, they are
  open, and the component `C` has the cohomology ring `ℤ_p[a, b]/(a², b^{r_C}, a b^{s_C})`,
  `b = β(a)`, with `s_C ≤ r_C`, `∑ r_C = r` and `∑ s_C = s`.
* `CechBorel.nonempty_fixedPoints_of_isLensRing`: for `r = s + 1` there is a fixed point.

This is Exercises VII.8 and VII.9 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 429.
-/

@[expose] public section

noncomputable section

open Module DirectSum TopComb.Cech
open scoped Pointwise

universe u

namespace TopComb.CechBorel

attribute [local instance] fixedAction

section Lift

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **A generator of degree one lifts**: if there is a fixed point, the ring `Ȟ^*(X; ℤ_p)` is
`ℤ_p[a, b]/(a², b^r, a b^s)`, and `G` has order `p`, then `a` is the restriction to the fibre of an
equivariant class. -/
theorem exists_lift_degree_one (hG : Nat.card G = p) {r s : ℕ} {a : CohomologyGroup (ZMod p) X 1}
    {b : CohomologyGroup (ZMod p) X 2} (h : IsLensPair r s a b)
    (hF : (MulAction.fixedPoints G X).Nonempty) :
    ∃ α : BorelGroup p G X 1, (toCech (G := G) (∅ : Set X) (Fp.{u} p) 1).hom α = a := by
  obtain ⟨x, hx⟩ := hF
  by_cases ha0 : a = 0
  · exact ⟨0, (map_zero _).trans ha0.symm⟩
  have hA : ∀ g : G, g • ({x} : Set X) ⊆ {x} := fun g => by
    rw [Set.smul_set_singleton, hx g]
  let ρ : ∀ i, Cech.cohomology PUnit.{1} X {x} (Fp.{u} p) i →ₗ[ZMod p]
      CohomologyGroup (ZMod p) X i := fun i => (Cech.cohomologyMapOfSubset PUnit.{1} .rel
    (Set.empty_subset ({x} : Set X)) (Fp.{u} p) i).hom
  have hri : ∀ i, Function.Injective (ρ i) := Cech.injective_ofSubset_singleton _ x
  have hrs : Function.Surjective (ρ 1) := Cech.surjective_ofSubset_singleton _ x le_rfl
  have hX : Nonempty X := ⟨x⟩
  have h1 : Cech.one PUnit.{1} X (ZMod p) ≠ 0 := one_ne_zero_of_nonempty (k := ZMod p)
  have hle : ∀ i ≤ 1, ∀ z : CohomologyGroup (ZMod p) X i, z ≠ 0 →
      Module.finrank (ZMod p) (CohomologyGroup (ZMod p) X i) = 1 := fun i hi z hz => by
    have := (h.finrank_eq i).1
    have h0 : Module.finrank (ZMod p) (CohomologyGroup (ZMod p) X i) ≠ 0 := fun h0 =>
      hz ((finrank_zero_iff (R := ZMod p)).1 h0 |>.elim _ _)
    interval_cases i
    · have h2 := h.finrank_even 0
      rw [mul_zero] at h2
      rw [h2] at h0 ⊢
      split_ifs at h0 ⊢ with h3
      exacts [rfl, absurd rfl h0]
    · have h2 := h.finrank_odd 0
      rw [mul_zero, zero_add] at h2
      rw [h2] at h0 ⊢
      split_ifs at h0 ⊢ with h3
      exacts [rfl, absurd rfl h0]
  have hlow : ∀ i < 1, Subsingleton (Cech.cohomology PUnit.{1} X {x} (Fp.{u} p) i) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    refine subsingleton_of_forall_eq 0 fun y => hri 0 ?_
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).1 (hle 0 zero_le_one _ h1) (ρ 0 y)
    have h2 := (Cech.exact_closedPair₁ ({x} : Set X) (Fp.{u} p) 0
      isClosed_singleton).apply_apply_eq_zero y
    have h3 : Cech.groupMap (R := ZMod p) (continuous_subtype_val :
        Continuous (Subtype.val : ({x} : Set X) → X)) 0 (ρ 0 y) = 0 := h2
    rw [← hc, map_smul, Cech.groupMap_one] at h3
    have : Nonempty ({x} : Set X) := ⟨⟨x, rfl⟩⟩
    rw [← hc, (smul_eq_zero.1 h3).resolve_right (one_ne_zero_of_nonempty (k := ZMod p)),
      zero_smul, map_zero]
  have hrank' : Module.finrank (ZMod p) (Cech.cohomology PUnit.{1} X {x} (Fp.{u} p) 1) = 1 :=
    (LinearEquiv.ofBijective (ρ 1) ⟨hri 1, hrs⟩).finrank_eq.trans (hle 1 le_rfl a ha0)
  obtain ⟨b, hb⟩ := hrs a
  obtain ⟨β, hβ⟩ := surjective_toCech_of_lowest hG hA 1 hlow hrank' b
  refine ⟨(cohomologyInMap (MonoidHom.id G) continuous_id (fun _ _ => rfl) (A := Set.univ)
    (A' := Set.univ) (Set.subset_univ _) (Set.empty_subset _)
      (CoeffHom.id (trivialCoeff G (Fp.{u} p))) 1).hom β, ?_⟩
  rw [toCech_naturality continuous_id (fun _ _ => rfl) (Set.empty_subset _) 1 β,
    Cech.cohomologyMap_id_eq_ofSubset, hβ]
  exact hb

end Lift

section Span

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {r s : ℕ} {a : CohomologyGroup (ZMod p) X 1} {b : CohomologyGroup (ZMod p) X 2}
  {α : BorelGroup p G X 1} {β : BorelGroup p G X 2}

/-- **The products lift**: if `a` and `b` are the restrictions of `α` and `β`, then the basis
elements `bʲ` and `a bʲ` of `Ȟ^*(X; ℤ_p)` are the restrictions of the products of `α` and `β`. The
products are described by their images under a map `φ` that is multiplicative. -/
theorem exists_lift_lensMonomial (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) 1).hom α = a)
    (hβ : (toCech (G := G) (∅ : Set X) (Fp.{u} p) 2).hom β = b) {R : Type*} [Ring R]
    (φ : ∀ i, BorelGroup p G X i → R) (hφ1 : φ 0 borelOne = 1)
    (hφm : ∀ {i j k : ℕ} (h : i + j = k) x y, φ k (borelCup h x y) = φ i x * φ j y)
    (j : Fin r ⊕ Fin s) : ∃ z : BorelGroup p G X (lensDegree r s j),
      lensMonomial r s a b j = of (CohomologyGroup (ZMod p) X) (lensDegree r s j)
        ((toCech (G := G) (∅ : Set X) (Fp.{u} p) _).hom z) ∧
      φ _ z = Sum.elim (fun j : Fin r => φ 2 β ^ (j : ℕ)) (fun j : Fin s => φ 1 α * φ 2 β ^ (j : ℕ))
        j := by
  have hpow : ∀ j : ℕ, ∃ z : BorelGroup p G X (2 * j), of (CohomologyGroup (ZMod p) X) 2 b ^ j =
      of (CohomologyGroup (ZMod p) X) (2 * j) ((toCech (G := G) (∅ : Set X) (Fp.{u} p) _).hom z) ∧
        φ _ z = φ 2 β ^ j := fun j => by
    induction j with
    | zero => exact ⟨borelOne, by rw [toCech_borelOne, pow_zero]; rfl, by rw [pow_zero, ← hφ1]⟩
    | succ j ih =>
      obtain ⟨z, hz, hz'⟩ := ih
      have e : 2 * j + 2 = 2 * (j + 1) := rfl
      refine ⟨borelCup e z β, ?_, by rw [hφm e, hz', pow_succ]⟩
      rw [pow_succ, hz, of_mul_of_eq e, toCech_borelCup e, hβ]
  rcases j with j | j
  · exact hpow j
  · obtain ⟨z, hz, hz'⟩ := hpow j
    refine ⟨borelCup (add_comm 1 (2 * (j : ℕ))) α z, ?_, ?_⟩
    · refine (congrArg _ hz).trans ((of_mul_of_eq (add_comm 1 (2 * (j : ℕ))) a _).trans ?_)
      refine congrArg _ (Eq.trans ?_ (toCech_borelCup (add_comm 1 (2 * (j : ℕ))) α z).symm)
      rw [hα]
    · exact (hφm (add_comm 1 (2 * (j : ℕ))) α z).trans (congrArg _ hz')

/-- **Total nonhomology**: if `a` and `b` lift, then every class of `Ȟ^*(X; ℤ_p)` lifts. -/
theorem totallyNonhomologous_of_isLensPair (h : IsLensPair r s a b)
    (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) 1).hom α = a)
    (hβ : (toCech (G := G) (∅ : Set X) (Fp.{u} p) 2).hom β = b) :
    TotallyNonhomologous (G := G) p (∅ : Set X) := fun _ x =>
  mem_of_homogeneous_basis h.bijective
    (fun k => LinearMap.range (toCech (G := G) (∅ : Set X) (Fp.{u} p) k).hom) (fun j => by
      obtain ⟨z, hz, -⟩ := exists_lift_lensMonomial (r := r) (s := s) hα hβ
        (fun _ _ => (0 : PUnit.{1})) rfl (fun _ _ _ => rfl) j
      exact ⟨_, ⟨z, rfl⟩, hz⟩) x

variable [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]

/-- **The cohomology of the fixed point set is spanned by products of two elements**: let `p` be
odd, let `Ȟ^*(X; ℤ_p)` be `ℤ_p[a, b]/(a², b^r, a b^s)`, and let `α` and `β` be equivariant classes
with the restrictions `a` and `b`. Then there is an element `B = v + b|F` with `v ∈ Ȟ⁰(F; ℤ_p)`
such that the products `Bʲ` for `j < r` and `(a|F) Bʲ` for `j < s` span `Ȟ^*(F; ℤ_p)`. -/
theorem exists_span_fixedPoints (hG : Nat.card G = p) (hp : p ≠ 2) (hX : Finitistic X)
    (h : IsLensPair r s a b) (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) 1).hom α = a)
    (hβ : (toCech (G := G) (∅ : Set X) (Fp.{u} p) 2).hom β = b) :
    ∃ B : CohomologyRing (ZMod p) (MulAction.fixedPoints G X), (∀ i, B i ≠ 0 → i = 0 ∨ i = 2) ∧
      B 2 = groupMap (R := ZMod p) (continuous_subtype_val :
        Continuous (Subtype.val : MulAction.fixedPoints G X → X)) 2 b ∧
      ∀ z, ∃ (c : Fin r → ZMod p) (c' : Fin s → ZMod p), ∑ j, c j • B ^ (j : ℕ) +
        ∑ j, c' j • (of (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X)) 1
          (groupMap (R := ZMod p) (continuous_subtype_val :
            Continuous (Subtype.val : MulAction.fixedPoints G X → X)) 1 a) * B ^ (j : ℕ)) = z := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  let φ : ∀ k, BorelGroup p G X k →ₗ[ZMod p] CohomologyRing (ZMod p) (MulAction.fixedPoints G X) :=
    fun k => fixedEvenEval W hG X ∘ₗ DirectSum.lof (ZMod p) ℕ (BorelGroup p G X) k
  have hφw : ∀ {k j : ℕ}, j ≤ k → ∀ z, φ k (wAct W k j z) = if Even (k - j) then φ j z else 0 :=
    fun h z => fixedEvenEval_wAct W hG hp h z
  have hφ1 : φ 0 borelOne = 1 := fixedEvenEval_one W hG
  have hφm : ∀ {i j k : ℕ} (h : i + j = k) x y, φ k (borelCup h x y) = φ i x * φ j y :=
    fun h x y => (congrArg _ (borelOf_mul_of_eq h x y).symm).trans (fixedEvenEval_mul W hG hp _ _)
  have hφd : ∀ {k j : ℕ} {z : BorelGroup p G X k}, φ k z j ≠ 0 → j ≤ k ∧ (Even j ↔ Even k) :=
    fun h => fixedEvenEval_apply_ne_zero W hG h
  have hA : φ 1 α = of (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X)) 1
      (groupMap (R := ZMod p) (continuous_subtype_val :
        Continuous (Subtype.val : MulAction.fixedPoints G X → X)) 1 a) := by
    refine DFinsupp.ext fun i => ?_
    by_cases hi : i = 1
    · subst hi
      exact ((fixedEvenEval_apply_self W hG 1 α).trans (by rw [hα])).trans
        (DirectSum.of_eq_same _ _).symm
    · refine Eq.trans ?_ (DirectSum.of_eq_of_ne _ _ _ hi).symm
      by_contra hne
      obtain ⟨h1, h2⟩ := hφd hne
      obtain rfl : i = 0 := by omega
      exact absurd (h2.1 Even.zero) (by decide)
  rw [← hA]
  refine ⟨φ 2 β, fun i hi => ?_, (fixedEvenEval_apply_self W hG 2 β).trans (by rw [hβ]), ?_⟩
  · obtain ⟨h1, h2⟩ := hφd hi
    interval_cases i
    · exact Or.inl rfl
    · exact absurd (h2.2 (by decide)) (by decide)
    · exact Or.inr rfl
  let L : (Fin r ⊕ Fin s → ZMod p) →ₗ[ZMod p] CohomologyRing (ZMod p) (MulAction.fixedPoints G X) :=
    Fintype.linearCombination (ZMod p) (Sum.elim (fun j : Fin r => φ 2 β ^ (j : ℕ))
      fun j : Fin s => φ 1 α * φ 2 β ^ (j : ℕ))
  have hall : ∀ {k : ℕ} (z : BorelGroup p G X k), φ k z ∈ LinearMap.range L := fun {k} z => by
    refine mem_of_lifts W hG (fun g => smul_empty_subset g)
      (fun k => (LinearMap.range L).comap (φ k)) (fun {k j} hjk z hz => ?_) (fun k x => ?_) z
    · refine (congrArg (· ∈ LinearMap.range L) (hφw hjk z)).mpr ?_
      split_ifs
      exacts [hz, zero_mem _]
    · refine mem_of_homogeneous_basis (d := lensDegree r s) h.bijective
        (fun k => ((LinearMap.range L).comap (φ k)).map
          (toCech (G := G) (∅ : Set X) (Fp.{u} p) k).hom) (fun j => ?_) x
      obtain ⟨z, hz, hz'⟩ := exists_lift_lensMonomial (r := r) (s := s) hα hβ (fun i => φ i) hφ1
        hφm j
      exact ⟨_, ⟨z, ⟨Pi.single j 1, by
        rw [Fintype.linearCombination_apply_single, one_smul]
        exact hz'.symm⟩, rfl⟩, hz⟩
  have hN : ∀ i > 2 * (r + s), Subsingleton (CohomologyGroup (ZMod p) X i) := fun i hi =>
    h.subsingleton (Nat.le_add_right r s) (Nat.le_add_left s r) hi.le
  have htop : ∀ y, y ∈ LinearMap.range L := fun y => by
    induction y using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | of i y =>
      obtain ⟨z, hz⟩ := exists_fixedEvenEval_eq W hG hX hN (k := i + 2 * (2 * (r + s) + 1))
        (by omega) (DirectSum.of _ i y) fun j hj => by
          by_cases hij : j = i
          · rw [hij, Nat.even_add, iff_true_right (even_two_mul _)]
          · exact absurd (DirectSum.of_eq_of_ne _ _ _ hij) hj
      exact (congrArg (· ∈ LinearMap.range L) hz).mp (hall z)
  intro z
  obtain ⟨c, rfl⟩ := htop z
  exact ⟨fun j => c (Sum.inl j), fun j => c (Sum.inr j),
    (Fintype.sum_sum_type fun j => c j • Sum.elim (fun j : Fin r => φ 2 β ^ (j : ℕ))
      (fun j : Fin s => φ 1 α * φ 2 β ^ (j : ℕ)) j).symm⟩

end Span

/-- The Euler characteristic of a space with the cohomology ring `k[a, b]/(a², b^r, a b^s)` is
`r - s`. -/
theorem gradedEulerChar_of_isLensPair {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y]
    {r s : ℕ} {a : CohomologyGroup k Y 1} {b : CohomologyGroup k Y 2} (h : IsLensPair r s a b) :
    gradedEulerChar k (fun j => CohomologyGroup k Y j) = r - s := by
  have ht : ∀ (f : ℕ → ℤ) (M : ℕ), ∑ i ∈ Finset.range (2 * M), f i =
      ∑ i ∈ Finset.range M, f (2 * i) + ∑ i ∈ Finset.range M, f (2 * i + 1) := fun f M => by
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  rw [gradedEulerChar_eq_sum (2 * (r + s)) fun i hi =>
    h.subsingleton (Nat.le_add_right r s) (Nat.le_add_left s r) hi, ht]
  have h1 := h.sum_finrank_even (Nat.le_add_right r s)
  have h2 := h.sum_finrank_odd (Nat.le_add_left s r)
  simp only [(even_two_mul _).neg_one_pow, (odd_two_mul_add_one _).neg_one_pow, one_mul, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Nat.cast_sum, h1, h2]

section Main

variable (p : ℕ) [Fact p.Prime]

/-- **The cohomology ring `ℤ_p[a, b]/(a², b^r, a b^s)` with `b = β(a)`**: there is a class
`a ∈ Ȟ¹(X; ℤ_p)` that together with its Bockstein class `b = β(a) ∈ Ȟ²(X; ℤ_p)` presents the ring
`Ȟ^*(X; ℤ_p)` in this form. -/
def IsLensRing (X : Type u) [TopologicalSpace X] (r s : ℕ) : Prop :=
  ∃ a : CohomologyGroup (ZMod p) X 1, IsLensPair r s a (modBockstein p ∅ 1 a)

variable {p} {G X : Type} [Group G] [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {r s : ℕ}

/-- **Fixed point sets on spaces with the cohomology ring of a lens space** (Bredon, *Introduction
to Compact Transformation Groups*, Exercises VII.8 and VII.9, p. 429): let `p` be an odd prime and
let a group of order `p` act on a finitistic space `X` with the cohomology ring
`ℤ_p[a, b]/(a², b^r, a b^s)`, `deg a = 1`, `b = β(a)`. If the fixed point set `F` is not empty, then
it has at most `p` components, they are open, and each component `C` has the cohomology ring
`ℤ_p[a, b]/(a², b^{r_C}, a b^{s_C})`, `deg a = 1`, `b = β(a)`, with `1 ≤ r_C`, `s_C ≤ r_C`,
`∑ r_C = r` and `∑ s_C = s`. -/
theorem exists_lens_fixedPoints (hG : Nat.card G = p) (hp : p ≠ 2) (hX : Finitistic X)
    (h : IsLensRing p X r s) (hF : (MulAction.fixedPoints G X).Nonempty) :
    Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ p ∧
      (∀ C : ConnectedComponents (MulAction.fixedPoints G X), IsClopen (componentSet C)) ∧
      ∃ r' s' : ConnectedComponents (MulAction.fixedPoints G X) → ℕ,
        (∀ C, 1 ≤ r' C ∧ s' C ≤ r' C ∧ IsLensRing p (componentSet C) (r' C) (s' C)) ∧
          ∑ᶠ C, r' C = r ∧ ∑ᶠ C, s' C = s := by
  have := finite_of_card hG
  obtain ⟨a, h⟩ := h
  obtain ⟨α, hα⟩ := exists_lift_degree_one hG h hF
  obtain ⟨β, hβ⟩ := exists_toCech_eq_modBockstein α
  rw [hα] at hβ
  obtain ⟨B, hB, hB2, hspan⟩ := exists_span_fixedPoints hG hp hX h hα hβ
  -- the total rank
  have hN : ∀ i > 2 * (r + s), Subsingleton (CohomologyGroup (ZMod p) X i) := fun i hi =>
    h.subsingleton (Nat.le_add_right r s) (Nat.le_add_left s r) hi.le
  have hfX : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) X i) := fun i =>
    (h.finrank_eq i).1
  have hfF : ∀ i, FiniteDimensional (ZMod p)
      (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i) :=
    (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  have hd : finrank (ZMod p) (CohomologyRing (ZMod p) (MulAction.fixedPoints G X)) = r + s := by
    rw [finrank_eq_sum_of_bounded (N := 2 * (r + s) + 1) fun i hi =>
      subsingleton_fixedPoints hG hX hN hi]
    refine ((sum_finrank_fixed_eq_iff p hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX _
      hN).2 (totallyNonhomologous_of_isLensPair h hα hβ)).trans ?_
    have h1 := finrank_eq_sum_of_bounded (k := ZMod p) (V := CohomologyGroup (ZMod p) X)
      (N := 2 * (r + s) + 1) fun i hi => hN i hi
    refine h1.symm.trans ?_
    rw [← (LinearEquiv.ofBijective (Fintype.linearCombination (ZMod p) (lensMonomial r s a _))
      h.bijective).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
  have hι : Continuous (Subtype.val : MulAction.fixedPoints G X → X) := continuous_subtype_val
  obtain ⟨h1, h2, h3, r', s', h4, h5⟩ := exists_lens_components
    (x := groupMap (R := ZMod p) hι 1 a) (B := B)
    (by rw [← cohomologyRingMap_of, ← map_mul, h.sq_eq_zero, map_zero]) hB
    (by
      rw [hB2, ← cohomologyRingMap_of]
      exact IsNilpotent.map ⟨r, h.pow_eq_zero⟩ _) hspan hd
  refine ⟨h1, h2.trans_eq (Nat.card_zmod p), h3, r', s', fun C => ⟨(h4 C).1, (h4 C).2.1, ?_⟩, h5⟩
  refine ⟨groupMap (R := ZMod p) continuous_subtype_val 1 (groupMap (R := ZMod p) hι 1 a), ?_⟩
  have e : modBockstein p ∅ 1 (groupMap (R := ZMod p) (continuous_subtype_val :
      Continuous (Subtype.val : componentSet C → _)) 1 (groupMap (R := ZMod p) hι 1 a)) =
        groupMap (R := ZMod p) continuous_subtype_val 2 (B 2) := by
    rw [hB2]
    exact (modBockstein_cohomologyMap p _ _ 1 _).trans
      (congrArg _ (modBockstein_cohomologyMap p hι (Set.empty_subset _) 1 a))
  rw [e]
  exact (h4 C).2.2

/-- **A fixed point exists if `r = s + 1`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise VII.9, p. 429), since then the Euler characteristic of `X` is one. -/
theorem nonempty_fixedPoints_of_isLensRing (hG : Nat.card G = p) (hX : Finitistic X)
    (h : IsLensRing p X (s + 1) s) : (MulAction.fixedPoints G X).Nonempty := by
  have := finite_of_card hG
  obtain ⟨a, h⟩ := h
  have hfin : ∑' j, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X ∅ (Fp.{0} p) j) < ⊤ := by
    have hN : ∀ i ∉ Finset.range (2 * (s + 1 + s)),
        rankENat (ZMod p) (Cech.cohomology PUnit.{1} X ∅ (Fp.{0} p) i) = 0 := fun i hi => by
      have := h.subsingleton (Nat.le_add_right (s + 1) s) (Nat.le_add_left s (s + 1))
        (not_lt.1 fun h' => hi (Finset.mem_range.2 h'))
      exact rankENat_eq_zero
    rw [tsum_eq_sum hN]
    refine WithTop.sum_lt_top.2 fun i _ => ?_
    have := (h.finrank_eq i).1
    exact (rankENat_eq_finrank (M := CohomologyGroup (ZMod p) X i)).trans_lt (ENat.natCast_lt_top _)
  have h1 := (floyd_pGroup (IsPGroup.of_card (n := 1) (by rw [hG, pow_one])) (Fp.{0} p) hX
    isClosed_empty (smul_empty_subset (G := G)) hfin).2
  have h2 := gradedEulerChar_of_isLensPair h
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at h2
  exact Set.nonempty_coe_sort.1 (nonempty_of_modEq_one (h2 ▸ h1))

end Main

end TopComb.CechBorel
