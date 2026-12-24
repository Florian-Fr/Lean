module

public import TopComb.Algebra.ExteriorDecomposables
public import TopComb.Algebra.BorelProjectiveIntegral
public import TopComb.EulerCharacteristic.Basic

/-!
# Integral exterior algebras from exterior algebras modulo all primes

Let `A = ⨁ᵢ Vᵢ` be a graded ring, finitely generated as an abelian group, and let
`TopComb.IsGradedReduction p V W P` say that the graded algebra `⨁ᵢ Wᵢ` over `ℤ_p` is the reduction
`A/pA`, by the ring map `P`.

* `TopComb.exists_finrank_indecomposable_add`: if `A/pA` is an exterior algebra on homogeneous
  classes of positive degree, the indecomposable quotient of `Vₙ`, `n > 0`, has rank at most the
  number of the generators of degree `n`, with equality if and only if it has no `p`-torsion;
* `TopComb.indecomposable_free_of_forall_prime`: if `A/pA` is an exterior algebra on `k`
  homogeneous generators of positive degree for every prime `p`, the indecomposable quotients of
  the groups `Vₙ` are free abelian groups, of total rank `k`;
* `TopComb.bijective_exteriorMap_reduction`: elements whose classes generate the indecomposable
  quotients reduce to exterior generators modulo every prime;
* `TopComb.bijective_exteriorMap_int`: exterior generators modulo all primes are exterior
  generators over `ℤ`.

This is the last step of the proof of Theorem VII.10.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 424.
-/

@[expose] public section

noncomputable section

open DirectSum Finset Module

namespace TopComb

/- The groups are modules over `ℤ` through the given structures only. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid

/-- **Reduction modulo `p` of a graded ring**: the ring map `P : ⨁ Vᵢ → ⨁ Wᵢ` is given in degree
`n` by a surjective homomorphism `Vₙ → Wₙ` with kernel `p Vₙ`. -/
structure IsGradedReduction (p : ℕ) (V W : ℕ → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, AddCommGroup (W i)] [GRing V] [GRing W] (P : (⨁ i, V i) →+* ⨁ i, W i)
    (ρ : ∀ n, V n →+ W n) : Prop where
  /-- The map `P` is given by the maps `ρ`. -/
  map_of : ∀ n x, P (DirectSum.of V n x) = DirectSum.of W n (ρ n x)
  /-- The maps are onto. -/
  surjective : ∀ n, Function.Surjective (ρ n)
  /-- The kernel consists of the multiples of `p`. -/
  eq_zero_iff : ∀ n x, ρ n x = 0 ↔ ∃ y, p • y = x

section Reduction

variable {p : ℕ} {V W : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (W i)] [GRing V]
  [GRing W] {P : (⨁ i, V i) →+* ⨁ i, W i} {ρ : ∀ n, V n →+ W n} (hP : IsGradedReduction p V W P ρ)

include hP

/-- The components of the reduction. -/
theorem IsGradedReduction.apply (z : ⨁ i, V i) (n : ℕ) : P z n = ρ n (z n) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
  | of m a =>
    rw [hP.map_of]
    by_cases h : n = m
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]

/-- The reduction is onto. -/
theorem IsGradedReduction.surjective_ringHom : Function.Surjective P := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n a =>
    obtain ⟨b, rfl⟩ := hP.surjective n a
    exact ⟨_, hP.map_of n b⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

/-- The kernel of the reduction consists of the multiples of `p`. -/
theorem IsGradedReduction.exists_nsmul_eq {z : ⨁ i, V i} (hz : P z = 0) : ∃ y, p • y = z := by
  classical
  choose y hy using fun n => (hP.eq_zero_iff n (z n)).1 (by
    rw [← hP.apply, hz, DirectSum.zero_apply])
  refine ⟨∑ n ∈ z.support, DirectSum.of V n (y n), ?_⟩
  conv_rhs => rw [← DirectSum.sum_support_of z]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [← map_nsmul, hy]

omit hP in
/-- The reduction of integral multiples. -/
theorem map_smul_int_of_ringHom (P : (⨁ i, V i) →+* ⨁ i, W i) [∀ i, Module ℤ (V i)]
    [∀ i, Module (ZMod p) (W i)] (r : ℤ) (x : ⨁ i, V i) : P (r • x) = ((r : ℤ) : ZMod p) • P x := by
  have h := map_intCast_smul P ℤ (ZMod p) r x
  rwa [Int.cast_id] at h

end Reduction

section Indecomposable

variable (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ (V i)] [GRing V]

/-- The decomposable elements of degree `n`. -/
def decomposablesIn (n : ℕ) : Submodule ℤ (V n) :=
  (decomposables ℤ V).comap (DirectSum.lof ℤ ℕ V n)

/-- **The indecomposable quotient** of degree `n`. -/
abbrev Indecomposables (n : ℕ) : Type _ := V n ⧸ decomposablesIn V n

variable {V} {p : ℕ} [Fact p.Prime] {W : ℕ → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module (ZMod p) (W i)] [GRing W] {P : (⨁ i, V i) →+* ⨁ i, W i}
  {ρ : ∀ n, V n →+ W n} (hP : IsGradedReduction p V W P ρ)

theorem mem_decomposablesIn {n : ℕ} {x : V n} :
    x ∈ decomposablesIn V n ↔ DirectSum.of V n x ∈ decomposables ℤ V := Iff.rfl

include hP

/-- Reduction maps decomposable elements to decomposable elements. -/
theorem IsGradedReduction.map_mem {z : ⨁ i, V i} (hz : z ∈ decomposables ℤ V) :
    P z ∈ decomposables (ZMod p) W := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul_int_of_ringHom (p := p)]
    exact Submodule.smul_mem _ _ hx
  | mem z h =>
    obtain ⟨i, j, a, b, hi, hj, rfl⟩ := h
    rw [map_mul, hP.map_of, hP.map_of]
    exact mul_mem_decomposables hi hj _ _

/-- Decomposable elements lift to decomposable elements. -/
theorem IsGradedReduction.exists_lift {w : ⨁ i, W i} (hw : w ∈ decomposables (ZMod p) W) :
    ∃ z ∈ decomposables ℤ V, P z = w := by
  induction hw using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨_, Submodule.add_mem _ hx' hy', map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective r
    exact ⟨_, Submodule.smul_mem _ m hx', map_smul_int_of_ringHom P m x'⟩
  | mem z h =>
    obtain ⟨i, j, a, b, hi, hj, rfl⟩ := h
    obtain ⟨a, rfl⟩ := hP.surjective i a
    obtain ⟨b, rfl⟩ := hP.surjective j b
    exact ⟨_, mul_mem_decomposables hi hj a b, by rw [map_mul, hP.map_of, hP.map_of]⟩

/-- An element of degree `n` has a decomposable reduction if and only if it is decomposable up to a
multiple of `p`. -/
theorem IsGradedReduction.mem_iff {n : ℕ} (x : V n) :
    DirectSum.of W n (ρ n x) ∈ decomposables (ZMod p) W ↔
      ∃ y : V n, x - p • y ∈ decomposablesIn V n := by
  constructor
  · intro h
    obtain ⟨z, hz, hzw⟩ := hP.exists_lift h
    have h1 : ρ n (x - z n) = 0 := by
      rw [map_sub, ← hP.apply, hzw, DirectSum.of_eq_same, sub_self]
    obtain ⟨y, hy⟩ := (hP.eq_zero_iff n _).1 h1
    refine ⟨y, ?_⟩
    rw [hy, sub_sub_cancel]
    exact degreePart_mem_decomposables n hz
  · rintro ⟨y, hy⟩
    have h1 := hP.map_mem hy
    have h2 : ρ n (p • y) = 0 := (hP.eq_zero_iff n _).2 ⟨y, rfl⟩
    rw [DirectSum.lof_eq_of, hP.map_of, map_sub, h2, sub_zero] at h1
    exact h1

variable {k : ℕ} {r : Fin k → ℕ} {a : ∀ i, W (r i)}
  [GAlgebra (ZMod p) W] (hf : IsAnticommuting fun i => DirectSum.of W (r i) (a i))

/-- **The rank of the indecomposable quotient**: let `A/pA` be an exterior algebra on homogeneous
generators of positive degree. The number of the generators of degree `n > 0` is the sum of the
rank of the indecomposable quotient of degree `n` and a number `t`, which is zero if and only if
this quotient has no `p`-torsion. -/
theorem exists_finrank_indecomposable_add [∀ n, Module.Finite ℤ (V n)]
    (hb : Function.Bijective (exteriorMap (ZMod p) hf)) {N : ℕ}
    (hN : ∀ n ≥ N, Subsingleton (W n)) (hr : ∀ i, 0 < r i) {n : ℕ} (hn : 0 < n) :
    ∃ t, Fintype.card {i // r i = n} = finrank ℤ (Indecomposables V n) + t ∧
      (t = 0 ↔ ∀ x : Indecomposables V n, p • x = 0 → x = 0) := by
  obtain ⟨l, hl, hl'⟩ := exists_indecomposable_coordinates hf hb hN hr hn
  obtain ⟨t, ht⟩ := exists_card_ker_nsmul_eq_pow (Indecomposables V n) p
  have hp := (Fact.out : p.Prime)
  have h1 := index_range_nsmul_eq_pow_finrank_mul (Indecomposables V n) p hp.ne_zero
  -- the map of the indecomposable quotient to the coordinates
  let g : Indecomposables V n →+ ({i // r i = n} → ZMod p) :=
    QuotientAddGroup.lift (decomposablesIn V n).toAddSubgroup
      (l.toAddMonoidHom.comp (ρ n)) fun x hx => (hl' _).2 ((hP.mem_iff x).2
        ⟨0, by rw [smul_zero, sub_zero]; exact hx⟩)
  have hg : ∀ x : V n, g (Submodule.Quotient.mk x) = l (ρ n x) := fun _ => rfl
  have hgs : Function.Surjective g := fun c => by
    obtain ⟨w, rfl⟩ := hl c
    obtain ⟨x, rfl⟩ := hP.surjective n w
    exact ⟨_, hg x⟩
  have hgk : g.ker = (nsmulAddMonoidHom (α := Indecomposables V n) p).range := by
    ext x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [AddMonoidHom.mem_ker, hg, hl', hP.mem_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      refine ((Submodule.Quotient.eq _).2 ?_).symm
      exact hy
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨y, (Submodule.Quotient.eq _).1 hy.symm⟩
  have h2 : p ^ Fintype.card {i // r i = n} = p ^ (finrank ℤ (Indecomposables V n) + t) := by
    rw [pow_add, ← ht, ← h1, ← hgk, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hgs]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨t, Nat.pow_right_injective hp.two_le h2, ?_⟩
  have h3 : t = 0 ↔ Nat.card (nsmulAddMonoidHom (α := Indecomposables V n) p).ker = 1 := by
    rw [ht]
    exact ⟨fun h => by rw [h, pow_zero], fun h =>
      Nat.pow_right_injective hp.two_le (h.trans (pow_zero p).symm)⟩
  rw [h3, AddSubgroup.card_eq_one, AddSubgroup.eq_bot_iff_forall]
  rfl

end Indecomposable

section Free

/-- **No torsion from the ranks for all primes**: let `Q₁, …, Q_N` be finitely generated abelian
groups, and for every prime `p` let `c p n = rk Qₙ + t`, where `t = 0` if and only if `Qₙ` has no
`p`-torsion. If `∑ₙ c p n` is the same number for all primes, then no `Qₙ` has torsion and
`c p n = rk Qₙ`. -/
theorem eq_finrank_of_forall_prime (Q : ℕ → Type*) [∀ n, AddCommGroup (Q n)]
    [∀ n, Module ℤ (Q n)] [∀ n, Module.Finite ℤ (Q n)] {k N : ℕ} (c : Nat.Primes → ℕ → ℕ)
    (h : ∀ p : Nat.Primes, ∀ n > 0, ∃ t, c p n = finrank ℤ (Q n) + t ∧
      (t = 0 ↔ ∀ x : Q n, (p : ℕ) • x = 0 → x = 0))
    (hs : ∀ p : Nat.Primes, ∑ n ∈ Ioc 0 N, c p n = k) (p : Nat.Primes) {n : ℕ}
    (hn : n ∈ Ioc 0 N) : c p n = finrank ℤ (Q n) ∧ ∀ x : Q n, (p : ℕ) • x = 0 → x = 0 := by
  choose B hB using fun n => exists_forall_prime_torsion (Q n)
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes ((Ioc 0 N).sup B + 1)
  have h1 : ∑ n ∈ Ioc 0 N, finrank ℤ (Q n) = k := by
    rw [← hs ⟨q, hq⟩]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨t, ht, ht'⟩ := h ⟨q, hq⟩ m (Finset.mem_Ioc.1 hm).1
    have h2 := Finset.le_sup (f := B) hm
    rw [ht, ht'.2 (hB m q hq (by omega)), add_zero]
  have hle : ∀ m ∈ Ioc 0 N, finrank ℤ (Q m) ≤ c p m := fun m hm => by
    obtain ⟨t, ht, -⟩ := h p m (Finset.mem_Ioc.1 hm).1
    omega
  have h2 := (Finset.sum_eq_sum_iff_of_le hle).1 (h1.trans (hs p).symm) n hn
  obtain ⟨t, ht, ht'⟩ := h p n (Finset.mem_Ioc.1 hn).1
  exact ⟨h2.symm, ht'.1 (by omega)⟩

/-- A finitely generated abelian group without `p`-torsion for all primes `p` is free. -/
theorem free_of_forall_prime (M : Type*) [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M]
    (h : ∀ p : ℕ, p.Prime → ∀ x : M, p • x = 0 → x = 0) : Module.Free ℤ M := by
  have h2 : ∀ n : ℕ, n ≠ 0 → ∀ x : M, n • x = 0 → x = 0 := by
    intro n
    induction n using induction_on_primes with
    | zero => exact fun h => absurd rfl h
    | one => exact fun _ x hx => by rwa [one_smul] at hx
    | prime_mul p a hp ih =>
      intro hpa x hx
      rw [mul_smul] at hx
      exact ih (right_ne_zero_of_mul hpa) x (h p hp _ hx)
  have h3 : Module.IsTorsionFree ℤ M := by
    refine .of_smul_eq_zero fun r x hrx => or_iff_not_imp_left.2 fun hr => ?_
    refine h2 r.natAbs (Int.natAbs_ne_zero.2 hr) x ?_
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    rcases Int.natAbs_eq r with h3 | h3
    · rwa [← h3]
    · rw [h3, neg_smul, neg_eq_zero] at hrx
      exact hrx
  infer_instance

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ (V i)] [GRing V]

/-- **Generators from a basis of the indecomposable quotients**: let the indecomposable quotients
of positive degree be free, and let `r₁, …, r_k` be a list of positive numbers in which each
`n > 0` occurs as often as the rank of the quotient of degree `n`. Then there are elements
`uᵢ ∈ V_{rᵢ}` such that every element of positive degree is a linear combination of the `uᵢ`
modulo decomposable elements. -/
theorem exists_generators_of_free {k : ℕ} (r : Fin k → ℕ) [∀ n, Module.Finite ℤ (V n)]
    (hfree : ∀ n > 0, Module.Free ℤ (Indecomposables V n))
    (hr : ∀ i, 0 < r i)
    (hc : ∀ n > 0, Fintype.card {i // r i = n} = finrank ℤ (Indecomposables V n)) :
    ∃ u : ∀ i, V (r i), ∀ n > 0, ∀ x : V n, ∃ c : Fin k → ℤ,
      DirectSum.of V n x - ∑ i, c i • DirectSum.of V (r i) (u i) ∈ decomposables ℤ V := by
  have hb : ∀ n > 0, Nonempty (Basis {i // r i = n} ℤ (Indecomposables V n)) := fun n hn =>
    have := hfree n hn
    ⟨(finBasis ℤ (Indecomposables V n)).reindex (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, hc n hn]))⟩
  have hb' : ∀ n > 0, ∃ (β : Basis {i // r i = n} ℤ (Indecomposables V n))
      (e : {i // r i = n} → V n), ∀ j, Submodule.Quotient.mk (e j) = β j := fun n hn => by
    obtain ⟨β⟩ := hb n hn
    choose e he using fun j => Submodule.Quotient.mk_surjective (decomposablesIn V n) (β j)
    exact ⟨β, e, he⟩
  choose β e he using hb'
  refine ⟨fun i => e (r i) (hr i) ⟨i, rfl⟩, fun n hn x => ?_⟩
  let q : Indecomposables V n := Submodule.Quotient.mk x
  have hu : ∀ j : {i // r i = n}, DirectSum.of V (r j) (e (r j) (hr j) ⟨j, rfl⟩) =
      DirectSum.of V n (e n hn j) := by
    rintro ⟨i, rfl⟩
    rfl
  refine ⟨fun i => if h : r i = n then (β n hn).repr q ⟨i, h⟩ else 0, ?_⟩
  have h1 : ∑ i, (if h : r i = n then (β n hn).repr q ⟨i, h⟩ else 0) •
      DirectSum.of V (r i) (e (r i) (hr i) ⟨i, rfl⟩) =
        DirectSum.of V n (∑ j, (β n hn).repr q j • e n hn j) := by
    rw [← Finset.sum_filter_of_ne (p := fun i => r i = n) fun i _ hi => by
      by_contra h
      rw [dite_eq_right h] at hi
      exact hi (Module.zero_smul _),
      Finset.sum_subtype (p := fun i => r i = n) _ (fun i => by simp), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.2, hu j]
    exact (map_smul (DirectSum.lof ℤ ℕ V n) _ _).symm
  rw [h1, ← map_sub]
  refine mem_decomposablesIn.1 ((Submodule.Quotient.mk_eq_zero _).1 ?_)
  rw [Submodule.Quotient.mk_sub, sub_eq_zero]
  refine ((β n hn).sum_repr q).symm.trans ?_
  rw [← Submodule.mkQ_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Submodule.mkQ_apply, he]

end Free

section Exterior

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ (V i)] [GRing V]
  [GAlgebra ℤ V] {p : ℕ} [Fact p.Prime] {W : ℕ → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module (ZMod p) (W i)] [GRing W] [GAlgebra (ZMod p) W] {P : (⨁ i, V i) →+* ⨁ i, W i}
  {ρ : ∀ n, V n →+ W n} (hP : IsGradedReduction p V W P ρ) {k : ℕ}

omit [∀ i, Module ℤ (V i)] [GAlgebra ℤ V] [Fact p.Prime] [∀ i, Module (ZMod p) (W i)]
  [GAlgebra (ZMod p) W] in
include hP in
/-- Reductions of anticommuting elements of square zero have these properties. -/
theorem IsGradedReduction.isAnticommuting {r : Fin k → ℕ} {u : ∀ i, V (r i)}
    (hu : IsAnticommuting fun i => DirectSum.of V (r i) (u i)) :
    IsAnticommuting fun i => DirectSum.of W (r i) (ρ (r i) (u i)) where
  sq i := by rw [← hP.map_of, ← map_mul, hu.sq, map_zero]
  anti i j := by rw [← hP.map_of, ← hP.map_of, ← map_mul, ← map_mul, ← map_neg, hu.anti]

omit [GAlgebra ℤ V] in
include hP in
/-- **Generators modulo decomposable elements reduce to exterior generators**: let `A/pA` be an
exterior algebra on `k` homogeneous generators of positive degree, and let `u₁, …, u_k` be
homogeneous elements of `A` such that every element of positive degree is a linear combination of
them modulo decomposable elements. Then the reductions of the `uᵢ` are exterior generators
of `A/pA`. -/
theorem bijective_exteriorMap_reduction {r r' : Fin k → ℕ} {a : ∀ i, W (r' i)}
    (ha : IsAnticommuting fun i => DirectSum.of W (r' i) (a i))
    (hb : Function.Bijective (exteriorMap (ZMod p) ha)) (hr' : ∀ i, 0 < r' i) {u : ∀ i, V (r i)}
    (hu : ∀ n > 0, ∀ x : V n, ∃ c : Fin k → ℤ,
      DirectSum.of V n x - ∑ i, c i • DirectSum.of V (r i) (u i) ∈ decomposables ℤ V)
    (h : IsAnticommuting fun i => DirectSum.of W (r i) (ρ (r i) (u i))) :
    Function.Bijective (exteriorMap (ZMod p) h) := by
  let E := LinearEquiv.ofBijective (exteriorMap (ZMod p) ha).toLinearMap hb
  have : FiniteDimensional (ZMod p) (ExteriorAlgebra (ZMod p) (Fin k → ZMod p)) :=
    .of_basis (extBasis (ZMod p) k)
  have : FiniteDimensional (ZMod p) (⨁ i, W i) := Module.Finite.equiv E
  refine bijective_exteriorMap_of_surjective h ?_ (surjective_exteriorMap_of_decomposables h
    (exists_algebraMap_eq_of_surjective ha hr' hb.2) fun n hn w => ?_)
  · rw [← E.finrank_eq, finrank_exteriorAlgebra]
  · obtain ⟨x, rfl⟩ := hP.surjective n w
    obtain ⟨c, hc⟩ := hu n hn x
    refine ⟨fun i => ((c i : ℤ) : ZMod p), ?_⟩
    have h1 := hP.map_mem hc
    rw [map_sub, map_sum, hP.map_of] at h1
    refine (congrArg (· ∈ decomposables (ZMod p) W) (congrArg _ (Finset.sum_congr rfl
      fun i _ => ?_))).mp h1
    rw [map_smul_int_of_ringHom (p := p), hP.map_of]

variable {f : Fin k → ⨁ i, V i} (hf : IsAnticommuting f) (hf' : IsAnticommuting fun i => P (f i))

/-- The reduction of a monomial. -/
theorem reduction_exteriorMap_extBasis (s : Finset (Fin k)) :
    P (exteriorMap ℤ hf (extBasis ℤ k s)) =
      exteriorMap (ZMod p) hf' (extBasis (ZMod p) k s) := by
  rw [exteriorMap_extBasis, exteriorMap_extBasis, map_list_prod, List.map_ofFn]
  rfl

/-- The reduction of a linear combination of monomials. -/
theorem reduction_sum_exteriorMap (c : Finset (Fin k) → ℤ) :
    P (∑ s, c s • exteriorMap ℤ hf (extBasis ℤ k s)) =
      exteriorMap (ZMod p) hf' (∑ s, ((c s : ℤ) : ZMod p) • extBasis (ZMod p) k s) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul_int_of_ringHom (p := p), reduction_exteriorMap_extBasis (p := p) hf hf', map_smul]

/-- A homomorphism from the exterior algebra is bijective if and only if the images of the ordered
monomials are a basis. -/
theorem bijective_exteriorMap_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {k : ℕ}
    {f : Fin k → A} (hf : IsAnticommuting f) : Function.Bijective (exteriorMap R hf) ↔
      Function.Bijective fun c : Finset (Fin k) → R =>
        ∑ s, c s • exteriorMap R hf (extBasis R k s) := by
  have h : (fun c : Finset (Fin k) → R => ∑ s, c s • exteriorMap R hf (extBasis R k s)) =
      exteriorMap R hf ∘ (extBasis R k).equivFun.symm := by
    funext c
    rw [Function.comp_apply, Basis.equivFun_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm
  rw [h]
  exact ((extBasis R k).equivFun.symm.bijective.of_comp_iff _).symm

include hP in
/-- **Exterior generators over `ℤ` reduce to exterior generators modulo `p`.** -/
theorem bijective_exteriorMap_reduce (hb : Function.Bijective (exteriorMap ℤ hf)) :
    Function.Bijective (exteriorMap (ZMod p) hf') := by
  have hb' := (bijective_exteriorMap_iff hf).1 hb
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · refine (injective_iff_map_eq_zero (exteriorMap (ZMod p) hf')).2 fun x hx => ?_
    choose d hd using fun s => ZMod.intCast_surjective ((extBasis (ZMod p) k).repr x s)
    have h1 : ∑ s, ((d s : ℤ) : ZMod p) • extBasis (ZMod p) k s = x := by
      rw [Finset.sum_congr rfl fun s _ => by rw [hd s]]
      exact (extBasis (ZMod p) k).sum_repr x
    obtain ⟨y, hy⟩ := hP.exists_nsmul_eq ((reduction_sum_exteriorMap (p := p) hf hf' d).trans
      (by rw [h1, hx]))
    obtain ⟨e, rfl⟩ := hb'.2 y
    have h2 : (fun s => (p : ℤ) * e s) = d := hb'.1 (by
      refine Eq.trans ?_ hy
      change ∑ s, ((p : ℤ) * e s) • _ = p • ∑ s, e s • _
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ =>
        (mul_smul (β := ⨁ i, V i) (p : ℤ) (e s) _).trans (Nat.cast_smul_eq_nsmul ℤ p _))
    rw [← h1]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← h2]
    simp
  · intro y
    obtain ⟨x, rfl⟩ := hP.surjective_ringHom y
    obtain ⟨c, rfl⟩ := hb'.2 x
    exact ⟨_, (reduction_sum_exteriorMap (p := p) hf hf' c).symm⟩

include hP in
/-- The two conditions of `TopComb.bijective_of_forall_prime` for exterior generators mod `p`. -/
theorem exterior_reduction_conditions (hb : Function.Bijective (exteriorMap (ZMod p) hf')) :
    (∀ c : Finset (Fin k) → ℤ, (∃ y, (p : ℤ) • y = ∑ s, c s • exteriorMap ℤ hf (extBasis ℤ k s)) →
      ∀ s, (p : ℤ) ∣ c s) ∧ ∀ x : ⨁ i, V i, ∃ (c : Finset (Fin k) → ℤ) (y : ⨁ i, V i),
        x = ∑ s, c s • exteriorMap ℤ hf (extBasis ℤ k s) + (p : ℤ) • y := by
  constructor
  · rintro c ⟨y, hy⟩ s
    have h1 := congrArg P hy
    rw [map_smul_int_of_ringHom (p := p), Int.cast_natCast, ZMod.natCast_self, zero_smul,
      reduction_sum_exteriorMap (p := p) hf hf'] at h1
    have h2 := hb.1 (h1.symm.trans (map_zero _).symm)
    have h3 := congrFun (congrArg (extBasis (ZMod p) k).equivFun h2) s
    rw [Basis.equivFun_apply, ← Basis.equivFun_symm_apply] at h3
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Eq.trans ?_ (h3.trans (by simp)))
    exact (congrFun ((extBasis (ZMod p) k).equivFun.apply_symm_apply
      fun s => ((c s : ℤ) : ZMod p)) s).symm
  · intro x
    obtain ⟨z, hz⟩ := hb.2 (P x)
    choose d hd using fun s => ZMod.intCast_surjective ((extBasis (ZMod p) k).repr z s)
    have h1 : ∑ s, ((d s : ℤ) : ZMod p) • extBasis (ZMod p) k s = z := by
      rw [Finset.sum_congr rfl fun s _ => by rw [hd s]]
      exact (extBasis (ZMod p) k).sum_repr z
    obtain ⟨y, hy⟩ := hP.exists_nsmul_eq (z := x - ∑ s, d s • exteriorMap ℤ hf (extBasis ℤ k s))
      (by rw [map_sub, reduction_sum_exteriorMap (p := p) hf hf', h1, hz, sub_self])
    exact ⟨d, y, by rw [Nat.cast_smul_eq_nsmul, hy, add_sub_cancel]⟩

omit [Fact p.Prime] in
/-- **Exterior generators from exterior generators modulo all primes**: let `A` be finitely
generated as an abelian group. If the conditions of `TopComb.exterior_reduction_conditions` hold for
all primes, then `Λ(ℤᵏ) → A` is bijective. -/
theorem bijective_exteriorMap_int [Module.Finite ℤ (⨁ i, V i)]
    (h : ∀ p : ℕ, p.Prime → (∀ c : Finset (Fin k) → ℤ,
      (∃ y, (p : ℤ) • y = ∑ s, c s • exteriorMap ℤ hf (extBasis ℤ k s)) → ∀ s, (p : ℤ) ∣ c s) ∧
        ∀ x : ⨁ i, V i, ∃ (c : Finset (Fin k) → ℤ) (y : ⨁ i, V i),
          x = ∑ s, c s • exteriorMap ℤ hf (extBasis ℤ k s) + (p : ℤ) • y) :
    Function.Bijective (exteriorMap ℤ hf) := by
  rw [bijective_exteriorMap_iff]
  let e := Fintype.equivFin (Finset (Fin k))
  let v : Fin (Fintype.card (Finset (Fin k))) → ⨁ i, V i := fun j =>
    exteriorMap ℤ hf (extBasis ℤ k (e.symm j))
  have hv : ∀ c : Finset (Fin k) → ℤ, ∑ s, c s • exteriorMap ℤ hf (extBasis ℤ k s) =
      ∑ j, c (e.symm j) • v j := fun c => (Equiv.sum_comp e.symm _).symm
  have hb := bijective_of_forall_prime v (fun p hp c hc j => by
      have h1 := (h p hp).1 (fun s => c (e s)) (by simpa [hv] using hc) (e.symm j)
      simpa using h1) fun p hp x => by
    obtain ⟨c, y, hc⟩ := (h p hp).2 x
    exact ⟨fun j => c (e.symm j), y, by rw [hc, hv]⟩
  have h2 : (fun c : Finset (Fin k) → ℤ => ∑ s, c s • exteriorMap ℤ hf (extBasis ℤ k s)) =
      (fun c => ∑ j, c j • v j) ∘ (Equiv.arrowCongr e (Equiv.refl ℤ)) := funext fun c => hv c
  rw [h2]
  exact hb.comp (Equiv.bijective _)

end Exterior

section Main

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ (V i)] [GRing V]
  {W : Nat.Primes → ℕ → Type*} [∀ p i, AddCommGroup (W p i)]
  [∀ (p : Nat.Primes) i, Module (ZMod p) (W p i)] [∀ p, GRing (W p)]
  [∀ p : Nat.Primes, GAlgebra (ZMod p) (W p)] {P : ∀ p, (⨁ i, V i) →+* ⨁ i, W p i}
  {ρ : ∀ p n, V n →+ W p n} {k : ℕ}

/-- The degrees of exterior generators are bounded by the degrees with `Vₙ ≠ 0`. -/
theorem degree_lt_of_injective {R : Type*} [CommRing R] [Nontrivial R] {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [GRing V] [GAlgebra R V] {r : Fin k → ℕ}
    {a : ∀ i, V (r i)} (ha : IsAnticommuting fun i => DirectSum.of V (r i) (a i))
    (hb : Function.Injective (exteriorMap R ha)) {N : ℕ} (hN : ∀ n ≥ N, Subsingleton (V n))
    (i : Fin k) : r i < N := by
  by_contra h
  have := hN (r i) (by omega)
  have h1 : exteriorMap R ha (ExteriorAlgebra.ι R (Pi.single i 1)) = 0 := by
    rw [exteriorMap_single, Subsingleton.elim (a i) 0, map_zero]
  have h2 := hb (h1.trans (map_zero _).symm)
  rw [ExteriorAlgebra.ι_eq_zero_iff] at h2
  simpa using congrFun h2 i

/-- **The indecomposable quotients are free of total rank `k`**: let `A = ⨁ Vₙ` be a graded ring
with finitely generated groups `Vₙ`, zero for `n ≥ N`. Suppose that for every prime `p` the
reduction `A/pA` is an exterior algebra on `k` homogeneous generators of positive degree. Then for
`n > 0` the quotient of `Vₙ` by the decomposable elements is a free abelian group, and for every
prime `p` its rank is the number of the generators of `A/pA` of degree `n`. -/
theorem indecomposable_free_of_forall_prime
    (hP : ∀ p : Nat.Primes, IsGradedReduction p V (W p) (P p) (ρ p))
    [∀ n, Module.Finite ℤ (V n)] {N : ℕ} (hN : ∀ n ≥ N, Subsingleton (V n))
    {r : Nat.Primes → Fin k → ℕ} {a : ∀ p i, W p (r p i)}
    (ha : ∀ p, IsAnticommuting fun i => DirectSum.of (W p) (r p i) (a p i))
    (hb : ∀ p : Nat.Primes, Function.Bijective (exteriorMap (ZMod p) (ha p)))
    (hr : ∀ p i, 0 < r p i) {n : ℕ} (hn : 0 < n) :
    Module.Free ℤ (Indecomposables V n) ∧ ∀ p : Nat.Primes,
      Fintype.card {i // r p i = n} = finrank ℤ (Indecomposables V n) := by
  have hNW : ∀ p, ∀ n ≥ N, Subsingleton (W p n) := fun p n hn =>
    have := hN n hn
    ((hP p).surjective n).subsingleton
  have h1 : ∀ p : Nat.Primes, ∀ n > 0, ∃ t, Fintype.card {i // r p i = n} =
      finrank ℤ (Indecomposables V n) + t ∧
        (t = 0 ↔ ∀ x : Indecomposables V n, (p : ℕ) • x = 0 → x = 0) := fun p n hn =>
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    exists_finrank_indecomposable_add (hP p) (ha p) (hb p) (hNW p) (hr p) hn
  have h2 : ∀ M ≥ N, ∀ p : Nat.Primes, ∑ n ∈ Ioc 0 M, Fintype.card {i // r p i = n} = k := by
    intro M hM p
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    simp_rw [Fintype.card_subtype]
    rw [← Finset.card_eq_sum_card_fiberwise (s := univ) fun i _ => ?_, Finset.card_univ,
      Fintype.card_fin]
    have := degree_lt_of_injective (ha p) (hb p).1 (hNW p) i
    exact Finset.mem_coe.2 (Finset.mem_Ioc.2 ⟨hr p i, by omega⟩)
  have h3 := fun p => eq_finrank_of_forall_prime
    (fun n => Indecomposables V n) (N := max n N) (fun p n => Fintype.card {i // r p i = n})
    h1 (h2 _ (le_max_right _ _)) p (n := n) (Finset.mem_Ioc.2 ⟨hn, le_max_left _ _⟩)
  exact ⟨free_of_forall_prime _ fun p hp => (h3 ⟨p, hp⟩).2, fun p => (h3 p).1⟩

/-- **Integral exterior algebras**: let `A = ⨁ Vₙ` be a graded ring that is a finitely generated
free abelian group, in which elements of odd degrees anticommute. Suppose that for every prime `p`
the reduction `A/pA` is an exterior algebra over `ℤ_p` on `k` homogeneous generators of odd
degrees. Then `A` is an exterior algebra over `ℤ` on `k` homogeneous generators, whose degrees
are the degrees of the given generators of `A/qA`, for any prime `q`, in the same order. -/
theorem exists_bijective_exteriorMap_int [GAlgebra ℤ V]
    (hP : ∀ p : Nat.Primes, IsGradedReduction p V (W p) (P p) (ρ p))
    [∀ n, Module.Finite ℤ (V n)] [Module.Finite ℤ (⨁ i, V i)] {N : ℕ}
    (hN : ∀ n ≥ N, Subsingleton (V n)) (h2 : ∀ n (x : V n), 2 • x = 0 → x = 0)
    (hcomm : ∀ i j (a : V i) (b : V j), Odd i → Odd j →
      DirectSum.of V i a * DirectSum.of V j b = -(DirectSum.of V j b * DirectSum.of V i a))
    {r : Nat.Primes → Fin k → ℕ} {a : ∀ p i, W p (r p i)}
    (ha : ∀ p, IsAnticommuting fun i => DirectSum.of (W p) (r p i) (a p i))
    (hb : ∀ p : Nat.Primes, Function.Bijective (exteriorMap (ZMod p) (ha p)))
    (hr : ∀ p i, Odd (r p i)) (q : Nat.Primes) :
    ∃ (u : ∀ i, V (r q i)) (hu : IsAnticommuting fun i => DirectSum.of V (r q i) (u i)),
      Function.Bijective (exteriorMap ℤ hu) := by
  have hfree := fun n (hn : n > 0) => indecomposable_free_of_forall_prime hP hN ha hb
    (fun p i => (hr p i).pos) hn
  obtain ⟨u, hu⟩ := exists_generators_of_free (r q) (fun n hn => (hfree n hn).1)
    (fun i => (hr q i).pos) fun n hn => (hfree n hn).2 q
  have hu' : IsAnticommuting fun i => DirectSum.of V (r q i) (u i) := by
    refine ⟨fun i => ?_, fun i j => hcomm _ _ _ _ (hr q i) (hr q j)⟩
    have h := hcomm _ _ (u i) (u i) (hr q i) (hr q i)
    rw [eq_neg_iff_add_eq_zero, ← two_nsmul, DirectSum.of_mul_of, ← map_nsmul] at h
    rw [DirectSum.of_mul_of, h2 _ _ (DirectSum.of_injective _ (h.trans (map_zero _).symm)),
      map_zero]
  refine ⟨u, hu', bijective_exteriorMap_int hu' fun p hp => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ q : Nat.Primes, (q : ℕ) = p := ⟨⟨p, hp⟩, rfl⟩
  have : Fact (p : ℕ).Prime := ⟨hp⟩
  have h3 := bijective_exteriorMap_reduction (hP p) (ha p) (hb p)
    (fun i => (hr p i).pos) hu ((hP p).isAnticommuting hu')
  have h4 : IsAnticommuting fun i => P p (DirectSum.of V (r q i) (u i)) := by
    simp_rw [(hP p).map_of]
    exact (hP p).isAnticommuting hu'
  refine exterior_reduction_conditions (hP p) hu' h4 ?_
  convert h3 using 3
  exact funext fun i => (hP p).map_of _ _

end Main

end TopComb
