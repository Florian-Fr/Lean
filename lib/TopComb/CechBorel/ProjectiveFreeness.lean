module

public import TopComb.CechBorel.ProjectiveGenerator

/-!
# The restriction of the powers of the generator to the fixed set

Let `G` have prime order `p` and act on a space `X` with `X ∼_p Pʰ(n)`, `n ≥ 1`, and let
`α ∈ Ȟⁿ_G(X; ℤ_p)` restrict to the generator `a` of `Ȟ^*(X; ℤ_p)`.

* `TopComb.CechBorel.exists_basis_powers`: in every degree `N ≥ hn` the classes `w_{N−jn} αʲ`,
  `j ≤ h`, are a basis of `Ȟᴺ_G(X; ℤ_p)`.
* `TopComb.CechBorel.bijective_powers_fixed`: let `F` be the fixed set and `c ∈ Ȟ^*(F; ℤ_p)` the
  value of `α | F` at `t = 1`. If `w_{N−jn} (α | F)ʲ` has the value `cʲ` at `t = 1` for
  arbitrarily large `N`, then the powers `1, c, …, cʰ` are a basis of `Ȟ^*(F; ℤ_p)`.

This is the use of Theorems 1.4 and 1.5 in the proof of Theorem VII.3.1 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 379.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith
open scoped Pointwise

universe u

namespace TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

/-- The components of the restriction to the fibre. -/
theorem fibreRingMap_apply (z : BorelRing p G X) (n : ℕ) :
    fibreRingMap p G X z n = (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (z n) := by
  classical
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    rw [fibreRingMap_of]
    by_cases h : n = m
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- The product of `w_c` with the power of a homogeneous element is homogeneous. -/
theorem exists_of_eq_pull_mul_pow (W : ClassifyingGenerators.{u} p G) {n : ℕ}
    (α : BorelGroup p G X n) {c j N : ℕ} (h : c + j * n = N) : ∃ u : BorelGroup p G X N,
      DirectSum.of (BorelGroup p G X) N u =
        W.pull X c * DirectSum.of (BorelGroup p G X) n α ^ j := by
  rw [DirectSum.ofPow]
  exact ⟨_, (borelOf_mul_of_eq h _ _).symm⟩

section Basis

variable [T2Space X] [ContinuousConstSMul G X] (W : ClassifyingGenerators.{u} p G)
  (hG : Nat.card G = p) {h n : ℕ} {a : Cech.CohomologyGroup (ZMod p) X n}
  (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
    ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
  {α : BorelGroup p G X n} (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a)

omit [T2Space X] [ContinuousConstSMul G X] in
include ha hα in
/-- **Lifts of all classes**: the classes `x = ∑ cⱼ aʲ` of degree `i` have the lifts
`∑_{jn = i} cⱼ αʲ`. -/
theorem exists_power_lifts : ∃ l : ∀ i, Cech.CohomologyGroup (ZMod p) X i →ₗ[ZMod p]
    BorelGroup p G X i, (∀ i x, (toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom (l i x) = x) ∧
      ∀ i x, ∃ c : Fin (h + 1) → ZMod p, DirectSum.of (BorelGroup p G X) i (l i x) =
        ∑ j, c j • degreePart (ZMod p) (BorelGroup p G X) i
          (DirectSum.of (BorelGroup p G X) n α ^ (j : ℕ)) := by
  let e : (Fin (h + 1) → ZMod p) ≃ₗ[ZMod p] Cech.CohomologyRing (ZMod p) X :=
    LinearEquiv.ofBijective (Fintype.linearCombination (ZMod p) fun j : Fin (h + 1) =>
      DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ)) ha
  have he : ∀ c, e c = ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ) :=
    fun c => rfl
  let f : (Fin (h + 1) → ZMod p) →ₗ[ZMod p] BorelRing p G X :=
    Fintype.linearCombination (ZMod p) fun j => DirectSum.of (BorelGroup p G X) n α ^ (j : ℕ)
  have hf : ∀ c, f c = ∑ j, c j • DirectSum.of (BorelGroup p G X) n α ^ (j : ℕ) := fun c => rfl
  have hfe : ∀ y, fibreRingMap p G X (f (e.symm y)) = y := by
    intro y
    obtain ⟨c, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, hf, he, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_pow, fibreRingMap_of, hα]
  refine ⟨fun i => DirectSum.component (ZMod p) ℕ (BorelGroup p G X) i ∘ₗ f ∘ₗ e.symm.toLinearMap ∘ₗ
    DirectSum.lof (ZMod p) ℕ (Cech.CohomologyGroup (ZMod p) X) i, fun i x => ?_, fun i x =>
      ⟨e.symm (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) i x), ?_⟩⟩
  · refine (fibreRingMap_apply (f (e.symm (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) i x)))
      i).symm.trans ?_
    rw [hfe]
    exact DirectSum.of_eq_same i x
  · change degreePart (ZMod p) (BorelGroup p G X) i (f _) = _
    rw [hf, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

include hG ha hα in
/-- **The basis of the equivariant cohomology** (Bredon, *Introduction to Compact Transformation
Groups*, p. 379): for `N ≥ hn` the classes `w_{N−jn} αʲ`, `j ≤ h`, are a basis of
`Ȟᴺ_G(X; ℤ_p)`. -/
theorem exists_basis_powers {N : ℕ} (hN : h * n ≤ N) :
    ∃ Φ : (Fin (h + 1) → ZMod p) ≃ₗ[ZMod p] BorelGroup p G X N, ∀ c,
      DirectSum.of (BorelGroup p G X) N (Φ c) =
        ∑ j, c j • (W.pull X (N - j * n) * DirectSum.of (BorelGroup p G X) n α ^ (j : ℕ)) := by
  have hjn : ∀ j : Fin (h + 1), (j : ℕ) * n ≤ N := fun j =>
    (Nat.mul_le_mul_right n (Nat.lt_succ_iff.1 j.2)).trans hN
  choose v hv using fun j : Fin (h + 1) =>
    exists_of_eq_pull_mul_pow W α (Nat.sub_add_cancel (hjn j))
  let Φ : (Fin (h + 1) → ZMod p) →ₗ[ZMod p] BorelGroup p G X N :=
    Fintype.linearCombination (ZMod p) v
  have hΦ : ∀ c, DirectSum.of (BorelGroup p G X) N (Φ c) =
      ∑ j, c j • (W.pull X (N - j * n) * DirectSum.of (BorelGroup p G X) n α ^ (j : ℕ)) := by
    intro c
    change DirectSum.lof (ZMod p) ℕ (BorelGroup p G X) N (∑ j, c j • v j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hv j]
    rfl
  obtain ⟨l, hl, hl'⟩ := exists_power_lifts ha hα
  have hbij := bijective_of_lifts p (∅ : Set X) hG l hl smul_empty_subset W.w W.ne_zero N
  have hsurj : Function.Surjective Φ := by
    intro z
    obtain ⟨x, hx⟩ := hbij.2 z
    have hx' : DirectSum.of (BorelGroup p G X) N z = ∑ i : Fin (N + 1), W.pull X (N - i) *
        DirectSum.of (BorelGroup p G X) i (l i (x i)) := by
      rw [← hx, map_sum]
      exact Finset.sum_congr rfl fun i _ => of_act W _ _
    have hmem : DirectSum.of (BorelGroup p G X) N z ∈ Submodule.span (ZMod p) (Set.range
        fun j : Fin (h + 1) => W.pull X (N - j * n) *
          DirectSum.of (BorelGroup p G X) n α ^ (j : ℕ)) := by
      rw [hx']
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨c, hc⟩ := hl' i (x i)
      rw [hc, Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      by_cases hij : (i : ℕ) = j * n
      · rw [hij, degreePart_pow_same]
        exact Submodule.subset_span ⟨j, rfl⟩
      · rw [degreePart_pow_ne α hij, mul_zero]
        exact Submodule.zero_mem _
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hmem
    exact ⟨c, DirectSum.of_injective N ((hΦ c).trans hc)⟩
  have hbound : ∀ i ≥ N + 1, Subsingleton (Cech.CohomologyGroup (ZMod p) X i) := fun i hi =>
    subsingleton_of_bijective_powers ha fun j hj hij => by
      have := Nat.mul_le_mul_right n hj
      omega
  let e := LinearEquiv.ofBijective (Fintype.linearCombination (ZMod p) fun j : Fin (h + 1) =>
      DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ)) ha
  have hfd : FiniteDimensional (ZMod p) (Cech.CohomologyRing (ZMod p) X) := Module.Finite.equiv e
  have hfdi : ∀ i, FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) :=
    finiteDimensional_degree
  have hE : (∀ i : Fin (N + 1), Cech.CohomologyGroup (ZMod p) X i) ≃ₗ[ZMod p]
      BorelGroup p G X N :=
    LinearEquiv.ofBijective
      (∑ i : Fin (N + 1), act Set.univ (∅ : Set X) (trivialCoeff G (Fp.{u} p))
        (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (W.w (N - i)) ∘ₗ l i ∘ₗ LinearMap.proj i)
      ((congrArg Function.Bijective (funext fun x => by
        rw [LinearMap.sum_apply]; rfl)).mp hbij)
  have hrank : Module.finrank (ZMod p) (Fin (h + 1) → ZMod p) =
      Module.finrank (ZMod p) (BorelGroup p G X N) := by
    rw [← hE.finrank_eq, ← (boundedEquiv hbound).finrank_eq, e.finrank_eq]
  have : FiniteDimensional (ZMod p) (BorelGroup p G X N) := Module.Finite.equiv hE
  exact ⟨LinearEquiv.ofBijective Φ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩, hΦ⟩

end Basis

section Fixed

variable [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
  (W : ClassifyingGenerators.{u} p G) (hG : Nat.card G = p)

variable (p G X) in
/-- The ring map of the inclusion of the fixed set. -/
def fixedRingMap : BorelRing p G X →ₐ[ZMod p] BorelRing p G (fixedSub G X) :=
  borelRingMap (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val fun _ _ => rfl

omit [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X] in
/-- The restriction to the fixed set, as a ring homomorphism, on a class of degree `n`. -/
theorem fixedRingMap_of (n : ℕ) (x : BorelGroup p G X n) :
    fixedRingMap p G X (DirectSum.of (BorelGroup p G X) n x) =
      DirectSum.of (BorelGroup p G (fixedSub G X)) n (borelGroupMap
        (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val (fun _ _ => rfl) n x) :=
  borelRingMap_of _ _ n x

include hG in
/-- **The restriction to the fixed set is bijective in high degrees** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem VII.1.5, p. 373). -/
theorem bijective_borelGroupMap_fixed (hX : Cech.Finitistic X) {m : ℕ}
    (hm : ∀ i > m, Subsingleton (Cech.CohomologyGroup (ZMod p) X i)) {N : ℕ} (hN : m < N) :
    Function.Bijective (borelGroupMap (p := p) (f := (Subtype.val : fixedSub G X → X))
      continuous_subtype_val (fun (_ : G) _ => rfl) N) :=
  (bijective_toFixedSub_iff p hG (∅ : Set X) N).2
    (bijective_toFixed p hG (∅ : Set X) isClosed_empty smul_empty_subset m hm hX N hN)

variable {h n : ℕ} {a : Cech.CohomologyGroup (ZMod p) X n}
  (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
    ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
  {α : BorelGroup p G X n} (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a)

include ha hα in
/-- **The powers of `α | F` at `t = 1`.** Let `c` be the value of `α | F` at `t = 1`. If for
arbitrarily large `N` the classes `w_{N−jn} (α | F)ʲ` have the values `cʲ`, `j ≤ h`, then
`1, c, …, cʰ` is a basis of `Ȟ^*(F; ℤ_p)`. -/
theorem bijective_powers_fixed (hX : Cech.Finitistic X) (c : Cech.CohomologyRing (ZMod p)
    (fixedSub G X)) (hc : ∀ M, ∃ N ≥ M, ∀ j ≤ h, dehomogenize W hG (fixedSub_smul (G := G) (X := X))
      (W.pull _ (N - j * n) * fixedRingMap p G X (DirectSum.of (BorelGroup p G X) n α) ^ j) =
        c ^ j) :
    Function.Bijective fun d : Fin (h + 1) → ZMod p => ∑ j, d j • c ^ (j : ℕ) := by
  have hm : ∀ i > h * n, Subsingleton (Cech.CohomologyGroup (ZMod p) X i) := fun i hi =>
    subsingleton_of_bijective_powers ha fun j hj hij => by
      have := Nat.mul_le_mul_right n hj
      omega
  let D := dehomogenize W hG (fixedSub_smul (G := G) (X := X))
  let φ : ∀ N, BorelGroup p G X N →ₗ[ZMod p] BorelGroup p G (fixedSub G X) N := fun N =>
    borelGroupMap (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val (fun _ _ => rfl) N
  have key : ∀ M, ∃ N ≥ M, Function.Bijective (φ N) ∧
      ∃ Φ : (Fin (h + 1) → ZMod p) ≃ₗ[ZMod p] BorelGroup p G X N, ∀ d,
        D (DirectSum.of (BorelGroup p G (fixedSub G X)) N (φ N (Φ d))) =
          ∑ j, d j • c ^ (j : ℕ) := by
    intro M
    obtain ⟨N, hN, hj⟩ := hc (max M (h * n + 1))
    have hN' : h * n < N := (le_max_right _ _).trans hN
    obtain ⟨Φ, hΦ⟩ := exists_basis_powers W hG ha hα hN'.le
    refine ⟨N, (le_max_left _ _).trans hN, bijective_borelGroupMap_fixed hG hX hm hN', Φ,
      fun d => ?_⟩
    rw [← fixedRingMap_of, hΦ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_mul, map_pow, ← hj j (Nat.lt_succ_iff.1 j.2)]
    congr 3
    exact borelRingMap_pull W _ _ _
  constructor
  · obtain ⟨N, -, hφ, Φ, hΦ⟩ := key 0
    intro d d' hd
    exact Φ.injective (hφ.1 (injective_dehomogenize_of W hG _ N
      ((hΦ d).trans (Eq.trans hd (hΦ d').symm))))
  · intro x
    suffices H : x ∈ LinearMap.range (Fintype.linearCombination (ZMod p) fun j : Fin (h + 1) =>
        c ^ (j : ℕ)) from H
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | of i x =>
      obtain ⟨N, hN, hφ, Φ, hΦ⟩ := key i
      obtain ⟨y, hy⟩ := Φ.surjective.exists.1 (hφ.2 (act Set.univ (∅ : Set (fixedSub G X))
        (trivialCoeff G (Fp.{u} p)) (Nat.sub_add_cancel hN) (W.w (N - i))
          ((fromBase p (∅ : Set (fixedSub G X)) fixedSub_smul i).hom x)))
      refine ⟨y, (hΦ y).symm.trans ?_⟩
      rw [hy, of_act, ← baseRingMap_of]
      exact dehomogenize_pull_mul_base W hG _ _ _

end Fixed

end TopComb.CechBorel
