module

public import TopComb.CechBorel.DualityGysin
public import TopComb.CechBorel.Ranks

/-!
# Poincaré duality pairs that are totally nonhomologous to zero

Bredon, *Introduction to Compact Transformation Groups*, Lemma VII.6.2 (p. 401), for the group
`ℤ_p`: if `(X, A)` is a Poincaré duality pair over `ℤ_p` and `X` is totally nonhomologous to zero in
the Borel construction, so is `(X, A)` (`CechBorel.totallyNonhomologous_pair`).

The proof uses the two Gysin sequences. For a class `z ∈ Ȟ_G^*(X, A; ℤ_p)` that is killed by a power
of `t`, duality gives a class `b` of `X` such that `b z` has the formal dimension `n` of `(X, A)` as
degree and `i^*(b z) ≠ 0` if `i^*(z) ≠ 0`. In degree `n` the restriction `i^*` vanishes on such
classes, since the product with `t` is injective in larger degrees. This gives by induction on the
degree that the product with `t` is injective on `Ȟ_G^*(X, A; ℤ_p)`, and the assertion follows from
the exact sequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X] (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (A : Set X)

/-- **The classes that are killed by a power of `t`.** -/
inductive TTorsion : ∀ {e : ℕ}, HG p G A e → Prop
  | zero (e : ℕ) : TTorsion (0 : HG p G A e)
  | step {e : ℕ} (z : HG p G A e) (h : TTorsion (act Set.univ A (trivialCoeff G (Fp.{u} p))
      (Nat.add_comm 2 e) (tTwo p hG g hg) z)) : TTorsion z

variable {p A}

theorem TTorsion.smul {e : ℕ} {z : HG p G A e} (hz : TTorsion p hG g hg A z) (c : ZMod p) :
    TTorsion p hG g hg A (c • z) := by
  induction hz with
  | zero e => rw [smul_zero]; exact .zero e
  | step z _ ih => exact .step _ (by rw [map_smul]; exact ih)

/-- The product of a class killed by a power of `t` with any class is killed by a power of `t`. -/
theorem TTorsion.pairCup {e : ℕ} {z : HG p G A e} (hz : TTorsion p hG g hg A z) {i n : ℕ}
    (h : i + e = n) (b : BorelGroup p G X i) : TTorsion p hG g hg A (pairCup h b z) := by
  induction hz generalizing n with
  | zero e => rw [map_zero]; exact .zero n
  | step z _ ih =>
    refine .step _ ?_
    have e := pairCup_act (Nat.add_comm 2 _) (by omega) h (Nat.add_comm 2 n) (tTwo p hG g hg) b z
    rw [(even_two.mul_right i).neg_one_pow, one_smul] at e
    rw [← e]
    exact ih _

variable [ContinuousConstSMul G X] [T2Space X]

/-- In degrees where the product with `t` is injective a class killed by a power of `t` is zero. -/
theorem TTorsion.eq_zero_of_large (hA : ∀ g : G, g • A ⊆ A) {n : ℕ}
    (hn : ∀ i > n, Subsingleton (PairGroup (ZMod p) X A i)) {e : ℕ} (he : n < e) {z : HG p G A e}
    (hz : TTorsion p hG g hg A z) : z = 0 := by
  induction hz with
  | zero => rfl
  | step z _ ih =>
    exact (bijective_t_of_large p hG g hg A hA n hn _ he).1 ((ih (by omega)).trans
      (map_zero _).symm)

variable {n : ℕ} (hP : IsPoincareDualityPair (ZMod p) X A n) (hA : ∀ g : G, g • A ⊆ A)
  (hT : TotallyNonhomologous (G := G) p (∅ : Set X))

include hG hP hT in
/-- The composite `Ȟ^*(X, A; ℤ_p) → Ȟ_G^*(X, A; I) → Ȟ^*(X, A; ℤ_p)` is zero for a Poincaré duality
pair with `X` totally nonhomologous to zero. -/
theorem kernelToCech_diffToKernel_eq_zero [Finite G] {i : ℕ} (a : PairGroup (ZMod p) X A i) :
    (kernelToCech p A hA i).hom ((diffToKernel (p := p) A hA hg i).hom a) = 0 := by
  have htop : ∀ a : PairGroup (ZMod p) X A n,
      (kernelToCech p A hA n).hom ((diffToKernel (p := p) A hA hg n).hom a) = 0 := fun a => by
    let f : PairGroup (ZMod p) X A n →ₗ[ZMod p] PairGroup (ZMod p) X A n :=
      (kernelToCech p A hA n).hom ∘ₗ (diffToKernel (p := p) A hA hg n).hom
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' a ha).1 hP.finrank_top (f a)
      have hm : ∀ m, f^[m] a = c ^ m • a := fun m => by
        induction m with
        | zero => exact (pow_zero c ▸ one_smul _ a).symm
        | succ m ih => rw [Function.iterate_succ_apply', ih, map_smul, ← hc, smul_smul, pow_succ]
      have h0 := (hm p).symm.trans (iterate_kernelToCech_diffToKernel hG hA hg n a)
      have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.1 h0).resolve_right ha)
      exact hc.symm.trans (by rw [hc0, zero_smul])
  by_contra hne
  obtain ⟨j, h, u, hu⟩ := hP.exists_pairCup_ne_zero hne
  obtain ⟨b, rfl⟩ := hT j u
  rw [← kernelToCech_kernelCup, ← diffToKernel_pairCup, htop] at hu
  exact hu rfl

include hP hA hT in
/-- **The product with `t` is injective** on `Ȟ_G^*(X, A; ℤ_p)` for a Poincaré duality pair `(X, A)`
with `X` totally nonhomologous to zero: a class that is killed by a power of `t` is zero. -/
theorem TTorsion.eq_zero {e : ℕ} {z : HG p G A e} (hz : TTorsion p hG g hg A z) : z = 0 := by
  have := finite_of_card hG
  -- the classes with coefficients `I` in degree `n + 1`
  have hinj : ∀ v : HK p G A (n + 1), (fromKernelConnecting (p := p) A hA hg (n + 1)).hom v = 0 →
      v = 0 := fun v hv => by
    obtain ⟨x, rfl⟩ := (exact_diff_fromKernel p A hA hg (n + 1) v).1 hv
    have := hP.subsingleton (n + 1) (Nat.lt_succ_self n)
    rw [Subsingleton.elim x 0, map_zero]
  -- degree `n`
  have h₁ : ∀ z : HG p G A n, TTorsion p hG g hg A z →
      (toCech (G := G) A (Fp.{u} p) n).hom z = 0 := fun z hz => by
    have h₀ : act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 n) (tTwo p hG g hg) z =
        0 :=
      TTorsion.eq_zero_of_large hG g hg hA hP.subsingleton (by omega : n < n + 2) (by
        cases hz with
        | zero => rw [map_zero]; exact .zero _
        | step _ h => exact h)
    rw [tTwo_act p A hA hG g hg] at h₀
    obtain ⟨o, ho⟩ := (exact_transfer_toKernel p A hA n z).1 (hinj _ h₀)
    by_contra hne
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hP.finrank_top o
    have h0 : z = 0 := by
      rw [← ho, ← hc, map_smul, transfer_toCech p A hA hG, smul_zero]
    exact hne (by rw [h0, map_zero])
  have h₂ : ∀ v : HK p G A n,
      TTorsion p hG g hg A ((fromKernelConnecting (p := p) A hA hg n).hom v) →
        (kernelToCech p A hA n).hom v = 0 := fun v hv => by
    have h₀ := TTorsion.eq_zero_of_large hG g hg hA hP.subsingleton (Nat.lt_succ_self n) hv
    obtain ⟨o, rfl⟩ := (exact_diff_fromKernel p A hA hg n v).1 h₀
    exact kernelToCech_diffToKernel_eq_zero hG g hg hP hA hT o
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have hi : (toCech (G := G) A (Fp.{u} p) e).hom z = 0 := by
      by_contra hne
      obtain ⟨j, h, u, hu⟩ := hP.exists_pairCup_ne_zero hne
      obtain ⟨b, rfl⟩ := hT j u
      rw [← toCech_pairCup] at hu
      exact hu (h₁ _ (hz.pairCup hG g hg h b))
    cases e with
    | zero => exact injective_toCech_zero p A hA (hi.trans (map_zero _).symm)
    | succ e =>
      obtain ⟨v, rfl⟩ := (exact_fromKernel_toCech p A hA hg e z).1 hi
      have hk : (kernelToCech p A hA e).hom v = 0 := by
        by_contra hne
        obtain ⟨j, h, u, hu⟩ := hP.exists_pairCup_ne_zero hne
        obtain ⟨b, rfl⟩ := hT j u
        rw [← kernelToCech_kernelCup] at hu
        refine hu (h₂ _ ?_)
        rw [fromKernelConnecting_kernelCup hA hg h (by omega)]
        exact (hz.pairCup hG g hg _ b).smul hG g hg _
      cases e with
      | zero =>
        rw [injective_kernelToCech_zero p A hA (hk.trans (map_zero _).symm), map_zero]
      | succ e =>
        obtain ⟨v₁, rfl⟩ := (exact_toKernel_kernelToCech p A hA e v).1 hk
        have h₃ : v₁ = 0 := ih e (by omega) (.step _ (by rw [tTwo_act p A hA hG g hg]; exact hz))
        rw [h₃, map_zero, map_zero]

include hG hP hA hT in
/-- **Lemma VII.6.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 401), for
`G = ℤ_p`: if `(X, A)` is a Poincaré duality pair over `ℤ_p`, `A` is invariant and `X` is totally
nonhomologous to zero in the Borel construction, then `(X, A)` is totally nonhomologous to zero. -/
theorem totallyNonhomologous_pair : TotallyNonhomologous (G := G) p A := fun i a => by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine (exact_toCech_diff p A hA hg i a).1 ?_
  have hk := kernelToCech_diffToKernel_eq_zero hG g hg hP hA hT a
  cases i with
  | zero => exact injective_kernelToCech_zero p A hA (hk.trans (map_zero _).symm)
  | succ i =>
    obtain ⟨v, hv⟩ := (exact_toKernel_kernelToCech p A hA i _).1 hk
    have h : v = 0 := TTorsion.eq_zero hG g hg hP hA hT (.step _ (by
      rw [tTwo_act p A hA hG g hg, hv, (exact_diff_fromKernel p A hA hg _).apply_apply_eq_zero]
      exact .zero _))
    rw [← hv, h, map_zero]

end TopComb.CechBorel
