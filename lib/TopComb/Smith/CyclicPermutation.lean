module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Permutation modules of a group of prime order over `𝔽_p`

The algebra behind Bredon, *Introduction to Compact Transformation Groups*, Theorem III.3.1
(pp. 122–123). Let `G` be a group of prime order `p` with generator `g`, acting on a type `X`
(the simplices of a complex), and let `M = X →₀ 𝔽_p` be the permutation module. With
`τ = 1 − g` (`Smith.tauOp`) and `σ = 1 + g + ⋯ + g^{p−1}`:

* `σ = τ^{p−1}` and `τ^p = 0` (`Smith.tauOp_pow_pred`, `Smith.tauOp_pow_prime`); explicitly
  `(σ v)(x) = ∑_{h ∈ G} v(h x)` (`Smith.tauOp_pow_pred_apply`);
* with `F` the chains supported on the fixed points (`Smith.fixedChains`), `ker τ^i = τ^{p−i} M ⊕ F`
  for `1 ≤ i ≤ p − 1` (`Smith.ker_tauOp_pow`, `Smith.range_tauOp_pow_inf_fixedChains`), and
  `ker τ ∩ τ^j M = σ M` for `1 ≤ j` (`Smith.ker_tauOp_inf_range_tauOp_pow`).

On a free orbit `M` is the group ring `𝔽_p[G]`, and the book counts dimensions there; here the
same facts follow for all `X` at once from `ker τ = σ M ⊕ F` by a short induction
(`Smith.ker_pow_eq_of_nilpotent`).
-/

noncomputable section

open Finsupp

namespace TopComb.Smith

section Nilpotent

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Kernels of powers of a nilpotent operator: if `T^p = 0`, `T` kills a submodule `F` with
`T M ∩ F = 0`, and `ker T = T^{p−1} M + F`, then `ker T^i = T^{p−i} M + F` for `1 ≤ i ≤ p − 1`. -/
theorem ker_pow_eq_of_nilpotent (T : Module.End R M) (F : Submodule R M) (p : ℕ)
    (hTp : T ^ p = 0) (hF : ∀ x ∈ F, T x = 0) (hinf : LinearMap.range T ⊓ F = ⊥)
    (hker : LinearMap.ker T = LinearMap.range (T ^ (p - 1)) ⊔ F) :
    ∀ i, 1 ≤ i → i ≤ p - 1 → LinearMap.ker (T ^ i) = LinearMap.range (T ^ (p - i)) ⊔ F := by
  intro i hi1 hip
  induction i, hi1 using Nat.le_induction with
  | base => simpa using hker
  | succ i hi1 ih =>
    have ih := ih (by omega)
    apply le_antisymm
    · intro x hx
      have hTx : T x ∈ LinearMap.ker (T ^ i) := by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ]; exact hx
      rw [ih] at hTx
      obtain ⟨y, hy, f, hf, hyf⟩ := Submodule.mem_sup.mp hTx
      obtain ⟨z, rfl⟩ := hy
      have hpi : p - i = (p - (i + 1)) + 1 := by omega
      have hfT : f = T (x - (T ^ (p - (i + 1))) z) := by
        rw [map_sub, ← mul_apply_eq_comp, ← pow_succ', ← hpi]
        exact eq_sub_of_add_eq' hyf
      have hf0 : f = 0 := by
        have hmem : f ∈ LinearMap.range T ⊓ F := ⟨⟨_, hfT.symm⟩, hf⟩
        rw [hinf] at hmem; exact hmem
      have hker' : x - (T ^ (p - (i + 1))) z ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, ← hfT, hf0]
      rw [hker] at hker'
      have hle : LinearMap.range (T ^ (p - 1)) ≤ LinearMap.range (T ^ (p - (i + 1))) := by
        have : p - 1 = (p - (i + 1)) + i := by omega
        rw [this, pow_add, Module.End.mul_eq_comp]
        exact LinearMap.range_comp_le_range _ _
      have hx' := (sup_le_sup_right hle F) hker'
      have hz : (T ^ (p - (i + 1))) z ∈ LinearMap.range (T ^ (p - (i + 1))) ⊔ F :=
        Submodule.mem_sup_left ⟨z, rfl⟩
      simpa using Submodule.add_mem _ hx' hz
    · refine sup_le ?_ ?_
      · rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add,
          show i + 1 + (p - (i + 1)) = p by omega, hTp, LinearMap.zero_apply]
      · intro x hx
        rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, hF x hx, map_zero]

/-- With the hypotheses of `ker_pow_eq_of_nilpotent`, `T^j M ∩ F = 0` for `j ≥ 1`. -/
theorem range_pow_inf_eq_bot (T : Module.End R M) (F : Submodule R M)
    (hinf : LinearMap.range T ⊓ F = ⊥) {j : ℕ} (hj : 1 ≤ j) :
    LinearMap.range (T ^ j) ⊓ F = ⊥ := by
  refine eq_bot_iff.mpr (le_trans (inf_le_inf_right F ?_) hinf.le)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [pow_succ', Module.End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

/-- With the hypotheses of `ker_pow_eq_of_nilpotent`, `ker T ∩ T^j M = T^{p−1} M` for
`1 ≤ j ≤ p − 1`. -/
theorem ker_inf_range_pow_eq (T : Module.End R M) (F : Submodule R M) (p : ℕ)
    (hTp : T ^ p = 0) (hinf : LinearMap.range T ⊓ F = ⊥)
    (hker : LinearMap.ker T = LinearMap.range (T ^ (p - 1)) ⊔ F) {j : ℕ} (hj : 1 ≤ j)
    (hjp : j ≤ p - 1) :
    LinearMap.ker T ⊓ LinearMap.range (T ^ j) = LinearMap.range (T ^ (p - 1)) := by
  have hle : LinearMap.range (T ^ (p - 1)) ≤ LinearMap.range (T ^ j) := by
    have : p - 1 = j + (p - 1 - j) := by omega
    rw [this, pow_add, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  apply le_antisymm
  · rintro x ⟨hx, hxj⟩
    rw [hker] at hx
    obtain ⟨y, hy, f, hf, rfl⟩ := Submodule.mem_sup.mp hx
    have hfj : f ∈ LinearMap.range (T ^ j) := by
      simpa using Submodule.sub_mem _ hxj (hle hy)
    have hf0 : f = 0 := by
      have hmem : f ∈ LinearMap.range (T ^ j) ⊓ F := ⟨hfj, hf⟩
      rw [range_pow_inf_eq_bot T F hinf hj] at hmem; exact hmem
    simpa [hf0] using hy
  · refine le_inf ?_ hle
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ',
      show p - 1 + 1 = p by have : 1 ≤ p - 1 := hj.trans hjp; omega, hTp, LinearMap.zero_apply]

end Nilpotent

section Permutation

variable {G X : Type*} [Group G] [MulAction G X] (p : ℕ)

/-- The action of `h : G` on the permutation module `X →₀ 𝔽_p`. -/
def permOp (h : G) : (X →₀ ZMod p) →ₗ[ZMod p] (X →₀ ZMod p) :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (h • · : X → X)

/-- `τ = 1 − g` on the permutation module (Bredon, p. 122). -/
def tauOp (g : G) : Module.End (ZMod p) (X →₀ ZMod p) :=
  1 - permOp p g

variable (G X) in
/-- The chains supported on the fixed points of `G`. -/
def fixedChains : Submodule (ZMod p) (X →₀ ZMod p) :=
  Finsupp.supported (ZMod p) (ZMod p) (MulAction.fixedPoints G X)

variable {p}

@[simp]
theorem permOp_single (h : G) (x : X) (r : ZMod p) : permOp p h (single x r) = single (h • x) r :=
  mapDomain_single

theorem permOp_apply_smul (h : G) (v : X →₀ ZMod p) (x : X) : permOp p h v (h • x) = v x :=
  mapDomain_apply_of_injective (MulAction.injective h) v x

theorem permOp_apply (h : G) (v : X →₀ ZMod p) (x : X) : permOp p h v x = v (h⁻¹ • x) := by
  rw [← permOp_apply_smul h v (h⁻¹ • x), smul_inv_smul]

theorem permOp_mul (h k : G) : permOp (X := X) p (h * k) = permOp p h * permOp p k := by
  refine LinearMap.ext fun v => ?_
  simp only [permOp, mul_apply_eq_comp, lmapDomain_apply, ← mapDomain_comp]
  congr 1; funext x; simp [mul_smul]

theorem permOp_one : permOp (X := X) p (1 : G) = 1 := by
  refine LinearMap.ext fun v => ?_
  simp only [permOp, lmapDomain_apply, one_smul, one_apply_eq_self]
  exact mapDomain_id

theorem permOp_pow (h : G) (k : ℕ) : permOp (X := X) p (h ^ k) = permOp p h ^ k := by
  induction k with
  | zero => simp [permOp_one]
  | succ k ih => rw [pow_succ, permOp_mul, ih, pow_succ]

/-- `permOp` is the identity on chains supported on fixed points. -/
theorem permOp_of_mem_fixedChains (h : G) {v : X →₀ ZMod p} (hv : v ∈ fixedChains G X p) :
    permOp p h v = v := by
  rw [permOp, lmapDomain_apply]
  conv_rhs => rw [← mapDomain_id (v := v)]
  exact mapDomain_congr fun x hx => (mem_supported _ v).mp hv hx h

variable [Fact p.Prime]

/-- `(1 − X)^{p−1} = 1 + X + ⋯ + X^{p−1}` over `𝔽_p` (Bredon, p. 122). -/
theorem one_sub_X_pow_pred :
    ((1 : Polynomial (ZMod p)) - Polynomial.X) ^ (p - 1) =
      ∑ k ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod p)) ^ k := by
  have hp := (Fact.out : p.Prime)
  have hne : (1 : Polynomial (ZMod p)) - Polynomial.X ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  refine mul_right_cancel₀ hne ?_
  rw [geom_sum_mul_neg, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le, sub_pow_char, one_pow]

/-- `(1 − X)^p = 1 − X^p` over `𝔽_p`. -/
theorem one_sub_X_pow_prime :
    ((1 : Polynomial (ZMod p)) - Polynomial.X) ^ p = 1 - Polynomial.X ^ p := by
  rw [sub_pow_char, one_pow]

variable {g : G}

/-- `σ = τ^{p−1}` (Bredon, p. 122): `τ^{p−1} = 1 + g + ⋯ + g^{p−1}`. -/
theorem tauOp_pow_pred (g : G) :
    tauOp (X := X) p g ^ (p - 1) = ∑ k ∈ Finset.range p, permOp p g ^ k := by
  have h := congrArg (Polynomial.aeval (permOp (X := X) p g)) (one_sub_X_pow_pred (p := p))
  simpa [map_sum, tauOp] using h

/-- `τ^p = 0` when `g^p = 1`. -/
theorem tauOp_pow_prime (hgp : g ^ p = 1) : tauOp (X := X) p g ^ p = 0 := by
  have h := congrArg (Polynomial.aeval (permOp (X := X) p g)) (one_sub_X_pow_prime (p := p))
  simp only [map_pow, map_sub, map_one, Polynomial.aeval_X] at h
  rw [tauOp, h, ← permOp_pow, hgp, permOp_one, sub_self]

variable (hg : ∀ h : G, h ∈ Subgroup.zpowers g) (hG : Nat.card G = p)
include hg hG

omit hg [Fact p.Prime] in
theorem pow_prime_eq_one : g ^ p = 1 := hG ▸ pow_card_eq_one'

/-- `σ v` at `x` is the sum of `v` over the orbit of `x` (with multiplicities). -/
theorem tauOp_pow_pred_apply [Fintype G] (v : X →₀ ZMod p) (x : X) :
    (tauOp p g ^ (p - 1)) v x = ∑ h : G, v (h • x) := by
  classical
  have hord : orderOf g = p := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hG]
  rw [tauOp_pow_pred, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  simp_rw [← permOp_pow, permOp_apply]
  rw [show Finset.range p = Finset.range (orderOf g) by rw [hord],
    ← Finset.sum_image (f := fun h : G => v (h⁻¹ • x)) (g := fun k => g ^ k)
    (fun a ha b hb hab => pow_injOn_Iio_orderOf (by simpa using ha) (by simpa using hb) hab),
    IsCyclic.image_range_orderOf hg]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => rfl

omit hg in
/-- A point not fixed by `G` has trivial stabilizer. -/
theorem stabilizer_eq_bot_of_notMem {x : X} (hx : x ∉ MulAction.fixedPoints G X) :
    MulAction.stabilizer G x = ⊥ := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  refine (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right fun htop => hx fun h => ?_
  have : h ∈ MulAction.stabilizer G x := htop ▸ Subgroup.mem_top h
  exact this

omit hG in
/-- A chain fixed by `g` is fixed by all of `G` and constant on orbits. -/
theorem apply_smul_of_permOp_eq [Finite G] {v : X →₀ ZMod p} (hv : permOp p g v = v) (h : G)
    (x : X) : v (h • x) = v x := by
  obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg h)
  have hk : permOp p (g ^ k) v = v := by
    rw [permOp_pow]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hv, ih]
  calc v (g ^ k • x) = permOp p (g ^ k) v (g ^ k • x) := by rw [hk]
    _ = v x := permOp_apply_smul _ _ _

omit hg hG in
/-- `τ` vanishes on chains supported on fixed points. -/
theorem tauOp_of_mem_fixedChains {v : X →₀ ZMod p} (hv : v ∈ fixedChains G X p) :
    tauOp p g v = 0 := by
  simp [tauOp, permOp_of_mem_fixedChains g hv]

omit hg hG in
/-- `τ M ∩ F = 0`: a boundary `v − g v` vanishes at fixed points. -/
theorem range_tauOp_inf_fixedChains :
    LinearMap.range (tauOp (X := X) p g) ⊓ fixedChains G X p = ⊥ := by
  refine eq_bot_iff.mpr fun v ⟨⟨w, hw⟩, hv⟩ => ?_
  have hzero : ∀ x ∈ MulAction.fixedPoints G X, v x = 0 := fun x hx => by
    rw [← hw, tauOp, LinearMap.sub_apply, one_apply_eq_self, Finsupp.sub_apply,
      permOp_apply, (hx : ∀ h : G, h • x = x) g⁻¹, sub_self]
  rw [Submodule.mem_bot]
  ext x
  by_cases hx : x ∈ MulAction.fixedPoints G X
  · exact hzero x hx
  · exact Finsupp.notMem_support_iff.mp fun hs => hx ((mem_supported _ v).mp hv hs)

/-- `ker τ = σ M + F` (Bredon, p. 123: the kernel of `τ` on `𝔽_p[G]` is spanned by `σ`). -/
theorem ker_tauOp :
    LinearMap.ker (tauOp (X := X) p g) =
      LinearMap.range (tauOp p g ^ (p - 1)) ⊔ fixedChains G X p := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite G
  apply le_antisymm
  · intro v hv
    have hv' : permOp p g v = v := by
      have := LinearMap.mem_ker.mp hv
      rw [tauOp, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at this
      exact this.symm
    have hconst := apply_smul_of_permOp_eq hg hv'
    let rep : X → X := fun x => (Quotient.mk (MulAction.orbitRel G X) x).out
    have hrep : ∀ x, ∃ h : G, h • x = rep x := fun x => by
      obtain ⟨h, hh⟩ := Quotient.mk_out (s := MulAction.orbitRel G X) x
      exact ⟨h, hh⟩
    have hrep_smul : ∀ (h : G) x, rep (h • x) = rep x := fun h x => by
      simp only [rep]
      congr 1
      exact Quotient.sound ⟨h, rfl⟩
    let F : X → Prop := (· ∈ MulAction.fixedPoints G X)
    let y : X →₀ ZMod p := (v.filter fun x => ¬ F x).filter fun x => x = rep x
    have hσy : (tauOp p g ^ (p - 1)) y = v.filter fun x => ¬ F x := by
      ext x
      rw [tauOp_pow_pred_apply hg hG]
      by_cases hx : F x
      · have h0 : ∀ h : G, y (h • x) = 0 := fun h => by
          have hhx : h • x = x := (hx : ∀ h : G, h • x = x) h
          simp [y, Finsupp.filter_apply, hhx, hx]
        simp [h0, hx]
      · obtain ⟨h₀, hh₀⟩ := hrep x
        have hnF : ¬ F (h₀ • x) := fun hF => hx fun h => by
          have := hF (h₀ * h * h₀⁻¹)
          rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at this
        rw [Finset.sum_eq_single h₀]
        · have hcond : h₀ • x = rep (h₀ • x) := by rw [hrep_smul, hh₀]
          simp only [y, Finsupp.filter_apply]
          rw [ite_eq_left hcond, ite_eq_left hnF, ite_eq_left hx, hconst]
        · intro h _ hne
          have hne' : ¬ (h • x = rep (h • x)) := by
            rw [hrep_smul, ← hh₀]
            intro heq
            have hstab : h₀⁻¹ * h ∈ MulAction.stabilizer G x := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
            rw [stabilizer_eq_bot_of_notMem hG hx, Subgroup.mem_bot,
              inv_mul_eq_one] at hstab
            exact hne hstab.symm
          simp only [y, Finsupp.filter_apply, hne', ite_false]
        · simp
    have hdecomp := Finsupp.filter_add_filter_not v F
    rw [← hdecomp, add_comm]
    refine Submodule.add_mem_sup ⟨y, hσy⟩ ?_
    rw [fixedChains, mem_supported]
    intro x hx
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
    exact hx.2
  · refine sup_le ?_ fun v hv => tauOp_of_mem_fixedChains hv
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ',
      Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le,
      tauOp_pow_prime (pow_prime_eq_one hG), LinearMap.zero_apply]

/-- **The kernel of `τ^i`** (Bredon, proof of III.3.1): `ker τ^i = τ^{p−i} M + F` for
`1 ≤ i ≤ p − 1`. -/
theorem ker_tauOp_pow {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) :
    LinearMap.ker (tauOp (X := X) p g ^ i) =
      LinearMap.range (tauOp p g ^ (p - i)) ⊔ fixedChains G X p :=
  ker_pow_eq_of_nilpotent _ _ p (tauOp_pow_prime (pow_prime_eq_one hG))
    (fun _ hv => tauOp_of_mem_fixedChains hv) range_tauOp_inf_fixedChains
    (ker_tauOp hg hG) i hi hip

omit hg hG in
/-- `τ^j M ∩ F = 0` for `j ≥ 1`. -/
theorem range_tauOp_pow_inf_fixedChains {j : ℕ} (hj : 1 ≤ j) :
    LinearMap.range (tauOp (X := X) p g ^ j) ⊓ fixedChains G X p = ⊥ :=
  range_pow_inf_eq_bot _ _ range_tauOp_inf_fixedChains hj

/-- `ker τ ∩ τ^j M = σ M` for `1 ≤ j ≤ p − 1` (Bredon, p. 125, before (3.8)). -/
theorem ker_tauOp_inf_range_tauOp_pow {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p - 1) :
    LinearMap.ker (tauOp (X := X) p g) ⊓ LinearMap.range (tauOp p g ^ j) =
      LinearMap.range (tauOp p g ^ (p - 1)) :=
  ker_inf_range_pow_eq _ _ p (tauOp_pow_prime (pow_prime_eq_one hG))
    range_tauOp_inf_fixedChains (ker_tauOp hg hG) hj hjp

/-- `σ g' = σ` for every `g'` (Bredon, p. 124: `σ(∑ nᵢ gⁱ s) = (∑ nᵢ) σ(s)`). -/
theorem tauOp_pow_pred_permOp [Fintype G] (h : G) (v : X →₀ ZMod p) :
    (tauOp p g ^ (p - 1)) (permOp p h v) = (tauOp p g ^ (p - 1)) v := by
  ext x
  rw [tauOp_pow_pred_apply hg hG, tauOp_pow_pred_apply hg hG]
  simp_rw [permOp_apply, smul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ => rfl

/-- `σ` vanishes on chains supported on fixed points (`σ s = p s = 0` for a fixed simplex). -/
theorem tauOp_pow_pred_of_mem_fixedChains [Fintype G] {v : X →₀ ZMod p}
    (hv : v ∈ fixedChains G X p) : (tauOp p g ^ (p - 1)) v = 0 := by
  ext x
  rw [tauOp_pow_pred_apply hg hG, Finsupp.zero_apply]
  by_cases hx : x ∈ MulAction.fixedPoints G X
  · have hx' : ∀ h : G, h • x = x := hx
    simp_rw [hx']
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hG, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  · refine Finset.sum_eq_zero fun h _ => Finsupp.notMem_support_iff.mp fun hs => hx fun k => ?_
    have := (mem_supported _ v).mp hv hs (h * k * h⁻¹)
    rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at this

end Permutation

end TopComb.Smith
