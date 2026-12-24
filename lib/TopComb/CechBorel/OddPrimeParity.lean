module

public import TopComb.Cech.ClcInfinity
public import TopComb.CechBorel.OddPrimeTrivialAction

/-!
# Rank inequalities in degrees of one parity

Let `G` have odd prime order `p` and act on the finitistic space `X`, let `A ⊆ X` be closed and
invariant, and let `G` act trivially on `Ȟ^*(X, A; ℤ_p)`. Then for each `k`

`∑_{i ≥ 0} rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑_{i ≥ 0} rk Ȟ^{k+2i}(X, A; ℤ_p)`

(`CechBorel.tsum_rank_fixed_le_of_trivial_mod`). This is the conclusion of Theorem VII.2.2 of
Bredon, *Introduction to Compact Transformation Groups* (p. 376), under a hypothesis on the
cohomology with coefficients in `ℤ_p`.

**Proof.** Let `H = Ȟⁿ(X, A; ℤ)`, `σ = ∑_h h^*`, and let `H[p]` be the kernel of `p` on `H`. By the
coefficient sequences `G` acts trivially on `H / p H` and on `H[p]`. For such an action

* `x = p y` with `h x = x` for all `h` implies `σ y = x`: the map `h ↦ h y - y` is a homomorphism
  `G → H[p]`, and the sum of the values of a homomorphism on a group of odd order `p` is zero;
* `σ x = 0` implies `x ∈ (g - 1) H + H[p]`: the map `h ↦ h x - x` is a homomorphism
  `G → H / p (g - 1) H`, so `-p x = ∑_h (h x - x)` lies in `p (g - 1) H`.

These are the bounds `HasTateBounds` that are used in `CechBorel.HasTateBounds.tsum_rank_fixed_le`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech
open scoped Pointwise

universe u v

namespace TopComb

section Algebra

/-- **The sum of the values of a homomorphism** on a group of odd order with values in a group in
which they are killed by an odd number is zero. -/
theorem sum_hom_eq_zero {G E : Type*} [Group G] [Fintype G] [AddCommGroup E] (c : G → E)
    (hc : ∀ h k, c (h * k) = c h + c k) {p : ℕ} (hp : Odd p) (hpc : ∀ h, p • c h = 0) :
    ∑ h, c h = 0 := by
  have h1 : c 1 = 0 := by simpa using hc 1 1
  have hinv : ∀ h, c h⁻¹ = -c h := fun h =>
    eq_neg_of_add_eq_zero_left (by rw [← hc, inv_mul_cancel, h1])
  have h₁ : ∑ h, c h = -∑ h, c h := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.inv G) c]
    exact Finset.sum_congr rfl fun h _ => hinv h
  have h₂ : (2 : ℕ) • ∑ h, c h = 0 := by
    rw [two_nsmul]
    nth_rw 1 [h₁]
    exact neg_add_cancel _
  have h₃ : p • ∑ h, c h = 0 := by
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun h _ => hpc h
  obtain ⟨m, rfl⟩ := hp
  rwa [add_smul, one_smul, mul_comm, mul_smul, h₂, smul_zero, zero_add] at h₃

variable {G H : Type*} [Group G] [Fintype G] [AddCommGroup H] (T : G → H →+ H)
  (hmul : ∀ h k x, T (h * k) x = T k (T h x)) {p : ℕ} (hG : Fintype.card G = p) (hp : Odd p)

include hmul hG hp

/-- **Fixed elements that are divisible by `p`** are values of the sum over the group. -/
theorem sum_smul_eq_of_fixed (ht : ∀ h x, p • x = 0 → T h x = x) {x y : H} (hx : ∀ h, T h x = x)
    (hxy : p • y = x) : ∑ h, T h y = x := by
  have hpc : ∀ h, p • (T h y - y) = 0 := fun h => by
    rw [smul_sub, ← map_nsmul, hxy, hx, sub_self]
  have h := sum_hom_eq_zero (fun h => T h y - y) (fun h k => by
    have := ht k _ (hpc h)
    rw [map_sub, sub_eq_iff_eq_add] at this
    rw [hmul, this]
    abel) hp hpc
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hG, hxy, sub_eq_zero] at h

/-- **Elements with vanishing sum over the group** are sums of an element of `(g - 1) H` and an
element that is killed by `p`. -/
theorem exists_of_sum_smul_eq_zero (hd : ∀ h x, ∃ y, p • y = T h x - x) (S : AddSubgroup H)
    (hS : ∀ h x, T h x - x ∈ S) {x : H} (hx : ∑ h, T h x = 0) : ∃ a ∈ S, p • (x - a) = 0 := by
  let P : AddSubgroup H := S.map (nsmulAddMonoidHom p)
  have hP : ∀ h k z, T k (T h z - z) - (T h z - z) ∈ P := fun h k z => by
    obtain ⟨y, hy⟩ := hd h z
    rw [← hy, map_nsmul, ← smul_sub]
    exact ⟨_, hS k y, rfl⟩
  have h := sum_hom_eq_zero (fun h => (QuotientAddGroup.mk (T h x - x) : H ⧸ P)) (fun h k => by
    rw [← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq]
    have := hP h k x
    rw [map_sub] at this
    rw [hmul]
    convert this using 1
    abel) hp fun h => by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨_, hS h x, rfl⟩
  rw [← QuotientAddGroup.mk_sum, QuotientAddGroup.eq_zero_iff, Finset.sum_sub_distrib, hx,
    Finset.sum_const, Finset.card_univ, hG, zero_sub] at h
  obtain ⟨a, ha, h⟩ := h
  refine ⟨-a, S.neg_mem ha, ?_⟩
  have h' : p • a = -(p • x) := h
  rw [sub_neg_eq_add, smul_add, h', add_neg_cancel]

end Algebra

section Lengths

variable {Λ : Type v} [CommRing Λ] {M : Type*} [AddCommGroup M] [Module Λ M]
  {U V W : Submodule Λ M}

theorem relLength_le_of_inf_le (h : ∀ x ∈ V, x ∈ W → x ∈ U) :
    relLength U V ≤ relLength W ⊤ := by
  let f : (V ⧸ W.submoduleOf V) →ₗ[Λ] ((⊤ : Submodule Λ M) ⧸ W.submoduleOf ⊤) :=
    Submodule.mapQ _ _ (Submodule.inclusion le_top) fun _ h => h
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((Submodule.Quotient.mk_eq_zero (W.submoduleOf ⊤) (x := Submodule.inclusion le_top x)).1 hx)
  let q : (V ⧸ W.submoduleOf V) →ₗ[Λ] (V ⧸ U.submoduleOf V) :=
    Submodule.mapQ _ _ LinearMap.id fun x hx => h x.1 x.2 hx
  have hq : Function.Surjective q := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact (Module.length_le_of_surjective q hq).trans (Module.length_le_of_injective f hf)

theorem relLength_le_of_le_sup (hUV : U ≤ V) (h : ∀ x ∈ V, ∃ a ∈ U, x - a ∈ W) :
    relLength U V ≤ relLength ⊥ W := by
  rw [relLength_bot]
  let q : (V.submoduleOf W) →ₗ[Λ] (V ⧸ U.submoduleOf V) :=
    (U.submoduleOf V).mkQ ∘ₗ LinearMap.codRestrict V (W.subtype ∘ₗ (V.submoduleOf W).subtype)
      fun x => x.2
  have hq : Function.Surjective q := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, ha, hx⟩ := h x.1 x.2
    refine ⟨⟨⟨x.1 - a, hx⟩, V.sub_mem x.2 (hUV ha)⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    change x.1 - a - x.1 ∈ U
    rw [sub_sub_cancel_left]
    exact U.neg_mem ha
  exact (Module.length_le_of_surjective q hq).trans
    (Module.length_le_of_injective _ (Submodule.subtype_injective _))

end Lengths

namespace CechBorel

section Coefficients

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hT : ∀ (g : G) n, smulCohomologyMap (Fp.{u} p) n hA g = 𝟙 _)

include hT

theorem smulCohomologyMap_modCoeff_apply (g : G) (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A (modCoeff.{u} p) n) :
    (smulCohomologyMap (modCoeff.{u} p) n hA g).hom x = x := by
  obtain ⟨x, rfl⟩ := (modCohomologyIso (G := PUnit.{1}) p .rel A n).toLinearEquiv.surjective x
  have h := modCohomologyIso_naturality (G := PUnit.{1}) (k := .rel) (n := n) p
    (f := fun x : X => g • x) (continuous_const_smul g) (fun _ _ => rfl) (subset_preimage_smul hA g)
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  refine h'.symm.trans (congrArg (modCohomologyIso (G := PUnit.{1}) p .rel A n).hom.hom ?_)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hT g n)) x

/-- `G` acts trivially on `Ȟⁿ(X, A; ℤ) / p`. -/
theorem exists_nsmul_eq_smul_sub (g : G) (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A intCoeff.{u} n) :
    ∃ y, p • y = (smulCohomologyMap intCoeff.{u} n hA g).hom x - x := by
  obtain ⟨y, hy⟩ := (exact_coefficientMap_mul_reduction (G := PUnit.{1}) p .rel A n
    ((smulCohomologyMap intCoeff.{u} n hA g).hom x - x)).1 (by
      rw [map_sub, sub_eq_zero]
      have h := cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (n := n)
        (g := reductionCoeff.{u} p) (f := fun x : X => g • x) (continuous_const_smul g)
        (fun _ _ => rfl) (subset_preimage_smul hA g)
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x).trans
        (smulCohomologyMap_modCoeff_apply hA hT g n _))
  exact ⟨y, (coefficientMap_mul_apply p .rel A n y).symm.trans hy⟩

/-- `G` acts trivially on the kernel of `p` on `Ȟⁿ(X, A; ℤ)`. -/
theorem smulCohomologyMap_eq_of_nsmul_eq_zero (g : G) (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A intCoeff.{u} n) (hx : p • x = 0) :
    (smulCohomologyMap intCoeff.{u} n hA g).hom x = x := by
  have hx' := (coefficientMap_mul_apply p .rel A n x).trans hx
  cases n with
  | zero =>
    rw [injective_coefficientMap_mul_zero (G := PUnit.{1}) p .rel A (hx'.trans (map_zero _).symm),
      map_zero]
  | succ n =>
    obtain ⟨y, rfl⟩ := (exact_bockstein_coefficientMap_mul (G := PUnit.{1}) p .rel A n x).1 hx'
    have h := cohomologyMap_comp_bockstein (G := PUnit.{1}) (k := .rel) p
      (f := fun x : X => g • x) (continuous_const_smul g) (fun _ _ => rfl)
      (subset_preimage_smul hA g) n
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) y).symm.trans
      (congrArg _ (smulCohomologyMap_modCoeff_apply hA hT g n y))

end Coefficients

section Inequality

variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type} [Group G] (hG : Nat.card G = p)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hT : ∀ (g : G) n, smulCohomologyMap (Fp.{u} p) n hA g = 𝟙 _)

include hp hG hT in
/-- **The bounds of the length estimate** hold for `p` odd if the action on `Ȟ^*(X, A; ℤ_p)` is
trivial. -/
theorem hasTateBounds_of_trivial_mod [Finite G] {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    HasTateBounds p hg hA := fun b n => by
  let _ := Fintype.ofFinite G
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hcard : Fintype.card G = p := by rw [← Nat.card_eq_fintype_card, hG]
  let T : G → Cech.cohomology PUnit.{1} X A intCoeff.{u} n →+
      Cech.cohomology PUnit.{1} X A intCoeff.{u} n := fun h =>
    (smulCohomologyMap intCoeff.{u} n hA h).hom.toAddMonoidHom
  have hmul : ∀ h k x, T (h * k) x = T k (T h x) := fun h k x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (smulCohomologyMap_mul (M := intCoeff.{u}) (n := n) hA h k)) x
  have ht : ∀ h x, p • x = 0 → T h x = x := fun h x hx =>
    smulCohomologyMap_eq_of_nsmul_eq_zero hA hT h n x hx
  cases b with
  | false =>
    refine relLength_le_of_inf_le ?_
    rintro _ ⟨z, rfl⟩ ⟨y, hy⟩
    refine ⟨y, (altFibre_altCofibre_false ℤ hg hA n y).trans ?_⟩
    exact sum_smul_eq_of_fixed T hmul hcard hodd ht
      (fun h => by
        rw [altFibre_false]
        exact smulCohomologyMap_toCech (M := intCoeff.{u}) hA h n z) hy
  | true =>
    refine relLength_le_of_le_sup (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨z, rfl⟩
    let S := LinearMap.range ((altFibre ℤ G hA true n).hom ∘ₗ (altCofibre ℤ hg hA true n).hom)
    have hS₁ : ∀ x, T g x - x ∈ S := fun x => ⟨x, altFibre_altCofibre_true ℤ hg hA n x⟩
    have hS : ∀ h x, T h x - x ∈ S := fun h => by
      obtain ⟨m, rfl⟩ := (mem_powers_iff_mem_zpowers.2 (hg h))
      induction m with
      | zero =>
        intro x
        have : T (g ^ 0) x = x := by
          rw [pow_zero]
          exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
            (smulCohomologyMap_one (G := G) (M := intCoeff.{u}) (n := n) hA)) x
        dsimp only
        rw [this, sub_self]
        exact S.zero_mem
      | succ m ih =>
        intro x
        have := S.add_mem (hS₁ (T (g ^ m) x)) (ih x)
        dsimp only at this ⊢
        rwa [sub_add_sub_cancel, ← hmul, ← pow_succ] at this
    obtain ⟨a, ha, h⟩ := exists_of_sum_smul_eq_zero T hmul hcard hodd
      (fun h x => exists_nsmul_eq_smul_sub hA hT h n x) S.toAddSubgroup hS
      ((altFibre_altCofibre_false ℤ hg hA n _).symm.trans ((congrArg _
        ((exact_altFibre_altCofibre ℤ hg hA false n).apply_apply_eq_zero z)).trans (map_zero _)))
    exact ⟨a, ha, h⟩

variable [ParacompactSpace X] (hA' : IsClosed A) (hX : Cech.Finitistic X)

include hp hG hA' hX hT in
/-- **Ranks in degrees of one parity.** Let `G` be a group of odd prime order `p` that acts on the
finitistic space `X`, let `A ⊆ X` be closed and invariant, and let `G` act trivially on
`Ȟ^*(X, A; ℤ_p)`. Then for each `k`
`∑_{i ≥ 0} rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑_{i ≥ 0} rk Ȟ^{k+2i}(X, A; ℤ_p)`. -/
theorem tsum_rank_fixed_le_of_trivial_mod (k : ℕ) :
    ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) ≤
      ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (k + 2 * i)) := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact HasTateBounds.tsum_rank_fixed_le hG hA' hA hX hg
    (hasTateBounds_of_trivial_mod hp hG hA hT hg) k

end Inequality

end CechBorel

end TopComb
