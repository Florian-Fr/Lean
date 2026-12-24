module

public import TopComb.CechBorel.OddPrimeFixedPoint
public import TopComb.CechBorel.OddPrimeGysin

/-!
# The Gysin sequences for an odd prime

Let `G` be a group of prime order `p` with generator `g` that acts on `X`. Notation for this
docstring: `M = Ȟ_G^*(X; ℤ_p)`, `L = Ȟ_G^*(X; I)`, `H = Ȟ^*(X; ℤ_p)`, `D : M → L` and `D' : L → M`
are the connecting maps, `r : M → H`, `ι : L → H`, `π : H → L` and `τ : H → M` (the transfer) are
the other maps of the two Gysin sequences.

* `CechBorel.toCech_finiteTransfer`, `CechBorel.kernelToCech_diffToKernel`: `r τ` is the sum of the
  translations and `ι π = g^* − 1`;
* `CechBorel.finiteTransfer_eq_zero_of_eq`: for odd `p`, `τ(x) = 0` if `π(x) = D(w_a y)` with `a`
  odd;
* `CechBorel.restrict_fromKernelConnecting_ne_zero`: the class `D'(z)` does not vanish on the fixed
  point set if `ι(z) ≠ 0` and `z` has the highest degree in which `H` is not zero;
* `CechBorel.mem_of_lifts_of_lt`: classes that generate `H` in degrees less than `k` generate `M`
  in degrees less than `k`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

section Translations

variable [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [T2Space X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

include hg in
/-- **The transfer followed by the restriction to the fibre** is the sum of the translations. -/
theorem toCech_finiteTransfer [Fintype G] (n : ℕ) (x : PairGroup (ZMod p) X A n) :
    (toCech (G := G) A (Fp.{u} p) n).hom ((finiteTransfer p A hA n).hom x) =
      ∑ h : G, (smulCohomologyMap (Fp.{u} p) n hA h).hom x := by
  refine Eq.trans ?_ (altFibre_altCofibre_false (ZMod p) hg hA n x)
  rw [altFibre_false]
  rfl

/-- **The composite `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ_G(X, A; I) → Ȟⁿ(X, A; ℤ_p)`** is `g^* − 1`. -/
theorem kernelToCech_diffToKernel (n : ℕ) (x : PairGroup (ZMod p) X A n) :
    (kernelToCech p A hA n).hom ((diffToKernel (p := p) A hA hg n).hom x) =
      (smulCohomologyMap (Fp.{u} p) n hA g).hom x - x :=
  altFibre_altCofibre_true (ZMod p) hg hA n x

end Translations

section KernelSum

variable [Finite G]

/-- **The map `e : I → ℤ_p` with `e(gφ − φ) = ∑ φ`** for the kernel `I` of the sum
`(G → ℤ_p) → ℤ_p`. -/
theorem exists_kernelSum (hG : Nat.card G = p) {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∃ e : CoeffHom (MonoidHom.id G) (sumKernel.{u} p G) (trivialCoeff G (Fp.{u} p)),
      (sumCoeff.{u} p G).toLinearMap =
        e.toLinearMap ∘ₗ (diffCoeff.{u} (p := p) hg).toLinearMap := by
  have hex := coeffExact_const.{u} (p := p) hg
  obtain ⟨σ, hσ⟩ := (diffCoeff.{u} (p := p) hg).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hex.surjective)
  have hσ' : ∀ y, (diffCoeff.{u} (p := p) hg).toLinearMap (σ y) = y := LinearMap.congr_fun hσ
  have key : ∀ φ ψ, (diffCoeff.{u} (p := p) hg).toLinearMap φ =
      (diffCoeff.{u} (p := p) hg).toLinearMap ψ →
        (sumCoeff.{u} p G).toLinearMap φ = (sumCoeff.{u} p G).toLinearMap ψ := fun φ ψ h => by
    obtain ⟨a, ha⟩ := (hex.exact (φ - ψ)).1 ((map_sub _ _ _).trans (sub_eq_zero.2 h))
    exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      ((congrArg _ ha.symm).trans (sumCoeff_const hG a)))
  refine ⟨⟨(sumCoeff.{u} p G).toLinearMap ∘ₗ σ, fun h y => ?_⟩, LinearMap.ext fun φ => ?_⟩
  · refine (key _ (coinduced G (Fp.{u} p) h (σ y)) ((hσ' _).trans ?_)).trans
      ((sumCoeff.{u} p G).map_smul' h (σ y))
    exact (congrArg (sumKernel.{u} p G h) (hσ' y)).symm.trans
      ((diffCoeff.{u} (p := p) hg).map_smul' h (σ y)).symm
  · exact (key _ _ (hσ' _)).symm

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X} {M : ModuleCat.{u} (ZMod p)}
  {ρ : Representation (ZMod p) G M}

omit [Finite G] in
/-- **Maps of coefficients and products with classes of `BG`.** -/
theorem coeffCohomologyMap_rightPairing (φ : CoeffHom (MonoidHom.id G) ρ
    (trivialCoeff G (Fp.{u} p))) {i j n : ℕ} (h : i + j = n)
    (a : cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ ρ i) (x : HG p G A j) :
    (coeffCohomologyMap Set.univ A φ n).hom
        (cup (rightPairing ρ) Set.univ Set.subset_union_right h ((pullPoint X ρ i).hom a) x) =
      act Set.univ A (trivialCoeff G (Fp.{u} p)) h
        ((coeffCohomologyMap Set.univ ∅ φ i).hom a) x := by
  have e₁ : (coeffCohomologyMap Set.univ ∅ φ i).hom ((pullPoint X ρ i).hom a) =
      (fromPoint Set.univ i).hom ((coeffCohomologyMap Set.univ ∅ φ i).hom a) := by
    rw [← cohomologyInMap_eq_coeffCohomologyMap, ← cohomologyInMap_eq_coeffCohomologyMap]
    have h₁ := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
      (f := fun _ : X => PUnit.unit.{u + 1}) (f' := id) (A := Set.univ) (B := ∅) (A' := Set.univ)
      (B' := ∅) (A'' := Set.univ) (B'' := ∅) continuous_const (fun _ _ => rfl)
      continuous_id (fun _ _ => rfl) continuous_const
      (fun _ _ => rfl) (Set.subset_univ _) (Set.empty_subset _) subset_rfl subset_rfl
      (Set.subset_univ _) (Set.empty_subset _) φ (CoeffHom.id _) i
    have h₂ := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
      (f := (id : X → X)) (f' := fun _ : X => PUnit.unit.{u + 1}) (A := Set.univ) (B := ∅)
      (A' := Set.univ) (B' := ∅) (A'' := Set.univ) (B'' := ∅) continuous_id (fun _ _ => rfl)
      continuous_const (fun _ _ => rfl) continuous_const (fun _ _ => rfl) subset_rfl subset_rfl
      (Set.subset_univ _) (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _)
      (CoeffHom.id _) φ i
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₂.symm.trans h₁)) _
  have e₂ := cohomologyInMap_cup (α := MonoidHom.id G) (A := Set.univ) (A' := Set.univ)
    (B₃ := A) (B₃' := A) continuous_id (fun _ _ => rfl) (rightPairing _) (rightPairing ρ)
    Set.subset_union_right Set.subset_union_right (subset_refl _) (subset_refl (∅ : Set X))
    (subset_refl A) (subset_refl A) φ (CoeffHom.id _) φ
    (fun a (b : fieldCoeff.{0, u} (ZMod p)) => map_smul φ.toLinearMap b.down a) h
    ((pullPoint X ρ i).hom a) x
  rw [cohomologyInMap_id, cohomologyInMap_eq_coeffCohomologyMap,
    cohomologyInMap_eq_coeffCohomologyMap] at e₂
  refine e₂.trans ((congrArg (fun z => cup (rightPairing _) Set.univ Set.subset_union_right h z x)
    e₁).trans ?_)
  rw [act_apply, scalarPairing_eq_rightPairing]

omit [Finite G] in
/-- Two classes of odd degree in `H^*(BG; ℤ_p)` have the product zero for odd `p`. -/
theorem classifyingCup_eq_zero_of_odd (W : ClassifyingGenerators.{u} p G) (hG : Nat.card G = p)
    (hp : p ≠ 2) {a b n : ℕ} (h : a + b = n) (ha : Odd a) (hb : Odd b) (v : HBG.{u} p G a) :
    classifyingCup G (ZMod p) h v (W.w b) = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_HBG p hG a) (W.ne_zero a) v
  rw [map_smul, LinearMap.smul_apply, W.mul_odd h hp ha hb, smul_zero]

variable [ContinuousConstSMul G X] [T2Space X]

/-- **The transfer of a class `x` with `π(x) = D(w_a y)`, `a` odd, is zero** for odd `p`. -/
theorem finiteTransfer_eq_zero_of_eq (W : ClassifyingGenerators.{u} p G) (hG : Nat.card G = p)
    (hp : p ≠ 2) (hA : ∀ g : G, g • A ⊆ A) {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {n i a : ℕ} (h : a + i = n) (ha : Odd a) (y : HG p G A i) (x : PairGroup (ZMod p) X A (n + 1))
    (hx : (diffToKernel (p := p) A hA hg (n + 1)).hom x = (toKernelConnecting p A hA n).hom
      (act Set.univ A (trivialCoeff G (Fp.{u} p)) h (W.w a) y)) :
    (finiteTransfer p A hA (n + 1)).hom x = 0 := by
  obtain ⟨e, he⟩ := exists_kernelSum.{u} hG hg
  have h₁ : (finiteTransfer p A hA (n + 1)).hom x =
      (coeffCohomologyMap Set.univ A e (n + 1)).hom
        ((diffToKernel (p := p) A hA hg (n + 1)).hom x) :=
    (coeffCohomologyMap_comp_apply (diffCoeff.{u} (p := p) hg) e (sumCoeff.{u} p G) he (n + 1)
      _).symm
  rw [h₁, hx]
  generalize hy : act Set.univ A (trivialCoeff G (Fp.{u} p)) h (W.w a) y = y'
  have h₂ : (toKernelConnecting p A hA n).hom y' = cup (rightPairing _) Set.univ
      Set.subset_union_right (Nat.add_comm 1 n) ((pullPoint X (sumKernel.{u} p G) 1).hom
        ((toKernelConnecting (X := PUnit.{u + 1}) p ∅ smul_empty_subset 0).hom
          (classifyingOne.{u} G (ZMod p)))) y' := by
    refine Eq.symm ((cup_pullPoint_connecting (coeffExact_sum.{u} p G) hA (zero_add n)
      (Nat.add_comm 1 n) _ y').trans (congrArg _ ?_))
    refine Eq.trans ?_ (one_act y')
    rw [act_apply, scalarPairing_eq_rightPairing]
    rfl
  rw [h₂, coeffCohomologyMap_rightPairing, ← hy, act_act h (Nat.add_comm 1 n) rfl (by omega),
    classifyingCup_eq_zero_of_odd W hG hp rfl odd_one ha, map_zero, LinearMap.zero_apply]

end KernelSum

section Sequences

variable (hG : Nat.card G = p) {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A)

/-- **Classes in the highest degree.** Let `Ȟⁱ(X, A; ℤ_p) = 0` for `i > d`, and let `g^*` be the
identity in degree `d`. If the image of `z ∈ Ȟᵈ_G(X, A; I)` in `Ȟᵈ⁺¹_G(X, A; ℤ_p)` is annihilated
by a power of `t`, then the image of `z` in `Ȟᵈ(X, A; ℤ_p)` is zero. -/
theorem kernelToCech_eq_zero_of_tTorsion [Finite G] {d : ℕ}
    (hd : ∀ i > d, Subsingleton (PairGroup (ZMod p) X A i))
    (hπ : ∀ h : PairGroup (ZMod p) X A d,
      (kernelToCech p A hA d).hom ((diffToKernel (p := p) A hA hg d).hom h) = 0)
    {z : HK p G A d}
    (hz : TTorsion p hG g hg A ((fromKernelConnecting (p := p) A hA hg d).hom z)) :
    (kernelToCech p A hA d).hom z = 0 := by
  obtain ⟨h, rfl⟩ := (exact_diff_fromKernel p A hA hg d z).1
    (hz.eq_zero_of_large hG g hg hA hd (Nat.lt_succ_self d))
  exact hπ h

attribute [local instance] fixedAction in
include hG in
/-- **The image of a class in the highest degree does not vanish on the fixed point set.** -/
theorem restrict_fromKernelConnecting_ne_zero [Finite G] [ParacompactSpace X] (hX : Finitistic X)
    {d : ℕ} (hd : ∀ i > d, Subsingleton (PairGroup (ZMod p) X ∅ i))
    (hπ : ∀ h : PairGroup (ZMod p) X ∅ d, (kernelToCech p ∅ smul_empty_subset d).hom
      ((diffToKernel (p := p) (G := G) ∅ smul_empty_subset hg d).hom h) = 0)
    {z : HK p G (∅ : Set X) d} (hz : (kernelToCech p ∅ smul_empty_subset d).hom z ≠ 0) :
    pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
      val_smul_fixed (Set.empty_subset _) (d + 1)
        ((fromKernelConnecting (p := p) ∅ smul_empty_subset hg d).hom z) ≠ 0 := fun h =>
  hz (kernelToCech_eq_zero_of_tTorsion hG hg smul_empty_subset hd hπ
    (TTorsion.of_restrict_eq_zero hG hX hd g hg h))

include hG hA in
/-- **Generators in low degrees.** Let `S_j ⊆ Ȟʲ_G(X, A; ℤ_p)` be subspaces that are closed under
the products with the classes of `BG`, and let every class of `Ȟʲ(X, A; ℤ_p)` be the restriction of
an element of `S_j` for all `j < k`. Then `S_k` contains every class of `Ȟᵏ_G(X, A; ℤ_p)` that has
the same restriction as an element of `S_k`. -/
theorem mem_of_lifts_of_lt (S : ∀ j, Submodule (ZMod p) (HG p G A j))
    (hS : ∀ {a j n : ℕ} (h : a + j = n) (w : HBG.{u} p G a) (y : HG p G A j), y ∈ S j →
      act Set.univ A (trivialCoeff G (Fp.{u} p)) h w y ∈ S n) {k : ℕ}
    (h : ∀ j < k, ∀ x : PairGroup (ZMod p) X A j,
      ∃ y ∈ S j, (toCech (G := G) A (Fp.{u} p) j).hom y = x) (y : HG p G A k)
    (hy : ∃ y₁ ∈ S k, (toCech (G := G) A (Fp.{u} p) k).hom y₁ =
      (toCech (G := G) A (Fp.{u} p) k).hom y) : y ∈ S k := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  induction k using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨y₁, hy₁, e₁⟩ := hy
    have h0 : (toCech (G := G) A (Fp.{u} p) j).hom (y - y₁) = 0 := by
      rw [map_sub, e₁, sub_self]
    suffices y - y₁ ∈ S j from (Submodule.sub_mem_iff_left _ hy₁).1 this
    cases j with
    | zero =>
      rw [injective_toCech_zero p A hA (h0.trans (map_zero _).symm)]
      exact zero_mem _
    | succ j =>
      obtain ⟨z, hz⟩ := (exact_fromKernel_toCech p A hA hg j _).1 h0
      obtain ⟨y₂, hy₂, e₂⟩ := h j (by omega) ((kernelToCech p A hA j).hom z)
      have h1 : (kernelToCech p A hA j).hom
          (z - (coeffCohomologyMap Set.univ A (constKernel.{u} hG) j).hom y₂) = 0 := by
        rw [map_sub, kernelToCech_constKernel p A hA hG, e₂, sub_self]
      have h2 := sOne_act p A hA hG g hg j y₂
      have h3 := hS (Nat.add_comm 1 j) (sOne p hG g hg) y₂ hy₂
      rw [h2] at h3
      rw [← hz]
      refine (Submodule.sub_mem_iff_left _ h3).1 ?_
      rw [← map_sub]
      cases j with
      | zero =>
        rw [injective_kernelToCech_zero p A hA (h1.trans (map_zero _).symm), map_zero]
        exact zero_mem _
      | succ j =>
        obtain ⟨y₃, hy₃⟩ := (exact_toKernel_kernelToCech p A hA j _).1 h1
        rw [← hy₃, ← tTwo_act p A hA hG g hg j y₃]
        exact hS _ _ _ (ih j (by omega) (fun i hi => h i (by omega)) y₃ (h j (by omega) _))

/-- **Classes in degree zero that are fixed by `g` lift.** -/
theorem exists_lift_zero [Finite G] {x : PairGroup (ZMod p) X A 0}
    (hx : (kernelToCech p A hA 0).hom ((diffToKernel (p := p) A hA hg 0).hom x) = 0) :
    ∃ y, (toCech (G := G) A (Fp.{u} p) 0).hom y = x :=
  (exact_toCech_diff p A hA hg 0 x).1
    (injective_kernelToCech_zero p A hA (hx.trans (map_zero _).symm))

/-- **Classes that are fixed by `g`**: if `g^* x = x`, then `π(x) = D(y)` for a class `y` with
`t y = 0`. -/
theorem exists_connecting_eq [Finite G] {k : ℕ} {x : PairGroup (ZMod p) X A (k + 1)}
    (hx : (kernelToCech p A hA (k + 1)).hom ((diffToKernel (p := p) A hA hg (k + 1)).hom x) = 0) :
    ∃ y : HG p G A k, (toKernelConnecting p A hA k).hom y =
        (diffToKernel (p := p) A hA hg (k + 1)).hom x ∧
      act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 k) (tTwo p hG g hg) y = 0 := by
  obtain ⟨y, hy⟩ := (exact_toKernel_kernelToCech p A hA k _).1 hx
  refine ⟨y, hy, ?_⟩
  rw [tTwo_act p A hA hG g hg k y, hy]
  exact (exact_diff_fromKernel p A hA hg (k + 1)).apply_apply_eq_zero x

end Sequences

end TopComb.CechBorel
