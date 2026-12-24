module

public import TopComb.CechBorel.Gysin

@[expose] public section

/-!
# Freeness of the Čech–Borel cohomology over the cohomology of `BG`

Let `G` be a group of prime order `p` and `A` an invariant subset of a Hausdorff `G`-space `X`. If
every class of the fibre `Ȟ^*(X, A; ℤ_p)` lifts to `Ȟ_G^*(X, A; ℤ_p)`, then the products of the
lifts with the classes of `H^*(BG; ℤ_p)` give all classes, uniquely
(`CechBorel.bijective_of_lifts`): the group `Ȟ_G^*(X, A; ℤ_p)` is a free module over `H^*(BG; ℤ_p)`
on lifts of a basis of `Ȟ^*(X, A; ℤ_p)`. This is the case of the Leray–Hirsch theorem used by
Bredon, *Introduction to Compact Transformation Groups*, Section VII.1 (Theorem VII.1.4, p. 372),
for the bundle `X_G → BG`. For a trivial action every class lifts along the projection
`X × BG → X` (`CechBorel.bijective_trivialAction`).

The proof is by induction on the degree, simultaneously for the coefficients `ℤ_p` and `I`: the
classes of positive degree of `BG` are images under the two connecting maps, which are injective
if the restriction to the fibre is onto.
-/

noncomputable section

open CategoryTheory Finset TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Step

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R] {A : Set X} {M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- **The product with a class of the point with coefficients `ρ`**, as a map
`Ȟʳ_G(X, A; R) → Ȟⁿ_G(X, A; ρ)`. -/
def rightAct {M : ModuleCat.{max u v} R} (A : Set X) (ρ : Representation R G M) {m r n : ℕ}
    (h : m + r = n) (a : cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ ρ m) :
    cohomology (G := G) A (trivialCoeff G (fieldCoeff.{v, u} R)) r →ₗ[R]
      cohomology (G := G) A ρ n :=
  cup (rightPairing ρ) Set.univ Set.subset_union_right h ((pullPoint X ρ m).hom a)

/-- With untwisted coefficients it is the action of `H^*(BG)`. -/
theorem rightAct_trivialCoeff {m r n : ℕ} (h : m + r = n) (a : classifyingCohomology.{u} G R m)
    (x : cohomology (G := G) A (trivialCoeff G (fieldCoeff.{v, u} R)) r) :
    rightAct A (trivialCoeff G (fieldCoeff.{v, u} R)) h a x =
      act Set.univ A (trivialCoeff G (fieldCoeff.{v, u} R)) h a x := by
  rw [act_apply, scalarPairing_eq_rightPairing]
  rfl

variable {M : ModuleCat.{max u v} R} {ρ : Representation R G M} {E : ℕ → Type (max u v)}
  [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]

/-- **The sum of the products with lifts**: `(xᵢ) ↦ ∑ᵢ v_{n−i} · lᵢ(xᵢ)`. -/
def liftSum (v : ∀ m, cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ ρ m)
    (l : ∀ i, E i →ₗ[R] cohomology (G := G) A (trivialCoeff G (fieldCoeff.{v, u} R)) i) (n : ℕ) :
    (∀ i : Fin (n + 1), E i) →ₗ[R] cohomology (G := G) A ρ n :=
  ∑ i : Fin (n + 1), rightAct A ρ (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (v (n - i)) ∘ₗ
    l i ∘ₗ LinearMap.proj i

theorem liftSum_apply (v : ∀ m, cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ ρ m)
    (l : ∀ i, E i →ₗ[R] cohomology (G := G) A (trivialCoeff G (fieldCoeff.{v, u} R)) i) (n : ℕ)
    (x : ∀ i : Fin (n + 1), E i) : liftSum v l n x =
      ∑ i : Fin (n + 1), rightAct A ρ (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (v (n - i))
        (l i (x i)) :=
  LinearMap.sum_apply _ _ _

variable {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {ρ₃ : Representation R G M₃}
  {i : CoeffHom (MonoidHom.id G) ρ₁ ρ₂} {q : CoeffHom (MonoidHom.id G) ρ₂ ρ₃}

/-- **The induction step**: if the classes `u_{m+1}` are the connecting images of the classes
`v_m`, the connecting map is injective in degree `n` and `u₀ · l(x)` lifts `x` up to an
isomorphism, bijectivity of the sum passes from `v` in degree `n` to `u` in degree `n + 1`. -/
theorem bijective_liftSum_succ (e : CoeffExact i q) (hA : ∀ g : G, g • A ⊆ A)
    {v : ∀ m, cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ ρ₃ m}
    {w : ∀ m, cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ ρ₁ m}
    (hw : ∀ m, w (m + 1) = (coeffCohomologyConnecting Set.univ ∅ e (fun _ => Set.subset_univ _)
      smul_empty_subset m).hom (v m))
    (l : ∀ i, E i →ₗ[R] cohomology (G := G) A (trivialCoeff G (fieldCoeff.{v, u} R)) i) {n : ℕ}
    (hδ : Function.Injective
      (coeffCohomologyConnecting Set.univ A e (fun _ => Set.subset_univ _) hA n).hom)
    (c : cohomology (G := G) A ρ₁ (n + 1) →ₗ[R] E (n + 1)) (hc : Function.Exact
      (coeffCohomologyConnecting Set.univ A e (fun _ => Set.subset_univ _) hA n).hom c)
    (h₀ : Function.Bijective fun x =>
      c (rightAct A ρ₁ (Nat.zero_add (n + 1)) (w 0) (l (n + 1) x)))
    (ih : Function.Bijective (liftSum v l n)) : Function.Bijective (liftSum w l (n + 1)) := by
  have hcongr : ∀ {m m' r s : ℕ} (hm : m = m') (h : m + r = s) (h' : m' + r = s),
      rightAct A ρ₁ h (w m) = rightAct A ρ₁ h' (w m') := by
    rintro m _ r s rfl h h'
    rfl
  have key : ∀ x, liftSum w l (n + 1) x =
      (coeffCohomologyConnecting Set.univ A e (fun _ => Set.subset_univ _) hA n).hom
        (liftSum v l n fun i => x i.castSucc) +
      rightAct A ρ₁ (Nat.zero_add (n + 1)) (w 0) (l (n + 1) (x (Fin.last (n + 1)))) := by
    intro x
    rw [liftSum_apply, Fin.sum_univ_castSucc, liftSum_apply, map_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (LinearMap.congr_fun (hcongr (Nat.sub_self _) _ _) _)
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
    refine (LinearMap.congr_fun (hcongr (Nat.succ_sub hi) _
      (by have := hi; omega : (n - i + 1) + (i : ℕ) = n + 1)) _).trans ?_
    rw [hw]
    exact cup_pullPoint_connecting e hA (Nat.sub_add_cancel hi) _ (v (n - i)) (l i (x i.castSucc))
  have hcδ := fun y => hc.apply_apply_eq_zero y
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · rw [key] at hx
    have h₁ : x (Fin.last (n + 1)) = 0 := h₀.1 (by
      have h := congrArg c hx
      rw [map_add, hcδ, zero_add] at h
      exact h.trans (by simp))
    rw [h₁, map_zero, map_zero, add_zero] at hx
    have h₂ := ih.1 ((hδ (hx.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact funext fun i => Fin.lastCases h₁ (fun i => congrFun h₂ i) i
  · obtain ⟨a, ha⟩ := h₀.2 (c y)
    obtain ⟨z, hz⟩ := (hc (y - rightAct A ρ₁ (Nat.zero_add (n + 1)) (w 0) (l (n + 1) a))).1 (by
      rw [map_sub, sub_eq_zero]
      exact ha.symm)
    obtain ⟨b, rfl⟩ := ih.2 z
    refine ⟨Fin.snoc (α := fun i : Fin (n + 2) => E i) b a, (key _).trans ?_⟩
    rw [Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    exact (congrArg (· + _) hz).trans (sub_add_cancel _ _)

end Step

section Prime

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] (A : Set X)

/-- **Totally nonhomologous to zero**: the restriction to the fibre
`Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ(X, A; ℤ_p)` is onto for all `n` (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.1, p. 373). -/
def TotallyNonhomologous : Prop :=
  ∀ n, Function.Surjective (toCech (G := G) A (Fp.{u} p) n).hom

section Lifts

variable [T2Space X] [ContinuousConstSMul G X]

omit [T2Space X] [ContinuousConstSMul G X] in
/-- The product with a nonzero class of `H⁰(BG; ℤ_p)` restricts to the fibre as a nonzero
multiple. -/
theorem exists_toCech_rightAct_zero (hG : Nat.card G = p) (a : HBG.{u} p G 0) (ha : a ≠ 0) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ (r : ℕ) (x : HG p G A r), (toCech (G := G) A (Fp.{u} p) r).hom
      (rightAct A (trivialCoeff G (Fp.{u} p)) (zero_add r) a x) =
        c • (toCech (G := G) A (Fp.{u} p) r).hom x := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_HBG p hG 0)
    (classifyingOne_ne_zero.{u} (G := G) p) a
  refine ⟨c, fun h => ha (by rw [h, zero_smul]), fun r x => ?_⟩
  rw [rightAct_trivialCoeff, map_smul, LinearMap.smul_apply, one_act, map_smul]

/-- The product with a nonzero class of `H⁰(BG; I)` restricts to the fibre as a nonzero
multiple. -/
theorem exists_kernelToCech_rightAct_zero [Finite G] (hG : Nat.card G = p)
    (hA : ∀ g : G, g • A ⊆ A) (a : HK (X := PUnit.{u + 1}) p G ∅ 0) (ha : a ≠ 0) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ (r : ℕ) (x : HG p G A r), (kernelToCech p A hA r).hom
      (rightAct A (sumKernel.{u} p G) (zero_add r) a x) =
        c • (toCech (G := G) A (Fp.{u} p) r).hom x := by
  have h₁ : (coeffCohomologyMap Set.univ ∅ (constKernel.{u} hG) 0).hom
      (classifyingOne.{u} G (ZMod p)) ≠ 0 := fun h => by
    have h₂ := (kernelToCech_constKernel p ∅ smul_empty_subset hG _).symm.trans
      ((congrArg _ h).trans (map_zero (kernelToCech p ∅ smul_empty_subset 0).hom))
    exact classifyingOne_ne_zero p (injective_toCech_zero (G := G) p ∅ smul_empty_subset
      (h₂.trans (map_zero _).symm))
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_HBG_and hG 0).2 h₁ a
  refine ⟨c, fun h => ha (by rw [h, zero_smul]), fun r x => ?_⟩
  have e : rightAct A (sumKernel.{u} p G) (zero_add r) (c • (coeffCohomologyMap Set.univ ∅
      (constKernel.{u} hG) 0).hom (classifyingOne.{u} G (ZMod p))) x =
        c • (coeffCohomologyMap Set.univ A (constKernel.{u} hG) r).hom x := by
    rw [rightAct, map_smul, map_smul, LinearMap.smul_apply]
    exact congrArg (c • ·) (cup_pullPoint_coeffMap (constKernel.{u} hG) x)
  rw [e, map_smul, kernelToCech_constKernel]

variable (hG : Nat.card G = p)

include hG in
/-- `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ⁺¹_G(X, A; I)` is injective if every class of `Ȟⁿ(X, A; ℤ_p)` lifts. -/
theorem injective_toKernelConnecting [Finite G] (hA : ∀ g : G, g • A ⊆ A) {n : ℕ}
    (h : Function.Surjective (toCech (G := G) A (Fp.{u} p) n).hom) :
    Function.Injective (toKernelConnecting (G := G) p A hA n).hom :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨z, rfl⟩ := (exact_transfer_toKernel p A hA n x).1 hx
    obtain ⟨y, rfl⟩ := h z
    exact transfer_toCech p A hA hG y

/-- `Ȟⁿ_G(X, A; I) → Ȟⁿ⁺¹_G(X, A; ℤ_p)` is injective if every class of `Ȟⁿ(X, A; ℤ_p)` lifts. -/
theorem injective_fromKernelConnecting [Finite G] (hA : ∀ g : G, g • A ⊆ A) {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {n : ℕ}
    (h : Function.Surjective (toCech (G := G) A (Fp.{u} p) n).hom) :
    Function.Injective (fromKernelConnecting (p := p) A hA hg n).hom :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨z, rfl⟩ := (exact_diff_fromKernel p A hA hg n x).1 hx
    obtain ⟨y, rfl⟩ := h z
    exact (exact_toCech_diff p A hA hg n).apply_apply_eq_zero y

/-- **The product with `t` is injective** if all classes of the fibre lift. -/
theorem injective_t_of_totallyNonhomologous (hA : ∀ g : G, g • A ⊆ A) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hT : TotallyNonhomologous (G := G) p A) (n : ℕ) :
    Function.Injective
      (act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 n) (tTwo p hG g hg)) := by
  have := finite_of_card hG
  exact (congrArg Function.Injective (funext fun x => (tTwo_act p A hA hG g hg n x).symm)).mp
    ((injective_fromKernelConnecting p A hA hg (hT (n + 1))).comp
      (injective_toKernelConnecting p A hG hA (hT n)))

variable (l : ∀ i, Cech.cohomology PUnit.{1} X A (Fp.{u} p) i →ₗ[ZMod p] HG p G A i)
  (hl : ∀ i x, (toCech (G := G) A (Fp.{u} p) i).hom (l i x) = x)

include hG hl in
/-- **Freeness over `H^*(BG)`, for the coefficients `ℤ_p` and `I`.** -/
theorem bijective_liftSum [Finite G] (hA : ∀ g : G, g • A ⊆ A) (n : ℕ) :
    (∀ v : ∀ m, HBG.{u} p G m, (∀ m, v m ≠ 0) → Function.Bijective (liftSum v l n)) ∧
      ∀ v : ∀ m, HK (X := PUnit.{u + 1}) p G ∅ m, (∀ m, v m ≠ 0) →
        Function.Bijective (liftSum v l n) := by
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hK : ∀ (a : HBG.{u} p G 0), a ≠ 0 → ∀ r, Function.Bijective fun x =>
      (toCech (G := G) A (Fp.{u} p) r).hom
        (rightAct A (trivialCoeff G (Fp.{u} p)) (zero_add r) a (l r x)) := fun a ha r => by
    obtain ⟨c, hc, h⟩ := exists_toCech_rightAct_zero p A hG a ha
    simp only [h, hl]
    exact MulAction.bijective (Units.mk0 c hc)
  have hJ : ∀ (a : HK (X := PUnit.{u + 1}) p G ∅ 0), a ≠ 0 → ∀ r, Function.Bijective fun x =>
      (kernelToCech p A hA r).hom
        (rightAct A (sumKernel.{u} p G) (zero_add r) a (l r x)) := fun a ha r => by
    obtain ⟨c, hc, h⟩ := exists_kernelToCech_rightAct_zero p A hG hA a ha
    simp only [h, hl]
    exact MulAction.bijective (Units.mk0 c hc)
  have hz : ∀ {N : Type u} [AddCommGroup N] [Module (ZMod p) N]
      (f : Cech.cohomology PUnit.{1} X A (Fp.{u} p) 0 →ₗ[ZMod p] N)
      (c : N →ₗ[ZMod p] Cech.cohomology PUnit.{1} X A (Fp.{u} p) 0), Function.Injective c →
        Function.Bijective (fun x => c (f x)) → Function.Bijective f := fun f c hc h =>
    ⟨Function.Injective.of_comp (f := c) h.1, fun y =>
      let ⟨x, hx⟩ := h.2 (c y)
      ⟨x, hc hx⟩⟩
  have hu := (Equiv.piUnique fun i : Fin 1 =>
    (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i : Type u)).bijective
  induction n with
  | zero =>
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · refine (congrArg Function.Bijective (funext fun x => ?_)).mp
        ((hz (rightAct A _ (zero_add 0) (v 0) ∘ₗ l 0) _ (injective_toCech_zero p A hA)
          (hK _ (hv 0) 0)).comp hu)
      exact ((liftSum_apply v l 0 x).trans (Fin.sum_univ_one _)).symm
    · refine (congrArg Function.Bijective (funext fun x => ?_)).mp
        ((hz (rightAct A _ (zero_add 0) (v 0) ∘ₗ l 0) _ (injective_kernelToCech_zero p A hA)
          (hJ _ (hv 0) 0)).comp hu)
      exact ((liftSum_apply v l 0 x).trans (Fin.sum_univ_one _)).symm
  | succ n ih =>
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · choose w hw using fun m => (bijective_fromKernelConnecting_point hg m).2 (v (m + 1))
      refine bijective_liftSum_succ (coeffExact_const.{u} (p := p) hg) hA
        (fun m => (hw m).symm) l (injective_fromKernelConnecting p A hA hg fun x => ⟨_, hl n x⟩) _
        (exact_fromKernel_toCech p A hA hg n) (hK _ (hv 0) _)
        (ih.2 w fun m h => hv (m + 1) ((hw m).symm.trans ((congrArg _ h).trans (map_zero _))))
    · choose w hw using fun m => (bijective_toKernelConnecting_point hG m).2 (v (m + 1))
      refine bijective_liftSum_succ (coeffExact_sum.{u} p G) hA
        (fun m => (hw m).symm) l (injective_toKernelConnecting p A hG hA fun x => ⟨_, hl n x⟩) _
        (exact_toKernel_kernelToCech p A hA n) (hJ _ (hv 0) _)
        (ih.1 w fun m h => hv (m + 1) ((hw m).symm.trans ((congrArg _ h).trans (map_zero _))))

include hG hl in
/-- **Freeness over `H^*(BG)`** (Bredon, *Introduction to Compact Transformation Groups*, Theorem
VII.1.4, p. 372, for the bundle `X_G → BG`): if `l` lifts the classes of the fibre, every class of
`Ȟⁿ_G(X, A; ℤ_p)` is `∑_{i ≤ n} w_{n−i} · l(xᵢ)` for unique `xᵢ ∈ Ȟⁱ(X, A; ℤ_p)`, where `w_m` are
generators of `Hᵐ(BG; ℤ_p) ≅ ℤ_p`. -/
theorem bijective_of_lifts (hA : ∀ g : G, g • A ⊆ A)
    (w : ∀ n, HBG.{u} p G n) (hw : ∀ n, w n ≠ 0) (n : ℕ) :
    Function.Bijective fun x : ∀ i : Fin (n + 1), Cech.cohomology PUnit.{1} X A (Fp.{u} p) i =>
      ∑ i : Fin (n + 1), act Set.univ A (trivialCoeff G (Fp.{u} p))
        (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (w (n - i)) (l i (x i)) := by
  have := finite_of_card hG
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    ((bijective_liftSum p A hG l hl hA n).1 w hw)
  exact (liftSum_apply _ _ _ _).trans (Finset.sum_congr rfl fun i _ => rightAct_trivialCoeff _ _ _)

end Lifts

section TrivialAction

/-- **The map along the projection of a space with trivial action**,
`Ȟⁿ(X, A; ℤ_p) → Ȟⁿ_G(X, A; ℤ_p)`, induced by `X × BG → X`. -/
def fromBase (hX : ∀ (g : G) (x : X), g • x = x) (n : ℕ) :
    Cech.cohomology PUnit.{1} X A (Fp.{u} p) n ⟶ HG p G A n :=
  (trivialGroupIso A (Fp.{u} p) n).inv ≫ cohomologyInMap (1 : G →* PUnit.{1}) (f := id)
    continuous_id (fun g x => hX g x) subset_rfl subset_rfl (CoeffHom.ofTrivial _ LinearMap.id) n

/-- The classes of the base restrict to themselves on the fibre. -/
theorem toCech_fromBase {p : ℕ} [Fact p.Prime] {A : Set X}
    (hX : ∀ (g : G) (x : X), g • x = x) (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A (Fp.{u} p) n) :
    (toCech (G := G) A (Fp.{u} p) n).hom ((fromBase p A hX n).hom x) = x := by
  have h := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := (1 : G →* PUnit.{1}))
    (f := (id : X → X)) (f' := (id : X → X)) (A := Set.univ) (B := A) (A' := Set.univ) (B' := A)
    (A'' := Set.univ) (B'' := A) continuous_id (fun _ x => (one_smul G x).symm) continuous_id
    (fun g x => hX g x) continuous_id (fun _ _ => rfl) subset_rfl subset_rfl subset_rfl subset_rfl
    subset_rfl subset_rfl (CoeffHom.ofTrivial _ (LinearMap.id : Fp.{u} p →ₗ[ZMod p] Fp.{u} p))
    (CoeffHom.ofTrivial _ LinearMap.id) n
  have h' := h.symm.trans (cohomologyInMap_id (G := PUnit.{1}) (X := X) (A := Set.univ) (B := A)
    (ρ := trivialCoeff PUnit.{1} (Fp.{u} p)) continuous_id (fun _ _ => rfl) subset_rfl subset_rfl
    n)
  have e : fromBase p A hX n ≫ toCech (G := G) A (Fp.{u} p) n = 𝟙 _ := by
    rw [fromBase, toCech, Category.assoc]
    refine (Iso.inv_comp_eq _).2 ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ _) h').trans (Category.id_comp _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- **The Čech–Borel cohomology of a trivial action**: `Ȟ_G^*(X, A; ℤ_p) ≅ H^*(BG; ℤ_p) ⊗
Ȟ^*(X, A; ℤ_p)`, in the form that every class of degree `n` is `∑_{i ≤ n} w_{n−i} · xᵢ` for unique
`xᵢ ∈ Ȟⁱ(X, A; ℤ_p)`, where `w_m` are generators of `Hᵐ(BG; ℤ_p)`. -/
theorem bijective_trivialAction [T2Space X] (hG : Nat.card G = p)
    (hX : ∀ (g : G) (x : X), g • x = x) (w : ∀ n, HBG.{u} p G n) (hw : ∀ n, w n ≠ 0) (n : ℕ) :
    Function.Bijective fun x : ∀ i : Fin (n + 1), Cech.cohomology PUnit.{1} X A (Fp.{u} p) i =>
      ∑ i : Fin (n + 1), act Set.univ A (trivialCoeff G (Fp.{u} p))
        (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (w (n - i))
        ((fromBase p A hX i).hom (x i)) := by
  have : ContinuousConstSMul G X := ⟨fun g => continuous_id.congr fun x => (hX g x).symm⟩
  refine bijective_of_lifts p A hG (fun i => (fromBase p A hX i).hom) (toCech_fromBase hX) ?_ w hw n
  rintro g _ ⟨x, hx, rfl⟩
  change g • x ∈ A
  rw [hX g x]
  exact hx

end TrivialAction

end Prime

end TopComb.CechBorel
