module

public import TopComb.CechBorel.FixedPointModules.OrderTwoEvaluation
public import TopComb.CechBorel.FixedPointModules.InvariantClasses
public import TopComb.CechBorel.FixedPointModules.QuaternionCentre
public import TopComb.CechBorel.FixedPointModules.SignTransfer

/-!
# Periodicity of the Borel cohomology in high degrees

Let `C` be the group of order two, `ι : C → G` a homomorphism and `u ∈ H⁴(BG; 𝔽₂)`. The pair
`(G, u)` has periodicity in high degrees relative to `ι`
(`TopComb.FixedPointModules.HighPeriodic`) if for every pair `(X, A)` of `G`-spaces on which `C`
acts trivially, and with `Hⁱ(X, A; 𝔽₂) = 0` for `i > N`, the product with `u` is bijective on
`Hⁿ_G(X, A; 𝔽₂)` for `n > N`.

* `TopComb.FixedPointModules.highPeriodic_of_bijective`: this holds if `ι` is an isomorphism and
  `ι^* u ≠ 0`.
* `TopComb.FixedPointModules.HighPeriodic.of_ker`: it holds for `G` if it holds for the kernel of a
  surjective character `χ : G → {1, -1}` with nilpotent characteristic class and with
  `χ(ι(C)) = 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg)
open CyclicPairs RelativeDouble

variable {G : Type} [Group G]

/-- **Periodicity in high degrees**: for every pair `(X, A)` of `G`-spaces with trivial action of
`ι(C)` and with `Hⁱ(X, A; 𝔽₂) = 0` for `i > N`, the product with `u ∈ H⁴(BG; 𝔽₂)` is a bijection
`Hⁿ_G(X, A; 𝔽₂) → Hⁿ⁺⁴_G(X, A; 𝔽₂)` for all `n > N`. -/
def HighPeriodic (ι : Cg 2 →* G)
    (u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (A : SubMulAction G X), (∀ (a : Cg 2) (x : X), ι a • x = x) →
    ∀ N : ℕ, (∀ i, N < i → Subsingleton (PlainGroup (ZMod 2) A i)) →
      ∀ n, N < n → Function.Bijective (baseCup (K := ZMod 2) A (add_comm 4 n) u)

/-! ### Transport along induced spaces -/

/-- The product with a class on the cohomology of a pair is bijective if the product with its
restriction is bijective on the cohomology of a pair from which it is induced. -/
theorem InducedSpace.bijective_baseCup {H X Y : Type} [Group H] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction H X] [MulAction G Y] [ContinuousConstSMul H X]
    [ContinuousConstSMul G Y] (I : InducedSpace H G X Y) {A : SubMulAction H X}
    {B : SubMulAction G Y} (hAB : ∀ x, I.map x ∈ B ↔ x ∈ A) {p q n : ℕ} (h : p + q = n)
    (b : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) p)
    (hb : Function.Bijective (baseCup A h
      (cohomologyMap (TopCat.ofHom I.hom.classifyingSpaceMap) p b))) :
    Function.Bijective (baseCup (K := ZMod 2) B h b) := by
  have h₁ : PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (I.pairMap hAB) n ∘
      baseCup B h b = baseCup A h (cohomologyMap (TopCat.ofHom I.hom.classifyingSpaceMap) p b) ∘
        PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (I.pairMap hAB) q :=
    funext fun x ↦ I.rel_baseCup hAB h b x
  refine ((I.bijective_rel hAB (ZMod 2) n).of_comp_iff' _).1 ?_
  rw [h₁]
  exact hb.comp (I.bijective_rel hAB (ZMod 2) q)

/-! ### The group of order two -/

section OrderTwo

variable {F : Type} [TopologicalSpace F] [MulAction (Cg 2) F] [ContinuousConstSMul (Cg 2) F]

/-- **The group of order two.** For a trivial action the product with a nonzero class of degree four
is bijective in high degrees. -/
theorem bijective_baseCup_orderTwo (hF : ∀ (g : Cg 2) (x : F), g • x = x)
    (B : SubMulAction (Cg 2) F)
    {u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace (Cg 2))) 4} (hu : u ≠ 0) {N : ℕ}
    (hN : ∀ i, N < i → Subsingleton (PlainGroup (ZMod 2) B i)) {n : ℕ} (hn : N < n) :
    Function.Bijective (baseCup (K := ZMod 2) B (add_comm 4 n) u) := by
  let E := pairEvaluation 2 orderTwoT_ne orderTwoS_ne hF B
  have hη : BorelCyclicDegrees.eta 2 orderTwoT_ne orderTwoS_ne 4 u = 1 :=
    (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ fun h ↦
      hu (eta_two_injective orderTwoT_ne orderTwoS_ne 4 (h.trans (map_zero _).symm))
  have key (x : PairCohomology.Group (ZMod 2) (borelPair B) n) :
      E (PairCohomology.of (n + 4) (baseCup B (add_comm 4 n) u x)) = E (PairCohomology.of n x) := by
    refine (congrArg E (pairAction_of_eq (ZMod 2) B (add_comm 4 n) u x)).symm.trans ?_
    refine (pairEvaluation_classAction 2 orderTwoT_ne orderTwoS_ne hF B u _).trans ?_
    rw [hη, one_smul]
  constructor
  · refine (injective_iff_map_eq_zero (PairCohomology.cup (P := borelPair B) (add_comm 4 n)
      (cohomologyMap (TopCat.ofHom (borelBaseProj (Cg 2) F)) 4 u))).2 fun x hx ↦ ?_
    refine pairEvaluation_injective_degree orderTwoT_ne orderTwoS_ne hF B x ((key x).symm.trans ?_)
    exact (congrArg (fun z ↦ E (PairCohomology.of (n + 4) z)) hx).trans
      ((congrArg E (map_zero _)).trans (map_zero E))
  · intro z
    let y : PlainTotal 2 B := E (PairCohomology.of (n + 4) z)
    have h (i : ℕ) : ∃ x : PairCohomology.Group (ZMod 2) (borelPair B) n,
        E (PairCohomology.of n x) = PairCohomology.of i (y i) := by
      by_cases hi : N < i
      · refine ⟨0, ?_⟩
        rw [(hN i hi).elim (y i) 0, map_zero, map_zero, map_zero]
      · exact exists_pairEvaluation_eq orderTwoT_ne orderTwoS_ne hF B (by omega) (y i)
    choose x hx using h
    have h₁ : E (PairCohomology.of n (∑ i ∈ Finset.range (N + 1), x i)) = y := by
      rw [map_sum, map_sum, Finset.sum_congr rfl fun i _ ↦ hx i]
      refine DirectSum.ext_component (ZMod 2) fun j ↦ ?_
      by_cases hj : N < j
      · exact (hN j hj).elim _ _
      · refine (DirectSum.sum_apply (β := PlainGroup (ZMod 2) B) _ _ j).trans ?_
        refine (Finset.sum_eq_single j (fun i _ hij ↦ DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij))
          fun h ↦ absurd (Finset.mem_range.2 (by omega)) h).trans ?_
        exact DirectSum.of_eq_same _ _
    refine ⟨∑ i ∈ Finset.range (N + 1), x i, sub_eq_zero.1 ?_⟩
    refine pairEvaluation_injective_degree orderTwoT_ne orderTwoS_ne hF B _ ?_
    refine (congrArg E (map_sub _ _ _)).trans ((map_sub E _ _).trans (sub_eq_zero.2 ?_))
    exact (key _).trans h₁

/-- **Periodicity in high degrees for an isomorphism** `ι : C → G` and a class `u` with
`ι^* u ≠ 0`. -/
theorem highPeriodic_of_bijective {ι : Cg 2 →* G} (hι : Function.Bijective ι)
    {u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4}
    (hu : cohomologyMap (TopCat.ofHom ι.classifyingSpaceMap) 4 u ≠ 0) : HighPeriodic ι u := by
  intro X _ _ _ A hX N hN n hn
  have : ContinuousConstSMul (Cg 2) (Along ι X) := inferInstance
  let I : InducedSpace (Cg 2) G (Along ι X) X :=
    { hom := ι
      injective := hι.1
      map := ⟨fun x ↦ x, continuous_id⟩
      isOpenEmbedding := IsOpenEmbedding.id
      map_smul := fun _ _ ↦ rfl
      exists_smul := fun y ↦ ⟨1, y, one_smul G y⟩
      mem_range := fun g _ _ _ ↦ hι.2 g }
  have h := @bijective_baseCup_orderTwo (Along ι X) _ _ this hX (alongPart ι A) _ hu
    _ hN _ hn
  exact I.bijective_baseCup (A := alongPart ι A) (B := A) (fun _ ↦ Iff.rfl) (add_comm 4 n) u h

end OrderTwo

/-! ### Subgroups of index two -/

section Kernel

variable (χ : G →* ℤˣ)

/-- The products with the powers of the characteristic class. -/
theorem isKilled_of_pow {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (A : SubMulAction G X) (u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4)
    (r n : ℕ) (x : PairCohomology.Group (ZMod 2) (borelPair A) n)
    (h : pairAction (ZMod 2) A (cohomologyOf 1 (signClass χ) ^ r) (PairCohomology.of n x) = 0) :
    (signTransferSequence χ A u).IsKilled r n x := by
  induction r generalizing n with
  | zero =>
    refine DirectSum.of_injective (β := PairCohomology.Group (ZMod 2) (borelPair A)) n ?_
    refine Eq.trans ?_ (h.trans (map_zero _).symm)
    rw [pow_zero, pairAction_apply, map_one, one_smul]
    rfl
  | succ r ih =>
    refine ih (n + 1) _ (Eq.trans ?_ h)
    refine (congrArg (pairAction (ZMod 2) A (cohomologyOf 1 (signClass χ) ^ r))
      (pairAction_of_eq (ZMod 2) A (add_comm 1 n) (signClass χ) x)).symm.trans ?_
    rw [pairAction_apply, pairAction_apply, pairAction_apply, smul_smul, ← map_mul, ← pow_succ]

/-- The space `{1, -1} × X` is induced from the action of the kernel of `χ` on `X`. -/
def signInducedSpace (hχ : Function.Surjective χ) (X : Type) [TopologicalSpace X] [MulAction G X] :
    InducedSpace χ.ker G X (SignProduct χ X) where
  hom := χ.ker.subtype
  injective := Subtype.val_injective
  map := ⟨fun x ↦ (1, x), Continuous.prodMk_right (1 : ℤˣ)⟩
  isOpenEmbedding := by
    refine ⟨isEmbedding_prodMkRight (1 : ℤˣ), ?_⟩
    have h : range (fun x : X ↦ ((1 : ℤˣ), x)) = {1} ×ˢ univ := by
      ext z
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨rfl, trivial⟩, fun hz ↦ ⟨z.2, Prod.ext hz.1.symm rfl⟩⟩
    exact h ▸ (isOpen_discrete _).prod isOpen_univ
  map_smul h x := Prod.ext ((mul_one _).trans (MonoidHom.mem_ker.1 h.2)).symm rfl
  exists_smul y := by
    obtain ⟨g, hg⟩ := hχ y.1
    exact ⟨g, g⁻¹ • y.2, Prod.ext ((mul_one _).trans hg) (smul_inv_smul g y.2)⟩
  mem_range g x x' h := by
    have h₁ : χ g * 1 = 1 := congrArg Prod.fst h
    exact ⟨⟨g, MonoidHom.mem_ker.2 ((mul_one _).symm.trans h₁)⟩, rfl⟩

/-- **Subgroups of index two**: periodicity in high degrees for `G` follows from the periodicity for
the kernel of a surjective character `χ : G → {1, -1}` with `χ(ι(C)) = 1`, if the characteristic
class of `χ` is nilpotent. -/
theorem HighPeriodic.of_ker (hχ : Function.Surjective χ) {ι : Cg 2 →* G}
    (hι : ∀ a, ι a ∈ χ.ker) {u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4}
    {r : ℕ} (hw : (cohomologyOf 1 (signClass χ) : BaseRing (ZMod 2) G) ^ r = 0)
    (h : HighPeriodic (ι.codRestrict χ.ker hι)
      (cohomologyMap (TopCat.ofHom χ.ker.subtype.classifyingSpaceMap) 4 u)) :
    HighPeriodic ι u := by
  intro X _ _ _ A hX N hN n hn
  let A' : SubMulAction χ.ker X := { carrier := A, smul_mem' := fun g _ hx ↦ A.smul_mem g.1 hx }
  refine (signTransferSequence χ A u).bijective (N := N) (r := r) (fun m hm ↦ ?_)
    (fun m x ↦ isKilled_of_pow χ A u r m x ?_) hn
  · exact (signInducedSpace χ hχ X).bijective_baseCup (A := A') (B := signPart χ A)
      (fun _ ↦ Iff.rfl) (add_comm 4 m) u (h X A' hX N hN m hm)
  · rw [hw]
    exact (congrArg (fun T : Module.End (ZMod 2) (PairTotal (ZMod 2) A) ↦
      T (PairCohomology.of m x)) (map_zero _))

end Kernel

end TopComb.FixedPointModules
