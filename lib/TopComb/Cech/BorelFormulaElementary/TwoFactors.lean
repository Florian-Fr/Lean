module

public import TopComb.Cech.BorelFormulaElementary.FactorLifts
public import TopComb.Cech.CircleSphereStationary
public import TopComb.Cech.FinitisticOrbit

@[expose] public section

/-!
# Borel's formula for a product of two groups of prime order

Let `C` and `D` be groups of prime order `p` and let `C × D` act on a paracompact Hausdorff
finitistic space `X` with a closed invariant subset `A` such that `(X, A)` is a mod `p` Čech
cohomology `n`-disk. Let the fixed sets of `C` and of `C × D`, relative to `A`, be an `r`-disk and
an `r₀`-disk. A point outside `X^C` is fixed by `D` in `X/C` if and only if it lies in one of the
closed sets `Sᵢ`; in the application these are the fixed sets of the other subgroups of order `p`.
They meet pairwise in the fixed set of `C × D`, and `(Sᵢ, A ∩ Sᵢ)` is an `mᵢ`-disk. Then
`n − r = ∑ᵢ (mᵢ − r₀)` (`CechBorel.sub_eq_sum_of_factors`).

**Proof.** The total rank of `Ȟ^*(X/C, (A ∪ X^C)/C; ℤ_p)` is `n − r`, and that of
`Ȟ^*(Sᵢ/C, (A ∪ X^C)/C; ℤ_p)` is `mᵢ − r₀`. The `D`-pair `(X/C, (A ∪ X^C)/C)` is totally
nonhomologous to zero, so that by Theorem VII.1.6 the fixed set of `D` has the total rank `n − r`;
this fixed set is the union of `(A ∪ X^C)/C` and the sets `Sᵢ/C`.
-/

noncomputable section

open CategoryTheory Function TopComb.Smith TopComb.Cech Module MulAction
open scoped Pointwise

namespace TopComb.CechBorel

universe u w

section OrbitSubspace

variable {C : Type} [Group C] [Finite C] {X : Type u} [TopologicalSpace X] [MulAction C X]
  [ContinuousConstSMul C X]

/-- **The orbit space of a closed invariant subspace** is a closed subspace of the orbit space. -/
def orbitSubHomeomorph (S : SubMulAction C X) (hS : IsClosed (S : Set X)) :
    orbitRel.Quotient C S ≃ₜ ↥(Quotient.mk (orbitRel C X) '' (S : Set X)) := by
  let φ : orbitRel.Quotient C S → orbitRel.Quotient C X :=
    Quotient.map' (s₁ := orbitRel C S) (s₂ := orbitRel C X) Subtype.val
      fun _ _ ⟨c, hc⟩ => ⟨c, congrArg Subtype.val hc⟩
  have hφ : Continuous φ := continuous_subtype_val.quotient_map' _
  have hi : Injective φ := fun a b => Quotient.inductionOn₂ a b fun x y h => by
    obtain ⟨c, hc⟩ := Quotient.exact h
    exact Quotient.sound ⟨c, Subtype.ext hc⟩
  have hr : Set.range φ = Quotient.mk (orbitRel C X) '' (S : Set X) := Set.ext fun ξ =>
    ⟨fun ⟨η, h⟩ => by
      induction η using Quotient.inductionOn with
      | h x => exact ⟨x.1, x.2, h⟩, fun ⟨x, hx, h⟩ => ⟨Quotient.mk _ ⟨x, hx⟩, h⟩⟩
  have hc : IsClosedMap φ := fun K hK => by
    let _ : TopologicalSpace C := ⊥
    have : DiscreteTopology C := ⟨rfl⟩
    have : ContinuousSMul C X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
    have h : φ '' K = Quotient.mk (orbitRel C X) ''
        (Subtype.val '' ((Quotient.mk (orbitRel C S)) ⁻¹' K)) := Set.ext fun ξ =>
      ⟨fun ⟨η, h⟩ => by
        induction η using Quotient.inductionOn with
        | h x => exact ⟨x.1, ⟨x, h.1, rfl⟩, h.2⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨Quotient.mk _ x, hx, h⟩⟩
    rw [h]
    exact MulAction.isClosedMap_quotient (α := C) _
      (hS.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage continuous_quotient_mk'))
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hφ hi
    hc).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

variable {p : ℕ} [Fact p.Prime] (hC : Nat.card C = p) [T2Space X] [ParacompactSpace X]
  (hX : Finitistic X)

include hC hX in
/-- **The ranks of an invariant subspace of the orbit space relative to the fixed set**: let
`S ⊆ X` be closed and invariant, `(S, A ∩ S)` an `m`-disk and `(S ∩ X^C, A ∩ S ∩ X^C)` an
`r₀`-disk. Then `rk Ȟⁱ(S/C, (A ∪ X^C)/C; ℤ_p)` is `1` for `r₀ < i ≤ m` and `0` otherwise. -/
theorem rankENat_orbit_subspace {A S W : Set X} (hA : IsClosed A) (hA' : ∀ g : C, g • A ⊆ A)
    (hS : IsClosed S) (hS' : ∀ (c : C), ∀ x ∈ S, c • x ∈ S) (hW : S ∩ fixedPoints C X = W)
    {m r₀ : ℕ} (hD : IsModCohomologyDisk p S (Subtype.val ⁻¹' A) m)
    (hF : IsModCohomologyDisk p W (Subtype.val ⁻¹' A) r₀) (i : ℕ) :
    rankENat (ZMod p) (Cech.cohomology PUnit.{1} ↥(Quotient.mk (orbitRel C X) '' S)
      (Subtype.val ⁻¹' (Quotient.mk (orbitRel C X) '' (A ∪ fixedPoints C X))) (Fp.{u} p) i) =
        ((if r₀ < i ∧ i ≤ m then 1 else 0 : ℕ) : ℕ∞) := by
  subst hW
  let S' : SubMulAction C X := ⟨S, fun c x hx => hS' c x hx⟩
  have : ParacompactSpace S' := hS.isClosedEmbedding_subtypeVal.paracompactSpace
  let A' : Set S' := Subtype.val ⁻¹' A
  have hA₁ : IsClosed A' := hA.preimage continuous_subtype_val
  have hA₂ : ∀ g : C, g • A' ⊆ A' := by
    rintro g _ ⟨x, hx, rfl⟩
    exact hA' g ⟨x.1, hx, rfl⟩
  have hfix : ∀ x : S', x ∈ fixedPoints C S' ↔ x.1 ∈ fixedPoints C X := fun x =>
    forall_congr' fun c => Subtype.ext_iff
  let e : ↥(S ∩ fixedPoints C X) ≃ₜ fixedPoints C S' :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, (hfix _).2 x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, (hfix _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hF' : IsModCohomologyDisk p (fixedPoints C S') (Subtype.val ⁻¹' A') r₀ :=
    hF.of_homeomorph e rfl
  have hX' : Finitistic S' := hX.subtype_of_isClosed hS
  have hT := totallyNonhomologous_of_disk hC hX' hA₁ hA₂ hD hF'
  rw [← rankENat_orbit_disk hC (U := fixedSub C S') (j := Subtype.val) Subtype.range_coe
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul.isClosedEmbedding_subtypeVal)
    fixedSub_smul hX' hA₁ hA₂ hD hF' hT i]
  refine (rankENat_congr (cohomologyIsoOfHomeomorph .rel (Fp.{u} p) i (orbitSubHomeomorph S' hS)
    ?_).toLinearEquiv)
  ext ξ
  induction ξ using Quotient.inductionOn with
  | h x =>
    change Quotient.mk (orbitRel C X) x.1 ∈ Quotient.mk (orbitRel C X) '' (A ∪ fixedPoints C X) ↔
      Quotient.mk (orbitRel C S') x ∈ Quotient.mk (orbitRel C S') '' (A' ∪ Set.range Subtype.val)
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨c, hc⟩ := Quotient.exact h.symm
      have hx := smul_union_fixedPoints_subset hA' c ⟨y, hy, hc⟩
      exact ⟨x, hx.imp id fun h => ⟨⟨x, (hfix x).2 h⟩, rfl⟩, rfl⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨c, hc⟩ := Quotient.exact h
      refine ⟨y.1, hy.imp id ?_, Quotient.sound ⟨c, congrArg Subtype.val hc⟩⟩
      rintro ⟨z, rfl⟩
      exact (hfix _).1 z.2

end OrbitSubspace

section Factors

variable {C D : Type} [Group C] [Group D] {X : Type u} [TopologicalSpace X]
  [MulAction (C × D) X] [MulAction C X] (hXC : ∀ (c : C) (x : X), c • x = ((c, 1) : C × D) • x)

/-- **The action of `D` on `X/C`** for an action of `C × D` on `X`. -/
abbrev orbitFactorAction : MulAction D (orbitRel.Quotient C X) where
  smul d := Quotient.map' (s₁ := orbitRel C X) (s₂ := orbitRel C X) (((1, d) : C × D) • ·) <| by
    rintro _ y ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    change c • ((1, d) : C × D) • y = ((1, d) : C × D) • c • y
    rw [hXC, hXC, smul_smul, smul_smul]
    exact congrArg (· • y) (Prod.ext ((mul_one c).trans (one_mul c).symm)
      ((one_mul d).trans (mul_one d).symm))
  one_smul ξ := Quotient.inductionOn ξ fun x => congrArg (Quotient.mk _) (one_smul (C × D) x)
  mul_smul d d' ξ := Quotient.inductionOn ξ fun x => congrArg (Quotient.mk _) <|
    (congrArg (· • x) (Prod.ext (one_mul _).symm rfl :
      ((1, d * d') : C × D) = (1, d) * (1, d'))).trans
      (mul_smul _ _ x)

/-- The total rank in a range of degrees. -/
theorem hasSum_ite_Ioc (r n : ℕ) :
    HasSum (fun i : ℕ => ((if r < i ∧ i ≤ n then 1 else 0 : ℕ) : ℕ∞)) ((n - r : ℕ) : ℕ∞) := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.Ioc r n)
    (f := fun i : ℕ => ((if r < i ∧ i ≤ n then 1 else 0 : ℕ) : ℕ∞)) fun i hi => by
      rw [ite_eq_right (fun h => hi (Finset.mem_Ioc.2 h)), Nat.cast_zero]
  rwa [← Nat.cast_sum, Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_Ioc.1 hi),
    Finset.sum_const, Nat.card_Ioc, smul_eq_mul, mul_one] at h

variable {p : ℕ} [Fact p.Prime] (hC : Nat.card C = p) (hD : Nat.card D = p) [T2Space X]
  [ParacompactSpace X] [ContinuousConstSMul (C × D) X] (hX : Finitistic X)

include hXC hC hD hX in
/-- **Borel's formula for `C × D`**, `C` and `D` of prime order `p`. -/
theorem sub_eq_sum_of_factors {A : Set X} (hA : IsClosed A) (hA' : ∀ g : C × D, g • A ⊆ A)
    {n r r₀ : ℕ} (hd : IsModCohomologyDisk p X A n)
    (hF : IsModCohomologyDisk p (fixedPoints C X) (Subtype.val ⁻¹' A) r)
    (hW : IsModCohomologyDisk p (fixedPoints (C × D) X) (Subtype.val ⁻¹' A) r₀)
    {ι : Type w} (s : Finset ι) (S : ι → Set X) (m : ι → ℕ) (hS : ∀ i ∈ s, IsClosed (S i))
    (hS' : ∀ i ∈ s, ∀ (c : C), ∀ x ∈ S i, c • x ∈ S i)
    (hSW : ∀ i ∈ s, S i ∩ fixedPoints C X = fixedPoints (C × D) X)
    (hSd : ∀ i ∈ s, IsModCohomologyDisk p (S i) (Subtype.val ⁻¹' A) (m i))
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → S i ∩ S j ⊆ fixedPoints (C × D) X)
    (hcov : ∀ x ∉ fixedPoints C X, (∀ d : D, ∃ c : C, c • x = ((1, d) : C × D) • x) ↔
      ∃ i ∈ s, x ∈ S i) : n - r = ∑ i ∈ s, (m i - r₀) := by
  have := finite_of_card hC
  have := finite_of_card hD
  have : ContinuousConstSMul C X := ⟨fun c => by
    simpa only [hXC] using continuous_const_smul ((c, 1) : C × D)⟩
  let _ : MulAction D (orbitRel.Quotient C X) := orbitFactorAction hXC
  have hY : ∀ (d : D) (x : X), d • (Quotient.mk (orbitRel C X) x) =
      Quotient.mk (orbitRel C X) (((1, d) : C × D) • x) := fun _ _ => rfl
  have : ContinuousConstSMul D (orbitRel.Quotient C X) :=
    ⟨fun d => (continuous_const_smul ((1, d) : C × D)).quotient_map' _⟩
  let _ : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have : ContinuousSMul C X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  have : T2Space (orbitRel.Quotient C X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient C X) := paracompactSpace_orbitRel_quotient
  let π : X → orbitRel.Quotient C X := Quotient.mk (orbitRel C X)
  have hπ : IsClosedMap π := MulAction.isClosedMap_quotient (α := C)
  have hFc : IsClosed (fixedPoints C X) := TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have hAC : ∀ c : C, c • A ⊆ A := by
    rintro c _ ⟨x, hx, rfl⟩
    change c • x ∈ A
    rw [hXC]
    exact hA' _ ⟨x, hx, rfl⟩
  -- the fixed set of `C` as a `D`-space
  have hcomm : ∀ (c : C) (g : C × D) (x : X), x ∈ fixedPoints C X → c • g • x = g • x :=
    fun c g x hx => by
      have h : ((c, 1) : C × D) * g = g * ((g.1⁻¹ * c * g.1, 1) : C × D) :=
        Prod.ext (by simp [mul_assoc]) (by simp)
      rw [hXC, smul_smul, h, mul_smul, ← hXC, hx]
  let F : SubMulAction (C × D) X := ⟨fixedPoints C X, fun g x hx c => hcomm c g x hx⟩
  let _ : MulAction D F := MulAction.compHom F (MonoidHom.inr C D)
  have : ContinuousConstSMul D F := ⟨fun d => continuous_const_smul ((1, d) : C × D)⟩
  have : ParacompactSpace F := hFc.isClosedEmbedding_subtypeVal.paracompactSpace
  have hfix : ∀ x : F, x ∈ fixedPoints D F ↔ x.1 ∈ fixedPoints (C × D) X := fun x =>
    ⟨fun h g => by
      have h₁ : ((1, g.2) : C × D) • x.1 = x.1 := congrArg Subtype.val (h g.2)
      have h₂ := x.2 g.1
      rw [hXC] at h₂
      calc g • x.1 = ((g.1, 1) : C × D) • ((1, g.2) : C × D) • x.1 := by
            rw [smul_smul]
            exact congrArg (· • x.1) (Prod.ext (mul_one _).symm (one_mul _).symm)
        _ = x.1 := by rw [h₁, h₂], fun h d => Subtype.ext (h (1, d))⟩
  have hWF : fixedPoints (C × D) X ⊆ fixedPoints C X := fun x hx c => (hXC c x).trans (hx _)
  let e : fixedPoints (C × D) X ≃ₜ fixedPoints D F :=
    { toFun := fun x => ⟨⟨x.1, hWF x.2⟩, (hfix _).2 x.2⟩
      invFun := fun x => ⟨x.1.1, (hfix _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hTD : TotallyNonhomologous (G := D) p (Subtype.val ⁻¹' A : Set F) := by
    refine totallyNonhomologous_of_disk hD (n := r) (r := r₀) (hX.subtype_of_isClosed hFc)
      (hA.preimage continuous_subtype_val) ?_ hF (hW.of_homeomorph e rfl)
    rintro d _ ⟨x, hx, rfl⟩
    exact hA' (1, d) ⟨x.1, hx, rfl⟩
  have hTC := totallyNonhomologous_of_disk hC hX hA hAC hd hF
  have hj : Set.range (Subtype.val : F → X) = fixedPoints C X := Subtype.range_coe
  have hT := totallyNonhomologous_orbitFactor hC hXC (U := F) (j := Subtype.val)
    hFc.isClosedEmbedding_subtypeVal (fun _ _ => rfl) hj (fun _ _ => rfl) hY hX hA hA' hd hF hTC hTD
  rw [hj] at hT
  -- the total rank of the orbit space
  have hr : ∀ i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (orbitRel.Quotient C X)
      (π '' (A ∪ fixedPoints C X)) (Fp.{u} p) i) =
        ((if r < i ∧ i ≤ n then 1 else 0 : ℕ) : ℕ∞) := fun i =>
    rankENat_orbit_disk hC (U := fixedSub C X) (j := Subtype.val) Subtype.range_coe
      hFc.isClosedEmbedding_subtypeVal fixedSub_smul hX hA hAC hd hF hTC i ▸ by
        rw [show Set.range (Subtype.val : fixedSub C X → X) = fixedPoints C X from
          Subtype.range_coe]
  have hB : IsClosed (π '' (A ∪ fixedPoints C X)) := hπ _ (hA.union hFc)
  have hB' : ∀ d : D, d • (π '' (A ∪ fixedPoints C X)) ⊆ π '' (A ∪ fixedPoints C X) := by
    rintro d _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨((1, d) : C × D) • x, hx.imp (fun h => hA' (1, d) ⟨x, h, rfl⟩)
      (fun h c => hcomm c (1, d) x h), rfl⟩
  have h₁ := (tsum_rankENat_fixed_eq_iff p hD _ hB hB' (finitistic_orbitRel_quotient hX)
    (by rw [tsum_congr hr, (hasSum_ite_Ioc _ _).tsum_eq]; exact ENat.natCast_lt_top _)).2 hT
  rw [tsum_congr hr, (hasSum_ite_Ioc _ _).tsum_eq] at h₁
  -- the fixed set of `D` on the orbit space
  have hYc : IsClosed (fixedPoints D (orbitRel.Quotient C X)) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have : ParacompactSpace (fixedPoints D (orbitRel.Quotient C X)) :=
    hYc.isClosedEmbedding_subtypeVal.paracompactSpace
  have hSs : ∀ i ∈ s, π '' S i ⊆ fixedPoints D (orbitRel.Quotient C X) := by
    rintro i hi _ ⟨x, hx, rfl⟩ d
    by_cases hxF : x ∈ fixedPoints C X
    · have hxW : x ∈ fixedPoints (C × D) X := (hSW i hi).subset ⟨hx, hxF⟩
      exact congrArg π (hxW (1, d))
    · obtain ⟨c, hc⟩ := (hcov x hxF).2 ⟨i, hi, hx⟩ d
      exact Quotient.sound ⟨c, hc⟩
  have hsat : ∀ i ∈ s, ∀ x, π x ∈ π '' S i → x ∈ S i := by
    rintro i hi x ⟨y, hy, h⟩
    obtain ⟨c, rfl⟩ := Quotient.exact h.symm
    exact hS' i hi c y hy
  have h₂ : ∀ k, rankENat (ZMod p) (fixedPointsCohomology D (orbitRel.Quotient C X) p (Fp.{u} p)
      (π '' (A ∪ fixedPoints C X)) k) =
        ∑ i ∈ s, ((if r₀ < k ∧ k ≤ m i then 1 else 0 : ℕ) : ℕ∞) := fun k => by
    rw [fixedPointsCohomology, rankENat_cohomology_eq_sum_of_inter_subset s (Fp.{u} p)
      (fun i => Subtype.val ⁻¹' (π '' S i)) (hB.preimage continuous_subtype_val)
      (fun i hi => (hπ _ (hS i hi)).preimage continuous_subtype_val) ?_ ?_ k]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [← rankENat_orbit_subspace hC hX hA hAC (hS i hi) (hS' i hi) (hSW i hi) (hSd i hi) hW k]
      have hAB : (preimageValHomeomorphOfSubset (hSs i hi)) ⁻¹'
          (Subtype.val ⁻¹' (π '' (A ∪ fixedPoints C X))) =
            Subtype.val ⁻¹' (Subtype.val ⁻¹' (π '' (A ∪ fixedPoints C X))) := rfl
      exact (rankENat_congr (cohomologyIsoOfHomeomorph .rel (Fp.{u} p) k
        (preimageValHomeomorphOfSubset (hSs i hi)) hAB).toLinearEquiv).symm
    · rintro i hi j hj' hne ⟨_, hξ⟩ ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨x, Or.inr (hWF (hinter i hi j hj' hne ⟨hx, hsat j hj' x h⟩)), rfl⟩
    · refine Set.eq_univ_of_forall fun ⟨ξ, hξ⟩ => ?_
      induction ξ using Quotient.inductionOn with
      | h x =>
        by_cases hxF : x ∈ fixedPoints C X
        · exact Or.inl ⟨x, Or.inr hxF, rfl⟩
        · obtain ⟨i, hi, hx⟩ := (hcov x hxF).1 fun d => Quotient.exact (hξ d)
          exact Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, x, hx, rfl⟩)
  rw [tsum_congr h₂, Summable.tsum_finsetSum fun i _ =>
      (hasSum_ite_Ioc r₀ (m i)).summable,
    Finset.sum_congr rfl fun i _ => (hasSum_ite_Ioc r₀ (m i)).tsum_eq, ← Nat.cast_sum,
    Nat.cast_inj] at h₁
  exact h₁

end Factors

end TopComb.CechBorel
