module

public import TopComb.Cohomology.PeriodicExtensions.CoverModel

/-!
# Automorphisms on the first two cohomology groups of a cyclic quotient

Let the cyclic group of prime order `p`, with generator `g`, act on a contractible space `E` with
quotient covering map `q : E → B`. Suppose that `h : E → E` covers `b : B → B` and satisfies
`h (g x) = gᵏ (h x)`. Then `b^*` is multiplication by `k` on a nonzero class of degree one
(`exists_class_one`) and on a nonzero class of degree two (`exists_class_two`), and these classes
do not depend on `h`.

The classes are constructed on cochains. In degree one, choose a function `y` on the vertices
with `(g^* - 1) y = 1`; then `d y` descends to `B`. In degree two, choose `w` with
`∑ gⁱ^* w = 1` and then `z` with `(g^* - 1) z = d w`; then `d z` descends to `B`.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite TauCeti

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity BorelCyclicDegrees

section Classes

variable {p : ℕ} {X Y : TopCat.{0}} {n : ℕ}

theorem dC_nsmul (k : ℕ) (c : Cc p X n) : dC (k • c) = k • dC c := Preadditive.comp_nsmul ..

theorem pbC_nsmul (f : X ⟶ Y) (k : ℕ) (c : Cc p Y n) : pbC f (k • c) = k • pbC f c :=
  Preadditive.comp_nsmul ..

/-- The class of a cocycle. -/
def classC (c : Cc p X n) (hc : dC c = 0) : H p X n :=
  (cochains p X).homologyπ n ((cochains p X).moduleCatCyclesMk c (n + 1) (by simp) hc)

theorem iCycles_mk (c : Cc p X n) (hc : dC c = 0) :
    (cochains p X).iCycles n ((cochains p X).moduleCatCyclesMk c (n + 1) (by simp) hc) = c :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

theorem classC_eq_zero_iff (c : Cc p X (n + 1)) (hc : dC c = 0) :
    classC c hc = 0 ↔ ∃ b, dC b = c := by
  refine ((cochains p X).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ n) _).trans
    ⟨fun ⟨b, hb⟩ => ⟨b, ?_⟩, fun ⟨b, hb⟩ => ⟨b, ?_⟩⟩
  · have h := congrArg ((cochains p X).iCycles (n + 1)) hb
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, iCycles_mk] at h
    exact h
  · refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
    exact (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans
      (hb.trans (iCycles_mk c hc).symm)

theorem map_classC (f : X ⟶ Y) (c : Cc p Y n) (hc : dC c = 0) :
    TopCat.singularCohomologyMap f n (classC c hc) =
      classC (pbC f c) (by rw [← pbC_dC, hc, pbC_zero]) := by
  rw [classC, ← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]
  refine congrArg ((cochains p X).homologyπ n)
    (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_mk, iCycles_mk]
  rfl

theorem classC_eq_nsmul (k : ℕ) (a c : Cc p X (n + 1)) (ha : dC a = 0) (hc : dC c = 0)
    (h : ∃ b, dC b = a - k • c) : classC a ha = k • classC c hc := by
  rw [← sub_eq_zero]
  have he : classC (a - k • c) (by rw [dC_sub, dC_nsmul, ha, hc, smul_zero, sub_zero]) =
      classC a ha - k • classC c hc := by
    rw [classC, classC, classC, ← map_nsmul, ← map_sub]
    refine congrArg ((cochains p X).homologyπ _)
      (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
    rw [map_sub, map_nsmul, iCycles_mk, iCycles_mk, iCycles_mk]
    rfl
  rw [← he, classC_eq_zero_iff]
  exact h

/-- A `0`-cocycle on a contractible space is constant. -/
theorem val_eq_of_closed {E : TopCat.{0}} [ContractibleSpace E] (u : Cc p E 0) (hu : dC u = 0)
    (σ τ : (TopCat.toSSet.obj E) _⦋0⦌) : val u σ = val u τ := by
  obtain ⟨y, ⟨F⟩⟩ := id_nullhomotopic E
  let c : E ⟶ E := TopCat.ofHom (ContinuousMap.const _ y)
  have hF := TopCat.Homotopy.congr_singularCohomologyMap (f := 𝟙 E) (g := c) F
    (Fp p) (ZMod p) (Fp p) 0
  let z : (cochains p E).cycles 0 := (cochains p E).moduleCatCyclesMk u 1 (by simp) hu
  rw [TopCat.singularCohomologyMap_id] at hF
  have h1 := ConcreteCategory.congr_hom hF ((cochains p E).homologyπ 0 z)
  have h2 : TopCat.singularCohomologyMap c 0 ((cochains p E).homologyπ 0 z) =
      (cochains p E).homologyπ 0
        (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap c) 0 z) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  rw [ConcreteCategory.id_apply, h2] at h1
  obtain ⟨y', hy'⟩ := ((cochains p E).moduleCat_homologyπ_eq_iff
    CochainComplex.prev_nat_zero _ _).mp h1
  rw [(cochains p E).shape 0 0 (by simp), HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    at hy'
  have hz : (cochains p E).iCycles 0 z = u := iCycles_mk _ _
  rw [hz] at hy'
  have hu' : u = pbC c u := (sub_eq_zero.mp hy'.symm)
  have hc : ∀ ρ : (TopCat.toSSet.obj E) _⦋0⦌,
      (TopCat.toSSet.map c).app _ ρ = (TopCat.toSSet.map c).app _ σ := fun ρ =>
    TauCeti.TopCat.simplexMap_injective (ContinuousMap.ext fun _ => rfl)
  rw [hu', val_pbC, val_pbC, hc τ]

end Classes

section Cover

variable {p : ℕ} [Fact p.Prime] {E B : TopCat.{0}} [MulAction (Cg p) E]
  [ContinuousConstSMul (Cg p) E] {n : ℕ}

attribute [local instance] BorelCyclicDegrees.simplexAction

local notation "γ" => (Multiplicative.ofAdd (1 : ZMod p) : Cg p)

theorem diff_closed [ContractibleSpace E] (u : Cc p E 0) (hu : dC u = 0) : diff u = 0 :=
  cochain_ext fun σ => by rw [val_diff, val_eq_of_closed u hu _ σ, sub_self, val_zero]

theorem normC_closed [ContractibleSpace E] (u : Cc p E 0) (hu : dC u = 0) : normC u = 0 :=
  cochain_ext fun σ => by
    rw [val_normC, val_zero, Finset.sum_congr rfl fun g _ => val_eq_of_closed u hu (g • σ) σ,
      Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]

omit [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] in
theorem one_ne_zero_cochain [Nonempty E] : one (p := p) E ≠ 0 := by
  obtain ⟨e⟩ := ‹Nonempty E›
  let σ : (TopCat.toSSet.obj E) _⦋0⦌ := TopCat.toSSetObjEquiv E _ |>.symm (ContinuousMap.const _ e)
  intro h
  have := congrArg (fun c => val c σ) h
  simp only [val_one, val_zero, one_ne_zero] at this

theorem normC_one : normC (one (p := p) E) = 0 :=
  cochain_ext fun σ => by
    rw [val_normC, val_zero]
    simp only [val_one, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative,
      ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The operator `1 + g^* + ⋯ + (g^{k-1})^*`. -/
def partialSum (k : ℕ) (a : Cc p E n) : Cc p E n := ∑ i ∈ Finset.range k, pbC (shift E (γ ^ i)) a

theorem val_partialSum (k : ℕ) (a : Cc p E n) (σ) :
    val (partialSum k a) σ = ∑ i ∈ Finset.range k, val a (γ ^ i • σ) := by
  simp only [partialSum, val_sum, val_pbC]
  rfl

theorem dC_partialSum (k : ℕ) (a : Cc p E n) : dC (partialSum k a) = partialSum k (dC a) := by
  simp only [partialSum, dC_sum, pbC_dC]

/-- `(1 + g^* + ⋯ + (g^{k-1})^*) (g^* - 1) = (g^k)^* - 1`. -/
theorem partialSum_diff (k : ℕ) (a : Cc p E n) :
    partialSum k (diff a) = pbC (shift E (γ ^ k)) a - a := by
  refine cochain_ext fun σ => ?_
  rw [val_partialSum, val_sub, val_pbC]
  simp only [val_diff, ← mul_smul, ← pow_succ']
  exact (Finset.sum_range_sub (fun i => val a (γ ^ i • σ)) k).trans (by
    rw [pow_zero, one_smul]; rfl)

theorem partialSum_one (k : ℕ) : partialSum k (one (p := p) E) = k • one E := by
  simp only [partialSum, pbC_one, Finset.sum_const, Finset.card_range]

theorem normC_partialSum (k : ℕ) (a : Cc p E n) : normC (partialSum k a) = k • normC a := by
  refine cochain_ext fun σ => ?_
  have hv : val (k • normC a) σ = k • val (normC a) σ :=
    map_nsmul (AddMonoidHom.mk' (fun c : Cc p E n => val c σ) fun c c' => val_add c c' σ) k _
  rw [hv, val_normC, val_normC]
  simp only [val_partialSum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => ?_, Finset.sum_const, Finset.card_range]
  simp only [← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft _) _ _ fun _ => rfl

variable {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))

include hq in
theorem exists_normC_eq_one : ∃ w : Cc p E 0, normC w = one E := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have := hq.isCancelSMul
  have hfree : ∀ (g : Cg p) (σ : (TopCat.toSSet.obj E) _⦋0⦌), g • σ = σ → g = 1 := by
    intro g σ hg
    have h := congrArg (fun τ => TauCeti.TopCat.simplexMap τ
      (SimplexCategory.toTopInitialVertex _)) hg
    exact IsCancelSMul.right_cancel g 1 _ (h.trans (one_smul _ _).symm)
  refine ⟨ofVal (orbSec p), cochain_ext fun σ => ?_⟩
  rw [val_normC, val_one]
  simp only [val_ofVal]
  exact sum_orbSec p hfree σ

/-- A self-map of the covering which raises the generator to its `k`-th power. -/
structure Twist (p : ℕ) {E B : TopCat.{0}} [MulAction (Cg p) E]
    (q : E ⟶ B) (h : E ⟶ E) (b : B ⟶ B) (k : ℕ) : Prop where
  square : h ≫ q = q ≫ b
  smul (x : E) : h ((Multiplicative.ofAdd (1 : ZMod p) : Cg p) • x) =
    (Multiplicative.ofAdd (1 : ZMod p) : Cg p) ^ k • h x

variable {h : E ⟶ E} {b : B ⟶ B} {k : ℕ}

theorem Twist.diff (H : Twist p q h b k) (a : Cc p E n) :
    BorelCyclicDegrees.diff (pbC h a) = pbC h (partialSum k (BorelCyclicDegrees.diff a)) := by
  rw [partialSum_diff, BorelCyclicDegrees.diff, pbC_sub, pbC_comp, pbC_comp]
  congr 2
  exact TopCat.ext fun x => H.smul x

theorem Twist.normC (H : Twist p q h b k) (hk : (k : ZMod p) ≠ 0) (a : Cc p E n) :
    BorelCyclicDegrees.normC (pbC h a) = pbC h (BorelCyclicDegrees.normC a) := by
  have hp (i : ℕ) (x : E) : h (γ ^ i • x) = (γ ^ k) ^ i • h x := by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ i ih => rw [pow_succ', mul_smul, H.smul, ih, pow_succ', mul_smul]
  have hg (g : Cg p) (x : E) : h (g • x) = Multiplicative.ofAdd ((k : ZMod p) * g.toAdd) • h x := by
    obtain ⟨i, hi⟩ := ZMod.natCast_zmod_surjective g.toAdd
    have : g = γ ^ i := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_one, hi]
    subst this
    rw [hp]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [mul_comm]
  simp only [BorelCyclicDegrees.normC]
  rw [show pbC h (∑ g : Cg p, pbC (shift E g) a) = ∑ g : Cg p, pbC h (pbC (shift E g) a) from
    Preadditive.comp_sum _ _ _]
  simp only [pbC_comp]
  refine Fintype.sum_equiv (Multiplicative.toAdd.trans ((Equiv.mulLeft₀ (k : ZMod p) hk).trans
    Multiplicative.ofAdd)) _ _ fun g => ?_
  congr 1
  exact TopCat.ext fun x => hg g x

variable [ContractibleSpace E]

omit [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] in
theorem primitive_contractible (u : Cc p E (n + 1)) (hu : dC u = 0) : ∃ z, dC z = u :=
  primitive (ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_contractibleSpace (Fp p) (ZMod p) (Fp p) E
      (Nat.succ_ne_zero n))) u hu

include hq in
/-- **Degree one.** There is a nonzero class on which every self-map of the covering raising the
generator to its `k`-th power acts by multiplication by `k`. -/
theorem exists_class_one : ∃ s : H p B 1, s ≠ 0 ∧ ∀ (h : E ⟶ E) (b : B ⟶ B) (k : ℕ),
    Twist p q h b k → TopCat.singularCohomologyMap b 1 s = k • s := by
  obtain ⟨y, hy⟩ := exists_diff hq (one E) normC_one
  obtain ⟨c, hc⟩ := exists_pbC hq (dC y) (by rw [← dC_diff, hy, dC_one])
  have hdc : dC c = 0 := injective_pbC hq (by rw [pbC_dC, hc, dC_dC, pbC_zero])
  refine ⟨classC c hdc, fun h0 => ?_, fun h b k H => ?_⟩
  · obtain ⟨e, he⟩ := (classC_eq_zero_iff c hdc).mp h0
    have h1 := diff_closed (y - pbC q e) (by rw [dC_sub, ← pbC_dC, he, hc, sub_self])
    rw [diff_sub, hy, diff_pbC hq, sub_zero] at h1
    have : Nonempty E := inferInstance
    exact one_ne_zero_cochain h1
  · rw [map_classC]
    apply classC_eq_nsmul
    obtain ⟨e, he⟩ := exists_pbC hq (pbC h y - k • y) (by
      have hn : diff (k • y) = k • one E := by
        rw [← hy, diff, diff, pbC_nsmul, smul_sub]
      rw [diff_sub, H.diff, hy, partialSum_one, pbC_nsmul, pbC_one, hn, sub_self])
    refine ⟨e, injective_pbC hq ?_⟩
    rw [pbC_dC, he, dC_sub, dC_nsmul, pbC_sub, pbC_nsmul, hc, pbC_comp, ← H.square, ← pbC_comp,
      hc, pbC_dC]

include hq in
/-- **Degree two.** There is a nonzero class on which every self-map of the covering raising the
generator to its `k`-th power acts by multiplication by `k`. -/
theorem exists_class_two : ∃ t : H p B 2, t ≠ 0 ∧ ∀ (h : E ⟶ E) (b : B ⟶ B) (k : ℕ),
    (k : ZMod p) ≠ 0 → Twist p q h b k →
      TopCat.singularCohomologyMap b 2 t = k • t := by
  obtain ⟨w, hw⟩ := exists_normC_eq_one hq
  obtain ⟨z, hz⟩ := exists_diff hq (dC w) (by rw [← dC_normC, hw, dC_one])
  obtain ⟨c, hc⟩ := exists_pbC hq (dC z) (by rw [← dC_diff, hz, dC_dC])
  have hdc : dC c = 0 := injective_pbC hq (by rw [pbC_dC, hc, dC_dC, pbC_zero])
  refine ⟨classC c hdc, fun h0 => ?_, fun h b k hk H => ?_⟩
  · obtain ⟨e, he⟩ := (classC_eq_zero_iff c hdc).mp h0
    obtain ⟨v, hv⟩ := primitive_contractible (z - pbC q e)
      (by rw [dC_sub, ← pbC_dC, he, hc, sub_self])
    have h1 := normC_closed (w - diff v) (by
      rw [dC_sub, dC_diff, hv, diff_sub, hz, diff_pbC hq, sub_zero, sub_self])
    rw [normC_sub, hw, normC_diff, sub_zero] at h1
    have : Nonempty E := inferInstance
    exact one_ne_zero_cochain h1
  · rw [map_classC]
    apply classC_eq_nsmul
    have hns {n : ℕ} (a : Cc p E n) : diff (k • a) = k • diff a := by
      rw [diff, diff, pbC_nsmul, smul_sub]
    obtain ⟨v, hv⟩ := exists_diff hq (pbC h (partialSum k w) - k • w) (by
      have hn : normC (k • w) = k • normC w := by
        simp only [normC, pbC_nsmul, Finset.smul_sum]
      rw [normC_sub, H.normC hk, normC_partialSum, hn, hw, pbC_nsmul, pbC_one, sub_self])
    obtain ⟨e, he⟩ := exists_pbC hq (pbC h z - k • z - dC v) (by
      rw [diff_sub, diff_sub, H.diff, hz, hns, hz, ← dC_partialSum, ← dC_diff, hv, dC_sub,
        dC_nsmul, pbC_dC, sub_self])
    refine ⟨e, injective_pbC hq ?_⟩
    rw [pbC_dC, he, dC_sub, dC_dC, sub_zero, dC_sub, dC_nsmul, pbC_sub, pbC_nsmul, hc, pbC_comp,
      ← H.square, ← pbC_comp, hc, pbC_dC]

end Cover

end TopComb.PeriodicExtensions
