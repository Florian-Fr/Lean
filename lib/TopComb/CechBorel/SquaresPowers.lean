module

public import TopComb.CechBorel.SquaresFibre

@[expose] public section

/-!
# The class `Q(a)` for classes that lift to the Borel construction

Let `G = {1, T}` have order two and let `t ∈ H¹(BG; ℤ₂)` be the generator.

* `CechBorel.sigmaClass`: the class of the cocycle `[θ(w₀) ≠ θ(w₁)]`; it is the generator `t`
  (`CechBorel.sigmaClass_eq`).
* `CechBorel.steenrodMap_const`: for `b ∈ Ȟⁿ_G(A, B; ℤ₂)` the map of Steenrod takes the image of
  `b` with coinduced coefficients to `∑ᵢ tⁿ⁻ⁱ Sqⁱ(b)`.
* `CechBorel.steenrodClass_toCech`: `Q(i^*b) = ∑ᵢ tⁿ⁻ⁱ Sqⁱ(b)` for `b ∈ Ȟⁿ_G(X, A; ℤ₂)`.
* `CechBorel.fixedRestriction_steenrodClass`: for the inclusion `j` of the fixed set `F`,
  `j^*Q(a) = ∑ᵢ tⁿ⁻ⁱ Sqⁱ(a|F)`.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Generator

variable {G : Type} [Group G]

/-- **The powers** `tᵏ ∈ Hᵏ(BG; ℤ_p)` of a class `t ∈ H¹(BG; ℤ_p)`. -/
def classPow {p : ℕ} [Fact p.Prime] (t : HBG.{u} p G 1) : ∀ k : ℕ, HBG.{u} p G k
  | 0 => classifyingOne.{u} G (ZMod p)
  | k + 1 => classifyingCup G (ZMod p) (Nat.add_comm 1 k) t (classPow t k)

variable (hG : Nat.card G = 2)

/-- The cocycle `sigma` on the Borel nerve of a covering. -/
def nerveSigma {X : Type u} [TopologicalSpace X] [MulAction G X] (𝒰 : GCovering G X) (A : Set X) :
    nerveCohomology 𝒰 A ∅ (twoCoeff.{u} G) 1 :=
  famClass 1 (sigmaCocycle (K := borelNerve 𝒰 A) (L₀ := borelNerve 𝒰 ∅) (θ := Prod.snd)
    (fun _ _ => rfl) hG (not_spans_borelNerve_empty 𝒰))

theorem nerveMap_nerveSigma {X Y : Type u} [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] {f : X → Y} {𝒱 : GCovering G X} {𝒰 : GCovering G Y}
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsBorelProjection (MonoidHom.id G) f 𝒱 𝒰 p) {A : Set X}
    {B : Set Y} (hA : A ⊆ f ⁻¹' B) (h₀ : ∅ ⊆ f ⁻¹' ∅) :
    (nerveMap hp hA h₀ (CoeffHom.id (twoCoeff.{u} G)) 1).hom (nerveSigma hG 𝒰 B) =
      nerveSigma hG 𝒱 A := by
  refine (tupleCohomologyMap_famClass (MonoidHom.id G) _ hp.map_borelVertex_smul (hp.carries hA)
    (hp.carries h₀) _ 1 _).trans ?_
  exact congrArg _ (Subtype.ext (pullC_sigma (hp.carries hA) Prod.snd))

/-- **The class of `sigma`** in `H¹(BG; ℤ₂)`. -/
def sigmaClass : HBG.{u} 2 G 1 :=
  (toCohomologyIn Set.univ ∅ (twoCoeff.{u} G) 1 (topCovering G PUnit.{u + 1})).hom
    (nerveSigma hG _ Set.univ)

/-- The pullback of the class of `sigma` along `X → pt` is the class of `sigma` for every
covering of `X`. -/
theorem fromPoint_sigmaClass {X : Type u} [TopologicalSpace X] [MulAction G X]
    (𝒰 : GCovering G X) (A : Set X) : (fromPoint A 1).hom (sigmaClass.{u} hG) =
      (toCohomologyIn A ∅ (twoCoeff.{u} G) 1 𝒰).hom (nerveSigma hG 𝒰 A) := by
  obtain ⟨p, hp⟩ := exists_isBorelProjection (𝒱 := 𝒰) (𝒰 := topCovering G PUnit.{u + 1})
    (α := MonoidHom.id G) (f := fun _ : X => PUnit.unit.{u + 1}) (fun _ _ => rfl)
    fun V _ => ⟨_, rfl, Set.subset_univ V⟩
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_cohomologyInMap
    continuous_const (fun _ _ => rfl) hp (Set.subset_univ A) (Set.empty_subset _)
      (CoeffHom.id (twoCoeff.{u} G)) 1)) (nerveSigma hG _ Set.univ)).trans ?_
  exact congrArg _ (nerveMap_nerveSigma hG hp _ _)

/-- **The class of `sigma` is not zero.** -/
theorem sigmaClass_ne_zero : sigmaClass.{u} hG ≠ 0 := fun h => by
  classical
  obtain ⟨𝒱, h𝒱, h0⟩ := exists_refines_nerveMap_eq_zero _ h
  rw [nerveMap_nerveSigma, nerveSigma, famClass_apply, cocycleClass_succ_eq_zero_iff] at h0
  obtain ⟨b, hb⟩ := h0
  obtain ⟨U, hU, hx⟩ := 𝒱.exists_mem PUnit.unit
  have : Finite G := finite_of_card (p := 2) hG
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨T, hT⟩ := exists_ne (1 : G)
  let w₀ : 𝒱.Vertex × G := (⟨U, hU, ⟨_, hx⟩⟩, 1)
  have hw : Spans (borelNerve 𝒱 (Set.univ : Set PUnit.{u + 1})) ![w₀, T • w₀] := by
    refine spans_borelNerve.2 ⟨PUnit.unit, trivial, fun i => ?_⟩
    fin_cases i
    · exact hx
    · exact Set.smul_mem_smul_set (a := T) hx
  let w : Tuple (borelNerve 𝒱 (Set.univ : Set PUnit.{u + 1})) 1 := ⟨_, hw⟩
  have h₁ := congrArg ULift.down (congrFun (congrArg Subtype.val hb) w)
  have h₂ : b.1 (w.comp (Fin.succAbove 0)) = b.1 (w.comp (Fin.succAbove 1)) :=
    cochains_smul b T (x := w.comp (Fin.succAbove 1)) (y := w.comp (Fin.succAbove 0))
      (funext fun i => by fin_cases i; rfl)
  have h₃ : (coboundary _ _ (twoCoeff.{u} G) 0 b).1 w = 0 := by
    rw [coboundary_apply, Fin.sum_univ_two, h₂, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
      ← add_smul, add_neg_cancel, zero_smul]
  have h₄ : sigma Prod.snd (borelNerve 𝒱 Set.univ) 1 w = 0 :=
    h₁.symm.trans (congrArg ULift.down h₃)
  rw [sigma_one] at h₄
  refine one_ne_zero ((ite_eq_right ?_).symm.trans h₄)
  exact fun h => hT ((mul_one T).symm.trans h.symm)

/-- **`H¹(BG; ℤ₂)` has only one element that is not zero**, the class of `sigma`. -/
theorem sigmaClass_eq {t : HBG.{u} 2 G 1} (ht : t ≠ 0) : sigmaClass hG = t := by
  have key : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' t ht).1 (finrank_HBG 2 hG 1) (sigmaClass hG)
  have hc' : c = 1 := key c fun h0 => sigmaClass_ne_zero.{u} hG (by rw [← hc, h0, zero_smul])
  rw [← hc, hc', one_smul]

end Generator

section Constant

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {A B : Set X}
  (hG : Nat.card G = 2)

/-- **The class of the sum** `∑_{i < m} sigmaⁱ ∪ aᵢ` is `∑ᵢ tⁱ [aᵢ]`. -/
theorem toCohomologyIn_constTot {t : HBG.{u} 2 G 1} (ht : t ≠ 0) (𝒰 : GCovering G X) (m N : ℕ)
    (hm : m ≤ N + 1) (a : ℕ → invariantCocycles G (borelNerve 𝒰 A) (borelNerve 𝒰 B)) :
    (toCohomologyIn A B (twoCoeff.{u} G) N 𝒰).hom (famClass N (constTot (θ := Prod.snd)
        (fun _ _ => rfl) hG (not_spans_borelNerve_empty 𝒰) m a)) =
      ∑ i : Fin m, act A B (twoCoeff.{u} G) (show (i : ℕ) + (N - i) = N by omega) (classPow t i)
        ((toCohomologyIn A B (twoCoeff.{u} G) (N - i) 𝒰).hom (famClass (N - i) (a i))) := by
  induction m generalizing N a with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact (congrArg _ (map_zero (famClass N))).trans (map_zero _)
  | succ m ih =>
    rw [Fin.sum_univ_succ, constTot, map_add, map_add]
    refine congrArg₂ (· + ·) (one_act _).symm ?_
    cases N with
    | zero =>
      obtain rfl : m = 0 := by omega
      rw [Fin.sum_univ_zero]
      refine (congrArg _ (famClass_eq_zero ?_)).trans (map_zero _)
      exact cup_sigma_zero _ _
    | succ N =>
      let b := constTot (θ := Prod.snd) (fun _ _ => rfl) hG (not_spans_borelNerve_empty 𝒰) m
        fun i => a (i + 1)
      have e₁ : famClass (N + 1) (sigmaCup (θ := Prod.snd) (fun _ _ => rfl) hG
          (not_spans_borelNerve_empty 𝒰) b) =
          nerveCup (scalarPairing (twoCoeff.{u} G)) 𝒰 A Set.subset_union_right (Nat.add_comm 1 N)
            (nerveSigma hG 𝒰 A) (famClass N b) :=
        famClass_cup _ (Nat.add_comm 1 N) _ b (sigma_ne _)
      refine (congrArg _ e₁).trans ((cup_toCohomologyIn _ _ _ 𝒰 _ _).symm.trans ?_)
      rw [← fromPoint_sigmaClass, sigmaClass_eq hG ht, ih N (by omega), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.2
      refine (act_act (show (i : ℕ) + (N - i) = N by omega) (Nat.add_comm 1 N)
        (Nat.add_comm 1 i) (show (i + 1 : ℕ) + (N - i) = N + 1 by omega) t (classPow t i)
        _).trans ?_
      have key : ∀ (r : ℕ) (hr : r = N - i) (h : (i + 1 : ℕ) + (N - i) = N + 1)
          (h' : (i + 1 : ℕ) + r = N + 1), act A B (twoCoeff.{u} G) h (classPow t (i + 1))
            ((toCohomologyIn A B (twoCoeff.{u} G) (N - i) 𝒰).hom
              (famClass (N - i) (a (i + 1)))) = act A B (twoCoeff.{u} G) h' (classPow t (i + 1))
                ((toCohomologyIn A B (twoCoeff.{u} G) r 𝒰).hom (famClass r (a (i + 1)))) := by
        rintro _ rfl _ _
        rfl
      exact key _ (Nat.add_sub_add_right N 1 i) _ _

/-- **Steenrod's map for classes that lift**: the image of `b ∈ Ȟⁿ_G(A, B; ℤ₂)` with coinduced
coefficients goes to `∑ᵢ tⁿ⁻ⁱ Sqⁱ(b)`. -/
theorem steenrodMap_const {T : G} (hT : T ≠ 1) {t : HBG.{u} 2 G 1} (ht : t ≠ 0) {n N : ℕ}
    (hN : n + n = N) (b : cohomologyIn A B (twoCoeff.{u} G) n) :
    steenrodMap A B hG hT n N
        ((coeffCohomologyMap A B (constCoeff G (fieldCoeff.{0, u} (ZMod 2))) n).hom b) =
      ∑ i : Fin (n + 1), act A B (twoCoeff.{u} G) (show (n - i) + (i + n) = N by omega)
        (classPow t (n - i)) ((sq A B i n (i + n) rfl).hom b) := by
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq b
  obtain ⟨a, ha, rfl⟩ := exists_famClass x
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_coeffCohomologyMap
    (A := A) (B := B) (constCoeff G (fieldCoeff.{0, u} (ZMod 2))) n 𝒰)) (famClass n a)
  refine (congrArg _ e).trans ((steenrodMap_toCohomologyIn hG hT N 𝒰 _).trans ?_)
  refine (congrArg (toCohomologyIn A B (twoCoeff.{u} G) N 𝒰).hom (tupleSteenrod_const
    (θ := Prod.snd) (fun _ _ => rfl) hG hT (not_spans_borelNerve_empty 𝒰) N ha)).trans ?_
  rw [toCohomologyIn_constTot hG ht 𝒰 (n + 1) N (by omega), ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.2
  rw [sq_toCohomologyIn, tupleSq_famClass rfl (by omega) ha]
  have key : ∀ (j r : ℕ) (hj : j = n - i) (hr : r = i + n) (h : j + r = N)
      (h' : (n - i) + (i + n) = N), act A B (twoCoeff.{u} G) h (classPow t j)
        ((toCohomologyIn A B (twoCoeff.{u} G) r 𝒰).hom (famClass r (famSelf j a))) =
          act A B (twoCoeff.{u} G) h' (classPow t (n - i))
            ((toCohomologyIn A B (twoCoeff.{u} G) (i + n) 𝒰).hom
              (famClass (i + n) (famSelf (n - i) a))) := by
    rintro _ _ rfl rfl _ _
    rfl
  have hv : ((Fin.revPerm i : Fin (n + 1)) : ℕ) = n - i := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  exact key _ _ hv (by omega) _ _

end Constant

section Lifts

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) {t : HBG.{u} 2 G 1} (ht : t ≠ 0)

include ht in
/-- **`Q` on the classes that lift**: `Q(i^*b) = ∑ᵢ tⁿ⁻ⁱ Sqⁱ(b)` for `b ∈ Ȟⁿ_G(X, A; ℤ₂)` and the
restriction `i^*` to the fibre. -/
theorem steenrodClass_toCech {n N : ℕ} (hN : n + n = N) (b : HG 2 G A n) :
    steenrodClass A hA hG hT n N ((toCech (G := G) A (Fp.{u} 2) n).hom b) =
      ∑ i : Fin (n + 1), act Set.univ A (twoCoeff.{u} G) (show (n - i) + (i + n) = N by omega)
        (classPow t (n - i)) ((sq Set.univ A i n (i + n) rfl).hom b) := by
  have := finite_of_card hG
  rw [← const_shapiroIso A hA]
  exact (steenrodClass_shapiroIso hA hG hT N _).trans (steenrodMap_const hG hT ht hN b)

include ht in
/-- **`Q` for a trivial action**: `Q(a) = ∑ᵢ tⁿ⁻ⁱ Sqⁱ(a)` for `a ∈ Ȟⁿ(X, A; ℤ₂)`. -/
theorem steenrodClass_of_trivial (hX : ∀ (g : G) (x : X), g • x = x) {n N : ℕ} (hN : n + n = N)
    (a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n) :
    steenrodClass A hA hG hT n N a =
      ∑ i : Fin (n + 1), act Set.univ A (twoCoeff.{u} G) (show (n - i) + (i + n) = N by omega)
        (classPow t (n - i)) ((fromBase 2 A hX (i + n)).hom
          ((Cech.sq A i n (i + n) rfl).hom a)) := by
  refine (congrArg (steenrodClass A hA hG hT n N) (toCech_fromBase hX n a)).symm.trans
    ((steenrodClass_toCech hA hG hT ht hN _).trans ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg _ (fromBase_sq_apply hX _ _ _ _ a).symm

end Lifts

section Fixed

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) {t : HBG.{u} 2 G 1} (ht : t ≠ 0)

variable (G A) in
/-- **The restriction** `Ȟⁿ(X, A; ℤ₂) → Ȟⁿ(F, A ∩ F; ℤ₂)`, `a ↦ a|F`, to the fixed set. -/
def cechFixedRestriction (n : ℕ) : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n ⟶
    Cech.cohomology PUnit.{1} (fixedSub G X) (Subtype.val ⁻¹' A) (Fp.{u} 2) n :=
  Cech.cohomologyMap (G := PUnit.{1}) (f := (Subtype.val : fixedSub G X → X)) .rel (Fp.{u} 2) n
    continuous_subtype_val (fun _ _ => rfl) subset_rfl

omit [TopologicalSpace X] [ContinuousConstSMul G X] [T2Space X] in
include hA in
theorem smul_fixedPreimage_subset (g : G) :
    g • (Subtype.val ⁻¹' A : Set (fixedSub G X)) ⊆ Subtype.val ⁻¹' A := by
  rintro _ ⟨x, hx, rfl⟩
  exact hA g (Set.smul_mem_smul_set hx)

include ht in
/-- **The restriction of `Q(a)` to the fixed set**: `j^*Q(a) = ∑ᵢ tⁿ⁻ⁱ Sqⁱ(a|F)`, for the classes
`Sqⁱ(a|F)` of `Ȟ^*(F, A ∩ F; ℤ₂)`, read in `Ȟ^*_G(F, A ∩ F; ℤ₂)`. -/
theorem fixedRestriction_steenrodClass {n N : ℕ} (hN : n + n = N)
    (a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n) :
    (fixedRestriction (G := G) A (Fp.{u} 2) N).hom (steenrodClass A hA hG hT n N a) =
      ∑ i : Fin (n + 1), act Set.univ _ (twoCoeff.{u} G) (show (n - i) + (i + n) = N by omega)
        (classPow t (n - i)) ((fromBase 2 _ fixedSub_smul (i + n)).hom
          ((Cech.sq _ i n (i + n) rfl).hom ((cechFixedRestriction G A n).hom a))) := by
  have : ContinuousConstSMul G (fixedSub G X) := ⟨fun g => continuous_id.congr fun x =>
    (fixedSub_smul g x).symm⟩
  refine (steenrodClass_naturality (X := fixedSub G X) (smul_fixedPreimage_subset hA) hG hT hA
    continuous_subtype_val (fun _ _ => rfl) subset_rfl n N a).trans ?_
  exact steenrodClass_of_trivial _ hG hT ht fixedSub_smul hN _

end Fixed

end TopComb.CechBorel
