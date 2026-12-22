module

public import TopComb.Cohomology.CyclicCohomologyRing
public import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
public import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# Cyclic periodicity in high degrees

For `G = ℤ/p`, if `Hⁱ(X; 𝔽_p)` vanishes for `i > n`, then cupping with any nonzero
`t ∈ H²(BG; 𝔽_p)` maps `Hʳ_G(X)` onto `Hʳ⁺²_G(X)` for `r ≥ n`, and is bijective for `r > n`.
This is tom Dieck, *Transformation Groups* (1987), III.(4.7), p. 198.

We give a direct proof on the cyclic cover `q : EG × X → X_G`. Write `T = g^* - 1` (for the
generator) and `N = ∑ g^*`. Pull the cochains `s`, `t'` of `TopComb.Volovikov.Periodicity` back
from `EG`. They satisfy `N s = 1`, `T t' = d s` and `d t' = q^*e`, where `e` represents the
pullback of a degree-two class of `BG`. The injectivity argument on `EG` works here in high
degrees. For surjectivity, lift a cocycle `y` and solve `d z = q^*y`, `d u = T z`. Then `N u`
descends to a cocycle `x`. Writing `s ⌣ q^*x - u = T w` makes `t' ⌣ q^*x - z - d w` invariant,
so its descent witnesses `[e ⌣ x] = [y]`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite TauCeti AlgebraicTopology

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity
open CyclicCohomologyRing (Coh exists_smul_eq_of_ne_zero)

variable {p : ℕ} [Fact p.Prime]

section Cover

variable {E B : TopCat.{0}} [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E]
  {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))

/-- Translation of a cyclic cover. -/
def shift (E : TopCat.{0}) [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E] (g : Cg p) :
    E ⟶ E :=
  TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩

local instance simplexAction (n : SimplexCategoryᵒᵖ) :
    MulAction (Cg p) ((TopCat.toSSet.obj E).obj n) where
  smul g σ := (TopCat.toSSet.map (shift E g)).app n σ
  one_smul σ := TauCeti.TopCat.simplexMap_injective
    (ContinuousMap.ext fun x => one_smul (Cg p) (TauCeti.TopCat.simplexMap σ x))
  mul_smul g g' σ := TauCeti.TopCat.simplexMap_injective
    (ContinuousMap.ext fun x => mul_smul g g' (TauCeti.TopCat.simplexMap σ x))

variable {n : ℕ}

/-- The operator `g^* - 1` of the cyclic resolution. -/
def diff (a : Cc p E n) : Cc p E n := pbC (shift E (Multiplicative.ofAdd (1 : ZMod p))) a - a

/-- The norm operator of the cyclic resolution. -/
def normC (a : Cc p E n) : Cc p E n := ∑ g : Cg p, pbC (shift E g) a

lemma val_diff (a : Cc p E n) (σ) :
    val (diff a) σ = val a (Multiplicative.ofAdd (1 : ZMod p) • σ) - val a σ := by
  rw [diff, val_sub, val_pbC]
  rfl

lemma val_normC (a : Cc p E n) (σ) :
    val (normC a) σ = ∑ g : Cg p, val a (g • σ) := by
  simp only [normC, val_sum, val_pbC]
  rfl

lemma diff_normC (a : Cc p E n) : diff (normC a) = 0 := by
  apply cochain_ext
  intro σ
  rw [val_diff, val_normC, val_normC, val_zero, sub_eq_zero]
  simp only [← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight _) _ _ fun _ => rfl

lemma normC_diff (a : Cc p E n) : normC (diff a) = 0 := by
  apply cochain_ext
  intro σ
  rw [val_normC, val_zero]
  simp only [val_diff, Finset.sum_sub_distrib, ← mul_smul]
  rw [sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.mulLeft _) _ _ fun _ => rfl

lemma dC_diff (a : Cc p E n) : dC (diff a) = diff (dC a) := by
  rw [diff, diff, dC_sub, pbC_dC]

lemma dC_normC (a : Cc p E n) : dC (normC a) = normC (dC a) := by
  simp only [normC, dC_sum, pbC_dC]

lemma diff_sub (a b : Cc p E n) : diff (a - b) = diff a - diff b := by
  simp only [diff, pbC_sub]
  abel

lemma normC_sub (a b : Cc p E n) : normC (a - b) = normC a - normC b := by
  simp only [normC, pbC_sub, Finset.sum_sub_distrib]

omit [Fact p.Prime] in
lemma pbC_comp {A D F : TopCat.{0}} (f : A ⟶ D) (g : D ⟶ F) (c : Cc p F n) :
    pbC f (pbC g c) = pbC (f ≫ g) c :=
  cochain_ext fun σ => by rw [val_pbC, val_pbC, val_pbC, Functor.map_comp]; rfl

include hq

lemma shift_pbC (g : Cg p) (x : Cc p B n) : pbC (shift E g) (pbC q x) = pbC q x := by
  rw [pbC_comp, show shift E g ≫ q = q from TopCat.ext fun _ => hq.map_smul g]

lemma diff_pbC (x : Cc p B n) : diff (pbC q x) = 0 := by
  rw [diff, shift_pbC hq, sub_self]

lemma diff_cup {i j : ℕ} (h : i + j = n) (a : Cc p E i) (x : Cc p B j) :
    diff (cupL i j n h a (pbC q x)) = cupL i j n h (diff a) (pbC q x) := by
  rw [diff, diff, pbC_cupL, shift_pbC hq, map_sub, LinearMap.sub_apply]

lemma normC_cup {i j : ℕ} (h : i + j = n) (a : Cc p E i) (x : Cc p B j) :
    normC (cupL i j n h a (pbC q x)) = cupL i j n h (normC a) (pbC q x) := by
  simp only [normC, pbC_cupL, shift_pbC hq, map_sum, LinearMap.sum_apply]

omit [ContinuousConstSMul (Cg p) E] in
lemma injective_pbC : Function.Injective (pbC (p := p) q (n := n)) := by
  intro a b hab
  refine cochain_ext fun σ => ?_
  obtain ⟨τ, rfl⟩ := hq.toSSet_map_app_surjective _ σ
  rw [← val_pbC, ← val_pbC, hab]

/-- An invariant cochain on the total space descends to the base. -/
lemma exists_pbC (a : Cc p E n) (ha : diff a = 0) : ∃ b, pbC q b = a := by
  have hv : ∀ σ, val a (Multiplicative.ofAdd (1 : ZMod p) • σ) = val a σ := fun σ =>
    sub_eq_zero.mp (by rw [← val_diff, ha, val_zero])
  have hi : ∀ (k : ℕ) σ, val a ((Multiplicative.ofAdd (1 : ZMod p)) ^ k • σ) = val a σ := by
    intro k
    induction k with
    | zero => intro σ; rw [pow_zero, one_smul]
    | succ k ih => intro σ; rw [pow_succ, mul_smul, ih, hv]
  refine ⟨ofVal fun σ => val a ((hq.toSSet_map_app_surjective _ σ).choose), cochain_ext ?_⟩
  intro τ
  rw [val_pbC, val_ofVal]
  obtain ⟨g, hg⟩ := (hq.toSSet_map_app_eq_iff _ τ).mp
    ((hq.toSSet_map_app_surjective _ ((TopCat.toSSet.map q).app _ τ)).choose_spec)
  have hg' : g • τ = ((hq.toSSet_map_app_surjective _ ((TopCat.toSSet.map q).app _ τ)).choose) :=
    hg
  rw [← hg']
  have : g = (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd g).val := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [this, hi]

/-- Exactness of `T,N` on cochains, using freeness on singular simplices. -/
lemma exists_diff (a : Cc p E n) (ha : normC a = 0) : ∃ b, diff b = a := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have := hq.isCancelSMul
  have hfree : ∀ (g : Cg p) (σ : (TopCat.toSSet.obj E) _⦋n⦌), g • σ = σ → g = 1 := by
    intro g σ hg
    have h := congrArg (fun τ => TauCeti.TopCat.simplexMap τ
      (SimplexCategory.toTopInitialVertex _)) hg
    exact IsCancelSMul.right_cancel g 1 _ (h.trans (one_smul _ _).symm)
  refine ⟨ofVal (orbPrim p (val a)), cochain_ext fun σ => ?_⟩
  rw [val_diff, val_ofVal]
  exact orbPrim_spec p hfree (val a) (fun τ => by rw [← val_normC, ha, val_zero]) σ

end Cover

section Chase

/-- The cohomology groups of a cyclic cover and its base. -/
abbrev H (p : ℕ) (Y : TopCat.{0}) (i : ℕ) : Type :=
  Y.singularCohomology (Fp p) (ZMod p) (Fp p) i

omit [Fact p.Prime] in
lemma primitive {Y : TopCat.{0}} {i : ℕ} (h : Subsingleton (H p Y (i + 1)))
    (u : Cc p Y (i + 1)) (hu : dC u = 0) : ∃ z, dC z = u := by
  let yc := (cochains p Y).moduleCatCyclesMk u (i + 1 + 1) (by simp) hu
  obtain ⟨z, hz⟩ := ((cochains p Y).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ i) yc).mp (h.elim _ _)
  refine ⟨z, ?_⟩
  have := congrArg ((cochains p Y).iCycles (i + 1)) hz
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at this
  exact this.trans (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)

variable {E B : TopCat.{0}} [MulAction (Cg p) E] [ContinuousConstSMul (Cg p) E]
  {q : E ⟶ B} (hq : IsQuotientCoveringMap q (Cg p))
  {s : Cc p E 0} {u : Cc p E 1} {e : Cc p B 2}
  (hs : normC s = one E) (hu : diff u = dC s) (he : pbC q e = dC u)

include hq hs hu he

/-- The two consecutive vanishing groups required to detect a coboundary. -/
lemma injective_chase {i : ℕ} (h₁ : Subsingleton (H p E (i + 1)))
    (h₂ : Subsingleton (H p E (i + 2))) (x : Cc p B (i + 1)) (hx : dC x = 0)
    (y : Cc p B (i + 2)) (hy : dC y = cupL 2 (i + 1) (i + 3) (by omega) e x) :
    ∃ b, dC b = x := by
  have hx' : dC (pbC q x) = 0 := by rw [← pbC_dC, hx, pbC_zero]
  obtain ⟨z, hz⟩ := primitive h₂ (cupL 1 (i + 1) (i + 2) (by omega) u (pbC q x) - pbC q y)
    (by rw [dC_sub, dC_cupL _ _ _ _ _ _ hx', ← pbC_dC, hy, pbC_cupL, he, sub_self])
  obtain ⟨w, hw⟩ := primitive h₁ (cupL 0 (i + 1) (i + 1) (zero_add _) s (pbC q x) - diff z)
    (by rw [dC_sub, dC_cupL _ _ _ _ _ _ hx', dC_diff, hz, diff_sub, diff_cup hq, hu,
      diff_pbC hq, sub_zero, sub_self])
  obtain ⟨b, hb⟩ := exists_pbC hq _ (diff_normC w)
  refine ⟨b, injective_pbC hq ?_⟩
  rw [pbC_dC, hb, dC_normC, hw, normC_sub, normC_diff, sub_zero, normC_cup hq, hs,
    cupL_one_left]

/-- Reversing the chase shifts the two required vanishing groups up by one. -/
lemma surjective_chase {i : ℕ} (h₁ : Subsingleton (H p E (i + 1)))
    (h₂ : Subsingleton (H p E (i + 2))) (y : Cc p B (i + 2)) (hy : dC y = 0) :
    ∃ x : Cc p B i, dC x = 0 ∧ ∃ b, dC b = cupL 2 i (i + 2) (by omega) e x - y := by
  obtain ⟨z, hz⟩ := primitive h₂ (pbC q y) (by rw [← pbC_dC, hy, pbC_zero])
  obtain ⟨v, hv⟩ := primitive h₁ (diff z) (by rw [dC_diff, hz, diff_pbC hq])
  obtain ⟨x, hx⟩ := exists_pbC hq _ (diff_normC v)
  have hx' : dC x = 0 := injective_pbC hq (by rw [pbC_dC, hx, dC_normC, hv, normC_diff, pbC_zero])
  have hpx : dC (pbC q x) = 0 := by rw [← pbC_dC, hx', pbC_zero]
  obtain ⟨w, hw⟩ := exists_diff hq (cupL 0 i i (zero_add _) s (pbC q x) - v)
    (by rw [normC_sub, normC_cup hq, hs, cupL_one_left, hx, sub_self])
  obtain ⟨b, hb⟩ := exists_pbC hq (cupL 1 i (i + 1) (by omega) u (pbC q x) - z - dC w)
    (by rw [diff_sub, diff_sub, diff_cup hq, hu, ← dC_diff, hw, dC_sub,
      dC_cupL _ _ _ _ _ _ hpx, hv, sub_self])
  refine ⟨x, hx', b, injective_pbC hq ?_⟩
  rw [pbC_dC, hb, dC_sub, dC_sub, dC_dC, sub_zero, dC_cupL _ _ _ _ _ _ hpx, hz,
    pbC_sub, pbC_cupL, he]

variable (ec : (cochains p B).cycles 2)
  (hc : (cochains p B).iCycles 2 ec = e)

include hc

/-- Cup product by the class of the resolution detects cohomology classes in high degree. -/
lemma injective_cup_of_vanishing {i : ℕ} (hi : 0 < i)
    (h₁ : Subsingleton (H p E i)) (h₂ : Subsingleton (H p E (i + 1))) :
    Function.Injective (B.singularCup (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom
      2 i (i + 2) (by omega) ((cochains p B).homologyπ 2 ec)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨xc, rfl⟩ := (cochains p B).moduleCat_homologyπ_surjective (i + 1) a
  rw [TopCat.singularCup_homologyπ] at ha
  obtain ⟨y, hy⟩ := ((cochains p B).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ (i + 2)) _).mp ha
  have hy' := congrArg ((cochains p B).iCycles (i + 3)) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, TauCeti.ChainComplex.iCycles_cupCycles,
    hc] at hy'
  have hx : dC ((cochains p B).iCycles (i + 1) xc) = 0 :=
    (cochains p B).moduleCat_d_iCycles_apply (i + 1) (i + 2) xc
  obtain ⟨b, hb⟩ := injective_chase hq hs hu he h₁ h₂ _ hx y hy'
  refine ((cochains p B).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ i) _).mpr ⟨b, HomologicalComplex.moduleCat_iCycles_injective _ _ ?_⟩
  exact (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans hb

/-- Cup product by the class of the resolution hits all classes in high degree. -/
lemma surjective_cup_of_vanishing {i : ℕ} (h₁ : Subsingleton (H p E (i + 1)))
    (h₂ : Subsingleton (H p E (i + 2))) :
    Function.Surjective (B.singularCup (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom
      2 i (i + 2) (by omega) ((cochains p B).homologyπ 2 ec)) := by
  intro a
  obtain ⟨yc, rfl⟩ := (cochains p B).moduleCat_homologyπ_surjective (i + 2) a
  have hy : dC ((cochains p B).iCycles (i + 2) yc) = 0 :=
    (cochains p B).moduleCat_d_iCycles_apply (i + 2) (i + 3) yc
  obtain ⟨x, hx, b, hb⟩ := surjective_chase hq hs hu he h₁ h₂ _ hy
  refine ⟨(cochains p B).homologyπ i ((cochains p B).moduleCatCyclesMk x (i + 1) (by simp) hx), ?_⟩
  rw [TopCat.singularCup_homologyπ, HomologicalComplex.moduleCat_homologyπ_eq_iff _
    (CochainComplex.prev_nat_succ (i + 1))]
  refine ⟨b, ?_⟩
  erw [TauCeti.ChainComplex.iCycles_cupCycles, hc, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact hb

end Chase

section Borel

variable (p) (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]
  [ContinuousConstSMul (Cg p) X]

/-- Total space of the principal cover of the Borel construction. -/
abbrev Total : TopCat.{0} := TopCat.of (universalGSpace (Cg p) × X)

/-- The Borel construction as an object of `TopCat`. -/
abbrev Base : TopCat.{0} := TopCat.of (borelSpace (Cg p) X)

/-- The canonical quotient map to the Borel construction. -/
def quotientMap : Total p X ⟶ Base p X :=
  TopCat.ofHom ⟨fun a => borelMk (Cg p) a.1 a.2,
    (BalancedProduct.isQuotientCoveringMap_mk X
      (isQuotientCoveringMap_classifyingSpaceProj (Cg p))).continuous⟩

lemma isCovering : IsQuotientCoveringMap (quotientMap p X) (Cg p) :=
  BalancedProduct.isQuotientCoveringMap_mk X (isQuotientCoveringMap_classifyingSpaceProj (Cg p))

/-- The projection on the first factor of the total space. -/
def projE : Total p X ⟶ EG p := TopCat.ofHom ContinuousMap.fst

/-- The projection on the first factor of the quotient. -/
def projB : Base p X ⟶ BG p := TopCat.ofHom (borelBaseProj (Cg p) X)

omit [Fact p.Prime] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] in
lemma vanishing_total {i : ℕ} (h : Subsingleton (H p (TopCat.of X) i)) :
    Subsingleton (H p (Total p X) i) := by
  let a := (Homeomorph.prodComm (universalGSpace (Cg p)) X).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (universalGSpace (Cg p)))
  let f := (a.singularCohomologyIso (Fp p) (ZMod p) (Fp p) i).toLinearEquiv
  exact ⟨fun x y => f.symm.injective (h.elim _ _)⟩

lemma shift_projE (g : Cg p) {i : ℕ} (a : Cc p (EG p) i) :
    pbC (shift (Total p X) g) (pbC (projE p X) a) = pbC (projE p X) (act g a) := by
  rw [act, pbC_comp, pbC_comp]
  rfl

lemma normC_section : normC (pbC (projE p X) sC) = one (Total p X) := by
  rw [← pbC_one (projE p X), ← Nop_sC, normC, Nop]
  simp only [shift_projE]
  exact (Preadditive.comp_sum _ _ _).symm

lemma diff_section : diff (pbC (projE p X) tC) = dC (pbC (projE p X) sC) := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [diff, shift_projE, ← pbC_sub, ← pbC_dC]
  exact congrArg _ Top_tC

lemma pbC_period : pbC (quotientMap p X) (pbC (projB p X) eTwo) = dC (pbC (projE p X) tC) := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [← pbC_dC, ← pbC_eTwo, pbC_comp, pbC_comp]
  rw [show quotientMap p X ≫ projB p X = projE p X ≫ proj p from
    TopCat.ext fun x => borelBaseProj_mk x.1 x.2]

/-- The cycle of the universal period class of degree two, constructed on the universal cover. -/
def universalCycle : (cochains p (BG p)).cycles 2 :=
  (cochains p (BG p)).moduleCatCyclesMk eTwo 3 (by simp) (by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    exact dC_eTwo)

/-- The degree-two class of the cyclic resolution. -/
def period : H p (BG p) 2 := (cochains p (BG p)).homologyπ 2 (universalCycle p)

/-- The cycle on the Borel space obtained by pulling back the universal cycle. -/
def periodCycle : (cochains p (Base p X)).cycles 2 :=
  HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap (projB p X)) 2 (universalCycle p)

omit [ContinuousConstSMul (Cg p) X] in
lemma periodCycle_value :
    (cochains p (Base p X)).iCycles 2 (periodCycle p X) = pbC (projB p X) eTwo := by
  rw [periodCycle, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  have h : (cochains p (BG p)).iCycles 2 (universalCycle p) = eTwo :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  erw [h]
  rfl

omit [ContinuousConstSMul (Cg p) X] in
lemma periodCycle_class :
    (cochains p (Base p X)).homologyπ 2 (periodCycle p X) =
      TopCat.singularCohomologyMap (projB p X) 2 (period p) := by
  unfold periodCycle period
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality]

/-- The map of (4.3) in degree `i`, with coefficients in `𝔽_p`. -/
abbrev mult (t : H p (BG p) 2) (i : ℕ) :=
  borelCupAction (X := X) (ZMod p) (Fp p) 2 i (i + 2) (by omega) t

/-- Injectivity needs vanishing on `X` only in the source degree and the next one. -/
lemma injective_period {i : ℕ} (hi : 0 < i)
    (h₁ : Subsingleton (H p (TopCat.of X) i)) (h₂ : Subsingleton (H p (TopCat.of X) (i + 1))) :
    Function.Injective (mult p X (period p) i) := by
  have h := injective_cup_of_vanishing (isCovering p X) (normC_section p X) (diff_section p X)
    (pbC_period p X) _ (periodCycle_value p X) hi (vanishing_total p X h₁) (vanishing_total p X h₂)
  rw [periodCycle_class] at h
  exact h

/-- Surjectivity needs vanishing on `X` only in the target degree and the previous one. -/
lemma surjective_period {i : ℕ} (h₁ : Subsingleton (H p (TopCat.of X) (i + 1)))
    (h₂ : Subsingleton (H p (TopCat.of X) (i + 2))) :
    Function.Surjective (mult p X (period p) i) := by
  have h := surjective_cup_of_vanishing (isCovering p X) (normC_section p X) (diff_section p X)
    (pbC_period p X) _ (periodCycle_value p X) (vanishing_total p X h₁) (vanishing_total p X h₂)
  rw [periodCycle_class] at h
  exact h

/-- **tom Dieck III.(4.7)** for `G = ℤ/p`. Any nonzero class of degree two is a period above the
cohomological bound for `X`, with surjectivity starting at the bound. -/
theorem high_degree {n : ℕ} (hX : ∀ i, n < i → Subsingleton (H p (TopCat.of X) i))
    {t : Coh p 2} (ht : t ≠ 0) (i : ℕ) :
    (n < i → Function.Bijective (mult p X t i)) ∧
      (n ≤ i → Function.Surjective (mult p X t i)) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_ne_zero p ht (period p)
  have hp : mult p X (period p) i = a • mult p X t i := by
    unfold mult
    rw [← ha, map_smul]
  have hs : n ≤ i → Function.Surjective (mult p X t i) := by
    intro hi y
    obtain ⟨x, hx⟩ := surjective_period p X (hX (i + 1) (by omega)) (hX (i + 2) (by omega)) y
    rw [hp, LinearMap.smul_apply] at hx
    exact ⟨a • x, by rw [map_smul, hx]⟩
  refine ⟨fun hi => ⟨?_, hs hi.le⟩, hs⟩
  intro x y h
  apply injective_period p X (by omega : 0 < i) (hX _ hi) (hX _ (by omega))
  rw [hp, LinearMap.smul_apply, LinearMap.smul_apply, h]

end Borel

end TopComb.BorelCyclicDegrees
