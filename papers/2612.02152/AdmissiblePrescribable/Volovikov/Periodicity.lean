module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Action
public import TauCeti.AlgebraicTopology.Singular.Coinvariants
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Periodicity of the mod `p` cohomology of `B(ℤ/p)`

Let `p` be a prime, `G = ℤ/p` (as `Multiplicative (ZMod p)`), `EG` Milnor's universal space
`TauCeti.universalGSpace G` (contractible) and `BG = TauCeti.classifyingSpace G` its orbit space.
Write `Hⁱ(-) = Hⁱ(-; 𝔽_p)` for TauCeti's singular cohomology with coefficients
`𝔽_p = 𝟙_ (ModuleCat 𝔽_p)` and `⌣` for `TopCat.singularCup` along the left unitors.

The main result `AdmissiblePrescribable.Volovikov.exists_injective_singularCup` gives a class
`e ∈ Hⁿ(BG)`, `n = periodicityDegree p` (`1` if `p = 2`, `2` otherwise), such that
`a ↦ e ⌣ a : Hⁱ(BG) → H^{n+i}(BG)` is injective for every `i`; in particular `e ≠ 0`
(`exists_ne_zero_injective_singularCup`). The cup product is taken with `e` on the **left**.

## Proof

Everything is done with singular cochains, avoiding local coefficients. Cochains of `BG` are the
`G`-invariant cochains of `EG` (pull-back `π^*` is injective, and invariant cochains descend,
`Periodicity.pbC_desc`), since singular simplices of `BG` lift to `EG` uniquely up to `G`
(`IsQuotientCoveringMap.toSSet_map_app_surjective`, `toSSet_map_app_eq_iff`). Let `g` be the
generator, `T = g^* - 1` and `N = ∑_h h^*` on cochains of `EG`. Since `G` acts freely on singular
simplices, choosing orbit representatives gives

* a `0`-cochain `s` with `N s = 1` (`Periodicity.Nop_sC`), and
* for every cochain `c` with `N c = 0` a cochain `t` with `T t = c` (`Periodicity.orbPrim_spec`).

For `p = 2`, `T = N` on `𝔽₂`-cochains, so `T (d s) = d 1 = 0` and `d s = π^* e₁`. For general `p`,
`N (d s) = d 1 = 0`, so `d s = T t`, then `T (d t) = 0` and `d t = π^* e₂`.

**The chase** (`Periodicity.homologyπ_eq_zero_of_chase`). Let `x` be a cocycle on `BG` with
`e ⌣ x = d y`. For `e = e₂`, `t ⌣ π^*x - π^*y` is a cocycle of positive degree on the contractible
space `EG`, hence equal to `d z`; applying `T` (which commutes with `⌣ π^*x`) shows that
`u = s ⌣ π^*x - T z` is a cocycle. For `e = e₁` take `u = s ⌣ π^*x - π^*y` directly. In both cases
`N u = (N s) ⌣ π^*x = π^*x`. If `x` has positive degree then `u = d z'` and
`π^*x = d (N z') = π^* d (desc (N z'))`, so `x` is a coboundary. In degree `0`, `u` is constant
(`EG` is contractible), so `N u = p u = 0` and `x = 0`.

Only the Leibniz rule, naturality and the unit law of the cochain cup product
(`TauCeti.ChainComplex.d_comp_cupCochain`, `cupCochain_naturality`,
`TopCat.cupCochain_constCochain_left`) and the vanishing of the positive-degree cohomology of a
contractible space are used; no group cohomology or local-coefficient comparison is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite TauCeti

namespace AdmissiblePrescribable.Volovikov

namespace Periodicity

section Free

variable (p : ℕ) {S : Type*} [MulAction (Multiplicative (ZMod p)) S]

/-- A chosen representative of the orbit of `x`. -/
def orbRep (x : S) : S :=
  (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod p)) S) x).out


theorem exists_smul_orbRep (x : S) : ∃ h : Multiplicative (ZMod p), h • orbRep p x = x := by
  obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.mp
    (Quotient.mk_out (s := MulAction.orbitRel (Multiplicative (ZMod p)) S) x)
  exact ⟨h⁻¹, by rw [orbRep, ← hh, inv_smul_smul]⟩

/-- The position of `x` in its orbit, relative to the chosen representative. -/
def orbIdx (x : S) : ZMod p :=
  Multiplicative.toAdd (exists_smul_orbRep p x).choose

theorem ofAdd_orbIdx_smul (x : S) : Multiplicative.ofAdd (orbIdx p x) • orbRep p x = x :=
  (exists_smul_orbRep p x).choose_spec

theorem orbRep_smul (h : Multiplicative (ZMod p)) (x : S) : orbRep p (h • x) = orbRep p x :=
  congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨h, rfl⟩))

theorem orbIdx_smul (hfree : ∀ (g : Multiplicative (ZMod p)) (x : S), g • x = x → g = 1)
    (h : Multiplicative (ZMod p)) (x : S) :
    orbIdx p (h • x) = Multiplicative.toAdd h + orbIdx p x := by
  have key : Multiplicative.ofAdd (orbIdx p (h • x)) = h * Multiplicative.ofAdd (orbIdx p x) := by
    have h1 := ofAdd_orbIdx_smul p (h • x)
    rw [orbRep_smul p] at h1
    have h2 : (h * Multiplicative.ofAdd (orbIdx p x)) • orbRep p x = h • x := by
      rw [mul_smul, ofAdd_orbIdx_smul p]
    have := hfree
      ((h * Multiplicative.ofAdd (orbIdx p x))⁻¹ * Multiplicative.ofAdd (orbIdx p (h • x)))
      (orbRep p x) (by rw [mul_smul, h1, ← h2, inv_smul_smul])
    exact (inv_mul_eq_one.mp this).symm
  simpa using congrArg Multiplicative.toAdd key

/-- The indicator of the chosen representatives. -/
def orbSec (x : S) : ZMod p := if orbIdx p x = 0 then 1 else 0

theorem sum_orbSec [NeZero p] (hfree : ∀ (g : Multiplicative (ZMod p)) (x : S), g • x = x → g = 1)
    (x : S) : ∑ h : Multiplicative (ZMod p), orbSec p (h • x) = 1 := by
  simp only [orbSec, orbIdx_smul p hfree]
  rw [Finset.sum_eq_single (Multiplicative.ofAdd (-orbIdx p x))]
  · simp
  · intro b _ hb
    refine ite_eq_right fun hb' => hb ?_
    rw [← ofAdd_toAdd b, eq_neg_of_add_eq_zero_left hb']
  · simp

/-- A primitive of a function with vanishing orbit sums. -/
def orbPrim [NeZero p] (c : S → ZMod p) (x : S) : ZMod p :=
  ∑ b : ZMod p, if b.val < (orbIdx p x).val then c (Multiplicative.ofAdd b • orbRep p x) else 0

theorem orbPrim_spec [NeZero p] [Fact (1 < p)]
    (hfree : ∀ (g : Multiplicative (ZMod p)) (x : S), g • x = x → g = 1)
    (c : S → ZMod p) (hc : ∀ x, ∑ h : Multiplicative (ZMod p), c (h • x) = 0) (x : S) :
    orbPrim p c (Multiplicative.ofAdd (1 : ZMod p) • x) - orbPrim p c x = c x := by
  have hsum : ∀ r : S, ∑ b : ZMod p, c (Multiplicative.ofAdd b • r) = 0 := fun r => by
    rw [← hc r]
    exact (Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl)
  simp only [orbPrim, orbRep_smul p, orbIdx_smul p hfree, toAdd_ofAdd]
  conv_rhs => rw [← ofAdd_orbIdx_smul p x]
  generalize orbRep p x = r
  generalize orbIdx p x = a
  have hav : a.val < p := ZMod.val_lt a
  by_cases hlt : a.val + 1 < p
  · have hv : (1 + a).val = a.val + 1 := by
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one, add_comm]
    rw [hv, ← Finset.sum_sub_distrib]
    trans ∑ b : ZMod p, if b = a then c (Multiplicative.ofAdd b • r) else 0
    swap
    · simp
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : b = a ↔ b.val = a.val := ZMod.val_injective p |>.eq_iff.symm
    by_cases h1 : b.val < a.val
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by rw [hb]; omega), sub_self]
    · by_cases h2 : b.val = a.val
      · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left (hb.mpr h2), sub_zero,
          hb.mpr h2]
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right (by rwa [hb]), sub_zero]
  · have hv : (1 + a).val = 0 := by
      rw [ZMod.val_eq_zero]
      have : a = ((p - 1 : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_zmod_val a]; congr 1; omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self]; ring
    simp only [hv, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, zero_sub]
    have : ∑ b : ZMod p, (if b.val < a.val then c (Multiplicative.ofAdd b • r) else 0) =
        ∑ b : ZMod p, c (Multiplicative.ofAdd b • r) -
          ∑ b : ZMod p, (if b = a then c (Multiplicative.ofAdd b • r) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : b = a ↔ b.val = a.val := ZMod.val_injective p |>.eq_iff.symm
      have hbv : b.val < p := ZMod.val_lt b
      by_cases h1 : b.val < a.val
      · rw [ite_eq_left h1, ite_eq_right (by rw [hb]; omega), sub_zero]
      · rw [ite_eq_right h1, ite_eq_left (by rw [hb]; omega), sub_self]
    rw [this, hsum, Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
    ring

end Free


/-! ### Singular cochains with coefficients in `𝔽_p` -/

section Cochains

variable (p : ℕ)

/-- The coefficient object `𝔽_p = 𝟙_ (ModuleCat 𝔽_p)`. -/
abbrev Fp : ModuleCat.{0} (ZMod p) := 𝟙_ (ModuleCat.{0} (ZMod p))

/-- The singular chain complex of `X` with coefficients in `𝔽_p`. -/
abbrev Ch (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} (ZMod p)) ℕ :=
  (TopCat.toSSet.obj X).chainComplex (Fp p)

/-- Singular `n`-cochains of `X` with values in `𝔽_p`. -/
abbrev Cc (X : TopCat.{0}) (n : ℕ) : Type := (Ch p X).X n ⟶ Fp p

/-- The singular cochain complex of `X` with coefficients in `𝔽_p`. -/
abbrev cochains (X : TopCat.{0}) : CochainComplex (ModuleCat.{0} (ZMod p)) ℕ :=
  X.singularCochainComplex (Fp p) (ZMod p) (Fp p)

variable {p}

/-- The coboundary of a cochain. -/
def dC {X : TopCat.{0}} {n : ℕ} (c : Cc p X n) : Cc p X (n + 1) := (Ch p X).d (n + 1) n ≫ c

theorem dC_add {X : TopCat.{0}} {n : ℕ} (c c' : Cc p X n) : dC (c + c') = dC c + dC c' :=
  Preadditive.comp_add _ _ _ _ _ _

theorem dC_sub {X : TopCat.{0}} {n : ℕ} (c c' : Cc p X n) : dC (c - c') = dC c - dC c' :=
  Preadditive.comp_sub _ _ _

theorem dC_zero {X : TopCat.{0}} {n : ℕ} : dC (0 : Cc p X n) = 0 :=
  Limits.comp_zero

theorem dC_sum {X : TopCat.{0}} {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → Cc p X n) :
    dC (∑ i ∈ s, c i) = ∑ i ∈ s, dC (c i) :=
  Preadditive.comp_sum _ _ _

theorem dC_dC {X : TopCat.{0}} {n : ℕ} (c : Cc p X n) : dC (dC c) = 0 := by
  rw [dC, dC, HomologicalComplex.d_comp_d_assoc, Limits.zero_comp]

/-- The values of a cochain on singular simplices. -/
def val {X : TopCat.{0}} {n : ℕ} (c : Cc p X n) : (TopCat.toSSet.obj X) _⦋n⦌ → ZMod p :=
  cochainValuesEquiv (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) (TopCat.toSSet.obj X) n c

/-- The cochain with prescribed values. -/
def ofVal {X : TopCat.{0}} {n : ℕ} (f : (TopCat.toSSet.obj X) _⦋n⦌ → ZMod p) : Cc p X n :=
  (cochainValuesEquiv (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) (TopCat.toSSet.obj X) n).symm f

@[simp]
theorem val_ofVal {X : TopCat.{0}} {n : ℕ} (f : (TopCat.toSSet.obj X) _⦋n⦌ → ZMod p) :
    val (ofVal f) = f :=
  (cochainValuesEquiv (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) (TopCat.toSSet.obj X)
    n).apply_symm_apply f

theorem cochain_ext {X : TopCat.{0}} {n : ℕ} {c c' : Cc p X n}
    (h : ∀ σ, val c σ = val c' σ) : c = c' :=
  (cochainValuesEquiv (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) (TopCat.toSSet.obj X)
    n).injective (funext h)

@[simp]
theorem val_add {X : TopCat.{0}} {n : ℕ} (c c' : Cc p X n) (σ) :
    val (c + c') σ = val c σ + val c' σ := by
  simp [val]

@[simp]
theorem val_sub {X : TopCat.{0}} {n : ℕ} (c c' : Cc p X n) (σ) :
    val (c - c') σ = val c σ - val c' σ := by
  simp [val]

@[simp]
theorem val_zero {X : TopCat.{0}} {n : ℕ} (σ) : val (0 : Cc p X n) σ = 0 := by
  simp [val]

@[simp]
theorem val_sum {X : TopCat.{0}} {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → Cc p X n)
    (σ) : val (∑ i ∈ s, c i) σ = ∑ i ∈ s, val (c i) σ := by
  simp [val]

/-- Pull-back of cochains along a continuous map. -/
def pbC {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (c : Cc p Y n) : Cc p X n :=
  (SSet.chainComplexMap (TopCat.toSSet.map f) (Fp p)).f n ≫ c

theorem val_pbC {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (c : Cc p Y n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    val (pbC f c) σ = val c ((TopCat.toSSet.map f).app _ σ) :=
  cochainValuesEquiv_chainComplexMap _ _ _ _ _ _ _

theorem pbC_add {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (c c' : Cc p Y n) :
    pbC f (c + c') = pbC f c + pbC f c' :=
  Preadditive.comp_add _ _ _ _ _ _

theorem pbC_sub {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (c c' : Cc p Y n) :
    pbC f (c - c') = pbC f c - pbC f c' :=
  Preadditive.comp_sub _ _ _

theorem pbC_zero {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} : pbC f (0 : Cc p Y n) = 0 :=
  Limits.comp_zero

theorem pbC_dC {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} (c : Cc p Y n) :
    pbC f (dC c) = dC (pbC f c) := by
  rw [pbC, dC, dC, pbC, ← Category.assoc, HomologicalComplex.Hom.comm, Category.assoc]

/-- The cup product of cochains. -/
def cupL {X : TopCat.{0}} (i j n : ℕ) (h : i + j = n) :
    Cc p X i →ₗ[ZMod p] Cc p X j →ₗ[ZMod p] Cc p X n :=
  TauCeti.ChainComplex.cupCochain (ZMod p) (X.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom
    i j n h

theorem pbC_cupL {X Y : TopCat.{0}} (f : X ⟶ Y) (i j n : ℕ) (h : i + j = n)
    (a : Cc p Y i) (b : Cc p Y j) :
    pbC f (cupL i j n h a b) = cupL i j n h (pbC f a) (pbC f b) :=
  (TauCeti.ChainComplex.cupCochain_naturality _ _ _ _ _ _
    (TopCat.alexanderWhitneyDiagonal_naturality f _) i j n h a b).symm

theorem dC_cupL {X : TopCat.{0}} (i j n : ℕ) (h : i + j = n) (a : Cc p X i)
    (b : Cc p X j) (hb : dC b = 0) :
    dC (cupL i j n h a b) = cupL (i + 1) j (n + 1) (by omega) (dC a) b := by
  rw [dC, cupL, TauCeti.ChainComplex.d_comp_cupCochain]
  have hb' : (Ch p X).d (j + 1) j ≫ b = 0 := hb
  rw [hb', map_zero, smul_zero, add_zero]
  rfl

/-- The constant `0`-cochain with value `1`. -/
def one (X : TopCat.{0}) : Cc p X 0 :=
  (TopCat.toSSet.obj X).constCochain (𝟙 (Fp p))

@[simp]
theorem val_one {X : TopCat.{0}} (σ) : val (one (p := p) X) σ = 1 := by
  rw [val, cochainValuesEquiv_apply, one, ← ModuleCat.comp_apply,
    SSet.ιChainComplex_constCochain]
  rfl

theorem dC_one (X : TopCat.{0}) : dC (one (p := p) X) = 0 :=
  (TopCat.toSSet.obj X).d_comp_constCochain _

theorem pbC_one {X Y : TopCat.{0}} (f : X ⟶ Y) : pbC f (one (p := p) Y) = one X :=
  cochain_ext fun σ => by rw [val_pbC, val_one, val_one]

theorem cupL_one_left {X : TopCat.{0}} (j : ℕ) (b : Cc p X j) :
    cupL 0 j j (zero_add j) (one X) b = b :=
  TopCat.cupCochain_constCochain_left X (e := 𝟙 (Fp p)) (η := 𝟙 _) rfl (by simp) _ b

end Cochains

/-! ### The universal cover `EG → BG` of `ℤ/p` -/

section Cover

variable (p : ℕ)

/-- The cyclic group of order `p`, written multiplicatively. -/
abbrev Cg : Type := Multiplicative (ZMod p)

/-- Milnor's universal space of `ℤ/p`. -/
abbrev EG : TopCat.{0} := TopCat.of (universalGSpace (Cg p))

/-- Milnor's classifying space of `ℤ/p`. -/
abbrev BG : TopCat.{0} := TopCat.of (classifyingSpace (Cg p))

/-- The orbit map `EG → BG`. -/
def proj : EG p ⟶ BG p :=
  TopCat.ofHom ⟨classifyingSpaceProj (Cg p), continuous_classifyingSpaceProj _⟩

theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (proj p) (Cg p) :=
  isQuotientCoveringMap_classifyingSpaceProj _

/-- Translation by a group element, as a map of spaces. -/
def gmap (h : Cg p) : EG p ⟶ EG p :=
  TopCat.ofHom ⟨(h • ·), continuous_const_smul h⟩

/-- Translation of singular simplices of `EG`. -/
def simplexSmul {n : SimplexCategoryᵒᵖ} (h : Cg p) (σ : (TopCat.toSSet.obj (EG p)).obj n) :
    (TopCat.toSSet.obj (EG p)).obj n :=
  (TopCat.toSSet.map (gmap p h)).app n σ

/-- The action of `ℤ/p` on the singular simplices of `EG`. -/
scoped instance instMulActionSimplex (n : SimplexCategoryᵒᵖ) :
    MulAction (Cg p) ((TopCat.toSSet.obj (EG p)).obj n) where
  smul := simplexSmul p
  one_smul σ := TauCeti.TopCat.simplexMap_injective
    (ContinuousMap.ext fun x => one_smul (Cg p) (TauCeti.TopCat.simplexMap σ x))
  mul_smul h h' σ := TauCeti.TopCat.simplexMap_injective
    (ContinuousMap.ext fun x => mul_smul h h' (TauCeti.TopCat.simplexMap σ x))

variable {p}

theorem smul_simplex_def {n : SimplexCategoryᵒᵖ} (h : Cg p)
    (σ : (TopCat.toSSet.obj (EG p)).obj n) :
    h • σ = (TopCat.toSSet.map (gmap p h)).app n σ := rfl

theorem eq_one_of_smul_simplex_eq {n : SimplexCategoryᵒᵖ} (h : Cg p)
    (σ : (TopCat.toSSet.obj (EG p)).obj n) (hσ : h • σ = σ) : h = 1 := by
  have := congrArg
    (fun τ => TauCeti.TopCat.simplexMap τ (SimplexCategory.toTopInitialVertex n.unop)) hσ
  exact IsCancelSMul.right_cancel h 1 _ (this.trans (one_smul _ _).symm)

theorem proj_smul_simplex {n : SimplexCategoryᵒᵖ} (h : Cg p)
    (σ : (TopCat.toSSet.obj (EG p)).obj n) :
    (TopCat.toSSet.map (proj p)).app n (h • σ) = (TopCat.toSSet.map (proj p)).app n σ :=
  TauCeti.TopCat.simplexMap_injective (by ext x; exact classifyingSpaceProj_smul h _)

theorem exists_smul_of_proj_eq {n : SimplexCategoryᵒᵖ} (σ σ' : (TopCat.toSSet.obj (EG p)).obj n)
    (hσ : (TopCat.toSSet.map (proj p)).app n σ = (TopCat.toSSet.map (proj p)).app n σ') :
    ∃ g : Cg p, g • σ' = σ := by
  obtain ⟨g, hg⟩ := ((isQuotientCoveringMap_proj p).toSSet_map_app_eq_iff σ σ').mp hσ
  exact ⟨g, hg⟩

/-- The action of a group element on cochains of `EG`. -/
def act (h : Cg p) {n : ℕ} (c : Cc p (EG p) n) : Cc p (EG p) n := pbC (gmap p h) c

theorem val_act (h : Cg p) {n : ℕ} (c : Cc p (EG p) n) (σ) : val (act h c) σ = val c (h • σ) :=
  val_pbC _ _ _

theorem dC_act (h : Cg p) {n : ℕ} (c : Cc p (EG p) n) : dC (act h c) = act h (dC c) :=
  (pbC_dC _ _).symm

theorem act_pbC (h : Cg p) {n : ℕ} (x : Cc p (BG p) n) : act h (pbC (proj p) x) = pbC (proj p) x :=
  cochain_ext fun σ => by rw [val_act, val_pbC, val_pbC, proj_smul_simplex]

theorem act_cupL_pbC (h : Cg p) {i j n : ℕ} (hij : i + j = n) (a : Cc p (EG p) i)
    (x : Cc p (BG p) j) :
    act h (cupL i j n hij a (pbC (proj p) x)) = cupL i j n hij (act h a) (pbC (proj p) x) := by
  rw [act, pbC_cupL]
  congr 1
  exact act_pbC h x

theorem act_eq_of_act_one [NeZero p] {n : ℕ} (c : Cc p (EG p) n)
    (hc : act (Multiplicative.ofAdd (1 : ZMod p)) c = c) (h : Cg p) : act h c = c := by
  have hv : ∀ σ, val c (Multiplicative.ofAdd (1 : ZMod p) • σ) = val c σ := fun σ => by
    rw [← val_act, hc]
  have key : ∀ (k : ℕ) σ, val c ((Multiplicative.ofAdd (1 : ZMod p)) ^ k • σ) = val c σ := by
    intro k
    induction k with
    | zero => intro σ; rw [pow_zero, one_smul]
    | succ k ih => intro σ; rw [pow_succ, mul_smul, ih, hv]
  refine cochain_ext fun σ => ?_
  rw [val_act]
  have : h = (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd h).val := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [this, key]

/-- The norm `∑_h h^*` on cochains of `EG`. -/
def Nop [NeZero p] {n : ℕ} (c : Cc p (EG p) n) : Cc p (EG p) n := ∑ h : Cg p, act h c

/-- The operator `g^* - 1` on cochains of `EG`, for the generator `g`. -/
def Top {n : ℕ} (c : Cc p (EG p) n) : Cc p (EG p) n :=
  act (Multiplicative.ofAdd (1 : ZMod p)) c - c

theorem val_Nop [NeZero p] {n : ℕ} (c : Cc p (EG p) n) (σ) :
    val (Nop c) σ = ∑ h : Cg p, val c (h • σ) := by
  simp only [Nop, val_sum, val_act]

theorem val_Top {n : ℕ} (c : Cc p (EG p) n) (σ) :
    val (Top c) σ = val c (Multiplicative.ofAdd (1 : ZMod p) • σ) - val c σ := by
  rw [Top, val_sub, val_act]

theorem dC_Nop [NeZero p] {n : ℕ} (c : Cc p (EG p) n) : dC (Nop c) = Nop (dC c) := by
  simp only [Nop, dC_sum, dC_act]

theorem dC_Top {n : ℕ} (c : Cc p (EG p) n) : dC (Top c) = Top (dC c) := by
  rw [Top, Top, dC_sub, dC_act]

theorem act_Nop [NeZero p] (h : Cg p) {n : ℕ} (c : Cc p (EG p) n) : act h (Nop c) = Nop c := by
  refine cochain_ext fun σ => ?_
  rw [val_act, val_Nop, val_Nop]
  simp only [← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl

theorem Nop_Top [NeZero p] {n : ℕ} (c : Cc p (EG p) n) : Nop (Top c) = 0 := by
  refine cochain_ext fun σ => ?_
  rw [val_Nop, val_zero]
  simp only [val_Top, Finset.sum_sub_distrib, ← mul_smul]
  rw [sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.mulLeft _) _ _ fun _ => rfl

theorem Nop_pbC [NeZero p] {n : ℕ} (x : Cc p (BG p) n) : Nop (pbC (proj p) x) = 0 :=
  cochain_ext fun σ => by
    simp only [val_Nop, val_pbC, proj_smul_simplex, Finset.sum_const, Finset.card_univ, val_zero]
    rw [Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem Top_pbC {n : ℕ} (x : Cc p (BG p) n) : Top (pbC (proj p) x) = 0 := by
  rw [Top, act_pbC, sub_self]

theorem Nop_cupL_pbC [NeZero p] {i j n : ℕ} (hij : i + j = n) (a : Cc p (EG p) i)
    (x : Cc p (BG p) j) :
    Nop (cupL i j n hij a (pbC (proj p) x)) = cupL i j n hij (Nop a) (pbC (proj p) x) := by
  simp only [Nop, act_cupL_pbC, map_sum, LinearMap.sum_apply]

theorem Top_cupL_pbC {i j n : ℕ} (hij : i + j = n) (a : Cc p (EG p) i) (x : Cc p (BG p) j) :
    Top (cupL i j n hij a (pbC (proj p) x)) = cupL i j n hij (Top a) (pbC (proj p) x) := by
  rw [Top, Top, act_cupL_pbC, map_sub, LinearMap.sub_apply]

/-- A chosen lift of a singular simplex of `BG` to `EG`. -/
def liftS {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (BG p)).obj n) :
    (TopCat.toSSet.obj (EG p)).obj n :=
  ((isQuotientCoveringMap_proj p).toSSet_map_app_surjective n σ).choose

theorem proj_liftS {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (BG p)).obj n) :
    (TopCat.toSSet.map (proj p)).app n (liftS σ) = σ :=
  ((isQuotientCoveringMap_proj p).toSSet_map_app_surjective n σ).choose_spec

/-- Descent of an invariant cochain of `EG` to `BG`. -/
def desc {n : ℕ} (c : Cc p (EG p) n) : Cc p (BG p) n := ofVal fun σ => val c (liftS σ)

theorem pbC_desc {n : ℕ} (c : Cc p (EG p) n) (hc : ∀ h, act h c = c) :
    pbC (proj p) (desc c) = c :=
  cochain_ext fun τ => by
    rw [val_pbC, desc, val_ofVal]
    obtain ⟨g, hg⟩ := exists_smul_of_proj_eq (liftS ((TopCat.toSSet.map (proj p)).app _ τ)) τ
      (proj_liftS _)
    rw [← hg, ← val_act, hc]

theorem pbC_injective {n : ℕ} : Function.Injective (pbC (p := p) (proj p) (n := n)) := by
  intro a b hab
  refine cochain_ext fun σ => ?_
  obtain ⟨τ, rfl⟩ := (isQuotientCoveringMap_proj p).toSSet_map_app_surjective _ σ
  rw [← val_pbC, ← val_pbC, hab]

/-- A `0`-cocycle on the contractible space `EG` is constant. -/
theorem val_eq_of_dC_eq_zero (u : Cc p (EG p) 0) (hu : dC u = 0)
    (σ τ : (TopCat.toSSet.obj (EG p)) _⦋0⦌) : val u σ = val u τ := by
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic (universalGSpace (Cg p))
  let c : EG p ⟶ EG p := TopCat.ofHom (ContinuousMap.const _ y)
  have hH := TopCat.Homotopy.congr_singularCohomologyMap (f := 𝟙 (EG p)) (g := c) H
    (Fp p) (ZMod p) (Fp p) 0
  let z : (cochains p (EG p)).cycles 0 :=
    (cochains p (EG p)).moduleCatCyclesMk u 1 (by simp) hu
  rw [TopCat.singularCohomologyMap_id] at hH
  have h1 := ConcreteCategory.congr_hom hH ((cochains p (EG p)).homologyπ 0 z)
  have h2 : TopCat.singularCohomologyMap c 0 ((cochains p (EG p)).homologyπ 0 z) =
      (cochains p (EG p)).homologyπ 0
        (HomologicalComplex.cyclesMap (TopCat.singularCochainComplexMap c) 0 z) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  rw [ConcreteCategory.id_apply, h2] at h1
  obtain ⟨y', hy'⟩ := ((cochains p (EG p)).moduleCat_homologyπ_eq_iff
    CochainComplex.prev_nat_zero _ _).mp h1
  rw [(cochains p (EG p)).shape 0 0 (by simp), HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    at hy'
  have hz : (cochains p (EG p)).iCycles 0 z = u :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  rw [hz] at hy'
  have hu' : u = pbC c u := (sub_eq_zero.mp hy'.symm)
  have hc : ∀ ρ : (TopCat.toSSet.obj (EG p)) _⦋0⦌,
      (TopCat.toSSet.map c).app _ ρ = (TopCat.toSSet.map c).app _ σ := fun ρ =>
    TauCeti.TopCat.simplexMap_injective (ContinuousMap.ext fun _ => rfl)
  rw [hu', val_pbC, val_pbC, hc τ]

/-- Positive-degree cocycles on the contractible space `EG` are coboundaries. -/
theorem exists_dC_eq (j : ℕ) (u : Cc p (EG p) (j + 1)) (hu : dC u = 0) :
    ∃ z : Cc p (EG p) j, dC z = u := by
  let zc : (cochains p (EG p)).cycles (j + 1) :=
    (cochains p (EG p)).moduleCatCyclesMk u (j + 1 + 1) (by simp) hu
  have hZ := TauCeti.isZero_singularCohomology_of_contractibleSpace (Fp p) (ZMod p) (Fp p) (EG p)
    (Nat.succ_ne_zero j)
  have : Subsingleton ((EG p).singularCohomology (Fp p) (ZMod p) (Fp p) (j + 1)) :=
    ModuleCat.subsingleton_of_isZero hZ
  obtain ⟨z, hz⟩ := ((cochains p (EG p)).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ j) zc).mp (Subsingleton.elim _ _)
  refine ⟨z, ?_⟩
  have := congrArg ((cochains p (EG p)).iCycles (j + 1)) hz
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at this
  exact this.trans (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)

end Cover

/-! ### The chase -/

section Chase

variable {p : ℕ}

theorem Nop_sub [NeZero p] {n : ℕ} (a b : Cc p (EG p) n) : Nop (a - b) = Nop a - Nop b := by
  simp only [Nop, act, pbC_sub, Finset.sum_sub_distrib]

/-- The section `s` of the orbit map on vertices: `N s = 1`. -/
def sC [NeZero p] : Cc p (EG p) 0 := ofVal (orbSec p)

theorem Nop_sC [NeZero p] : Nop (sC (p := p)) = one (EG p) :=
  cochain_ext fun σ => by
    rw [val_Nop, val_one]
    simp only [sC, val_ofVal]
    exact sum_orbSec p eq_one_of_smul_simplex_eq σ

/-- **The descent step.** If `x` is a cocycle on `BG` and `s ⌣ π^*x - w` is a cocycle on `EG`
for some `w` with `N w = 0`, then `x` is a coboundary. -/
theorem homologyπ_eq_zero_of_chase [NeZero p] {i : ℕ} (x : Cc p (BG p) i) (hx : dC x = 0)
    (w : Cc p (EG p) i) (hw : Nop w = 0)
    (hu : dC (cupL 0 i i (zero_add i) sC (pbC (proj p) x) - w) = 0) :
    (cochains p (BG p)).homologyπ i
      ((cochains p (BG p)).moduleCatCyclesMk x (i + 1) (by simp) hx) = 0 := by
  have hN : Nop (cupL 0 i i (zero_add i) sC (pbC (proj p) x) - w) = pbC (proj p) x := by
    rw [Nop_sub, Nop_cupL_pbC, Nop_sC, cupL_one_left, hw, sub_zero]
  cases i with
  | zero =>
    have h0 : pbC (proj p) x = 0 := by
      rw [← hN]
      refine cochain_ext fun σ => ?_
      rw [val_Nop, val_zero]
      simp only [val_eq_of_dC_eq_zero _ hu _ σ, Finset.sum_const, Finset.card_univ]
      rw [Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    obtain rfl : x = 0 := pbC_injective (h0.trans (pbC_zero _).symm)
    have : (cochains p (BG p)).moduleCatCyclesMk (0 : Cc p (BG p) 0) (0 + 1) (by simp) hx = 0 :=
      HomologicalComplex.moduleCat_iCycles_injective _ _
        ((HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans (map_zero _).symm)
    rw [this, map_zero]
  | succ j =>
    obtain ⟨z, hz⟩ := exists_dC_eq j _ hu
    have hx' : x = dC (desc (Nop z)) := by
      apply pbC_injective
      rw [pbC_dC, pbC_desc _ fun h => act_Nop h z, dC_Nop, hz, hN]
    refine ((cochains p (BG p)).moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ j)
      _).mpr ⟨desc (Nop z), HomologicalComplex.moduleCat_iCycles_injective _ _ ?_⟩
    have hmk : (cochains p (BG p)).iCycles (j + 1)
        ((cochains p (BG p)).moduleCatCyclesMk x (j + 1 + 1) (by simp) hx) = x :=
      HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
    exact (HomologicalComplex.moduleCat_iCycles_toCycles_apply ..).trans (hx'.symm.trans hmk.symm)

end Chase

/-! ### The degree-two class -/

section DegreeTwo

variable {p : ℕ}

theorem Top_sub {n : ℕ} (a b : Cc p (EG p) n) : Top (a - b) = Top a - Top b := by
  simp only [Top, act, pbC_sub]
  abel

/-- A cochain `t` with `(g - 1) t = d s`. -/
def tC [NeZero p] : Cc p (EG p) 1 := ofVal (orbPrim p (val (dC (sC (p := p)))))

theorem Top_tC [NeZero p] [Fact (1 < p)] : Top (tC (p := p)) = dC sC :=
  cochain_ext fun σ => by
    rw [val_Top]
    simp only [tC, val_ofVal]
    exact orbPrim_spec p eq_one_of_smul_simplex_eq _
      (fun y => by rw [← val_Nop, ← dC_Nop, Nop_sC, dC_one, val_zero]) σ

theorem act_dC_tC [NeZero p] [Fact (1 < p)] (h : Cg p) : act h (dC (tC (p := p))) = dC tC :=
  act_eq_of_act_one _ (sub_eq_zero.mp (show Top (dC tC) = 0 by rw [← dC_Top, Top_tC, dC_dC])) h

/-- The cocycle representing the periodicity class in degree two. -/
def eTwo [NeZero p] : Cc p (BG p) 2 := desc (dC (tC (p := p)))

theorem pbC_eTwo [NeZero p] [Fact (1 < p)] : pbC (proj p) (eTwo (p := p)) = dC tC :=
  pbC_desc _ act_dC_tC

theorem dC_eTwo [NeZero p] [Fact (1 < p)] : dC (eTwo (p := p)) = 0 :=
  pbC_injective (by rw [pbC_dC, pbC_eTwo, dC_dC, pbC_zero])

theorem homologyπ_eq_zero_two [NeZero p] [Fact (1 < p)] {i : ℕ} (x : Cc p (BG p) i)
    (hx : dC x = 0) (y : Cc p (BG p) (i + 1))
    (hy : dC y = cupL 2 i (i + 1 + 1) (by omega) eTwo x) :
    (cochains p (BG p)).homologyπ i
      ((cochains p (BG p)).moduleCatCyclesMk x (i + 1) (by simp) hx) = 0 := by
  have hpx : dC (pbC (proj p) x) = 0 := by rw [← pbC_dC, hx, pbC_zero]
  obtain ⟨z, hz⟩ := exists_dC_eq i
    (cupL 1 i (i + 1) (add_comm 1 i) tC (pbC (proj p) x) - pbC (proj p) y) (by
      rw [dC_sub, dC_cupL _ _ _ _ _ _ hpx, ← pbC_dC, hy, pbC_cupL, pbC_eTwo, sub_self])
  refine homologyπ_eq_zero_of_chase x hx (Top z) (Nop_Top z) ?_
  rw [dC_sub, dC_cupL _ _ _ _ _ _ hpx, dC_Top, hz, Top_sub, Top_cupL_pbC, Top_tC, Top_pbC,
    sub_zero, sub_self]

end DegreeTwo

/-! ### The degree-one class for `p = 2` -/

section DegreeOne

theorem sum_cg_two {M : Type*} [AddCommMonoid M] (f : Cg 2 → M) :
    ∑ h, f h = f 1 + f (Multiplicative.ofAdd 1) := by
  rw [show (Finset.univ : Finset (Cg 2)) = {1, Multiplicative.ofAdd 1} by decide,
    Finset.sum_pair (by decide)]

theorem Top_sC_two : Top (sC (p := 2)) = one (EG 2) :=
  cochain_ext fun σ => by
    have hs := congrArg (fun c => val c σ) (Nop_sC (p := 2))
    simp only [val_Nop, val_one, sum_cg_two, one_smul] at hs
    rw [val_Top, val_one, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
    exact hs

theorem act_dC_sC_two (h : Cg 2) : act h (dC (sC (p := 2))) = dC sC :=
  act_eq_of_act_one _ (sub_eq_zero.mp (show Top (dC sC) = 0 by
    rw [← dC_Top, Top_sC_two, dC_one])) h

/-- The cocycle representing the periodicity class in degree one, for `p = 2`. -/
def eOne : Cc 2 (BG 2) 1 := desc (dC (sC (p := 2)))

theorem pbC_eOne : pbC (proj 2) eOne = dC sC :=
  pbC_desc _ act_dC_sC_two

theorem dC_eOne : dC eOne = 0 :=
  pbC_injective (by rw [pbC_dC, pbC_eOne, dC_dC, pbC_zero])

theorem homologyπ_eq_zero_one {i : ℕ} (x : Cc 2 (BG 2) i) (hx : dC x = 0) (y : Cc 2 (BG 2) i)
    (hy : dC y = cupL 1 i (i + 1) (add_comm 1 i) eOne x) :
    (cochains 2 (BG 2)).homologyπ i
      ((cochains 2 (BG 2)).moduleCatCyclesMk x (i + 1) (by simp) hx) = 0 := by
  have hpx : dC (pbC (proj 2) x) = 0 := by rw [← pbC_dC, hx, pbC_zero]
  refine homologyπ_eq_zero_of_chase x hx (pbC (proj 2) y) (Nop_pbC y) ?_
  rw [dC_sub, dC_cupL _ _ _ _ _ _ hpx, ← pbC_dC, hy, pbC_cupL, pbC_eOne, sub_self]

end DegreeOne

/-! ### Assembly -/

section Assembly

/-- Reduction of the injectivity of `e ⌣ -` on cohomology to a statement about cochains: if every
cocycle `x` with `e ⌣ x` a coboundary is itself a coboundary, then `e ⌣ -` is injective. -/
theorem injective_singularCup_of_chase {p : ℕ} (n : ℕ) (ec : (cochains p (BG p)).cycles n)
    (hchase : ∀ (i j : ℕ) (h : n + i = j + 1) (x : Cc p (BG p) i) (hx : dC x = 0)
      (y : Cc p (BG p) j),
      dC y = cupL n i (j + 1) h ((cochains p (BG p)).iCycles n ec) x →
      (cochains p (BG p)).homologyπ i
        ((cochains p (BG p)).moduleCatCyclesMk x (i + 1) (by simp) hx) = 0)
    (hn : n ≠ 0) (i m : ℕ) (h : n + i = m) :
    Function.Injective ((BG p).singularCup (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom n i m h
      ((cochains p (BG p)).homologyπ n ec)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨xc, rfl⟩ := (cochains p (BG p)).moduleCat_homologyπ_surjective i a
  rw [TopCat.singularCup_homologyπ] at ha
  obtain ⟨y, hy⟩ := ((cochains p (BG p)).moduleCat_homologyπ_eq_zero_iff
    (CochainComplex.prev_nat_succ j) _).mp ha
  have hy' := congrArg ((cochains p (BG p)).iCycles (j + 1)) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    TauCeti.ChainComplex.iCycles_cupCycles] at hy'
  have hx : dC ((cochains p (BG p)).iCycles i xc) = 0 :=
    (cochains p (BG p)).moduleCat_d_iCycles_apply i (i + 1) xc
  have hxc : xc = (cochains p (BG p)).moduleCatCyclesMk ((cochains p (BG p)).iCycles i xc)
      (i + 1) (by simp) hx :=
    HomologicalComplex.moduleCat_iCycles_injective _ _
      (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm
  rw [hxc]
  exact hchase i j h _ hx y hy'

/-- Internal form of `exists_injective_singularCup_two`. -/
theorem exists_injective_singularCup_two' (p : ℕ) [Fact p.Prime] :
    ∃ e : (BG p).singularCohomology (Fp p) (ZMod p) (Fp p) 2, ∀ (i m : ℕ) (h : 2 + i = m),
      Function.Injective
        ((BG p).singularCup (ZMod p) (λ_ (Fp p)).inv (λ_ (Fp p)).hom 2 i m h e) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  refine ⟨_, injective_singularCup_of_chase 2
    ((cochains p (BG p)).moduleCatCyclesMk eTwo 3 (by simp) dC_eTwo) ?_ two_ne_zero⟩
  intro i j h x hx y hy
  obtain rfl : j = i + 1 := by omega
  have hmk : (cochains p (BG p)).iCycles 2
      ((cochains p (BG p)).moduleCatCyclesMk eTwo 3 (by simp) dC_eTwo) = eTwo :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  exact homologyπ_eq_zero_two x hx y
    (hy.trans (congrArg (fun e => cupL 2 i (i + 1 + 1) h e x) hmk))

/-- Internal form of `exists_injective_singularCup_one`. -/
theorem exists_injective_singularCup_one' :
    ∃ e : (BG 2).singularCohomology (Fp 2) (ZMod 2) (Fp 2) 1, ∀ (i m : ℕ) (h : 1 + i = m),
      Function.Injective
        ((BG 2).singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom 1 i m h e) := by
  refine ⟨_, injective_singularCup_of_chase 1
    ((cochains 2 (BG 2)).moduleCatCyclesMk eOne 2 (by simp) dC_eOne) ?_ one_ne_zero⟩
  intro i j h x hx y hy
  obtain rfl : j = i := by omega
  have hmk : (cochains 2 (BG 2)).iCycles 1
      ((cochains 2 (BG 2)).moduleCatCyclesMk eOne 2 (by simp) dC_eOne) = eOne :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  exact homologyπ_eq_zero_one x hx y (hy.trans (congrArg (fun e => cupL 1 _ _ h e x) hmk))

/-- The unit class of `H⁰(B(ℤ/p); 𝔽_p)` is nonzero. -/
theorem homologyπ_constSingularCocycle_ne_zero (p : ℕ) [Fact p.Prime] :
    (cochains p (BG p)).homologyπ 0 ((BG p).constSingularCocycle (ZMod p) (𝟙 (Fp p))) ≠ 0 := by
  intro h
  have h0 := HomologicalComplex.moduleCat_eq_zero_of_homologyπ_eq_zero _ (by simp) _ h
  have h1 := congrArg ((cochains p (BG p)).iCycles 0) h0
  rw [TopCat.iCycles_constSingularCocycle, map_zero] at h1
  have h2 : (one (BG p) : Cc p (BG p) 0) = 0 := h1
  have := congrArg (fun c => val c (TopCat.toSSetObj₀Equiv.symm (classifyingSpaceBasepoint _))) h2
  simp only [val_one, val_zero] at this
  exact one_ne_zero this

end Assembly

end Periodicity

open Periodicity

/-! ### Periodicity of `H^*(B(ℤ/p); 𝔽_p)` -/

/-- **Periodicity in degree two.** For every prime `p` there is a class
`e ∈ H²(B(ℤ/p); 𝔽_p)` such that `a ↦ e ⌣ a : Hⁱ(B(ℤ/p); 𝔽_p) → Hᵐ(B(ℤ/p); 𝔽_p)`, `m = 2 + i`,
is injective for every `i`. -/
theorem exists_injective_singularCup_two (p : ℕ) [Fact p.Prime] :
    ∃ e : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) 2,
      ∀ (i m : ℕ) (h : 2 + i = m),
        Function.Injective ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCup
          (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom 2 i m h e) :=
  exists_injective_singularCup_two' p

/-- **Periodicity in degree one for `p = 2`.** There is a class `e ∈ H¹(B(ℤ/2); 𝔽₂)` such that
`a ↦ e ⌣ a : Hⁱ(B(ℤ/2); 𝔽₂) → Hᵐ(B(ℤ/2); 𝔽₂)`, `m = 1 + i`, is injective for every `i`. -/
theorem exists_injective_singularCup_one :
    ∃ e : (TopCat.of (classifyingSpace (Multiplicative (ZMod 2)))).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1,
      ∀ (i m : ℕ) (h : 1 + i = m),
        Function.Injective ((TopCat.of (classifyingSpace (Multiplicative (ZMod 2)))).singularCup
          (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 1 i m h e) :=
  exists_injective_singularCup_one'

/-- The degree of the periodicity class of `H^*(B(ℤ/p); 𝔽_p)`: `1` for `p = 2` and `2`
otherwise. -/
def periodicityDegree (p : ℕ) : ℕ := if p = 2 then 1 else 2

/-- **Periodicity of `H^*(B(ℤ/p); 𝔽_p)`.** For a prime `p`, let `n = periodicityDegree p`, that is
`n = 1` if `p = 2` and `n = 2` otherwise. There is a class `e ∈ Hⁿ(B(ℤ/p); 𝔽_p)` such that for
every `i` the cup product `a ↦ e ⌣ a : Hⁱ(B(ℤ/p); 𝔽_p) → Hᵐ(B(ℤ/p); 𝔽_p)`, `m = n + i`, is
injective. Here `B(ℤ/p)` is Milnor's classifying space
`TauCeti.classifyingSpace (Multiplicative (ZMod p))`, cohomology is TauCeti's singular cohomology
with coefficients `𝔽_p = 𝟙_ (ModuleCat 𝔽_p)` and the cup product is `TopCat.singularCup` along the
left unitors, as in `TauCeti.lsCupLength`. The class `e` is cupped on the left. -/
theorem exists_injective_singularCup (p : ℕ) [Fact p.Prime] :
    ∃ e : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p)))
        (periodicityDegree p),
      ∀ (i m : ℕ) (h : periodicityDegree p + i = m),
        Function.Injective ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCup
          (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom (periodicityDegree p) i m h e) := by
  by_cases hp : p = 2
  · subst hp
    exact exists_injective_singularCup_one
  · rw [show periodicityDegree p = 2 from ite_eq_right hp]
    exact exists_injective_singularCup_two p

/-- A class `e ∈ Hⁿ(B(ℤ/p); 𝔽_p)` such that `e ⌣ -` is injective in every degree is nonzero
(apply injectivity in degree `0` to the unit class). -/
theorem ne_zero_of_injective_singularCup (p : ℕ) [Fact p.Prime] {n : ℕ}
    (e : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) n)
    (he : ∀ (i m : ℕ) (h : n + i = m),
      Function.Injective ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCup
        (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom n i m h e)) :
    e ≠ 0 := by
  rintro rfl
  refine homologyπ_constSingularCocycle_ne_zero p (he 0 n (add_zero n) ?_)
  rw [map_zero, LinearMap.zero_apply, map_zero]

/-- **Periodicity of `H^*(B(ℤ/p); 𝔽_p)`, with `e ≠ 0`.** -/
theorem exists_ne_zero_injective_singularCup (p : ℕ) [Fact p.Prime] :
    ∃ e : (TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCohomology
        (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p)))
        (periodicityDegree p),
      e ≠ 0 ∧ ∀ (i m : ℕ) (h : periodicityDegree p + i = m),
        Function.Injective ((TopCat.of (classifyingSpace (Multiplicative (ZMod p)))).singularCup
          (ZMod p) (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod p)))).hom (periodicityDegree p) i m h e) := by
  obtain ⟨e, he⟩ := exists_injective_singularCup p
  exact ⟨e, ne_zero_of_injective_singularCup p e he, he⟩

end AdmissiblePrescribable.Volovikov
