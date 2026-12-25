module

public import TopComb.Index.FadellHusseini.Spheres
public import TopComb.Index.GroupGenusJoin
public import TopComb.Dimension.FreeActionGenus
public import TopComb.Dimension.PaperLib
public import TopComb.Basic.AverageGroup

@[expose] public section

/-!
# Bourgin–Yang theorems for `(ℤ/2)^k`: the size of zero sets

Let `G = (ℤ/2)^k` act on a normal space `X`, and let continuous functions `φⱼ : X → ℝ`, `j < N`,
transform by characters `χ_{Sⱼ}`. Let `e = ∏ⱼ ∑_{i ∈ Sⱼ} Xᵢ ∈ 𝔽₂[X₀, …, X_{k-1}]` be the Euler
class of the target representation, and let `Z` be a closed invariant set that contains the common
zeros of the `φⱼ`.

* `prod_mul_euler_mem_index_of_genusLE`: if the Schwarz genus of `Z` is at most `n`, then
  `(∏_{c < n} ∑_{i ∈ T_c} Xᵢ) * e ∈ index X` for all characters `χ_{T_c}`. A cover of `Z` by `n`
  orbit slices gives `n` functions on `Z` without common zero that transform by the `χ_{T_c}`;
  they extend equivariantly to `X`, and together with the `φⱼ` they have no common zero.
* `sum_lt_card_add_of_genusLE`: for `X = ∏ S^{nᵢ}` with the antipodal actions on the factors, and
  `e ∉ ⟨X₀^{n₀+1}, …, X_{k-1}^{n_{k-1}+1}⟩`, the genus of `Z` is larger than `∑ nᵢ - N`.
* `sum_le_card_add_coveringDim_zeros`: under the same hypothesis the zero set of an equivariant
  map `∏ S^{nᵢ} → ⨁ⱼ ℝ_{χ_{Sⱼ}}` has covering dimension at least `∑ nᵢ - N`.
* `sum_le_sum_add_coveringDim_zeros`: the zero set of a map `∏ S^{nᵢ} → ⨁ᵢ ℝ^{cᵢ}`, `cᵢ ≤ nᵢ`, whose
  block `i` is odd in the factor `i` and even in the others has covering dimension at least
  `∑ (nᵢ - cᵢ)`.
* `le_add_coveringDim_zeros`: the zero set of an odd map `Sⁿ → ℝᵐ` has covering dimension at
  least `n - m` (D. G. Bourgin, *On some separation and mapping theorems*, Comment. Math.
  Helv. 29 (1955), 199–214; C.-T. Yang, *On theorems of Borsuk–Ulam, Kakutani–Yamabe–Yujobô and
  Dyson, I*, Ann. of Math. 60 (1954), 262–282).

These are Bourgin–Yang theorems for the ideal-valued index of E. Fadell and S. Husseini, *An
ideal-valued cohomological index theory with applications to Borsuk–Ulam and Bourgin–Yang
theorems*, Ergodic Theory Dynam. Systems 8* (1988), 73–85. Lower bounds for the dimension of zero
sets of maps on products of spheres are the subject of Z. Dzedzej, A. Idzik and M. Izydorek,
*Borsuk–Ulam type theorems on product spaces II*, Topol. Methods Nonlinear Anal. 14 (1999),
345–352. The index form for open neighbourhoods of the zero set is
`TopComb.FadellHusseini.mul_euler_mem_index`.
-/

noncomputable section

open Finset

namespace TopComb.FadellHusseini

open MvPolynomial Examples GroupGenus
open Height (F)

variable {k : ℕ}

/-! ### Real characters -/

/-- The real character `χ_S : (ℤ/2)^k → {1, -1} ⊆ ℝ`. -/
def realChar (S : Finset (Fin k)) (g : E2 k) : ℝ :=
  (-1) ^ (Multiplicative.toAdd (charOf S g)).val

theorem realChar_mul (S : Finset (Fin k)) (g h : E2 k) :
    realChar S (g * h) = realChar S g * realChar S h := by
  rw [realChar, realChar, realChar, map_mul, ← coe_toUnits, ← coe_toUnits, ← coe_toUnits, map_mul]
  push_cast
  rfl

theorem realChar_one (S : Finset (Fin k)) : realChar S 1 = 1 := by
  rw [realChar, map_one]
  simp

theorem realChar_ne_zero (S : Finset (Fin k)) (g : E2 k) : realChar S g ≠ 0 :=
  pow_ne_zero _ (by norm_num)

theorem realChar_mulSingle (S : Finset (Fin k)) (i : Fin k) :
    realChar S (Pi.mulSingle i (Multiplicative.ofAdd 1)) = if i ∈ S then -1 else 1 := by
  have h : ∏ l ∈ S, (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) : E2 k) l =
      if i ∈ S then Multiplicative.ofAdd 1 else 1 := by
    simp only [Pi.mulSingle_apply]
    exact prod_ite_eq' S i _
  rw [realChar, charOf_apply, h]
  split_ifs
  · rw [toAdd_ofAdd, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  · simp

/-- A function that changes sign as prescribed under the generators of `(ℤ/2)^k` transforms by the
corresponding character. -/
theorem apply_smul_of_generators {X : Type*} [MulAction (E2 k) X] {S : Finset (Fin k)} {f : X → ℝ}
    (h : ∀ i x, f ((Pi.mulSingle i (Multiplicative.ofAdd 1) : E2 k) • x) =
      (if i ∈ S then -1 else 1) * f x) (g : E2 k) (x : X) : f (g • x) = realChar S g * f x := by
  let M : Submonoid (E2 k) :=
    { carrier := {g | ∀ x, f (g • x) = realChar S g * f x}
      one_mem' := fun x => by rw [one_smul, realChar_one, one_mul]
      mul_mem' := fun {a b} ha hb x => by rw [mul_smul, ha, hb, realChar_mul, mul_assoc] }
  suffices hg : g ∈ M from hg x
  rw [← univ_prod_mulSingle g]
  refine Submonoid.prod_mem _ fun i _ => ?_
  have h2 : g i = 1 ∨ g i = Multiplicative.ofAdd 1 :=
    (show ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 by decide) _
  rcases h2 with h1 | h1
  · rw [h1, Pi.mulSingle_one]
    exact M.one_mem
  · rw [h1]
    exact fun x => by rw [h, realChar_mulSingle]

/-! ### Functions from orbit slices, and their extension -/

/-- **Functions from a genus bound.** If `Y` is normal of genus at most `n` for `(ℤ/2)^k`, then for
any `n` characters there are continuous functions `ψ_c : Y → ℝ` that transform by them and have
no common zero. -/
theorem exists_functions_of_genusLE {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    [MulAction (E2 k) Y] [ContinuousConstSMul (E2 k) Y] {n : ℕ} (h : GenusLE (E2 k) Y n)
    (T : Fin n → Finset (Fin k)) :
    ∃ ψ : Fin n → Y → ℝ, (∀ c, Continuous (ψ c)) ∧
      (∀ c g y, ψ c (g • y) = realChar (T c) g * ψ c y) ∧ ∀ y, ∃ c, ψ c y ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := h.exists_indexedJoin_map
  let K := TauCeti.indexedJoin (fun _ : Fin n => E2 k)
  have hcoord (c : Fin n) (g : E2 k) : Continuous fun x => (f x).1 ⟨c, g⟩ :=
    ((continuous_apply (⟨c, g⟩ : Σ _ : Fin n, E2 k)).comp
      (AbstractSimplicialComplex.continuous_realization_coe K)).comp f.continuous
  refine ⟨fun c y => ∑ g : E2 k, realChar (T c) g * (f y).1 ⟨c, g⟩,
    fun c => continuous_finsetSum _ fun g _ => continuous_const.mul (hcoord c g),
    fun c g y => ?_, fun y => ?_⟩
  · simp only [hf]
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => ?_
    rw [Equiv.coe_mulLeft, ← mul_assoc, ← realChar_mul, mul_inv_cancel_left]
  · obtain ⟨v, hv⟩ := (TauCeti.mem_indexedJoin_iff.mp (K.support_mem (f y))).1
    have hne : (f y).1 v ≠ 0 := Finsupp.mem_support_iff.mp hv
    refine ⟨v.1, ?_⟩
    beta_reduce
    rw [sum_eq_single v.2 (fun g _ hg => ?_) fun h => absurd (mem_univ _) h]
    · exact mul_ne_zero (realChar_ne_zero _ _) hne
    · by_contra h0
      have heq := TauCeti.realization_support_injOn_fst (f y)
        (Finsupp.mem_support_iff.mpr hne)
        (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h0)) rfl
      exact hg (congrArg (fun v : Σ _ : Fin n, E2 k => v.2) heq.symm)

variable {X : Type} [TopologicalSpace X] [MulAction (E2 k) X] [ContinuousConstSMul (E2 k) X]

/-- **Equivariant Tietze extension** for functions that transform by characters of `(ℤ/2)^k`, from
a closed invariant subset of a normal space. -/
theorem exists_extension_realChar [NormalSpace X] {ι : Type*} [Fintype ι] (S : ι → Finset (Fin k))
    {Z : SubMulAction (E2 k) X} (hZ : IsClosed (Z : Set X)) (ψ : ι → Z → ℝ)
    (hψ : ∀ j, Continuous (ψ j)) (heq : ∀ j g z, ψ j (g • z) = realChar (S j) g * ψ j z) :
    ∃ φ : ι → X → ℝ, (∀ j, Continuous (φ j)) ∧
      (∀ j g x, φ j (g • x) = realChar (S j) g * φ j x) ∧ ∀ j (z : Z), φ j z = ψ j z := by
  classical
  let actV (g : E2 k) : (ι → ℝ) →ₗ[ℝ] ι → ℝ :=
    LinearMap.pi fun j => realChar (S j) g • LinearMap.proj j
  have hV : IsLinearGroupAct actV :=
    ⟨fun v => funext fun j => by simp [actV, realChar_one],
     fun g h v => funext fun j => by simp [actV, realChar_mul, mul_assoc]⟩
  let f₀ : X → ι → ℝ := fun x j => if hx : x ∈ Z then ψ j ⟨x, hx⟩ else 0
  have hf₀ (z : Z) : f₀ z = fun j => ψ j z := funext fun j => by simp [f₀]
  obtain ⟨G, hG, -, hGeq, hGZ⟩ := exists_equivariant_extension_group (G := E2 k)
    (actX := fun g x => g • x) ⟨one_smul _, mul_smul⟩ (fun g => continuous_const_smul g) hV hZ
    (fun g x hx => Z.smul_mem g hx) (S := ⊤) (fun _ _ _ => trivial) (f := f₀)
    (continuousOn_iff_continuous_domRestrict.2 (by
      convert continuous_pi hψ using 1
      funext z
      exact hf₀ z)) (fun _ _ => trivial) (fun g x hx => funext fun j => by
        rw [hf₀ ⟨x, hx⟩, show f₀ (g • x) = _ from hf₀ (g • ⟨x, hx⟩)]
        exact heq j g ⟨x, hx⟩)
  exact ⟨fun j x => G x j, fun j => (continuous_apply j).comp hG,
    fun j g x => congrFun (hGeq g x) j, fun j z => congrFun ((hGZ z z.2).trans (hf₀ z)) j⟩

/-! ### The index and the genus of the zero set -/

/-- **A Bourgin–Yang theorem for the genus of the zero set.** Let `(ℤ/2)^k` act on a normal space
`X`, let continuous functions `φⱼ : X → ℝ` transform by the characters `χ_{Sⱼ}`, and let `Z` be a
closed invariant set that contains their common zeros. If `Z` has genus at most `n`, then for any
`n` characters `χ_{T_c}` the product `(∏_c ∑_{i ∈ T_c} Xᵢ) * ∏ⱼ ∑_{i ∈ Sⱼ} Xᵢ` lies in the
Fadell–Husseini index of `X`. -/
theorem prod_mul_euler_mem_index_of_genusLE [NormalSpace X] {N : ℕ}
    (S : Fin N → Finset (Fin k)) (φ : Fin N → X → ℝ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : E2 k) x,
      φ j (g • x) = (-1) ^ (Multiplicative.toAdd (charOf (S j) g)).val * φ j x)
    {Z : SubMulAction (E2 k) X} (hZ : IsClosed (Z : Set X))
    (hzero : ∀ x, (∀ j, φ j x = 0) → x ∈ Z) {n : ℕ} (hgen : GenusLE (E2 k) Z n)
    (T : Fin n → Finset (Fin k)) :
    (∏ c, ∑ i ∈ T c, (MvPolynomial.X i : MvPolynomial (Fin k) F)) *
      ∏ j, ∑ i ∈ S j, (MvPolynomial.X i : MvPolynomial (Fin k) F) ∈ index X := by
  have : NormalSpace Z := hZ.isClosedEmbedding_subtypeVal.normalSpace
  have : ContinuousConstSMul (E2 k) Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ψ, hψ, hψeq, hψ0⟩ := exists_functions_of_genusLE hgen T
  obtain ⟨Ψ, hΨ, hΨeq, hΨZ⟩ := exists_extension_realChar T hZ ψ hψ hψeq
  have h := euler_mem_index (Fin.append T S) (Fin.append Ψ φ)
    (fun j => by
      refine Fin.addCases (fun c => ?_) (fun c => ?_) j
      · rw [Fin.append_left]; exact hΨ c
      · rw [Fin.append_right]; exact hφ c)
    (fun j g x => by
      refine Fin.addCases (fun c => ?_) (fun c => ?_) j
      · rw [Fin.append_left, Fin.append_left]; exact hΨeq c g x
      · rw [Fin.append_right, Fin.append_right]; exact heq c g x)
    (fun x => by
      by_cases hx : ∀ j, φ j x = 0
      · obtain ⟨c, hc⟩ := hψ0 ⟨x, hzero x hx⟩
        exact ⟨Fin.castAdd N c, by rw [Fin.append_left]; exact fun h => hc ((hΨZ c _).symm.trans h)⟩
      · obtain ⟨j, hj⟩ := not_forall.mp hx
        exact ⟨Fin.natAdd n j, by rwa [Fin.append_right]⟩)
  rw [Fin.prod_univ_add] at h
  simpa only [Fin.append_left, Fin.append_right] using h

/-! ### Products of spheres -/

theorem mulSingle_smul_spheres {n : Fin k → ℕ} (i : Fin k) (x : ∀ i, Sphere (n i)) :
    (Pi.mulSingle i (Multiplicative.ofAdd 1) : E2 k) • x = Function.update x i (-x i) := by
  funext l
  change (Pi.mulSingle i (Multiplicative.ofAdd 1) : E2 k) l • x l = _
  by_cases hl : l = i
  · subst hl
    rw [Pi.mulSingle_eq_same, Function.update_self, smul_sphere,
      show toUnits (Multiplicative.ofAdd 1) = -1 from rfl]
    exact Subtype.ext (by simp)
  · rw [Pi.mulSingle_eq_of_ne hl, one_smul, Function.update_of_ne hl]

/-- `(ℤ/2)^k` acts freely on `∏ S^{nᵢ}`. -/
theorem isFreeAction_spheres (n : Fin k → ℕ) : IsFreeAction (E2 k) (∀ i, Sphere (n i)) := by
  intro g x h
  funext i
  have hi : toUnits (g i) • x i = x i := congrFun h i
  refine bijective_toUnits.1 (Eq.trans ?_ (map_one toUnits).symm)
  rcases Int.units_eq_one_or (toUnits (g i)) with h1 | h1
  · exact h1
  · exfalso
    rw [h1] at hi
    have h2 := congrArg (fun y : Sphere (n i) => (y : EuclideanSpace ℝ (Fin (n i + 1)))) hi
    simp only [TauCeti.Sphere.coe_intUnits_smul, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul] at h2
    have h3 := (x i).2
    have h4 : (x i : EuclideanSpace ℝ (Fin (n i + 1))) = 0 := PiLp.ext fun j => by
      have h5 := congrArg (fun w : EuclideanSpace ℝ (Fin (n i + 1)) => w.ofLp j) h2
      simp only [PiLp.neg_apply] at h5
      rw [PiLp.zero_apply]
      linarith
    rw [h4, mem_sphere_iff_norm, sub_zero, norm_zero] at h3
    exact zero_ne_one h3

/-- **The genus of zero sets of maps on products of spheres.** Let generator `i` of `(ℤ/2)^k` act
antipodally on the factor `S^{nᵢ}` of `∏ S^{nᵢ}`, and let coordinate `j` of the continuous map
`φ : ∏ S^{nᵢ} → ℝ^ι` change sign under generator `i` exactly when `i ∈ S j`. If
`∏ⱼ ∑_{i ∈ S j} Xᵢ ∉ ⟨Xᵢ^{nᵢ+1}⟩` in `𝔽₂[X₀, …, X_{k-1}]`, then every closed invariant set `Z`
that contains the zeros of `φ` has genus larger than `∑ nᵢ - |ι|`. -/
theorem sum_lt_card_add_of_genusLE {ι : Type*} [Fintype ι] (n : Fin k → ℕ)
    (S : ι → Finset (Fin k))
    (hFH : (∏ j, ∑ i ∈ S j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (n i + 1)))
    (φ : (∀ i, Sphere (n i)) → ι → ℝ) (hφ : Continuous φ)
    (heq : ∀ x i j, φ (Function.update x i (-x i)) j = (if i ∈ S j then -1 else 1) * φ x j)
    {Z : SubMulAction (E2 k) (∀ i, Sphere (n i))} (hZ : IsClosed (Z : Set (∀ i, Sphere (n i))))
    (hzero : ∀ x, φ x = 0 → x ∈ Z) {g : ℕ} (hgen : GenusLE (E2 k) Z g) :
    ∑ i, n i < Fintype.card ι + g := by
  classical
  by_contra! hle
  set e := Fintype.equivFin ι
  -- a monomial of the Euler class below `n`
  obtain ⟨a, ha, hcoeff⟩ := (Products.not_mem_span_X_pow_iff n _).mp hFH
  have hhom : (∏ j, ∑ i ∈ S j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))).IsHomogeneous
      (Fintype.card ι) := by
    have h := IsHomogeneous.prod (R := ZMod 2) (σ := Fin k) univ
      (fun j => ∑ i ∈ S j, MvPolynomial.X i) (fun _ : ι => 1)
      fun j _ => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ i
    simpa using h
  have hdeg : ∑ i, a i = Fintype.card ι := by
    rw [← hhom hcoeff, Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun _ => by simp]
    simp
  -- the complementary monomial, as a product of `∑ nᵢ - |ι|` variables
  have hcard : Fintype.card (Σ i : Fin k, Fin (n i - a i)) = ∑ i, n i - Fintype.card ι := by
    rw [Fintype.card_sigma, ← hdeg, ← sum_tsub_distrib _ fun i _ => ha i]
    simp
  let u := (Fintype.equivFinOfCardEq hcard).symm
  have hmem := prod_mul_euler_mem_index_of_genusLE (fun j => S (e.symm j))
    (fun j x => φ x (e.symm j)) (fun j => (continuous_apply _).comp hφ)
    (fun j g x => apply_smul_of_generators (f := fun x => φ x (e.symm j))
      (fun i x => by rw [mulSingle_smul_spheres]; exact heq x i _) g x) hZ
    (fun x hx => hzero x (funext fun j => by simpa using hx (e j)))
    (hgen.mono (show g ≤ ∑ i, n i - Fintype.card ι by omega)) fun c => {(u c).1}
  have h1 : ∏ c, ∑ i ∈ ({(u c).1} : Finset (Fin k)), (MvPolynomial.X i : MvPolynomial (Fin k) F) =
      ∏ i, MvPolynomial.X i ^ (n i - a i) := by
    simp only [sum_singleton]
    rw [Equiv.prod_comp u fun p => (MvPolynomial.X p.1 : MvPolynomial (Fin k) F),
      Fintype.prod_sigma]
    simp
  have h2 : ∏ j, ∑ i ∈ S (e.symm j), (MvPolynomial.X i : MvPolynomial (Fin k) F) =
      ∏ j, ∑ i ∈ S j, MvPolynomial.X i :=
    Equiv.prod_comp e.symm fun j => ∑ i ∈ S j, (MvPolynomial.X i : MvPolynomial (Fin k) F)
  rw [h1, h2, index_spheres] at hmem
  refine (Products.not_mem_span_X_pow_iff n _).mpr ⟨Finsupp.equivFunOnFinite.symm n,
    fun i => le_rfl, ?_⟩ hmem
  have h3 : (∏ i, MvPolynomial.X i ^ (n i - a i) : MvPolynomial (Fin k) F) =
      monomial (Finsupp.equivFunOnFinite.symm n - a) 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp
  have h4 : a ≤ Finsupp.equivFunOnFinite.symm n := fun i => ha i
  rw [h3, coeff_monomial_mul', ite_eq_left tsub_le_self, one_mul,
    tsub_tsub_cancel_of_le h4]
  exact hcoeff

/-- The zero set of a map on `∏ S^{nᵢ}` whose coordinates change sign as prescribed, as a
`(ℤ/2)^k`-space. -/
def zeros {ι : Type*} (n : Fin k → ℕ) (S : ι → Finset (Fin k))
    (φ : (∀ i, Sphere (n i)) → ι → ℝ)
    (heq : ∀ x i j, φ (Function.update x i (-x i)) j = (if i ∈ S j then -1 else 1) * φ x j) :
    SubMulAction (E2 k) (∀ i, Sphere (n i)) where
  carrier := {x | φ x = 0}
  smul_mem' g x hx := funext fun j => by
    have h := apply_smul_of_generators (S := S j) (f := fun x => φ x j)
      (fun i x => by rw [mulSingle_smul_spheres]; exact heq x i j) g x
    exact h.trans (by rw [show φ x = 0 from hx, Pi.zero_apply, mul_zero])

/-- **The Bourgin–Yang theorem for products of spheres.** Let generator `i` of `(ℤ/2)^k` act
antipodally on the factor `S^{nᵢ}` of `∏ S^{nᵢ}`, and let coordinate `j` of the continuous map
`φ : ∏ S^{nᵢ} → ℝ^ι` change sign under generator `i` exactly when `i ∈ S j`. If
`∏ⱼ ∑_{i ∈ S j} Xᵢ ∉ ⟨Xᵢ^{nᵢ+1}⟩` in `𝔽₂[X₀, …, X_{k-1}]`, then the zero set of `φ` has covering
dimension at least `∑ nᵢ - |ι|`; in particular it is nonempty. -/
theorem sum_le_card_add_coveringDim_zeros {ι : Type*} [Fintype ι] (n : Fin k → ℕ)
    (S : ι → Finset (Fin k))
    (hFH : (∏ j, ∑ i ∈ S j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (n i + 1)))
    (φ : (∀ i, Sphere (n i)) → ι → ℝ) (hφ : Continuous φ)
    (heq : ∀ x i j, φ (Function.update x i (-x i)) j = (if i ∈ S j then -1 else 1) * φ x j) :
    ((∑ i, n i : ℕ) : WithBot ℕ∞) ≤ Fintype.card ι + coveringDim {x | φ x = 0} := by
  let Z := zeros n S φ heq
  have hZ : IsClosed (Z : Set (∀ i, Sphere (n i))) := isClosed_eq hφ continuous_const
  have hgen {g : ℕ} (hg : GenusLE (E2 k) Z g) : ∑ i, n i < Fintype.card ι + g :=
    sum_lt_card_add_of_genusLE n S hFH φ hφ heq hZ (fun _ hx => hx) hg
  have : ContinuousConstSMul (E2 k) Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  have hfree : IsFreeAction (E2 k) Z := fun g x h =>
    isFreeAction_spheres n (congrArg Subtype.val h)
  have hdim {d : ℕ} (hd : HasCoveringDimLE Z d) : ∑ i, n i ≤ Fintype.card ι + d := by
    have := hgen (genusLE_succ_of_coveringDimLE hfree (coveringDimLE_iff_hasCoveringDimLE.mpr hd))
    omega
  change _ ≤ _ + coveringDim Z
  cases hc : coveringDim Z using WithBot.recBotCoe with
  | bot =>
    exfalso
    have : IsEmpty Z := coveringDim_eq_bot_iff.mp hc
    obtain ⟨x, hx⟩ := Products.exists_zero_of_not_mem_span n S hFH φ hφ heq
    exact this.false ⟨x, hx⟩
  | coe c =>
    cases c using ENat.recTopCoe with
    | top => simp
    | coe d =>
      have h := hdim (coveringDim_le_iff.mp hc.le)
      exact_mod_cast h

/-- **Zero sets of maps `∏ S^{nᵢ} → ⨁ᵢ ℝ^{cᵢ}`.** Let `cᵢ ≤ nᵢ`, and let `φ` be a continuous map
whose block `ℝ^{cᵢ}` (coordinates indexed by `Σ i, Fin (c i)`) changes sign under the antipodal map
of the factor `S^{nᵢ}` and is invariant under the antipodal maps of the other factors. The zero set
of `φ` has covering dimension at least `∑ᵢ (nᵢ - cᵢ)`. -/
theorem sum_le_sum_add_coveringDim_zeros (n c : Fin k → ℕ) (hc : ∀ i, c i ≤ n i)
    (φ : (∀ i, Sphere (n i)) → (Σ i : Fin k, Fin (c i)) → ℝ) (hφ : Continuous φ)
    (heq : ∀ x i p, φ (Function.update x i (-x i)) p = (if i = p.1 then -1 else 1) * φ x p) :
    ((∑ i, n i : ℕ) : WithBot ℕ∞) ≤ (∑ i, c i : ℕ) + coveringDim {x | φ x = 0} := by
  have h := sum_le_card_add_coveringDim_zeros n (fun p : (Σ i : Fin k, Fin (c i)) => {p.1})
    (by
      rw [Products.not_mem_span_X_pow_iff, Fintype.prod_sigma]
      refine ⟨Finsupp.equivFunOnFinite.symm c, hc, ?_⟩
      simp [prod_X_pow_eq_monomial])
    φ hφ fun x i p => by simpa only [mem_singleton] using heq x i p
  simpa using h

/-- **The Bourgin–Yang theorem for odd maps of spheres.** If `m ≤ n`, the zero set of a continuous
odd map `Sⁿ → ℝᵐ` has covering dimension at least `n - m`. -/
theorem le_add_coveringDim_zeros {n m : ℕ} (hmn : m ≤ n) (f : Sphere n → Fin m → ℝ)
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    (n : WithBot ℕ∞) ≤ m + coveringDim {x | f x = 0} := by
  have h := sum_le_card_add_coveringDim_zeros (k := 1) (fun _ => n) (fun _ : Fin m => {0})
    (by
      rw [Products.not_mem_span_X_pow_iff]
      refine ⟨Finsupp.single 0 m, fun i => ?_, ?_⟩
      · rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
        exact hmn
      · simp [coeff_X_pow])
    (fun x => f (x 0)) (hf.comp (continuous_apply 0)) (fun x i j => by
      rw [Subsingleton.elim i 0]
      simp [hodd])
  rw [Fintype.card_fin, Fin.sum_univ_one] at h
  let e : {x : Fin 1 → Sphere n | f (x 0) = 0} ≃ₜ {x | f x = 0} :=
    (Homeomorph.funUnique (Fin 1) (Sphere n)).subtype fun _ => Iff.rfl
  rwa [e.coveringDim_congr] at h

end TopComb.FadellHusseini
