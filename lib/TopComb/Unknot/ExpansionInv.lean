module

public import TopComb.Unknot.AbsorbGlue
public import TopComb.Unknot.Dominate
public import TopComb.Unknot.FrontierFn
public import TopComb.Unknot.Staircase
public import TopComb.Unknot.Pair

@[expose] public section

/-!
# Expansion invariance (C2 and C3), from the absorption model

This file implements the reduction: C2 (expansion invariance of neighbourhoods,
`TopComb.ExpansionInv`) and C3 follow from the corner absorption model
`TopComb.AbsorbModelCornerStmt` (`TopComb.PLMfd.Absorb`), and hence unconditionally from
`TopComb.absorbModelCornerStmt`: `TopComb.expansionInvStmt`, `TopComb.collapseNbhdStmt`.

## Main results

* `TopComb.expansionInvStmt_of_absorb : AbsorbModelCornerStmt → ExpansionInvStmt E` (**C2**) and
  `TopComb.collapseNbhdStmt_of_absorb : AbsorbModelCornerStmt → CollapseNbhdStmt E` (**C3**), for
  prism collapses in `P` meeting `∂P` only in their kept part, or according to a local facet
  model (`PrismFacetModel`: kept, tangent and top facets).
* `TopComb.expansionInv_of_keptIn`, `TopComb.expansionInv_of_model`: the two cases, for any compact
  polyhedron `P`.
* `TopComb.collapseNbhd_of_expansionInv`: **C3 from C2**, for any class of elementary collapses.
* `TopComb.expansionInv_of_staircase`: a prism collapse is the composite of the `k + 1`
  simplex-type collapses of its staircase (`TopComb.Unknot.Staircase`); each has a degenerate
  facet, which is a free wall of the model, so that the collar corner of the corner model exists.

## The route

* **Model coordinates** (`exists_prism_coords`): affine `ξ` (barycentric), `τ` (height), `ζ`
  (transverse) on `E`, inverting the prism's affine map `φ` on its hyperplane.
* **Gauges**: `κ_C = gaugeC` (zero exactly on the prism `C`), `κ_F = gaugeF` (zero exactly on the
  kept part `F`), both finite maxima/minima of affine functionals, hence PL.
* **Neighbourhood functions**: for the given `ψ'` of `Y`, `g_Y = min (ψ', κ_F / 8L)` and
  `g_X = min (g_Y, κ_C)` are neighbourhood functions of `Y` and `X`; C1 (rel `V`) swaps them
  in for the given `ψ'`, `ψ`.
* **Domination** (`exists_le_mul_of_isPLOn`): `κ_F ≤ L (ψ' + κ_C)` and `κ_F ≤ L (ω + κ_C)`, where
  `ω` vanishes exactly on `∂P` (`exists_isNbhdFn_frontier`). Hence on the moving region `R`
  (`moveRegion`, scales `r = 8Lε`, `s = ε`): `ψ' ≥ 3ε`, so `R` misses `{ψ' ≤ ε} ⊇ V`, and
  `R` misses `∂P`, so `R ⊆ P` by connectedness.
* **Set identities**: `N_X = R ∪ N_Y` and `N_Y ∩ R` is the cup of `R`. The degenerate wall
  `b − a ≥ r − s` keeps `α ≤ β` on the whole region, which covers degenerate prisms (simplicial
  collapses, `b = a` on facets).
* **Gluing** (`exists_plEquiv_absorb`): the absorption of `R` onto its cup, extended by the
  identity, is the required `PLEquiv`; it is the identity off `R`, so it fixes `V`.

## Boundary

The moving region must lie in `P`. In the kept case this follows from a function `ω` vanishing
exactly on `∂P` (`exists_isNbhdFn_frontier`), by domination and connectedness. In the facet
model, kept facets act as guards in the same way, tangent facets become extra free walls of the
model, and the top facet becomes its top (coordinates adapted so that the top facet does not
depend on the transverse coordinates, `exists_prism_coords`).
-/

open Set TauCeti Module Filter Topology

noncomputable section

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Gauges

variable {k m : ℕ} (Λ : E →ᴬ[ℝ] ((Fin (k + 1) → ℝ) × ℝ)) (ζ : E →ᴬ[ℝ] (Fin m → ℝ))
  (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (i₀ : Fin (k + 1)) {ιT : Type} (Tg : ιT → E →ᴬ[ℝ] ℝ)

/-- The barycentric coordinate `ξᵢ`. -/
def pXi (i : Fin (k + 1)) : E →ᴬ[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) ℝ)).toContinuousAffineMap.comp Λ

/-- The height `τ`. -/
def pTau : E →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) ℝ).toContinuousAffineMap.comp Λ

/-- The transverse coordinate `ζⱼ`. -/
def pZ (j : Fin m) : E →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).toContinuousAffineMap.comp ζ

/-- An affine function of the barycentric coordinates, as a functional on `E`. -/
def pOf (f : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : E →ᴬ[ℝ] ℝ :=
  (⟨f, f.continuous_of_finiteDimensional⟩ : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ).comp
    ((ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) ℝ).toContinuousAffineMap.comp Λ)

@[simp] theorem pXi_apply (i : Fin (k + 1)) (y : E) : pXi Λ i y = (Λ y).1 i := rfl
@[simp] theorem pTau_apply (y : E) : pTau Λ y = (Λ y).2 := rfl
@[simp] theorem pZ_apply (j : Fin m) (y : E) : pZ ζ j y = ζ y j := rfl
@[simp] theorem pOf_apply (f : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (y : E) : pOf Λ f y = f (Λ y).1 := rfl

/-- The functionals whose maximum is the gauge `κ_C` of the prism. -/
def gaugeCFam : Option (Fin (k + 1) ⊕ Bool ⊕ (Fin m ⊕ Fin m)) → E →ᴬ[ℝ] ℝ
  | none => 0
  | some (Sum.inl i) => -pXi Λ i
  | some (Sum.inr (Sum.inl true)) => pOf Λ a - pTau Λ
  | some (Sum.inr (Sum.inl false)) => pTau Λ - pOf Λ b
  | some (Sum.inr (Sum.inr (Sum.inl j))) => pZ ζ j
  | some (Sum.inr (Sum.inr (Sum.inr j))) => -pZ ζ j

/-- `κ_C`: zero exactly on the prism (in model coordinates). -/
def gaugeC (y : E) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun c => gaugeCFam Λ ζ a b c y

/-- The functionals whose minimum separates the kept part: `τ - a` and the barycentric
coordinates `ξᵢ`, `i ≠ i₀` (the facet `i₀` is degenerate, `a = b` there). -/
def gaugeKFam : Option {i : Fin (k + 1) // i ≠ i₀} → E →ᴬ[ℝ] ℝ
  | none => pTau Λ - pOf Λ a
  | some i => pXi Λ i

/-- `κ_F = max (κ_C, min (τ - a, min_{i ≠ i₀} ξᵢ))`: zero exactly on the kept part when the
facet `i₀` is degenerate. -/
def gaugeF (y : E) : ℝ :=
  max (gaugeC Λ ζ a b y) (Finset.univ.inf' Finset.univ_nonempty fun c => gaugeKFam Λ a i₀ c y)

/-- `κ_C ≤ s` in coordinates. -/
theorem gaugeC_le_iff {s : ℝ} (hs : 0 ≤ s) (y : E) :
    gaugeC Λ ζ a b y ≤ s ↔ (∀ i, -s ≤ (Λ y).1 i) ∧ a (Λ y).1 - s ≤ (Λ y).2 ∧
      (Λ y).2 ≤ b (Λ y).1 + s ∧ ∀ j, |ζ y j| ≤ s := by
  simp only [gaugeC, Finset.sup'_le_iff, Finset.mem_univ, true_implies, Option.forall,
    Sum.forall, Bool.forall_bool, gaugeCFam, ContinuousAffineMap.zero_apply,
    ContinuousAffineMap.neg_apply, ContinuousAffineMap.sub_apply, pXi_apply, pTau_apply,
    pOf_apply, pZ_apply, abs_le]
  constructor
  · rintro ⟨-, h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨fun i => by linarith [h1 i], by linarith, by linarith,
      fun j => ⟨by linarith [h5 j], h4 j⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hs, fun i => by linarith [h1 i], ⟨by linarith, by linarith⟩, fun j => (h4 j).2,
      fun j => by linarith [(h4 j).1]⟩

/-- `κ_C ≥ 0`. -/
theorem gaugeC_nonneg (y : E) : 0 ≤ gaugeC Λ ζ a b y :=
  le_trans (by simp [gaugeCFam]) (Finset.le_sup' (fun c => gaugeCFam Λ ζ a b c y)
    (Finset.mem_univ none))

/-- The separating minimum is `≤ r` in coordinates. -/
theorem gaugeK_le_iff {r : ℝ} (y : E) :
    (Finset.univ.inf' Finset.univ_nonempty fun c => gaugeKFam Λ a i₀ c y) ≤ r ↔
      (Λ y).2 - a (Λ y).1 ≤ r ∨ ∃ i, i ≠ i₀ ∧ (Λ y).1 i ≤ r := by
  simp [Finset.inf'_le_iff, gaugeKFam, Option.exists]

/-- `κ_F ≤ r` in coordinates. -/
theorem gaugeF_le_iff {r : ℝ} (y : E) :
    gaugeF Λ ζ a b i₀ y ≤ r ↔ gaugeC Λ ζ a b y ≤ r ∧
      ((Λ y).2 - a (Λ y).1 ≤ r ∨ ∃ i, i ≠ i₀ ∧ (Λ y).1 i ≤ r) := by
  rw [gaugeF, max_le_iff, gaugeK_le_iff]

/-- `κ_C ≤ κ_F`. -/
theorem gaugeC_le_gaugeF (y : E) : gaugeC Λ ζ a b y ≤ gaugeF Λ ζ a b i₀ y := le_max_left _ _

/-- A finite maximum of affine functionals is PL. -/
theorem isPLOn_supAffine {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → E →ᴬ[ℝ] ℝ)
    (s : Set E) : TauCeti.IsPLOn (fun y => Finset.univ.sup' Finset.univ_nonempty fun c => f c y) s := by
  have h := Finset.isPLOn_infAffine (E := E) Finset.univ Finset.univ_nonempty fun c => -f c
  refine (isPLOn_neg (h.mono (subset_univ s))).congr fun y _ => le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun c _ => le_neg.2 ?_
    exact Finset.inf'_le (fun i => (-f i) y) (Finset.mem_univ c)
  · refine neg_le.2 (Finset.le_inf' _ _ fun c _ => ?_)
    simp only [ContinuousAffineMap.neg_apply, neg_le_neg_iff]
    exact Finset.le_sup' (fun i => f i y) (Finset.mem_univ c)

/-- `κ_C` is PL. -/
theorem isPLOn_gaugeC (s : Set E) : TauCeti.IsPLOn (gaugeC Λ ζ a b) s :=
  isPLOn_supAffine _ s

/-- `κ_F` is PL. -/
theorem isPLOn_gaugeF (s : Set E) : TauCeti.IsPLOn (gaugeF Λ ζ a b i₀) s :=
  isPLOn_max (isPLOn_gaugeC Λ ζ a b s)
    ((Finset.isPLOn_infAffine (E := E) Finset.univ Finset.univ_nonempty _).mono (subset_univ s))

/-- The index type of the walls of the moving region: attached walls `ξᵢ = r` (`i ≠ i₀`), the
transverse box walls `ζⱼ = ±s`, the degenerate wall `b - a = r - st`, and extra free walls
(facets of `P` tangent to the vertical direction). -/
abbrev RegionIdx (k m : ℕ) (i₀ : Fin (k + 1)) (ιT : Type) : Type :=
  {i : Fin (k + 1) // i ≠ i₀} ⊕ ((Fin m ⊕ Fin m) ⊕ (Unit ⊕ ιT))

/-- The walls of the moving region (attached walls rescaled by `2 / r`). The top slack `st` is
`s`, or `0` when the top lies in a facet of `P`. -/
def regionWalls (r s st : ℝ) : RegionIdx k m i₀ ιT → E →ᴬ[ℝ] ℝ
  | Sum.inl i => (2 / r) • (pXi Λ i - ContinuousAffineMap.const ℝ E r)
  | Sum.inr (Sum.inl (Sum.inl j)) => ContinuousAffineMap.const ℝ E s - pZ ζ j
  | Sum.inr (Sum.inl (Sum.inr j)) => ContinuousAffineMap.const ℝ E s + pZ ζ j
  | Sum.inr (Sum.inr (Sum.inl _)) => pOf Λ b - pOf Λ a - ContinuousAffineMap.const ℝ E (r - st)
  | Sum.inr (Sum.inr (Sum.inr l)) => Tg l

/-- The rescaled height `(2 / r) τ`. -/
def regionTau (r : ℝ) : E →ᴬ[ℝ] ℝ := (2 / r) • pTau Λ

/-- The rescaled bottom `(2 / r) (a + r)`. -/
def regionBot (r : ℝ) : E →ᴬ[ℝ] ℝ := (2 / r) • (pOf Λ a + ContinuousAffineMap.const ℝ E r)

/-- The rescaled top `(2 / r) (b + st)`. -/
def regionTop (r st : ℝ) : E →ᴬ[ℝ] ℝ := (2 / r) • (pOf Λ b + ContinuousAffineMap.const ℝ E st)

/-- The moving region. -/
def moveRegion (r s st : ℝ) : Set E :=
  absRegionE (regionWalls Λ ζ a b i₀ Tg r s st) (range Sum.inl) (regionTau Λ r) (regionBot Λ a r)
    (regionTop Λ b r st)

/-- The cup of the moving region. -/
def moveCup (r s st : ℝ) : Set E :=
  absCupE (regionWalls Λ ζ a b i₀ Tg r s st) (range Sum.inl) (regionTau Λ r) (regionBot Λ a r)
    (regionTop Λ b r st)

/-- Rescaling by `2 / r` (bottom wall). -/
theorem rescale_iff₁ {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    2 / r * u - 1 ≤ 2 / r * v ↔ u - r / 2 ≤ v := by
  rw [show 2 / r * u - 1 = 2 / r * (u - r / 2) by field_simp,
    mul_le_mul_iff_of_pos_left (by positivity)]

/-- Rescaling by `2 / r`. -/
theorem rescale_iff₂ {r : ℝ} (hr : 0 < r) (u v : ℝ) : 2 / r * u ≤ 2 / r * v ↔ u ≤ v :=
  mul_le_mul_iff_of_pos_left (by positivity)

/-- Rescaling by `2 / r` (enlarged attached wall). -/
theorem rescale_iff₃ {r : ℝ} (hr : 0 < r) (u : ℝ) : -1 ≤ 2 / r * (u - r) ↔ r / 2 ≤ u := by
  rw [show (-1 : ℝ) = 2 / r * (r / 2 - r) by field_simp; ring,
    mul_le_mul_iff_of_pos_left (by positivity)]
  constructor <;> intro h <;> linarith

/-- Rescaling by `2 / r` (strict). -/
theorem rescale_iff₄ {r : ℝ} (hr : 0 < r) (u v : ℝ) : 2 / r * u < 2 / r * v ↔ u < v :=
  mul_lt_mul_iff_of_pos_left (by positivity)

/-- Rescaling by `2 / r` (attached wall, strict). -/
theorem rescale_iff₅ {r : ℝ} (hr : 0 < r) (u : ℝ) : 0 < 2 / r * (u - r) ↔ r < u := by
  rw [mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- Rescaling by `2 / r` (attached wall). -/
theorem rescale_iff₆ {r : ℝ} (hr : 0 < r) (u : ℝ) : 0 ≤ 2 / r * (u - r) ↔ r ≤ u := by
  rw [mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

/-- Membership in the moving region, in coordinates. -/
theorem mem_moveRegion {r s st : ℝ} (hr : 0 < r) (y : E) :
    y ∈ moveRegion Λ ζ a b i₀ Tg r s st ↔ (∀ i, i ≠ i₀ → r / 2 ≤ (Λ y).1 i) ∧
      (∀ j, |ζ y j| ≤ s) ∧ r - st ≤ b (Λ y).1 - a (Λ y).1 ∧ a (Λ y).1 + r / 2 ≤ (Λ y).2 ∧
      (Λ y).2 ≤ b (Λ y).1 + st ∧ ∀ l, 0 ≤ Tg l y := by
  simp only [moveRegion, absRegionE, mem_ofPred_eq, Sum.forall, Subtype.forall, regionWalls, regionTau, regionBot,
    regionTop, mem_range, Sum.inl.injEq, exists_eq, ite_true, reduceCtorEq, exists_false,
    ite_false, ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
    ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const, Function.const_apply,
    pXi_apply, pZ_apply, pOf_apply, pTau_apply, smul_eq_mul, forall_const, abs_le,
    rescale_iff₁ hr, rescale_iff₂ hr, rescale_iff₃ hr]
  constructor
  · rintro ⟨⟨h1, ⟨h2, h3⟩, h4, h7⟩, h5, h6⟩
    exact ⟨h1, fun j => ⟨by linarith [h3 j], by linarith [h2 j]⟩, by linarith, by linarith,
      h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h7⟩
    exact ⟨⟨h1, ⟨fun j => by linarith [(h2 j).2], fun j => by linarith [(h2 j).1]⟩,
      by linarith, h7⟩, by linarith, h5⟩

/-- Membership in the cup: the region minus the free part `ξ > r`, `τ > a + r`. -/
theorem mem_moveCup {r s st : ℝ} (hr : 0 < r) (y : E) :
    y ∈ moveCup Λ ζ a b i₀ Tg r s st ↔ y ∈ moveRegion Λ ζ a b i₀ Tg r s st ∧
      ¬ ((∀ i, i ≠ i₀ → r < (Λ y).1 i) ∧ a (Λ y).1 + r < (Λ y).2) := by
  rw [moveCup, absCupE, ← moveRegion, Set.mem_sdiff]
  refine and_congr_right fun hy => not_congr ?_
  rw [mem_moveRegion Λ ζ a b i₀ Tg hr] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  simp only [mem_ofPred_eq, Sum.forall, Subtype.forall, regionWalls, regionTau, regionBot,
    mem_range, Sum.inl.injEq, exists_eq, reduceCtorEq, exists_false,
    false_implies, implies_true, and_true, ContinuousAffineMap.smul_apply,
    ContinuousAffineMap.sub_apply, ContinuousAffineMap.add_apply,
    ContinuousAffineMap.coe_const, Function.const_apply, pXi_apply, pZ_apply, pOf_apply,
    pTau_apply, smul_eq_mul, forall_const, rescale_iff₄ hr, rescale_iff₅ hr, rescale_iff₆ hr]
  constructor
  · rintro ⟨-, h7, h8⟩
    exact ⟨h7, h8⟩
  · rintro ⟨h7, h8⟩
    refine ⟨⟨fun i hi => (h7 i hi).le, ⟨fun j => by linarith [(abs_le.1 (h2 j)).2],
      fun j => by linarith [(abs_le.1 (h2 j)).1]⟩, by linarith, h6⟩, h7, h8⟩

section ZeroSets

variable {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
  (hsum : ∀ y, ∑ i, (Λ y).1 i = 1)
  (hφ : ∀ p : (Fin (k + 1) → ℝ) × ℝ, ∑ i, p.1 i = 1 → Λ (φ p) = p ∧ ζ (φ p) = 0)
  (hrec : ∀ y, ζ y = 0 → y = φ (Λ y))
include hsum hφ hrec

/-- `κ_C` vanishes exactly on the prism `C = φ(prism a b)`. -/
theorem gaugeC_eq_zero_iff (y : E) : gaugeC Λ ζ a b y = 0 ↔ y ∈ φ '' prism a b := by
  rw [← (gaugeC_nonneg Λ ζ a b y).ge_iff_eq', gaugeC_le_iff Λ ζ a b le_rfl]
  simp only [neg_zero, sub_zero, add_zero, abs_nonpos_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨Λ y, ⟨⟨h1, hsum y⟩, h2, h3⟩, (hrec y (funext h4)).symm⟩
  · rintro ⟨p, ⟨⟨h1, h1'⟩, h2, h3⟩, rfl⟩
    obtain ⟨hp, hz⟩ := hφ p h1'
    rw [hp, hz]
    exact ⟨h1, h2, h3, fun _ => rfl⟩

/-- `κ_F` vanishes exactly on the kept part `F = φ(prismKept a b)`, when the facet `i₀` is
degenerate (`a = b` there). -/
theorem gaugeF_eq_zero_iff (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) (y : E) :
    gaugeF Λ ζ a b i₀ y = 0 ↔ y ∈ φ '' prismKept a b := by
  rw [← (le_trans (gaugeC_nonneg Λ ζ a b y) (gaugeC_le_gaugeF Λ ζ a b i₀ y)).ge_iff_eq',
    gaugeF_le_iff, show gaugeC Λ ζ a b y ≤ 0 ↔ gaugeC Λ ζ a b y = 0 from
      ⟨fun h => le_antisymm h (gaugeC_nonneg Λ ζ a b y), fun h => h.le⟩,
    gaugeC_eq_zero_iff Λ ζ a b hsum hφ hrec]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    obtain ⟨hΛ, -⟩ := hφ p hp.1.2
    rw [hΛ] at h
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rcases h with h | ⟨i, -, hi⟩
    · exact Or.inl (le_antisymm (by linarith) hp.2.1)
    · exact Or.inr ⟨i, le_antisymm hi (hp.1.1 i)⟩
  · rintro ⟨p, ⟨hp, hk⟩, rfl⟩
    obtain ⟨hΛ, -⟩ := hφ p hp.1.2
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rw [hΛ]
    rcases hk with h | ⟨i, hi⟩
    · exact Or.inl (by rw [h, sub_self])
    · by_cases hii : i = i₀
      · subst hii
        have := hdeg p.1 hp.1 hi
        exact Or.inl (by linarith [hp.2.1, hp.2.2])
      · exact Or.inr ⟨i, hii, hi.le⟩

end ZeroSets

end Gauges

variable [FiniteDimensional ℝ E]

/-- A closed interval is a compact polyhedron. -/
theorem isCompactPolyhedron_Icc (u v : ℝ) : IsCompactPolyhedron (Icc u v) := by
  refine IsConvexCell.isCompactPolyhedron ⟨?_, isCompact_Icc⟩
  have : Icc u v = {x : ℝ | (ContinuousAffineMap.const ℝ ℝ u -
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap) x ≤ 0} ∩
      {x : ℝ | ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ ℝ v) x ≤ 0} := by
    ext x
    simp
  rw [this]
  exact (isConvexPolyhedron_setOf_le _).inter (isConvexPolyhedron_setOf_le _)

/-- A sublevel set of a nonnegative PL function on a compact polyhedron is a compact
polyhedron. -/
theorem isCompactPolyhedron_sublevel {P : Set E} (hP : IsCompactPolyhedron P) {g : E → ℝ}
    (hg : TauCeti.IsPLOn g P) (hg0 : ∀ y ∈ P, 0 ≤ g y) (ε : ℝ) :
    IsCompactPolyhedron {y ∈ P | g y ≤ ε} := by
  have : {y ∈ P | g y ≤ ε} = P ∩ g ⁻¹' Icc 0 ε := by
    ext y
    exact ⟨fun h => ⟨h.1, hg0 y h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [this]
  exact hP.inter_preimage hg (isCompactPolyhedron_Icc 0 ε)

/-- An affine function vanishing on the facet `x i₀ = 0` of the model simplex is
`x ↦ x i₀ * f (e i₀)` on the hyperplane `∑ xᵢ = 1`. -/
theorem affine_eq_mul_of_facet {k : ℕ} {f : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} {i₀ : Fin (k + 1)}
    (h : ∀ x ∈ modelSimplex k, x i₀ = 0 → f x = 0) {x : Fin (k + 1) → ℝ} (hx : ∑ i, x i = 1) :
    f x = x i₀ * f (Pi.single i₀ 1) := by
  have hxe : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have he : ∀ i, Pi.single i (1 : ℝ) ∈ modelSimplex k := fun i =>
    ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩
  have key := TopComb.RegNbhd.affine_sum_smul
    (⟨f, f.continuous_of_finiteDimensional⟩ : (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ) Finset.univ x
    (fun i => (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ)) hx
  rw [← hxe] at key
  change f x = _ at key
  rw [key, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    have : f (Pi.single i 1) = 0 := h _ (he i) (by simp [Ne.symm hi])
    simp [this]
  · simp

omit [FiniteDimensional ℝ E] in
/-- Moving off a point in a direction along which an affine function is positive or increasing
from `0` keeps it positive, for small steps. -/
theorem eventually_pos_add_smul (f : E →ᴬ[ℝ] ℝ) {y w : E}
    (h : 0 < f y ∨ (f y = 0 ∧ 0 < f.contLinear w)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < f (y + δ • w) := by
  have hf : ∀ δ : ℝ, f (y + δ • w) = f y + δ * f.contLinear w := fun δ => by
    have := f.map_vadd y (δ • w)
    rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at this
    rw [add_comm y, this, add_comm]
  rcases h with h | ⟨h0, hw⟩
  · have hc : Continuous fun δ : ℝ => f y + δ * f.contLinear w := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact (this.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds |>.mono
      fun δ hδ => by rw [hf]; exact hδ
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [hf, h0, zero_add]
    exact mul_pos hδ hw

/-- An affine function, nonnegative on the model simplex and vanishing at an interior point
`x` (all `xᵢ > 0`), vanishes on the whole hyperplane `∑ xᵢ = 1`. -/
theorem affine_eq_zero_of_interior {k : ℕ} {h : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (hnn : ∀ x ∈ modelSimplex k, 0 ≤ h x) {x : Fin (k + 1) → ℝ} (hx : x ∈ modelSimplex k)
    (hpos : ∀ i, 0 < x i) (h0 : h x = 0) {x' : Fin (k + 1) → ℝ} (hx' : ∑ i, x' i = 1) :
    h x' = 0 := by
  have hv : ∀ i, h (simplexVertex i) = 0 := by
    have hsum := affine_eq_sum_vertex h hx.2
    rw [h0] at hsum
    have hnn' : ∀ i ∈ Finset.univ, 0 ≤ h (simplexVertex i) * x i := fun i _ =>
      mul_nonneg (hnn _ (simplexVertex_mem i)) (hpos i).le
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn').1 hsum.symm i (Finset.mem_univ _)
    exact (mul_eq_zero.1 this).resolve_right (hpos i).ne'
  rw [affine_eq_sum_vertex h hx']
  simp [hv]

section Core

variable {k m : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
  {Λ : E →ᴬ[ℝ] ((Fin (k + 1) → ℝ) × ℝ)} {ζ : E →ᴬ[ℝ] (Fin m → ℝ)}

/-- **The core of C2.** With the gauges `κ_C`, `κ_F` of the prism, a neighbourhood function
`ψ` of `Y` and a function `ω` vanishing on `∂P`, both dominating `κ_F` together with `κ_C`, the
small sublevel sets of `min (min ψ (κ_F / 8L)) κ_C` and of `min ψ (κ_F / 8L)` are PL
homeomorphic, by a map that is the identity off a region missing `{ψ = 0}`. -/
theorem eventually_plEquiv_core (hA : AbsorbModelCornerStmt) (had : PrismAdmissible a b)
    {i₀ : Fin (k + 1)} (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x)
    (hsum : ∀ y, ∑ i, (Λ y).1 i = 1)
    (hφ : ∀ p : (Fin (k + 1) → ℝ) × ℝ, ∑ i, p.1 i = 1 → Λ (φ p) = p ∧ ζ (φ p) = 0)
    (hrec : ∀ y, ζ y = 0 → y = φ (Λ y))
    (hΛe : Λ.contLinear (φ.linear (0, 1)) = (0, 1)) (hζe : ζ.contLinear (φ.linear (0, 1)) = 0)
    {P V : Set E} (hP : IsCompactPolyhedron P) (hCP : φ '' prism a b ⊆ P)
    {ψ : E → ℝ} (hψ : TauCeti.IsPLOn ψ P) (hψ0 : ∀ y ∈ P, 0 ≤ ψ y) (hVψ : ∀ y ∈ V, ψ y = 0)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    {ιT : Type} [Fintype ιT] (Tg : ιT → E →ᴬ[ℝ] ℝ)
    (hTge : ∀ l, (Tg l).contLinear (φ.linear (0, 1)) = 0)
    (hTgP : ∀ l, ∀ y ∈ P, gaugeC Λ ζ a b y ≤ s₀ → 0 ≤ Tg l y)
    (hTgw : ∃ w, Λ.contLinear w = 0 ∧
      ∀ l, (∀ p ∈ prism a b, Tg l (φ p) = 0) → 0 < (Tg l).contLinear w)
    (top : Prop) [Decidable top]
    (htop : top → ∀ y ∈ P, gaugeC Λ ζ a b y ≤ s₀ → (Λ y).2 ≤ b (Λ y).1)
    {ιG : Type} [Finite ιG] (G : ιG → E → ℝ)
    (hloc : ∀ y ∈ P, gaugeC Λ ζ a b y ≤ s₀ → (∀ g, 0 < G g y) → ∀ᶠ z in 𝓝 y,
      (∀ l, 0 ≤ Tg l z) → (top → (Λ z).2 ≤ b (Λ z).1) → z ∈ P)
    {L : ℝ} (hL1 : 1 ≤ L) (hLψ : ∀ y ∈ P, gaugeF Λ ζ a b i₀ y ≤ L * (ψ y + gaugeC Λ ζ a b y))
    (hLG : ∀ g, ∀ y ∈ P, gaugeF Λ ζ a b i₀ y ≤ L * (G g y + gaugeC Λ ζ a b y)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv
      {y ∈ P | min (min (ψ y) (gaugeF Λ ζ a b i₀ y / (8 * L))) (gaugeC Λ ζ a b y) ≤ ε}
      {y ∈ P | min (ψ y) (gaugeF Λ ζ a b i₀ y / (8 * L)) ≤ ε},
      ∀ y, (Φ.toHomeomorph y : E) ∈ V ↔ (y : E) ∈ V := by
  classical
  have hL : 0 < L := by linarith
  set c₀ : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
  have hc₀ : c₀ ∈ modelSimplex k := ⟨fun _ => by positivity, by simp [c₀]; field_simp⟩
  have hδ : 0 < b c₀ - a c₀ := sub_pos.2 (had.2 c₀ hc₀ fun _ => by positivity)
  -- `b - a = cd · ξ_{i₀}` on the hyperplane
  set cd := (b - a) (Pi.single i₀ 1)
  have hlin : ∀ x : Fin (k + 1) → ℝ, ∑ i, x i = 1 → b x - a x = x i₀ * cd := fun x hx => by
    have := affine_eq_mul_of_facet (f := b - a) (i₀ := i₀)
      (fun x hx h0 => by simp [hdeg x hx h0]) hx
    simpa [cd] using this
  have hcd : 0 < cd := by
    have := hlin c₀ hc₀.2
    have hc0 : 0 < c₀ i₀ := by positivity
    nlinarith
  set ε₀ := min (min (1 / ((k : ℝ) + 1)) (b c₀ - a c₀)) (cd / 4) / (8 * L)
  have hε₀ : 0 < ε₀ := div_pos (lt_min (lt_min (by positivity) hδ) (by positivity))
    (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT hs₀] with ε ⟨hε, hεε₀⟩ ⟨_, hεs₀⟩
  set r := 8 * L * ε with hr_def
  set s := ε
  have hr : 0 < r := by positivity
  have hrε₀ : r < min (min (1 / ((k : ℝ) + 1)) (b c₀ - a c₀)) (cd / 4) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * L)).1 hεε₀
    simp only [hr_def, s]; linarith
  have hrc : r < 1 / (k + 1) := hrε₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrδ : r < b c₀ - a c₀ := hrε₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrcd : r < cd / 4 := hrε₀.trans_le (min_le_right _ _)
  have hrs : s < r := by simp only [hr_def, s]; nlinarith
  -- the region and its basic properties
  set st : ℝ := if top then 0 else s with hst_def
  have hst0 : 0 ≤ st := by simp only [hst_def]; split_ifs <;> linarith
  have hsts : st ≤ s := by simp only [hst_def]; split_ifs <;> linarith
  set R := moveRegion Λ ζ a b i₀ Tg r s st with hRdef
  have hRmem := mem_moveRegion Λ ζ a b i₀ Tg (s := s) (st := st) hr
  -- points of the region: `κ_C ≤ s` and `κ_F ≥ r / 2`
  have hRC : ∀ y ∈ R, gaugeC Λ ζ a b y ≤ s := fun y hy => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := (hRmem y).1 hy
    refine (gaugeC_le_iff Λ ζ a b hε.le y).2 ⟨fun i => ?_, by linarith, by linarith, h2⟩
    by_cases hi : i = i₀
    · subst hi
      have := hlin _ (hsum y)
      have : 0 ≤ (Λ y).1 i := by
        by_contra hneg
        push Not at hneg
        nlinarith
      linarith
    · linarith [h1 i hi]
  have hRF : ∀ y ∈ R, r / 2 ≤ gaugeF Λ ζ a b i₀ y := fun y hy => by
    obtain ⟨h1, -, -, h4, -, -⟩ := (hRmem y).1 hy
    refine le_trans ?_ (le_max_right _ _)
    refine Finset.le_inf' _ _ fun c _ => ?_
    rcases c with _ | i
    · simp only [gaugeKFam, ContinuousAffineMap.sub_apply, pTau_apply, pOf_apply]; linarith
    · exact h1 i.1 i.2
  -- separation: `ψ > ε` and `ω > 0` on `R ∩ P`
  have hsep : ∀ f : E → ℝ, (∀ y ∈ P, gaugeF Λ ζ a b i₀ y ≤ L * (f y + gaugeC Λ ζ a b y)) →
      ∀ y ∈ R, y ∈ P → 3 * ε ≤ f y := fun f hf y hy hyP => by
    have h1 := hf y hyP
    have h2 := hRC y hy
    have h3 := hRF y hy
    have : L * (3 * ε) ≤ L * f y := by
      simp only [hr_def, s] at h2 h3; nlinarith
    exact le_of_mul_le_mul_left this hL
  set y₀ := φ (c₀, a c₀ + r)
  have hsc₀ : ∑ i, c₀ i = 1 := hc₀.2
  obtain ⟨hΛy₀, hζy₀⟩ : Λ y₀ = (c₀, a c₀ + r) ∧ ζ y₀ = 0 := hφ (c₀, a c₀ + r) hsc₀
  have hy₀C : y₀ ∈ φ '' prism a b := ⟨_, ⟨hc₀, by simp; linarith, by simp; linarith⟩, rfl⟩
  have hy₀P : y₀ ∈ P := hCP hy₀C
  have hy₀R : y₀ ∈ R := by
    rw [hRmem, hΛy₀, hζy₀]
    refine ⟨fun i _ => ?_, fun j => by simp [hε.le], by linarith, by simp; linarith, by
      simp; linarith, fun l => hTgP l _ hy₀P (by
        rw [(gaugeC_eq_zero_iff Λ ζ a b hsum hφ hrec y₀).2 hy₀C]; exact hs₀.le)⟩
    show r / 2 ≤ 1 / ((k : ℝ) + 1)
    linarith
  have hRconv : Convex ℝ R := by
    rw [hRdef, moveRegion, absRegionE_eq]
    exact (isConvexPolyhedron_setOf_forall _).convex
  -- the region lies in `P`: `R ∩ P` is open and closed in the convex `R`
  have hP_closed := hP.isClosed
  have hRP : R ⊆ P := by
    set u := {y : E | ∀ᶠ z in 𝓝 y, z ∈ R → z ∈ P}
    have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
    have hcover : R ⊆ u ∪ Pᶜ := fun y hy => by
      by_cases hyP : y ∈ P
      · left
        have hG : ∀ g, 0 < G g y := fun g => by
          have := hsep (G g) (hLG g) y hy hyP; linarith
        filter_upwards [hloc y hyP ((hRC y hy).trans hεs₀.le) hG] with z hz hzR
        obtain ⟨-, -, -, -, h5, h6⟩ := (hRmem z).1 hzR
        refine hz h6 fun ht => ?_
        simp only [hst_def, ite_eq_left ht, add_zero] at h5
        exact h5
      · exact Or.inr hyP
    have hdisj : R ∩ (u ∩ Pᶜ) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
        not_not]
      exact fun hyR hyu => hyu.self_of_nhds hyR
    rcases isPreconnected_iff_subset_of_disjoint.1 hRconv.isPreconnected u Pᶜ hu
      hP_closed.isOpen_compl hcover hdisj with h | h
    · exact fun y hy => (h hy).self_of_nhds hy
    · exact absurd hy₀P (h hy₀R)
  have hRψ : ∀ y ∈ R, ε < ψ y := fun y hy => by
    have := hsep ψ hLψ y hy (hRP hy); linarith
  have h8L : 0 < 8 * L := by positivity
  have hdivF : ∀ y, gaugeF Λ ζ a b i₀ y / (8 * L) ≤ ε ↔ gaugeF Λ ζ a b i₀ y ≤ r := fun y => by
    rw [div_le_iff₀ h8L, hr_def, mul_comm ε]
  set NY := {y ∈ P | min (ψ y) (gaugeF Λ ζ a b i₀ y / (8 * L)) ≤ ε}
  set NX := {y ∈ P | min (min (ψ y) (gaugeF Λ ζ a b i₀ y / (8 * L))) (gaugeC Λ ζ a b y) ≤ ε}
  have hNY : IsCompactPolyhedron NY := isCompactPolyhedron_sublevel hP
    (isPLOn_min hψ (isPLOn_const_mul (isPLOn_gaugeF Λ ζ a b i₀ P) (1 / (8 * L)) |>.congr
      fun y _ => by simp only; ring))
    (fun y hy => le_min (hψ0 y hy) (div_nonneg (le_trans (gaugeC_nonneg Λ ζ a b y)
      (gaugeC_le_gaugeF Λ ζ a b i₀ y)) h8L.le)) ε
  have hNX : NX = R ∪ NY := by
    ext y
    simp only [NX, NY, mem_union, mem_ofPred_eq, min_le_iff, hdivF]
    constructor
    · rintro ⟨hyP, (h | h) | h⟩
      · exact Or.inr ⟨hyP, Or.inl h⟩
      · exact Or.inr ⟨hyP, Or.inr h⟩
      · by_cases hF : gaugeF Λ ζ a b i₀ y ≤ r
        · exact Or.inr ⟨hyP, Or.inr hF⟩
        left
        rw [gaugeF_le_iff, not_and_or, not_or, not_exists] at hF
        have hF' : ¬ (Λ y).2 - a (Λ y).1 ≤ r ∧ ∀ i, ¬ (i ≠ i₀ ∧ (Λ y).1 i ≤ r) := by
          rcases hF with hF | hF
          · exact absurd (h.trans hrs.le) hF
          · exact hF
        obtain ⟨h1, h2, h3, h4⟩ := (gaugeC_le_iff Λ ζ a b hε.le y).1 h
        have h3' : (Λ y).2 ≤ b (Λ y).1 + st := by
          by_cases ht : top
          · simp only [hst_def, ite_eq_left ht, add_zero]
            exact htop ht y hyP (h.trans hεs₀.le)
          · simp only [hst_def, ite_eq_right ht]; exact h3
        refine (hRmem y).2 ⟨fun i hi => ?_, h4, ?_, ?_, h3',
          fun l => hTgP l y hyP (h.trans hεs₀.le)⟩
        · have := not_le.1 fun h' => hF'.2 i ⟨hi, h'⟩; linarith
        · have := not_le.1 hF'.1; linarith
        · have := not_le.1 hF'.1; linarith
    · rintro (hy | ⟨hyP, h | h⟩)
      · exact ⟨hRP hy, Or.inr (hRC y hy)⟩
      · exact ⟨hyP, Or.inl (Or.inl h)⟩
      · exact ⟨hyP, Or.inl (Or.inr h)⟩
  have hcup : NY ∩ R = moveCup Λ ζ a b i₀ Tg r s st := by
    ext y
    rw [mem_moveCup Λ ζ a b i₀ Tg hr, mem_inter_iff, and_comm]
    refine and_congr_right fun hy => ?_
    simp only [NY, mem_ofPred_eq, min_le_iff, hdivF, gaugeF_le_iff, not_and_or, not_forall,
      not_lt]
    have hψy := hRψ y hy
    constructor
    · rintro ⟨-, h | ⟨-, h⟩⟩
      · exact absurd h (not_le.2 hψy)
      · rcases h with h | ⟨i, hi, hi'⟩
        · exact Or.inr (by linarith)
        · exact Or.inl ⟨i, hi, hi'⟩
    · intro h
      refine ⟨hRP hy, Or.inr ⟨(hRC y hy).trans hrs.le, ?_⟩⟩
      rcases h with ⟨i, hi, hi'⟩ | h
      · exact Or.inr ⟨i, hi, hi'⟩
      · exact Or.inl (by linarith)
  -- the vertical direction, rescaled
  set e' := (r / 2) • φ.linear (0, 1)
  have hΛ' : Λ e' = Λ 0 + (0, r / 2) := by
    have := Λ.map_vadd 0 e'
    rw [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [this, map_smul, hΛe]
    ext <;> simp [add_comm]
  have hζ' : ζ e' = ζ 0 := by
    have := ζ.map_vadd 0 e'
    rw [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [this, map_smul, hζe, smul_zero, zero_add]
  have he : (regionTau Λ r).contLinear e' = 1 := by
    rw [contLinear_eq_sub]
    simp only [regionTau, ContinuousAffineMap.smul_apply, pTau_apply, hΛ', Prod.snd_add,
      smul_eq_mul]
    field_simp
    ring
  have hLe : ∀ i, (regionWalls Λ ζ a b i₀ Tg r s st i).contLinear e' = 0 := by
    intro i
    rcases i with i | (j | j) | (_ | l)
    · rw [contLinear_eq_sub]; simp [regionWalls, hΛ']
    · rw [contLinear_eq_sub]; simp [regionWalls, hζ']
    · rw [contLinear_eq_sub]; simp [regionWalls, hζ']
    · rw [contLinear_eq_sub]; simp [regionWalls, hΛ']
    · show (Tg l).contLinear e' = 0
      rw [map_smul, hTge l, smul_zero]
  have hαe : (regionBot Λ a r).contLinear e' = 0 := by
    rw [contLinear_eq_sub]; simp [regionBot, hΛ']
  have hβe : (regionTop Λ b r st).contLinear e' = 0 := by
    rw [contLinear_eq_sub]; simp [regionTop, hΛ']
  -- the transverse direction `w`, along which the tangent facets containing `C` increase
  obtain ⟨w, hΛw, hTgw'⟩ := hTgw
  have hΛshift : ∀ y (δ : ℝ), Λ (y + δ • w) = Λ y := fun y δ => by
    have := Λ.map_vadd y (δ • w)
    rw [vadd_eq_add, vadd_eq_add, map_smul, hΛw, smul_zero, zero_add] at this
    exact (congrArg Λ (add_comm _ _)).trans this
  have hTginv : ∀ l x (t : ℝ), Tg l (φ (x, t)) = Tg l (φ (x, 0)) := fun l x t => by
    have h1 := φ.map_vadd (x, 0) (t • ((0 : Fin (k + 1) → ℝ), (1 : ℝ)))
    have h2 := (Tg l).map_vadd (φ (x, 0)) (t • φ.linear (0, 1))
    rw [vadd_eq_add, vadd_eq_add, map_smul] at h1
    rw [vadd_eq_add, vadd_eq_add, map_smul, hTge l, smul_zero, zero_add] at h2
    have hxt : (x, t) = t • ((0 : Fin (k + 1) → ℝ), (1 : ℝ)) + (x, 0) := by ext <;> simp
    rw [hxt, h1, h2]
  -- at points over the open simplex, each tangent wall is positive, or zero and increasing
  have hTgpos : ∀ x ∈ modelSimplex k, (∀ i, 0 < x i) → ∀ (t : ℝ) l,
      0 < Tg l (φ (x, t)) ∨ (Tg l (φ (x, t)) = 0 ∧ 0 < (Tg l).contLinear w) := by
    intro x hx hpos t l
    let h : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := (Tg l).toAffineMap.comp
      (φ.comp (LinearMap.inl ℝ (Fin (k + 1) → ℝ) ℝ).toAffineMap)
    have hh : ∀ x', h x' = Tg l (φ (x', 0)) := fun x' => rfl
    have hnn : ∀ x' ∈ modelSimplex k, 0 ≤ h x' := fun x' hx' => by
      rw [hh, ← hTginv l x' (a x')]
      have hm : φ (x', a x') ∈ φ '' prism a b := ⟨_, ⟨hx', le_rfl, had.1 x' hx'⟩, rfl⟩
      exact hTgP l _ (hCP hm) (by
        rw [(gaugeC_eq_zero_iff Λ ζ a b hsum hφ hrec _).2 hm]; exact hs₀.le)
    rw [hTginv l x t, ← hh]
    rcases (hnn x hx).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq.symm, hTgw' l fun p hp => ?_⟩
      rw [show p = (p.1, p.2) from rfl, hTginv l p.1 p.2, ← hh]
      exact affine_eq_zero_of_interior hnn hx hpos heq.symm hp.1.2
  have hfin : Finite (RegionIdx k m i₀ ιT) := inferInstance
  have hint : ∃ y, ∀ i, 0 < regionWalls Λ ζ a b i₀ Tg r s st i y := by
    have hev : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < regionWalls Λ ζ a b i₀ Tg r s st i (y₀ + δ • w) := by
      intro i
      refine eventually_pos_add_smul _ ?_
      rcases i with i | (j | j) | (_ | l)
      · left
        simp only [regionWalls, ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
          pXi_apply, hΛy₀, ContinuousAffineMap.coe_const, Function.const_apply, smul_eq_mul]
        exact mul_pos (by positivity) (sub_pos.2 hrc)
      · left
        simp only [regionWalls, ContinuousAffineMap.sub_apply, pZ_apply, hζy₀,
          ContinuousAffineMap.coe_const, Function.const_apply, Pi.zero_apply, sub_zero]
        exact hε
      · left
        simp only [regionWalls, ContinuousAffineMap.add_apply, pZ_apply, hζy₀,
          ContinuousAffineMap.coe_const, Function.const_apply, Pi.zero_apply, add_zero]
        exact hε
      · left
        simp only [regionWalls, ContinuousAffineMap.sub_apply, pOf_apply, hΛy₀,
          ContinuousAffineMap.coe_const, Function.const_apply]
        linarith
      · exact hTgpos c₀ hc₀ (fun _ => by positivity) _ l
    obtain ⟨δ, hδ⟩ := (Filter.eventually_all.2 hev).exists
    exact ⟨_, hδ⟩
  have hRclosed : IsClosed R := by
    rw [hRdef, moveRegion, absRegionE_eq]
    exact (isConvexPolyhedron_setOf_forall _).isClosed
  have hcpt : IsCompact R := hP.isCompact.of_isClosed_subset hRclosed hRP
  have hαβ : ∀ y ∈ R, regionBot Λ a r y ≤ regionTop Λ b r st y := fun y hy => by
    obtain ⟨-, -, h3, -, -, -⟩ := (hRmem y).1 hy
    simp only [regionBot, regionTop, ContinuousAffineMap.smul_apply, ContinuousAffineMap.add_apply,
      pOf_apply, ContinuousAffineMap.coe_const, Function.const_apply, smul_eq_mul]
    exact (rescale_iff₂ hr _ _).2 (by linarith)
  -- the collar corner: just inside the attached walls near the vertex `i₀`
  have hcorner : ∃ y, (∀ j ∈ range Sum.inl, -1 < regionWalls Λ ζ a b i₀ Tg r s st j y ∧
      regionWalls Λ ζ a b i₀ Tg r s st j y < 0) ∧
      ∀ j ∉ range Sum.inl, 0 < regionWalls Λ ζ a b i₀ Tg r s st j y := by
    set x₁ : Fin (k + 1) → ℝ := fun i => if i = i₀ then 1 - k * (3 * r / 4) else 3 * r / 4
    have hx₁ : ∑ i, x₁ i = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have : ∀ i ∈ Finset.univ.erase i₀, x₁ i = 3 * r / 4 := fun i hi => by
        simp [x₁, Finset.ne_of_mem_erase hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [x₁]
    obtain ⟨hΛ1, hζ1⟩ := hφ (x₁, 0) hx₁
    have hk : (k : ℝ) * r < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < k + 1)).1 hrc
      nlinarith
    have hx₁i₀ : 1 / 4 ≤ x₁ i₀ := by simp only [x₁, ite_eq_left rfl]; nlinarith
    have hx₁pos : ∀ i, 0 < x₁ i := fun i => by
      simp only [x₁]; split_ifs <;> linarith
    have hx₁Δ : x₁ ∈ modelSimplex k := ⟨fun i => (hx₁pos i).le, hx₁⟩
    have hev : ∀ j : {j // j ∉ range (Sum.inl : {i // i ≠ i₀} → RegionIdx k m i₀ ιT)},
        ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          0 < regionWalls Λ ζ a b i₀ Tg r s st j (φ (x₁, 0) + δ • w) := by
      rintro ⟨j, hj⟩
      refine eventually_pos_add_smul _ ?_
      rcases j with j | (j | j) | (_ | l)
      · exact absurd ⟨j, rfl⟩ hj
      · left
        simp only [regionWalls, ContinuousAffineMap.sub_apply, pZ_apply, hζ1,
          ContinuousAffineMap.coe_const, Function.const_apply, Pi.zero_apply, sub_zero]
        exact hε
      · left
        simp only [regionWalls, ContinuousAffineMap.add_apply, pZ_apply, hζ1,
          ContinuousAffineMap.coe_const, Function.const_apply, Pi.zero_apply, add_zero]
        exact hε
      · left
        simp only [regionWalls, ContinuousAffineMap.sub_apply, pOf_apply, hΛ1,
          ContinuousAffineMap.coe_const, Function.const_apply]
        have := hlin x₁ hx₁
        nlinarith
      · exact hTgpos x₁ hx₁Δ hx₁pos 0 l
    obtain ⟨δ, hδ⟩ := (Filter.eventually_all.2 hev).exists
    refine ⟨φ (x₁, 0) + δ • w, fun j hj => ?_, fun j hj => hδ ⟨j, hj⟩⟩
    obtain ⟨⟨i, hi⟩, rfl⟩ := hj
    simp only [regionWalls, ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
      pXi_apply, hΛshift, hΛ1, ContinuousAffineMap.coe_const, Function.const_apply, smul_eq_mul,
      x₁, ite_eq_right hi]
    constructor
    · rw [show 3 * r / 4 - r = -(r / 4) by ring, mul_neg, neg_lt_neg_iff,
        show 2 / r * (r / 4) = 1 / 2 by field_simp; ring]
      norm_num
    · rw [show 3 * r / 4 - r = -(r / 4) by ring, mul_neg, neg_lt_zero]
      positivity
  obtain ⟨Φ, hΦid, hΦR⟩ := exists_plEquiv_absorb hA (regionWalls Λ ζ a b i₀ Tg r s st)
    (range Sum.inl) (regionTau Λ r) (regionBot Λ a r) (regionTop Λ b r st) he hLe hαe hβe hint
    hcorner hcpt hαβ hNY hNX hcup
  refine ⟨Φ, fun y => ?_⟩
  have hVR : ∀ z ∈ V, z ∉ R := fun z hz hzR => by
    have := hRψ z hzR; rw [hVψ z hz] at this; linarith
  by_cases hyR : (y : E) ∈ R
  · have h1 := hΦR y hyR
    exact ⟨fun h => absurd h1 (hVR _ h), fun h => absurd hyR (hVR _ h)⟩
  · rw [hΦid y hyR]

omit [FiniteDimensional ℝ E] in
/-- The inverse of a PL homeomorphism preserving `V` preserves `V`. -/
theorem PLEquiv.preserves_symm {X Y : Set E} {V : Set E} (Φ : PLEquiv X Y) (Ψ : PLEquiv Y X) (_h : Ψ = Φ.symm)
    (hΦ : ∀ x, (Φ.toHomeomorph x : E) ∈ V ↔ (x : E) ∈ V) :
    ∀ y, (Ψ.toHomeomorph y : E) ∈ V ↔ (y : E) ∈ V := by
  subst _h
  intro y
  have := hΦ (Φ.toHomeomorph.symm y)
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

omit [FiniteDimensional ℝ E] in
/-- The value of an affine function along `φ` is affine on the hyperplane; if it vanishes at
the vertices it vanishes on the hyperplane. -/
theorem affine_comp_eq_zero {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
    (f : E →ᴬ[ℝ] ℝ) (c : ℝ) (g : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ)
    (h : ∀ x ∈ modelSimplex k, f (φ (x, 0)) + c * g x = 0) {x : Fin (k + 1) → ℝ}
    (hx : ∑ i, x i = 1) : f (φ (x, 0)) + c * g x = 0 := by
  let H : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ :=
    f.toAffineMap.comp (φ.comp (LinearMap.inl ℝ (Fin (k + 1) → ℝ) ℝ).toAffineMap) + c • g
  have hH : ∀ x', H x' = f (φ (x', 0)) + c * g x' := fun x' => rfl
  rw [← hH, affine_eq_sum_vertex H hx]
  simp [hH, h _ (simplexVertex_mem _)]

omit [FiniteDimensional ℝ E] in
/-- Values along `φ` move linearly in the vertical direction. -/
theorem affine_comp_vert {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} (f : E →ᴬ[ℝ] ℝ)
    (x : Fin (k + 1) → ℝ) (t : ℝ) :
    f (φ (x, t)) = f (φ (x, 0)) + t * f.contLinear (φ.linear (0, 1)) := by
  have h1 := φ.map_vadd (x, 0) (t • ((0 : Fin (k + 1) → ℝ), (1 : ℝ)))
  have h2 := f.map_vadd (φ (x, 0)) (t • φ.linear (0, 1))
  rw [vadd_eq_add, vadd_eq_add, map_smul] at h1
  rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at h2
  have hxt : (x, t) = t • ((0 : Fin (k + 1) → ℝ), (1 : ℝ)) + (x, 0) := by ext <;> simp
  rw [hxt, h1, h2, add_comm]

/-- **C2 from the absorption model, general form.** The prism has a degenerate facet `i₀`.
Near the moving region, `P` is described by:
* guards `G g` (PL, `≥ 0` on `P`, vanishing on the prism only in its kept part), positivity of
  which makes `P` locally equal to the half-spaces of the tangent facets and of the top facet
  (`hloc`);
* tangent facets `Tg l` (affine, `≥ 0` on `P`, invariant in the vertical direction); those
  containing the prism increase along a common direction `w`;
* an optional top facet `λ` (affine, `≥ 0` on `P`, decreasing vertically, vanishing on the top of
  the prism). -/
theorem expansionInv_of_absorb (hA : AbsorbModelCornerStmt) {P X Y V : Set E}
    (hP : IsCompactPolyhedron P) (hV : IsCompactPolyhedron V) (hVY : V ⊆ Y)
    (hc : IsPrismCollapse X Y k φ a b) {i₀ : Fin (k + 1)}
    (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) (hXP : X ⊆ P)
    {ιG : Type} [Fintype ιG] (G : ιG → E → ℝ) (hGPL : ∀ g, TauCeti.IsPLOn (G g) P)
    (hG0 : ∀ g, ∀ y ∈ P, 0 ≤ G g y)
    (hGC : ∀ g, ∀ p ∈ prism a b, G g (φ p) = 0 → p ∈ prismKept a b)
    {W : Set E} (hW : IsOpen W) (hCW : φ '' prism a b ⊆ W)
    {ιT : Type} [Fintype ιT] (Tg : ιT → E →ᴬ[ℝ] ℝ)
    (hTge : ∀ l, (Tg l).contLinear (φ.linear (0, 1)) = 0)
    (hTgP : ∀ l, ∀ y ∈ P ∩ W, 0 ≤ Tg l y)
    (hTgw : ∃ w, ∀ l, (∀ p ∈ prism a b, Tg l (φ p) = 0) → 0 < (Tg l).contLinear w)
    (tp : Option (E →ᴬ[ℝ] ℝ))
    (htp : ∀ f ∈ tp, f.contLinear (φ.linear (0, 1)) < 0 ∧
      (∀ x ∈ modelSimplex k, f (φ (x, b x)) = 0) ∧ ∀ y ∈ P ∩ W, 0 ≤ f y)
    (hloc : ∀ y ∈ P ∩ W, (∀ g, 0 < G g y) → ∀ᶠ z in 𝓝 y, (∀ l, 0 ≤ Tg l z) →
      (∀ f ∈ tp, 0 ≤ f z) → z ∈ P) : ExpansionInv P X Y V := by
  classical
  obtain ⟨had, hinj, -, rfl, hCY⟩ := hc
  intro ψ ψ' hψ hψ'
  set lam : E →ₗ[ℝ] ℝ := (tp.map fun f => (f.contLinear : E →ₗ[ℝ] ℝ)).getD 0
  obtain ⟨m, Λ, ζ, hsum, hφ, hrec, -, hΛe, hζe, hlam⟩ := exists_prism_coords had hinj lam
  have hCP : φ '' prism a b ⊆ P := subset_union_right.trans hXP
  have hYP : Y ⊆ P := subset_union_left.trans hXP
  have hVP : V ⊆ P := hVY.trans hYP
  have hC0 := gaugeC_eq_zero_iff Λ ζ a b hsum hφ hrec
  have hF0 := gaugeF_eq_zero_iff Λ ζ a b i₀ hsum hφ hrec hdeg
  have hCn := gaugeC_nonneg Λ ζ a b
  have hFn : ∀ y, 0 ≤ gaugeF Λ ζ a b i₀ y := fun y =>
    (hCn y).trans (gaugeC_le_gaugeF Λ ζ a b i₀ y)
  have hFY : ∀ y, gaugeF Λ ζ a b i₀ y = 0 → y ∈ Y := fun y h => by
    have := (hF0 y).1 h
    rw [← hCY] at this
    exact this.2
  -- the top facet in coordinates: `f = μ (τ - b ∘ ξ)`
  have htopc : ∀ f ∈ tp, ∀ y, f y = f.contLinear (φ.linear (0, 1)) * ((Λ y).2 - b (Λ y).1) := by
    intro f hf y
    obtain ⟨hμ, hftop, -⟩ := htp f hf
    have hlamf : lam = (f.contLinear : E →ₗ[ℝ] ℝ) := by
      simp only [lam, Option.mem_def.1 hf, Option.map_some, Option.getD_some]
    have h1 : f.contLinear (y - φ (Λ y)) = 0 := by
      have := hlam (by rw [hlamf]; exact hμ.ne) y
      rwa [hlamf] at this
    have h2 : f y = f (φ (Λ y)) := by
      have := f.map_vadd (φ (Λ y)) (y - φ (Λ y))
      rw [vadd_eq_add, sub_add_cancel, vadd_eq_add, h1, zero_add] at this
      exact this
    have h3 := affine_comp_eq_zero (φ := φ) f (f.contLinear (φ.linear (0, 1))) b
      (fun x hx => by have := hftop x hx; rw [affine_comp_vert] at this; linarith) (hsum y)
    rw [h2, show Λ y = ((Λ y).1, (Λ y).2) from rfl, affine_comp_vert]
    linarith
  -- below a scale `s₀`, the gauge sublevel set of `C` in `P` lies in `W`
  obtain ⟨s₀, hs₀, hs₀W⟩ : ∃ s₀ > 0, ∀ y ∈ P, gaugeC Λ ζ a b y ≤ s₀ → y ∈ W := by
    have hK : IsCompact (P \ W) := hP.isCompact.diff hW
    rcases (P \ W).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy _ => by
        by_contra hyW; exact (eq_empty_iff_forall_notMem.1 he) y ⟨hy, hyW⟩⟩
    obtain ⟨ym, hym, hmin⟩ := hK.exists_isMinOn hne
      ((isPLOn_gaugeC Λ ζ a b univ).continuousOn.mono (subset_univ _))
    have hpos : 0 < gaugeC Λ ζ a b ym := by
      rcases (hCn ym).lt_or_eq with h | h
      · exact h
      · exact absurd (hCW ((hC0 ym).1 h.symm)) hym.2
    refine ⟨gaugeC Λ ζ a b ym / 2, by positivity, fun y hy hle => ?_⟩
    by_contra hyW
    have := hmin ⟨hy, hyW⟩
    simp only [mem_ofPred_eq] at this
    linarith
  have htop : (tp.isSome = true) → ∀ y ∈ P, gaugeC Λ ζ a b y ≤ s₀ → (Λ y).2 ≤ b (Λ y).1 := by
    intro ht y hy hys
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 ht
    have hfm : f ∈ tp := hf
    have := (htp f hfm).2.2 y ⟨hy, hs₀W y hy hys⟩
    rw [htopc f hfm y] at this
    have hμ := (htp f hfm).1
    nlinarith
  -- the transverse direction
  have hΛlin : ∀ v : (Fin (k + 1) → ℝ) × ℝ, ∑ i, v.1 i = 0 → Λ.contLinear (φ.linear v) = v := by
    intro v hv
    set q₀ : (Fin (k + 1) → ℝ) × ℝ := (simplexVertex 0, 0)
    have hq₀ : ∑ i, q₀.1 i = 1 := by simp [q₀]
    have hq₁ : ∑ i, (v + q₀).1 i = 1 := by simp [Finset.sum_add_distrib, hv, hq₀]
    have := Λ.map_vadd (φ q₀) (φ.linear v)
    rw [vadd_eq_add, vadd_eq_add, ← vadd_eq_add (φ.linear v), ← φ.map_vadd, vadd_eq_add,
      (hφ _ hq₁).1, (hφ _ hq₀).1] at this
    exact (add_right_cancel this).symm
  obtain ⟨w₀, hw₀⟩ := hTgw
  set v₀ := Λ.contLinear w₀
  have hv₀ : ∑ i, v₀.1 i = 0 := by
    have h1 := hsum w₀
    have h2 := hsum 0
    rw [show v₀ = Λ w₀ - Λ 0 from contLinear_eq_sub Λ w₀]
    simp [Finset.sum_sub_distrib, h1, h2]
  have hTgw' : ∃ w, Λ.contLinear w = 0 ∧
      ∀ l, (∀ p ∈ prism a b, Tg l (φ p) = 0) → 0 < (Tg l).contLinear w := by
    refine ⟨w₀ - φ.linear v₀, by rw [map_sub, hΛlin v₀ hv₀, sub_self], fun l hl => ?_⟩
    -- `Tg l ∘ φ` vanishes on the hyperplane, so its linear part kills `φ.linear v₀`
    have hz : ∀ x : Fin (k + 1) → ℝ, ∑ i, x i = 1 → Tg l (φ (x, 0)) = 0 := fun x hx => by
      have := affine_comp_eq_zero (φ := φ) (Tg l) 0 b (fun x' hx' => by
        have h := hl (x', a x') ⟨hx', le_rfl, had.1 x' hx'⟩
        rw [affine_comp_vert, hTge l, mul_zero, add_zero] at h
        rw [h]; ring) hx
      simpa using this
    have hz' : ∀ q : (Fin (k + 1) → ℝ) × ℝ, ∑ i, q.1 i = 1 → Tg l (φ q) = 0 := fun q hq => by
      rw [show q = (q.1, q.2) from rfl, affine_comp_vert, hTge l, mul_zero, add_zero]
      exact hz q.1 hq
    have hlin0 : (Tg l).contLinear (φ.linear v₀) = 0 := by
      set q₀ : (Fin (k + 1) → ℝ) × ℝ := (simplexVertex 0, 0)
      have hq₀ : ∑ i, q₀.1 i = 1 := by simp [q₀]
      have hq₁ : ∑ i, (v₀ + q₀).1 i = 1 := by simp [Finset.sum_add_distrib, hv₀, hq₀]
      have := (Tg l).map_vadd (φ q₀) (φ.linear v₀)
      rw [vadd_eq_add, vadd_eq_add, ← vadd_eq_add (φ.linear v₀), ← φ.map_vadd, vadd_eq_add,
        hz' _ hq₁, hz' _ hq₀, add_zero] at this
      exact this.symm
    rw [map_sub, hlin0, sub_zero]
    exact hw₀ l hl
  -- domination constants
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_le_mul_of_isPLOn hP (isPLOn_gaugeF Λ ζ a b i₀ P)
    (isPLOn_add hψ'.1 (isPLOn_gaugeC Λ ζ a b P)) (fun y hy => add_nonneg (hψ'.2.1 y hy) (hCn y))
    fun y hy h0 => by
      have h1 : ψ' y = 0 := le_antisymm (by linarith [hCn y]) (hψ'.2.1 y hy)
      have h2 : gaugeC Λ ζ a b y = 0 := by linarith [hCn y]
      have hyF : y ∈ φ '' prismKept a b := by
        rw [← hCY]; exact ⟨(hC0 y).1 h2, (hψ'.2.2 y hy).1 h1⟩
      exact (hF0 y).2 hyF
  have hdomG : ∀ g, ∃ Lg, 0 ≤ Lg ∧ ∀ y ∈ P, gaugeF Λ ζ a b i₀ y ≤ Lg * (G g y +
      gaugeC Λ ζ a b y) := fun g => exists_le_mul_of_isPLOn hP (isPLOn_gaugeF Λ ζ a b i₀ P)
    (isPLOn_add (hGPL g) (isPLOn_gaugeC Λ ζ a b P)) (fun y hy => add_nonneg (hG0 g y hy) (hCn y))
    fun y hy h0 => by
      have h1 : G g y = 0 := le_antisymm (by linarith [hCn y]) (hG0 g y hy)
      have h2 : gaugeC Λ ζ a b y = 0 := by linarith [hCn y]
      obtain ⟨p, hp, rfl⟩ := (hC0 y).1 h2
      exact (hF0 _).2 ⟨p, hGC g p hp h1, rfl⟩
  choose LG hLG0 hLG using hdomG
  set L := L₁ + ∑ g, LG g + 1
  have hLGs : ∀ g, LG g ≤ ∑ g, LG g := fun g =>
    Finset.single_le_sum (fun g _ => hLG0 g) (Finset.mem_univ g)
  have hsum0 : 0 ≤ ∑ g, LG g := Finset.sum_nonneg fun g _ => hLG0 g
  have hL1 : 1 ≤ L := by linarith
  have hLψ : ∀ y ∈ P, gaugeF Λ ζ a b i₀ y ≤ L * (ψ' y + gaugeC Λ ζ a b y) := fun y hy =>
    (hL₁ y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (hψ'.2.1 y hy) (hCn y)))
  have hLω : ∀ g, ∀ y ∈ P, gaugeF Λ ζ a b i₀ y ≤ L * (G g y + gaugeC Λ ζ a b y) :=
    fun g y hy => (hLG g y hy).trans (mul_le_mul_of_nonneg_right (by linarith [hLGs g])
      (add_nonneg (hG0 g y hy) (hCn y)))
  have hloc' : ∀ y ∈ P, gaugeC Λ ζ a b y ≤ s₀ → (∀ g, 0 < G g y) → ∀ᶠ z in 𝓝 y,
      (∀ l, 0 ≤ Tg l z) → (tp.isSome = true → (Λ z).2 ≤ b (Λ z).1) → z ∈ P :=
    fun y hy hys hG => by
    filter_upwards [hloc y ⟨hy, hs₀W y hy hys⟩ hG] with z hz hT htz
    refine hz hT fun f hf => ?_
    rw [htopc f hf z]
    have := htz (Option.isSome_iff_exists.2 ⟨f, hf⟩)
    have hμ := (htp f hf).1
    nlinarith
  have h8L : 0 < 8 * L := by positivity
  set gY : E → ℝ := fun y => min (ψ' y) (gaugeF Λ ζ a b i₀ y / (8 * L))
  set gX : E → ℝ := fun y => min (gY y) (gaugeC Λ ζ a b y)
  have hgYPL : TauCeti.IsPLOn gY P := isPLOn_min hψ'.1
    ((isPLOn_const_mul (isPLOn_gaugeF Λ ζ a b i₀ P) (1 / (8 * L))).congr fun y _ => by
      simp only; ring)
  have hgXPL : TauCeti.IsPLOn gX P := isPLOn_min hgYPL (isPLOn_gaugeC Λ ζ a b P)
  have hgYn : ∀ y ∈ P, 0 ≤ gY y := fun y hy =>
    le_min (hψ'.2.1 y hy) (div_nonneg (hFn y) h8L.le)
  have hgXn : ∀ y ∈ P, 0 ≤ gX y := fun y hy => le_min (hgYn y hy) (hCn y)
  have hmin0 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (min u v = 0 ↔ u = 0 ∨ v = 0) := fun u v hu hv => by
    constructor
    · intro h
      rcases min_choice u v with h' | h' <;> rw [h'] at h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h) <;> simp [h, hu, hv]
  have hgY0 : ∀ y ∈ P, gY y = 0 ↔ y ∈ Y := fun y hy => by
    simp only [gY]
    rw [hmin0 _ _ (hψ'.2.1 y hy) (div_nonneg (hFn y) h8L.le), div_eq_zero_iff,
      (hψ'.2.2 y hy)]
    constructor
    · rintro (h | h | h)
      · exact h
      · exact hFY y h
      · exact absurd h h8L.ne'
    · exact fun h => Or.inl h
  have hgX0 : ∀ y ∈ P, gX y = 0 ↔ y ∈ Y ∪ φ '' prism a b := fun y hy => by
    simp only [gX]
    rw [hmin0 _ _ (hgYn y hy) (hCn y), hgY0 y hy, hC0, mem_union]
  have h1 := eventually_exists_sublevel_plEquiv_rel hP hψ.1 hgXPL hψ.2.1 hgXn
    (fun y hy => by rw [(hψ.2.2 y hy), hgX0 y hy]) (V := fun _ : Unit => V) (fun _ => hV)
    fun _ => hVP
  have h2 := eventually_exists_sublevel_plEquiv_rel hP hψ'.1 hgYPL hψ'.2.1 hgYn
    (fun y hy => by rw [(hψ'.2.2 y hy), hgY0 y hy]) (V := fun _ : Unit => V) (fun _ => hV)
    fun _ => hVP
  have h3 := eventually_plEquiv_core hA had hdeg hsum hφ hrec hΛe hζe hP hCP hψ'.1 hψ'.2.1
    (fun y hy => (hψ'.2.2 y (hVP hy)).2 (hVY hy)) hs₀ Tg hTge
    (fun l y hy hys => hTgP l y ⟨hy, hs₀W y hy hys⟩) hTgw' (tp.isSome = true) htop
    G hloc' hL1 hLψ hLω
  filter_upwards [h1, h2, h3] with ε ⟨Φ1, hΦ1⟩ ⟨Φ2, hΦ2⟩ ⟨Φ3, hΦ3⟩
  refine ⟨Φ1.trans (Φ3.trans Φ2.symm), fun x => ?_⟩
  have h2s := PLEquiv.preserves_symm Φ2 Φ2.symm rfl (hΦ2 ())
  show ((Φ2.symm.toHomeomorph (Φ3.toHomeomorph (Φ1.toHomeomorph x))) : E) ∈ V ↔ _
  rw [h2s, hΦ3, hΦ1 ()]

end Core

section Kept

/-- A compact subpolyhedron `Z ⊆ P` has a neighbourhood function in `P` (the derived one). -/
theorem exists_isNbhdFn {P Z : Set E} (hP : IsCompactPolyhedron P) (hZ : IsCompactPolyhedron Z)
    (hZP : Z ⊆ P) : ∃ ψ : E → ℝ, IsNbhdFn P Z ψ := by
  classical
  obtain ⟨K, ⟨hKf, rfl⟩, hKZ, -⟩ := hP.exists_triangulation (Y := fun _ : Unit => Z)
    (fun _ => hZ) (fun _ => hZP) (M := Empty) (F := ℝ) (f := Empty.elim) (fun m => m.elim)
  have h := isNbhdFn_derivedNbhdFn hKf (subcomplexIn_le K Z)
  rw [(hKZ ()).2] at h
  exact ⟨_, h⟩


/-- `X ↘ Y` by a prism in `P` that meets `∂P` only in its kept part (disjunct (iii) of
`PrismCollapseIn`). This includes prisms inside the interior of `P`. -/
def PrismCollapseKeptIn (P X Y : Set E) : Prop :=
  ∃ k φ a b, IsPrismCollapse X Y k φ a b ∧ X ⊆ P ∧
    ∀ p ∈ prism a b, φ p ∈ frontier P → p ∈ prismKept a b

omit [FiniteDimensional ℝ E] in
/-- A kept-contact collapse is a `PrismCollapseIn`. -/
theorem PrismCollapseKeptIn.prismCollapseIn {P X Y : Set E} (h : PrismCollapseKeptIn P X Y) :
    PrismCollapseIn P X Y := by
  obtain ⟨k, φ, a, b, hc, hXP, hfr⟩ := h
  exact ⟨k, φ, a, b, hc, hXP, Or.inl hfr⟩

/-- **C2 for simplex-type prism collapses meeting `∂P` only in their kept part**, from the
corner absorption model: the prism has a degenerate facet `i₀` (`a = b` there), which becomes
a free wall of the model, so that the collar corner exists. -/
theorem expansionInv_of_degenerate_keptIn (hA : AbsorbModelCornerStmt) {P X Y V : Set E}
    (hP : IsCompactPolyhedron P) (hV : IsCompactPolyhedron V) (hVY : V ⊆ Y) {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (hc : IsPrismCollapse X Y k φ a b) {i₀ : Fin (k + 1)}
    (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) (hXP : X ⊆ P)
    (hfr : ∀ p ∈ prism a b, φ p ∈ frontier P → p ∈ prismKept a b) : ExpansionInv P X Y V := by
  obtain ⟨ω, hω, hω0, hωz⟩ := exists_isNbhdFn_frontier hP
  have hPc := hP.isClosed
  refine expansionInv_of_absorb hA hP hV hVY hc hdeg hXP (fun _ : Unit => ω) (fun _ => hω)
    (fun _ => hω0) (fun _ p hp h0 => ?_) isOpen_univ (subset_univ _) (ιT := Empty) Empty.elim
    (fun l => l.elim) (fun l => l.elim) ⟨0, fun l => l.elim⟩ none (fun f hf => by simp at hf)
    fun y ⟨hy, _⟩ hG => ?_
  · have hCP : φ p ∈ P := hXP (by rw [hc.2.2.2.1]; exact Or.inr ⟨p, hp, rfl⟩)
    exact hfr p hp ((hωz _ hCP).1 h0)
  · have hint : y ∈ interior P := by
      by_contra hn
      have := (hωz y hy).2 ⟨subset_closure hy, hn⟩
      linarith [hG ()]
    filter_upwards [isOpen_interior.mem_nhds hint] with z hz _ _
    exact interior_subset hz

/-- Expansion invariance is reflexive. -/
theorem ExpansionInv.refl {P X V : Set E} (hP : IsCompactPolyhedron P)
    (hV : IsCompactPolyhedron V) (hVP : V ⊆ P) : ExpansionInv P X X V := by
  classical
  intro ψ ψ' hψ hψ'
  exact eventually_exists_sublevel_plEquiv_rel hP hψ.1 hψ'.1 hψ.2.1 hψ'.2.1
    (fun x hx => by rw [hψ.2.2 x hx, hψ'.2.2 x hx]) (V := fun _ : Unit => V) (fun _ => hV)
    (fun _ => hVP) |>.mono fun ε ⟨Φ, hΦ⟩ => ⟨Φ, hΦ ()⟩

/-- Expansion invariance composes through a compact subpolyhedron `Z ⊆ P`. -/
theorem ExpansionInv.trans {P X Z Y V : Set E} (hP : IsCompactPolyhedron P)
    (hZ : IsCompactPolyhedron Z) (hZP : Z ⊆ P) (h₁ : ExpansionInv P X Z V)
    (h₂ : ExpansionInv P Z Y V) : ExpansionInv P X Y V := by
  intro ψ ψ' hψ hψ'
  obtain ⟨χ, hχ⟩ := exists_isNbhdFn hP hZ hZP
  filter_upwards [h₁ ψ χ hψ hχ, h₂ χ ψ' hχ hψ'] with ε ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩
  refine ⟨Φ₁.trans Φ₂, fun x => ?_⟩
  show (Φ₂.toHomeomorph (Φ₁.toHomeomorph x) : E) ∈ V ↔ _
  rw [hΦ₂, hΦ₁]

/-- **Composition along the staircase.** If every nondegenerate staircase step of a prism
collapse `X ↘ Y` satisfies expansion invariance, so does `X ↘ Y`. -/
theorem expansionInv_of_staircase {P X Y V : Set E} (hP : IsCompactPolyhedron P)
    (hY : IsCompactPolyhedron Y) (hV : IsCompactPolyhedron V) (hVY : V ⊆ Y) {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (hc : IsPrismCollapse X Y k φ a b) (hXP : X ⊆ P)
    (hstep : ∀ j : Fin (k + 1), a (simplexVertex j) < b (simplexVertex j) → ∀ X' Y',
      IsPrismCollapse X' Y' k φ (stairU a b (j + 1)) (stairU a b j) → X' ⊆ X → Y ⊆ Y' →
      ExpansionInv P X' Y' V) : ExpansionInv P X Y V := by
  obtain ⟨had, hinj, hYc, hX, hCY⟩ := hc
  have hab := had.1
  have hYP : Y ⊆ P := fun y hy => hXP (by rw [hX]; exact Or.inl hy)
  have hVP := hVY.trans hYP
  have hφc : Continuous φ := φ.continuous_of_finiteDimensional
  -- the stages `X_j = Y ∪ φ (T_j)`
  set Xs : ℕ → Set E := fun j => Y ∪ φ '' prism a (stairU a b j)
  have hXs_poly : ∀ j, IsCompactPolyhedron (Xs j) := fun j =>
    hY.union ((isCompactPolyhedron_prism a _).image
      (isPLOn_continuousAffineMap (⟨φ, hφc⟩ : _ →ᴬ[ℝ] E) _))
  have hXs_sub : ∀ j, Xs j ⊆ X := fun j => by
    rw [hX]; exact union_subset_union_right _ (image_mono (stairPrism_subset hab j))
  have hX0 : Xs 0 = X := by simp only [Xs]; rw [stairPrism_zero, hX]
  have hXlast : Xs (k + 1) = Y := by
    refine union_eq_left.2 ?_
    refine (image_mono (stairPrism_last_subset hab)).trans ?_
    rw [← hCY]
    exact inter_subset_right
  -- one staircase step
  have step : ∀ j : Fin (k + 1), ExpansionInv P (Xs j) (Xs (j + 1)) V := by
    intro j
    have hunion : Xs j = Xs (j + 1) ∪ φ '' prism (stairU a b (j + 1)) (stairU a b j) := by
      simp only [Xs]
      rw [stairPrism_succ_union hab j, image_union, union_assoc]
    by_cases hj : a (simplexVertex j) < b (simplexVertex j)
    · obtain ⟨had', -⟩ := stair_admissible hab j hj
      have hσ : prism (stairU a b (j + 1)) (stairU a b j) ⊆ prism a b :=
        (stairCell_subset hab j).trans (stairPrism_subset hab j)
      have hkeptsub : prismKept a b ⊆ prism a b := prismKept_subset_prism a b
      have hcap : φ '' prism (stairU a b (j + 1)) (stairU a b j) ∩ Xs (j + 1) =
          φ '' prismKept (stairU a b (j + 1)) (stairU a b j) := by
        have hY' : φ '' (prism (stairU a b (j + 1)) (stairU a b j) ∩ prismKept a b) =
            φ '' prism (stairU a b (j + 1)) (stairU a b j) ∩ Y := by
          rw [hinj.image_inter hσ hkeptsub, ← hCY, ← inter_assoc,
            inter_eq_left.2 (image_mono hσ)]
        rw [← stair_inter_eq hab j]
        conv_rhs => rw [inter_union_distrib_left, image_union,
          hinj.image_inter hσ (stairPrism_subset hab _), hY']
        simp only [Xs]
        rw [inter_union_distrib_left, union_comm]
      exact hstep j hj _ _ ⟨had', hinj.mono hσ, (hXs_poly _).isClosed, hunion, hcap⟩
        (hXs_sub j) subset_union_left
    · have : Xs j = Xs (j + 1) := by
        rw [hunion, union_eq_left]
        exact (image_mono (stairCell_subset_of_eq hab j hj)).trans subset_union_right
      rw [this]
      exact ExpansionInv.refl hP hV hVP
  -- compose along the staircase
  have key : ∀ j ≤ k + 1, ExpansionInv P X (Xs j) V := by
    intro j hj
    induction j with
    | zero => rw [hX0]; exact ExpansionInv.refl hP hV hVP
    | succ j ih =>
      exact (ih (by omega)).trans hP (hXs_poly j) ((hXs_sub j).trans hXP)
        (step ⟨j, by omega⟩)
  rw [← hXlast]
  exact key (k + 1) le_rfl

/-- **C2 for prism collapses meeting `∂P` only in their kept part**, from the corner absorption
model. The prism is refined into its staircase of `k + 1` simplex-type collapses
(`TopComb.stairPrism_succ_union`, `TopComb.stair_inter_eq`), each covered by
`expansionInv_of_degenerate_keptIn`; the steps compose by `ExpansionInv.trans`. -/
theorem expansionInv_of_keptIn (hA : AbsorbModelCornerStmt) {P X Y V : Set E}
    (hP : IsCompactPolyhedron P) (hY : IsCompactPolyhedron Y) (hV : IsCompactPolyhedron V)
    (hVY : V ⊆ Y) (h : PrismCollapseKeptIn P X Y) : ExpansionInv P X Y V := by
  obtain ⟨k, φ, a, b, hc, hXP, hfr⟩ := h
  have hab := hc.1.1
  refine expansionInv_of_staircase hP hY hV hVY hc hXP fun j hj X' Y' hc' hX'X hYY' => ?_
  refine expansionInv_of_degenerate_keptIn hA hP hV (hVY.trans hYY') hc'
    (stair_admissible hab j hj).2 (hX'X.trans hXP) fun p hp hpf => ?_
  have hσ : prism (stairU a b (j + 1)) (stairU a b j) ⊆ prism a b :=
    (stairCell_subset hab j).trans (stairPrism_subset hab j)
  rw [← stair_inter_eq hab j]
  exact ⟨hp, Or.inr (hfr p (hσ hp) hpf)⟩

omit [FiniteDimensional ℝ E] in
/-- The top facet in coordinates along `φ`: `λ (φ (x, t)) = μ (t - b x)` on the hyperplane. -/
theorem top_facet_eq {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
    {b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (f : E →ᴬ[ℝ] ℝ)
    (hf : ∀ x ∈ modelSimplex k, f (φ (x, b x)) = 0) {x : Fin (k + 1) → ℝ} (hx : ∑ i, x i = 1)
    (t : ℝ) : f (φ (x, t)) = f.contLinear (φ.linear (0, 1)) * (t - b x) := by
  have h3 := affine_comp_eq_zero (φ := φ) f (f.contLinear (φ.linear (0, 1))) b
    (fun x' hx' => by have := hf x' hx'; rw [affine_comp_vert] at this; linarith) hx
  rw [affine_comp_vert]
  linarith

/-- **C2 under a local facet model**, for a simplex-type prism (degenerate facet `i₀`). -/
theorem expansionInv_of_degenerate_model (hA : AbsorbModelCornerStmt) {P X Y V : Set E}
    (hP : IsCompactPolyhedron P) (hV : IsCompactPolyhedron V) (hVY : V ⊆ Y) {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (hc : IsPrismCollapse X Y k φ a b) {i₀ : Fin (k + 1)}
    (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) (hXP : X ⊆ P)
    (hM : PrismFacetModel P φ a b) : ExpansionInv P X Y V := by
  classical
  obtain ⟨W, ι, _, lam, kind, hW, hCW, hPW, hkept, htan, htop, htop1, w, hw⟩ := hM
  have hCP : φ '' prism a b ⊆ P := fun y hy => hXP (by rw [hc.2.2.2.1]; exact Or.inr hy)
  have hnn : ∀ l, ∀ y ∈ P ∩ W, 0 ≤ lam l y := fun l y hy => (hPW y hy.2).1 hy.1 l
  let G : {l // kind l = 0} → E → ℝ := fun l y => max (lam l y) 0
  let Tg : {l // kind l = 1} → E →ᴬ[ℝ] ℝ := fun l => lam l
  let tp : Option (E →ᴬ[ℝ] ℝ) := if h : ∃ l, kind l = 2 then some (lam h.choose) else none
  have htp_mem : ∀ f ∈ tp, ∃ l, kind l = 2 ∧ f = lam l := fun f hf => by
    simp only [tp] at hf
    split_ifs at hf with h
    · exact ⟨h.choose, h.choose_spec, (Option.some_injective _ hf).symm⟩
    · simp at hf
  refine expansionInv_of_absorb hA hP hV hVY hc hdeg hXP G
    (fun l => isPLOn_max (isPLOn_continuousAffineMap _ _)
      (isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ)) _))
    (fun l y _ => le_max_right _ _) (fun l p hp h0 => ?_) hW hCW Tg (fun l => htan l l.2)
    (fun l y hy => hnn l y hy) ⟨w, fun l hl => hw l l.2 hl⟩ tp (fun f hf => ?_)
    fun y hy hG => ?_
  · have hpW : φ p ∈ P ∩ W := ⟨hCP ⟨p, hp, rfl⟩, hCW ⟨p, hp, rfl⟩⟩
    have : lam l (φ p) = 0 := le_antisymm (by
      have := le_max_left (lam l (φ p)) 0; simp only [G] at h0; linarith) (hnn l _ hpW)
    exact hkept l l.2 p hp this
  · obtain ⟨l, hl, rfl⟩ := htp_mem f hf
    exact ⟨(htop l hl).1, (htop l hl).2, hnn l⟩
  · have hpos : ∀ l : {l // kind l = 0}, 0 < lam l y := fun l => by
      have := hG l
      simp only [G] at this
      rcases le_or_gt (lam l y) 0 with h | h
      · rw [max_eq_right h] at this; exact absurd this (lt_irrefl 0)
      · exact h
    have hev : ∀ l : {l // kind l = 0}, ∀ᶠ z in 𝓝 y, 0 < lam l z := fun l =>
      ((lam l).continuous.tendsto y).eventually (lt_mem_nhds (hpos l))
    filter_upwards [Filter.eventually_all.2 hev, hW.mem_nhds hy.2] with z hz hzW hT htz
    refine (hPW z hzW).2 fun l => ?_
    rcases (show kind l = 0 ∨ kind l = 1 ∨ kind l = 2 by omega) with h | h | h
    · exact (hz ⟨l, h⟩).le
    · exact hT ⟨l, h⟩
    · have hex : ∃ l, kind l = 2 := ⟨l, h⟩
      have hl : l = hex.choose := htop1 _ _ h hex.choose_spec
      have := htz (lam hex.choose) (by simp [tp, hex])
      rw [hl]; exact this

omit [FiniteDimensional ℝ E] in
/-- A facet model of `P` along a prism restricts to the staircase cells. -/
theorem PrismFacetModel.stair {P : Set E} {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
    {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (hab : ∀ x ∈ modelSimplex k, a x ≤ b x)
    (hCP : φ '' prism a b ⊆ P) (hM : PrismFacetModel P φ a b) (j : Fin (k + 1)) :
    PrismFacetModel P φ (stairU a b (j + 1)) (stairU a b j) := by
  classical
  obtain ⟨W, ι, hι, lam, kind, hW, hCW, hPW, hkept, htan, htop, htop1, w, hw⟩ := hM
  have hσ : prism (stairU a b (j + 1)) (stairU a b j) ⊆ prism a b :=
    (stairCell_subset hab j).trans (stairPrism_subset hab j)
  set flat : Prop := ∀ i : Fin (k + 1), (i : ℕ) < j → ¬ a (simplexVertex i) < b (simplexVertex i)
  have hflat : flat → ∀ x : Fin (k + 1) → ℝ, ∑ i, x i = 1 → stairU a b j x = b x :=
    fun hf x hx => by
    have := stairU_sub_right (a := a) (b := b) j hx
    have h0 : ∑ i : Fin (k + 1), (if (i : ℕ) < j then b (simplexVertex i) -
        a (simplexVertex i) else 0) * x i = 0 := Finset.sum_eq_zero fun i _ => by
      split_ifs with h
      · have := le_antisymm (not_lt.1 (hf i h)) (hab _ (simplexVertex_mem i)); simp [this]
      · simp
    linarith
  let kind' : ι → Fin 3 := fun l => if kind l = 2 ∧ ¬ flat then 0 else kind l
  have hk' : ∀ l, kind' l ≠ 0 → kind' l = kind l := fun l h => by
    simp only [kind'] at h ⊢; split_ifs at h ⊢ with hh
    · exact absurd rfl h
    · rfl
  refine ⟨W, ι, hι, lam, kind', hW, (image_mono hσ).trans hCW, hPW, ?_, ?_, ?_, ?_, w, ?_⟩
  · intro l hl p hp h0
    by_cases hh : kind l = 2 ∧ ¬ flat
    · obtain ⟨hl2, hnf⟩ := hh
      obtain ⟨hμ, hft⟩ := htop l hl2
      rw [show p = (p.1, p.2) from rfl, top_facet_eq (lam l) hft hp.1.2] at h0
      have ht : p.2 = b p.1 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h hμ.ne
        · linarith
      simp only [flat, not_forall, not_not] at hnf
      obtain ⟨i, hij, hi⟩ := hnf
      have hU : stairU a b j p.1 = b p.1 :=
        le_antisymm (stairU_le hab j hp.1) (ht ▸ hp.2.2)
      have := stairU_sub_right (a := a) (b := b) j hp.1.2
      rw [hU, sub_self] at this
      have hnn : ∀ i' ∈ (Finset.univ : Finset (Fin (k + 1))), 0 ≤ (if (i' : ℕ) < j then
          b (simplexVertex i') - a (simplexVertex i') else 0) * p.1 i' := fun i' _ =>
        mul_nonneg (by split_ifs; exacts [vertex_le hab i', le_rfl]) (hp.1.1 i')
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 this.symm i (Finset.mem_univ _)
      rw [ite_eq_left hij] at hzero
      exact ⟨hp, Or.inr ⟨i, (mul_eq_zero.1 hzero).resolve_left (sub_pos.2 hi).ne'⟩⟩
    · have hl0 : kind l = 0 := by simpa [kind', hh] using hl
      rw [← stair_inter_eq hab j]
      exact ⟨hp, Or.inr (hkept l hl0 p (hσ hp) h0)⟩
  · intro l hl
    exact htan l (by rw [← hk' l (by rw [hl]; decide)]; exact hl)
  · intro l hl
    have hl2 : kind l = 2 := by rw [← hk' l (by rw [hl]; decide)]; exact hl
    have hf : flat := by
      by_contra hnf
      simp only [kind', hl2, hnf, not_false_eq_true, and_self, ite_true] at hl
      exact absurd hl (by decide)
    refine ⟨(htop l hl2).1, fun x hx => ?_⟩
    rw [hflat hf x hx.2]
    exact (htop l hl2).2 x hx
  · intro l l' hl hl'
    exact htop1 l l' (by rw [← hk' l (by rw [hl]; decide)]; exact hl)
      (by rw [← hk' l' (by rw [hl']; decide)]; exact hl')
  · intro l hl hzero
    have hl1 : kind l = 1 := by rw [← hk' l (by rw [hl]; decide)]; exact hl
    refine hw l hl1 fun p hp => ?_
    let h : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := (lam l).toAffineMap.comp
      (φ.comp (LinearMap.inl ℝ (Fin (k + 1) → ℝ) ℝ).toAffineMap)
    have hh : ∀ x t, lam l (φ (x, t)) = h x := fun x t => by
      rw [affine_comp_vert, htan l hl1, mul_zero, add_zero]; rfl
    have hnn : ∀ x ∈ modelSimplex k, 0 ≤ h x := fun x hx => by
      rw [← hh x (a x)]
      have hm : φ (x, a x) ∈ φ '' prism a b := ⟨_, ⟨hx, le_rfl, hab x hx⟩, rfl⟩
      exact (hPW _ (hCW hm)).1 (hCP hm) l
    set c₀ : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
    have hc₀ : c₀ ∈ modelSimplex k := ⟨fun _ => by positivity, by simp [c₀]; field_simp⟩
    have hmem : (c₀, stairU a b j c₀) ∈ prism (stairU a b (j + 1)) (stairU a b j) :=
      ⟨hc₀, stairU_succ_le hab j hc₀, le_rfl⟩
    have h0 : h c₀ = 0 := by rw [← hh c₀ (stairU a b j c₀)]; exact hzero _ hmem
    rw [show p = (p.1, p.2) from rfl, hh]
    exact affine_eq_zero_of_interior hnn hc₀ (fun _ => by positivity) h0 hp.1.2

/-- **C2 under a local facet model**, for any prism collapse (staircase refinement). -/
theorem expansionInv_of_model (hA : AbsorbModelCornerStmt) {P X Y V : Set E}
    (hP : IsCompactPolyhedron P) (hY : IsCompactPolyhedron Y) (hV : IsCompactPolyhedron V)
    (hVY : V ⊆ Y) {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
    {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (hc : IsPrismCollapse X Y k φ a b) (hXP : X ⊆ P)
    (hM : PrismFacetModel P φ a b) : ExpansionInv P X Y V := by
  have hab := hc.1.1
  have hCP : φ '' prism a b ⊆ P := fun y hy => hXP (by rw [hc.2.2.2.1]; exact Or.inr hy)
  refine expansionInv_of_staircase hP hY hV hVY hc hXP fun j hj X' Y' hc' hX'X hYY' => ?_
  exact expansionInv_of_degenerate_model hA hP hV (hVY.trans hYY') hc'
    (stair_admissible hab j hj).2 (hX'X.trans hXP) (hM.stair hab hCP j)

/-- **C2 (`ExpansionInvStmt`) from the corner absorption model.** -/
theorem expansionInvStmt_of_absorb (hA : AbsorbModelCornerStmt) : ExpansionInvStmt E := by
  intro P X Y V hP hY hV hVY h
  obtain ⟨k, φ, a, b, hc, hXP, hfr | hM⟩ := h
  · exact expansionInv_of_keptIn hA hP.1 hY hV hVY ⟨k, φ, a, b, hc, hXP, hfr⟩
  · exact expansionInv_of_model hA hP.1 hY hV hVY hc hXP hM

end Kept

section C3

/-- **C3 from C2**, for any class of elementary collapses inside `P` that satisfies expansion
invariance: if `P ↘ V` by such collapses, then `(P, V) ≅ (N_ε(V), V)` for every neighbourhood
function of `V` and all small `ε`. -/
theorem collapseNbhd_of_expansionInv {P V : Set E} (hP : IsCompactPolyhedron P)
    {R : Set E → Set E → Prop} (hRsub : ∀ X Y, R X Y → Y ⊆ X)
    (hRpoly : ∀ X Y, R X Y → IsCompactPolyhedron Y)
    (hRinv : ∀ X Y, R X Y → V ⊆ Y → ExpansionInv P X Y V) (hV : IsCompactPolyhedron V)
    (hch : Relation.ReflTransGen R P V) (ψ : E → ℝ) (hψ : IsNbhdFn P V ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv P {x ∈ P | ψ x ≤ ε},
      ∀ x, (Φ.toHomeomorph x : E) ∈ V ↔ (x : E) ∈ V := by
  classical
  have hsubV : ∀ Z, Relation.ReflTransGen R Z V → V ⊆ Z := fun Z hZ => by
    induction hZ using Relation.ReflTransGen.head_induction_on with
    | refl => exact subset_rfl
    | head h _ ih => exact ih.trans (hRsub _ _ h)
  -- along the chain: `(N(Z), V) ≅ (N(V), V)` for every intermediate `Z`
  have key : ∀ Z, Relation.ReflTransGen R Z V → Z ⊆ P → IsCompactPolyhedron Z →
      ∀ χ, IsNbhdFn P Z χ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | χ x ≤ ε}
        {x ∈ P | ψ x ≤ ε}, ∀ x, (Φ.toHomeomorph x : E) ∈ V ↔ (x : E) ∈ V := by
    intro Z hZ
    induction hZ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hVP _ χ hχ
      have hVP' : V ⊆ P := hVP
      exact eventually_exists_sublevel_plEquiv_rel hP hχ.1 hψ.1 hχ.2.1 hψ.2.1
        (fun x hx => by rw [hχ.2.2 x hx, hψ.2.2 x hx]) (V := fun _ : Unit => V)
        (fun _ => hV) (fun _ => hVP') |>.mono fun ε ⟨Φ, hΦ⟩ => ⟨Φ, hΦ ()⟩
    | head hZZ' hZ'V ih =>
      rename_i Z Z'
      intro hZP hZpoly χ hχ
      have hZ'Z := hRsub _ _ hZZ'
      have hZ'poly := hRpoly _ _ hZZ'
      obtain ⟨χ', hχ'⟩ := exists_isNbhdFn hP hZ'poly (hZ'Z.trans hZP)
      have hVZ' : V ⊆ Z' := hsubV Z' hZ'V
      filter_upwards [hRinv _ _ hZZ' hVZ' χ χ' hχ hχ',
        ih (hZ'Z.trans hZP) hZ'poly χ' hχ'] with ε ⟨Φ₁, h₁⟩ ⟨Φ₂, h₂⟩
      refine ⟨Φ₁.trans Φ₂, fun x => ?_⟩
      show (Φ₂.toHomeomorph (Φ₁.toHomeomorph x) : E) ∈ V ↔ _
      rw [h₂, h₁]
  have h0 : IsNbhdFn P P (fun _ => 0) :=
    ⟨isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ)) P, fun _ _ => le_rfl,
      fun x hx => ⟨fun _ => hx, fun _ => rfl⟩⟩
  filter_upwards [key P hch subset_rfl hP _ h0, self_mem_nhdsWithin] with ε ⟨Φ, hΦ⟩ hε
  have hPeq : {x ∈ P | (fun _ : E => (0 : ℝ)) x ≤ ε} = P := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hε⟩⟩
  refine ⟨Φ.cast hPeq rfl, fun x => ?_⟩
  have hcast : ∀ (X' : Set E) (hX : {x ∈ P | (fun _ : E => (0 : ℝ)) x ≤ ε} = X') (x : X'),
      ((Φ.cast hX rfl).toHomeomorph x : E) = Φ.toHomeomorph ⟨x, hX ▸ x.2⟩ := by
    rintro X' rfl x
    rfl
  rw [hcast P hPeq x, hΦ]

/-- **C3 follows from C2** (as statements). -/
theorem collapseNbhdStmt_of_expansionInvStmt (h : ExpansionInvStmt E) : CollapseNbhdStmt E := by
  intro P V hP hV hch ψ hψ
  refine collapseNbhd_of_expansionInv hP.1 (R := fun X Y => PrismCollapseIn P X Y ∧
    IsCompactPolyhedron Y) (fun X Y hXY => ?_) (fun X Y hXY => hXY.2)
    (fun X Y hXY hVY => h P X Y V hP hXY.2 hV hVY hXY.1) hV hch ψ hψ
  obtain ⟨k, φ, a, b, ⟨-, -, -, rfl, -⟩, -⟩ := hXY.1
  exact subset_union_left

/-- **C3 for collapses by prisms meeting `∂P` only in their kept part**, from the corner
absorption model: if `P ↘ V` by such collapses, then `(P, V) ≅ (N_ε(V), V)`. -/
theorem collapseNbhd_of_keptIn (hA : AbsorbModelCornerStmt) {P V : Set E}
    (hP : IsCompactPolyhedron P) (hV : IsCompactPolyhedron V)
    (hch : Relation.ReflTransGen (fun X Y => PrismCollapseKeptIn P X Y ∧ IsCompactPolyhedron Y)
      P V) (ψ : E → ℝ) (hψ : IsNbhdFn P V ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv P {x ∈ P | ψ x ≤ ε},
      ∀ x, (Φ.toHomeomorph x : E) ∈ V ↔ (x : E) ∈ V := by
  refine collapseNbhd_of_expansionInv hP (fun X Y hXY => ?_) (fun X Y hXY => hXY.2)
    (fun X Y hXY hVY => expansionInv_of_keptIn hA hP hXY.2 hV hVY hXY.1) hV hch ψ hψ
  obtain ⟨k, φ, a, b, ⟨-, -, -, rfl, -⟩, -⟩ := hXY.1
  exact subset_union_left

/-- **C3 (`CollapseNbhdStmt`) from the corner absorption model.** -/
theorem collapseNbhdStmt_of_absorb (hA : AbsorbModelCornerStmt) : CollapseNbhdStmt E :=
  collapseNbhdStmt_of_expansionInvStmt (expansionInvStmt_of_absorb hA)

/-- **C3 for chains of `PrismCollapseIn` steps in any compact polyhedron `P`** (no manifold
hypothesis), unconditionally. This is the form for the convex column `Q ×ˢ Icc lo top`
(`CollapsesNbhdColumnStmt` with the annotated chain); the conclusion is `Φ.MapsPair V V`
unfolded. -/
theorem collapseNbhd_of_chain {P V : Set E} (hP : IsCompactPolyhedron P)
    (hV : IsCompactPolyhedron V)
    (hch : Relation.ReflTransGen (fun X Y => PrismCollapseIn P X Y ∧ IsCompactPolyhedron Y) P V)
    (ψ : E → ℝ) (hψ : IsNbhdFn P V ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv P {x ∈ P | ψ x ≤ ε},
      ∀ x, (Φ.toHomeomorph x : E) ∈ V ↔ (x : E) ∈ V := by
  refine collapseNbhd_of_expansionInv hP (fun X Y hXY => ?_) (fun X Y hXY => hXY.2)
    (fun X Y hXY hVY => ?_) hV hch ψ hψ
  · obtain ⟨k, φ, a, b, ⟨-, -, -, rfl, -⟩, -⟩ := hXY.1
    exact subset_union_left
  · obtain ⟨k, φ, a, b, hc, hXP, hfr | hM⟩ := hXY.1
    · exact expansionInv_of_keptIn absorbModelCornerStmt hP hXY.2 hV hVY
        ⟨k, φ, a, b, hc, hXP, hfr⟩
    · exact expansionInv_of_model absorbModelCornerStmt hP hXY.2 hV hVY hc hXP hM

/-- `collapseNbhd_of_chain` in the `PLEquiv.MapsPair` form (the C3 input). -/
theorem collapseNbhd_of_chain_mapsPair {P V : Set E} (hP : IsCompactPolyhedron P)
    (hV : IsCompactPolyhedron V)
    (hch : Relation.ReflTransGen (fun X Y => PrismCollapseIn P X Y ∧ IsCompactPolyhedron Y) P V)
    (ψ : E → ℝ) (hψ : IsNbhdFn P V ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv P {x ∈ P | ψ x ≤ ε}, Φ.MapsPair V V :=
  (collapseNbhd_of_chain hP hV hch ψ hψ).mono fun _ ⟨Φ, hΦ⟩ => ⟨Φ, hΦ⟩

/-- **C2, unconditionally** (`absorbModelCornerStmt`). -/
theorem expansionInvStmt : ExpansionInvStmt E :=
  expansionInvStmt_of_absorb absorbModelCornerStmt

/-- **C3, unconditionally** (`absorbModelCornerStmt`). -/
theorem collapseNbhdStmt : CollapseNbhdStmt E :=
  collapseNbhdStmt_of_absorb absorbModelCornerStmt

end C3

end TopComb
