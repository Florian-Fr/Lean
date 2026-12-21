module

public import TopComb.Unknot.ConeSetCollapse
public import TopComb.Unknot.VerticalCollapse
public import TopComb.Polytope.FineTriangulation
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# The radial collapse of a star-shaped polyhedron with a generic centre

`TopComb.starCollapse : TopComb.StarCollapseStmt`: let `T` be a finite geometric simplicial
complex in `ℝ^M` and `a` a point off the affine span of every simplex of `T`. Then the star-shaped
polyhedron `{a} ∪ coneSet a |T|` collapses onto `a`. The cone need not be injective (segments from
`a` to `|T|` may overlap), so `collapses_coneSet` does not apply.

**Proof** (the direction-simplex collapse of the proof of Lemma 2 of the
single-ball proof of Step B). Translate `a` to `0`. On
the cone over a simplex `sᵢ` the radial distance is `1 / ℓᵢ`, where `ℓᵢ` is a linear functional
equal to `1` on `sᵢ` (it exists since `0 ∉ aff sᵢ`). Take directions on the boundary of the unit
cube (sup norm), and triangulate the union of the direction patches `cone(sᵢ) ∩ facet` so that every
simplex `δ` lies in each patch and in each half-space `ℓᵢ ≤ ℓⱼ` that its open simplex meets
(`exists_triangulation_cells`). On `δ` one admissible `ℓ = ℓ_{top δ}` is smallest on all of `δ`
(`exists_dominating`): it gives the farthest sheet. The cell over `δ` is the simplex
`conv (0, lift δ)`, the lift being the central projection of `δ` to `ℓ = 1`; it equals the radial
cell `{t p | p ∈ δ, t ≥ 0, t ℓ(p) ≤ 1}` (`convexHull_insert_zero_image_lift`). The cells are
removed in order of decreasing dimension of `δ`, each across its outer facet onto its sides through
`0` (`isCollapseCell_cone`, `collapses_iUnion_cells`):
* the sides of the cell over `δ` lie in the cells over the facets of `δ`, since on a face of `δ`
  the farthest sheet there is at least as far as `ℓ_{top δ}`;
* a free point of the cell over `δ` lies over the open simplex of `δ`, hence in no other cell of
  dimension `≤ dim δ`;
* the cells cover the star, since over a direction in the open simplex of `δ` every sheet through
  it is at most as far as the farthest one.

## Main definitions and results

* `TopComb.StarCollapse.radCell ℓ f`: the radial cell over `conv f` below `ℓ = 1`.
* `TopComb.StarCollapse.convexHull_insert_zero_image_lift`: it is the simplex `conv (0, lift f)`.
* `TopComb.StarCollapse.isCollapseCell_lift`: that simplex collapses onto its sides through `0`.
* `TopComb.StarCollapse.collapses_insert_coneSet_zero`: the collapse for the apex `0` and a finite
  family of simplices whose affine spans miss `0`.
* `TopComb.StarCollapseStmt`, `TopComb.starCollapse`.
-/

noncomputable section

open Set Finset Module

namespace TopComb

namespace StarCollapse

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **radial cell** over `conv f` below the level `ℓ = 1`: the points `t • p` with `p ∈ conv f`,
`t ≥ 0` and `t ℓ(p) ≤ 1`. -/
def radCell (ℓ : E →L[ℝ] ℝ) (f : Finset E) : Set E :=
  {z | ∃ p ∈ convexHull ℝ (f : Set E), ∃ t : ℝ, 0 ≤ t ∧ t * ℓ p ≤ 1 ∧ z = t • p}

/-- The **lift** of a point to the level `ℓ = 1` (central projection from `0`). -/
def lift (ℓ : E →L[ℝ] ℝ) (v : E) : E := (ℓ v)⁻¹ • v

theorem lift_apply (ℓ : E →L[ℝ] ℝ) (v : E) : lift ℓ v = (ℓ v)⁻¹ • v := rfl

/-- A linear functional positive at the vertices is positive on the hull. -/
theorem pos_of_mem_convexHull {ℓ : E →L[ℝ] ℝ} {f : Finset E} (hf : ∀ v ∈ f, 0 < ℓ v) {p : E}
    (hp : p ∈ convexHull ℝ (f : Set E)) : 0 < ℓ p := by
  have h : convexHull ℝ (f : Set E) ⊆ (ℓ : E →ₗ[ℝ] ℝ) ⁻¹' Ioi 0 :=
    convexHull_min (fun v hv => hf v hv) ((convex_Ioi (0 : ℝ)).linear_preimage _)
  exact h hp

/-- **The radial cell is a simplex**: `conv (0, lift f) = radCell ℓ f` when `ℓ > 0` on `f`. -/
theorem convexHull_insert_zero_image_lift [DecidableEq E] {ℓ : E →L[ℝ] ℝ} {f : Finset E}
    (hne : f.Nonempty) (hf : ∀ v ∈ f, 0 < ℓ v) :
    convexHull ℝ ((insert 0 (f.image (lift ℓ)) : Finset E) : Set E) = radCell ℓ f := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro z hz
      rw [Finset.coe_insert, mem_insert_iff] at hz
      rcases hz with rfl | hz
      · obtain ⟨v, hv⟩ := hne
        exact ⟨v, subset_convexHull ℝ _ hv, 0, le_rfl, by simp, by simp⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        refine ⟨v, subset_convexHull ℝ _ hv, (ℓ v)⁻¹, inv_nonneg.2 (hf v hv).le, ?_, rfl⟩
        rw [inv_mul_cancel₀ (hf v hv).ne']
    · rintro _ ⟨p₁, hp₁, t₁, ht₁, hl₁, rfl⟩ _ ⟨p₂, hp₂, t₂, ht₂, hl₂, rfl⟩ a b ha hb hab
      have hS : 0 ≤ a * t₁ + b * t₂ := by positivity
      rcases hS.lt_or_eq with hS | hS
      · have hw₁ : 0 ≤ a * t₁ / (a * t₁ + b * t₂) := by positivity
        have hw₂ : 0 ≤ b * t₂ / (a * t₁ + b * t₂) := by positivity
        have hw : a * t₁ / (a * t₁ + b * t₂) + b * t₂ / (a * t₁ + b * t₂) = 1 := by
          field_simp
        refine ⟨(a * t₁ / (a * t₁ + b * t₂)) • p₁ + (b * t₂ / (a * t₁ + b * t₂)) • p₂,
          (convex_convexHull ℝ _) hp₁ hp₂ hw₁ hw₂ hw, a * t₁ + b * t₂, hS.le, ?_, ?_⟩
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have : (a * t₁ + b * t₂) * (a * t₁ / (a * t₁ + b * t₂) * ℓ p₁ +
              b * t₂ / (a * t₁ + b * t₂) * ℓ p₂) = a * (t₁ * ℓ p₁) + b * (t₂ * ℓ p₂) := by
            field_simp
          rw [this]
          nlinarith
        · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ hS.ne',
            mul_div_cancel₀ _ hS.ne']
      · have h₁ : a * t₁ = 0 := by nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
        have h₂ : b * t₂ = 0 := by nlinarith [mul_nonneg ha ht₁, mul_nonneg hb ht₂]
        refine ⟨p₁, hp₁, 0, le_rfl, by simp, ?_⟩
        rw [smul_smul, smul_smul, h₁, h₂]
        simp
  · rintro _ ⟨p, hp, t, ht, htl, rfl⟩
    -- the lift of a point of `conv f` lies in the hull of the lifts
    have hlift : ∀ q ∈ convexHull ℝ (f : Set E),
        (ℓ q)⁻¹ • q ∈ convexHull ℝ ((f.image (lift ℓ) : Finset E) : Set E) := by
      intro q hq
      have hB : convexHull ℝ (f : Set E) ⊆
          {q | 0 < ℓ q ∧ (ℓ q)⁻¹ • q ∈ convexHull ℝ ((f.image (lift ℓ) : Finset E) : Set E)} := by
        refine convexHull_min (fun v hv => ⟨hf v hv, subset_convexHull ℝ _ ?_⟩) ?_
        · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)
        · rintro q₁ ⟨hq₁, hl₁⟩ q₂ ⟨hq₂, hl₂⟩ a b ha hb hab
          have hpos : 0 < ℓ (a • q₁ + b • q₂) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            rcases ha.lt_or_eq with ha' | rfl
            · nlinarith [mul_pos ha' hq₁, mul_nonneg hb hq₂.le]
            · simp only [zero_add] at hab
              subst hab
              simpa using hq₂
          refine ⟨hpos, ?_⟩
          set L := ℓ (a • q₁ + b • q₂)
          have hc₁ : 0 ≤ a * ℓ q₁ / L := by positivity
          have hc₂ : 0 ≤ b * ℓ q₂ / L := by positivity
          have hc : a * ℓ q₁ / L + b * ℓ q₂ / L = 1 := by
            rw [← add_div, div_eq_one_iff_eq hpos.ne']
            simp only [L, map_add, map_smul, smul_eq_mul]
          have := (convex_convexHull ℝ _) hl₁ hl₂ hc₁ hc₂ hc
          convert this using 1
          rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          congr 2
          · field_simp
          · field_simp
      exact (hB hq).2
    have hpos := pos_of_mem_convexHull hf hp
    have hmem : t • p = (t * ℓ p) • ((ℓ p)⁻¹ • p) + (1 - t * ℓ p) • (0 : E) := by
      rw [smul_zero, add_zero, smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    rw [hmem]
    refine (convex_convexHull ℝ _) ?_ (subset_convexHull ℝ _ ?_) (by positivity)
      (by linarith) (by ring)
    · refine convexHull_mono ?_ (hlift p hp)
      rw [Finset.coe_insert]
      exact subset_insert _ _
    · rw [Finset.coe_insert]
      exact mem_insert _ _

/-- Points on an affine hyperplane `φ = 1` that are affinely independent stay independent after
scaling them by nonzero numbers and adding `0`. -/
theorem affineIndependent_cons_zero {m : ℕ} {p : Fin (m + 1) → E} (hp : AffineIndependent ℝ p)
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ i, φ (p i) = 1) {c : Fin (m + 1) → ℝ} (hc : ∀ i, c i ≠ 0) :
    AffineIndependent ℝ (Fin.cons (0 : E) (fun i => c i • p i) : Fin (m + 2) → E) := by
  rw [affineIndependent_iff_of_fintype] at hp ⊢
  intro w hw hws
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_succ] at hws
  simp only [Fin.cons_zero, smul_zero, zero_add, Fin.cons_succ, smul_smul] at hws
  have h1 : ∑ i : Fin (m + 1), w i.succ * c i = 0 := by
    have := congrArg φ hws
    simpa [map_sum, hφ] using this
  have h2 : ∀ i : Fin (m + 1), w i.succ * c i = 0 := by
    refine hp (fun i => w i.succ * c i) h1 ?_
    rw [Finset.weightedVSub_eq_linear_combination _ h1]
    exact hws
  have h3 : ∀ i : Fin (m + 1), w i.succ = 0 := fun i => (mul_eq_zero.1 (h2 i)).resolve_right (hc i)
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at hw
    simp only [h3, Finset.sum_const_zero, add_zero] at hw
    exact hw
  | succ i => exact h3 i

/-- **The simplex `conv (0, lift S)` collapses from its outer facet onto its sides through `0`**,
for an affinely independent `S` on a hyperplane `φ = 1` with `ℓ > 0` on `S`. -/
theorem isCollapseCell_lift [FiniteDimensional ℝ E] [DecidableEq E] {S : Finset E}
    (hS : AffineIndependent ℝ ((↑) : S → E)) (hne : S.Nonempty) (φ : E →ₗ[ℝ] ℝ)
    (hφ : ∀ v ∈ S, φ v = 1) {ℓ : E →L[ℝ] ℝ} (hℓ : ∀ v ∈ S, 0 < ℓ v) :
    IsCollapseCell (convexHull ℝ ((insert 0 (S.image (lift ℓ)) : Finset E) : Set E))
      (coneKept 0 (S.image (lift ℓ))) := by
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by have := hne.card_pos; omega⟩
  have hp := affineIndependent_enum hm hS
  have hpS : ∀ i, enum hm i ∈ S := enum_mem hm
  have hfam := affineIndependent_cons_zero hp φ (fun i => hφ _ (hpS i))
    (c := fun i => (ℓ (enum hm i))⁻¹) fun i => inv_ne_zero (hℓ _ (hpS i)).ne'
  have hrange : range (Fin.cons (0 : E) (fun i => (ℓ (enum hm i))⁻¹ • enum hm i) :
      Fin (m + 2) → E) = ((insert 0 (S.image (lift ℓ)) : Finset E) : Set E) := by
    rw [Fin.range_cons, Finset.coe_insert, Finset.coe_image, ← range_enum hm, ← range_comp]
    rfl
  have hind := hfam.range
  rw [hrange] at hind
  have h0 : (0 : E) ∉ S.image (lift ℓ) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro v hv h
    have := congrArg φ h
    rw [lift_apply, map_smul, hφ v hv, smul_eq_mul, mul_one, map_zero] at this
    exact inv_ne_zero (hℓ v hv).ne' this
  have hind' : AffineIndepOn ℝ id (((insert 0 (S.image (lift ℓ)) : Finset E) : Set E)) := hind
  have hT : ∀ T : Finset E, (T : Set E) = ((insert 0 (S.image (lift ℓ)) : Finset E) : Set E) →
      AffineIndependent ℝ ((↑) : T → E) := by
    intro T hT
    rw [Finset.coe_inj] at hT
    subst hT
    exact hind'
  rw [Finset.coe_insert]
  exact isCollapseCell_cone h0 (hne.image _) (hT _ (by ext; simp))

/-- A linear functional equal to `1` on a finite set whose affine span misses `0`. -/
theorem exists_ell [FiniteDimensional ℝ E] {s : Finset E} (hne : s.Nonempty)
    (h0 : (0 : E) ∉ affineSpan ℝ (s : Set E)) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ x ∈ convexHull ℝ (s : Set E), ℓ x = 1 := by
  obtain ⟨v₀, hv₀⟩ := hne
  set A := affineSpan ℝ (s : Set E)
  have hv₀A : v₀ ∈ A := subset_affineSpan ℝ _ hv₀
  have hnot : v₀ ∉ A.direction := by
    intro h
    apply h0
    refine (AffineSubspace.vsub_right_mem_direction_iff_mem hv₀A 0).1 ?_
    rw [vsub_eq_sub, zero_sub]
    exact A.direction.neg_mem h
  obtain ⟨f, hfv, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  refine ⟨LinearMap.toContinuousLinearMap ((f v₀)⁻¹ • f), fun x hx => ?_⟩
  have hxA : x ∈ A := convexHull_subset_affineSpan _ hx
  have hd : x -ᵥ v₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hv₀A
  have hfx : f (x - v₀) = 0 := hker hd
  rw [map_sub, sub_eq_zero] at hfx
  simp [hfx, hfv]

section Kept

open scoped Classical

/-- Membership in the kept part `coneKept x S`, without `Finset.erase`. -/
theorem exists_of_mem_coneKept {x z : E} {S : Finset E} (hz : z ∈ coneKept x S) :
    ∃ v ∈ S, z ∈ convexHull ℝ (insert x {y | y ∈ S ∧ y ≠ v}) := by
  obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
  refine ⟨v, hv, convexHull_mono (insert_subset_insert fun y hy => ?_) hzv⟩
  obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
  exact ⟨hy2, hy1⟩

/-- A point of the hull of `x` and some points of `S` other than `v ∈ S` is kept. -/
theorem mem_coneKept_of {x z v : E} {S : Finset E} (hv : v ∈ S) {T : Set E}
    (hT : ∀ y ∈ T, y ∈ S ∧ y ≠ v) (hz : z ∈ convexHull ℝ (insert x T)) : z ∈ coneKept x S := by
  refine mem_iUnion₂.2 ⟨v, hv, convexHull_mono (insert_subset_insert fun y hy => ?_) hz⟩
  exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(hT y hy).2, (hT y hy).1⟩)

end Kept

end Radial

/-! ### The facets of the unit cube (sup norm) -/

section Facet

variable {M : ℕ}

/-- The sign `±1` of a boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- The facet `{sg b • y j = 1}` of the unit cube `{‖y‖ ≤ 1}` (sup norm). -/
def facet (j : Fin M) (b : Bool) : Set (Fin M → ℝ) :=
  {y | (∀ i, |y i| ≤ sg b * y j) ∧ sg b * y j = 1}

theorem isConvexPolyhedron_facet (j : Fin M) (b : Bool) :
    TauCeti.IsConvexPolyhedron (facet j b) := by
  let pr : Fin M → ((Fin M → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj i
  let one : (Fin M → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ _ 1
  let g : (Fin M × Bool) ⊕ Bool → ((Fin M → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun q => (sg q.2 • pr q.1 - sg b • pr j).toContinuousAffineMap)
      fun e => cond e ((sg b • pr j).toContinuousAffineMap - one)
        (one - (sg b • pr j).toContinuousAffineMap)
  have hg1 : ∀ i e y, g (.inl (i, e)) y = sg e * y i - sg b * y j := fun i e y => by
    simp [g, pr]
  have hg2 : ∀ y, g (.inr true) y = sg b * y j - 1 := fun y => by simp [g, pr, one]
  have hg3 : ∀ y, g (.inr false) y = 1 - sg b * y j := fun y => by simp [g, pr, one]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext y
  simp only [facet, mem_ofPred_eq, Sum.forall, Prod.forall, Bool.forall_bool, hg1, hg2, hg3,
    sub_nonpos]
  have hsg : sg true = 1 ∧ sg false = -1 := by simp [sg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨?_, ?_⟩, h2.ge, h2.le⟩
    · rw [hsg.2]; linarith [neg_abs_le (y i), h1 i]
    · rw [hsg.1]; linarith [le_abs_self (y i), h1 i]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, le_antisymm h3 h2⟩
    have := h1 i
    rw [hsg.1, hsg.2] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]

theorem norm_eq_one_of_mem_facet {j : Fin M} {b : Bool} {y : Fin M → ℝ} (hy : y ∈ facet j b) :
    ‖y‖ = 1 := by
  have h1 : ∀ i, |y i| ≤ 1 := fun i => hy.2 ▸ hy.1 i
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact h1 i
  · have hj : |y j| = 1 := by
      have := congrArg abs hy.2
      rwa [abs_mul, abs_sg, one_mul, abs_one] at this
    have := norm_le_pi_norm y j
    rwa [Real.norm_eq_abs, hj] at this

theorem exists_mem_facet {y : Fin M → ℝ} (hy : ‖y‖ = 1) : ∃ j b, y ∈ facet j b := by
  have hM : Nonempty (Fin M) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : y = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at hy
    exact zero_ne_one hy
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) Finset.univ_nonempty
  have hnorm : ‖y‖ = |y j| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hj i (Finset.mem_univ i)
    · have := norm_le_pi_norm y j
      rwa [Real.norm_eq_abs] at this
  have hsgj : sg (decide (0 ≤ y j)) * y j = |y j| := by
    by_cases h : 0 ≤ y j
    · simp [sg, h, abs_of_nonneg h]
    · simp [sg, h, abs_of_neg (not_le.1 h)]
  refine ⟨j, decide (0 ≤ y j), fun i => ?_, ?_⟩
  · rw [hsgj]
    exact hj i (Finset.mem_univ i)
  · rw [hsgj, ← hnorm, hy]

/-- Two points of norm `1` on the same open ray from `0` are equal. -/
theorem eq_of_smul_eq_smul {p q : Fin M → ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (h : c • p = c' • q) : p = q := by
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, hp, hq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc,
    abs_of_pos hc'] at hn
  have hcc : c = c' := by simpa using hn
  subst hcc
  exact smul_right_injective _ hc.ne' h

/-- The linear functional `y ↦ sg b * y j`, equal to `1` on the facet. -/
def facetFn (j : Fin M) (b : Bool) : (Fin M → ℝ) →ₗ[ℝ] ℝ := sg b • LinearMap.proj j

theorem facetFn_apply (j : Fin M) (b : Bool) (y : Fin M → ℝ) : facetFn j b y = sg b * y j := rfl

end Facet

/-! ### The collapse for the apex `0` -/

section Core

variable {M : ℕ}

/-- **The radial collapse with apex `0`.** Let `sᵢ` be finitely many nonempty finite sets in
`ℝ^M` whose affine spans miss `0`. Then `{0} ∪ coneSet 0 (⋃ᵢ conv sᵢ)` collapses onto `0`. -/
theorem collapses_insert_coneSet_zero {ι : Type*} [Finite ι] (s : ι → Finset (Fin M → ℝ))
    (hne : ∀ i, (s i).Nonempty)
    (h0 : ∀ i, (0 : Fin M → ℝ) ∉ affineSpan ℝ (s i : Set (Fin M → ℝ))) :
    Collapses (insert 0 (coneSet 0 (⋃ i, convexHull ℝ (s i : Set (Fin M → ℝ))))) {0} := by
  classical
  have := Fintype.ofFinite ι
  choose ℓ hℓ using fun i => exists_ell (hne i) (h0 i)
  have hX0 : ∀ i, ∀ x ∈ convexHull ℝ (s i : Set (Fin M → ℝ)), x ≠ 0 := fun i x hx h => by
    have := hℓ i x hx
    rw [h, map_zero] at this
    exact zero_ne_one this
  -- a bound `R` for the reciprocal norms on the base
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧
      ∀ i, ∀ x ∈ convexHull ℝ (s i : Set (Fin M → ℝ)), ‖x‖⁻¹ ≤ R := by
    set X := ⋃ i, convexHull ℝ (s i : Set (Fin M → ℝ))
    have hXc : IsCompact X :=
      isCompact_iUnion fun i => (s i).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    rcases X.eq_empty_or_nonempty with he | hXne
    · refine ⟨1, one_pos, fun i x hx => ?_⟩
      have : x ∈ X := mem_iUnion.2 ⟨i, hx⟩
      rw [he] at this
      exact absurd this (notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := hXc.exists_isMinOn hXne continuous_norm.continuousOn
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hx₀
      have hpos : 0 < ‖x₀‖ := norm_pos_iff.2 (hX0 i₀ x₀ hi₀)
      refine ⟨‖x₀‖⁻¹, inv_pos.2 hpos, fun i x hx => ?_⟩
      exact inv_anti₀ hpos (hmin (mem_iUnion.2 ⟨i, hx⟩))
  -- the direction patches `cone(sᵢ) ∩ facet`, cut off at the radius `R`
  let Cd : ι × Fin M × Bool → Set (Fin M → ℝ) := fun q =>
    radCell (R⁻¹ • ℓ q.1) (s q.1) ∩ facet q.2.1 q.2.2
  have hCd : ∀ q, IsConvexCell (Cd q) := by
    intro q
    have hpos : ∀ v ∈ s q.1, 0 < (R⁻¹ • ℓ q.1) v := fun v hv => by
      rw [_root_.smul_apply, hℓ q.1 v (subset_convexHull ℝ _ hv), smul_eq_mul,
        mul_one]
      exact inv_pos.2 hR0
    show IsConvexCell (radCell (R⁻¹ • ℓ q.1) (s q.1) ∩ facet q.2.1 q.2.2)
    rw [← convexHull_insert_zero_image_lift (hne q.1) hpos]
    exact (Polytope.isConvexCell_of_isPolytope ⟨_, rfl⟩).inter (isConvexPolyhedron_facet _ _)
  have hCd_mem : ∀ q y, y ∈ Cd q →
      0 < ℓ q.1 y ∧ (ℓ q.1 y)⁻¹ • y ∈ convexHull ℝ (s q.1 : Set (Fin M → ℝ)) := by
    rintro ⟨i, j, b⟩ y ⟨⟨x, hx, t, ht0, -, rfl⟩, hyf⟩
    have hy1 := norm_eq_one_of_mem_facet hyf
    have ht : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_smul, norm_zero] at hy1
        exact absurd hy1 zero_ne_one
    have hℓx := hℓ i x hx
    refine ⟨by rw [map_smul, hℓx, smul_eq_mul, mul_one]; exact ht, ?_⟩
    rw [map_smul, hℓx, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact hx
  -- the comparison half-spaces `ℓᵢ ≥ ℓⱼ`
  let u : ι → (Fin M → ℝ) →ᴬ[ℝ] ℝ := fun i => -(ℓ i).toContinuousAffineMap
  have hu : ∀ i y, u i y = -ℓ i y := fun i y => rfl
  have hH : ∀ q : ι × ι, TauCeti.IsConvexPolyhedron {y | u q.1 y ≤ u q.2 y} := fun q => by
    have : {y | u q.1 y ≤ u q.2 y} = {y | (u q.1 - u q.2) y ≤ 0} := by
      ext y
      simp
    rw [this]
    exact TauCeti.isConvexPolyhedron_setOf_le _
  obtain ⟨K, ⟨hKf, hKsp⟩, hKC, hKH, -⟩ := exists_triangulation_cells (F := ℝ) (M := Empty)
    hCd hH (f := Empty.elim) fun m => m.elim
  have : Finite K.faces := hKf.to_subtype
  have hadC : ∀ δ ∈ K.faces, ∀ q, ∀ y ∈ openHull δ, y ∈ Cd q →
      convexHull ℝ (δ : Set (Fin M → ℝ)) ⊆ Cd q := fun δ hδ q y hy hyC =>
    hKC δ hδ q ⟨y, openFace_subset_intrinsicInterior (K.indep hδ) hy, hyC⟩
  have hadH : ∀ δ ∈ K.faces, ∀ a b : ι, (openHull δ ∩ {y | u a y ≤ u b y}).Nonempty →
      ∀ y ∈ convexHull ℝ (δ : Set (Fin M → ℝ)), u a y ≤ u b y := by
    rintro δ hδ a b ⟨y, hy, hyH⟩ z hz
    exact hKH δ hδ (a, b) ⟨y, openFace_subset_intrinsicInterior (K.indep hδ) hy, hyH⟩ hz
  -- on each simplex of `K`, the farthest sheet
  have hdom : ∀ δ : K.faces, ∃ i, (∃ j b,
      convexHull ℝ ((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ⊆
      Cd (i, j, b)) ∧ ∀ i', (∃ j b, convexHull ℝ ((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ⊆
        Cd (i', j, b)) → ∀ y ∈ convexHull ℝ ((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)),
          ℓ i y ≤ ℓ i' y := by
    rintro ⟨δ, hδ⟩
    have hδne := K.nonempty_of_mem_faces hδ
    let T : Finset ι := Finset.univ.filter fun i =>
      ∃ j b, convexHull ℝ (δ : Set (Fin M → ℝ)) ⊆ Cd (i, j, b)
    obtain ⟨y₀, hy₀⟩ := nonempty_openFace (K.indep hδ) hδne
    have hy₀K : y₀ ∈ K.space := K.convexHull_subset_space hδ (openFace_subset δ hy₀)
    rw [hKsp] at hy₀K
    obtain ⟨⟨i₀, j₀, b₀⟩, hi₀⟩ := mem_iUnion.1 hy₀K
    have hT : T.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, j₀, b₀,
      hadC δ hδ _ y₀ hy₀ hi₀⟩⟩
    obtain ⟨i, hiT, hi⟩ := exists_dominating (K.indep hδ) hδne T hT u
      fun a _ b _ h y hy => hadH δ hδ a b h y hy
    refine ⟨i, (Finset.mem_filter.1 hiT).2, fun i' hi' y hy => ?_⟩
    have := hi i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩) y hy
    rw [hu, hu] at this
    linarith
  choose top htopC htop using hdom
  -- the cells `conv (0, lift δ)` and their kept parts
  let L : K.faces → Finset (Fin M → ℝ) := fun δ => (δ : Finset (Fin M → ℝ)).image (lift (ℓ (top δ)))
  let Cc : K.faces → Set (Fin M → ℝ) := fun δ => radCell (ℓ (top δ)) δ
  let Kc : K.faces → Set (Fin M → ℝ) := fun δ => coneKept 0 (L δ)
  have hpos : ∀ δ : K.faces, ∀ y ∈ convexHull ℝ ((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)),
      0 < ℓ (top δ) y := fun δ y hy => by
    obtain ⟨j, b, h⟩ := htopC δ
    exact (hCd_mem _ y (h hy)).1
  have hposv : ∀ δ : K.faces, ∀ v ∈ (δ : Finset (Fin M → ℝ)), 0 < ℓ (top δ) v := fun δ v hv =>
    hpos δ v (subset_convexHull ℝ _ hv)
  have hfacet : ∀ δ : K.faces, ∃ j b, convexHull ℝ ((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ⊆
      facet j b := fun δ => by
    obtain ⟨j, b, h⟩ := htopC δ
    exact ⟨j, b, h.trans inter_subset_right⟩
  have hnorm : ∀ δ : K.faces, ∀ y ∈ convexHull ℝ ((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)),
      ‖y‖ = 1 := fun δ y hy => by
    obtain ⟨j, b, h⟩ := hfacet δ
    exact norm_eq_one_of_mem_facet (h hy)
  have hLne : ∀ δ : K.faces, (L δ).Nonempty := fun δ =>
    (K.nonempty_of_mem_faces δ.2).image _
  have hCc_eq : ∀ δ : K.faces, ∀ f ⊆ (δ : Finset (Fin M → ℝ)), f.Nonempty →
      convexHull ℝ ((insert 0 (f.image (lift (ℓ (top δ)))) : Finset (Fin M → ℝ)) :
        Set (Fin M → ℝ)) =
        radCell (ℓ (top δ)) f := fun δ f hf hfne =>
    convexHull_insert_zero_image_lift hfne fun v hv => hposv δ v (hf hv)
  have hinj : ∀ δ : K.faces, ∀ v ∈ (δ : Finset (Fin M → ℝ)), ∀ w ∈ (δ : Finset (Fin M → ℝ)),
      lift (ℓ (top δ)) v = lift (ℓ (top δ)) w → v = w := by
    intro δ v hv w hw h
    obtain ⟨j, b, hf⟩ := hfacet δ
    have hv1 := (hf (subset_convexHull ℝ _ hv)).2
    have hw1 := (hf (subset_convexHull ℝ _ hw)).2
    have h' := congrArg (facetFn j b) h
    rw [lift_apply, lift_apply, map_smul, map_smul, facetFn_apply, facetFn_apply, hv1, hw1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
    have h'' : ℓ (top δ) v = ℓ (top δ) w := inv_injective h'
    rw [lift_apply, lift_apply, h''] at h
    exact smul_right_injective _ (inv_ne_zero (hposv δ w hw).ne') h
  have hcell : ∀ δ : K.faces, IsCollapseCell (Cc δ) (Kc δ) := fun δ => by
    obtain ⟨j, b, hf⟩ := hfacet δ
    have h := isCollapseCell_lift (K.indep δ.2) (K.nonempty_of_mem_faces δ.2) (facetFn j b)
      (fun v hv => (hf (subset_convexHull ℝ _ hv)).2) (hposv δ)
    rwa [hCc_eq δ _ subset_rfl (K.nonempty_of_mem_faces δ.2)] at h
  -- the sides of a cell lie in the cells of smaller dimension
  have h1 : ∀ δ, Kc δ ⊆ ({0} : Set (Fin M → ℝ)) ∪
      ⋃ (δ' : K.faces) (_ : (δ' : Finset (Fin M → ℝ)).card < (δ : Finset (Fin M → ℝ)).card),
        Cc δ' := by
    intro δ z hz
    obtain ⟨u', hu', hzu⟩ := exists_of_mem_coneKept hz
    obtain ⟨w, hwδ, rfl⟩ := Finset.mem_image.1 hu'
    set f := (δ : Finset (Fin M → ℝ)).erase w with hfdef
    have hsub : {y | y ∈ L δ ∧ y ≠ lift (ℓ (top δ)) w} ⊆
        ((f.image (lift (ℓ (top δ))) : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) := by
      rintro y ⟨hy2, hy1⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy2
      refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, hv⟩))
      rintro rfl
      exact hy1 rfl
    have hz' : z ∈ convexHull ℝ (insert 0 ((f.image (lift (ℓ (top δ))) :
        Finset (Fin M → ℝ)) : Set (Fin M → ℝ))) := convexHull_mono (insert_subset_insert hsub) hzu
    rcases f.eq_empty_or_nonempty with hf | hf
    · left
      rw [hf, Finset.image_empty, Finset.coe_empty, insert_empty_eq, convexHull_singleton] at hz'
      exact hz'
    · right
      have hfK : f ∈ K.faces := K.down_closed δ.2 (Finset.erase_subset _ _) hf
      refine mem_iUnion₂.2 ⟨⟨f, hfK⟩, Finset.card_erase_lt_of_mem hwδ, ?_⟩
      rw [← Finset.coe_insert, hCc_eq δ f (Finset.erase_subset _ _) hf] at hz'
      obtain ⟨p, hp, t, ht0, htl, rfl⟩ := hz'
      refine ⟨p, hp, t, ht0, ?_, rfl⟩
      obtain ⟨j, b, hδC⟩ := htopC δ
      have hle := htop ⟨f, hfK⟩ (top δ) ⟨j, b, (convexHull_mono (Finset.coe_subset.2
        (Finset.erase_subset _ _))).trans hδC⟩ p hp
      calc t * ℓ (top ⟨f, hfK⟩) p ≤ t * ℓ (top δ) p := mul_le_mul_of_nonneg_left hle ht0
        _ ≤ 1 := htl
  -- a free point of a cell lies in no other cell of dimension at most its own
  have h2 : ∀ δ δ' : K.faces, δ' ≠ δ →
      (δ' : Finset (Fin M → ℝ)).card ≤ (δ : Finset (Fin M → ℝ)).card →
      (Cc δ \ Kc δ) ∩ Cc δ' = ∅ := by
    intro δ δ' hne hcard
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨⟨p, hp, t, ht0, htl, rfl⟩, hzK⟩, ⟨p', hp', t', ht0', -, hzz⟩⟩
    have hz0 : t • p ≠ 0 := fun h => hzK (h ▸ ConeSetCollapse.apex_mem_coneKept (hLne δ))
    have ht : 0 < t := lt_of_le_of_ne ht0 fun h => hz0 (by rw [← h, zero_smul])
    have ht' : 0 < t' := lt_of_le_of_ne ht0' fun h => hz0 (by rw [hzz, ← h, zero_smul])
    have hpp : p = p' := eq_of_smul_eq_smul (hnorm δ p hp) (hnorm δ' p' hp') ht ht' hzz
    subst hpp
    have hpi : p ∈ convexHull ℝ (((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ∩
        ((δ' : Finset (Fin M → ℝ)) : Set (Fin M → ℝ))) :=
      K.inter_subset_convexHull δ.2 δ'.2 ⟨hp, hp'⟩
    by_cases hsub : (δ : Finset (Fin M → ℝ)) ⊆ δ'
    · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard)).symm
    · obtain ⟨w, hwδ, hwδ'⟩ := Finset.not_subset.1 hsub
      have hsub' : ((δ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ∩
          ((δ' : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) ⊆
          (((δ : Finset (Fin M → ℝ)).erase w : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) :=
        fun x hx => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hwδ' (h ▸ hx.2), hx.1⟩)
      have hpf : p ∈ convexHull ℝ (((δ : Finset (Fin M → ℝ)).erase w :
          Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) := convexHull_mono hsub' hpi
      have hfne : ((δ : Finset (Fin M → ℝ)).erase w).Nonempty := by
        rcases ((δ : Finset (Fin M → ℝ)).erase w).eq_empty_or_nonempty with h | h
        · rw [h, Finset.coe_empty, convexHull_empty] at hpf
          exact absurd hpf (notMem_empty p)
        · exact h
      have hz : t • p ∈ convexHull ℝ ((insert 0 (((δ : Finset (Fin M → ℝ)).erase w).image
          (lift (ℓ (top δ)))) : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) := by
        rw [hCc_eq δ _ (Finset.erase_subset _ _) hfne]
        exact ⟨p, hpf, t, ht0, htl, rfl⟩
      rw [Finset.coe_insert] at hz
      refine hzK (mem_coneKept_of (Finset.mem_image_of_mem _ hwδ) (fun y hy => ?_) hz)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨hvw, hvδ⟩ := Finset.mem_erase.1 hv
      exact ⟨Finset.mem_image_of_mem _ hvδ, fun h => hvw (hinj δ v hvδ w hwδ h)⟩
  have h3 : ∀ δ, (Cc δ \ Kc δ) ∩ ({0} : Set (Fin M → ℝ)) = ∅ := fun δ => by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro z ⟨⟨-, hzK⟩, rfl⟩
    exact hzK (ConeSetCollapse.apex_mem_coneKept (hLne δ))
  have hmain := collapses_iUnion_cells Cc Kc (fun δ => (δ : Finset (Fin M → ℝ)).card) hcell
    isClosed_singleton h1 h2 h3
  -- the cells cover the star
  have hU : ({0} : Set (Fin M → ℝ)) ∪ ⋃ δ, Cc δ =
      insert 0 (coneSet 0 (⋃ i, convexHull ℝ (s i : Set (Fin M → ℝ)))) := by
    apply Set.Subset.antisymm
    · rintro z (hz | hz)
      · exact Or.inl hz
      · obtain ⟨δ, p, hp, t, ht0, htl, rfl⟩ := mem_iUnion.1 hz
        obtain ⟨j, b, hδC⟩ := htopC δ
        obtain ⟨hlp, hx⟩ := hCd_mem _ p (hδC hp)
        refine Or.inr ⟨(ℓ (top δ) p)⁻¹ • p, mem_iUnion.2 ⟨top δ, hx⟩, t * ℓ (top δ) p,
          ⟨by positivity, htl⟩, ?_⟩
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hlp.ne', mul_one, smul_zero, add_zero]
    · rintro z (hz | ⟨x, hx, t, ⟨ht0, ht1⟩, rfl⟩)
      · exact Or.inl hz
      by_cases hz : t • x + (1 - t) • (0 : Fin M → ℝ) = 0
      · exact Or.inl hz
      right
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      have hx0 := hX0 i x hxi
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      set p := ‖x‖⁻¹ • x with hpdef
      have hp1 : ‖p‖ = 1 := norm_smul_inv_norm hx0
      obtain ⟨j, b, hpf⟩ := exists_mem_facet hp1
      have hℓx := hℓ i x hxi
      have hpC : p ∈ Cd (i, j, b) := by
        refine ⟨⟨x, hxi, ‖x‖⁻¹, inv_nonneg.2 hn.le, ?_, rfl⟩, hpf⟩
        rw [_root_.smul_apply, hℓx, smul_eq_mul, mul_one]
        calc ‖x‖⁻¹ * R⁻¹ ≤ R * R⁻¹ :=
              mul_le_mul_of_nonneg_right (hR i x hxi) (inv_nonneg.2 hR0.le)
          _ = 1 := mul_inv_cancel₀ hR0.ne'
      have hpK : p ∈ K.space := by
        rw [hKsp]
        exact mem_iUnion.2 ⟨(i, j, b), hpC⟩
      obtain ⟨δ, hδ, hpδ⟩ := exists_mem_openFace_of_space hpK
      have hδC := hadC δ hδ (i, j, b) p hpδ hpC
      have hpδ' := openFace_subset δ hpδ
      have hle := htop ⟨δ, hδ⟩ i ⟨j, b, hδC⟩ p hpδ'
      refine mem_iUnion.2 ⟨⟨δ, hδ⟩, p, hpδ', t * ‖x‖, by positivity, ?_, ?_⟩
      · have hℓp : ℓ i p = ‖x‖⁻¹ := by rw [hpdef, map_smul, hℓx, smul_eq_mul, mul_one]
        calc t * ‖x‖ * ℓ (top ⟨δ, hδ⟩) p ≤ t * ‖x‖ * ℓ i p :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = t := by rw [hℓp, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
          _ ≤ 1 := ht1
      · rw [hpdef, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one, smul_zero, add_zero]
  rw [← hU]
  exact hmain

end Core

end StarCollapse

/-! ### The statement and its proof -/

/-- **The radial collapse of a star-shaped polyhedron with a generic centre.** If `a` lies off the
affine span of every simplex of a finite geometric simplicial complex `T` in `ℝ^M`, then
`{a} ∪ coneSet a |T|` collapses onto `a`. -/
def StarCollapseStmt : Prop :=
  ∀ (M : ℕ) (a : Fin M → ℝ) (T : Geometry.SimplicialComplex ℝ (Fin M → ℝ)), T.faces.Finite →
    (∀ s ∈ T.faces, a ∉ affineSpan ℝ (s : Set (Fin M → ℝ))) →
    Collapses (insert a (coneSet a T.space)) {a}

/-- Translating a cone from `0` by `a` gives the cone from `a` on the translated base. -/
theorem image_add_coneSet_zero {M : ℕ} (a : Fin M → ℝ) (Y : Set (Fin M → ℝ)) :
    (fun x => x + a) '' coneSet 0 ((fun x => x - a) '' Y) = coneSet a Y := by
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩, rfl⟩
    exact ⟨y, hy, t, ht, by module⟩
  · rintro ⟨y, hy, t, ht, rfl⟩
    exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩, by module⟩

/-- **The radial collapse** (`StarCollapseStmt`). -/
theorem starCollapse : StarCollapseStmt := by
  intro M a T hT ha
  classical
  have : Finite T.faces := hT.to_subtype
  let τ : (Fin M → ℝ) →ᵃ[ℝ] (Fin M → ℝ) :=
    AffineMap.id ℝ (Fin M → ℝ) - AffineMap.const ℝ (Fin M → ℝ) a
  have hτ : ∀ x, τ x = x - a := fun x => by simp [τ]
  let s : T.faces → Finset (Fin M → ℝ) := fun σ => (σ : Finset (Fin M → ℝ)).image fun x => x - a
  have hne : ∀ σ, (s σ).Nonempty := fun σ => (T.nonempty_of_mem_faces σ.2).image _
  have himg : ∀ σ : T.faces, ((s σ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) =
      τ '' ((σ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) := fun σ => by
    simp only [s, Finset.coe_image, hτ]
  have h0 : ∀ σ, (0 : Fin M → ℝ) ∉ affineSpan ℝ ((s σ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) := by
    intro σ h
    rw [himg, ← AffineSubspace.map_span] at h
    obtain ⟨y, hy, hy0⟩ := h
    rw [hτ, sub_eq_zero] at hy0
    exact ha σ σ.2 (hy0 ▸ hy)
  have hX : ⋃ σ, convexHull ℝ ((s σ : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) =
      (fun x => x - a) '' T.space := by
    rw [Geometry.SimplicialComplex.space, image_iUnion₂, iUnion_subtype]
    refine iUnion₂_congr fun σ hσ => ?_
    rw [himg ⟨σ, hσ⟩, ← AffineMap.image_convexHull]
    simp only [hτ]
  have hcore := StarCollapse.collapses_insert_coneSet_zero s hne h0
  rw [hX] at hcore
  let G : (Fin M → ℝ) →ᵃ[ℝ] (Fin M → ℝ) :=
    AffineMap.id ℝ (Fin M → ℝ) + AffineMap.const ℝ (Fin M → ℝ) a
  have hG : ∀ x, G x = x + a := fun x => by simp [G]
  have h := hcore.image isCompact_singleton (isPiecewiseAffineOn_affineMap G _)
    (fun x _ y _ hxy => by rw [hG, hG] at hxy; exact add_right_cancel hxy)
  have hGf : (G : (Fin M → ℝ) → Fin M → ℝ) = fun x => x + a := funext hG
  rw [hGf, image_insert_eq, image_add_coneSet_zero, image_singleton, zero_add] at h
  exact h

end TopComb
