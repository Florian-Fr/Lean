module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic
public import TopComb.Nerve.Polyhedron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Simplicial fans modulo the constant vectors

Let `K` be a finite simplicial complex with vertex set `ι` and `u i`, `i : ι`, vectors in `α → ℝ`.
The cones over the faces of `K`, spanned by the vectors `u i` and by the line of the constant
vectors, form a fan with support `F` if every vector in `F` is in exactly one way the sum of a
constant vector and of a nonnegative combination of vectors `u i` whose indices form a face, and if
all such sums are in `F` (`TopComb.MatroidGeometry.IsFanComplex`).

* `TopComb.MatroidGeometry.fanLink`: the link of the fan: the vectors in `F` with coordinate sum `0`
  and Euclidean norm `1`.
* `TopComb.MatroidGeometry.IsFanComplex.exists_homeomorph`: **the link of the fan is homeomorphic to
  the realization of `K`**.
* `TopComb.MatroidGeometry.IsConePoint.exists_stellar`,
  `TopComb.MatroidGeometry.IsConePoint.of_stellar`: the coordinates of a point of the fan for a
  complex and for its stellar subdivision.
* `TopComb.MatroidGeometry.IsFanComplex.of_stellarSubdivision`: if the vector of the new vertex of a
  stellar subdivision at `σ` is the sum of the vectors of `σ` and the subdivision gives a fan with
  support `F`, then the complex gives a fan with support `F`.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex

namespace TopComb.MatroidGeometry

variable {ι α : Type*} {K : PreAbstractSimplicialComplex ι} {u : ι → α → ℝ} {F : Set (α → ℝ)}

/-- The coordinate vectors of the points of the cones over the faces of `K`: they are nonnegative,
and the indices of the nonzero coordinates form a face or the empty set. -/
def IsConePoint (K : PreAbstractSimplicialComplex ι) (x : ι →₀ ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (x = 0 ∨ x.support ∈ K)

theorem isConePoint_zero : IsConePoint K 0 := ⟨fun _ => le_rfl, Or.inl rfl⟩

theorem IsConePoint.smul {x : ι →₀ ℝ} (hx : IsConePoint K x) {s : ℝ} (hs : 0 < s) :
    IsConePoint K (s • x) := by
  refine ⟨fun i => mul_nonneg hs.le (hx.1 i), hx.2.imp (fun h => by rw [h, smul_zero]) fun h => ?_⟩
  rwa [Finsupp.support_smul_eq hs.ne']

/-- **Simplicial fans modulo constant vectors**: the set `F` is the support of the fan of the cones
over the faces of `K`, where the vertex `i` has the direction `u i` and all cones contain the
constant vectors. -/
structure IsFanComplex (K : PreAbstractSimplicialComplex ι) (u : ι → α → ℝ) (F : Set (α → ℝ)) :
    Prop where
  mem : ∀ x, IsConePoint K x → ∀ c : ℝ, (fun a => Finsupp.linearCombination ℝ u x a + c) ∈ F
  exists_eq : ∀ w ∈ F, ∃ x, IsConePoint K x ∧
    ∃ c : ℝ, ∀ a, w a = Finsupp.linearCombination ℝ u x a + c
  unique : ∀ x y, IsConePoint K x → IsConePoint K y → ∀ c : ℝ,
    (∀ a, Finsupp.linearCombination ℝ u x a = Finsupp.linearCombination ℝ u y a + c) → x = y

/-! ### The link of a fan -/

section Link

variable [Fintype α]

/-- **The link of a fan** modulo the constant vectors: the vectors with coordinate sum `0` and
Euclidean norm `1`. -/
def fanLink (F : Set (α → ℝ)) : Set (α → ℝ) := {w | w ∈ F ∧ ∑ a, w a = 0 ∧ ∑ a, w a ^ 2 = 1}

theorem mem_fanLink {w : α → ℝ} : w ∈ fanLink F ↔ w ∈ F ∧ ∑ a, w a = 0 ∧ ∑ a, w a ^ 2 = 1 := Iff.rfl

/-- The vector with coordinate sum `0` that differs from `v` by a constant vector. -/
noncomputable def center (v : α → ℝ) (a : α) : ℝ := v a - (∑ b, v b) / Fintype.card α

theorem sum_center [Nonempty α] (v : α → ℝ) : ∑ a, center v a = 0 := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The normalization of `v`: the vector with coordinate sum `0` and Euclidean norm `1` that is a
sum of a positive multiple of `v` and a constant vector, if `v` is not constant. -/
noncomputable def normalizeVec (v : α → ℝ) (a : α) : ℝ :=
  (√(∑ b, center v b ^ 2))⁻¹ * center v a

theorem continuous_center : Continuous (center : (α → ℝ) → α → ℝ) := by
  unfold center
  fun_prop

/-- Two vectors in normal form are equal if one is the sum of a nonnegative multiple of the other
and a constant vector. -/
theorem eq_of_normalized [Nonempty α] {v w : α → ℝ} (hv : ∑ a, v a = 0) (hv' : ∑ a, v a ^ 2 = 1)
    (hw : ∑ a, w a = 0) (hw' : ∑ a, w a ^ 2 = 1) {s c : ℝ} (hs : 0 ≤ s)
    (h : ∀ a, v a = s * w a + c) :
    v = w := by
  have hc : c = 0 := by
    have h1 : ∑ a, v a = s * ∑ a, w a + Fintype.card α * c := by
      simp only [h, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hv, hw, mul_zero, zero_add] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  subst hc
  have h1 : ∑ a, v a ^ 2 = s ^ 2 * ∑ a, w a ^ 2 := by
    simp only [h, add_zero, mul_pow, Finset.mul_sum]
  rw [hv', hw', mul_one] at h1
  have hs' : s = 1 := by nlinarith
  funext a
  rw [h, hs', one_mul, add_zero]

variable [Finite ι]

/-- **The link of a fan is homeomorphic to the realization of its complex.** The homeomorphism maps
the point with barycentric coordinates `x` to the vector in normal form on the ray through
`∑ x i • u i`. -/
theorem IsFanComplex.exists_homeomorph [Nonempty α] (h : IsFanComplex K u F) :
    ∃ e : Nerve.Poly K ≃ₜ fanLink F, ∀ x : Nerve.Poly K, ∃ s > (0 : ℝ), ∃ c : ℝ, ∀ a,
      (e x : α → ℝ) a = s * Finsupp.linearCombination ℝ u x.1.1 a + c := by
  have : Fintype ι := .ofFinite ι
  have : CompactSpace (Nerve.Poly K) :=
    isCompact_iff_compactSpace.mp (Nerve.isClosed_poly_top K).isCompact
  let V : Nerve.Poly K → α → ℝ := fun x => Finsupp.linearCombination ℝ u x.1.1
  have hcone : ∀ x : Nerve.Poly K, IsConePoint K x.1.1 := fun x =>
    ⟨Realization.nonneg _ x.1, Or.inr x.2⟩
  have hpos : ∀ x, 0 < ∑ b, center (V x) b ^ 2 := fun x => by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_
    have h1 : ∀ a, center (V x) a = 0 := fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (center (V x) b)).1 h0.symm a
        (Finset.mem_univ a)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h2 := h.unique _ 0 (hcone x) isConePoint_zero ((∑ b, V x b) / Fintype.card α) fun a => by
      have := h1 a
      rw [center] at this
      rw [map_zero, Pi.zero_apply, zero_add]
      exact sub_eq_zero.1 this
    have h3 := Realization.sum_eq_one _ x.1
    rw [h2, Finsupp.sum_zero_index] at h3
    exact zero_ne_one h3
  have hsq : ∀ x, 0 < (√(∑ b, center (V x) b ^ 2))⁻¹ := fun x =>
    inv_pos.2 (Real.sqrt_pos.2 (hpos x))
  have hform : ∀ x, ∀ a, normalizeVec (V x) a = (√(∑ b, center (V x) b ^ 2))⁻¹ * V x a +
      -((√(∑ b, center (V x) b ^ 2))⁻¹ * ((∑ b, V x b) / Fintype.card α)) := fun x a => by
    rw [normalizeVec, center]
    ring
  have hmem : ∀ x, normalizeVec (V x) ∈ fanLink F := fun x => by
    refine ⟨?_, ?_, ?_⟩
    · have := h.mem _ ((hcone x).smul (hsq x))
        (-((√(∑ b, center (V x) b ^ 2))⁻¹ * ((∑ b, V x b) / Fintype.card α)))
      convert this using 1
      funext a
      rw [hform, map_smul]
      rfl
    · simp only [normalizeVec, ← Finset.mul_sum, sum_center, mul_zero]
    · simp only [normalizeVec, mul_pow, ← Finset.mul_sum, inv_pow]
      rw [Real.sq_sqrt (hpos x).le, inv_mul_cancel₀ (hpos x).ne']
  let Φ : Nerve.Poly K → fanLink F := fun x => ⟨normalizeVec (V x), hmem x⟩
  have hinj : Function.Injective Φ := fun x y hxy => by
    have h1 : ∀ a, normalizeVec (V x) a = normalizeVec (V y) a := fun a =>
      congrFun (congrArg Subtype.val hxy) a
    let s := (√(∑ b, center (V x) b ^ 2))⁻¹
    let t := (√(∑ b, center (V y) b ^ 2))⁻¹
    have h2 : s • x.1.1 = t • y.1.1 := h.unique _ _ ((hcone x).smul (hsq x))
      ((hcone y).smul (hsq y))
      (-(t * ((∑ b, V y b) / Fintype.card α)) + s * ((∑ b, V x b) / Fintype.card α)) fun a => by
        have := h1 a
        rw [hform, hform] at this
        rw [map_smul, map_smul]
        change s * V x a = t * V y a + _
        linear_combination this
    have h3 : s = t := by
      have h4 := congrArg (fun z : ι →₀ ℝ => z.sum fun _ r => r) h2
      simp only [Finsupp.sum_smul_index' (h := fun _ r => r) (fun _ => rfl), smul_eq_mul,
        ← Finsupp.mul_sum, Realization.sum_eq_one, mul_one] at h4
      exact h4
    rw [h3] at h2
    exact Subtype.ext (Subtype.ext (smul_right_injective _ (hsq y).ne' h2))
  have hsurj : Function.Surjective Φ := fun w => by
    obtain ⟨w, hwF, hw0, hw1⟩ := w
    obtain ⟨x, hx, c, hxw⟩ := h.exists_eq w hwF
    have hx0 : x ≠ 0 := by
      rintro rfl
      have h1 : ∀ a, w a = c := fun a => by rw [hxw a, map_zero, Pi.zero_apply, zero_add]
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hw0 hw1
      have : c = 0 := (mul_eq_zero.1 hw0).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
      rw [this] at hw1
      norm_num at hw1
    have hS : 0 < x.sum fun _ r => r := by
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hx0
      exact Finset.sum_pos' (fun j _ => hx.1 j)
        ⟨i, hi, lt_of_le_of_ne (hx.1 i) (Finsupp.mem_support_iff.1 hi).symm⟩
    set S := x.sum fun _ r => r
    have hy := hx.smul (inv_pos.2 hS)
    have hyK : (S⁻¹ • x).support ∈ K := hy.2.resolve_left (smul_ne_zero (inv_pos.2 hS).ne' hx0)
    have hy1 : (S⁻¹ • x).sum (fun _ r => r) = 1 := by
      rw [Finsupp.sum_smul_index' (h := fun _ r => r) (fun _ => rfl)]
      simp only [smul_eq_mul, ← Finsupp.mul_sum]
      exact inv_mul_cancel₀ hS.ne'
    let y : Nerve.Poly K := ⟨⟨S⁻¹ • x, TauCeti.mem_standardGeometricComplex_space_iff.2
      ⟨hy.1, hy1, (K.isRelLowerSet_faces hyK).1⟩⟩, hyK⟩
    refine ⟨y, Subtype.ext ?_⟩
    obtain ⟨-, h1, h2⟩ := hmem y
    refine eq_of_normalized h1 h2 hw0 hw1 (mul_pos (hsq y) (inv_pos.2 hS)).le (c :=
      -((√(∑ b, center (V y) b ^ 2))⁻¹ * ((∑ b, V y b) / Fintype.card α)) -
        (√(∑ b, center (V y) b ^ 2))⁻¹ * S⁻¹ * c) fun a => ?_
    change normalizeVec (V y) a = _ * w a + _
    rw [hform, hxw a]
    have : V y a = S⁻¹ * Finsupp.linearCombination ℝ u x a := by
      change Finsupp.linearCombination ℝ u (S⁻¹ • x) a = _
      rw [map_smul]
      rfl
    rw [this]
    ring
  have hV : Continuous V := by
    refine continuous_pi fun a => ?_
    have : (fun x => V x a) = fun x : Nerve.Poly K => ∑ i, x.1.1 i * u i a := by
      funext x
      change Finsupp.linearCombination ℝ u x.1.1 a = _
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => by simp),
        Finset.sum_apply]
      rfl
    rw [this]
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
    exact (continuous_apply i).comp ((continuous_realization_coe _).comp continuous_subtype_val)
  have hcont : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have hc := continuous_center.comp hV
    refine Continuous.mul (Continuous.inv₀ ?_ fun x => (Real.sqrt_pos.2 (hpos x)).ne') ?_
    · exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun b _ =>
        ((continuous_apply b).comp hc).pow 2)
    · exact (continuous_apply a).comp hc
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := .ofBijective Φ ⟨hinj, hsurj⟩), fun x =>
    ⟨_, hsq x, _, hform x⟩⟩

end Link

/-! ### Stellar subdivisions -/

section Stellar

variable [DecidableEq ι] {σ : Finset ι} {v : ι}

/-- The coordinate vector of the difference between the sum of the vertices of `σ` and `v`. -/
noncomputable def starVector (σ : Finset ι) (v : ι) : ι →₀ ℝ :=
  ∑ i ∈ σ, Finsupp.single i 1 - Finsupp.single v 1

theorem starVector_apply (σ : Finset ι) (v i : ι) :
    starVector σ v i = (if i ∈ σ then 1 else 0) - if i = v then 1 else 0 := by
  simp [starVector, Finsupp.single_apply, eq_comm]

omit [DecidableEq ι] in
theorem map_starVector {E : Type*} [AddCommGroup E] [Module ℝ E] (l : (ι →₀ ℝ) →ₗ[ℝ] E)
    (hl : l (Finsupp.single v 1) = ∑ i ∈ σ, l (Finsupp.single i 1)) : l (starVector σ v) = 0 := by
  rw [starVector, map_sub, map_sum, hl, sub_self]

/-- The passage from the coordinates for the stellar subdivision to the coordinates for `K`. -/
theorem IsConePoint.of_stellar {x : ι →₀ ℝ} (hx : IsConePoint (stellarSubdivision K σ v) x)
    (hv : v ∉ σ) : IsConePoint K (x + x v • starVector σ v) := by
  have happ : ∀ i, (x + x v • starVector σ v) i =
      x i + x v * ((if i ∈ σ then 1 else 0) - if i = v then 1 else 0) := fun i => by
    rw [Finsupp.add_apply, Finsupp.smul_apply, starVector_apply, smul_eq_mul]
  refine ⟨fun i => ?_, ?_⟩
  · rw [happ]
    by_cases hiv : i = v
    · subst hiv
      simp [hv]
    · have h1 := hx.1 i
      have h2 := hx.1 v
      by_cases hiσ : i ∈ σ <;> simp [hiv, hiσ] <;> positivity
  · rcases hx.2 with rfl | h
    · left
      simp
    · rcases mem_stellarSubdivision_iff.1 h with ⟨h1, h2, -⟩ | ⟨h1, -, h2⟩
      · right
        rw [Finsupp.notMem_support_iff.1 h1, zero_smul, add_zero]
        exact h2
      · right
        have hvpos : 0 < x v := lt_of_le_of_ne (hx.1 v) (Finsupp.mem_support_iff.1 h1).symm
        convert h2 using 1
        ext i
        rw [Finsupp.mem_support_iff, happ, Finset.mem_union, Finset.mem_erase,
          Finsupp.mem_support_iff]
        have h3 := hx.1 i
        by_cases hiv : i = v
        · subst hiv
          simp [hv]
        · by_cases hiσ : i ∈ σ
          · simp [hiv, hiσ]
            positivity
          · simp [hiv, hiσ]

/-- The passage from the coordinates for `K` to the coordinates for the stellar subdivision. -/
theorem IsConePoint.exists_stellar {x : ι →₀ ℝ} (hx : IsConePoint K x) (hσ : σ.Nonempty)
    (hv : {v} ∉ K) (hvσ : v ∉ σ) :
    ∃ y, IsConePoint (stellarSubdivision K σ v) y ∧ x = y + y v • starVector σ v := by
  have hxv : x v = 0 := by
    rcases hx.2 with rfl | h
    · simp
    · by_contra h0
      exact hv ((K.isRelLowerSet_faces h).2
        (Finset.singleton_subset_iff.2 (Finsupp.mem_support_iff.2 h0))
        (Finset.singleton_nonempty v))
  obtain ⟨j, hj, hmin⟩ := σ.exists_min_image x hσ
  have hjv : j ≠ v := fun h => hvσ (h ▸ hj)
  refine ⟨x - x j • starVector σ v, ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, starVector_apply, smul_eq_mul]
    have h1 := hx.1 i
    have h2 := hx.1 j
    by_cases hiv : i = v
    · subst hiv
      simp [hvσ]
      positivity
    · by_cases hiσ : i ∈ σ
      · simpa [hiv, hiσ] using hmin i hiσ
      · simpa [hiv, hiσ] using h1
  · rcases hx.2 with rfl | h
    · left
      simp
    · right
      rw [mem_stellarSubdivision_iff]
      by_cases hj0 : x j = 0
      · left
        rw [hj0, zero_smul, sub_zero]
        exact ⟨Finsupp.notMem_support_iff.2 hxv, h, fun h' =>
          Finsupp.mem_support_iff.1 (h' hj) hj0⟩
      · right
        have happ : ∀ i, (x - x j • starVector σ v) i =
            x i - x j * ((if i ∈ σ then 1 else 0) - if i = v then 1 else 0) := fun i => by
          rw [Finsupp.sub_apply, Finsupp.smul_apply, starVector_apply, smul_eq_mul]
        have hσx : σ ⊆ x.support := fun i hi => Finsupp.mem_support_iff.2 fun h0 => hj0
          (le_antisymm (h0 ▸ hmin i hi) (hx.1 j))
        refine ⟨?_, fun h' => ?_, ?_⟩
        · rw [Finsupp.mem_support_iff, happ]
          simpa [hxv, hvσ] using hj0
        · have := Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase (h' hj))
          rw [happ] at this
          simp [hj, hjv] at this
        · convert h using 1
          ext i
          rw [Finset.mem_union, Finset.mem_erase, Finsupp.mem_support_iff, happ,
            Finsupp.mem_support_iff]
          by_cases hiσ : i ∈ σ
          · simpa [hiσ] using Finsupp.mem_support_iff.1 (hσx hiσ)
          · by_cases hiv : i = v
            · subst hiv
              simp [hxv, hvσ]
            · simp [hiσ, hiv]
  · have h1 : (x - x j • starVector σ v) v = x j := by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, starVector_apply, hxv]
      simp [hvσ]
    rw [h1, sub_add_cancel]

/-- **Fans and stellar subdivisions**: if the direction of the new vertex `v` is the sum of the
directions of the vertices of `σ`, and the stellar subdivision of `K` at `σ` gives a fan with
support `F`, then `K` gives a fan with support `F`. -/
theorem IsFanComplex.of_stellarSubdivision (h : IsFanComplex (stellarSubdivision K σ v) u F)
    (hσ : σ.Nonempty) (hv : {v} ∉ K) (hvσ : v ∉ σ) (hu : u v = ∑ i ∈ σ, u i) :
    IsFanComplex K u F := by
  have h0 : Finsupp.linearCombination ℝ u (starVector σ v) = 0 :=
    map_starVector _ (by simp [Finsupp.linearCombination_single, hu])
  have key : ∀ y : ι →₀ ℝ, Finsupp.linearCombination ℝ u (y + y v • starVector σ v) =
      Finsupp.linearCombination ℝ u y := fun y => by
    rw [map_add, map_smul, h0, smul_zero, add_zero]
  refine ⟨fun x hx c => ?_, fun w hw => ?_, fun x y hx hy c hxy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hx.exists_stellar hσ hv hvσ
    rw [key]
    exact h.mem y hy c
  · obtain ⟨y, hy, c, hyw⟩ := h.exists_eq w hw
    exact ⟨_, hy.of_stellar hvσ, c, fun a => by rw [key, hyw a]⟩
  · obtain ⟨x, hx', rfl⟩ := hx.exists_stellar hσ hv hvσ
    obtain ⟨y, hy', rfl⟩ := hy.exists_stellar hσ hv hvσ
    rw [key, key] at hxy
    rw [h.unique x y hx' hy' c hxy]

end Stellar

end TopComb.MatroidGeometry
