module

public import TopComb.Polytopes.Graph
public import TopComb.Arrangement.Zaslavsky.Faces
public import TopComb.OrientedMatroid.SignVector
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeFaceGeometry

/-!
# The faces of a zonotope and the faces of the hyperplane arrangement

For vectors `v i`, `i ∈ ι`, in a finite-dimensional real vector space `E`, the forms `φ ↦ φ (v i)` on
the dual space define a central arrangement of hyperplanes. The face of the zonotope
`∑ i, [0, v i]` on which the functional `φ` is largest depends only on the signs of the `φ (v i)`.

* `TopComb.Polytopes.zonotopeMaxFace_subset_iff`: the inclusion of these faces is the conformal order
  of the sign vectors, reversed.
* `TopComb.Polytopes.zonotopeFaceEquiv`, `TopComb.Polytopes.zonotopeFaceEquiv_subset_iff`: **the
  nonempty faces of the zonotope correspond to the faces of the arrangement, with the opposite
  order**.
* `TopComb.Polytopes.ncard_extremePoints_zonotope`: **if no `v i` is zero, the vertices of the zonotope
  are as many as the regions of the arrangement**.

The faces of a zonotope and the functions `Convex.zonotopeMaxFace` are from PaperLib, the faces of
arrangements from `TopComb.Arrangement.Zaslavsky`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995.
-/

@[expose] public section

open Set Convex TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace TopComb.Polytopes

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The forms `φ ↦ φ (v i)` on the dual space. -/
def dualForms (v : ι → E) : ι → Module.Dual ℝ E →ᵃ[ℝ] ℝ := fun i =>
  (LinearMap.applyₗ (R := ℝ) (v i)).toAffineMap

omit [Fintype ι] in
@[simp] theorem dualForms_apply (v : ι → E) (i : ι) (φ : Module.Dual ℝ E) :
    dualForms v i φ = φ (v i) := rfl

omit [Fintype ι] in
theorem signVector_dualForms (v : ι → E) (φ : Module.Dual ℝ E) (i : ι) :
    signVector (dualForms v) φ i = SignType.sign (φ (v i)) := rfl

/-- A point `∑ c i • v i` of the zonotope lies in the face of `φ` if and only if `c i = 1` where
`φ (v i)` is positive and `c i = 0` where it is negative. -/
theorem sum_smul_mem_zonotopeMaxFace_iff {v : ι → E} {φ : Module.Dual ℝ E} {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    ∑ i, c i • v i ∈ zonotopeMaxFace Finset.univ v φ ↔
      ∀ i, (0 < φ (v i) → c i = 1) ∧ (φ (v i) < 0 → c i = 0) := by
  have hle : ∀ i ∈ Finset.univ, c i * φ (v i) ≤ if 0 < φ (v i) then φ (v i) else 0 := by
    intro i _
    split_ifs with h
    · exact mul_le_of_le_one_left h.le (hc i).2
    · exact mul_nonpos_of_nonneg_of_nonpos (hc i).1 (not_lt.1 h)
  rw [mem_zonotopeMaxFace_iff_apply_eq, zonotopePosIndices_def, Finset.sum_filter, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_sum_iff_of_le hle, and_iff_right ⟨c, fun i _ => hc i, rfl⟩]
  refine ⟨fun h i => ⟨fun hi => ?_, fun hi => ?_⟩, fun h i _ => ?_⟩
  · have h1 := h i (Finset.mem_univ i)
    rw [ite_eq_left hi] at h1
    exact mul_right_cancel₀ hi.ne' (h1.trans (one_mul _).symm)
  · have h1 := h i (Finset.mem_univ i)
    rw [ite_eq_right hi.not_gt] at h1
    exact (mul_eq_zero.1 h1).resolve_right hi.ne
  · rcases lt_trichotomy (φ (v i)) 0 with hi | hi | hi
    · rw [(h i).2 hi, zero_mul, ite_eq_right hi.not_gt]
    · rw [hi, mul_zero, ite_self]
    · rw [(h i).1 hi, one_mul, ite_eq_left hi]

/-- **Inclusion of the faces of a zonotope** is the reversed conformal order of the sign vectors. -/
theorem zonotopeMaxFace_subset_iff {v : ι → E} {φ ψ : Module.Dual ℝ E} :
    zonotopeMaxFace Finset.univ v φ ⊆ zonotopeMaxFace Finset.univ v ψ ↔
      signVector (dualForms v) ψ ≤ₛ signVector (dualForms v) φ := by
  constructor
  · intro h i hi
    have key : ∀ (p : ι → Prop) [DecidablePred p], (∀ i, 0 < φ (v i) → p i) →
        (∀ i, φ (v i) < 0 → ¬p i) → (0 < ψ (v i) → p i) ∧ (ψ (v i) < 0 → ¬p i) := by
      intro p _ h1 h2
      have hc : ∀ i, 0 ≤ (if p i then (1 : ℝ) else 0) ∧ (if p i then (1 : ℝ) else 0) ≤ 1 :=
        fun i => by split_ifs <;> norm_num
      have h3 := h ((sum_smul_mem_zonotopeMaxFace_iff (v := v) hc).2 fun i =>
        ⟨fun hi => ite_eq_left (h1 i hi), fun hi => ite_eq_right (h2 i hi)⟩)
      have h4 := (sum_smul_mem_zonotopeMaxFace_iff (v := v) hc).1 h3 i
      refine ⟨fun hi => ?_, fun hi hp => ?_⟩
      · by_contra hp
        exact absurd (h4.1 hi) (by simp [hp])
      · exact absurd (h4.2 hi) (by simp [hp])
    classical
    have hpos := (key (fun i => 0 < φ (v i)) (fun _ h => h) fun _ h => h.not_gt).1
    have hneg := (key (fun i => 0 ≤ φ (v i)) (fun _ h => h.le) fun _ h => h.not_ge).2
    rw [signVector_dualForms] at hi ⊢
    rw [signVector_dualForms]
    rcases lt_trichotomy (ψ (v i)) 0 with h1 | h1 | h1
    · rw [sign_neg h1, sign_neg (not_le.1 (hneg h1))]
    · exact absurd (sign_eq_zero_iff.2 h1) hi
    · rw [sign_pos h1, sign_pos (hpos h1)]
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := hx.1
    have hc' : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := fun i => hc i (Finset.mem_univ i)
    rw [sum_smul_mem_zonotopeMaxFace_iff hc'] at hx ⊢
    intro i
    have h1 := h i
    rw [signVector_dualForms, signVector_dualForms] at h1
    refine ⟨fun hi => (hx i).1 ?_, fun hi => (hx i).2 ?_⟩
    · rw [sign_pos hi] at h1
      exact sign_eq_one_iff.1 (h1 (by decide)).symm
    · rw [sign_neg hi] at h1
      exact sign_eq_neg_one_iff.1 (h1 (by decide)).symm

/-- The face of `φ` depends only on the signs of the numbers `φ (v i)`. -/
theorem zonotopeMaxFace_eq_iff {v : ι → E} {φ ψ : Module.Dual ℝ E} :
    zonotopeMaxFace Finset.univ v φ = zonotopeMaxFace Finset.univ v ψ ↔
      signVector (dualForms v) φ = signVector (dualForms v) ψ := by
  refine ⟨fun h => (zonotopeMaxFace_subset_iff.1 h.ge).antisymm (zonotopeMaxFace_subset_iff.1 h.le),
    fun h => Subset.antisymm (zonotopeMaxFace_subset_iff.2 ?_) (zonotopeMaxFace_subset_iff.2 ?_)⟩
  · rw [h]
  · rw [h]

variable [FiniteDimensional ℝ E]

/-- **The nonempty faces of a zonotope correspond to the faces of the arrangement** of the forms
`φ ↦ φ (v i)`: the sign vector of `φ` corresponds to the face on which `φ` is largest. -/
noncomputable def zonotopeFaceEquiv (v : ι → E) :
    faces (dualForms v) ≃ {F : Set E // F ∈ PaperLib.polytopeFaces (zonotope Finset.univ v)} :=
  Equiv.ofBijective
    (fun σ => ⟨zonotopeMaxFace Finset.univ v σ.2.choose,
      isExposed_zonotopeMaxFace_of_continuous _ _
        (LinearMap.continuous_of_finiteDimensional σ.2.choose),
      zonotopeMaxFace_nonempty _ _ _⟩)
    ⟨fun σ τ h => by
      have h' := zonotopeMaxFace_eq_iff.1 (congrArg Subtype.val h)
      rw [σ.2.choose_spec, τ.2.choose_spec] at h'
      exact Subtype.ext h', fun F => by
      obtain ⟨l, hl⟩ := F.2.1 F.2.2
      have h2 : zonotopeMaxFace Finset.univ v l.toLinearMap = F.1 := hl.symm
      exact ⟨⟨_, mem_range_self l.toLinearMap⟩, Subtype.ext ((zonotopeMaxFace_eq_iff.2
        (mem_range_self (f := signVector (dualForms v)) l.toLinearMap).choose_spec).trans h2)⟩⟩

theorem coe_zonotopeFaceEquiv (v : ι → E) (φ : Module.Dual ℝ E) :
    (zonotopeFaceEquiv v ⟨signVector (dualForms v) φ, mem_range_self φ⟩ : Set E) =
      zonotopeMaxFace Finset.univ v φ :=
  zonotopeMaxFace_eq_iff.2 (mem_range_self (f := signVector (dualForms v)) φ).choose_spec

/-- **The correspondence reverses the order.** -/
theorem zonotopeFaceEquiv_subset_iff {v : ι → E} (σ τ : faces (dualForms v)) :
    (zonotopeFaceEquiv v σ : Set E) ⊆ zonotopeFaceEquiv v τ ↔ τ.1 ≤ₛ σ.1 := by
  obtain ⟨_, φ, rfl⟩ := σ
  obtain ⟨_, ψ, rfl⟩ := τ
  rw [coe_zonotopeFaceEquiv, coe_zonotopeFaceEquiv, zonotopeMaxFace_subset_iff]

/-- **The vertices of a zonotope** are as many as the regions of the arrangement of the forms
`φ ↦ φ (v i)`, if no `v i` is zero. -/
theorem ncard_extremePoints_zonotope {v : ι → E} (hv : ∀ i, v i ≠ 0) :
    ((zonotope Finset.univ v).extremePoints ℝ).ncard = (regions (dualForms v)).ncard := by
  classical
  have hP := isPolytope_zonotope Finset.univ v
  have hsing : ∀ φ : Module.Dual ℝ E, (∃ x, zonotopeMaxFace Finset.univ v φ = {x}) ↔
      ∀ i, φ (v i) ≠ 0 := by
    intro φ
    constructor
    · rintro ⟨x, hx⟩ i hi
      have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          ∑ j, (if 0 < φ (v j) then 1 else if j = i then t else 0) • v j = x := by
        intro t ht0 ht1
        rw [← mem_singleton_iff, ← hx, sum_smul_mem_zonotopeMaxFace_iff fun j => by
          split_ifs <;> constructor <;> linarith]
        refine fun j => ⟨fun hj => ite_eq_left hj, fun hj => ?_⟩
        rw [ite_eq_right hj.not_gt, ite_eq_right]
        rintro rfl
        exact hj.ne hi
      have h0 := key 0 le_rfl zero_le_one
      have h1 := key 1 zero_le_one le_rfl
      rw [← h0, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at h1
      · rw [ite_eq_right (by simp [hi]), ite_eq_left rfl, ite_eq_right (by simp [hi]),
          ite_eq_left rfl, one_smul, zero_smul, sub_zero] at h1
        exact hv i h1
      · intro j _ hj
        rw [ite_eq_right hj, ite_eq_right hj, sub_self]
      · exact fun h => absurd (Finset.mem_univ i) h
    · intro h
      refine ⟨_, (zonotopeMaxFace_nonempty _ v φ).some_mem |> fun hx =>
        Subsingleton.eq_singleton_of_mem ?_ hx⟩
      intro x hx y hy
      obtain ⟨c, hc, rfl⟩ := hx.1
      obtain ⟨d, hd, rfl⟩ := hy.1
      rw [sum_smul_mem_zonotopeMaxFace_iff fun i => hc i (Finset.mem_univ i)] at hx
      rw [sum_smul_mem_zonotopeMaxFace_iff fun i => hd i (Finset.mem_univ i)] at hy
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (h i).lt_or_gt with hi | hi
      · rw [(hx i).2 hi, (hy i).2 hi]
      · rw [(hx i).1 hi, (hy i).1 hi]
  have hreg : regions (dualForms v) = {σ | ∃ φ : Module.Dual ℝ E,
      signVector (dualForms v) φ = σ ∧ ∀ i, φ (v i) ≠ 0} := by
    ext σ
    rw [mem_regions_iff]
    constructor
    · rintro ⟨⟨φ, rfl⟩, h⟩
      exact ⟨φ, rfl, fun i hi => h i (sign_eq_zero_iff.2 hi)⟩
    · rintro ⟨φ, rfl, h⟩
      exact ⟨mem_range_self φ, fun i hi => h i (sign_eq_zero_iff.1 hi)⟩
  rw [hreg]
  symm
  choose! φ hφ using fun σ (hσ : σ ∈ {σ | ∃ φ : Module.Dual ℝ E,
      signVector (dualForms v) φ = σ ∧ ∀ i, φ (v i) ≠ 0}) => hσ
  choose! x hx using fun σ (hσ : σ ∈ {σ | ∃ φ : Module.Dual ℝ E,
      signVector (dualForms v) φ = σ ∧ ∀ i, φ (v i) ≠ 0}) => (hsing (φ σ)).2 (hφ σ hσ).2
  refine ncard_congr (fun σ _ => x σ) (fun σ hσ => ?_) (fun σ τ hσ hτ h => ?_) fun y hy => ?_
  · rw [← isFace_singleton_iff hP, ← hx σ hσ]
    exact isExposed_zonotopeMaxFace_of_continuous _ _ (LinearMap.continuous_of_finiteDimensional _)
  · have h' : zonotopeMaxFace Finset.univ v (φ σ) = zonotopeMaxFace Finset.univ v (φ τ) := by
      rw [hx σ hσ, hx τ hτ, h]
    have h1 := zonotopeMaxFace_eq_iff.1 h'
    rwa [(hφ σ hσ).1, (hφ τ hτ).1] at h1
  · obtain ⟨l, hl⟩ := (isFace_singleton_iff hP).2 hy (singleton_nonempty y)
    have hl' : zonotopeMaxFace Finset.univ v l.toLinearMap = {y} := hl.symm
    have hmem : signVector (dualForms v) l.toLinearMap ∈ {σ | ∃ φ : Module.Dual ℝ E,
        signVector (dualForms v) φ = σ ∧ ∀ i, φ (v i) ≠ 0} :=
      ⟨l.toLinearMap, rfl, (hsing _).1 ⟨y, hl'⟩⟩
    refine ⟨_, hmem, ?_⟩
    have h1 : zonotopeMaxFace Finset.univ v (φ (signVector (dualForms v) l.toLinearMap)) =
        zonotopeMaxFace Finset.univ v l.toLinearMap := zonotopeMaxFace_eq_iff.2 (hφ _ hmem).1
    rw [hx _ hmem, hl'] at h1
    exact singleton_injective h1

end TopComb.Polytopes
