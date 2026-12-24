module

public import TopComb.Cech.MayerVietoris
public import TopComb.Cech.Homotopy
public import TopComb.BorelCech.CircleExamples.AntipodalMap

/-!
# The unit tangent bundle of an even sphere, pulled back along a map

Let `f : B → Sⁿ` be a map to the unit sphere of `ℝⁿ⁺¹`. The unit sphere bundle of the pullback of
the tangent bundle of `Sⁿ` along `f` is `Cech.OrthogonalSphereBundle f`, the space of all
`(w, b) ∈ Sⁿ × B` with `w ⊥ f(b)`.

The space `Sⁿ × B` is the union of the closed sets `C₊ = {⟨w, f(b)⟩ ≥ 0}` and
`C₋ = {⟨w, f(b)⟩ ≤ 0}`, both homotopy equivalent to `B` along `(w, b) ↦ b`, with the sections
`b ↦ (± f(b), b)`; their intersection is the sphere bundle. The Mayer–Vietoris sequence of the two
sets, for a compact Hausdorff space `B` and integral coefficients, gives:

* `OrthogonalSphereBundle.bijective_proj`: if every class of `Ȟⁱ(Sⁿ × B)` comes from `B` and no
  class of `Ȟⁱ⁺¹(Sⁿ × B)` different from zero vanishes on both sections, then
  `Ȟⁱ(B) → Ȟⁱ(OrthogonalSphereBundle f)` is bijective;
* `OrthogonalSphereBundle.nonempty_equiv`: if `Ȟⁱ(B) = Ȟⁱ⁺¹(B) = 0`, then
  `Ȟⁱ(OrthogonalSphereBundle f) ≅ Ȟⁱ⁺¹(Sⁿ × B)`;
* `OrthogonalSphereBundle.two_smul_eq_zero`: for even `n ≥ 2`, if `f^*` is onto on `Ȟⁿ` and no
  class of `Ȟⁿ⁺¹(Sⁿ × B)` different from zero vanishes on both sections, then
  `2 Ȟⁿ(OrthogonalSphereBundle f) = 0`: twice the image of `f^*` is the Euler class of the bundle.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Metric Module TensorProduct DirectSum TopComb.KTheory unitInterval

namespace TopComb.Cech

variable {n : ℕ} {B : Type} [TopologicalSpace B]

local notation "𝕊" n => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- **The unit sphere bundle of the pullback of the tangent bundle** of `Sⁿ` along `f : B → Sⁿ`:
the pairs `(w, b) ∈ Sⁿ × B` with `w ⊥ f(b)`. -/
def OrthogonalSphereBundle (f : C(B, 𝕊 n)) : Type :=
  {p : (𝕊 n) × B // inner ℝ p.1.1 (f p.2).1 = 0}

namespace OrthogonalSphereBundle

variable (f : C(B, 𝕊 n))

instance : TopologicalSpace (OrthogonalSphereBundle f) :=
  inferInstanceAs (TopologicalSpace {p : (𝕊 n) × B // inner ℝ p.1.1 (f p.2).1 = 0})

instance [CompactSpace B] : CompactSpace (OrthogonalSphereBundle f) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop :
    Continuous fun p : (𝕊 n) × B => (inner ℝ p.1.1 (f p.2).1 : ℝ)) continuous_const).isCompact

/-- **The half of** `Sⁿ × B` on which `⟨w, f(b)⟩ ≥ 0`. -/
def half : Set ((𝕊 n) × B) := {p | 0 ≤ inner ℝ p.1.1 (f p.2).1}

theorem continuous_inner_section :
    Continuous fun p : (𝕊 n) × B => (inner ℝ p.1.1 (f p.2).1 : ℝ) := by
  fun_prop

theorem isClosed_half : IsClosed (half f) :=
  isClosed_le continuous_const (continuous_inner_section f)

/-- The section `b ↦ (f(b), b)` of the half of `Sⁿ × B`. -/
def halfSection : C(B, half f) :=
  ⟨fun b => ⟨(f b, b), show (0 : ℝ) ≤ inner ℝ (f b).1 (f b).1 from real_inner_self_nonneg⟩,
    (f.continuous.prodMk continuous_id).subtype_mk _⟩

theorem segment_ne_zero (t : I) (p : half f) :
    (1 - t.1) • p.1.1.1 + t.1 • (f p.1.2).1 ≠ 0 := fun h => by
  have h₁ : ‖(f p.1.2).1‖ = 1 := mem_sphere_zero_iff_norm.1 (f p.1.2).2
  have h₂ := congrArg (fun v => (inner ℝ v (f p.1.2).1 : ℝ)) h
  simp only [inner_add_left, inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq, h₁,
    one_pow, mul_one, conj_trivial] at h₂
  have h₃ : (0 : ℝ) ≤ inner ℝ p.1.1.1 (f p.1.2).1 := p.2
  have h₄ := mul_nonneg (sub_nonneg.2 t.2.2) h₃
  have ht : t.1 = 0 := le_antisymm (by linarith) t.2.1
  rw [ht, sub_zero, one_smul, zero_smul, add_zero] at h
  have h₅ := mem_sphere_zero_iff_norm.1 p.1.1.2
  rw [h, norm_zero] at h₅
  exact zero_ne_one h₅

/-- **The half of** `Sⁿ × B` **contracts to the section**: the straight line homotopy, projected to
the sphere. -/
def halfHomotopy : (ContinuousMap.id (half f)).Homotopy
    ((halfSection f).comp ⟨fun p => p.1.2, by fun_prop⟩) where
  toFun q := ⟨(⟨(‖(1 - q.1.1) • q.2.1.1.1 + q.1.1 • (f q.2.1.2).1‖)⁻¹ •
      ((1 - q.1.1) • q.2.1.1.1 + q.1.1 • (f q.2.1.2).1), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (segment_ne_zero f q.1 q.2))]⟩, q.2.1.2), by
      have h₃ : (0 : ℝ) ≤ inner ℝ q.2.1.1.1 (f q.2.1.2).1 := q.2.2
      change (0 : ℝ) ≤ inner ℝ _ _
      rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (add_nonneg
        (mul_nonneg (sub_nonneg.2 q.1.2.2) h₃) (mul_nonneg q.1.2.1 real_inner_self_nonneg))⟩
  continuous_toFun := by
    have h : Continuous fun q : I × half f =>
        (1 - q.1.1) • q.2.1.1.1 + q.1.1 • (f q.2.1.2).1 := by fun_prop
    exact ((((h.norm.inv₀ fun q => norm_ne_zero_iff.2 (segment_ne_zero f q.1 q.2)).smul
      h).subtype_mk _).prodMk (by fun_prop)).subtype_mk _
  map_zero_left p := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change (‖(1 - (0 : ℝ)) • p.1.1.1 + (0 : ℝ) • (f p.1.2).1‖)⁻¹ •
      ((1 - (0 : ℝ)) • p.1.1.1 + (0 : ℝ) • (f p.1.2).1) = p.1.1.1
    rw [sub_zero, one_smul, zero_smul, add_zero, mem_sphere_zero_iff_norm.1 p.1.1.2, inv_one,
      one_smul]
  map_one_left p := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change (‖(1 - (1 : ℝ)) • p.1.1.1 + (1 : ℝ) • (f p.1.2).1‖)⁻¹ •
      ((1 - (1 : ℝ)) • p.1.1.1 + (1 : ℝ) • (f p.1.2).1) = (f p.1.2).1
    rw [sub_self, one_smul, zero_smul, zero_add, mem_sphere_zero_iff_norm.1 (f p.1.2).2, inv_one,
      one_smul]

/-- The opposite map `b ↦ - f(b)`. -/
def opposite : C(B, 𝕊 n) := ⟨fun b => -f b, continuous_neg.comp f.continuous⟩

theorem half_opposite : half (opposite f) = {p | inner ℝ p.1.1 (f p.2).1 ≤ 0} := by
  ext p
  change (0 : ℝ) ≤ inner ℝ p.1.1 (-(f p.2).1) ↔ _
  rw [inner_neg_right]
  exact neg_nonneg

theorem half_union : half f ∪ half (opposite f) = univ := by
  rw [half_opposite]
  exact eq_univ_of_forall fun p =>
    le_total (0 : ℝ) (inner ℝ p.1.1 (f p.2).1)

theorem mem_inter_iff (p : (𝕊 n) × B) :
    p ∈ half f ∩ half (opposite f) ↔ inner ℝ p.1.1 (f p.2).1 = 0 := by
  rw [half_opposite]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- The sphere bundle is the intersection of the two halves. -/
def interHomeomorph : OrthogonalSphereBundle f ≃ₜ ↥(half f ∩ half (opposite f)) :=
  (Homeomorph.refl _).subtype fun p => (mem_inter_iff f p).symm

/-- The projection of the sphere bundle to `B`. -/
def proj : C(OrthogonalSphereBundle f, B) :=
  ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

section Cohomology

theorem continuous_halfProj : Continuous fun p : half f => p.1.2 := by fun_prop

/-- The section `b ↦ (f(b), b)` of `Sⁿ × B → B`. -/
def graph : C(B, (𝕊 n) × B) := ⟨fun b => (f b, b), by fun_prop⟩

/-- The condition on the degree `i` that a class of `Ȟⁱ(Sⁿ × B; ℤ)` vanishes if its restrictions
to the graphs of `f` and of `- f` vanish. -/
def Detects (i : ℕ) : Prop := ∀ z : CohomologyGroup ℤ ((𝕊 n) × B) i,
  groupMap (R := ℤ) (graph f).continuous i z = 0 →
    groupMap (R := ℤ) (graph (opposite f)).continuous i z = 0 → z = 0

variable {i : ℕ}

theorem groupMap_halfSection (x : CohomologyGroup ℤ B i) :
    groupMap (R := ℤ) (halfSection f).continuous i (groupMap (R := ℤ) (continuous_halfProj f) i x) =
      x :=
  (groupMap_groupMap (R := ℤ) (halfSection f).continuous (continuous_halfProj f) continuous_id
    (fun _ => rfl) x).trans (groupMap_id (R := ℤ) continuous_id x)

variable [T2Space B] [CompactSpace B]

instance : CompactSpace (half f) := isCompact_iff_compactSpace.1 (isClosed_half f).isCompact

/-- Every class of the half of `Sⁿ × B` comes from its restriction to the section. -/
theorem groupMap_halfProj (a : CohomologyGroup ℤ (half f) i) :
    groupMap (R := ℤ) (continuous_halfProj f) i (groupMap (R := ℤ) (halfSection f).continuous i a) =
      a := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_eq_of_homotopy
    (k := .rel) (M := Smith.fieldCoeff.{0, 0} ℤ) (n := i) (halfHomotopy f) (A := ∅) (B := ∅)
    (fun _ _ h => h.elim) (empty_subset _) (empty_subset _))) a
  have h₁ := groupMap_groupMap (R := ℤ) (continuous_halfProj f) (halfSection f).continuous
    ((halfSection f).continuous.comp (continuous_halfProj f)) (fun _ => rfl) a
  exact h₁.trans (h.symm.trans (groupMap_id (R := ℤ) continuous_id a))

/-- The Mayer–Vietoris sequence, first exactness statement. -/
theorem eq_zero_of_restrict (z : CohomologyGroup ℤ ((𝕊 n) × B) i) :
    mvToProd ∅ (half f) (half (opposite f)) (Smith.fieldCoeff.{0, 0} ℤ) i z = 0 ↔
      groupMap (R := ℤ) (graph f).continuous i z = 0 ∧
        groupMap (R := ℤ) (graph (opposite f)).continuous i z = 0 := by
  have key : ∀ g : C(B, 𝕊 n), groupMap (R := ℤ) (continuous_subtype_val :
      Continuous (Subtype.val : half g → _)) i z = 0 ↔
        groupMap (R := ℤ) (graph g).continuous i z = 0 := fun g => by
    have h := groupMap_groupMap (R := ℤ) (halfSection g).continuous continuous_subtype_val
      (graph g).continuous (fun _ => rfl) z
    refine ⟨fun h₀ => by rw [← h, h₀, map_zero], fun h₀ => ?_⟩
    rw [← groupMap_halfProj g (groupMap _ i z), h, h₀, map_zero]
  exact Prod.ext_iff.trans (and_congr (key f) (key (opposite f)))

theorem exists_eq_sub (h : Detects f (i + 1))
    (z : cohomology PUnit.{1} ↥(half f ∩ half (opposite f)) (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} ℤ) i) :
    ∃ y, mvFromProd ∅ (half f) (half (opposite f)) (Smith.fieldCoeff.{0, 0} ℤ) i y = z := by
  have h₁ := exact_mvFromProd_mvConnecting isClosed_empty (isClosed_half f)
    (isClosed_half (opposite f)) (half_union f) (Smith.fieldCoeff.{0, 0} ℤ) i
  have h₂ := exact_mvConnecting_mvToProd isClosed_empty (isClosed_half f)
    (isClosed_half (opposite f)) (half_union f) (Smith.fieldCoeff.{0, 0} ℤ) i
  refine (h₁ z).1 ?_
  have h₃ := (eq_zero_of_restrict f _).1 (h₂.apply_apply_eq_zero z)
  exact h _ h₃.1 h₃.2

omit [T2Space B] [CompactSpace B] in
theorem continuous_interProj :
    Continuous fun p : ↥(half f ∩ half (opposite f)) => p.1.2 := by fun_prop

/-- The second map of the Mayer–Vietoris sequence in terms of classes of `B`. -/
theorem mvFromProd_eq (y : CohomologyGroup ℤ (half f) i × CohomologyGroup ℤ (half (opposite f)) i) :
    mvFromProd ∅ (half f) (half (opposite f)) (Smith.fieldCoeff.{0, 0} ℤ) i y =
      groupMap (R := ℤ) (continuous_interProj f) i
        (groupMap (R := ℤ) (halfSection f).continuous i y.1 -
          groupMap (R := ℤ) (halfSection (opposite f)).continuous i y.2) := by
  have h₁ := groupMap_groupMap (R := ℤ) (continuous_inclusion inter_subset_left)
    (continuous_halfProj f) (continuous_interProj f) (fun _ => rfl)
    (groupMap (R := ℤ) (halfSection f).continuous i y.1)
  have h₂ := groupMap_groupMap (R := ℤ) (continuous_inclusion inter_subset_right)
    (continuous_halfProj (opposite f)) (continuous_interProj f) (fun _ => rfl)
    (groupMap (R := ℤ) (halfSection (opposite f)).continuous i y.2)
  rw [groupMap_halfProj] at h₁ h₂
  rw [map_sub, ← h₁, ← h₂, sub_eq_add_neg]
  rfl

theorem surjective_interProj (h : Detects f (i + 1)) :
    Function.Surjective (groupMap (R := ℤ) (continuous_interProj f) i) := fun z => by
  obtain ⟨y, hy⟩ := exists_eq_sub f h z
  exact ⟨_, (mvFromProd_eq f y).symm.trans hy⟩

theorem injective_interProj (h : Function.Surjective (groupMap (R := ℤ)
    (continuous_snd : Continuous (Prod.snd : (𝕊 n) × B → B)) i)) :
    Function.Injective (groupMap (R := ℤ) (continuous_interProj f) i) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h₀ := exact_mvToProd_mvFromProd isClosed_empty (isClosed_half f)
    (isClosed_half (opposite f)) (half_union f) (Smith.fieldCoeff.{0, 0} ℤ) i
  have h₁ : mvFromProd ∅ (half f) (half (opposite f)) (Smith.fieldCoeff.{0, 0} ℤ) i
      (groupMap (R := ℤ) (continuous_halfProj f) i x, 0) = 0 := by
    rw [mvFromProd_eq, groupMap_halfSection, map_zero, sub_zero, hx]
  obtain ⟨w, hw⟩ := (h₀ _).1 h₁
  obtain ⟨y, rfl⟩ := h w
  have h₂ : ∀ g : C(B, 𝕊 n), groupMap (R := ℤ) (continuous_subtype_val :
      Continuous (Subtype.val : half g → _)) i (groupMap (R := ℤ) continuous_snd i y) =
        groupMap (R := ℤ) (continuous_halfProj g) i y := fun g =>
    groupMap_groupMap (R := ℤ) continuous_subtype_val continuous_snd (continuous_halfProj g)
      (fun _ => rfl) y
  have h₃ := (h₂ (opposite f)).symm.trans (congrArg Prod.snd hw)
  have h₄ := (h₂ f).symm.trans (congrArg Prod.fst hw)
  have hy : y = 0 := by
    rw [← groupMap_halfSection (opposite f) y, h₃]
    exact map_zero _
  rw [← groupMap_halfSection f x]
  refine (congrArg (groupMap (R := ℤ) (halfSection f).continuous i) h₄.symm).trans ?_
  rw [hy, map_zero, map_zero]

omit [T2Space B] [CompactSpace B] in
theorem groupMap_proj_eq (x : CohomologyGroup ℤ B i) : groupMap (R := ℤ) (proj f).continuous i x =
    groupMap (R := ℤ) (interHomeomorph f).continuous i
      (groupMap (R := ℤ) (continuous_interProj f) i x) :=
  (groupMap_groupMap (R := ℤ) (interHomeomorph f).continuous (continuous_interProj f)
    (proj f).continuous (fun _ => rfl) x).symm

theorem surjective_proj (h : Detects f (i + 1)) :
    Function.Surjective (groupMap (R := ℤ) (proj f).continuous i) := fun z => by
  obtain ⟨z, rfl⟩ := (bijective_groupMap_homeomorph (R := ℤ) (interHomeomorph f) i).2 z
  obtain ⟨x, rfl⟩ := surjective_interProj f h z
  exact ⟨x, groupMap_proj_eq f x⟩

/-- **The degrees in which the sphere bundle has the cohomology of the base**: if every class of
`Ȟⁱ(Sⁿ × B; ℤ)` comes from `B`, and a class of `Ȟⁱ⁺¹(Sⁿ × B; ℤ)` vanishes if it vanishes on the
graphs of `f` and `- f`, then the projection induces an isomorphism
`Ȟⁱ(B; ℤ) ≅ Ȟⁱ(OrthogonalSphereBundle f; ℤ)`. -/
theorem bijective_proj (h : Function.Surjective (groupMap (R := ℤ)
    (continuous_snd : Continuous (Prod.snd : (𝕊 n) × B → B)) i)) (h' : Detects f (i + 1)) :
    Function.Bijective (groupMap (R := ℤ) (proj f).continuous i) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, surjective_proj f h'⟩
  rw [groupMap_proj_eq] at hx
  refine (injective_iff_map_eq_zero _).1 (injective_interProj f h) x ?_
  exact (injective_iff_map_eq_zero _).1
    (bijective_groupMap_homeomorph (R := ℤ) (interHomeomorph f) i).1 _ hx

/-- **The degrees in which the base has no cohomology**: if `Ȟⁱ(B; ℤ) = Ȟⁱ⁺¹(B; ℤ) = 0`, then
`Ȟⁱ(OrthogonalSphereBundle f; ℤ) ≅ Ȟⁱ⁺¹(Sⁿ × B; ℤ)`, by the Mayer–Vietoris connecting map. -/
theorem nonempty_equiv [Subsingleton (CohomologyGroup ℤ B i)]
    [Subsingleton (CohomologyGroup ℤ B (i + 1))] :
    Nonempty (CohomologyGroup ℤ (OrthogonalSphereBundle f) i ≃ₗ[ℤ]
      CohomologyGroup ℤ ((𝕊 n) × B) (i + 1)) := by
  have h₁ := exact_mvFromProd_mvConnecting isClosed_empty (isClosed_half f)
    (isClosed_half (opposite f)) (half_union f) (Smith.fieldCoeff.{0, 0} ℤ) i
  have h₂ := exact_mvConnecting_mvToProd isClosed_empty (isClosed_half f)
    (isClosed_half (opposite f)) (half_union f) (Smith.fieldCoeff.{0, 0} ℤ) i
  refine ⟨(LinearEquiv.ofBijective _
    (bijective_groupMap_homeomorph (R := ℤ) (interHomeomorph f) i)).symm.trans
      (LinearEquiv.ofBijective (mvConnecting isClosed_empty (isClosed_half f)
        (isClosed_half (opposite f)) (half_union f) (Smith.fieldCoeff.{0, 0} ℤ) i).hom
          ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => (h₂ w).1 ?_⟩)⟩
  · obtain ⟨y, rfl⟩ := (h₁ z).1 hz
    rw [mvFromProd_eq, Subsingleton.elim (_ - _) (0 : CohomologyGroup ℤ B i), map_zero]
  · exact (eq_zero_of_restrict f w).2 ⟨Subsingleton.elim (α := CohomologyGroup ℤ B (i + 1)) _ _,
      Subsingleton.elim (α := CohomologyGroup ℤ B (i + 1)) _ _⟩

omit [T2Space B] [CompactSpace B] in
/-- For even `n ≥ 2` the opposite map induces the negative on the top group. -/
theorem groupMap_opposite (hn : n ≠ 0) (he : Even n) (s : CohomologyGroup ℤ (𝕊 n) n) :
    groupMap (R := ℤ) (opposite f).continuous n s = -groupMap (R := ℤ) f.continuous n s := by
  have h := groupMap_groupMap (R := ℤ) f.continuous (continuous_neg (G := 𝕊 n))
    (opposite f).continuous (fun _ => rfl) s
  rw [← h, groupMap_antipode hn, he.add_one.neg_one_pow, neg_one_smul, map_neg]

/-- **The class** `2 f^*(s)` **vanishes on the sphere bundle**, for even `n ≥ 2`: it is the Euler
class of the pullback of the tangent bundle of `Sⁿ`. -/
theorem two_smul_proj_eq_zero (hn : n ≠ 0) (he : Even n) (s : CohomologyGroup ℤ (𝕊 n) n) :
    (2 : ℤ) • groupMap (R := ℤ) (proj f).continuous n (groupMap (R := ℤ) f.continuous n s) = 0 := by
  have h₀ := exact_mvToProd_mvFromProd isClosed_empty (isClosed_half f)
    (isClosed_half (opposite f)) (half_union f) (Smith.fieldCoeff.{0, 0} ℤ) n
  have h₁ := h₀.apply_apply_eq_zero (groupMap (R := ℤ) continuous_fst n s)
  rw [mvFromProd_eq] at h₁
  have h₂ : ∀ g : C(B, 𝕊 n), groupMap (R := ℤ) (halfSection g).continuous n
      (groupMap (R := ℤ) continuous_subtype_val n (groupMap (R := ℤ)
        (continuous_fst : Continuous (Prod.fst : (𝕊 n) × B → _)) n s)) =
          groupMap (R := ℤ) g.continuous n s := fun g =>
    (groupMap_groupMap (R := ℤ) (halfSection g).continuous continuous_subtype_val
      (graph g).continuous (fun _ => rfl) _).trans
        (groupMap_groupMap (R := ℤ) (graph g).continuous continuous_fst g.continuous
          (fun _ => rfl) s)
  have h₃ := (congrArg (groupMap (R := ℤ) (continuous_interProj f) n)
    (congrArg₂ (· - ·) (h₂ f) (h₂ (opposite f)))).symm.trans h₁
  have h₄ := (congrArg (groupMap (R := ℤ) (interHomeomorph f).continuous n) h₃).trans (map_zero _)
  rw [← groupMap_proj_eq, groupMap_opposite f hn he, sub_neg_eq_add, map_add] at h₄
  exact (two_zsmul _).trans h₄

/-- **The degree** `n` **of the sphere bundle**: let `n ≥ 2` be even and let `f^*` be onto on
`Ȟⁿ( ; ℤ)`. If a class of `Ȟⁿ⁺¹(Sⁿ × B; ℤ)` vanishes as soon as it vanishes on the graphs of `f`
and `- f`, then `2 z = 0` for every `z ∈ Ȟⁿ(OrthogonalSphereBundle f; ℤ)`. -/
theorem two_smul_eq_zero (hn : n ≠ 0) (he : Even n)
    (hf : Function.Surjective (groupMap (R := ℤ) f.continuous n)) (h : Detects f (n + 1))
    (z : CohomologyGroup ℤ (OrthogonalSphereBundle f) n) : (2 : ℤ) • z = 0 := by
  obtain ⟨x, rfl⟩ := surjective_proj f h z
  obtain ⟨s, rfl⟩ := hf x
  exact two_smul_proj_eq_zero f hn he s

end Cohomology

end OrthogonalSphereBundle

end TopComb.Cech
