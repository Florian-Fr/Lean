module

public import EuclideanRips.Basic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Shadows and the projection

Definition 1.2 of arXiv:1602.04131: the shadow `S(X; r)` of a finite set `X` in a real normed
space is the union of the convex hulls of the faces of `R(X; r)`. It is the image of the
projection `p : |R(X; r)| → E`, which sends a vertex to its point and is linear on simplices
(`range_proj`, `continuous_proj`); in dimension `n` faces with at most `n + 1` points suffice
(`shadow_eq_biUnion_card_le`, equation (1.1)).

Notation 2.1 (`starPts X v = X^v`, `linkPts X v = X_v`) and Lemma 2.2: the star `R(X^v)` and its
shadow `S(X^v)` are contractible.
-/

@[expose] public section

noncomputable section

open Set TopComb

namespace EuclideanRips

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Shadows -/

/-- Definition 1.2 of arXiv:1602.04131: the shadow `S(X; r)`, the union of the convex hulls of
the faces of the Rips complex `R(X; r)`. -/
def shadow (X : Finset E) (r : ℝ) : Set E :=
  ⋃ s ∈ Rips X r, convexHull ℝ (s : Set E)

theorem mem_shadow {X : Finset E} {r : ℝ} {x : E} :
    x ∈ shadow X r ↔ ∃ s ∈ Rips X r, x ∈ convexHull ℝ (s : Set E) := by
  simp only [shadow, mem_iUnion, exists_prop]

theorem convexHull_subset_shadow {X s : Finset E} {r : ℝ} (hs : s ∈ Rips X r) :
    convexHull ℝ (s : Set E) ⊆ shadow X r :=
  fun _ hx => mem_shadow.2 ⟨s, hs, hx⟩

theorem mem_shadow_of_mem {X : Finset E} {r : ℝ} {x : E} (hx : x ∈ X) : x ∈ shadow X r :=
  convexHull_subset_shadow (singleton_mem_Rips.2 hx) (by simp)

theorem shadow_mono {X Y : Finset E} (h : X ⊆ Y) (r : ℝ) : shadow X r ⊆ shadow Y r := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_shadow.1 hx
  exact mem_shadow.2 ⟨s, Rips_mono h r hs, hxs⟩

/-- Shadows of intersections: `S(X ∩ Y) ⊆ S(X) ∩ S(Y)` (Section 2). -/
theorem shadow_inter_subset [DecidableEq E] (X Y : Finset E) (r : ℝ) :
    shadow (X ∩ Y) r ⊆ shadow X r ∩ shadow Y r :=
  subset_inter (shadow_mono Finset.inter_subset_left r)
    (shadow_mono Finset.inter_subset_right r)

omit [NormedSpace ℝ E] in
/-- A nonempty subset of a face is a face. -/
theorem mem_Rips_of_subset {X s t : Finset E} {r : ℝ} (hs : s ∈ Rips X r) (hts : t ⊆ s)
    (ht : t.Nonempty) : t ∈ Rips X r :=
  ⟨ht, hts.trans hs.2.1, hs.2.2.mono hts⟩

/-- Equation (1.1) of arXiv:1602.04131 in membership form: in dimension `n`, a point of the
shadow lies in the convex hull of a face with at most `n + 1` points. -/
theorem mem_shadow_iff_card_le [FiniteDimensional ℝ E] {X : Finset E} {r : ℝ} {x : E} :
    x ∈ shadow X r ↔ ∃ s ∈ Rips X r, s.card ≤ Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (s : Set E) := by
  refine ⟨fun hx => ?_, fun ⟨s, hs, _, hxs⟩ => mem_shadow.2 ⟨s, hs, hxs⟩⟩
  obtain ⟨s, hs, hxs⟩ := mem_shadow.1 hx
  rw [convexHull_eq_union] at hxs
  simp only [mem_iUnion, exists_prop] at hxs
  obtain ⟨t, hts, hind, hxt⟩ := hxs
  have hne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp at hxt
    · exact h
  refine ⟨t, mem_Rips_of_subset hs (by exact_mod_cast hts) hne, ?_, hxt⟩
  have hind' : AffineIndependent ℝ ((↑) : t → E) := hind
  have h1 := AffineIndependent.card_le_finrank_succ hind'
  have h2 : Module.finrank ℝ (vectorSpan ℝ (range ((↑) : t → E))) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  simp only [Fintype.card_coe] at h1
  omega

/-- Equation (1.1) of arXiv:1602.04131: in dimension `n`, the shadow is the union of the convex
hulls of the faces with at most `n + 1` points. -/
theorem shadow_eq_biUnion_card_le [FiniteDimensional ℝ E] (X : Finset E) (r : ℝ) :
    shadow X r = ⋃ s ∈ Rips X r, ⋃ (_ : s.card ≤ Module.finrank ℝ E + 1),
      convexHull ℝ (s : Set E) := by
  ext x
  rw [mem_shadow_iff_card_le]
  simp only [mem_iUnion, exists_prop]

/-! ### The projection -/

/-- Definition 1.2 of arXiv:1602.04131: the projection `p : |R(X; r)| → E`, which sends a point
with barycentric coordinates `(x_v)` to `∑ x_v • v`. -/
def proj (X : Finset E) (r : ℝ) (x : Nerve.Poly (Rips X r)) : E :=
  Finsupp.linearCombination ℝ id x.1.1

theorem proj_eq_sum (X : Finset E) (r : ℝ) (x : Nerve.Poly (Rips X r)) :
    proj X r x = ∑ v ∈ X, x.1.1 v • v := by
  rw [proj, Finsupp.linearCombination_apply, Finsupp.sum]
  have hsub : x.1.1.support ⊆ X := (show x.1.1.support ∈ Rips X r from x.2).2.1
  refine Finset.sum_subset hsub fun v _ hv => ?_
  simp [Finsupp.notMem_support_iff.1 hv]

/-- The projection is continuous. -/
theorem continuous_proj (X : Finset E) (r : ℝ) : Continuous (proj X r) := by
  have h : proj X r = fun x => ∑ v ∈ X, x.1.1 v • v := funext (proj_eq_sum X r)
  rw [h]
  refine continuous_finsetSum _ fun v _ => Continuous.smul ?_ continuous_const
  exact (continuous_apply v).comp
    ((AbstractSimplicialComplex.continuous_realization_coe _).comp continuous_subtype_val)

/-- Definition 1.2 of arXiv:1602.04131: the shadow is the image of the projection. -/
theorem range_proj (X : Finset E) (r : ℝ) : range (proj X r) = shadow X r := by
  classical
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x.1.1.support ∈ Rips X r := x.2
    refine convexHull_subset_shadow hx ?_
    rw [proj, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (convex_convexHull ℝ _).sum_mem
      (fun v _ => AbstractSimplicialComplex.Realization.nonneg _ x.1 v) ?_
      (fun v hv => subset_convexHull ℝ _ (by simpa using hv))
    simpa [Finsupp.sum] using AbstractSimplicialComplex.Realization.sum_eq_one _ x.1
  · intro hz
    obtain ⟨s, hs, hzs⟩ := mem_shadow.1 hz
    let φ : (E →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ id
    have himg : φ '' ((s.image fun v => Finsupp.single v (1 : ℝ) : Finset (E →₀ ℝ)) : Set _) =
        (s : Set E) := by
      ext y
      simp [φ]
    rw [← himg, ← LinearMap.image_convexHull] at hzs
    obtain ⟨f, hf, rfl⟩ := hzs
    have hfK : f ∈ (AbstractSimplicialComplex.standardGeometricComplex
        (⊤ : AbstractSimplicialComplex E)).space :=
      AbstractSimplicialComplex.mem_realization_iff.2 ⟨s, hs.1, hf⟩
    let y : (⊤ : AbstractSimplicialComplex E).Realization := ⟨f, hfK⟩
    have hsupp : f.support ⊆ s :=
      AbstractSimplicialComplex.StandardSimplex.support_subset ⟨f, hf⟩
    have hy : y ∈ poly ⊤ (Rips X r) :=
      mem_Rips_of_subset hs hsupp
        (TauCeti.AbstractSimplicialComplex.mem_top_iff.1
          (AbstractSimplicialComplex.support_mem _ y))
    exact ⟨⟨y, hy⟩, rfl⟩

/-! ### Notation 2.1 and Lemma 2.2 -/

variable [DecidableEq E]

/-- Notation 2.1 of arXiv:1602.04131: `X^v = X ∩ B(v, 1)`, the vertex set of the star of `v`. -/
def starPts (X : Finset E) (v : E) : Finset E :=
  X.filter fun x => dist x v < 1

/-- Notation 2.1 of arXiv:1602.04131: `X_v = (X − v) ∩ B(v, 1)`, the vertex set of the link
of `v`. -/
def linkPts (X : Finset E) (v : E) : Finset E :=
  (X.erase v).filter fun x => dist x v < 1

omit [NormedSpace ℝ E] [DecidableEq E] in
@[simp] theorem mem_starPts {X : Finset E} {v x : E} :
    x ∈ starPts X v ↔ x ∈ X ∧ dist x v < 1 :=
  Finset.mem_filter

omit [NormedSpace ℝ E] in
@[simp] theorem mem_linkPts {X : Finset E} {v x : E} :
    x ∈ linkPts X v ↔ x ≠ v ∧ x ∈ X ∧ dist x v < 1 := by
  simp [linkPts, and_assoc]

omit [NormedSpace ℝ E] in
/-- Notation 2.1: `X^v = X_v ∪ {v}`. -/
theorem starPts_eq_insert {X : Finset E} {v : E} (hv : v ∈ X) :
    starPts X v = insert v (linkPts X v) := by
  ext x
  by_cases hx : x = v
  · subst hx
    simp [hv]
  · simp [hx]

omit [NormedSpace ℝ E] in
/-- Section 2: `X^v ∩ (X − v) = X_v`. -/
theorem starPts_inter_erase (X : Finset E) (v : E) :
    starPts X v ∩ X.erase v = linkPts X v := by
  ext x
  simp only [Finset.mem_inter, mem_starPts, Finset.mem_erase, mem_linkPts]
  tauto

omit [NormedSpace ℝ E] in
/-- Section 2: `X = X^v ∪ (X − v)`. -/
theorem starPts_union_erase {X : Finset E} {v : E} (hv : v ∈ X) :
    starPts X v ∪ X.erase v = X := by
  ext x
  by_cases hx : x = v
  · subst hx
    simp [hv]
  · simp only [Finset.mem_union, mem_starPts, Finset.mem_erase, ne_eq, hx, not_false_eq_true,
      true_and]
    tauto

/-- The shadow of `X^v` is star-shaped about `v`. -/
theorem starConvex_shadow_starPts {X : Finset E} {v : E} (hv : v ∈ X) :
    StarConvex ℝ v (shadow (starPts X v) 1) := by
  rw [starConvex_iff_segment_subset]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_shadow.1 hx
  have hvs : v ∈ starPts X v := mem_starPts.2 ⟨hv, by simp⟩
  have hins : insert v s ∈ Rips (starPts X v) 1 := by
    rw [mem_Rips_iff one_pos] at hs ⊢
    refine ⟨Finset.insert_nonempty _ _, Finset.insert_subset hvs hs.2.1, ?_⟩
    have hnear : ∀ y ∈ s, dist y v < 1 := fun y hy => (mem_starPts.1 (hs.2.1 hy)).2
    intro a ha b hb
    rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
    · rw [h1, h2, dist_self]
      exact one_pos
    · rw [h1, dist_comm]
      exact hnear b h2
    · rw [h2]
      exact hnear a h1
    · exact hs.2.2 a h1 b h2
  refine (Convex.segment_subset (convex_convexHull ℝ _) ?_ ?_).trans
    (convexHull_subset_shadow hins)
  · exact subset_convexHull ℝ _ (by simp)
  · exact convexHull_mono (by simp) hxs

/-- Lemma 2.2 of arXiv:1602.04131: for `v ∈ X`, the Rips complex `R(X^v)` and the shadow
`S(X^v)` are contractible. -/
theorem lemma_2_2 (X : Finset E) {v : E} (hv : v ∈ X) :
    ContractibleSpace (Nerve.Poly (Rips (starPts X v) 1)) ∧
      ContractibleSpace (shadow (starPts X v) 1) := by
  have hvs : v ∈ starPts X v := mem_starPts.2 ⟨hv, by simp⟩
  refine ⟨contractible_Rips_of_apex hvs fun x hx _ => (mem_starPts.1 hx).2, ?_⟩
  exact (starConvex_shadow_starPts hv).contractibleSpace ⟨v, mem_shadow_of_mem hvs⟩

end EuclideanRips
