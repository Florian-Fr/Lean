module

public import EuclideanRips.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max

/-!
# Scale conventions for finite Rips complexes

Finite sets admit both strict and non-strict descriptions of the same Rips complex after
changing the scale. Positive homotheties identify the corresponding polyhedra. These are the
scale conventions of Definition 1.1 and Remark 1.4 of arXiv:1602.04131.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex
open TopComb ContinuousMap

namespace EuclideanRips

variable {E : Type*} [PseudoMetricSpace E]

/-- The non-strict finite Rips complex used in Remark 1.4 of arXiv:1602.04131. -/
def RipsLE (X : Finset E) (r : ℝ) : PreAbstractSimplicialComplex E where
  faces := {s | s.Nonempty ∧ s ⊆ X ∧ (s : Set E).Pairwise (fun x y => dist x y ≤ r)}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, hts.trans hs.2.1, hs.2.2.mono hts⟩⟩

@[simp] theorem mem_RipsLE {X s : Finset E} {r : ℝ} :
    s ∈ RipsLE X r ↔ s.Nonempty ∧ s ⊆ X ∧
      (s : Set E).Pairwise (fun x y => dist x y ≤ r) := Iff.rfl

private theorem finite_strict_cutoff (D : Finset ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s, 0 < s ∧ s < r ∧ ∀ d ∈ D, (d < r ↔ d ≤ s) := by
  classical
  let A := (insert 0 D).filter (fun d => d < r)
  have hzero : 0 ∈ A := by simp [A, hr]
  have hA : A.Nonempty := ⟨0, hzero⟩
  let m := A.max' hA
  have hm0 : 0 ≤ m := A.le_max' 0 hzero
  have hmr : m < r := (Finset.mem_filter.1 (A.max'_mem hA)).2
  refine ⟨(m + r) / 2, by linarith, by linarith, ?_⟩
  intro d hd
  constructor
  · intro hdr
    have hdA : d ∈ A := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hd, hdr⟩
    have hdm : d ≤ m := A.le_max' d hdA
    linarith
  · intro hds
    linarith

private theorem finite_closed_cutoff (D : Finset ℝ) (r : ℝ) :
    ∃ s, r < s ∧ ∀ d ∈ D, (d ≤ r ↔ d < s) := by
  classical
  let A := D.filter (fun d => r < d)
  by_cases hA : A.Nonempty
  · let m := A.min' hA
    have hrm : r < m := (Finset.mem_filter.1 (A.min'_mem hA)).2
    refine ⟨(r + m) / 2, by linarith, ?_⟩
    intro d hd
    constructor
    · intro hdr
      linarith
    · intro hds
      by_contra hdr
      have hdA : d ∈ A := Finset.mem_filter.2 ⟨hd, lt_of_not_ge hdr⟩
      have hmd : m ≤ d := A.min'_le d hdA
      linarith
  · refine ⟨r + 1, by linarith, ?_⟩
    intro d hd
    have hdr : d ≤ r := by
      by_contra h
      exact hA ⟨d, Finset.mem_filter.2 ⟨hd, lt_of_not_ge h⟩⟩
    exact ⟨fun _ => by linarith, fun _ => hdr⟩

/-- Remark 1.4 of arXiv:1602.04131: a finite strict Rips complex has a non-strict
description at a smaller positive scale. -/
theorem remark_1_4_strict (X : Finset E) {r : ℝ} (hr : 0 < r) :
    ∃ s, 0 < s ∧ s < r ∧ Rips X r = RipsLE X s := by
  classical
  let D := (X ×ˢ X).image (fun p => dist p.1 p.2)
  obtain ⟨s, hs0, hsr, hcut⟩ := finite_strict_cutoff D hr
  refine ⟨s, hs0, hsr, SetLike.ext fun σ => ?_⟩
  simp only [mem_Rips, mem_RipsLE]
  refine and_congr_right fun _ => and_congr_right fun hσ => ?_
  constructor
  · intro h x hx y hy hxy
    exact (hcut _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2
      ⟨hσ hx, hσ hy⟩, rfl⟩)).1 (h hx hy hxy)
  · intro h x hx y hy hxy
    exact (hcut _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2
      ⟨hσ hx, hσ hy⟩, rfl⟩)).2 (h hx hy hxy)

/-- Remark 1.4 of arXiv:1602.04131: a finite non-strict Rips complex has a strict
description at a larger scale. -/
theorem remark_1_4_closed (X : Finset E) (r : ℝ) :
    ∃ s, r < s ∧ RipsLE X r = Rips X s := by
  classical
  let D := (X ×ˢ X).image (fun p => dist p.1 p.2)
  obtain ⟨s, hrs, hcut⟩ := finite_closed_cutoff D r
  refine ⟨s, hrs, SetLike.ext fun σ => ?_⟩
  simp only [mem_Rips, mem_RipsLE]
  refine and_congr_right fun _ => and_congr_right fun hσ => ?_
  constructor
  · intro h x hx y hy hxy
    exact (hcut _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2
      ⟨hσ hx, hσ hy⟩, rfl⟩)).1 (h hx hy hxy)
  · intro h x hx y hy hxy
    exact (hcut _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2
      ⟨hσ hx, hσ hy⟩, rfl⟩)).2 (h hx hy hxy)

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Positive homothety preserves the finite Rips complex when the scale is multiplied by
the same factor, as in Definition 1.1 of arXiv:1602.04131. -/
theorem map_Rips_smul [DecidableEq V] (X : Finset V) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (Rips X r).map (fun x => c • x) = Rips (X.image (fun x => c • x)) (c * r) := by
  let e := LinearEquiv.smulOfNeZero ℝ V c (ne_of_gt hc)
  change (Rips X r).map e = Rips (X.image e) (c * r)
  have he : ∀ x y : V, dist (e x) (e y) = c * dist x y := by
    intro x y
    change dist (c • x) (c • y) = _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  apply SetLike.ext
  intro σ
  rw [mem_map_iff, mem_Rips]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨hτ.1.image _, Finset.image_subset_image hτ.2.1, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [he]
    exact mul_lt_mul_of_pos_left (hτ.2.2 ha hb (fun hab => hxy (congrArg e hab))) hc
  · rintro ⟨hσ, hσX, hdist⟩
    refine ⟨σ.image e.symm, ⟨hσ.image _, ?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hσX hy)
      simpa using hz
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      have hab : a ≠ b := fun hab => hxy (congrArg e.symm hab)
      have hd := hdist ha hb hab
      change dist a b < c * r at hd
      have hed := he (e.symm a) (e.symm b)
      simp only [LinearEquiv.apply_symm_apply] at hed
      rw [hed] at hd
      exact (mul_lt_mul_iff_right₀ hc).1 hd
    · ext x
      simp

/-- The normalization to scale one in Definition 1.1 of arXiv:1602.04131, as a
homeomorphism of finite Rips polyhedra. -/
def scaleHomeomorph [DecidableEq V] (X : Finset V) (r : ℝ) (hr : 0 < r) :
    Nerve.Poly (Rips X r) ≃ₜ
      Nerve.Poly (Rips (X.image (fun x => r⁻¹ • x)) 1) := by
  classical
  let e := LinearEquiv.smulOfNeZero ℝ V r⁻¹ (inv_ne_zero (ne_of_gt hr))
  refine (Nerve.relabelHomeomorph (Rips X r) e.toEmbedding).trans
    (Nerve.congrHomeomorph ?_)
  change (Rips X r).map (fun x => r⁻¹ • x) = _
  simpa [inv_mul_cancel₀ (ne_of_gt hr)] using map_Rips_smul X r (inv_pos.2 hr)

/-- Scale normalization for the homotopy type in Theorem II of arXiv:1602.04131. -/
theorem scale_homotopyEquiv [DecidableEq V] (X : Finset V) (r : ℝ) (hr : 0 < r) :
    Nonempty (Nerve.Poly (Rips X r) ≃ₕ
      Nerve.Poly (Rips (X.image (fun x => r⁻¹ • x)) 1)) :=
  ⟨(scaleHomeomorph X r hr).toHomotopyEquiv⟩

end Normed

end EuclideanRips
