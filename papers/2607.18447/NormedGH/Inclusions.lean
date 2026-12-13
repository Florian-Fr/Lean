module

public import NormedGH.Jung
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

/-!
# Lemmas 5.2 and 5.3: Vietoris–Rips and Čech complexes

Section 5 of arXiv:2607.18447. For a metric space `Z` and `X ⊆ Z`, the ambient Čech complex
`Č(X; r)` is the vendored `AbstractSimplicialComplex.cechComplex X r` (a nonempty finite
`σ ⊆ X` is a face iff some `z ∈ Z` has `|zx| < r` for all `x ∈ σ`), and the Vietoris–Rips complex
`VR(X; r)` is `AbstractSimplicialComplex.vietorisRipsComplex X r` (a nonempty finite `σ` is a
face iff all distances in `σ` are `< r`).

* `lemma_5_2`: the Vietoris–Rips interleaving of Chazal, de Silva and Oudot. Maps `h : Y → X`
  and `g : X → Y` with `dis (h ∪ g⁻¹) < r` are simplicial maps
  `VR(Y; ε) → VR(X; r + ε)` and `VR(X; r + ε + ν) → VR(Y; 2r + ε + ν)` whose composite across the
  inclusion is contiguous to the inclusion `VR(Y; ε) → VR(Y; 2r + ε + ν)`. The proof follows the
  vendored `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_edistortion_lt`, with
  the maps `h` and `g` given.
* `lemma_5_3`: `VR(X; s) ⊆ Č(X; J(Z) s)` and `Č(X; r) ⊆ VR(X; 2r)`.
-/

@[expose] public section

open Metric Set AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)

namespace NormedGH

/-- **Lemma 5.3 of arXiv:2607.18447.** For a metric space `Z` with at least two points, a subset
`X ⊆ Z` and `s, r > 0`, every simplex of `VR(X; s)` is a simplex of `Č(X; J(Z) s)`, and every
simplex of `Č(X; r)` is a simplex of `VR(X; 2r)`. -/
theorem lemma_5_3 {Z : Type*} [MetricSpace Z] [Nontrivial Z] (X : Set Z) {s r : ℝ} (hs : 0 < s)
    (hr : 0 < r) :
    (vietorisRipsComplex X s hs).faces ⊆
        (cechComplex X (jungConst Z * s) (mul_pos jungConst_pos hs)).faces ∧
      (cechComplex X r hr).faces ⊆ (vietorisRipsComplex X (2 * r) (by positivity)).faces := by
  refine ⟨fun σ ⟨hσ, hdist⟩ ↦ ⟨hσ, ?_⟩, fun σ ⟨hσ, z, hz⟩ ↦ ⟨hσ, fun x hx y hy ↦ ?_⟩⟩
  · -- `F = σ` as a subset of `Z`: its diameter is `< s`, so its radius is `< J(Z) s`.
    set F : Set Z := (↑) '' (σ : Set X)
    obtain ⟨p, hp, hmax⟩ :=
      Finset.exists_max_image (σ ×ˢ σ) (fun p : X × X ↦ dist p.1 p.2) (hσ.product hσ)
    have hp' := Finset.mem_product.1 hp
    have hFb : Bornology.IsBounded F := (σ.finite_toSet.image _).isBounded
    have hdiam : diam F < s := by
      refine lt_of_le_of_lt (diam_le_of_forall_dist_le dist_nonneg ?_) (hdist _ hp'.1 _ hp'.2)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hmax (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)
    have hJ := jungConst_pos (Z := Z)
    have hR : chebyshevRadius F < ENNReal.ofReal (jungConst Z * s) :=
      (chebyshevRadius_le_jungConst_mul_diam hFb (hσ.to_set.image _) |>.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (mul_lt_mul_of_pos_left hdiam hJ)))
    obtain ⟨z, -, hz⟩ := exists_forall_dist_lt_of_relChebyshevRadius_lt hR
    exact ⟨z, fun x hx ↦ by rw [dist_comm]; exact hz _ ⟨x, hx, rfl⟩⟩
  · calc dist x y = dist (x : Z) y := rfl
      _ ≤ dist z x + dist z y := dist_triangle_left _ _ _
      _ < r + r := add_lt_add (hz x hx) (hz y hy)
      _ = 2 * r := by ring

/-- **Lemma 5.2 of arXiv:2607.18447** (Chazal, de Silva and Oudot). Let `r > 2 d_GH(X, Y)` and
let `h : Y → X`, `g : X → Y` be maps such that the correspondence `R = h ∪ g⁻¹ ⊆ Y × X` has
`dis R < r`. Then for `ε > 0` and `ν ≥ 0`, `h` and `g` are the vertex maps of simplicial maps
`h̄ : VR(Y; ε) → VR(X; r + ε)` and `ḡ : VR(X; r + ε + ν) → VR(Y; 2r + ε + ν)`, and
`ḡ ∘ ι_ν ∘ h̄` is contiguous to the inclusion `VR(Y; ε) → VR(Y; 2r + ε + ν)`. -/
theorem lemma_5_2 {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [DecidableEq X]
    [DecidableEq Y] {r : ℝ} (hr0 : 0 < r)
    (_hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r) (h : Y → X) (g : X → Y)
    (hR : edistortion ({p : Y × X | p.2 = h p.1} ∪ {p | p.1 = g p.2}) < ENNReal.ofReal r)
    {ε ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν) :
    ∃ (hBar : SimplicialMap (vietorisRipsComplex Y ε hε).toPreAbstractSimplicialComplex
        (vietorisRipsComplex X (r + ε) (by positivity)).toPreAbstractSimplicialComplex)
      (gBar : SimplicialMap
        (vietorisRipsComplex X (r + ε + ν) (by positivity)).toPreAbstractSimplicialComplex
        (vietorisRipsComplex Y (2 * r + ε + ν) (by positivity)).toPreAbstractSimplicialComplex),
      ⇑hBar = h ∧ ⇑gBar = g ∧
      AreContiguous
        (gBar.comp ((vietorisRipsInclusion X (r₁ := r + ε) (r₂ := r + ε + ν)
          (by positivity) (by positivity) (by linarith)).comp hBar))
        (vietorisRipsInclusion Y (r₁ := ε) (r₂ := 2 * r + ε + ν) hε (by positivity)
          (by linarith)) := by
  set R : Set (Y × X) := {p : Y × X | p.2 = h p.1} ∪ {p | p.1 = g p.2}
  have hdist_lt : ∀ {p q : Y × X}, p ∈ R → q ∈ R → |dist p.1 q.1 - dist p.2 q.2| < r :=
    fun {p q} hp hq ↦ (ENNReal.ofReal_lt_ofReal_iff hr0).1 (calc
      ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2|
        = edist (dist p.1 q.1) (dist p.2 q.2) := by rw [edist_dist, Real.dist_eq]
      _ ≤ edistortion R := edist_dist_le_edistortion hp hq
      _ < ENNReal.ofReal r := hR)
  have hh : ∀ y : Y, ((y, h y) : Y × X) ∈ R := fun y ↦ Or.inl rfl
  have hg : ∀ x : X, ((g x, x) : Y × X) ∈ R := fun x ↦ Or.inr rfl
  let hBar : SimplicialMap (vietorisRipsComplex Y ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex X (r + ε) (by positivity)).toPreAbstractSimplicialComplex :=
    ⟨h, fun σ hσ ↦ ⟨hσ.1.image h, fun _ hx _ hy ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 hy
      linarith [(abs_lt.1 (hdist_lt (hh y₁) (hh y₂))).1, hσ.2 y₁ hy₁ y₂ hy₂]⟩⟩
  let gBar : SimplicialMap
      (vietorisRipsComplex X (r + ε + ν) (by positivity)).toPreAbstractSimplicialComplex
      (vietorisRipsComplex Y (2 * r + ε + ν) (by positivity)).toPreAbstractSimplicialComplex :=
    ⟨g, fun τ hτ ↦ ⟨hτ.1.image g, fun _ hx _ hy ↦ by
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 hy
      linarith [(abs_lt.1 (hdist_lt (hg x₁) (hg x₂))).2, hτ.2 x₁ hx₁ x₂ hx₂]⟩⟩
  let inclX := vietorisRipsInclusion X (r₁ := r + ε) (r₂ := r + ε + ν)
    (by positivity) (by positivity) (by linarith)
  let inclY := vietorisRipsInclusion Y (r₁ := ε) (r₂ := 2 * r + ε + ν) hε (by positivity)
    (by linarith)
  refine ⟨hBar, gBar, rfl, rfl, fun σ hσ ↦ ⟨(hσ.1.image _).mono Finset.subset_union_left, ?_⟩⟩
  have hmem : ∀ {u : Y}, u ∈ σ.image (gBar.comp (inclX.comp hBar)) ∪ σ.image inclY →
      (∃ y ∈ σ, u = g (h y)) ∨ u ∈ σ := fun {u} hu ↦ by
    rcases Finset.mem_union.1 hu with huL | huR
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 huL
      refine Or.inl ⟨y, hy, ?_⟩
      simp only [SimplicialMap.comp_apply, inclX, vietorisRipsInclusion_apply]; rfl
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 huR
      exact Or.inr (by simpa [inclY] using hy)
  -- `|y, g(h(y'))| ≤ |h(y), h(y')| + r ≤ |y y'| + 2r` through the pairs `(y, h y)`,
  -- `(g (h y'), h y')` of `R`.
  intro u hu v hv
  rcases hmem hu with ⟨y₁, hy₁, rfl⟩ | huσ <;> rcases hmem hv with ⟨y₂, hy₂, rfl⟩ | hvσ
  · linarith [(abs_lt.1 (hdist_lt (hh y₁) (hh y₂))).1,
      (abs_lt.1 (hdist_lt (hg (h y₁)) (hg (h y₂)))).2, hσ.2 y₁ hy₁ y₂ hy₂]
  · linarith [(abs_lt.1 (hdist_lt (hh y₁) (hh v))).1,
      (abs_lt.1 (hdist_lt (hg (h y₁)) (hh v))).2, hσ.2 y₁ hy₁ v hvσ]
  · rw [dist_comm]
    linarith [(abs_lt.1 (hdist_lt (hh y₂) (hh u))).1,
      (abs_lt.1 (hdist_lt (hg (h y₂)) (hh u))).2, hσ.2 y₂ hy₂ u huσ]
  · linarith [hσ.2 u huσ v hvσ]

end NormedGH
