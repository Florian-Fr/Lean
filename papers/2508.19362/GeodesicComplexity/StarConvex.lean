module

public import GeodesicComplexity.Unfolding
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

/-!
# Property `⋆` and its convexity (Definition 2.7, Lemma 2.5)

Let `f` be a path unfolding of a face path `F 0, …, F n`, `p ∈ F 0` and `q ∈ F n`. Property `⋆`
(Definition 2.7) is read in order along the segment `P` from `f(p)` to `f(q)` (`HasStar`): there
are parameters `0 = c₀ ≤ c₁ ≤ ⋯ ≤ c_{n+1} = 1` such that the piece of `P` between `c_i` and
`c_{i+1}` lies in `f(F_i)` and the breakpoint `c_{i+1}` lies on the image `f(F_i ∩ F_{i+1})` of
the common edge. The pieces cover `P`, so `P ⊆ img f` (condition (a)).

Lemma 2.5 (`lemma_2_5`): the set of `q ∈ F n` with `⋆` is convex. For `q = a q₁ + b q₂`, the
isometric embedding `f n` maps `q` to `a f(q₁) + b f(q₂)` (`TopComb.isometry_lineMap`). If `P₁`
and `P₂` have breakpoints `s` and `t`, the segment `P` meets the segment from `P₁(s)` to `P₂(t)`
at the parameter `τ = s t / (a t + b s)`, that is `1/τ = a/s + b/t`. This is monotone in `s` and
`t`, and the images of convex sets under the maps `f i` are convex, so these points are breakpoints
for `P`.
-/

open Set AffineMap TopComb

namespace GeodesicComplexity

variable {n : ℕ}

/-- The image `f_i(F_i ∩ F_j)` of the common points of two terms of a face path. -/
def edgeImage (F : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3)))
    (f : ∀ i, F i → EuclideanSpace ℝ (Fin 2)) (i j : Fin (n + 1)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  f i '' {x | (x : EuclideanSpace ℝ (Fin 3)) ∈ F j}

/-- **Definition 2.7** (property `⋆`, in order along the segment). For a path unfolding `f` of
`F 0, …, F n`, `p ∈ F 0` and `q ∈ F n`, the segment `t ↦ lineMap (f p) (f q) t` runs through
`f(F 0), …, f(F n)` in this order: for parameters `0 = c 0 ≤ ⋯ ≤ c (n + 1) = 1`, the piece
`[c i, c (i + 1)]` lies in `f(F i)`, and the breakpoint `c (i + 1)` lies on `f(F i ∩ F (i + 1))`. -/
def HasStar (F : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3)))
    (f : ∀ i, F i → EuclideanSpace ℝ (Fin 2)) (p : F 0) (q : F (Fin.last n)) : Prop :=
  ∃ c : Fin (n + 2) → ℝ, Monotone c ∧ c 0 = 0 ∧ c (Fin.last (n + 1)) = 1 ∧
    (∀ i : Fin (n + 1), ∀ t ∈ Icc (c i.castSucc) (c i.succ),
      lineMap (f 0 p) (f (Fin.last n) q) t ∈ range (f i)) ∧
    ∀ i j : Fin (n + 1), (j : ℕ) = i + 1 →
      lineMap (f 0 p) (f (Fin.last n) q) (c i.succ) ∈ edgeImage F f i j

/-- The image of a convex subset under an isometric embedding of a subset of `ℝ³` into `ℝ²` is
convex. -/
private theorem convex_image_isometry {s T : Set (EuclideanSpace ℝ (Fin 3))}
    {h : s → EuclideanSpace ℝ (Fin 2)} (hh : Isometry h) (hT : Convex ℝ T) (hTs : T ⊆ s) :
    Convex ℝ (h '' {x : s | (x : EuclideanSpace ℝ (Fin 3)) ∈ T}) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hw : a • (x : EuclideanSpace ℝ (Fin 3)) + b • (y : EuclideanSpace ℝ (Fin 3)) ∈ T :=
    hT hx hy ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine ⟨⟨_, hTs hw⟩, hw, ?_⟩
  rw [isometry_lineMap hh x y ⟨_, hTs hw⟩ ⟨hb, by linarith⟩ (by rw [lineMap_apply_module]),
    lineMap_apply_module]

/-- The parameter of the crossing point. -/
private noncomputable def crossParam (a b s t : ℝ) : ℝ := s * t / (a * t + b * s)

/-- The position of the crossing point on the segment from `P₁(s)` to `P₂(t)`. -/
private noncomputable def crossWeight (a b s t : ℝ) : ℝ := b * s / (a * t + b * s)

private theorem cross_eqs {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    crossParam a b s t * a = (1 - crossWeight a b s t) * s ∧
      crossParam a b s t * b = crossWeight a b s t * t ∧
      0 ≤ crossWeight a b s t ∧ crossWeight a b s t ≤ 1 := by
  unfold crossParam crossWeight
  rcases (add_nonneg (mul_nonneg ha.le ht) (mul_nonneg hb.le hs)).eq_or_lt with hD | hD
  · have h1 : a * t = 0 := by nlinarith [mul_nonneg ha.le ht, mul_nonneg hb.le hs]
    have h2 : b * s = 0 := by nlinarith [mul_nonneg ha.le ht, mul_nonneg hb.le hs]
    obtain rfl : t = 0 := (mul_eq_zero.1 h1).resolve_left ha.ne'
    obtain rfl : s = 0 := (mul_eq_zero.1 h2).resolve_left hb.ne'
    simp
  · have hD' := hD.ne'
    refine ⟨?_, ?_, by positivity, ?_⟩
    · rw [div_mul_eq_mul_div, one_sub_div hD', div_mul_eq_mul_div, div_left_inj₀ hD']
      ring
    · field_simp
    · rw [div_le_one hD]
      nlinarith [mul_nonneg ha.le ht]

private theorem crossParam_mono {a b s t s' t' : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hss : s ≤ s') (htt : t ≤ t') : crossParam a b s t ≤ crossParam a b s' t' := by
  unfold crossParam
  have hs' : 0 ≤ s' := hs.trans hss
  have ht' : 0 ≤ t' := ht.trans htt
  rcases (add_nonneg (mul_nonneg ha.le ht) (mul_nonneg hb.le hs)).eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    positivity
  · have hD' : 0 < a * t' + b * s' := by nlinarith
    rw [div_le_div_iff₀ hD hD']
    have h1 : 0 ≤ a * t * t' * (s' - s) :=
      mul_nonneg (mul_nonneg (mul_nonneg ha.le ht) ht') (sub_nonneg.2 hss)
    have h2 : 0 ≤ b * s * s' * (t' - t) :=
      mul_nonneg (mul_nonneg (mul_nonneg hb.le hs) hs') (sub_nonneg.2 htt)
    nlinarith

/-- The segment from `o` to `a z₁ + b z₂` meets the segment from `P₁(s)` to `P₂(t)` at the
parameter `crossParam a b s t`; so it lies in every convex set containing both points. -/
private theorem lineMap_crossParam_mem {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    {o z₁ z₂ : EuclideanSpace ℝ (Fin 2)} {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (h₁ : lineMap o z₁ s ∈ K)
    (h₂ : lineMap o z₂ t ∈ K) : lineMap o (a • z₁ + b • z₂) (crossParam a b s t) ∈ K := by
  obtain ⟨e₁, e₂, hμ0, hμ1⟩ := cross_eqs ha hb hs ht
  have heq : lineMap o (a • z₁ + b • z₂) (crossParam a b s t) =
      lineMap (lineMap o z₁ s) (lineMap o z₂ t) (crossWeight a b s t) := by
    simp only [lineMap_apply_module]
    linear_combination (norm := module) e₁ • (z₁ - o) + e₂ • (z₂ - o) +
      hab • (crossParam a b s t • o)
  rw [heq]
  exact hK.lineMap_mem h₁ h₂ ⟨hμ0, hμ1⟩

/-- **Lemma 2.5.** For a convex polyhedron `X`, a face path `F 0, …, F n`, a path unfolding `f`
and `p ∈ F 0`, the set of `q ∈ F n` with property `⋆` with respect to `p` is convex. -/
theorem lemma_2_5 {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : Convex.IsPolytope X)
    {F : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3))} (hF : IsFacePath X F)
    {f : ∀ i, F i → EuclideanSpace ℝ (Fin 2)} (hf : IsWalkUnfolding F f) (p : F 0) :
    Convex ℝ {q | ∃ hq : q ∈ F (Fin.last n), HasStar F f p ⟨q, hq⟩} := by
  obtain ⟨S, rfl⟩ := hX
  have hFc : ∀ i, Convex ℝ (F i) := fun i =>
    IsExposed.convex (hF.1.1 i).1 (convex_convexHull ℝ _)
  have hrange : ∀ i, Convex ℝ (range (f i)) := fun i => by
    have := convex_image_isometry (hf.1 i) (hFc i) subset_rfl
    rwa [show {x : F i | (x : EuclideanSpace ℝ (Fin 3)) ∈ F i} = univ from
      eq_univ_of_forall fun x => x.2, image_univ] at this
  have hedge : ∀ i j, Convex ℝ (edgeImage F f i j) := fun i j => by
    have := convex_image_isometry (hf.1 i) ((hFc i).inter (hFc j)) inter_subset_left
    rwa [show {x : F i | (x : EuclideanSpace ℝ (Fin 3)) ∈ F i ∩ F j} =
      {x : F i | (x : EuclideanSpace ℝ (Fin 3)) ∈ F j} from
      Set.ext fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩] at this
  rintro q₁ ⟨hq₁, c₁, hm₁, h0₁, h1₁, hr₁, he₁⟩ q₂ ⟨hq₂, c₂, hm₂, h0₂, h1₂, hr₂, he₂⟩ a b ha hb
    hab
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp only [zero_smul, one_smul, zero_add]
    exact ⟨hq₂, c₂, hm₂, h0₂, h1₂, hr₂, he₂⟩
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp only [zero_smul, one_smul, add_zero]
    exact ⟨hq₁, c₁, hm₁, h0₁, h1₁, hr₁, he₁⟩
  have hq : a • q₁ + b • q₂ ∈ F (Fin.last n) := hFc _ hq₁ hq₂ ha hb hab
  have hz : f (Fin.last n) ⟨_, hq⟩ =
      a • f (Fin.last n) ⟨q₁, hq₁⟩ + b • f (Fin.last n) ⟨q₂, hq₂⟩ := by
    obtain rfl : a = 1 - b := by linarith
    rw [isometry_lineMap (hf.1 _) ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ⟨_, hq⟩ ⟨hb, by linarith⟩
      (by rw [lineMap_apply_module]), lineMap_apply_module]
  have hc₁ : ∀ i, 0 ≤ c₁ i := fun i => h0₁ ▸ hm₁ (Fin.zero_le i)
  have hc₂ : ∀ i, 0 ≤ c₂ i := fun i => h0₂ ▸ hm₂ (Fin.zero_le i)
  have hmem : ∀ {K : Set (EuclideanSpace ℝ (Fin 2))}, Convex ℝ K → ∀ k : Fin (n + 2),
      lineMap (f 0 p) (f (Fin.last n) ⟨q₁, hq₁⟩) (c₁ k) ∈ K →
      lineMap (f 0 p) (f (Fin.last n) ⟨q₂, hq₂⟩) (c₂ k) ∈ K →
      lineMap (f 0 p) (f (Fin.last n) ⟨_, hq⟩) (crossParam a b (c₁ k) (c₂ k)) ∈ K :=
    fun hK k h₁ h₂ => hz ▸ lineMap_crossParam_mem hK ha' hb' hab (hc₁ k) (hc₂ k) h₁ h₂
  refine ⟨hq, fun k => crossParam a b (c₁ k) (c₂ k), fun k l hkl => ?_, ?_, ?_, ?_, ?_⟩
  · exact crossParam_mono ha' hb' (hc₁ k) (hc₂ k) (hm₁ hkl) (hm₂ hkl)
  · simp [h0₁, h0₂, crossParam]
  · simp only [h1₁, h1₂, crossParam, mul_one, hab, div_one]
  · intro i t ht
    have hle₁ := hm₁ (Fin.castSucc_le_succ i)
    have hle₂ := hm₂ (Fin.castSucc_le_succ i)
    have hl := hmem (hrange i) i.castSucc (hr₁ i _ ⟨le_rfl, hle₁⟩) (hr₂ i _ ⟨le_rfl, hle₂⟩)
    have hu := hmem (hrange i) i.succ (hr₁ i _ ⟨hle₁, le_rfl⟩) (hr₂ i _ ⟨hle₂, le_rfl⟩)
    have hpre := (hrange i).affine_preimage (lineMap (f 0 p) (f (Fin.last n) ⟨_, hq⟩))
    have hle : crossParam a b (c₁ i.castSucc) (c₂ i.castSucc) ≤
        crossParam a b (c₁ i.succ) (c₂ i.succ) :=
      crossParam_mono ha' hb' (hc₁ _) (hc₂ _) hle₁ hle₂
    exact hpre.segment_subset hl hu (by rwa [segment_eq_Icc hle])
  · intro i j hij
    exact hmem (hedge i j) i.succ (he₁ i j hij) (he₂ i j hij)

/-- The vertex test of Algorithm 1: if every point of `V ⊆ F n` has property `⋆`, so has every
point of the convex hull of `V` (by Lemma 2.5). -/
theorem hasStar_of_mem_convexHull {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : Convex.IsPolytope X) {F : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsFacePath X F) {f : ∀ i, F i → EuclideanSpace ℝ (Fin 2)} (hf : IsWalkUnfolding F f)
    (p : F 0) {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : ∀ q ∈ V, ∃ hq : q ∈ F (Fin.last n), HasStar F f p ⟨q, hq⟩) {q : _}
    (hq : q ∈ convexHull ℝ V) : ∃ hq : q ∈ F (Fin.last n), HasStar F f p ⟨q, hq⟩ :=
  convexHull_min (t := {q | ∃ hq : q ∈ F (Fin.last n), HasStar F f p ⟨q, hq⟩}) hV
    (lemma_2_5 hX hF hf p) hq

end GeodesicComplexity
