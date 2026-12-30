module

public import TopComb.MetricThickening.Complex
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-!
# Metric thickenings: Section 3 and Main Theorem (1) of arXiv:1706.04876

M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via optimal transport*. The metric
thickening `K^m` of a simplicial complex `K` on a metric space `X` is the library's
`TopComb.ComplexThickening K`: finitely supported probability laws on `X` whose support is a face
of `K`, with the first Wasserstein metric (Definitions 2.1, 3.1 and 3.5). The Vietoris–Rips and
Čech complexes for both conventions are `TopComb.vietorisRipsLt`, `TopComb.vietorisRipsLe`,
`TopComb.cechLt` and `TopComb.cechLe`, and `X` is an `r`-thickening of `Z` in the sense of Gromov
when `TopComb.IsRThickening r f` holds for an isometric embedding `f`.

This file contains Lemma 3.6 (`lemma_3_6`), the `r`- and `2r`-thickening properties of the
Vietoris–Rips and Čech thickenings stated after it, Lemma 3.7 (`lemma_3_7`) with the example
before it, Lemma 3.9 (`lemma_3_9`) with its distance estimate, the conventions
`VR^m_<(X; 0) = ∅` and `VR^m_≤(X; 0) = X` after Definition 3.1, and Main Theorem (1)
(`main_theorem_1_lt`, `main_theorem_1_le`). It also contains the homotopy equivalence of a
retraction `g : K^m → X` of the Dirac embedding through the linear homotopy of Lemma 3.9
(`retractionHomotopyEquiv`), used for Remark 4.3 and Proposition 5.3.
-/

noncomputable section

open TopComb Metric

namespace TopComb.CriticalSphere

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The Dirac embedding `x ↦ δ_x` of `X` into the metric thickening `K^m`. -/
abbrev diracEmb (K : AbstractSimplicialComplex X) : X → ComplexThickening K :=
  ComplexThickening.diracMap fun x => K.singleton_mem x

/-- **Lemma 3.6** of arXiv:1706.04876: if every simplex of `K` has diameter at most `r ≥ 0`, then
`K^m` is an `r`-thickening of `X`; in particular `d_GH(X, K^m) ≤ r`. -/
theorem lemma_3_6 (K : AbstractSimplicialComplex X) {r : ℝ} (_hr : 0 ≤ r)
    (hK : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r) :
    IsRThickening r (diracEmb K) ∧
      correspondenceEGHDist X (ComplexThickening K) ≤ ENNReal.ofReal r := by
  have h := ComplexThickening.isRThickening_diracMap (fun x => K.singleton_mem x) hK
  exact ⟨h, h.correspondenceEGHDist_le⟩

/-- `VR^m_<(X; r)` is a metric `r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
theorem isRThickening_vietorisRipsLt {r : ℝ} (hr : 0 < r) :
    IsRThickening r (ComplexThickening.diracMap (singleton_mem_vietorisRipsLt (X := X) hr)) :=
  ComplexThickening.isRThickening_diracMap _ fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ

/-- `VR^m_≤(X; r)` is a metric `r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
theorem isRThickening_vietorisRipsLe {r : ℝ} (hr : 0 ≤ r) :
    IsRThickening r (ComplexThickening.diracMap (singleton_mem_vietorisRipsLe (X := X) hr)) :=
  ComplexThickening.isRThickening_diracMap _ fun _ hσ => hσ.2

/-- `Č^m_<(X; r)` is a metric `2r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
theorem isRThickening_cechLt {r : ℝ} (hr : 0 < r) :
    IsRThickening (2 * r) (ComplexThickening.diracMap (singleton_mem_cechLt (X := X) hr)) :=
  ComplexThickening.isRThickening_diracMap _ fun _ hσ => dist_le_of_mem_cechLt hσ

/-- `Č^m_≤(X; r)` is a metric `2r`-thickening (the remark after Lemma 3.6 of arXiv:1706.04876). -/
theorem isRThickening_cechLe {r : ℝ} (hr : 0 < r) :
    IsRThickening (2 * r) (ComplexThickening.diracMap (singleton_mem_cechLe (X := X) hr)) :=
  ComplexThickening.isRThickening_diracMap _ fun _ hσ => dist_le_of_mem_cechLe hσ

/-- **Main Theorem (1)** of arXiv:1706.04876, convention `<`: for `r > 0`, `VR^m_<(X; r)` is an
`r`-thickening of `X`; in particular `d_GH(X, VR^m_<(X; r)) ≤ r`. -/
theorem main_theorem_1_lt {r : ℝ} (hr : 0 < r) :
    IsRThickening r (ComplexThickening.diracMap (singleton_mem_vietorisRipsLt (X := X) hr)) ∧
      correspondenceEGHDist X (ComplexThickening (vietorisRipsLt X r)) ≤ ENNReal.ofReal r :=
  ⟨isRThickening_vietorisRipsLt hr, (isRThickening_vietorisRipsLt hr).correspondenceEGHDist_le⟩

/-- **Main Theorem (1)** of arXiv:1706.04876, convention `≤`: for `r > 0`, `VR^m_≤(X; r)` is an
`r`-thickening of `X`; in particular `d_GH(X, VR^m_≤(X; r)) ≤ r`. -/
theorem main_theorem_1_le {r : ℝ} (hr : 0 < r) :
    IsRThickening r
        (ComplexThickening.diracMap (singleton_mem_vietorisRipsLe (X := X) hr.le)) ∧
      correspondenceEGHDist X (ComplexThickening (vietorisRipsLe X r)) ≤ ENNReal.ofReal r :=
  ⟨isRThickening_vietorisRipsLe hr.le,
    (isRThickening_vietorisRipsLe hr.le).correspondenceEGHDist_le⟩

/-- The convention after Definition 3.1 of arXiv:1706.04876: `VR^m_<(X; 0)` is empty. -/
theorem vietorisRipsLt_zero_isEmpty : IsEmpty (ComplexThickening (vietorisRipsLt X 0)) :=
  isEmpty_vietorisRipsLt le_rfl

/-- The convention after Definition 3.1 of arXiv:1706.04876: `VR^m_≤(X; 0)` is `X` as a metric
space, through the Dirac embedding. -/
def vietorisRipsLeZeroIsometryEquiv : X ≃ᵢ ComplexThickening (vietorisRipsLe X 0) :=
  TopComb.vietorisRipsLeZeroIsometryEquiv

/-- The example before Lemma 3.7 of arXiv:1706.04876: a map with `d(x, x') ≤ r ⇒
d(f(x), f(x')) ≤ r` sends simplices of `VR_≤(X; r)` to simplices of `VR_≤(Y; r)`, so it induces a
map `VR^m_≤(X; r) → VR^m_≤(Y; r)`. -/
theorem image_mem_vietorisRipsLe [DecidableEq Y] {r : ℝ} {f : X → Y}
    (hf : ∀ x x', dist x x' ≤ r → dist (f x) (f x') ≤ r) :
    ∀ σ ∈ vietorisRipsLe X r, σ.image f ∈ vietorisRipsLe Y r := by
  rintro σ ⟨hσ, hd⟩
  refine ⟨hσ.image f, fun y hy y' hy' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
  exact hf x x' (hd x hx x' hx')

/-- **Lemma 3.7** of arXiv:1706.04876: if a `c`-Lipschitz map `f : X → Y` sends simplices of `K`
to simplices of `L`, then the induced map `K^m → L^m`, `Σ λᵢ xᵢ ↦ Σ λᵢ f(xᵢ)`, is
`c`-Lipschitz. -/
theorem lemma_3_7 {K : AbstractSimplicialComplex X} {L : AbstractSimplicialComplex Y}
    [DecidableEq Y] {c : NNReal} {f : X → Y} (hf : LipschitzWith c f)
    (hσ : ∀ σ ∈ K, σ.image f ∈ L) : LipschitzWith c (ComplexThickening.map f hσ) :=
  ComplexThickening.lipschitzWith_map hf hσ

/-- The estimate in the proof of Lemma 3.9 of arXiv:1706.04876:
`d((1 − t)μ + tν, (1 − t')μ' + t'ν') ≤ max {d(μ, μ'), d(ν, ν')} + |t' − t| d(μ', ν')`. -/
theorem lemma_3_9_dist_le (t t' : unitInterval) (μ ν μ' ν' : FiniteProbability X) :
    dist (FiniteProbability.mix t μ ν) (FiniteProbability.mix t' μ' ν') ≤
      max (dist μ μ') (dist ν ν') + |(t' : ℝ) - t| * dist μ' ν' := by
  have h1 := FiniteProbability.dist_mix_mix_le t μ μ' ν ν'
  have h2 := FiniteProbability.dist_mix_le_abs_sub t t' μ' ν'
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hmax : (1 - (t : ℝ)) * dist μ μ' + t * dist ν ν' ≤ max (dist μ μ') (dist ν ν') := by
    have ha := mul_le_mul_of_nonneg_left (le_max_left (dist μ μ') (dist ν ν'))
      (sub_nonneg.mpr ht1)
    have hb := mul_le_mul_of_nonneg_left (le_max_right (dist μ μ') (dist ν ν')) ht0
    nlinarith
  rw [abs_sub_comm]
  linarith [dist_triangle (FiniteProbability.mix t μ ν) (FiniteProbability.mix t μ' ν')
    (FiniteProbability.mix t' μ' ν')]

/-- **Lemma 3.9** of arXiv:1706.04876: if `f : K^m → K^m` is continuous and
`H(μ, t) = (1 − t)μ + t f(μ)` lies in `K^m` for all `μ` and `t`, then `H` is continuous. -/
theorem lemma_3_9 (K : AbstractSimplicialComplex X) (f : ComplexThickening K → ComplexThickening K)
    (hf : Continuous f)
    (hH : ∀ (μ : ComplexThickening K) (t : unitInterval),
      (FiniteProbability.mix t μ.1 (f μ).1).weights.support ∈ K) :
    Continuous fun p : ComplexThickening K × unitInterval =>
      (⟨FiniteProbability.mix p.2 p.1.1 (f p.1).1, hH p.1 p.2⟩ : ComplexThickening K) :=
  ComplexThickening.continuous_mix_of_continuous continuous_snd continuous_fst
    (hf.comp continuous_fst) fun p => hH p.1 p.2

/-- A nonempty finite set whose pairwise distances are `< r` has diameter `ρ` for some `ρ < r`. -/
theorem exists_lt_forall_dist_le {X : Type*} [MetricSpace X] {s : Finset X} {r : ℝ}
    (hs : s.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ s, dist x y < r) :
    ∃ ρ < r, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ ρ := by
  have hne : (s ×ˢ s).Nonempty := hs.product hs
  refine ⟨(s ×ˢ s).sup' hne fun p => dist p.1 p.2, (Finset.sup'_lt_iff hne).mpr fun p hp =>
    h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2, fun x hx y hy => ?_⟩
  exact Finset.le_sup' (fun p : X × X => dist p.1 p.2) (b := (x, y))
    (Finset.mem_product.mpr ⟨hx, hy⟩)

section Homotopy

/-- A symmetric reflexive-at-`z` relation that holds on `s` and between `s` and `z` holds on
`s ∪ {z}`. -/
theorem forall_mem_union_singleton {X : Type*} [DecidableEq X] {s : Finset X} {z : X} {R : X → X → Prop}
    (hR : ∀ x y, R x y → R y x) (hzz : R z z) (hs : ∀ x ∈ s, ∀ y ∈ s, R x y)
    (hz : ∀ x ∈ s, R x z) : ∀ x ∈ s ∪ {z}, ∀ y ∈ s ∪ {z}, R x y := by
  intro x hx y hy
  simp only [Finset.mem_union, Finset.mem_singleton] at hx hy
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · exact hs x hx y hy
  · exact hz x hx
  · exact hR _ _ (hz y hy)
  · exact hzz

variable (K : PreAbstractSimplicialComplex X)
open scoped ContinuousMap

open scoped Classical in
/-- A retraction `g : K^m → X` of the Dirac embedding is a homotopy equivalence with homotopy
inverse the Dirac embedding, when every face together with the image under `g` of a law supported
on it is a face: the linear homotopy `(1 − t)μ + t δ_{g(μ)}` stays in `K^m` (Lemma 3.9). -/
def retractionHomotopyEquiv (hsing : ∀ x : X, {x} ∈ K) (g : C(ComplexThickening K, X))
    (hgi : ∀ x, g (ComplexThickening.diracMap hsing x) = x)
    (hstar : ∀ μ : ComplexThickening K, μ.1.weights.support ∪ {g μ} ∈ K) :
    ComplexThickening K ≃ₕ X := by
  classical
  let i : C(X, ComplexThickening K) :=
    ⟨ComplexThickening.diracMap hsing, (ComplexThickening.isometry_diracMap hsing).continuous⟩
  have hface (p : unitInterval × ComplexThickening K) :
      (FiniteProbability.mix p.1 p.2.1 (i (g p.2)).1).weights.support ∈ K := by
    refine (K.isRelLowerSet_faces (hstar p.2)).2 (fun z hz => ?_)
      (FiniteProbability.mix _ _ _).support_nonempty
    have h := FiniteProbability.support_mix_subset p.1 _ _ hz
    simp only [Set.mem_union, Finset.mem_coe] at h
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ ?_
      change z ∈ (FiniteProbability.dirac _).weights.support at h
      rwa [FiniteProbability.support_dirac] at h
  have hgi' : g.comp i = ContinuousMap.id _ := by
    ext x
    exact hgi x
  exact
    { toFun := g
      invFun := i
      left_inv := ⟨(
        { toFun := fun p => ⟨FiniteProbability.mix p.1 p.2.1 (i (g p.2)).1, hface p⟩
          continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
            continuous_snd ((i.continuous.comp g.continuous).comp continuous_snd) hface
          map_zero_left := fun μ => Subtype.ext (FiniteProbability.mix_zero _ _)
          map_one_left := fun μ => Subtype.ext (FiniteProbability.mix_one _ _) } :
        ContinuousMap.Homotopy (ContinuousMap.id _) (i.comp g)).symm⟩
      right_inv := by rw [hgi'] }

end Homotopy

end TopComb.CriticalSphere
