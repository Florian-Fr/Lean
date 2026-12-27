module

public import TopComb.OrientedMatroid.FourteenPointRealizations
public import TopComb.Polytopes.LawrenceRealizations
public import TopComb.Polytopes.RealizationSpaces
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# A 24-polytope with 28 vertices and a disconnected realization space

Let `v i` be the fourteen vectors `fourteenVectors s` in `ℝ ^ 3`, for a parameter `s` with
`0 < |s| < 3 - 2 * √2`. The vectors `v i` and `-v i` are a Gale diagram of the vertices of a
24-polytope with 28 vertices. By the rigidity of Lawrence polytopes the Gale diagrams of the
combinatorially equivalent configurations consist of the vectors `±g i` for the realizations `g` of
the same oriented matroid. These have a positive or a negative parameter, and the sign is constant
in continuous families. So the realization space has two components, one for each sign.

The realizations with the parameters `s` and `-s` differ by a permutation of the labels: they are
the same polytope with two numberings of the vertices, up to an affine map. The labels are therefore
essential for the statement.

## Main definitions

* `doubledVectors s`: the vectors `v i` and `-v i`.
* `doubledSwap`: the permutation of the 28 labels that belongs to the change of the sign of `s`.

## Main results

* `exists_isGaleDiagram_doubledVectors`: the polytope.
* `not_joined_of_isGaleDiagram`: **configurations with parameters of different signs cannot be
  joined by a continuous family of combinatorially equivalent configurations**, also after affine
  maps.
* `realizationSpace_two_components`: **the realization space has exactly two components**.

## References

* J. Richter-Gebert, *Two interesting oriented matroids*, Documenta Mathematica 1 (1996), 137–148.
* G. M. Ziegler, *Lectures on Polytopes*, Example 6.24.
-/

@[expose] public section

open Set Module Sum TopComb.VectorConfiguration TopComb.OrientedMatroid

namespace TopComb.Polytopes

/-- **The Gale diagram**: the fourteen vectors with the parameter `s` and their negatives. -/
noncomputable def doubledVectors (s : ℝ) : Fin 14 ⊕ Fin 14 → Fin 3 → ℝ :=
  Sum.elim (fourteenVectors s) (-fourteenVectors s)

/-- The permutation of the 28 labels that belongs to the change of the sign of the parameter. -/
def doubledSwap : Equiv.Perm (Fin 14 ⊕ Fin 14) := Equiv.sumCongr fourteenSwap fourteenSwap

theorem span_doubledVectors (s : ℝ) : Submodule.span ℝ (range (doubledVectors s)) = ⊤ :=
  (span_range_elim_neg (fourteenVectors s) id).trans (span_fourteenVectors s)

/-- The oriented matroid of the doubled vectors does not depend on the parameter. -/
theorem ofVectors_doubledVectors_eq {s t : ℝ} (hs0 : s ≠ 0) (hs : |s| < 3 - 2 * √2) (ht0 : t ≠ 0)
    (ht : |t| < 3 - 2 * √2) :
    ofVectors ℝ (doubledVectors s) = ofVectors ℝ (doubledVectors t) := by
  have h : ∀ g : Fin 14 → Fin 3 → ℝ,
      ofVectors ℝ (Sum.elim g (-g)) = (ofVectors ℝ g).addOpposites id :=
    fun g => ofVectors_addOpposites g id
  rw [doubledVectors, doubledVectors, h, h, ofVectors_fourteenVectors_eq hs0 hs ht0 ht]

theorem doubledVectors_neg (s : ℝ) : doubledVectors (-s) =
    LinearMap.funLeft ℝ ℝ (Equiv.swap (0 : Fin 3) 1) ∘ doubledVectors s ∘ doubledSwap := by
  funext a
  rcases a with i | i
  · exact fourteenVectors_neg s i
  · change -fourteenVectors (-s) i = LinearMap.funLeft ℝ ℝ _ (-fourteenVectors s (fourteenSwap i))
    rw [map_neg, fourteenVectors_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The change of the sign of the parameter** is a permutation of the labels of the points. -/
theorem isGaleDiagram_doubledVectors_neg {s : ℝ} {x : Fin 14 ⊕ Fin 14 → E}
    (hx : IsGaleDiagram x (doubledVectors s)) :
    IsGaleDiagram (x ∘ doubledSwap) (doubledVectors (-s)) := by
  rw [doubledVectors_neg]
  refine (isGaleDiagram_comp_iff ?_).2 (hx.comp_equiv doubledSwap)
  exact LinearMap.funLeft_injective_of_surjective ℝ ℝ _ (Equiv.surjective _)

/-- **The polytope**: for every small parameter `s ≠ 0` the doubled vectors are a Gale diagram of
the 28 vertices of a 24-polytope. -/
theorem exists_isGaleDiagram_doubledVectors {s : ℝ} (h0 : s ≠ 0) (hs : |s| < 3 - 2 * √2) :
    ∃ x : Fin 14 ⊕ Fin 14 → EuclideanSpace ℝ (Fin 24), ConvexIndependent ℝ x ∧
      affineSpan ℝ (range x) = ⊤ ∧ IsGaleDiagram x (doubledVectors s) := by
  refine (exists_isGaleDiagram_elim_neg_iff (span_fourteenVectors s) (by simp)).2 fun i => ?_
  -- four triples of linearly independent vectors without a common element
  have key : ∀ a b c : Fin 14, a ≠ i → b ≠ i → c ≠ i → IntPoly.lowSign (fourteenDet a b c) ≠ 0 →
      Submodule.span ℝ (fourteenVectors s '' {i}ᶜ) = ⊤ := by
    intro a b c ha hb hc h
    have h1 : det₃ (fourteenVectors s a) (fourteenVectors s b) (fourteenVectors s c) ≠ 0 :=
      fun h2 => h ((sign_det₃_fourteenVectors h0 hs a b c).symm.trans (by rw [h2, sign_zero]))
    refine top_le_iff.1 (((linearIndependent_of_det₃_ne_zero h1).span_eq_top_of_card_eq_finrank'
      (by simp)).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨j, rfl⟩
    fin_cases j
    exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩]
  by_cases hi : i = 0 ∨ i = 1 ∨ i = 2
  · refine key 3 5 6 ?_ ?_ ?_ (by decide +kernel) <;> rintro rfl <;> revert hi <;> decide
  · simp only [not_or] at hi
    exact key 0 1 2 (Ne.symm hi.1) (Ne.symm hi.2.1) (Ne.symm hi.2.2) (by decide +kernel)

/-! ### The side of a configuration -/

/-- The sign of the parameter in terms of any Gale diagram of the form `±g i`. -/
theorem sign_parameterSide_of_isGaleDiagram {s : ℝ} {x : Fin 14 ⊕ Fin 14 → E}
    (hx : IsGaleDiagram x (doubledVectors s)) {g : Fin 14 → Fin 3 → ℝ}
    (hg : Submodule.span ℝ (range g) = ⊤) (hxg : IsGaleDiagram x (Sum.elim g (-g))) :
    SignType.sign (parameterSide g) = SignType.sign s := by
  obtain ⟨L, a, ha, h⟩ := hx.exists_linearEquiv hxg (span_doubledVectors s)
    ((span_range_elim_neg g id).trans hg)
  rw [sign_parameterSide_of_eq (v := fourteenVectors s) (w := g) L (fun i => ha (inl i))
    fun i => h (inl i), parameterSide_fourteenVectors, sign_mul, sign_pos (by norm_num), one_mul]

private theorem span_eq_top_of_ofVectors_eq {g : Fin 14 → Fin 3 → ℝ} {s : ℝ}
    (h : ofVectors ℝ g = ofVectors ℝ (fourteenVectors s)) :
    Submodule.span ℝ (range g) = ⊤ := by
  have h1 := congrArg OrientedMatroid.rank h
  rw [rank_ofVectors, rank_ofVectors, span_fourteenVectors, finrank_top] at h1
  exact Submodule.eq_top_of_finrank_eq h1

variable [FiniteDimensional ℝ E]

/-- The first three vectors as a basis. -/
private theorem exists_basis_fourteenVectors (s : ℝ) :
    ∃ b : Basis (Fin 3) ℝ (Fin 3 → ℝ), ∀ k, b k = fourteenVectors s (![0, 1, 2] k) := by
  have h : LinearIndependent ℝ (fourteenVectors s ∘ ![0, 1, 2]) := by
    refine Matrix.linearIndependent_rows_of_det_ne_zero
      (A := Matrix.of fun i => fourteenVectors s (![0, 1, 2] i)) ?_
    rw [det_of_eq_det₃]
    simp [det₃, fourteenVectors]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp), fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k⟩

/-- **The sign of the parameter in a continuous family**: let `y t` be a continuous family of
configurations in a space of dimension 24, each combinatorially equivalent to a configuration `x`
with the Gale diagram `doubledVectors s₀`. Then there is a continuous function without zeros on the
parameter space with the sign of `s` for every `t` such that `doubledVectors s` is a Gale diagram of
`y t`. -/
theorem exists_continuous_side {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (hE' : finrank ℝ E' = 24) {s₀ : ℝ} (h0 : s₀ ≠ 0)
    (hs₀ : |s₀| < 3 - 2 * √2) {x : Fin 14 ⊕ Fin 14 → E} (hx : IsGaleDiagram x (doubledVectors s₀))
    {T : Type*} [TopologicalSpace T] {y : T → Fin 14 ⊕ Fin 14 → E'}
    (hy : ∀ a, Continuous fun t => y t a) (hxy : ∀ t, LabelledEquivalent x (y t)) :
    ∃ f : T → ℝ, Continuous f ∧ (∀ t, f t ≠ 0) ∧ ∀ t s, IsGaleDiagram (y t) (doubledVectors s) →
      SignType.sign (f t) = SignType.sign s := by
  obtain ⟨b, hb⟩ := exists_basis_fourteenVectors s₀
  obtain ⟨g, hg, -, hg'⟩ := exists_continuous_isGaleDiagram hx b hb
    (by rw [hE']; simp) hy hxy
  refine ⟨fun t => parameterSide (g t), continuous_parameterSide.comp (continuous_pi hg),
    fun t => parameterSide_ne_zero h0 hs₀ (hg' t).1, fun t s hs => ?_⟩
  exact sign_parameterSide_of_isGaleDiagram hs (span_eq_top_of_ofVectors_eq (hg' t).1) (hg' t).2

/-- **Configurations that cannot be joined.** Let `x` be 28 points with the Gale diagram
`doubledVectors s₀`, where `0 < |s₀| < 3 - 2 * √2`. In a family `y t` of configurations in a space
of dimension 24 that depends continuously on `t` in a connected space and in which every
configuration is combinatorially equivalent to `x` with the same labels, the parameters of the Gale
diagrams have the same sign. -/
theorem pos_iff_of_isGaleDiagram {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (hE' : finrank ℝ E' = 24) {s₀ : ℝ} (h0 : s₀ ≠ 0)
    (hs₀ : |s₀| < 3 - 2 * √2) {x : Fin 14 ⊕ Fin 14 → E} (hx : IsGaleDiagram x (doubledVectors s₀))
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {y : T → Fin 14 ⊕ Fin 14 → E'}
    (hy : ∀ a, Continuous fun t => y t a) (hxy : ∀ t, LabelledEquivalent x (y t)) {t t' : T}
    {s s' : ℝ} (hs : IsGaleDiagram (y t) (doubledVectors s))
    (hs' : IsGaleDiagram (y t') (doubledVectors s')) : 0 < s ↔ 0 < s' := by
  obtain ⟨f, hf, hf0, h⟩ := exists_continuous_side hE' h0 hs₀ hx hy hxy
  have key : ∀ t t', 0 < f t → 0 < f t' := by
    intro t t' ht
    by_contra h2
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨t', not_lt.1 h2⟩ ⟨t, ht.le⟩
    exact hf0 u hu
  rw [← sign_eq_one_iff (a := s), ← sign_eq_one_iff (a := s'), ← h t s hs, ← h t' s' hs',
    sign_eq_one_iff, sign_eq_one_iff]
  exact ⟨key t t', key t' t⟩

/-- **A polytope with two numberings that cannot be joined.** For points `x` with the Gale diagram
`doubledVectors s` in a space `E` of dimension 24 the configurations `x` and `x ∘ doubledSwap` have
the same oriented matroid, but no path of combinatorially equivalent configurations joins an affine
image of `x` to an affine image of `x ∘ doubledSwap`. The affine maps may reverse the
orientation. -/
theorem not_joined_of_isGaleDiagram (hE : finrank ℝ E = 24) {s : ℝ} (h0 : s ≠ 0)
    (hs : |s| < 3 - 2 * √2) {x : Fin 14 ⊕ Fin 14 → E} (hx : IsGaleDiagram x (doubledVectors s)) :
    pointMatroid (x ∘ doubledSwap) = pointMatroid x ∧
      ∀ α β : E ≃ᵃ[ℝ] E, ¬JoinedIn {y | LabelledEquivalent x y} (α ∘ x) (β ∘ x ∘ doubledSwap) := by
  have hx' := isGaleDiagram_doubledVectors_neg hx
  refine ⟨(hx'.pointMatroid_eq_iff hx).2 (ofVectors_doubledVectors_eq (neg_ne_zero.2 h0)
    (by rwa [abs_neg]) h0 hs), ?_⟩
  rintro α β ⟨γ, hγ⟩
  have h1 := pos_iff_of_isGaleDiagram hE h0 hs hx (y := fun t => γ t)
    (fun a => (continuous_apply a).comp γ.continuous) hγ (t := 0) (t' := 1) (s := s) (s' := -s)
    (γ.source.symm ▸ (isGaleDiagram_affineMap_comp_iff (φ := α.toAffineMap) α.injective).2 hx)
    (γ.target.symm ▸ (isGaleDiagram_affineMap_comp_iff (φ := β.toAffineMap) β.injective).2 hx')
  rcases h0.lt_or_gt with h2 | h2
  · exact absurd (h1.2 (neg_pos.2 h2)) h2.not_gt
  · exact absurd (h1.1 h2) (neg_neg_of_pos h2).not_gt

/-! ### The two components -/

/-- The pairs of a parameter with the sign `σ` and positive factors for which the sum of the
multiples of the doubled vectors is zero. -/
private def parameters (σ : ℝ) : Set (ℝ × (Fin 14 ⊕ Fin 14 → ℝ)) :=
  {p | 0 < σ * p.1 ∧ |p.1| < 3 - 2 * √2 ∧ (∀ a, 0 < p.2 a) ∧
    ∑ a, p.2 a • doubledVectors p.1 a = 0}

private theorem sum_doubledVectors (s : ℝ) :
    ∑ a, (1 : Fin 14 ⊕ Fin 14 → ℝ) a • doubledVectors s a = 0 := by
  simp [Fintype.sum_sum_type, doubledVectors]

private theorem isPathConnected_parameters {σ : ℝ} (hσ : |σ| = 1) :
    IsPathConnected (parameters σ) := by
  have h2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hb : ∀ s : ℝ, 0 < σ * s → |s| < 3 - 2 * √2 → (s, 1) ∈ parameters σ := fun s h h' =>
    ⟨h, h', fun _ => one_pos, sum_doubledVectors s⟩
  have h3 : 0 < σ * (σ * (1 / 10)) := by rw [← mul_assoc, h2]; norm_num
  have h4 : |σ * (1 / 10)| < 3 - 2 * √2 := by
    rw [abs_mul, hσ, one_mul]
    exact abs_one_div_ten_lt
  refine ⟨(σ * (1 / 10), 1), hb _ h3 h4, ?_⟩
  rintro ⟨s, c⟩ ⟨hs, hs', hc, h0⟩
  refine JoinedIn.symm ((JoinedIn.of_segment_subset (y := (s, 1)) ?_).trans
    (JoinedIn.of_segment_subset ?_))
  · rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    have e : u • (s, c) + v • (s, (1 : Fin 14 ⊕ Fin 14 → ℝ)) = (s, u • c + v • 1) := by
      refine Prod.ext ?_ rfl
      change u * s + v * s = s
      rw [← add_mul, huv, one_mul]
    rw [e]
    refine ⟨hs, hs', fun a => ?_, ?_⟩
    · change 0 < u * c a + v * 1
      rcases hu.eq_or_lt with rfl | hu
      · rw [zero_add] at huv
        rw [huv]
        norm_num
      · have := mul_pos hu (hc a)
        linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [h0, sum_doubledVectors, smul_zero, smul_zero, add_zero]
  · rintro _ ⟨u, v, hu, hv, huv, rfl⟩
    have e : u • (s, 1) + v • (σ * (1 / 10), (1 : Fin 14 ⊕ Fin 14 → ℝ)) =
        (u * s + v * (σ * (1 / 10)), 1) := by
      refine Prod.ext rfl (funext fun a => ?_)
      change u * 1 + v * 1 = 1
      rw [mul_one, mul_one, huv]
    rw [e]
    refine hb _ ?_ ?_
    · have h5 : 0 ≤ u * (σ * s) := mul_nonneg hu hs.le
      have h6 : 0 ≤ v * (σ * (σ * (1 / 10))) := mul_nonneg hv h3.le
      rcases hu.eq_or_lt with rfl | hu
      · rw [zero_add] at huv
        rw [huv, zero_mul, zero_add, one_mul]
        exact h3
      · have := mul_pos hu hs
        linarith
    · have h5 := (convex_ball (0 : ℝ) (3 - 2 * √2)) (x := s) (by simpa using hs')
        (y := σ * (1 / 10)) (by simpa using h4) hu hv huv
      simpa using h5

/-- **The realization space has exactly two components.** Let `x` be 28 points in a space `E` of
dimension 24 with the Gale diagram `doubledVectors s₀`, where `0 < |s₀| < 3 - 2 * √2`, and let the
points `x a`, `a ∈ A`, be an affine basis. The set of the configurations that are combinatorially
equivalent to `x` and agree with `x` on `A` is the disjoint union of two nonempty path connected
open sets. In one of them all configurations have a Gale diagram `doubledVectors s` with `0 < s`,
and in the other one with `s < 0`. -/
theorem realizationSpace_two_components (hE : finrank ℝ E = 24) {s₀ : ℝ} (h0 : s₀ ≠ 0)
    (hs₀ : |s₀| < 3 - 2 * √2) {x : Fin 14 ⊕ Fin 14 → E} (hx : IsGaleDiagram x (doubledVectors s₀))
    {A : Set (Fin 14 ⊕ Fin 14)} (hA : AffineIndependent ℝ fun a : A => x a)
    (hA' : affineSpan ℝ (x '' A) = ⊤) :
    ∃ f : realizationSpace x A → ℝ, Continuous f ∧ (∀ y, f y ≠ 0) ∧
      IsPathConnected {y | 0 < f y} ∧ IsPathConnected {y | f y < 0} ∧
        ∀ y, ∃ s, |s| < 3 - 2 * √2 ∧ SignType.sign s = SignType.sign (f y) ∧
          IsGaleDiagram y.1 (doubledVectors s) := by
  classical
  have hy : ∀ a, Continuous fun y : realizationSpace x A => y.1 a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  obtain ⟨f, hf, hf0, hfs⟩ := exists_continuous_side hE h0 hs₀ hx hy fun y => y.2.2
  -- the normal form of the elements
  have hnf : ∀ y : realizationSpace x A, ∃ s, s ≠ 0 ∧ |s| < 3 - 2 * √2 ∧
      IsGaleDiagram y.1 (doubledVectors s) := by
    intro y
    obtain ⟨g, hg, hyg⟩ := (labelledEquivalent_iff_exists_isGaleDiagram hx
      (span_fourteenVectors s₀)).1 y.2.2
    obtain ⟨s, L, c, hs, hs', hc, hgs⟩ := exists_pos_eq_smul_fourteenVectors h0 hs₀ hg
    refine ⟨s, hs, hs', ?_⟩
    have h1 : (fun a => Sum.elim c c a • (L.toLinearMap ∘ doubledVectors s) a) =
        Sum.elim g (-g) := by
      funext a
      rcases a with i | i
      · exact (hgs i).symm
      · change c i • L (-fourteenVectors s i) = -g i
        rw [map_neg, smul_neg, hgs]
    rw [← h1, isGaleDiagram_smul_iff (by rintro (i | i) <;> exact hc i),
      isGaleDiagram_comp_iff (L := L.toLinearMap) L.injective] at hyg
    exact hyg
  refine ⟨f, hf, hf0, ?_⟩
  -- the number of the points that are not fixed
  have hcard : finrank ℝ (Fin 3 → ℝ) = Nat.card ↥Aᶜ := by
    have h1 : Fintype.card A = finrank ℝ E + 1 := by
      rw [← hA.affineSpan_eq_top_iff_card_eq_finrank_add_one, ← image_eq_range]
      exact hA'
    have h2 : Fintype.card A + Fintype.card ↥Aᶜ = Fintype.card (Fin 14 ⊕ Fin 14) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.Set.sumCompl A)
    rw [Nat.card_eq_fintype_card, finrank_fin_fun]
    simp only [Fintype.card_sum, Fintype.card_fin] at h2
    omega
  have hind : ∀ s : ℝ, s ≠ 0 → |s| < 3 - 2 * √2 →
      LinearIndependent ℝ fun b : ↥Aᶜ => doubledVectors s b := by
    intro s hs hs'
    have h1 := hx.linearIndependent_compl (span_doubledVectors s₀) hA hcard
    have h2 : LinearIndepOn ℝ (doubledVectors s₀) Aᶜ := h1
    rw [← indep_toMatroid_ofVectors, ofVectors_doubledVectors_eq h0 hs₀ hs hs',
      indep_toMatroid_ofVectors] at h2
    exact h2
  -- the elements with one sign are the image of a path connected space
  have key : ∀ σ : ℝ, |σ| = 1 → IsPathConnected {y | 0 < σ * f y} := by
    intro σ hσ
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_parameters hσ)
    have hne : ∀ p : parameters σ, p.1.1 ≠ 0 := fun p h => by
      have := p.2.1
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    have hcont : ∀ a, Continuous fun p : parameters σ => p.1.2 a • doubledVectors p.1.1 a := by
      intro a
      refine ((continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)).smul ?_
      have h1 : ∀ i, Continuous fun s => fourteenVectors s i := by
        intro i
        refine continuous_pi fun j => ?_
        simp only [← eval_fourteenPolys]
        have h2 : ∀ l, Continuous fun s => IntPoly.eval s l := by
          intro l
          induction l with
          | nil => exact continuous_const
          | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
        exact h2 _
      have h3 : Continuous fun s => doubledVectors s a := by
        rcases a with i | i
        exacts [h1 i, (h1 i).neg]
      exact h3.comp (continuous_fst.comp continuous_subtype_val)
    obtain ⟨z, hz, hzA, hzv⟩ := exists_continuous_values_eq hA hA' hcard hcont
      (fun p => p.2.2.2.2) fun p => (hind _ (hne p) p.2.2.1).units_smul
        fun b => Units.mk0 (p.1.2 b) (p.2.2.2.1 b).ne'
    have hzg : ∀ p, IsGaleDiagram (z p) (doubledVectors p.1.1) := fun p =>
      ⟨p.1.2, p.2.2.2.1, hzv p⟩
    let Φ : parameters σ → realizationSpace x A := fun p => ⟨z p, hzA p,
      hx.labelledEquivalent (hzg p) (ofVectors_doubledVectors_eq h0 hs₀ (hne p) p.2.2.1)⟩
    have hΦ : Continuous Φ := (continuous_pi hz).subtype_mk _
    have hrange : range Φ = {y | 0 < σ * f y} := by
      ext y
      change y ∈ range Φ ↔ 0 < σ * f y
      rw [← sign_eq_one_iff (a := σ * f y), sign_mul]
      constructor
      · rintro ⟨p, rfl⟩
        rw [hfs (Φ p) p.1.1 (hzg p), ← sign_mul, sign_eq_one_iff]
        exact p.2.1
      · intro h
        obtain ⟨s, hs, hs', c, hc, hv⟩ := hnf y
        rw [hfs y s ⟨c, hc, hv⟩, ← sign_mul, sign_eq_one_iff] at h
        refine ⟨⟨(s, c), h, hs', hc, ?_⟩, ?_⟩
        · refine (forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
          have h1 : (fun a => φ (c a • doubledVectors s a)) ∈
              dependences ℝ fun a => ((1 : ℝ), y.1 a) := hv ▸ apply_mem_values _ φ
          rw [mem_dependences_one_prod] at h1
          rw [map_sum]
          exact h1.1
        · exact Subtype.ext (eq_of_dependences_eq hA' (hzA _) y.2.1 ((hzv _).symm.trans hv))
    rw [← hrange]
    exact isPathConnected_range hΦ
  refine ⟨by simpa using key 1 (by simp), by simpa using key (-1) (by simp), fun y => ?_⟩
  obtain ⟨s, -, hs, hs'⟩ := hnf y
  exact ⟨s, hs, (hfs y s hs').symm, hs'⟩

/-- The number of the path components and of the connected components of the realization space is
two. -/
theorem card_components_realizationSpace (hE : finrank ℝ E = 24) {s₀ : ℝ} (h0 : s₀ ≠ 0)
    (hs₀ : |s₀| < 3 - 2 * √2) {x : Fin 14 ⊕ Fin 14 → E} (hx : IsGaleDiagram x (doubledVectors s₀))
    {A : Set (Fin 14 ⊕ Fin 14)} (hA : AffineIndependent ℝ fun a : A => x a)
    (hA' : affineSpan ℝ (x '' A) = ⊤) :
    Nat.card (ZerothHomotopy (realizationSpace x A)) = 2 ∧
      Nat.card (ConnectedComponents (realizationSpace x A)) = 2 := by
  obtain ⟨f, hf, hf0, h1, h2, -⟩ := realizationSpace_two_components hE h0 hs₀ hx hA hA'
  exact ⟨card_zerothHomotopy_eq_two hf hf0 h1 h2,
    card_connectedComponents_eq_two hf hf0 h1.isConnected h2.isConnected⟩

end TopComb.Polytopes
