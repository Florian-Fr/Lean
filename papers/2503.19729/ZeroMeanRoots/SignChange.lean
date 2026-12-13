module

public import ZeroMeanRoots.Defs
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.Caratheodory

@[expose] public section

/-!
# Sign changes and convex hulls (Lemma 2.9, Proposition 2.12)

* `lemma_2_9`: for a compact space `X`, a continuous map `γ : X → ℝ^d` (the coordinates of a basis
  of a space `V` of continuous functions, whose elements are the maps `x ↦ ⟪a, γ x⟫`) and a closed
  set `A`, `0 ∈ conv γ(A)` if and only if every `x ↦ ⟪a, γ x⟫` changes sign on `A`.
* `proposition_2_12`: for a probability measure on a topological space and a finite-dimensional
  space `W` of integrable continuous functions containing the constants, every zero-mean `f ∈ W`
  changes sign on the compact set `A` if and only if there are finitely many points of `A` with
  weights in `[0, 1]` that integrate every `g ∈ W` exactly (`proposition_2_12_of_compactSpace`:
  the form for a compact space `X` and a closed set `A`).

The auxiliary `exists_finset_of_zero_mem_convexHull` turns `0 ∈ conv γ(A)` into finitely many
points of `A` with positive weights summing to one, at most `d + 1` of them (Carathéodory).
-/

noncomputable section

namespace ZeroMeanRoots

open Set MeasureTheory Module

variable {X : Type*}

/-- One direction of Lemma 2.9, for an arbitrary map: if `0 ∈ conv γ(A)`, then every
`x ↦ ⟪a, γ x⟫` changes sign on `A`. -/
theorem changesSign_of_zero_mem_convexHull {d : ℕ} (γ : X → V d) {A : Set X}
    (h : (0 : V d) ∈ convexHull ℝ (γ '' A)) (a : V d) :
    ChangesSign (fun x => inner ℝ a (γ x)) A := by
  -- An open half-space containing `γ(A)` contains its convex hull, but not `0`.
  have key : ∀ b : V d, ∃ x ∈ A, 0 ≤ inner ℝ b (γ x) := by
    intro b
    by_contra hneg
    push Not at hneg
    have hsub : γ '' A ⊆ {v : V d | inner ℝ b v < 0} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hneg x hx
    have hconv : Convex ℝ {v : V d | inner ℝ b v < 0} := by
      simpa using convex_halfSpace_lt (innerSL ℝ b).toLinearMap.isLinear (0 : ℝ)
    have := convexHull_min hsub hconv h
    simp at this
  obtain ⟨x, hx, hx0⟩ := key a
  obtain ⟨y, hy, hy0⟩ := key (-a)
  refine ⟨x, hx, y, hy, hx0, ?_⟩
  rw [inner_neg_left] at hy0
  linarith

/-- Lemma 2.9 for a compact set `A` in any topological space `X`: for continuous `γ : X → ℝ^d`,
`0 ∈ conv γ(A)` if and only if every `x ↦ ⟪a, γ x⟫` changes sign on `A`. -/
theorem zero_mem_convexHull_iff_of_isCompact [TopologicalSpace X] {d : ℕ} {γ : X → V d}
    (hγ : Continuous γ) {A : Set X} (hA : IsCompact A) :
    (0 : V d) ∈ convexHull ℝ (γ '' A) ↔ ∀ a : V d, ChangesSign (fun x => inner ℝ a (γ x)) A := by
  refine ⟨changesSign_of_zero_mem_convexHull γ, fun h => ?_⟩
  by_contra h0
  -- `conv γ(A)` is compact, so `0` is strictly separated from it by a linear functional.
  have hcpt : IsCompact (convexHull ℝ (γ '' A)) := (hA.image hγ).convexHull
  obtain ⟨f, u, hf0, hfu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcpt.isClosed h0
  set a : V d := (InnerProductSpace.toDual ℝ (V d)).symm f
  have hfa : ∀ v, f v = inner ℝ a v := fun v => by
    simp [a, InnerProductSpace.toDual_symm_apply]
  obtain ⟨-, -, y, hy, -, hy0⟩ := h a
  have h1 := hfu (γ y) (subset_convexHull ℝ _ ⟨y, hy, rfl⟩)
  rw [map_zero] at hf0
  rw [hfa] at h1
  linarith

/-- **Lemma 2.9** of arXiv:2503.19729. Let `X` be compact, `γ : X → ℝ^d` continuous (the
coordinates `(f_1, …, f_d)` of a basis of a space `V` of continuous functions, whose elements are
the maps `f_a = ⟪a, γ ·⟫`), and `A ⊆ X` closed. Then `0 ∈ conv γ(A)` if and only if every `f_a`
changes sign on `A`. -/
theorem lemma_2_9 [TopologicalSpace X] [CompactSpace X] {d : ℕ} {γ : X → V d}
    (hγ : Continuous γ) {A : Set X} (hA : IsClosed A) :
    (0 : V d) ∈ convexHull ℝ (γ '' A) ↔ ∀ a : V d, ChangesSign (fun x => inner ℝ a (γ x)) A :=
  zero_mem_convexHull_iff_of_isCompact hγ hA.isCompact

/-- A point `0 ∈ conv γ(A)` is a convex combination with positive weights of the images of at most
`d + 1` distinct points of `A`. -/
theorem exists_finset_of_zero_mem_convexHull {d : ℕ} (γ : X → V d) {A : Set X}
    (h : (0 : V d) ∈ convexHull ℝ (γ '' A)) :
    ∃ (s : Finset X) (w : X → ℝ), ↑s ⊆ A ∧ s.card ≤ d + 1 ∧ (∀ x ∈ s, 0 < w x) ∧
      ∑ x ∈ s, w x = 1 ∧ ∑ x ∈ s, w x • γ x = 0 := by
  classical
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hpre : ∀ i, ∃ x ∈ A, γ x = z i := fun i => hz ⟨i, rfl⟩
  choose y hyA hyz using hpre
  have hy : Function.Injective y := fun i j hij =>
    hai.injective (by rw [← hyz i, ← hyz j, hij])
  have hcard : Fintype.card ι ≤ d + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range z))
    rw [finrank_euclideanSpace_fin] at h2
    omega
  refine ⟨Finset.univ.image y, Function.extend y w 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hyA i
  · exact (Finset.card_image_le).trans (by simpa using hcard)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hy.extend_apply]
    exact hw i
  · rw [Finset.sum_image fun i _ j _ hij => hy hij]
    simpa [hy.extend_apply] using hw1
  · rw [Finset.sum_image fun i _ j _ hij => hy hij]
    simpa [hy.extend_apply, hyz] using hwz

/-- The coordinates `x ↦ (b_1 x, …, b_n x)` of a family of functions, as a map to `ℝ^n`. -/
def coordMap {n : ℕ} (b : Fin n → X → ℝ) (x : X) : V n := WithLp.toLp 2 fun i => b i x

theorem inner_coordMap {n : ℕ} (b : Fin n → X → ℝ) (a : V n) (x : X) :
    inner ℝ a (coordMap b x) = ∑ i, a i * b i x := by
  simp [coordMap, PiLp.inner_apply, mul_comm]

/-- **Proposition 2.12** of arXiv:2503.19729, for a compact set `A`. Let `μ` be a probability
measure on a topological space `X`, and `W` a finite-dimensional space of integrable continuous
functions `X → ℝ` containing the constants. For a compact set `A ⊆ X`, every `f ∈ W` with zero mean
changes sign on `A` if and only if there are finitely many points of `A` and weights `w` in
`[0, 1]` with `∫ g dμ = ∑_{a} w(a) g(a)` for every `g ∈ W`. -/
theorem proposition_2_12 [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ W]
    (hcont : ∀ f ∈ W, Continuous f) (hint : ∀ f ∈ W, Integrable f μ)
    (hconst : ∀ c : ℝ, (fun _ => c) ∈ W) {A : Set X} (hA : IsCompact A) :
    (∀ f ∈ W, ∫ x, f x ∂μ = 0 → ChangesSign f A) ↔
      ∃ (s : Finset X) (w : X → ℝ), ↑s ⊆ A ∧ (∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) ∧
        ∀ g ∈ W, ∫ x, g x ∂μ = ∑ x ∈ s, w x * g x := by
  classical
  constructor
  · intro h
    -- The zero-mean subspace `W₀` and the coordinates `γ` of a basis of it.
    let I : W →ₗ[ℝ] ℝ :=
      { toFun := fun f => ∫ x, (f : X → ℝ) x ∂μ
        map_add' := fun f g => integral_add (hint f f.2) (hint g g.2)
        map_smul' := fun c f => integral_smul c (f : X → ℝ) }
    -- `W₀ = {f ∈ W | ∫ f dμ = 0}`, as a subspace of `X → ℝ`
    set W₀ : Submodule ℝ (X → ℝ) := (LinearMap.ker I).map W.subtype
    have hW₀ : ∀ f ∈ W₀, f ∈ W ∧ ∫ x, f x ∂μ = 0 := by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f.2, LinearMap.mem_ker.1 hf⟩
    have hW₀' : ∀ f (hf : f ∈ W), ∫ x, f x ∂μ = 0 → f ∈ W₀ := fun f hf h0 =>
      ⟨⟨f, hf⟩, LinearMap.mem_ker.2 h0, rfl⟩
    let b := Module.finBasis ℝ W₀
    set n := finrank ℝ W₀
    let bf : Fin n → X → ℝ := fun i => (b i : X → ℝ)
    have hbW : ∀ i, bf i ∈ W := fun i => (hW₀ _ (b i).2).1
    -- every `f ∈ W₀` is `x ↦ ⟪a, γ x⟫` for its coordinates `a`
    have hexp : ∀ f : W₀, (f : X → ℝ) = fun x => ∑ i, b.repr f i * bf i x := by
      intro f
      ext x
      have := congrArg (fun g : W₀ => (g : X → ℝ) x) (b.sum_repr f)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at this
      exact this.symm
    set γ := coordMap bf
    have hγ : Continuous γ := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => hcont _ (hbW i))
    have hsign : ∀ a : V n, ChangesSign (fun x => inner ℝ a (γ x)) A := by
      intro a
      set f : W₀ := ∑ i, a i • b i
      have hfx : ∀ x, (f : X → ℝ) x = inner ℝ a (γ x) := by
        intro x
        simp [f, γ, inner_coordMap, Finset.sum_apply, bf]
      have := h f (hW₀ _ f.2).1 (hW₀ _ f.2).2
      rwa [show (f : X → ℝ) = fun x => inner ℝ a (γ x) from funext hfx] at this
    obtain ⟨s, w, hsA, -, hw, hw1, hwγ⟩ :=
      exists_finset_of_zero_mem_convexHull γ ((zero_mem_convexHull_iff_of_isCompact hγ hA).2 hsign)
    refine ⟨s, w, hsA, fun x hx => ⟨(hw x hx).le, ?_⟩, ?_⟩
    · rw [← hw1]
      exact Finset.single_le_sum (fun y hy => (hw y hy).le) hx
    · intro g hg
      -- `g = c + f` with `c = ∫ g dμ` and `f ∈ W₀`.
      set c := ∫ x, g x ∂μ
      have hfW : (g - fun _ => c) ∈ W := W.sub_mem hg (hconst c)
      have hf0 : (g - fun _ => c) ∈ W₀ := by
        refine hW₀' _ hfW ?_
        show ∫ x, (g x - c) ∂μ = 0
        rw [integral_sub (hint g hg) (integrable_const c)]
        simp [c]
      have hfe := hexp ⟨_, hf0⟩
      have hgx : ∀ x, g x = c + ∑ i, b.repr ⟨_, hf0⟩ i * bf i x := by
        intro x
        have := congrFun hfe x
        simp only at this
        rw [← this]
        simp
      have hzero : ∑ x ∈ s, w x * ∑ i, b.repr ⟨_, hf0⟩ i * bf i x = 0 := by
        have := congrArg (inner ℝ (WithLp.toLp 2 fun i => b.repr ⟨_, hf0⟩ i : V n)) hwγ
        rw [inner_zero_right, inner_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [inner_smul_right, inner_coordMap]
      simp_rw [hgx, mul_add, Finset.sum_add_distrib, hzero, ← Finset.sum_mul, hw1]
      ring
  · rintro ⟨s, w, hsA, hw, hint'⟩ f hf hf0
    have h1 := hint' _ (hconst 1)
    simp only [integral_const, mul_one, probReal_univ, smul_eq_mul] at h1
    have hfs := hint' f hf
    rw [hf0] at hfs
    have hpos : ∃ x ∈ s, 0 < w x := by
      by_contra hne
      push Not at hne
      have : ∑ x ∈ s, w x ≤ 0 := Finset.sum_nonpos hne
      linarith
    obtain ⟨z, hz, hwz⟩ := hpos
    have key : ∀ f' ∈ W, ∑ x ∈ s, w x * f' x = 0 → ∃ x ∈ s, 0 ≤ f' x := by
      intro f' _ hsum
      by_contra hneg
      push Not at hneg
      have : ∑ x ∈ s, w x * f' x < ∑ x ∈ s, (0 : ℝ) :=
        Finset.sum_lt_sum (fun x hx => mul_nonpos_of_nonneg_of_nonpos (hw x hx).1
          (hneg x hx).le) ⟨z, hz, mul_neg_of_pos_of_neg hwz (hneg z hz)⟩
      simp [hsum] at this
    obtain ⟨x, hx, hfx⟩ := key f hf hfs.symm
    obtain ⟨y, hy, hfy⟩ := key (-f) (W.neg_mem hf) (by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ← hfs, neg_zero])
    exact ⟨x, hsA hx, y, hsA hy, hfx, by simpa using hfy⟩

/-- Proposition 2.12 of arXiv:2503.19729 for a compact space `X` and a closed set `A ⊆ X`. -/
theorem proposition_2_12_of_compactSpace [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (W : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ W] (hcont : ∀ f ∈ W, Continuous f) (hint : ∀ f ∈ W, Integrable f μ)
    (hconst : ∀ c : ℝ, (fun _ => c) ∈ W) {A : Set X} (hA : IsClosed A) :
    (∀ f ∈ W, ∫ x, f x ∂μ = 0 → ChangesSign f A) ↔
      ∃ (s : Finset X) (w : X → ℝ), ↑s ⊆ A ∧ (∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) ∧
        ∀ g ∈ W, ∫ x, g x ∂μ = ∑ x ∈ s, w x * g x :=
  proposition_2_12 μ W hcont hint hconst hA.isCompact

end ZeroMeanRoots
