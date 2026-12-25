module

public import TopComb.RegularMaps.AffineIndependence
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Regular and skew maps

Let `E` and `W` be real normed spaces.

* `RegularMaps.IsRegular k f`: the map `f : E → W` is `k`-regular, that is, continuous, and the
  vectors `f(x₁), …, f(x_k)` are linearly independent for distinct points `x₁, …, x_k`;
* `RegularMaps.IsRegularSkew k ℓ f`: the map `f` is continuously differentiable, and for distinct
  points `x₁, …, x_k, y₁, …, y_ℓ` the vectors `(1, f(xⱼ))`, `(1, f(yᵢ))` and `(0, df_{yᵢ}(e_t))` of
  `ℝ × W` are linearly independent, where `e_t` runs through a basis of `E`;
* `RegularMaps.IsSkew ℓ f`: the case `k = 0`.

`RegularMaps.isRegularSkew_iff` compares this with the definition by tangent spaces: for `k + ℓ ≥ 1`
the condition says that the differentials at the points `yᵢ` are injective and that the points
`f(xⱼ)` and the affine tangent spaces `f(yᵢ) + df_{yᵢ}(E)` are affinely independent.
`RegularMaps.IsRegularSkewEmbedding` is the notion for smooth embeddings, in Definitions 5.15 and
5.19 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350; such embeddings satisfy
`IsRegularSkew` (`RegularMaps.IsRegularSkewEmbedding.isRegularSkew`).
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.RegularMaps

variable {E E' W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W']
  [NormedSpace ℝ W']

/-! ### Regular maps -/

/-- **Regular maps** (Definition 5.1 of arXiv:2004.12350). A continuous map is `k`-regular if it
takes any `k` distinct points to linearly independent vectors. -/
def IsRegular (k : ℕ) (f : E → W) : Prop :=
  Continuous f ∧ ∀ x : Fin k → E, Function.Injective x → LinearIndependent ℝ (f ∘ x)

/-- Regular maps composed with linear isomorphisms. -/
theorem IsRegular.comp_equiv {k : ℕ} {f : E → W} (hf : IsRegular k f) (a : E' ≃L[ℝ] E)
    (b : W ≃L[ℝ] W') : IsRegular k (b ∘ f ∘ a) :=
  ⟨b.continuous.comp (hf.1.comp a.continuous), fun x hx =>
    (hf.2 (a ∘ x) (a.injective.comp hx)).map' b.toLinearEquiv.toLinearMap b.toLinearEquiv.ker⟩

/-! ### Skew maps -/

/-- The affine tangent space `f(y) + df_y(E)` of a map at the point `y`. -/
def tangentPlane (f : E → W) (y : E) : AffineSubspace ℝ W :=
  AffineSubspace.mk' (f y) (fderiv ℝ f y).range

/-- The independence condition for the points `f(xⱼ)` and the tangent spaces at the points `yᵢ`: a
relation `∑ⱼ bⱼ (1, f(xⱼ)) + ∑ᵢ (aᵢ (1, f(yᵢ)) + (0, df_{yᵢ}(vᵢ))) = 0` is trivial. -/
def JetIndependent {k l : ℕ} (f : E → W) (x : Fin k → E) (y : Fin l → E) : Prop :=
  ∀ (b : Fin k → ℝ) (a : Fin l → ℝ) (v : Fin l → E), ∑ j, b j + ∑ i, a i = 0 →
    ∑ j, b j • f (x j) + ∑ i, (a i • f (y i) + fderiv ℝ f (y i) (v i)) = 0 →
      b = 0 ∧ a = 0 ∧ v = 0

/-- **Regular-skew maps.** A continuously differentiable map `f` is `k`-regular-`ℓ`-skew if for any
distinct points `x₁, …, x_k, y₁, …, y_ℓ` the points `f(xⱼ)` and the tangent spaces at the points
`yᵢ` satisfy the independence condition `JetIndependent`. -/
def IsRegularSkew (k l : ℕ) (f : E → W) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ (x : Fin k → E) (y : Fin l → E), Function.Injective (Sum.elim x y) →
    JetIndependent f x y

/-- **Skew maps.** A continuously differentiable map `f` is `ℓ`-skew if for distinct points
`y₁, …, y_ℓ` the relations `∑ aᵢ = 0`, `∑ (aᵢ f(yᵢ) + df_{yᵢ}(vᵢ)) = 0` hold only for `aᵢ = 0`,
`vᵢ = 0`. -/
def IsSkew (l : ℕ) (f : E → W) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ y : Fin l → E, Function.Injective y → ∀ (a : Fin l → ℝ) (v : Fin l → E),
    ∑ i, a i = 0 → ∑ i, (a i • f (y i) + fderiv ℝ f (y i) (v i)) = 0 → a = 0 ∧ v = 0

theorem isRegularSkew_zero_iff {l : ℕ} {f : E → W} : IsRegularSkew 0 l f ↔ IsSkew l f := by
  refine and_congr_right fun _ => ⟨fun h y hy a v h1 h2 => ?_, fun h x y hxy b a v h1 h2 => ?_⟩
  · exact (h Fin.elim0 y (Function.Injective.sumElim (Function.injective_of_subsingleton _) hy
      fun i => i.elim0) 0 a v (by simpa using h1) (by simpa using h2)).2
  · exact ⟨Subsingleton.elim _ _, h y (fun i j hij => Sum.inr_injective (hxy hij)) a v
      (by simpa using h1) (by simpa using h2)⟩

/-- Regular-skew maps composed with linear isomorphisms. -/
theorem IsRegularSkew.comp_equiv {k l : ℕ} {f : E → W} (hf : IsRegularSkew k l f) (a : E' ≃L[ℝ] E)
    (b : W ≃L[ℝ] W') : IsRegularSkew k l (b ∘ f ∘ a) := by
  refine ⟨b.contDiff.comp (hf.1.comp a.contDiff), fun x y hxy c s v h1 h2 => ?_⟩
  have hd : ∀ z v, fderiv ℝ (b ∘ f ∘ a) z v = b (fderiv ℝ f (a z) (a v)) := fun z v => by
    rw [b.comp_fderiv, a.comp_right_fderiv]
    rfl
  have h3 := hf.2 (a ∘ x) (a ∘ y) (by
    rw [← Sum.comp_elim]
    exact a.injective.comp hxy) c s (a ∘ v) h1 (b.injective (by
      rw [map_zero, ← h2, map_add, map_sum, map_sum]
      exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
        (Finset.sum_congr rfl fun i _ => by rw [map_add, map_smul, hd]; rfl)))
  exact ⟨h3.1, h3.2.1, funext fun i => a.injective (by simpa using congrFun h3.2.2 i)⟩

/-- **Comparison with tangent spaces.** For `k + ℓ ≥ 1` the condition `JetIndependent` says that the
differentials at the points `yᵢ` are injective and that the points `f(xⱼ)` and the affine tangent
spaces `f(yᵢ) + df_{yᵢ}(E)` are affinely independent. -/
theorem jetIndependent_iff [FiniteDimensional ℝ W] {k l : ℕ} (h0 : 1 ≤ k + l) (f : E → W)
    (x : Fin k → E) (y : Fin l → E) :
    JetIndependent f x y ↔ (∀ i, Function.Injective (fderiv ℝ f (y i))) ∧
      AffineIndependentSubspaces
        (Sum.elim (fun j => AffineSubspace.mk' (f (x j)) ⊥) fun i => tangentPlane f (y i)) := by
  have hne : Nonempty (Fin k ⊕ Fin l) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨.inr ⟨0, by omega⟩⟩
    · exact ⟨.inl ⟨0, hk⟩⟩
  have he : (Sum.elim (fun j => AffineSubspace.mk' (f (x j)) ⊥) fun i => tangentPlane f (y i)) =
      fun s => AffineSubspace.mk' (Sum.elim (f ∘ x) (f ∘ y) s)
        (Sum.elim (fun _ => ⊥) (fun i => (fderiv ℝ f (y i)).range) s) := by
    funext s
    rcases s with j | i <;> rfl
  rw [he, affineIndependentSubspaces_mk'_iff]
  constructor
  · intro h
    refine ⟨fun i => (injective_iff_map_eq_zero _).2 fun v hv => ?_, fun a s hs ha h2 => ?_⟩
    · have h3 := (h 0 0 (Pi.single i v) (by simp) (by
        rw [Finset.sum_eq_zero fun j _ => by rw [Pi.zero_apply, zero_smul], zero_add]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [Pi.zero_apply, zero_smul, zero_add]
        rcases eq_or_ne m i with rfl | hm
        · rw [Pi.single_eq_same, hv]
        · rw [Pi.single_eq_of_ne hm, map_zero])).2.2
      simpa using congrFun h3 i
    · choose v hv using fun i : Fin l => hs (.inr i)
      have hl : ∀ j, s (.inl j) = 0 := fun j => (Submodule.mem_bot ℝ).1 (hs (.inl j))
      rw [Fintype.sum_sum_type] at ha h2
      obtain ⟨h3, h4, h5⟩ := h (a ∘ .inl) (a ∘ .inr) v ha (by
        rw [← h2]
        exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => by rw [hl, add_zero]; rfl)
          (Finset.sum_congr rfl fun i _ => congrArg _ (hv i)))
      refine ⟨funext fun m => ?_, funext fun m => ?_⟩ <;> rcases m with j | i
      · exact congrFun h3 j
      · exact congrFun h4 i
      · exact hl j
      · rw [← hv i, h5, Pi.zero_apply, Pi.zero_apply]
        exact map_zero _
  · rintro ⟨hinj, h⟩ b a v h1 h2
    obtain ⟨h3, h4⟩ := h (Sum.elim b a) (Sum.elim 0 fun i => fderiv ℝ f (y i) (v i))
      (fun m => by
        rcases m with j | i
        · exact Submodule.zero_mem _
        · exact ⟨v i, rfl⟩)
      (by rw [Fintype.sum_sum_type]; exact h1)
      (by
        rw [Fintype.sum_sum_type, ← h2]
        exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => add_zero _) rfl)
    refine ⟨funext fun j => congrFun h3 (.inl j), funext fun i => congrFun h3 (.inr i),
      funext fun i => hinj i ?_⟩
    rw [Pi.zero_apply, map_zero]
    exact congrFun h4 (.inr i)

/-- Regular-skew maps in terms of tangent spaces, for `k + ℓ ≥ 1`. -/
theorem isRegularSkew_iff [FiniteDimensional ℝ W] {k l : ℕ} (h0 : 1 ≤ k + l) (f : E → W) :
    IsRegularSkew k l f ↔ ContDiff ℝ 1 f ∧ ∀ (x : Fin k → E) (y : Fin l → E),
      Function.Injective (Sum.elim x y) → (∀ i, Function.Injective (fderiv ℝ f (y i))) ∧
        AffineIndependentSubspaces
          (Sum.elim (fun j => AffineSubspace.mk' (f (x j)) ⊥) fun i => tangentPlane f (y i)) :=
  and_congr_right fun _ => forall₃_congr fun x y _ => jetIndependent_iff h0 f x y

/-! ### Embeddings -/

/-- **Regular-skew embeddings** (Definition 5.19 of arXiv:2004.12350): smooth embeddings, that is,
smooth topological embeddings with injective differentials, such that for distinct points
`x₁, …, x_k, y₁, …, y_ℓ` the points `f(xⱼ)` and the affine tangent spaces at the points `yᵢ` are
affinely independent. For `k = 0` these are the `ℓ`-skew embeddings (Definition 5.15 there). -/
structure IsRegularSkewEmbedding (k l : ℕ) (f : E → W) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) f
  /-- The map is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f
  /-- The differentials are injective. -/
  injective_fderiv : ∀ x, Function.Injective (fderiv ℝ f x)
  /-- The points and tangent spaces are affinely independent. -/
  independent : ∀ (x : Fin k → E) (y : Fin l → E), Function.Injective (Sum.elim x y) →
    AffineIndependentSubspaces
      (Sum.elim (fun j => AffineSubspace.mk' (f (x j)) ⊥) fun i => tangentPlane f (y i))

/-- Regular-skew embeddings are regular-skew maps. -/
theorem IsRegularSkewEmbedding.isRegularSkew [FiniteDimensional ℝ W] {k l : ℕ} (h0 : 1 ≤ k + l)
    {f : E → W} (hf : IsRegularSkewEmbedding k l f) : IsRegularSkew k l f :=
  (isRegularSkew_iff h0 f).2 ⟨hf.contDiff.of_le (by exact_mod_cast le_top), fun x y hxy =>
    ⟨fun i => hf.injective_fderiv (y i), hf.independent x y hxy⟩⟩

/-- **Skew embeddings** (Definition 5.15 of arXiv:2004.12350): smooth embeddings such that the
affine tangent spaces at any `ℓ` distinct points are affinely independent. -/
structure IsSkewEmbedding (l : ℕ) (f : E → W) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) f
  /-- The map is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding f
  /-- The differentials are injective. -/
  injective_fderiv : ∀ x, Function.Injective (fderiv ℝ f x)
  /-- The tangent spaces are affinely independent. -/
  independent : ∀ y : Fin l → E, Function.Injective y →
    AffineIndependentSubspaces fun i => tangentPlane f (y i)

/-- Skew embeddings are skew maps. -/
theorem IsSkewEmbedding.isSkew [FiniteDimensional ℝ W] {l : ℕ} (h0 : 1 ≤ l) {f : E → W}
    (hf : IsSkewEmbedding l f) : IsSkew l f := by
  have : Nonempty (Fin l) := ⟨⟨0, h0⟩⟩
  refine ⟨hf.contDiff.of_le (by exact_mod_cast le_top), fun y hy a v h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := (affineIndependentSubspaces_mk'_iff (f ∘ y) _).1 (hf.independent y hy) a
    (fun i => fderiv ℝ f (y i) (v i)) (fun i => ⟨v i, rfl⟩) h1 h2
  exact ⟨h3, funext fun i => hf.injective_fderiv (y i) ((congrFun h4 i).trans (map_zero _).symm)⟩

end TopComb.RegularMaps
