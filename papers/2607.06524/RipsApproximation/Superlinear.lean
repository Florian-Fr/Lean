module

public import RipsApproximation.LargeGirth
public import RipsApproximation.Slices
public import TopComb.Simplicial.CategoricalProduct

@[expose] public section

/-!
# Superlinear lower bounds for every approximation factor

* `RipsApproximation.theorem_3_8`: Theorem 3.8 of arXiv:2607.06524. For every `c ≥ 1` there is a
  sequence of finite metric spaces `X` with `|X| → ∞` such that the rank of
  `H₁(VR(X)_1) → H₁(VR(X)_{c²})`, and so the size of every finitely presented `c`-approximation to
  the Vietoris–Rips filtration of `X`, is at least `|X|^(1 + α(c)) / 12`.
* `RipsApproximation.corollary_3_12`: the intrinsic Čech filtration, with the exponent `α(√2 c)`.
  The map `H₁(VR(X)_1) → H₁(VR(X)_{2c²})` factors through `H₁(I(X)_1) → H₁(I(X)_{c²})`.
* `RipsApproximation.corollary_3_15_rips`, `RipsApproximation.corollary_3_15_cech`: functors on
  `T × [0, ∞)` with one of these filtrations as a slice.

The constant `1 / 12` does not depend on `c`.
-/

open CategoryTheory TopComb Filter
open scoped NNReal

namespace RipsApproximation

universe u

/-! ### The Vietoris–Rips filtration -/

/-- For every `c ≥ 1` there is a sequence of finite metric spaces `X` with `|X| → ∞` such that the
rank of `H₁(VR(X)_1) → H₁(VR(X)_{c²})` is at least `|X|^(1 + α(c)) / 12`, for every field. -/
theorem exists_le_structureRank_rips {c : ℝ≥0} (hc : 1 ≤ c) :
    ∃ X : ℕ → FiniteMetricSpace, Tendsto (fun n => (X n).card) atTop atTop ∧
      ∀ (n : ℕ) (k : Type u) [Field k], 1 / 12 * ((X n).card : ℝ) ^ (1 + alpha c) ≤
        structureRank (homology k (rips (X n)) 1) (le_sq_mul hc 1) := by
  choose V hV G hG h using fun n : ℕ => lemma_3_7.{u} hc (Nat.prime_nth_prime (n + 1))
  have hq (n : ℕ) : n + 3 ≤ Nat.nth Nat.Prime (n + 1) := Nat.add_two_le_nth_prime (n + 1)
  refine ⟨fun n => graphSpace (G n) (hG n), ?_, fun n k _ => ?_⟩
  · refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact (le_trans (Nat.le_add_right n 3) (hq n)).trans (h n).2.2.2.2.1
  · obtain ⟨-, -, h₁, h₂, h₃, h₄, -⟩ := h n
    have h₅ := card_edgeSet_add_one_le k hc (hG n) h₁
    have h₆ : 0 < Fintype.card (V n) := (Nat.prime_nth_prime (n + 1)).pos.trans_le h₃
    have h₇ := rpow_le_of_card (one_le_dc c) ((Nat.le_add_left 3 n).trans (hq n)) h₆ h₄ h₂
    have h₈ : ((Nat.card (G n).edgeSet : ℕ) : ℝ) + 1 ≤
        structureRank (homology k (rips (graphSpace (G n) (hG n))) 1) (le_sq_mul hc 1) +
          Fintype.card (V n) := by exact_mod_cast h₅
    rw [alpha_eq hc, card_graphSpace]
    linarith

/-- **Theorem 3.8 of arXiv:2607.06524**. For every `c ≥ 1` there are `C > 0` and a sequence of
finite metric spaces `X` with `|X| → ∞` such that every finitely presented `c`-approximation to the
Vietoris–Rips filtration of `X` has size at least `C |X|^(1 + α(c))`, and `α(c) > 0`. The lower
bound is witnessed by first homology: it is a lower bound for the rank of
`H₁(VR(X)_1) → H₁(VR(X)_{c²})`. -/
theorem theorem_3_8 {c : ℝ≥0} (hc : 1 ≤ c) :
    0 < alpha c ∧ ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ → FiniteMetricSpace,
      Tendsto (fun n => (X n).card) atTop atTop ∧ ∀ (n : ℕ) (k : Type u) [Field k],
        C * ((X n).card : ℝ) ^ (1 + alpha c) ≤
            structureRank (homology k (rips (X n)) 1) (le_sq_mul hc 1) ∧
          ∀ F : ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F → IsApproximation k hc F (rips (X n)) →
            C * ((X n).card : ℝ) ^ (1 + alpha c) ≤ size k F := by
  obtain ⟨X, hX, h⟩ := exists_le_structureRank_rips.{u} hc
  exact ⟨alpha_pos hc, 1 / 12, by norm_num, X, hX, fun n k _ => ⟨h n k, fun F hF hF' =>
    (h n k).trans (Nat.cast_le.2 (hF'.structureRank_le hF 1 1))⟩⟩

/-! ### The intrinsic Čech filtration -/

theorem one_le_sqrt_two_mul {c : ℝ≥0} (hc : 1 ≤ c) : 1 ≤ NNReal.sqrt 2 * c :=
  one_le_mul (NNReal.one_le_sqrt.2 one_le_two) hc

variable (X : FiniteMetricSpace)

theorem ripsComplexAt_le_cechComplexAt (r : ℝ≥0) : ripsComplexAt X r ≤ cechComplexAt X r := by
  rintro σ ⟨⟨y, hy⟩, h⟩
  exact ⟨⟨y, hy⟩, y, fun x hx => h y hy x hx⟩

theorem cechComplexAt_le_ripsComplexAt {r s : ℝ≥0} (h : 2 * r ≤ s) :
    cechComplexAt X r ≤ ripsComplexAt X s := by
  rintro σ ⟨hσ, z, hz⟩
  refine ⟨hσ, fun x hx y hy => ?_⟩
  have h₁ : dist z x ≤ r := hz x hx
  have h₂ : dist z y ≤ r := hz y hy
  have h₃ : (2 : ℝ) * r ≤ s := by exact_mod_cast h
  linarith [dist_triangle_left x y z]

/-- The rank of `H_i(VR(X)_r) → H_i(VR(X)_{(√2 c)² r})` is at most the rank of
`H_i(I(X)_r) → H_i(I(X)_{c² r})`. -/
theorem structureRank_rips_le_cech (k : Type u) [Field k] {c : ℝ≥0} (hc : 1 ≤ c) (i : ℕ) (r : ℝ≥0) :
    structureRank (homology k (rips X) i) (le_sq_mul (one_le_sqrt_two_mul hc) r) ≤
      structureRank (homology k (cech X) i) (le_sq_mul hc r) := by
  classical
  let f : (rips X).obj r ⟶ (cech X).obj r :=
    SimplicialComplexCat.ofMap (X := .of X (ripsComplexAt X r)) (Y := .of X (cechComplexAt X r)) id
      fun σ hσ => by
        rw [Finset.image_id]
        exact ripsComplexAt_le_cechComplexAt X r hσ
  have hs : 2 * (c ^ 2 * r) ≤ (NNReal.sqrt 2 * c) ^ 2 * r := by
    rw [mul_pow, NNReal.sq_sqrt, mul_assoc]
  let g : (cech X).obj (c ^ 2 * r) ⟶ (rips X).obj ((NNReal.sqrt 2 * c) ^ 2 * r) :=
    SimplicialComplexCat.ofMap (X := .of X (cechComplexAt X (c ^ 2 * r)))
      (Y := .of X (ripsComplexAt X ((NNReal.sqrt 2 * c) ^ 2 * r))) id fun σ hσ => by
        rw [Finset.image_id]
        exact cechComplexAt_le_ripsComplexAt X hs hσ
  have h : (rips X).map (homOfLE (le_sq_mul (one_le_sqrt_two_mul hc) r)) =
      f ≫ (cech X).map (homOfLE (le_sq_mul hc r)) ≫ g :=
    SimplicialComplexCat.hom_ext fun _ => rfl
  have h₁ : (homology k (rips X) i).map (homOfLE (le_sq_mul (one_le_sqrt_two_mul hc) r)) =
      (SimplicialComplexCat.homology k i).map f ≫
        (homology k (cech X) i).map (homOfLE (le_sq_mul hc r)) ≫
          (SimplicialComplexCat.homology k i).map g := by
    rw [Functor.comp_map, h, Functor.map_comp, Functor.map_comp]
    rfl
  have : Finite ((cech X).obj (c ^ 2 * r)).carrier := inferInstanceAs (Finite X)
  have : Module.Finite k ((homology k (cech X) i).obj (c ^ 2 * r)) :=
    inferInstanceAs (Module.Finite k ((SimplicialComplexCat.homology k i).obj _))
  rw [structureRank, structureRank, h₁, ModuleCat.hom_comp, ModuleCat.hom_comp]
  have h₂ := Module.Finite.map (LinearMap.range
    ((homology k (cech X) i).map (homOfLE (le_sq_mul hc r))).hom)
    ((SimplicialComplexCat.homology k i).map g).hom
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le
    ((SimplicialComplexCat.homology k i).map g).hom _)
  rw [← LinearMap.range_comp]
  exact LinearMap.range_comp_le_range _ _

/-- For every `c ≥ 1` there is a sequence of finite metric spaces `X` with `|X| → ∞` such that the
rank of `H₁(I(X)_1) → H₁(I(X)_{c²})` is at least `|X|^(1 + α(√2 c)) / 12`, for every field. -/
theorem exists_le_structureRank_cech {c : ℝ≥0} (hc : 1 ≤ c) :
    ∃ X : ℕ → FiniteMetricSpace, Tendsto (fun n => (X n).card) atTop atTop ∧
      ∀ (n : ℕ) (k : Type u) [Field k],
        1 / 12 * ((X n).card : ℝ) ^ (1 + alpha (NNReal.sqrt 2 * c)) ≤
          structureRank (homology k (cech (X n)) 1) (le_sq_mul hc 1) := by
  obtain ⟨X, hX, h⟩ := exists_le_structureRank_rips.{u} (one_le_sqrt_two_mul hc)
  exact ⟨X, hX, fun n k _ =>
    (h n k).trans (Nat.cast_le.2 (structureRank_rips_le_cech (X n) k hc 1 1))⟩

/-- **Corollary 3.12 of arXiv:2607.06524**. For every `c ≥ 1` there are `C > 0` and a sequence of
finite metric spaces `X` with `|X| → ∞` such that every finitely presented `c`-approximation to the
intrinsic Čech filtration of `X` has size at least `C |X|^(1 + α(√2 c))`. This is also a lower bound
for the rank of `H₁(I(X)_1) → H₁(I(X)_{c²})`. -/
theorem corollary_3_12 {c : ℝ≥0} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ → FiniteMetricSpace,
      Tendsto (fun n => (X n).card) atTop atTop ∧ ∀ (n : ℕ) (k : Type u) [Field k],
        C * ((X n).card : ℝ) ^ (1 + alpha (NNReal.sqrt 2 * c)) ≤
            structureRank (homology k (cech (X n)) 1) (le_sq_mul hc 1) ∧
          ∀ F : ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F → IsApproximation k hc F (cech (X n)) →
            C * ((X n).card : ℝ) ^ (1 + alpha (NNReal.sqrt 2 * c)) ≤ size k F := by
  obtain ⟨X, hX, h⟩ := exists_le_structureRank_cech.{u} hc
  exact ⟨1 / 12, by norm_num, X, hX, fun n k _ => ⟨h n k, fun F hF hF' =>
    (h n k).trans (Nat.cast_le.2 (hF'.structureRank_le hF 1 1))⟩⟩

/-! ### Functors with a slice -/

-- The category structure of `T × [0, ∞)` is that of the product order.
attribute [local instance 2000] Preorder.smallCategory

/-- **Corollary 3.15 of arXiv:2607.06524**, the Vietoris–Rips filtration. For every `c ≥ 1` there
are `C > 0` and a sequence of finite metric spaces `X` with `|X| → ∞` such that for every functor
`B` on `T × [0, ∞)` that contains the Vietoris–Rips filtration of `X` as a slice, every finitely
presented `c`-approximation to `B` has size at least `C |X|^(1 + α(c))`. -/
theorem corollary_3_15_rips {c : ℝ≥0} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ → FiniteMetricSpace,
      Tendsto (fun n => (X n).card) atTop atTop ∧
        ∀ (n : ℕ) (k : Type) [Field k] (T : Type u) [Preorder T] (B : T × ℝ≥0 ⥤ SCpx),
          ContainsSlice B (rips (X n)) → ∀ F : T × ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F →
            IsApproximation₂ k hc F B → C * ((X n).card : ℝ) ^ (1 + alpha c) ≤ size k F := by
  obtain ⟨X, hX, h⟩ := exists_le_structureRank_rips hc
  exact ⟨1 / 12, by norm_num, X, hX, fun n k _ T _ B hB F hF hF' =>
    (h n k).trans (Nat.cast_le.2 (hB.structureRank_le k hF hF' 1 1))⟩

/-- **Corollary 3.15 of arXiv:2607.06524**, the intrinsic Čech filtration, with the exponent
`α(√2 c)`. -/
theorem corollary_3_15_cech {c : ℝ≥0} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y : ℕ → FiniteMetricSpace,
      Tendsto (fun n => (Y n).card) atTop atTop ∧
        ∀ (n : ℕ) (k : Type) [Field k] (T : Type u) [Preorder T] (B : T × ℝ≥0 ⥤ SCpx),
          ContainsSlice B (cech (Y n)) → ∀ F : T × ℝ≥0 ⥤ SCpx, IsFinitelyPresented k F →
            IsApproximation₂ k hc F B →
              C * ((Y n).card : ℝ) ^ (1 + alpha (NNReal.sqrt 2 * c)) ≤ size k F := by
  obtain ⟨X, hX, h⟩ := exists_le_structureRank_cech hc
  exact ⟨1 / 12, by norm_num, X, hX, fun n k _ T _ B hB F hF hF' =>
    (h n k).trans (Nat.cast_le.2 (hB.structureRank_le k hF hF' 1 1))⟩

end RipsApproximation
