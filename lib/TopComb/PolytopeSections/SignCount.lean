module

public import TopComb.Arrangement.FaceCounts.Perturbation
public import TopComb.PolytopeSections.VertexSigns

/-!
# The number of sign vectors of the vertices of a polytope

Let `P` be a set with `n ≥ 1` extreme points in a real vector space of dimension `d`. The sign
vectors of the extreme points with respect to the affine hyperplanes, up to a common change of sign,
are counted by means of hyperplane arrangements in the dual space, which has dimension `d` as well.

Fix an extreme point `v₀`. If the hyperplane `{x | l x = c}` contains `v₀`, then the signs are those
of the linear forms `l ↦ l (v - v₀)`. If it does not contain `v₀`, then `l` and `c` can be
multiplied by a number such that `l v₀ - c = 1`, and the signs are those of the affine forms
`l ↦ l (v - v₀) + 1`. In both cases there is one form for each of the `n - 1` other extreme points,
so the signs are faces of an arrangement of `n - 1` hyperplanes in dimension `d`.

## Main results

* `TopComb.PolytopeSections.exists_vertexSigns_representatives`: at most
  `2 ∑_{i ≤ d} 2 ^ i C(n - 1, i)` hyperplanes represent all sign vectors up to a common
  change of sign.
* `TopComb.PolytopeSections.exists_vertexSigns_representatives_pow`: the bound `2 (2 n - 1) ^ d`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239.
-/

@[expose] public section

open Module Set

namespace TopComb.PolytopeSections

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {l l' : E →ₗ[ℝ] ℝ} {c c' a : ℝ}

/-- Multiplying `l` and `c` by the same nonzero number, positive or negative, does not change the
signs of the vertices up to a common change of sign. -/
theorem sameVertexSigns_smul (ha : a ≠ 0) : SameVertexSigns P l c (a • l) (a * c) := by
  have h1 : ∀ v : P.extremePoints ℝ, vertexSigns P (a • l) (a * c) v =
      SignType.sign a * vertexSigns P l c v := fun v => by
    rw [vertexSigns_apply, vertexSigns_apply, ← sign_mul, LinearMap.smul_apply, smul_eq_mul,
      mul_sub]
  rcases ha.lt_or_gt with ha | ha
  · refine Or.inr (funext fun v => ?_)
    rw [h1, sign_neg ha, Pi.neg_apply, neg_one_mul]
  · refine Or.inl (funext fun v => ?_)
    rw [h1, sign_pos ha, one_mul]

/-- The affine form `l ↦ l (v - v₀) + b` on the dual space. -/
def pencilForm (v₀ : E) (b : ℝ) (v : E) : (E →ₗ[ℝ] ℝ) →ᵃ[ℝ] ℝ :=
  (Dual.eval ℝ E (v - v₀)).toAffineMap + AffineMap.const ℝ _ b

theorem pencilForm_apply (v₀ v : E) (b : ℝ) (l : E →ₗ[ℝ] ℝ) :
    pencilForm v₀ b v l = l v - l v₀ + b := by
  simp [pencilForm]

/-- If `l v₀ - c = b = l' v₀ - c'` and the forms `pencilForm v₀ b v` have the same signs at `l` and
`l'` for all extreme points `v ≠ v₀`, then `(l, c)` and `(l', c')` give all vertices the same
signs. -/
theorem vertexSigns_eq_of_signVector_eq {v₀ : E} {b : ℝ} (h : l v₀ - c = b) (h' : l' v₀ - c' = b)
    (hs : AffineArrangement.signVector
        (fun v : ↥(P.extremePoints ℝ \ {v₀}) => pencilForm v₀ b v) l =
      AffineArrangement.signVector (fun v : ↥(P.extremePoints ℝ \ {v₀}) => pencilForm v₀ b v) l') :
    vertexSigns P l' c' = vertexSigns P l c := by
  funext v
  rw [vertexSigns_apply, vertexSigns_apply]
  by_cases hv : (v : E) = v₀
  · rw [hv, h, h']
  · have h1 := congrFun hs ⟨v, v.2, hv⟩
    simp only [AffineArrangement.signVector, pencilForm_apply] at h1
    rw [← h] at h1
    rw [show l v - c = l v - l v₀ + (l v₀ - c) by ring, h1, h, ← h']
    congr 1
    ring

/-- **The number of sign vectors.** Let `P` have `n ≥ 1` extreme points in dimension `d`. At most
`2 ∑_{i ≤ d} 2 ^ i C(n - 1, i)` hyperplanes `{x | l x = c}`, `l ≠ 0`, suffice to represent the signs
of the extreme points with respect to all hyperplanes, up to a common change of sign. -/
theorem exists_vertexSigns_representatives [FiniteDimensional ℝ E]
    (hP : (P.extremePoints ℝ).Finite) (h0 : (P.extremePoints ℝ).Nonempty) :
    ∃ S : Set ((E →ₗ[ℝ] ℝ) × ℝ), S.Finite ∧
      S.ncard ≤ 2 * ∑ i ∈ Finset.range (finrank ℝ E + 1),
        2 ^ i * ((P.extremePoints ℝ).ncard - 1).choose i ∧
      (∀ p ∈ S, p.1 ≠ 0) ∧ ∀ l : E →ₗ[ℝ] ℝ, l ≠ 0 → ∀ c, ∃ p ∈ S,
        SameVertexSigns P l c p.1 p.2 := by
  classical
  obtain ⟨v₀, hv₀⟩ := h0
  have : Fintype ↥(P.extremePoints ℝ \ {v₀}) := hP.sdiff.fintype
  let f : ℝ → ↥(P.extremePoints ℝ \ {v₀}) → (E →ₗ[ℝ] ℝ) →ᵃ[ℝ] ℝ := fun b v => pencilForm v₀ b v
  have hf : ∀ b, (AffineArrangement.faces (f b)).ncard ≤ ∑ i ∈ Finset.range (finrank ℝ E + 1),
      2 ^ i * ((P.extremePoints ℝ).ncard - 1).choose i := fun b => by
    have h1 := AffineArrangement.ncard_faces_le (f b)
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_sdiff_singleton_of_mem hv₀,
      show finrank ℝ (E →ₗ[ℝ] ℝ) = finrank ℝ E from Subspace.dual_finrank_eq] at h1
  let g : (E →ₗ[ℝ] ℝ) × ℝ → (↥(P.extremePoints ℝ \ {v₀}) → SignType) ⊕
      (↥(P.extremePoints ℝ \ {v₀}) → SignType) := fun p =>
    if p.1 v₀ - p.2 = 0 then .inl (AffineArrangement.signVector (f 0) p.1)
    else .inr (AffineArrangement.signVector (f 1) ((p.1 v₀ - p.2)⁻¹ • p.1))
  have hg : ∀ p q, g p = g q → SameVertexSigns P p.1 p.2 q.1 q.2 := by
    intro p q h
    by_cases hp : p.1 v₀ - p.2 = 0 <;> by_cases hq : q.1 v₀ - q.2 = 0 <;>
      simp only [g, hp, hq, ite_true, ite_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact Or.inl (vertexSigns_eq_of_signVector_eq hp hq h)
    · have key : ∀ r : (E →ₗ[ℝ] ℝ) × ℝ, r.1 v₀ - r.2 ≠ 0 →
          ((r.1 v₀ - r.2)⁻¹ • r.1) v₀ - (r.1 v₀ - r.2)⁻¹ * r.2 = 1 := fun r hr => by
        rw [LinearMap.smul_apply, smul_eq_mul, ← mul_sub, inv_mul_cancel₀ hr]
      exact ((sameVertexSigns_smul (inv_ne_zero hp)).trans
        (Or.inl (vertexSigns_eq_of_signVector_eq (key p hp) (key q hq) h))).trans
          (sameVertexSigns_smul (inv_ne_zero hq)).symm
  obtain ⟨S, hS, hSg⟩ := exists_subset_bijOn {p : (E →ₗ[ℝ] ℝ) × ℝ | p.1 ≠ 0} g
  have hsub : g '' {p | p.1 ≠ 0} ⊆
      Sum.inl '' AffineArrangement.faces (f 0) ∪ Sum.inr '' AffineArrangement.faces (f 1) := by
    rintro _ ⟨p, -, rfl⟩
    by_cases hp : p.1 v₀ - p.2 = 0
    · exact Or.inl ⟨_, ⟨p.1, rfl⟩, by simp only [g, hp, ite_true]⟩
    · exact Or.inr ⟨_, ⟨_, rfl⟩, by simp only [g, hp, ite_false]; rfl⟩
  refine ⟨S, ?_, ?_, hS, fun l hl c => ?_⟩
  · exact Set.Finite.of_finite_image (hSg.image_eq ▸ toFinite _) hSg.injOn
  · rw [← hSg.injOn.ncard_image, hSg.image_eq, two_mul]
    refine (ncard_le_ncard hsub (toFinite _)).trans ((ncard_union_le _ _).trans ?_)
    rw [ncard_image_of_injective _ Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective]
    exact add_le_add (hf 0) (hf 1)
  · obtain ⟨p, hp, h⟩ := hSg.surjOn ⟨(l, c), hl, rfl⟩
    exact ⟨p, hp, hg (l, c) p h.symm⟩

/-! ### Simpler bounds -/

/-- `2 ∑_{i ≤ d} 2 ^ i C(n - 1, i) ≤ 2 (2 n - 1) ^ d` for `n ≥ 1`. -/
theorem two_mul_sum_choose_le {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    2 * ∑ i ∈ Finset.range (d + 1), 2 ^ i * (n - 1).choose i ≤ 2 * (2 * n - 1) ^ d := by
  have h1 := AffineArrangement.sum_two_pow_mul_choose_le (n - 1) d
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at h1
  exact Nat.mul_le_mul_left 2 h1

/-- `2 (2 n - 1) ^ d ≤ n ^ (2 d + 1) 2 ^ d` for `n, d ≥ 1`. -/
theorem two_mul_two_mul_sub_one_pow_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    2 * (2 * n - 1) ^ d ≤ n ^ (2 * d + 1) * 2 ^ d := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using Nat.pow_le_pow_right two_pos hd
  · calc 2 * (2 * n - 1) ^ d ≤ n * (2 * n) ^ d :=
          Nat.mul_le_mul hn (Nat.pow_le_pow_left (Nat.sub_le _ _) d)
      _ = n ^ (d + 1) * 2 ^ d := by ring
      _ ≤ n ^ (2 * d + 1) * 2 ^ d :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **The number of sign vectors**: for `n ≥ 1` extreme points in dimension `d`, at most
`2 (2 n - 1) ^ d` hyperplanes represent the signs of the extreme points with respect to all
hyperplanes, up to a common change of sign. -/
theorem exists_vertexSigns_representatives_pow [FiniteDimensional ℝ E]
    (hP : (P.extremePoints ℝ).Finite) (h0 : (P.extremePoints ℝ).Nonempty) :
    ∃ S : Set ((E →ₗ[ℝ] ℝ) × ℝ), S.Finite ∧
      S.ncard ≤ 2 * (2 * (P.extremePoints ℝ).ncard - 1) ^ finrank ℝ E ∧
      (∀ p ∈ S, p.1 ≠ 0) ∧ ∀ l : E →ₗ[ℝ] ℝ, l ≠ 0 → ∀ c, ∃ p ∈ S,
        SameVertexSigns P l c p.1 p.2 := by
  obtain ⟨S, h1, h2, h3⟩ := exists_vertexSigns_representatives hP h0
  exact ⟨S, h1, h2.trans (two_mul_sum_choose_le ((ncard_pos hP).2 h0) _), h3⟩

end TopComb.PolytopeSections
