module

public import PaperLib.Geometry.Convex.Zonotope
public import TopComb.Polytope.Image

/-!
# Centrally symmetric polytopes and affine images of standard polytopes

* `TopComb.Polytopes.IsCenter P c`, `TopComb.Polytopes.IsCentrallySymmetric P`: the point reflection
  in `c` preserves `P`.
* `TopComb.Polytopes.IsCenter.image`: affine images of sets with a center have a center.
* `TopComb.Polytopes.exists_image_simplex_iff`: **the nonempty polytopes are the affine images of
  the standard simplices**.
* `TopComb.Polytopes.exists_image_crosspolytope_iff`: **the nonempty centrally symmetric polytopes
  are the affine images of the crosspolytopes**.
* `TopComb.Polytopes.exists_image_cube_iff`: **the affine images of cubes are the translates of the
  zonotopes**; `isCentrallySymmetric_image_cube`: they are centrally symmetric.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 0.9 and Exercise 0.2.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {P : Set E}

/-! ### Centers -/

/-- The point `c` is a **center** of `P` if `c + x ∈ P` holds if and only if `c - x ∈ P`. -/
def IsCenter (P : Set E) (c : E) : Prop := ∀ x, c + x ∈ P ↔ c - x ∈ P

/-- A set is **centrally symmetric** if it has a center. -/
def IsCentrallySymmetric (P : Set E) : Prop := ∃ c, IsCenter P c

omit [Module ℝ E] in
theorem isCenter_iff {c : E} : IsCenter P c ↔ ∀ x ∈ P, c + c - x ∈ P := by
  constructor
  · intro h x hx
    have := (h (x - c)).1 (by simpa using hx)
    rwa [← sub_add, add_comm, ← add_sub_assoc] at this
  · refine fun h x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have := h _ hx
      rwa [add_sub_add_left_eq_sub] at this
    · have := h _ hx
      rwa [add_sub_sub_cancel] at this

/-- **Affine images of sets with a center have a center.** -/
theorem IsCenter.image {c : E} (h : IsCenter P c) (f : E →ᵃ[ℝ] F) : IsCenter (f '' P) (f c) := by
  rw [isCenter_iff] at h ⊢
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, h x hx, ?_⟩
  have h1 : c + c - x = (c - x) +ᵥ c := by
    rw [vadd_eq_add]
    abel
  rw [h1, f.map_vadd, ← vsub_eq_sub c x, f.linear_apply_vsub]
  simp only [vsub_eq_sub, vadd_eq_add]
  abel

theorem IsCentrallySymmetric.image (h : IsCentrallySymmetric P) (f : E →ᵃ[ℝ] F) :
    IsCentrallySymmetric (f '' P) := h.imp' f fun _ hc => hc.image f

/-- The convex hull of a set with the center `c` has the center `c`. -/
theorem IsCenter.convexHull {S : Set E} {c : E} (h : IsCenter S c) :
    IsCenter (_root_.convexHull ℝ S) c := by
  rw [isCenter_iff] at h ⊢
  have h1 : _root_.convexHull ℝ S ⊆ {x | c + c - x ∈ _root_.convexHull ℝ S} := by
    refine convexHull_min (fun x hx => subset_convexHull ℝ S (h x hx)) ?_
    intro x hx y hy a b ha hb hab
    have h2 := convex_convexHull ℝ S hx hy ha hb hab
    have h3 : a • (c + c - x) + b • (c + c - y) = c + c - (a • x + b • y) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rwa [h3] at h2
  exact h1

/-! ### Images of simplices, crosspolytopes and cubes -/

/-- The affine map that sends the `i`-th unit vector to `c + v i` and `0` to `c`. -/
noncomputable def combinationMap {n : ℕ} (c : E) (v : Fin n → E) : (Fin n → ℝ) →ᵃ[ℝ] E :=
  (Fintype.linearCombination ℝ v).toAffineMap + AffineMap.const ℝ (Fin n → ℝ) c

theorem combinationMap_apply {n : ℕ} (c : E) (v : Fin n → E) (x : Fin n → ℝ) :
    combinationMap c v x = ∑ i, x i • v i + c := by
  simp [combinationMap, Fintype.linearCombination_apply]

@[simp] theorem combinationMap_single {n : ℕ} (c : E) (v : Fin n → E) (i : Fin n) (r : ℝ) :
    combinationMap c v (Pi.single i r) = r • v i + c := by
  rw [combinationMap_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- A nonempty polytope is the convex hull of a nonempty finite family. -/
theorem exists_eq_convexHull_range (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ (n : ℕ) (v : Fin (n + 1) → E), P = convexHull ℝ (range v) := by
  obtain ⟨S, rfl⟩ := hP
  have hS : S.Nonempty := by
    rwa [convexHull_nonempty_iff, Finset.coe_nonempty] at hne
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  refine ⟨n, fun i => ((S.equivFinOfCardEq hn).symm i : E), ?_⟩
  congr 1
  ext x
  constructor
  · exact fun hx => ⟨S.equivFinOfCardEq hn ⟨x, hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ((S.equivFinOfCardEq hn).symm i).2

/-- **The nonempty polytopes are the affine images of the standard simplices** `conv {e_0, …, e_n}`
(G. M. Ziegler, *Lectures on Polytopes*, Example 0.9). -/
theorem exists_image_simplex_iff : (IsPolytope P ∧ P.Nonempty) ↔
    ∃ (n : ℕ) (f : (Fin (n + 1) → ℝ) →ᵃ[ℝ] E),
      P = f '' convexHull ℝ (range fun i => Pi.single i 1) := by
  classical
  constructor
  · rintro ⟨hP, hne⟩
    obtain ⟨n, v, rfl⟩ := exists_eq_convexHull_range hP hne
    refine ⟨n, combinationMap 0 v, ?_⟩
    rw [AffineMap.image_convexHull, ← range_comp]
    exact congrArg (fun g => convexHull ℝ (range g)) (funext fun i => by simp)
  · rintro ⟨n, f, rfl⟩
    rw [AffineMap.image_convexHull, ← range_comp]
    exact ⟨⟨Finset.univ.image (f ∘ fun i => Pi.single i 1), by
      rw [Finset.coe_image, Finset.coe_univ, image_univ]⟩, (range_nonempty _).convexHull⟩

/-- The crosspolytope has the center `0`. -/
theorem isCenter_crosspolytope (n : ℕ) : IsCenter (convexHull ℝ
    (range (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) ∪ range fun i => -Pi.single i 1)) 0 := by
  refine IsCenter.convexHull (isCenter_iff.2 ?_)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inr ⟨i, by simp⟩
  · exact Or.inl ⟨i, by simp⟩

/-- **The nonempty centrally symmetric polytopes are the affine images of the crosspolytopes**
`conv {±e_0, …, ±e_n}` (G. M. Ziegler, *Lectures on Polytopes*, Example 0.9 and Exercise 0.2). -/
theorem exists_image_crosspolytope_iff : (IsPolytope P ∧ P.Nonempty ∧ IsCentrallySymmetric P) ↔
    ∃ (n : ℕ) (f : (Fin (n + 1) → ℝ) →ᵃ[ℝ] E), P = f '' convexHull ℝ
      (range (fun i => (Pi.single i 1 : Fin (n + 1) → ℝ)) ∪ range fun i => -Pi.single i 1) := by
  classical
  constructor
  · rintro ⟨hP, hne, c, hc⟩
    obtain ⟨n, v, rfl⟩ := exists_eq_convexHull_range hP hne
    refine ⟨n, combinationMap c fun i => v i - c, ?_⟩
    have h1 : ∀ i, combinationMap c (fun i => v i - c) (Pi.single i 1) = v i := fun i => by simp
    have h2 : ∀ i, combinationMap c (fun i => v i - c) (-Pi.single i 1) = c + c - v i := fun i => by
      rw [← Pi.single_neg, combinationMap_single, neg_one_smul]
      abel
    rw [AffineMap.image_convexHull, image_union, ← range_comp, ← range_comp]
    refine Subset.antisymm (convexHull_mono fun x hx => ?_) (convexHull_min ?_
      (convex_convexHull ℝ _))
    · obtain ⟨i, rfl⟩ := hx
      exact Or.inl ⟨i, h1 i⟩
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · rw [Function.comp_apply, h1]
        exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · rw [Function.comp_apply, h2]
        exact isCenter_iff.1 hc _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  · rintro ⟨n, f, rfl⟩
    refine ⟨?_, ?_, _, (isCenter_crosspolytope _).image f⟩
    · rw [AffineMap.image_convexHull, image_union, ← range_comp, ← range_comp]
      exact ⟨Finset.univ.image (f ∘ fun i => Pi.single i 1) ∪
        Finset.univ.image (f ∘ fun i => -Pi.single i 1), by
          rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ,
            image_univ]⟩
    · exact ((range_nonempty _).inl.convexHull).image f

/-- The cube `[0, 1]^n` has the center `(1/2, …, 1/2)`. -/
theorem isCenter_cube (n : ℕ) : IsCenter (Icc (0 : Fin n → ℝ) 1) fun _ => 1 / 2 := by
  refine isCenter_iff.2 fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · have := hx.2 i
    simp only [Pi.one_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at this ⊢
    linarith
  · have := hx.1 i
    simp only [Pi.one_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at this ⊢
    linarith

/-- **Zonotopes, the affine images of cubes, are centrally symmetric.** -/
theorem isCentrallySymmetric_image_cube {n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] E) :
    IsCentrallySymmetric (f '' Icc 0 1) := ⟨_, (isCenter_cube n).image f⟩

/-- **The affine images of cubes are the translates of the zonotopes** `∑ [0, v i]`. -/
theorem exists_image_cube_iff : (∃ (n : ℕ) (f : (Fin n → ℝ) →ᵃ[ℝ] E), P = f '' Icc 0 1) ↔
    ∃ (n : ℕ) (v : Fin n → E) (c : E), P = (fun x => x + c) '' zonotope Finset.univ v := by
  have key : ∀ (n : ℕ) (v : Fin n → E) (c : E),
      combinationMap c v '' Icc 0 1 = (fun x => x + c) '' zonotope Finset.univ v := by
    intro n v c
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨∑ i, x i • v i, mem_zonotope_iff.2 ⟨x, fun i _ => ⟨hx.1 i, hx.2 i⟩, rfl⟩,
        (combinationMap_apply c v x).symm⟩
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_zonotope_iff.1 hz
      exact ⟨x, ⟨fun i => (hx i (Finset.mem_univ i)).1, fun i => (hx i (Finset.mem_univ i)).2⟩,
        combinationMap_apply c v x⟩
  constructor
  · rintro ⟨n, f, rfl⟩
    refine ⟨n, fun i => f.linear (Pi.single i 1), f 0, ?_⟩
    rw [← key]
    refine image_congr fun x _ => ?_
    rw [combinationMap_apply]
    have h1 := f.map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
    rw [h1, LinearMap.pi_apply_eq_sum_univ f.linear x]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  · rintro ⟨n, v, c, rfl⟩
    exact ⟨n, combinationMap c v, (key n v c).symm⟩

end TopComb.Polytopes
