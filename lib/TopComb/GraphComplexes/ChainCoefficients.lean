module

public import TopComb.Simplicial.OrientedChains
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The coefficient of a vertex in a simplicial chain

Let `v` be a vertex. A simplicial chain `c` (`TopComb.SetChain`) can be written in a unique way as
`c = v * a + b`, where no face of `a` or `b` contains `v`, and `v * a` is the join
`TopComb.SetChain.cone`. The chain `a` is the *coefficient* of `v` in `c`.

* `TopComb.GraphComplexes.coef R v`: the linear map `c ↦ a`.
* `TopComb.GraphComplexes.coef_cone`, `TopComb.GraphComplexes.coef_of_avoids`,
  `TopComb.GraphComplexes.coef_cone_of_ne`: the coefficient of `v` in `v * a`, in a chain without
  `v`, and in `w * a`.
* `TopComb.GraphComplexes.avoids_sub_cone_coef`: the decomposition.
* `TopComb.GraphComplexes.exists_factor`: a linear functional that vanishes on the elements of a
  subspace in the kernel of `f` factors through `f` on the subspace.
* `TopComb.GraphComplexes.coef_bd`: taking the coefficient of `v` anticommutes with the boundary.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.GraphComplexes

open SetChain

/-- A linear functional that vanishes on the elements of `C` in the kernel of `f` factors through
`f` on `C`. -/
theorem exists_factor {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (C : Submodule K M) (f : M →ₗ[K] N) (g : M →ₗ[K] K)
    (h : ∀ x ∈ C, f x = 0 → g x = 0) : ∃ k : N →ₗ[K] K, ∀ x ∈ C, k (f x) = g x := by
  have h1 : g.domRestrict C ∈ LinearMap.range (f.domRestrict C).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun x hx => h x x.2 hx
  obtain ⟨k, hk⟩ := h1
  exact ⟨k, fun x hx => LinearMap.congr_fun hk ⟨x, hx⟩⟩

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-- The coefficient of the vertex `v` in a chain: the face `s` goes to `0` if `v ∉ s`, and to
`± (s \ {v})` with the sign of moving `v` to the front if `v ∈ s`. -/
def coef (v : α) : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) :=
  linearCombination R fun s => if v ∈ s then sgn R s v • single (s.erase v) 1 else 0

variable {R}

theorem coef_single_of_mem {v : α} {s : Finset α} (h : v ∈ s) (r : R) :
    coef R v (single s r) = (r * sgn R s v) • single (s.erase v) 1 := by
  rw [coef, linearCombination_single, ite_eq_left h, smul_smul]

theorem coef_single_of_notMem {v : α} {s : Finset α} (h : v ∉ s) (r : R) :
    coef R v (single s r) = 0 := by
  rw [coef, linearCombination_single, ite_eq_right h, smul_zero]

theorem coef_of_avoids {v : α} {c : Finset α →₀ R} (h : Avoids R v c) : coef R v c = 0 := by
  rw [coef, linearCombination_apply, Finsupp.sum]
  refine sum_eq_zero fun s hs => ?_
  rw [ite_eq_right (h s (Finsupp.mem_support_iff.1 hs)), smul_zero]

omit [LinearOrder α] in
/-- Linear maps that agree on the faces in the support of `c` agree on `c`. -/
theorem map_congr_of_support {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (Finset α →₀ R) →ₗ[R] M} {c : Finset α →₀ R}
    (h : ∀ s, c s ≠ 0 → f (single s 1) = g (single s 1)) : f c = g c := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← smul_single_one, map_smul, map_smul, h s (Finsupp.mem_support_iff.1 hs)]

theorem coef_cone {v : α} {c : Finset α →₀ R} (h : Avoids R v c) :
    coef R v (cone R v c) = c := by
  refine map_congr_of_support (f := coef R v ∘ₗ cone R v) (g := LinearMap.id) fun s hs => ?_
  have hv := h s hs
  rw [LinearMap.comp_apply, LinearMap.id_apply, cone_single, one_smul, coneFace_of_notMem R hv,
    map_smul, coef_single_of_mem (mem_insert_self v s), erase_insert hv, smul_smul, one_mul,
    sgn_sq, one_smul]

/-- `v * (coefficient of v)` consists of the faces that contain `v`. -/
theorem cone_coef_single_of_mem {v : α} {s : Finset α} (h : v ∈ s) :
    cone R v (coef R v (single s 1)) = single s 1 := by
  rw [coef_single_of_mem h, map_smul, cone_single, one_smul,
    coneFace_of_notMem R (notMem_erase v s), insert_erase h, smul_smul, one_mul, sgn_sq, one_smul]

theorem avoids_coef (v : α) (c : Finset α →₀ R) : Avoids R v (coef R v c) := by
  intro t ht hv
  rw [coef, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at ht
  obtain ⟨s, -, hst⟩ := exists_ne_zero_of_sum_ne_zero ht
  by_cases hs : v ∈ s
  · rw [ite_eq_left hs, Finsupp.smul_apply, Finsupp.smul_apply] at hst
    have h : s.erase v = t := by
      by_contra hne
      exact right_ne_zero_of_smul (right_ne_zero_of_smul hst) (single_eq_of_ne' hne)
    exact notMem_erase v s (h ▸ hv)
  · rw [ite_eq_right hs] at hst
    simp at hst

/-- The decomposition of a chain: the remaining part has no face with the vertex `v`. -/
theorem avoids_sub_cone_coef (v : α) (c : Finset α →₀ R) :
    Avoids R v (c - cone R v (coef R v c)) := by
  have key : ∀ s : Finset α, Avoids R v (single s (1 : R) - cone R v (coef R v (single s 1))) := by
    intro s t ht hv
    by_cases hs : v ∈ s
    · rw [cone_coef_single_of_mem hs, sub_self] at ht
      exact ht rfl
    · rw [coef_single_of_notMem hs, map_zero, sub_zero] at ht
      have : s = t := by
        by_contra hne
        exact ht (single_eq_of_ne' hne)
      exact hs (this ▸ hv)
  intro t ht hv
  have h : c - cone R v (coef R v c) =
      ∑ s ∈ c.support, c s • (single s (1 : R) - cone R v (coef R v (single s 1))) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← smul_single_one, map_smul, map_smul, smul_sub]
  rw [h, Finsupp.finsetSum_apply] at ht
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero ht
  rw [Finsupp.smul_apply] at hs
  exact key s t (right_ne_zero_of_smul hs) hv

omit [LinearOrder α] in
theorem avoids_add {v : α} {c d : Finset α →₀ R} (hc : Avoids R v c) (hd : Avoids R v d) :
    Avoids R v (c + d) := by
  intro s hs
  by_cases h : c s = 0
  · exact hd s fun h' => hs (by rw [Finsupp.add_apply, h, h', add_zero])
  · exact hc s h

theorem avoids_cone_of_ne {v w : α} (h : v ≠ w) {c : Finset α →₀ R} (hc : Avoids R v c) :
    Avoids R v (cone R w c) := by
  intro s hs hv
  obtain ⟨t, ht, -, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  rcases mem_insert.1 hv with hv | hv
  exacts [h hv, hc t ht hv]

theorem coef_cone_of_ne {v w : α} (h : v ≠ w) (c : Finset α →₀ R) :
    coef R v (cone R w c) = - cone R w (coef R v c) := by
  have hc : c = cone R v (coef R v c) + (c - cone R v (coef R v c)) := by abel
  conv_lhs => rw [hc]
  rw [map_add, map_add, cone_cone, map_neg,
    coef_cone (avoids_cone_of_ne h (avoids_coef v c)),
    coef_of_avoids (avoids_cone_of_ne h (avoids_sub_cone_coef v c)), add_zero]

theorem coef_coef (v w : α) (c : Finset α →₀ R) :
    coef R v (coef R w c) = -coef R w (coef R v c) := by
  by_cases h : v = w
  · subst h
    rw [coef_of_avoids (avoids_coef v c), neg_zero]
  have hc : c = cone R w (coef R w c) + (c - cone R w (coef R w c)) := by abel
  have hd := avoids_sub_cone_coef w c
  have h1 : coef R v c = -cone R w (coef R v (coef R w c)) +
      coef R v (c - cone R w (coef R w c)) := by
    conv_lhs => rw [hc]
    rw [map_add, coef_cone_of_ne h]
  have h2 : ∀ {d : Finset α →₀ R}, Avoids R w d → Avoids R w (coef R v d) := by
    intro d hd s hs hw
    rw [coef, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at hs
    obtain ⟨t, ht, hts⟩ := exists_ne_zero_of_sum_ne_zero hs
    by_cases hv : v ∈ t
    · rw [ite_eq_left hv, Finsupp.smul_apply, Finsupp.smul_apply] at hts
      have h : t.erase v = s := by
        by_contra hne
        exact right_ne_zero_of_smul (right_ne_zero_of_smul hts) (single_eq_of_ne' hne)
      exact hd t (Finsupp.mem_support_iff.1 ht) (mem_of_mem_erase (h ▸ hw))
    · rw [ite_eq_right hv] at hts
      simp at hts
  rw [h1, map_add, map_neg, coef_cone (h2 (avoids_coef w c)), coef_of_avoids (h2 hd), add_zero,
    neg_neg]

/-- **Coefficient and boundary**: `c ↦ (coefficient of v)` anticommutes with the boundary. -/
theorem coef_bd (v : α) (c : Finset α →₀ R) : coef R v (bd R c) = -bd R (coef R v c) := by
  have hc : c = cone R v (coef R v c) + (c - cone R v (coef R v c)) := by abel
  conv_lhs => rw [hc]
  rw [map_add, map_add, bd_cone_eq, map_sub, coef_of_avoids (avoids_coef v c),
    coef_cone (avoids_bd R (avoids_coef v c)),
    coef_of_avoids (avoids_bd R (avoids_sub_cone_coef v c)), add_zero, zero_sub]

end TopComb.GraphComplexes
