module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Order.Filter.Finite
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generic frameworks

A *framework* in `K^d` with the vertex set `V` is a map `p : V → Fin d → K`. A property of
frameworks holds *generically* if there is a nonzero polynomial `f` in the coordinates such that
every framework `p` with `f p ≠ 0` has the property. These properties form a filter,
`genericFrameworks V d K`. If the field `K` is infinite, the filter is proper: a property that holds
generically holds for some framework.

* `TopComb.Rigidity.exists_forall_rank_map_le`: **semicontinuity of the rank**. For a matrix over a
  commutative ring `R` and a homomorphism `φ₀` from `R` to a field there is `f` with `φ₀ f ≠ 0` such
  that the rank of the image of the matrix under `φ₀` is at most the rank of its image under each
  homomorphism `φ` to a field with `φ f ≠ 0`.
* `TopComb.Rigidity.eventually_rank_map_eval_le`: the ranks of a matrix with polynomial entries at a
  special framework are at most the ranks at the generic frameworks.
* `TopComb.Rigidity.tendsto_restrict`: the restriction of a generic framework to a subset of the
  vertices is generic.
-/

@[expose] public section

open Filter MvPolynomial

namespace TopComb.Rigidity

/-- **Semicontinuity of the rank.** Let `M` be a matrix over a commutative ring `R` and let `φ₀` be
a homomorphism from `R` to a field. There is an element `f` of `R`, a minor of `M`, such that
`φ₀ f ≠ 0`, and for every homomorphism `φ` to a field with `φ f ≠ 0` the rank of `φ(M)` is at least
the rank of `φ₀(M)`. -/
theorem exists_forall_rank_map_le {m n R K L : Type*} [Finite m] [Fintype n] [CommRing R] [Field K]
    [Field L] (M : Matrix m n R) (φ₀ : R →+* K) :
    ∃ f : R, φ₀ f ≠ 0 ∧ ∀ φ : R →+* L, φ f ≠ 0 → (M.map φ₀).rank ≤ (M.map φ).rank := by
  obtain ⟨r, c, h⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl (M.map φ₀).rank)
  refine ⟨(M.submatrix r c).det, ?_, fun φ hφ => ?_⟩
  · rwa [RingHom.map_det]
  · refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, ?_⟩
    rwa [RingHom.map_det] at hφ

variable {V W : Type*} {d : ℕ} {K : Type*} [Field K]

/-- The value of a polynomial in the coordinates at a framework. -/
def evalAt (p : V → Fin d → K) : MvPolynomial (V × Fin d) K →+* K := eval fun x => p x.1 x.2

@[simp] theorem evalAt_X (p : V → Fin d → K) (v : V) (i : Fin d) : evalAt p (X (v, i)) = p v i :=
  eval_X _

variable (V d K) in
/-- The filter of generic frameworks: a set belongs to it if it contains the complement of the zero
set of a nonzero polynomial in the coordinates. -/
def genericFrameworks : Filter (V → Fin d → K) where
  sets := {s | ∃ f : MvPolynomial (V × Fin d) K, f ≠ 0 ∧ ∀ p, evalAt p f ≠ 0 → p ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨f, hf, h⟩ hst => ⟨f, hf, fun p hp => hst (h p hp)⟩
  inter_sets := fun ⟨f, hf, h⟩ ⟨g, hg, h'⟩ => ⟨f * g, mul_ne_zero hf hg, fun p hp => by
    rw [map_mul] at hp
    exact ⟨h p (left_ne_zero_of_mul hp), h' p (right_ne_zero_of_mul hp)⟩⟩

theorem eventually_genericFrameworks_iff {P : (V → Fin d → K) → Prop} :
    (∀ᶠ p in genericFrameworks V d K, P p) ↔
      ∃ f : MvPolynomial (V × Fin d) K, f ≠ 0 ∧ ∀ p, evalAt p f ≠ 0 → P p := Iff.rfl

/-- A nonzero polynomial does not vanish at the generic frameworks. -/
theorem eventually_evalAt_ne_zero {f : MvPolynomial (V × Fin d) K} (hf : f ≠ 0) :
    ∀ᶠ p in genericFrameworks V d K, evalAt p f ≠ 0 := ⟨f, hf, fun _ h => h⟩

/-- Over an infinite field a property of the generic frameworks holds for some framework. -/
instance neBot_genericFrameworks [Infinite K] : (genericFrameworks V d K).NeBot := by
  refine ⟨fun h => ?_⟩
  have h0 : (∅ : Set (V → Fin d → K)) ∈ genericFrameworks V d K := h ▸ mem_bot
  obtain ⟨f, hf, h⟩ := h0
  refine hf (MvPolynomial.funext fun x => ?_)
  by_contra h'
  exact h (fun v i => x (v, i)) (by rwa [map_zero] at h')

/-- **Semicontinuity of the rank.** The rank at a framework `p₀` of a matrix with polynomial entries
is at most the rank at the generic frameworks. -/
theorem eventually_rank_map_eval_le {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n (MvPolynomial (V × Fin d) K)) (p₀ : V → Fin d → K) :
    ∀ᶠ p in genericFrameworks V d K, (M.map (evalAt p₀)).rank ≤ (M.map (evalAt p)).rank := by
  obtain ⟨f, hf, h⟩ := exists_forall_rank_map_le (L := K) M (evalAt p₀)
  exact ⟨f, fun h0 => hf (by rw [h0, map_zero]), fun p hp => h _ hp⟩

/-- The restriction of a generic framework along an injective map of the vertices is generic. -/
theorem tendsto_restrict {f : W → V} (hf : Function.Injective f) :
    Tendsto (fun p : V → Fin d → K => p ∘ f) (genericFrameworks V d K)
      (genericFrameworks W d K) := by
  rintro s ⟨g, hg, h⟩
  have hinj : Function.Injective (Prod.map f (id : Fin d → Fin d)) :=
    hf.prodMap Function.injective_id
  refine ⟨rename (Prod.map f id) g, fun h0 => hg (rename_injective _ hinj (by rw [h0, map_zero])),
    fun p hp => h _ ?_⟩
  rwa [evalAt, eval_rename] at hp

end TopComb.Rigidity
