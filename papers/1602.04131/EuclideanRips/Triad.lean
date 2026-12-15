module

public import EuclideanRips.Defs

/-!
# The triad proposition for `1`-connected maps

Proposition 2.3 of arXiv:1602.04131 (tom Dieck, Theorem 6.7.9) for `k = 1`, for a map
`f : X → C ∪ D` with `X = A ∪ B`, `f(A) ⊆ C`, `f(B) ⊆ D`, into a subset `C ∪ D` of a real normed
space covered by finitely many closed convex sets, each contained in `C` or in `D`
(`proposition_2_3`). The proof is the library's `TopComb.isOneConnected_of_triad_convexCover`.
-/

@[expose] public section

open Set TopComb

namespace EuclideanRips

/-- Proposition 2.3 of arXiv:1602.04131 for `k = 1`, for a target that is a finite union of
closed convex sets each contained in `C` or in `D`. -/
theorem proposition_2_3 {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set X} (hAB : A ∪ B = Set.univ) {C D : Set E} (Ks : Finset (Set E))
    (hKs : ∀ K ∈ Ks, IsClosed K ∧ Convex ℝ K ∧ (K ⊆ C ∨ K ⊆ D))
    (hY : C ∪ D = ⋃ K ∈ Ks, K) (f : C(X, ↥(C ∪ D))) (hfA : ∀ a ∈ A, (f a : E) ∈ C)
    (hfB : ∀ b ∈ B, (f b : E) ∈ D)
    (hA : IsOneConnected (⟨fun a : A => ⟨f a, hfA a a.2⟩, by fun_prop⟩ : C(A, C)))
    (hB : IsOneConnected (⟨fun b : B => ⟨f b, hfB b b.2⟩, by fun_prop⟩ : C(B, D)))
    (hAB0 : IsZeroConnected (⟨fun a : ↥(A ∩ B) => ⟨f a, hfA a a.2.1, hfB a a.2.2⟩, by fun_prop⟩ :
      C(↥(A ∩ B), ↥(C ∩ D)))) :
    IsOneConnected f :=
  isOneConnected_of_triad_convexCover hAB Ks hKs hY f hfA hfB hA hB hAB0

end EuclideanRips
