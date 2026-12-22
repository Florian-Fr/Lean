module

public import KushkuleyBalanov.Chapter1.TopologicalSphere

/-!
# Extension over a closed invariant union

For the comparison argument of Kushkuley and Balanov, Chapter 2, Lemma 2.2,
Corollary 1.4 can be applied to a union of closed invariant subsets. Only
the second subset needs a dimension bound.
-/

@[expose] public section

open Set TopologicalSpace Metric Module TopComb

namespace KushkuleyBalanov

variable {G X V : Type*} [Group G] [Finite G] [TopologicalSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}

/-- Extend a sphere-valued equivariant map across a closed invariant set of
dimension at most that of the sphere. The given domain may have larger dimension. -/
theorem exists_extension_on_union (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hv : n < finrank ℝ V) {A B : Set X} (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
    (hfree : ∀ x ∉ A, ∀ g : G, g • x = x → g = 1)
    (hb : IsClosed B) (hj : ∀ g : G, ∀ b ∈ B, g • b ∈ B) (hd : HasCoveringDimLE B n)
    (f : C(A, sphere (0 : V) 1))
    (hf : ∀ g : G, ∀ a : A, (f ⟨g • (a : X), hi g a a.2⟩ : V) = ρ g (f a)) :
    ∃ (hu : ∀ g : G, ∀ a ∈ A ∪ B, g • a ∈ A ∪ B) (F : C(↥(A ∪ B), sphere (0 : V) 1)),
      (∀ g : G, ∀ x : ↥(A ∪ B), (F ⟨g • (x : X), hu g x x.2⟩ : V) = ρ g (F x)) ∧
      ∀ a : A, F ⟨a, Or.inl a.2⟩ = f a := by
  let _ : MulAction G (sphere (0 : V) 1) := MulAction.compHom _ (sphereActionHom ρ hρ)
  have : ContinuousConstSMul G (sphere (0 : V) 1) := ⟨continuous_sphereActionHom ρ hρ⟩
  obtain ⟨hu, F, hF, hFa⟩ := exists_extension_on_union_sphere hv ha hi hfree hb hj hd f
    (fun g a => Subtype.ext (hf g a))
  exact ⟨hu, F, fun g x => congrArg Subtype.val (hF g x), hFa⟩

end KushkuleyBalanov
