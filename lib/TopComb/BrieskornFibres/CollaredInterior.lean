module

public import TopComb.CircleBoundaryIndex.InteriorManifold

@[expose] public section

/-!
# The collared interior of a compact manifold

`TopComb.BrieskornFibres.exists_collaredInterior`: a compact smooth manifold with boundary has a
collar, and its interior is an open subset that is a smooth manifold without boundary. A space with
a collar is homotopy equivalent to its interior (`TopComb.BrieskornFibres.interiorEquiv`).
-/

noncomputable section

open Set Function Manifold Topology TauCeti TopComb.Whitney

open scoped ContDiff Manifold ContinuousMap

namespace TopComb.BrieskornFibres

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W] [CompactSpace W]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  [IsManifold (𝓡 m) ∞ S] [T2Space S] [CompactSpace S] [Nonempty S] {j : S → W}

/-- **The collared interior**: let `j : S → W` be a smooth embedding with image the boundary of the
compact manifold `W`. There are a collar `c` of `W` that starts at `j` and an open embedding
`e : X → W` of a manifold without boundary onto the interior of `W`. -/
theorem exists_collaredInterior
    (hj : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin m)) (𝓡∂ (m + 1)) j)
    (hjb : range j = (𝓡∂ (m + 1)).boundary W) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X)
      (_ : Nonempty X) (e : X → W) (c : ClosedCollar W S),
      IsOpenEmbedding e ∧ range e = {x | 0 < c.dist x} ∧
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ X ∧ (∀ y, c.incl y = j y) ∧
      c.boundary = (𝓡∂ (m + 1)).boundary W := by
  let _ : MulAction Circle W :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let _ : MulAction Circle S :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W := ⟨contMDiff_snd⟩
  have : ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S := ⟨contMDiff_snd⟩
  obtain ⟨X, hX, hc, -, hne, e, c, he, hr, hm, -, -, -, hi, hb, -⟩ :=
    exists_interiorManifold (G := Circle) (𝓡 1) hj hjb fun _ _ => rfl
  exact ⟨X, hX, hc, hne, e, c, he, hr, hm, hi, hb⟩

omit [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W]
  [CompactSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [IsManifold (𝓡 m) ∞ S] [T2Space S]
  [CompactSpace S] [Nonempty S] in
theorem dist_pushIn_pos (c : ClosedCollar W S) {s : unitInterval} {x : W}
    (h : 0 < c.dist x ∨ s = 1) : 0 < c.dist (c.pushIn (s, x)) := by
  rw [c.dist_pushIn]
  rcases h with h | rfl
  · exact lt_max_of_lt_left h
  · exact lt_max_of_lt_right (by simpa using half_pos c.size_pos)

/-- **A collared space is homotopy equivalent to its interior.** -/
def interiorEquiv {W S : Type} [TopologicalSpace W] [TopologicalSpace S] (c : ClosedCollar W S) :
    W ≃ₕ {x | 0 < c.dist x} where
  toFun := ⟨fun x => ⟨c.pushIn (1, x), dist_pushIn_pos c (.inr rfl)⟩,
    (c.continuous_pushIn.comp (by fun_prop)).subtype_mk _⟩
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ⟨.symm
    { toFun := c.pushIn
      continuous_toFun := c.continuous_pushIn
      map_zero_left := c.pushIn_zero
      map_one_left := fun _ => rfl }⟩
  right_inv := ⟨.symm
    { toFun := fun p => ⟨c.pushIn (p.1, p.2.1), dist_pushIn_pos c (.inl p.2.2)⟩
      continuous_toFun := (c.continuous_pushIn.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (c.pushIn_zero x.1)
      map_one_left := fun _ => rfl }⟩

end TopComb.BrieskornFibres
