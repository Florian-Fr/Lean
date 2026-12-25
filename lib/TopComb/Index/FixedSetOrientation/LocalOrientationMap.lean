module

public import TopComb.Index.FixedSetOrientation.EmbeddingIndex

/-!
# Points with local orientations

An open embedding maps the points with a local orientation of its source to those of its target.
These maps are compatible with compositions and with the change of the sign, and for an embedding of
a connected oriented manifold into itself the sign is the local index.

* `TopComb.EmbeddingIndex.OrientedPoint`: the points with a local orientation;
* `TopComb.EmbeddingIndex.OrientedPoint.map`: the image under an open embedding;
* `TopComb.EmbeddingIndex.OrientedPoint.sign`: the change of the sign;
* `TopComb.EmbeddingIndex.OrientedPoint.map_orientation`: the image of the local orientations.
-/

@[expose] public section

noncomputable section

open Set Topology Module TauCeti

namespace TopComb.EmbeddingIndex

/-- A point with a local orientation in degree `n`. -/
abbrev OrientedPoint (M : Type) [TopologicalSpace M] (n : ℕ) : Type :=
  Σ x : M, LocalOrientation M x n

namespace OrientedPoint

variable {P N Q : Type} [TopologicalSpace P] [TopologicalSpace N] [T1Space N]
  [TopologicalSpace Q] [T1Space Q] {n : ℕ}

/-- The image of a point with a local orientation under an open embedding. -/
def map {j : P → N} (hj : IsOpenEmbedding j) (z : OrientedPoint P n) : OrientedPoint N n :=
  ⟨j z.1, hj.localOrientationEquiv z.1 n z.2⟩

/-- Change of the local orientation for a sign different from `1`. -/
def sign (s : ℤ) (z : OrientedPoint P n) : OrientedPoint P n :=
  if s = 1 then z else ⟨z.1, -z.2⟩

theorem map_congr {j j' : P → N} (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j') (h : j = j')
    (z : OrientedPoint P n) : map hj z = map hj' z := by
  subst h
  rfl

theorem map_map {j : P → N} {k : N → Q} (hj : IsOpenEmbedding j) (hk : IsOpenEmbedding k)
    (z : OrientedPoint P n) : map hk (map hj z) = map (hk.comp hj) z :=
  Sigma.ext rfl (heq_of_eq (DFunLike.congr_fun
    (IsOpenEmbedding.localOrientationEquiv_trans hj hk z.1 n) z.2))

theorem map_sign {j : P → N} (hj : IsOpenEmbedding j) (s : ℤ) (z : OrientedPoint P n) :
    map hj (sign s z) = sign s (map hj z) := by
  unfold sign
  split_ifs
  · rfl
  · exact Sigma.ext rfl (heq_of_eq (IsOpenEmbedding.localOrientationEquiv_neg hj z.1 z.2))

theorem sign_sign {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (z : OrientedPoint P n) :
    sign s (sign t z) = sign (s * t) z := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact Sigma.ext rfl (heq_of_eq (neg_neg z.2))

theorem sign_one (z : OrientedPoint P n) : sign 1 z = z := rfl

variable {E : Type} [T2Space P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E P]

/-- **The image of the local orientations** under an open embedding of a connected oriented manifold
into itself. -/
theorem map_orientation [ConnectedSpace P] (o : HomologicalOrientation P E n)
    (hE : finrank ℝ E = n) {h : C(P, P)} (hh : IsOpenEmbedding h) (x : P) :
    map hh ⟨x, o x⟩ = sign (o.localIndex o h x) ⟨h x, o (h x)⟩ := by
  have h₁ := localOrientationEquiv_apply o hE hh x
  unfold sign
  split_ifs at h₁ ⊢ <;> exact Sigma.ext rfl (heq_of_eq h₁)

end OrientedPoint

end TopComb.EmbeddingIndex
