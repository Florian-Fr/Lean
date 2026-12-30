module

public import TopComb.Polytopes.AffineSections
public import Mathlib.Basic.Sign.Basic

/-!
# The signs of the vertices of a polytope with respect to a hyperplane

Let `P` be a polytope, `l` a linear functional and `c` a real number. The hyperplane `{x | l x = c}`
assigns a sign to each vertex of `P`: the sign of `l v - c`. The pair `(-l, -c)` gives the same
hyperplane and the opposite signs.

* `TopComb.PolytopeSections.vertexSigns`: the vector of these signs.
* `TopComb.PolytopeSections.SameVertexSigns`: two hyperplanes have the same signs up to a common
  change of sign. This is an equivalence relation.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239.
-/

@[expose] public section

namespace TopComb.PolytopeSections

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The signs of the vertices of `P` with respect to the hyperplane `{x | l x = c}`. -/
noncomputable def vertexSigns (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ) :
    P.extremePoints ℝ → SignType :=
  fun v => SignType.sign (l v - c)

/-- The hyperplanes `{x | l x = c}` and `{x | l' x = c'}` give the vertices of `P` the same signs,
up to a common change of sign. -/
def SameVertexSigns (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ) (l' : E →ₗ[ℝ] ℝ) (c' : ℝ) : Prop :=
  vertexSigns P l' c' = vertexSigns P l c ∨ vertexSigns P l' c' = -vertexSigns P l c

variable {P : Set E} {l l' l'' : E →ₗ[ℝ] ℝ} {c c' c'' : ℝ}

theorem vertexSigns_apply (v : P.extremePoints ℝ) :
    vertexSigns P l c v = SignType.sign (l v - c) := rfl

@[simp]
theorem vertexSigns_eq_zero_iff {v : P.extremePoints ℝ} : vertexSigns P l c v = 0 ↔ l v = c := by
  rw [vertexSigns_apply, sign_eq_zero_iff, sub_eq_zero]

@[simp]
theorem vertexSigns_eq_one_iff {v : P.extremePoints ℝ} : vertexSigns P l c v = 1 ↔ c < l v := by
  rw [vertexSigns_apply, sign_eq_one_iff, sub_pos]

@[simp]
theorem vertexSigns_eq_neg_one_iff {v : P.extremePoints ℝ} :
    vertexSigns P l c v = -1 ↔ l v < c := by
  rw [vertexSigns_apply, sign_eq_neg_one_iff, sub_neg]

theorem vertexSigns_neg : vertexSigns P (-l) (-c) = -vertexSigns P l c := by
  ext v
  rw [Pi.neg_apply, vertexSigns_apply, vertexSigns_apply, ← Left.sign_neg]
  congr 1
  simp only [LinearMap.neg_apply]
  ring

/-- The hyperplanes of `(l, c)` and `(-l, -c)` are equal. -/
theorem sameVertexSigns_neg : SameVertexSigns P l c (-l) (-c) := Or.inr vertexSigns_neg

theorem SameVertexSigns.refl (P : Set E) (l : E →ₗ[ℝ] ℝ) (c : ℝ) : SameVertexSigns P l c l c :=
  Or.inl rfl

theorem SameVertexSigns.symm (h : SameVertexSigns P l c l' c') : SameVertexSigns P l' c' l c := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

theorem SameVertexSigns.trans (h : SameVertexSigns P l c l' c')
    (h' : SameVertexSigns P l' c' l'' c'') : SameVertexSigns P l c l'' c'' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h'.trans h)
  · exact Or.inr (by rw [h', h])
  · exact Or.inr (h'.trans h)
  · exact Or.inl (by rw [h', h, neg_neg])

end TopComb.PolytopeSections
