module

public import TopComb.Unknot.Lemma23
public import TopComb.Unknot.CylCollapse

@[expose] public section

/-!
# Hanging blisters: the interface

Statement only: `TopComb.BlisterStmt` is proved in `BlisterProof.lean` and consumed by the stage
of Lemma 23 (`TopComb.Unknot.Lemma23Stage`).

**Setting** (one stage of Zeeman's Lemma 23). `C = v * K` is a geometric cone whose base top
simplices have `c + 1` vertices (`TopComb.IsConeComplex C v (c + 1)`). `C₀ = v * K^{(c-1)}` is the cone
on the codimension-one skeleton (`TopComb.coneSkelSpace C v c`). `T` triangulates `|C₀|`,
refining `C`, and the double-point set `L = |TL|` is a subcomplex `TL ≤ T` of dimension
`≤ c - 1` (faces of at most `c` vertices). Zeeman's condition (1) holds: `v ∉ L`, and every line
through `v` meets `L` in finitely many points.

**Conclusion.** For every `δ > 0`, each top simplex `B` of `TL` (`#B = c`) gets a blister
`Z B` inside a top simplex `Σ_B = v * D B` of `C`,
with bottom and top, satisfying:
* (H) from every point of `Z B`, the upward segment in direction `u_B = v - centroid (D B)` stays
  in `Z B` up to its exit point from `Σ_B`, and that exit point lies in the bottom;
* (F) no boundary face of `Z B` is parallel to `u_B`, in the form used: a point strictly inside a
  `u_B`-segment of `Z B` is interior to `Z B` relative to `aff Σ_B`;
* (T) (for the collapse onto the tops) a direction `u'` along which the topmost points of `Z B` form
  exactly its top, which is closed;
* (B1) distinct blisters meet only inside `B ∩ B'`;
* (B2) `Z B ∩ |C₀| = bottom B`;
* (B3) `Z B ∩ L = conv B`;
* `Z B` is the hull of `B` and finitely many points (`a`, `a±`, `b`) within `δ` of the centroid
  of `B`;
* the raising map `e_B`: a PL homeomorphism from the bottom onto the top, fixing their common
  part `a · Ḃ`.
-/

noncomputable section

open Set Geometry Metric

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cone on the skeleton: the union of the faces `s` of `C` with `#(s \ {v}) ≤ c`. For a cone
whose base top simplices have `c + 1` vertices this is `|C₀| = |v * K^{(c-1)}|`. -/
def coneSkelSpace [DecidableEq E] (C : SimplicialComplex ℝ E) (v : E) (c : ℕ) : Set E :=
  {x | ∃ s ∈ C.faces, (s.erase v).card ≤ c ∧ x ∈ convexHull ℝ (s : Set E)}

/-- The centroid of a finset. -/
def finsetCentroid (s : Finset E) : E := ∑ y ∈ s, (s.card : ℝ)⁻¹ • y

/-- **Hanging blisters** (interface). See the module docstring for the setting and the meaning of
each clause. -/
def BlisterStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (C : SimplicialComplex ℝ E) (v : E) (c : ℕ), IsConeComplex C v (c + 1) →
    ∀ (T TL : SimplicialComplex ℝ E), T.faces.Finite → TL ≤ T →
      T.space = coneSkelSpace C v c →
      (∀ s ∈ T.faces, ∃ f ∈ C.faces, (f.erase v).card ≤ c ∧
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (f : Set E)) →
      (∀ s ∈ TL.faces, s.card ≤ c) →
      v ∉ TL.space → (∀ y, y ≠ v → {t : ℝ | v + t • (y - v) ∈ TL.space}.Finite) →
    ∀ δ > (0 : ℝ), ∃ (D : Finset E → Finset E) (Z bot top : Finset E → Set E)
      (e : Finset E → E → E),
      ∀ B ∈ TL.faces, B.card = c →
        -- the blister lives in the top simplex `Σ_B = v * D B` of `C`
        (v ∉ D B ∧ (D B).card = c + 1 ∧ insert v (D B) ∈ C.faces ∧
          Z B ⊆ convexHull ℝ (insert v (D B) : Set E)) ∧
        -- shape: the hull of `B` and finitely many points within `δ` of the centroid of `B`
        (∃ W : Finset E, (W : Set E) ⊆ ball (finsetCentroid B) δ ∧
          Z B = convexHull ℝ ((B : Set E) ∪ (W : Set E))) ∧
        convexHull ℝ (B : Set E) ⊆ bot B ∧ bot B ⊆ Z B ∧ top B ⊆ Z B ∧
        top B ∩ convexHull ℝ (B : Set E) ⊆ ⋃ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) ∧
        -- (Fr1) `Ḃ ⊆ top`
        (∀ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E) ⊆ top B) ∧
        -- (Fr2) the frontier of the bottom in `|C₀|` lies in the top
        (∀ x ∈ bot B \ top B, ∃ ε > (0 : ℝ), ball x ε ∩ coneSkelSpace C v c ⊆ bot B) ∧
        -- (H)
        (∀ p ∈ Z B, ∃ s : ℝ, 0 ≤ s ∧ p + s • (v - finsetCentroid (D B)) ∈ bot B ∧
          segment ℝ p (p + s • (v - finsetCentroid (D B))) ⊆ Z B ∧
          ∀ t > s, p + t • (v - finsetCentroid (D B)) ∉ convexHull ℝ (insert v (D B) : Set E)) ∧
        -- (F), in interior form: a point strictly inside a `u_B`-segment of `Z B` is an interior
        -- point of `Z B` relative to the affine span of `Σ_B`
        (∀ p ∈ Z B, ∀ t : ℝ, 0 < t → p + t • (v - finsetCentroid (D B)) ∈ Z B →
          ∀ s ∈ Ioo (0 : ℝ) t, ∃ ε > (0 : ℝ), ∀ w ∈ vectorSpan ℝ (insert v (D B) : Set E),
            ‖w‖ < ε → p + s • (v - finsetCentroid (D B)) + w ∈ Z B) ∧
        -- (T): a direction `u'` in `aff Σ_B` along which the topmost points of `Z B` are
        -- exactly its top (case 1: `u' = (a + b)/2 − B̂`; case 2: `u' = −u_B`), and the top is
        -- closed
        (∃ u' ∈ vectorSpan ℝ (insert v (D B) : Set E), u' ≠ 0 ∧
          Cyl.topSet (Z B) u' = top B) ∧ IsClosed (top B) ∧
        -- (B1)
        (∀ B' ∈ TL.faces, B'.card = c → B' ≠ B →
          Z B ∩ Z B' ⊆ convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E)) ∧
        -- (B2), (B3)
        Z B ∩ coneSkelSpace C v c = bot B ∧ Z B ∩ TL.space = convexHull ℝ (B : Set E) ∧
        -- the raising map: PL, injective, bottom onto top, fixing their common part
        (∃ Tb : SimplicialComplex ℝ E, Tb.faces.Finite ∧ Tb.space = bot B ∧
          ∀ s ∈ Tb.faces, ∃ A : E →ᵃ[ℝ] E, EqOn (e B) A (convexHull ℝ (s : Set E))) ∧
        InjOn (e B) (bot B) ∧ e B '' bot B = top B ∧ ∀ x ∈ bot B ∩ top B, e B x = x

end TopComb
