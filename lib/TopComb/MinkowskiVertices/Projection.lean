module

public import TopComb.MinkowskiVertices.Sums

@[expose] public section

/-!
# Projections of combinatorial products of simplices

Only the vertex-facet incidences of the product and its dimension are used.
In particular, the vertices need not be tuples in a Cartesian product.
-/

noncomputable section

namespace TopComb.MinkowskiVertices

open Convex Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {d : ℕ} {P : Set E}

/-- Index set for the vertices of a product of `d` simplices of dimension `d`. -/
abbrev Labels (d : ℕ) := Fin d → Fin (d + 1)

/-- Incidence description of the combinatorial type of a product of simplices.
A vertex belongs to the facet `(i,j)` exactly when its entry in position `i`
differs from `j`. -/
structure ProductType (d : ℕ) (P : Set E) : Prop where
  dim : affineDim P = d * d
  incidence : ∃ v : Labels d ≃ P.extremePoints ℝ, ∀ i j, ∃ H : Set E, IsFacet P H ∧
    ∀ p, (v p : E) ∈ H ↔ p i ≠ j

lemma ProductType.card (h : ProductType d P) : f₀ P = (d + 1) ^ d := by
  obtain ⟨v, _⟩ := h.incidence
  rw [f₀, ← Nat.card_coe_set_eq, Nat.card_congr v.symm]
  simp [Labels, Nat.card_eq_fintype_card]

/-- If a label cannot be singled out by a strict maximum, deleting this label
leaves representatives of all the vertices. -/
lemma discard {Y : Type*} [Fintype Y] {Q : Set F} (hQ : IsPolytope Q) (v : Y → F)
    (mem : ∀ i, v i ∈ Q) (cover : Q.extremePoints ℝ ⊆ Set.range v) (p : Y)
    (miss : ¬ ∃ ℓ : F →ₗ[ℝ] ℝ, ∀ q, q ≠ p → ℓ (v q) < ℓ (v p)) :
    f₀ Q ≤ Fintype.card Y - 1 := by
  classical
  have h : Q.extremePoints ℝ ⊆ Set.range (fun q : {q // q ≠ p} => v q) := by
    intro x hx
    by_contra no
    obtain ⟨q, eq⟩ := cover hx
    have e : q = p := by
      by_contra ne
      exact no ⟨⟨q, ne⟩, eq⟩
    subst q x
    obtain ⟨ℓ, hℓ⟩ := Polytopes.exists_strict_max hQ hx
    exact miss ⟨ℓ.toLinearMap, fun y ne => hℓ _ (mem y) (fun he => no ⟨⟨y, ne⟩, he⟩)⟩
  have bound := count_range _ h
  rw [Fintype.card_subtype_compl (fun q => q = p)] at bound
  simpa [f₀] using bound

/-- Supporting forms of the facets in the incidence description. -/
lemma ProductType.forms (h : ProductType d P) :
    ∃ (v : Labels d ≃ P.extremePoints ℝ) (A : Fin d → Fin (d + 1) → E →ₗ[ℝ] ℝ),
      ∀ i j p, p i ≠ j ↔ ∀ y ∈ P, A i j y ≤ A i j (v p) := by
  obtain ⟨v, hv⟩ := h.incidence
  have support (i : Fin d) (j : Fin (d + 1)) :
      ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ p, p i ≠ j ↔ ∀ y ∈ P, ℓ y ≤ ℓ (v p) := by
    obtain ⟨H, hf, inc⟩ := hv i j
    obtain ⟨ℓ, he⟩ := hf.1 hf.2.1
    refine ⟨ℓ.toLinearMap, fun p => ?_⟩
    rw [← inc, he]
    exact ⟨fun m => m.2, fun m => ⟨(v p).property.1, m⟩⟩
  choose A hA using support
  exact ⟨v, A, hA⟩

/-- Active facet indices at a vertex. -/
abbrev Active (p : Labels d) := (i : Fin d) × {j : Fin (d + 1) // j ≠ p i}

/-- The adjacent label obtained by changing the entry `i` to `j`. -/
def nextLabel (p : Labels d) (s : Active p) : Labels d := Function.update p s.1 s.2.val

lemma nextLabel_self (p : Labels d) (s : Active p) : nextLabel p s s.1 = s.2.val := by
  simp [nextLabel]

lemma nextLabel_ne (p : Labels d) (s : Active p) : nextLabel p s ≠ p := by
  intro e
  exact s.2.property ((nextLabel_self p s).symm.trans (congrFun e s.1))

lemma nextLabel_off (p : Labels d) (s t : Active p) (ne : t ≠ s) :
    nextLabel p t s.1 ≠ s.2.val := by
  rcases s with ⟨i, j⟩
  rcases t with ⟨k, l⟩
  by_cases e : i = k
  · subst k
    rw [nextLabel_self]
    exact fun h => ne (by rw [show l = j from Subtype.ext h])
  · change Function.update p k l.val i ≠ j.val
    rw [Function.update_of_ne e]
    exact j.property.symm

lemma active_card (p : Labels d) : Fintype.card (Active p) = d * d := by
  have h (i : Fin d) : Fintype.card {j : Fin (d + 1) // j ≠ p i} = d := by
    rw [Fintype.card_subtype_compl (fun j => j = p i)]
    simp
  rw [Fintype.card_sigma]
  simp [h]

variable [FiniteDimensional ℝ E]

/-- A vertex of a combinatorial product at which no projected functional has a strict
maximum over the vertex labels. -/
lemma missed_vertex (hd : 2 ≤ d) (dim : affineDim P = d * d)
    (v : Labels d ≃ P.extremePoints ℝ) (A : Fin d → Fin (d + 1) → E →ₗ[ℝ] ℝ)
    (ha : ∀ i j p, p i ≠ j ↔ ∀ y ∈ P, A i j y ≤ A i j (v p))
    (π : E →ₗ[ℝ] F) (hf : finrank ℝ F ≤ d) :
    ∃ p, ¬ ∃ ℓ : F →ₗ[ℝ] ℝ, ∀ q, q ≠ p → ℓ (π (v q)) < ℓ (π (v p)) := by
  let D := vectorSpan ℝ P
  let B := fun i j => (A i j).comp D.subtype
  let ψ := π.comp D.subtype
  have hj : Fintype.card (Fin (d + 1)) = d - 2 + 3 := by rw [Fintype.card_fin]; omega
  have hD : finrank ℝ D = d * d := dim
  have bound : finrank ℝ F + (d * (d - 2) + d) ≤ finrank ℝ D := by
    rw [hD]
    nlinarith [show d * d = d * (d - 2) + d * 2 by
      rw [← Nat.mul_add, show d - 2 + 2 = d by omega]]
  obtain ⟨u, nu, hu, p, hp⟩ := sparse_kernel (by omega : 0 < d) hj B ψ bound
  refine ⟨p, ?_⟩
  rintro ⟨ℓ, hℓ⟩
  let w : Active p → D := fun s =>
    ⟨(v (nextLabel p s) : E) - (v p : E),
      vsub_mem_vectorSpan ℝ (v (nextLabel p s)).property.1 (v p).property.1⟩
  let C : Active p → D →ₗ[ℝ] ℝ := fun s => B s.1 s.2.val
  have mp (s : Active p) := (ha s.1 s.2.val p).mp s.2.property.symm
  have diag (s : Active p) : C s (w s) < 0 := by
    change A s.1 s.2.val ((v (nextLabel p s) : E) - (v p : E)) < 0
    rw [map_sub, sub_neg]
    refine (mp s _ (v (nextLabel p s)).property.1).lt_of_ne ?_
    intro e
    apply (ha s.1 s.2.val (nextLabel p s)).mpr _ (nextLabel_self p s)
    intro y hy
    rw [e]
    exact mp s y hy
  have off (s t : Active p) (ne : t ≠ s) : C s (w t) = 0 := by
    change A s.1 s.2.val ((v (nextLabel p t) : E) - (v p : E)) = 0
    rw [map_sub, sub_eq_zero]
    exact le_antisymm (mp s _ (v (nextLabel p t)).property.1)
      ((ha s.1 s.2.val _).mp (nextLabel_off p s t ne) _ (v p).property.1)
  have dec (s : Active p) : ℓ.comp ψ (w s) < 0 := by
    change ℓ (π ((v (nextLabel p s) : E) - (v p : E))) < 0
    rw [map_sub, map_sub, sub_neg]
    exact hℓ _ (nextLabel_ne p s)
  apply edge_test ((active_card p).trans hD.symm) w C diag off (ℓ.comp ψ) dec u nu
    (fun s => hp s.1 s.2.val s.2.property)
  rw [LinearMap.comp_apply, hu, map_zero]

/-- Theorem 2.2 of arXiv:math/0702717, for an arbitrary linear map into dimension
at most `d`. -/
theorem projection_bound (hd : 2 ≤ d) (hP : IsPolytope P) (h : ProductType d P)
    (π : E →ₗ[ℝ] F) (hf : finrank ℝ F ≤ d) :
    f₀ (π '' P) ≤ f₀ P - 1 ∧ f₀ P - 1 = (d + 1) ^ d - 1 := by
  obtain ⟨v, A, ha⟩ := h.forms
  obtain ⟨p, miss⟩ := missed_vertex hd h.dim v A ha π hf
  let g : Labels d → F := fun q => π (v q)
  have cover : (π '' P).extremePoints ℝ ⊆ Set.range g := by
    intro x hx
    rw [hP.convexHull_extremePoints, LinearMap.image_convexHull] at hx
    obtain ⟨y, hy, rfl⟩ := extremePoints_convexHull_subset hx
    obtain ⟨q, hq⟩ := v.surjective ⟨y, hy⟩
    exact ⟨q, by simp [g, hq]⟩
  rw [h.card]
  refine ⟨?_, rfl⟩
  have bound := discard (hP.image_linearMap π) g (fun i => ⟨v i, (v i).property.1, rfl⟩)
    cover p miss
  simpa [Labels] using bound

end TopComb.MinkowskiVertices
