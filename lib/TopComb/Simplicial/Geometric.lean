module

public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Polytope.Cyclic

/-!
# Geometric simplicial complexes and geometric realizations

Basic facts of Chapter 1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003),
for Mathlib's geometric simplicial complexes `Geometry.SimplicialComplex ℝ E` (faces given by their
vertex sets) and abstract simplicial complexes `AbstractSimplicialComplex V`:
* `affineIndependent_iff_linearIndependent_prod_one`, `affineIndependent_fin_iff`: points are
  affinely independent iff the augmented vectors `(1, vᵢ)` are linearly independent, iff the
  differences `vᵢ - v₀` are (Lemma 1.3.2);
* `exists_simplicialComplex_faces_simplex`: the faces of a simplex form a simplicial complex
  (Lemma 1.3.6);
* `IsGeometricRealization`: a geometric complex `Δ` realizes an abstract complex `K` through an
  injective vertex map `f` when the faces of `Δ` are the images of the faces of `K`;
* `exists_isGeometricRealization_of_affineIndependent`: an injective vertex map under which the
  union of any two faces is affinely independent gives a realization (Lemma 1.6.2);
* `exists_isGeometricRealization_euclidean`: a finite complex of dimension at most `d` has a
  geometric realization in `ℝ^{2d+1}`, with vertices on the moment curve (Theorem 1.6.1).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Simplicial

section Independence

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Lemma 1.3.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, second criterion: a family of
points is affinely independent iff the augmented vectors `(1, vᵢ)` are linearly independent. -/
theorem affineIndependent_iff_linearIndependent_prod_one (v : ι → E) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ fun i => ((1 : ℝ), v i) := by
  rw [affineIndependent_iff, linearIndependent_iff']
  refine forall₂_congr fun s w => ?_
  have h : ∑ i ∈ s, w i • ((1 : ℝ), v i) = (∑ i ∈ s, w i, ∑ i ∈ s, w i • v i) := by
    rw [Prod.ext_iff]
    simp [Prod.fst_sum, Prod.snd_sum]
  rw [h, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero]
  exact ⟨fun H h' => H h'.1 h'.2, fun H h1 h2 => H ⟨h1, h2⟩⟩

/-- Lemma 1.3.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, first criterion: points
`v₀, …, v_k` are affinely independent iff `v₁ - v₀, …, v_k - v₀` are linearly independent. -/
theorem affineIndependent_fin_iff {k : ℕ} (v : Fin (k + 1) → E) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ fun i : Fin k => v i.succ - v 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  let e : Fin k ≃ {x : Fin (k + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => by simp
      right_inv := fun x => by simp }
  rw [← linearIndependent_equiv e]
  rfl

end Independence

section Complexes

variable {V E : Type*} [DecidableEq V] [AddCommGroup E] [Module ℝ E] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- Lemma 1.3.6 of J. Matoušek, *Using the Borsuk–Ulam Theorem*: the faces of a simplex form a
simplicial complex. For an affinely independent finite set `S`, the nonempty subsets of `S` are
the faces of a geometric simplicial complex. -/
theorem exists_simplicialComplex_faces_simplex (S : Finset E)
    (hS : AffineIndependent ℝ ((↑) : S → E)) :
    ∃ Δ : Geometry.SimplicialComplex ℝ E, Δ.faces = {s | s.Nonempty ∧ s ⊆ S} := by
  refine ⟨{ faces := {s | s.Nonempty ∧ s ⊆ S},
             isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht => ⟨ht, hts.trans hs.2⟩⟩,
             indep := fun hs => hS.mono (Finset.coe_subset.mpr hs.2),
             inter_subset_convexHull := fun {s t} hs ht => ?_ }, rfl⟩
  rw [AffineIndependent.convexHull_inter hS hs.2 ht.2]

/-- A geometric simplicial complex `Δ` is a *geometric realization* of an abstract simplicial
complex `K` through the vertex map `f` if `f` is injective and the faces of `Δ` are the images of
the faces of `K` (Section 1.5 of J. Matoušek, *Using the Borsuk–Ulam Theorem*). Then `F ↦ f(F)`
is an isomorphism of `K` with the abstract complex of `Δ`, and `Δ` has the simplices
`conv f(F)`. -/
def IsGeometricRealization (K : AbstractSimplicialComplex V) (Δ : Geometry.SimplicialComplex ℝ E)
    (f : V → E) : Prop :=
  Function.Injective f ∧ Δ.faces = {s | ∃ F ∈ K, F.image f = s}

/-- Lemma 1.6.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*: if `f` is injective on the
vertices and maps the union of any two faces to an affinely independent set, then the simplices
`conv f(F)` form a geometric realization of `K`. -/
theorem exists_isGeometricRealization_of_affineIndependent (K : AbstractSimplicialComplex V)
    (f : V → E) (hf : Function.Injective f)
    (hind : ∀ F ∈ K, ∀ G ∈ K, AffineIndependent ℝ ((↑) : ((F ∪ G).image f : Set E) → E)) :
    ∃ Δ : Geometry.SimplicialComplex ℝ E, IsGeometricRealization K Δ f := by
  refine ⟨{ faces := {s | ∃ F ∈ K, F.image f = s},
             isRelLowerSet_faces := ?_,
             indep := ?_,
             inter_subset_convexHull := ?_ }, hf, rfl⟩
  · rintro s ⟨F, hF, rfl⟩
    refine ⟨((K.isRelLowerSet_faces hF).1).image f, fun t hts ht => ?_⟩
    refine ⟨F.filter fun v => f v ∈ t,
      (K.isRelLowerSet_faces hF).2 (Finset.filter_subset _ _) ?_, ?_⟩
    · obtain ⟨y, hy⟩ := ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨-, hv⟩, rfl⟩
        exact hv
      · intro hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
        exact ⟨v, ⟨hv, hy⟩, rfl⟩
  · rintro s ⟨F, hF, rfl⟩
    have h := hind F hF F hF
    rw [Finset.union_self] at h
    exact h
  · rintro s t ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    rw [AffineIndependent.convexHull_inter (hind F hF G hG)
      (Finset.image_subset_image Finset.subset_union_left)
      (Finset.image_subset_image Finset.subset_union_right)]

end Complexes

section MomentCurve

open Polynomial TopComb.Polytope

/-- At most `D + 1` distinct points of the moment curve in `ℝ^D` are affinely independent
(Lemma 1.6.4 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, second sentence). -/
theorem affineIndependent_momentPt {D : ℕ} {U : Finset ℝ} (hU : U.card ≤ D + 1) :
    AffineIndependent ℝ fun s : U => momentPt D s := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hsum e he
  by_contra hwe
  let c : ℝ → ℝ := fun x => if h : x ∈ U then (if (⟨x, h⟩ : U) ∈ s then w ⟨x, h⟩ else 0) else 0
  let U' : Finset ℝ := s.map (Function.Embedding.subtype _)
  have hc : ∀ x : U, x ∈ s → c x = w x := fun x hx => by simp [c, hx]
  have hsumc : ∀ g : ℝ → ℝ, ∑ x ∈ U', c x * g x = ∑ x ∈ s, w x * g x := fun g => by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun x hx => by simp [hc x hx]
  have h0 : ∑ x ∈ U', c x = 0 := by simpa using (hsumc fun _ => 1).trans (by simpa using hw)
  have h1 : ∑ x ∈ U', c x • MomentCurve.point D x = 0 := by
    ext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin D) => v i) hsum
    simp only [PiLp.zero_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [← this]
    exact hsumc fun x => MomentCurve.point D x i
  have hpoly := fun (q : ℝ[X]) (hq : q.natDegree ≤ D) => MomentCurve.sum_mul_eval_eq_zero h0 h1 hq
  have hcard := MomentCurve.card_le_of_sum_eq_zero (d := D) hpoly
    (Finset.mem_map_of_mem _ he) (by show c e ≠ 0; rw [hc e he]; exact hwe)
  have : U'.card ≤ U.card := by
    rw [Finset.card_map]
    exact (Finset.card_le_univ s).trans (by simp)
  omega

/-- **Geometric realization theorem** (Theorem 1.6.1 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*): a finite simplicial complex all of whose faces have at most `d + 1` vertices has a
geometric realization in `ℝ^{2d+1}`. The vertices are placed on the moment curve. -/
theorem exists_isGeometricRealization_euclidean {V : Type*} [DecidableEq V] {d : ℕ} [Finite V]
    (K : AbstractSimplicialComplex V) (hK : ∀ F ∈ K, F.card ≤ d + 1) :
    ∃ (Δ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * d + 1)))) (f : V → _),
      IsGeometricRealization K Δ f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let t : V → ℝ := fun v => (e v : ℕ)
  have ht : Function.Injective t := fun v w h => e.injective (Fin.ext (by simpa [t] using h))
  let f : V → EuclideanSpace ℝ (Fin (2 * d + 1)) := fun v => momentPt (2 * d + 1) (t v)
  have hmom : Function.Injective (momentPt (2 * d + 1)) := fun a b h => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (2 * d + 1)) => v 0) h
  have hf : Function.Injective f := hmom.comp ht
  refine ⟨_, f, (exists_isGeometricRealization_of_affineIndependent K f hf ?_).choose_spec⟩
  intro F hF G hG
  let U : Finset ℝ := (F ∪ G).image t
  have hU : U.card ≤ 2 * d + 1 + 1 := by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    have := hK F hF
    have := hK G hG
    omega
  have h := (affineIndependent_momentPt hU).range
  have hset : Set.range (fun s : U => momentPt (2 * d + 1) s) = ((F ∪ G).image f : Set _) := by
    ext y
    simp [U, f]
  rw [hset] at h
  convert h

end MomentCurve

end TopComb.Simplicial
