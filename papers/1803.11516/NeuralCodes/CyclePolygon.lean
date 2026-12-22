module

public import NeuralCodes.RelatorCycle
public import NeuralCodes.SplitKernel
public import NeuralCodes.TriangleBoundary
public import NeuralCodes.CycleBasis
public import NeuralCodes.PolygonProduct
public import NeuralCodes.PolygonCancel
import Mathlib.Tactic.Group

/-!
# Representing two-cycles by two fillings of a polygon

The triangle words use only the edges outside the tree. Lifting back to all
edges turns a conjugate of such a word into a path to the triangle, the triangle
itself, and a return path. The product of the lifted words is freely trivial.
Cancelling it yields a second filling whose signed chain is zero.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb TopComb.SetChain Finsupp

variable {V : Type} [LinearOrder V] (K : AbstractSimplicialComplex V) (v : V)

private abbrev Term := FreeGroup (EdgeGen K v) × Tri K × Bool

private noncomputable def weight (p : Term K v) : Tri K →₀ ℤ :=
  single p.2.1 (if p.2.2 then 1 else -1)

private theorem weight_apply (l : List (Term K v)) (i : Tri K) :
    (l.map (weight K v)).sum i = (l.map (Rabin.count i)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Finsupp.add_apply, ih]
    simp [weight, Rabin.count, Finsupp.single_apply]

private theorem trace_terms (hr : ∀ a, EdgeReachable K v a) :
    ∃ φ : FreeGroup (EdgeGen K v) →* FreeGroup (V × V), ∀ p : Term K v,
      Traced K v (φ (Rabin.conjugate (triWord K v) p)) ((weight K v p).mapDomain Subtype.val) := by
  obtain ⟨D, φ, hd, he, hφ⟩ := tree_lift K v hr
  refine ⟨φ, ?_⟩
  rintro ⟨g, s, t⟩
  obtain ⟨a, b, c, hab, hbc, hs⟩ := tri_sorted K s
  have ht : K.IsTriangle a b c :=
    K.isTriangle_iff.mpr ⟨s.val, s.property.1, by simp [hs]⟩
  have hw : φ (triWord K v s) = D a * (FreeGroup.mk (dart a b) *
      FreeGroup.mk (dart b c) * (FreeGroup.mk (dart a c))⁻¹) * (D a)⁻¹ := by
    rw [triWord_eq K v s hab hbc hs, map_mul, map_mul, map_inv, he _ _ hab ht.isEdge₁₂,
      he _ _ hbc ht.isEdge₂₃, he _ _ (hab.trans hbc) ht.isEdge₁₃]
    group
  have ho : oriented ℤ [a,b,c] = single s.val 1 := by
    rw [oriented_of_pairwise ℤ (by simp [hab, hbc, hab.trans hbc])]
    simp [hs]
  cases t
  · have h := ((traced_neg ht).conj (hd a)).conj (hφ g)
    simp only [Rabin.conjugate, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, hw,
      mul_inv_rev, inv_inv, weight, mapDomain_single]
    simpa only [ho, single_neg, mul_assoc, mul_inv_rev, inv_inv] using h
  · have h := ((traced_pos ht).conj (hd a)).conj (hφ g)
    simpa only [Rabin.conjugate, ↓reduceIte, map_mul, map_inv, hw, weight, mapDomain_single, ho]
      using h

/-- In a complex with split central extensions of its edge-path group, every
integral two-cycle is a difference of fillings of one polygonal loop. -/
theorem cycle_polygon (hr : ∀ a, EdgeReachable K v a)
    (hs : Rabin.SplitsCentral (K.EdgePathGroup v)) (c : Tri K →₀ ℤ)
    (hc : bd ℤ (c.mapDomain Subtype.val) = 0) :
    ∃ p : List V, p ≠ [] ∧ Fill K v v p (c.mapDomain Subtype.val) ∧ Fill K v v p 0 := by
  have hsplit : Rabin.SplitsCentral (PresentedGroup (Set.range (triWord K v))) := by
    rw [range_triWord K v hr]
    exact splits_congr (edgePresentationEquiv K v) hs
  obtain ⟨l, hl, hi⟩ := realize_cycle _ _ (cycle_abelian K v c hc) (central_vanish hsplit)
  have hh : (l.map (weight K v)).sum = c := Finsupp.ext fun i =>
    (weight_apply K v l i).trans (hi i)
  obtain ⟨φ, hφ⟩ := trace_terms K v hr
  have aux (m : List (Term K v)) :
      Traced K v (φ (m.map (Rabin.conjugate (triWord K v))).prod)
        ((m.map (weight K v)).sum.mapDomain Subtype.val) := by
    induction m with
    | nil => simpa using Traced.one (K := K) v
    | cons p m ih =>
      rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons, mapDomain_add]
      exact (hφ p).mul ih
  have h := aux l
  rw [hl, map_one, hh] at h
  obtain ⟨p, hp, he⟩ := h
  have add_vertex {z} (hz : Fill K v v p z) : Fill K v v (v :: p) z := by
    have ht : K.IsTriangle v v v :=
      K.isTriangle_iff.mpr ⟨{v}, K.singleton_mem v, by simp⟩
    simpa [oriented_of_not_nodup ℤ (by simp : ¬ [v,v,v].Nodup)] using
      (Fill.edge (K.isEdge_self v)).split hz ht
  exact ⟨_, List.cons_ne_nil _ _, add_vertex hp, add_vertex (cancel_fill hp he)⟩

end NeuralCodes.Cells
