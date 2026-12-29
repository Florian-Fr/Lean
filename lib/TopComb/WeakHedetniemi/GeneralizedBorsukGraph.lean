module

public import TopComb.Index.BorsukGraph
public import TopComb.KneserProducts.Graphs

/-!
# Generalized Borsuk graphs

Let `ω` be a self-map of a metric space `X` and `ε` a real number. The generalized Borsuk graph
`generalizedBorsukGraph ω ε` joins two different points `x`, `y` of `X` if `dist y (ω x) < ε` or
`dist x (ω y) < ε`. For the antipodal map of a sphere and small `ε` it is a Borsuk graph.

* `TopComb.WeakHedetniemi.generalizedBorsukGraph.map`: a map `f : X → Y` that commutes with the
  self-maps of `X` and `Y` and satisfies `dist x x' < δ → dist (f x) (f x') < ε` is a homomorphism
  of the graphs with parameters `δ` and `ε`, if the self-map of `Y` moves every point by at least
  `ε`; `exists_hom_of_uniformContinuous` is the version for uniformly continuous maps;
* `TopComb.WeakHedetniemi.generalizedBorsukGraph.tensorHom`: if `ν` is an isometric involution of
  `X`, then the identity is a homomorphism from the categorical product of the graphs of `ν` and
  of `ω : Y → Y` to the graph of `ν × ω` on `X × Y` with the maximum metric;
* `TopComb.WeakHedetniemi.generalizedBorsukGraph.toBorsukGraph`: a map `f : X → Sᵈ` such that
  `f (ω x)` and `f x` have distance at least `β` for all `x` gives homomorphisms from generalized
  Borsuk graphs of `ω` to Borsuk graphs with parameters less than `β`.

## References

* S. Raanes, *Counterexamples to the weak Hedetniemi conjecture*, arXiv:2608.07818, Section 3.
-/

@[expose] public section

open TopComb.Examples TopComb.KneserProducts

namespace TopComb.WeakHedetniemi

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The generalized Borsuk graph of a self-map `ω`: different points `x`, `y` are adjacent if one of
them has distance less than `ε` from the image of the other. -/
def generalizedBorsukGraph (ω : X → X) (ε : ℝ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (dist y (ω x) < ε ∨ dist x (ω y) < ε)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace generalizedBorsukGraph

variable {ω : X → X} {ω' : Y → Y} {δ ε : ℝ}

theorem adj_iff {x y : X} : (generalizedBorsukGraph ω ε).Adj x y ↔
    x ≠ y ∧ (dist y (ω x) < ε ∨ dist x (ω y) < ε) := Iff.rfl

/-- The graph grows with the parameter. -/
theorem mono (ω : X → X) (h : δ ≤ ε) :
    generalizedBorsukGraph ω δ ≤ generalizedBorsukGraph ω ε :=
  fun _ _ hxy => ⟨hxy.1, hxy.2.imp h.trans_lt' h.trans_lt'⟩

/-- Functoriality (arXiv:2608.07818, Lemma 3.2). The assumption `hω'` excludes that adjacent points
have the same image. -/
def map (f : X → Y) (hf : ∀ x x', dist x x' < δ → dist (f x) (f x') < ε)
    (hc : ∀ x, f (ω x) = ω' (f x)) (hω' : ∀ y, ε ≤ dist y (ω' y)) :
    generalizedBorsukGraph ω δ →g generalizedBorsukGraph ω' ε where
  toFun := f
  map_rel' {x y} h := by
    have h1 : dist (f y) (ω' (f x)) < ε ∨ dist (f x) (ω' (f y)) < ε := by
      simp only [← hc]
      exact h.2.imp (hf _ _) (hf _ _)
    refine ⟨fun he => ?_, h1⟩
    rw [he, or_self] at h1
    exact (hω' _).not_gt h1

/-- Functoriality for uniformly continuous maps. -/
theorem exists_hom_of_uniformContinuous {f : X → Y} (hf : UniformContinuous f)
    (hc : ∀ x, f (ω x) = ω' (f x)) (hε : 0 < ε) (hω' : ∀ y, ε ≤ dist y (ω' y)) :
    ∃ δ > 0, Nonempty (generalizedBorsukGraph ω δ →g generalizedBorsukGraph ω' ε) := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  exact ⟨δ, hδ, ⟨map f (fun x x' => @h x x') hc hω'⟩⟩

/-- The product of the graph of an isometric involution `ν` and the graph of `ω'` maps to the graph
of `ν × ω'` on the product with the maximum metric. -/
def tensorHom {ν : X → X} (hν : Isometry ν) (hν2 : Function.Involutive ν) (ω' : Y → Y) (ε : ℝ) :
    tensor (generalizedBorsukGraph ν ε) (generalizedBorsukGraph ω' ε) →g
      generalizedBorsukGraph (Prod.map ν ω') ε where
  toFun := id
  map_rel' {a b} h := by
    have hs (x y : X) : dist x (ν y) = dist y (ν x) := by
      rw [← hν.dist_eq x, hν2, dist_comm]
    obtain ⟨⟨h1, h2⟩, -, h4⟩ := h
    rw [hs a.1 b.1, or_self] at h2
    refine ⟨fun he => h1 (congrArg Prod.fst he), h4.imp (fun h => ?_) fun h => ?_⟩
    · exact max_lt h2 h
    · exact max_lt ((hs _ _).trans_lt h2) h

/-- Let `f : X → Sᵈ` be a map such that `f (ω x)` and `f x` have distance at least `β` and points of
distance less than `δ` have images of distance less than `ε < β`. Then `f` is a homomorphism from
the generalized Borsuk graph of `ω` with parameter `δ` to the Borsuk graph with parameter
`β - ε`. -/
def toBorsukGraph {d : ℕ} {β : ℝ} (f : X → Sphere d)
    (hf : ∀ x x', dist x x' < δ → dist (f x) (f x') < ε) (hω : ∀ x, β ≤ dist (f (ω x)) (f x))
    (hβ : ε < β) : generalizedBorsukGraph ω δ →g borsukGraph d (β - ε) where
  toFun := f
  map_rel' {x y} h := by
    have h1 : β - ε ≤ dist (f x) (f y) := by
      rcases h.2 with h | h
      · linarith [hω x, hf _ _ h, dist_triangle_left (f (ω x)) (f x) (f y),
          dist_comm (f x) (f y)]
      · linarith [hω y, hf _ _ h, dist_triangle_left (f (ω y)) (f y) (f x)]
    refine ⟨fun he => ?_, h1⟩
    rw [he, dist_self] at h1
    linarith

end generalizedBorsukGraph

end TopComb.WeakHedetniemi
