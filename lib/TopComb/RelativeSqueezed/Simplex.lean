module

public import TopComb.RelativeSqueezed.Sweep
public import TopComb.RelativeSqueezed.Boundary

/-!
# The one-domino case and the boundary test
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

theorem maximal_layer (hi : Lower n k I) (he : I.Nonempty) (hk : 1 ≤ k) :
    (layer I).Nonempty := by
  obtain ⟨X,hx,hmax⟩ := I.exists_max_image weight he
  refine ⟨X,mem_layer.mpr ⟨hx,fun hu => ?_⟩⟩
  have := hmax _ hu
  rw [weight_up,(hi.tag _ hx).card] at this
  omega

theorem one_unique (hi : Lower n 1 I) (hx : X ∈ layer I) (hy : Y ∈ I) :
    weight Y ≤ weight X := by
  obtain ⟨hx,hn⟩ := mem_layer.mp hx
  obtain ⟨x,rfl⟩ := card_eq_one.mp (hi.tag _ hx).card
  obtain ⟨y,rfl⟩ := card_eq_one.mp (hi.tag _ hy).card
  simp only [weight,sum_singleton]
  by_contra! hlt
  have hh := (hi.tag _ hy).lt y (mem_singleton_self _)
  have he : up {x} = {x+1} := by simp [up]
  rw [he] at hn
  apply hn
  refine hi.down hy ⟨card_singleton _,?_,?_⟩ ?_
  · simp [Spaced]
  · simp; omega
  · refine Below.of_map (fun _ => y) ?_ (by simp) (by simp; omega)
    exact fun i hi j hj _ => (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm

/-- For one domino only the final edge survives. -/
theorem single (hi : Lower n 1 I) (he : I.Nonempty) :
    ∃ X, Tag n 1 X ∧ relative I = PreAbstractSimplicialComplex.simplex (facet X) := by
  obtain ⟨X,hx⟩ := maximal_layer hi he le_rfl
  have hx' := hi.tag _ (mem_layer.mp hx).1
  refine ⟨X,hx',SetLike.ext fun T => ?_⟩
  rw [relative,mem_body,mem_simplex]
  refine ⟨fun h => ?_,fun h => ⟨h.1,X,hx,h.2⟩⟩
  obtain ⟨ht,Y,hy,hs⟩ := h
  have heq := (one_unique hi hx (mem_layer.mp hy).1).antisymm
    (one_unique hi hy (mem_layer.mp hx).1)
  have hxy : Y = X := by
    obtain ⟨x,rfl⟩ := card_eq_one.mp hx'.card
    obtain ⟨y,rfl⟩ := card_eq_one.mp (hi.tag _ (mem_layer.mp hy).1).card
    simp [weight] at heq
    rw [heq]
  exact ⟨ht,hxy ▸ hs⟩

/-- The stackedness and PL assertions of Theorem 3.1 for a lower ideal. -/
theorem Lower.relative_ball (hi : Lower n k I) (he : I.Nonempty) (hk : 1 ≤ k)
    (hn : 2*k ≤ n) :
    (relative I).IsCombinatorialBall (2*k-1) ∧
      ∀ T ∈ relative I, T.card ≤ k → T ∈ (relative I).pseudomanifoldBoundary (2*k-1) := by
  rcases hk.eq_or_lt with h|h
  · subst k
    obtain ⟨X,hx,heq⟩ := single hi he
    rw [heq]
    have hc := facet_size hx
    refine ⟨isCombinatorialBall_simplex hc,fun T ht hT => ?_⟩
    rw [pseudomanifoldBoundary_simplex (by decide) hc]
    exact mem_simplexBoundary.mpr ⟨nonempty_of_mem ht,
      ssubset_of_subset_of_ne (mem_simplex.mp ht).2 (by intro e; rw [e] at hT; omega)⟩
  obtain ⟨K,hK⟩ := sweep hi he h hn
  exact ⟨hK.ball hi hk hn,fun _ => hK.stacked hi hk hn⟩

/-- The boundary determines the relative ball inside the ambient cyclic sphere. -/
theorem same_boundary (hi : Lower n k I) (hj : Lower n k J) (hi' : I.Nonempty)
    (hj' : J.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (he : (relative I).pseudomanifoldBoundary (2*k-1) =
      (relative J).pseudomanifoldBoundary (2*k-1)) :
    relative I = relative J := by
  have hs := circle_sphere hk hn
  have h0 := hs.neighbor {0} (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    (singleton_nonempty _) (by simp; omega)
  obtain ⟨T,ht,h₀,hc⟩ := hs.sphere.isPure.exists_coface h0
  have no {P : Finset (Finset ℕ)} (hp : Lower n k P) : T ∉ relative P := by
    intro hm
    obtain ⟨_,X,hx,hs⟩ := mem_body.mp hm
    have := ground (hp.tag _ (mem_layer.mp hx).1) (hs (singleton_subset_iff.mp h₀))
    omega
  exact unique (by omega) hs.sphere (sub_circle hi hk hn) (sub_circle hj hk hn)
    (hi.relative_ball hi' hk hn).1.isPure (hj.relative_ball hj' hk hn).1.isPure
    he ht hc (iff_of_false (no hi) (no hj))

end TopComb.RelativeSqueezed
