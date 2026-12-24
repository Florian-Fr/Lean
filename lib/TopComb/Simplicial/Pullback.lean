module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity

/-!
# The pullback of a simplicial structure along a map of vertices

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 2.1.6, pp. 15–16.

For a map `f : α → β` of vertices and complexes `K` on `α`, `L` on `β`, the pushforward `f(K)` is
`K.map f` and the pullback `f⁻¹(L)` is `L.comap f`: its faces are the nonempty finite sets whose
image is a face of `L`. The identities `L.comap id = L` and
`(L.comap g).comap f = L.comap (g ∘ f)` are `PreAbstractSimplicialComplex.comap_id` and
`PreAbstractSimplicialComplex.comap_comp`.

* `PreAbstractSimplicialComplex.map_le_iff_le_comap`: `K` lies in the pullback of `L` if and only if
  the pushforward of `K` lies in `L`.
* `PreAbstractSimplicialComplex.le_comap_iff`: this holds if and only if `f` is a simplicial map
  from `K` to `L`, so the pullback is the largest complex for which `f` is simplicial.
* `PreAbstractSimplicialComplex.map_comap_of_surjective`,
  `PreAbstractSimplicialComplex.comap_map_of_injective`: pushforward and pullback along a bijection
  are inverse to each other.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

variable {α β : Type*} [DecidableEq β] {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex β} {f : α → β}

/-- `K` lies in the pullback of `L` if and only if every face of `K` has its image in `L`. -/
theorem le_comap_iff : K ≤ L.comap f ↔ ∀ σ ∈ K, σ.image f ∈ L :=
  Iff.rfl

/-- Pushforward and pullback of simplicial structures form a Galois connection. -/
theorem map_le_iff_le_comap : K.map f ≤ L ↔ K ≤ L.comap f :=
  (SimplicialMap.map_le_iff f).trans le_comap_iff.symm

theorem gc_map_comap (f : α → β) :
    GaloisConnection (fun K : PreAbstractSimplicialComplex α => K.map f) fun L => L.comap f :=
  fun _ _ => map_le_iff_le_comap

/-- The pushforward of the pullback along a surjective map is the given complex. -/
theorem map_comap_of_surjective (hf : Function.Surjective f) : (L.comap f).map f = L := by
  classical
  refine le_antisymm (map_le_iff_le_comap.2 le_rfl) fun τ hτ => ?_
  have himg : (τ.image (Function.surjInv hf)).image f = τ := by
    rw [Finset.image_image, (Function.rightInverse_surjInv hf).comp_eq_id, Finset.image_id]
  refine mem_map_iff.2 ⟨τ.image (Function.surjInv hf), ?_, himg⟩
  rw [mem_comap, himg]
  exact hτ

/-- The pullback of the pushforward along an injective map is the given complex. -/
theorem comap_map_of_injective (hf : Function.Injective f) : (K.map f).comap f = K := by
  refine SetLike.ext fun σ => ?_
  rw [mem_comap, image_mem_map_iff hf]

end PreAbstractSimplicialComplex
