module

public import TopComb.TopologicalPach.Pullback
public import TopComb.TopologicalPach.Pach
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-! # Connectivity and top-class vanishing for the original Pach complex

The product-coordinate multipartite complex used in the Pach library is merely a relabeling
of the indexed join of discrete sets. In particular all intermediate positive cohomology
groups vanish, and its maps into products of two positive-dimensional spheres have trivial
pullback in top degree. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory TauCeti AbstractSimplicialComplex TopologicalSpace Expansion
open MonoidalCategory
open TopComb.Postnikov (H pull)

variable {d n : ℕ}

/-- The indexed join and the transversals of the same parts in product-coordinate form have
homeomorphic realizations. -/
def indexedJoinHomeomorph (d n : ℕ) :
    (indexedJoin (fun _ : Fin (d+1) => Fin n)).Realization ≃ₜ (complex d n).Realization := by
  classical
  let J := indexedJoin (fun _ : Fin (d+1) => Fin n)
  let K := complex d n
  let e := Equiv.sigmaEquivProd (Fin (d+1)) (Fin n)
  have h (s : Finset (Σ _ : Fin (d+1), Fin n)) :
      s.map e.toEmbedding ∈ K ↔ s ∈ J := by
    change ((s.map e.toEmbedding).Nonempty ∧ Set.InjOn Prod.fst _) ↔ s ∈ indexedJoin _
    rw [mem_indexedJoin_iff, Finset.map_nonempty]
    constructor
    · rintro ⟨hne, hinj⟩
      refine ⟨hne, fun x hx y hy hxy => e.injective ?_⟩
      exact hinj (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hx)))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hy))) hxy
    · rintro ⟨hne, hinj⟩
      refine ⟨hne, ?_⟩
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact congrArg e (hinj (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy') hxy)
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    { toFun := e
      map_face' := fun {s} hs => by
        have hh := (h s).2 hs
        rwa [Finset.map_eq_image] at hh }
    { toFun := e.symm
      map_face' := fun {s} hs => by
        refine (h _).1 ?_
        have he : (s.image e.symm).map e.toEmbedding = s := by ext; simp
        exact he.symm ▸ hs }
    (DFunLike.ext _ _ (fun _ => by simp)) (DFunLike.ext _ _ (fun _ => by simp))

/-- The actual Pach complex is (d-1)-connected when all parts are nonempty. -/
theorem isConnBelow_complex (d n : ℕ) [NeZero n] :
    IsConnBelow d (complex d n).Realization := by
  exact (IsConnBelow.homeomorph_iff (indexedJoinHomeomorph d n) d).1
    (isConnBelow_indexedJoin_realization_succ (fun _ : Fin (d+1) => Fin n))

/-- All top-degree cohomology classes of a product of two positive-dimensional spheres
pull back to zero under a map from the actual colorful join of the same dimension. -/
theorem pull_sphereProduct_of_complex_eq_zero {a b n : ℕ} [NeZero n]
    {R : Type} [CommRing R]
    (f : C((complex ((a+1)+(b+1)) n).Realization,
      (TopCat.sphere (a+1) ⊗ TopCat.sphere (b+1) : TopCat)))
    (u : H (TopCat.sphere (a+1) ⊗ TopCat.sphere (b+1) : TopCat)
      (ModuleCat.of R R) ((b+1)+(a+1))) :
    pull f (ModuleCat.of R R) ((b+1)+(a+1)) u = 0 :=
  pull_sphereProduct_top_eq_zero (isConnBelow_complex _ _) f u

end TopComb.TopologicalPach
