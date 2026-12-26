module

public import TopComb.StellarMoves.SphereLinks
public import TopComb.StellarMoves.Alexander
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Pachner's theorem on bistellar moves

Two closed combinatorial manifolds are piecewise linearly homeomorphic if and only if they are
related by bistellar moves (U. Pachner 1987, 1991).

* `TopComb.StellarMoves.IsClosedManifold`: finite closed combinatorial manifolds.
* `TopComb.StellarMoves.IsClosedManifold.bistellarEquivalent`: stellar equivalent closed manifolds
  on an infinite vertex type are bistellarly equivalent.
* `TopComb.StellarMoves.IsBistellarMove.stellarEquivalent`,
  `TopComb.StellarMoves.BistellarEquivalent.stellarEquivalent`: bistellar moves are compositions of
  stellar moves, for all finite complexes.
* `TopComb.StellarMoves.SameBistellarType`: bistellar equivalence of complexes with different vertex
  types, after a numbering of the vertices.
* `TopComb.StellarMoves.sameBistellarType_iff_plHomeomorphic`: **Pachner's theorem**.
* `TopComb.StellarMoves.exists_bistellarEquivalent_map_iff_plHomeomorphic`: Pachner's theorem for
  two complexes on one infinite vertex type.
* `TopComb.StellarMoves.sameBistellarType_simplexBoundary`: every combinatorial sphere is related to
  the boundary of a simplex by bistellar moves.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999),
  299–320, arXiv:math/9911256, Theorem 5.9.
* U. Pachner, *Konstruktionsmethoden und das kombinatorische Homöomorphieproblem für
  Triangulationen kompakter semilinearer Mannigfaltigkeiten*, Abh. Math. Sem. Univ. Hamburg 57
  (1987), 69–86.
* U. Pachner, *PL homeomorphic manifolds are equivalent by elementary shellings*, European J.
  Combin. 12 (1991), 129–145.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {K M N L : PreAbstractSimplicialComplex ι}
  {A D P σ : Finset ι} {a : ι} {n : ℕ}

/-! ### Closed combinatorial manifolds -/

/-- A finite **closed combinatorial manifold** of dimension `n`: a combinatorial manifold without
boundary. -/
structure IsClosedManifold (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop where
  finite_faces : K.faces.Finite
  isCombinatorialManifold : IsCombinatorialManifold K n
  manifoldBoundary_eq_bot : manifoldBoundary K = ⊥

/-- Combinatorial spheres are closed manifolds. -/
theorem isClosedManifold_of_isCombinatorialSphere (h : IsCombinatorialSphere K n) :
    IsClosedManifold K n :=
  ⟨h.finite_faces, h.isCombinatorialManifold, h.manifoldBoundary_eq_bot⟩

theorem isClosedManifold_map_iff {f : ι → κ} (hf : Function.Injective f) :
    IsClosedManifold (K.map f) n ↔ IsClosedManifold K n := by
  have h : manifoldBoundary (K.map f) = ⊥ ↔ manifoldBoundary K = ⊥ := by
    rw [← map_manifoldBoundary f hf]
    constructor
    · intro h
      refine eq_bot_iff.2 fun σ hσ => ?_
      have : σ.image f ∈ (manifoldBoundary K).map f := mem_map_iff.2 ⟨σ, hσ, rfl⟩
      rw [h] at this
      exact this.elim
    · intro h
      rw [h, PreAbstractSimplicialComplex.map_bot]
  exact ⟨fun h' => ⟨(finite_faces_map_iff_of_injective f hf).1 h'.1,
      (isCombinatorialManifold_map_iff hf).1 h'.2, h.1 h'.3⟩,
    fun h' => ⟨(finite_faces_map_iff_of_injective f hf).2 h'.1,
      (isCombinatorialManifold_map_iff hf).2 h'.2, h.2 h'.3⟩⟩

theorem isClosedManifold_map_iff_of_injOn {f : ι → κ}
    (hf : {x | ({x} : Finset ι) ∈ K}.InjOn f) :
    IsClosedManifold (K.map f) n ↔ IsClosedManifold K n := by
  classical
  -- the other points go to a copy of `ι`
  let g : ι → κ ⊕ ι := fun x => if ({x} : Finset ι) ∈ K then Sum.inl (f x) else Sum.inr x
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    split_ifs at hxy with h1 h2 h2
    exacts [hf h1 h2 (Sum.inl_injective hxy), Sum.inr_injective hxy]
  have e : K.map g = (K.map f).map Sum.inl := by
    rw [PreAbstractSimplicialComplex.map_map]
    exact map_congr fun x hx => by simp only [g, Function.comp_apply]; rw [ite_eq_left hx]
  rw [← isClosedManifold_map_iff hg, e, isClosedManifold_map_iff Sum.inl_injective]

/-- The link of a face of a closed manifold has no faces or is a sphere. -/
theorem IsClosedManifold.link_eq_bot_or (h : IsClosedManifold K n) (hσ : σ ∈ K) :
    link K σ = ⊥ ∨ ∃ k, IsCombinatorialSphere (link K σ) k := by
  by_cases h' : link K σ = ⊥
  · exact .inl h'
  · refine .inr ⟨_, (h.2.notMem_manifoldBoundary_iff hσ (h.2.card_le_of_link_ne_bot h')).1 ?_⟩
    rw [h.3]
    exact id

/-- Stellar equivalence preserves closed manifolds. -/
theorem isClosedManifold_iff_of_stellarEquivalent (h : StellarEquivalent K L) :
    IsClosedManifold K n ↔ IsClosedManifold L n := by
  have key : ∀ {K L : PreAbstractSimplicialComplex ι}, StellarEquivalent K L →
      IsClosedManifold K n → IsClosedManifold L n := by
    intro K L h hK
    refine ⟨h.finite_faces_iff.1 hK.1, h.isCombinatorialManifold_iff.1 hK.2, ?_⟩
    have h1 := h.manifoldBoundary hK.2
    rw [hK.3] at h1
    by_contra h2
    exact h1.ne_bot h2 rfl
  exact ⟨key h, key h.symm⟩

/-- **Stellar equivalent closed manifolds are bistellarly equivalent.** -/
theorem IsClosedManifold.bistellarEquivalent [Infinite ι] (hK : IsClosedManifold K n)
    (h : StellarEquivalent K L) : BistellarEquivalent K L := by
  induction h using StellarEquivalent.induction with
  | rel K L h =>
    obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.1 h
    exact bistellarEquivalent_stellarSubdivision_of_link hK.1 hσ hv (hK.link_eq_bot_or hσ)
  | refl => exact .refl _
  | symm K L h ih => exact (ih ((isClosedManifold_iff_of_stellarEquivalent h).2 hK)).symm
  | trans K L N h1 _ ih1 ih2 =>
    exact (ih1 hK).trans (ih2 ((isClosedManifold_iff_of_stellarEquivalent h1).1 hK))

/-! ### Bistellar moves as stellar moves -/

/-- A bistellar move is a stellar exchange. -/
theorem bistellarMove_eq_stellarExchange : bistellarMove M P D = stellarExchange M P D ⊥ := by
  rw [bistellarMove, stellarExchange, disjJoin_bot_right]

theorem isExchangeable_bot (hP : P ∈ M) (hDne : D.Nonempty) (hD : D ∉ M)
    (hl : link M P = simplexBoundary D) : IsExchangeable M P D ⊥ :=
  ⟨hP, hDne, hD, by rw [disjJoin_bot_right, hl], fun _ h => h.elim⟩

/-- **A bistellar move is a stellar subdivision followed by the inverse of a stellar
subdivision.** -/
theorem IsBistellarMove.exists_stellarSubdivision_eq [Infinite ι] (hfin : M.faces.Finite)
    (h : IsBistellarMove M N) : ∃ (P D : Finset ι) (x : ι), P ∈ M ∧ D ∈ N ∧
      ({x} : Finset ι) ∉ M ∧ ({x} : Finset ι) ∉ N ∧
      stellarSubdivision M P x = stellarSubdivision N D x := by
  obtain ⟨P, D, hP, hDne, hD, hl, rfl⟩ := h
  have hex := isExchangeable_bot hP hDne hD hl
  obtain ⟨x, hxD, hx⟩ := exists_fresh_vertex hfin D
  refine ⟨P, D, x, hP, ?_, hx, ?_, ?_⟩
  · rw [bistellarMove_eq_stellarExchange]; exact hex.mem_exchange
  · rw [mem_bistellarMove (nonempty_of_mem hP) hex.disjoint_faces]
    rintro (h | h)
    · exact hx h.1
    · exact (mem_union.1 (h.2.1 (Finset.mem_singleton_self x))).elim
        (notMem_of_singleton_notMem hx hP) hxD
  · rw [bistellarMove_eq_stellarExchange, hex.stellarSubdivision_stellarExchange hx]

/-- A bistellar move is a stellar equivalence. -/
theorem IsBistellarMove.stellarEquivalent [Infinite ι] (hfin : M.faces.Finite)
    (h : IsBistellarMove M N) : StellarEquivalent M N := by
  obtain ⟨P, D, x, hP, hD, hxM, hxN, e⟩ := h.exists_stellarSubdivision_eq hfin
  exact stellarEquivalent_of_stellarSubdivision_eq hP hD hxM hxN e

theorem IsBistellarMove.finite_faces_iff (h : IsBistellarMove M N) :
    M.faces.Finite ↔ N.faces.Finite := by
  obtain ⟨P, D, hP, hDne, hD, hl, rfl⟩ := h
  have hPne := nonempty_of_mem hP
  have hPD := disjoint_of_link_eq hP hD hl
  have h1 : ∀ τ ∈ M, τ ∈ bistellarMove M P D ∨ τ ⊆ P ∪ D := by
    intro τ hτ
    rw [mem_bistellarMove hPne hPD]
    by_cases h : P ⊆ τ
    · right
      have : AugMem (link M P) (τ \ P) := by
        rw [augMem_link hP, sdiff_union_of_subset h]; exact ⟨sdiff_disjoint, hτ⟩
      rw [hl, augMem_simplexBoundary hDne] at this
      rw [← sdiff_union_of_subset h, union_comm]
      exact union_subset_union Finset.Subset.rfl this.subset
    · exact .inl (.inl ⟨hτ, h⟩)
  have h2 : ∀ τ ∈ bistellarMove M P D, τ ∈ M ∨ τ ⊆ P ∪ D := by
    intro τ hτ
    rw [mem_bistellarMove hPne hPD] at hτ
    exact hτ.imp (·.1) (·.2.1)
  have h3 : {τ | τ ⊆ P ∪ D}.Finite := by
    refine (P ∪ D).powerset.finite_toSet.subset fun τ hτ => ?_
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 hτ)
  exact ⟨fun h => (h.union h3).subset h2, fun h => (h.union h3).subset h1⟩

theorem BistellarEquivalent.finite_faces_iff (h : BistellarEquivalent M N) :
    M.faces.Finite ↔ N.faces.Finite := by
  unfold BistellarEquivalent at h
  induction h with
  | rel _ _ h => exact h.finite_faces_iff
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Bistellarly equivalent finite complexes are stellar equivalent.** -/
theorem BistellarEquivalent.stellarEquivalent [Infinite ι] (hfin : M.faces.Finite)
    (h : BistellarEquivalent M N) : StellarEquivalent M N := by
  unfold BistellarEquivalent at h
  induction h with
  | rel _ _ h => exact h.stellarEquivalent hfin
  | refl => exact .refl _
  | symm _ _ h ih => exact (ih ((BistellarEquivalent.finite_faces_iff h).2 hfin)).symm
  | trans _ _ _ h1 _ ih1 ih2 =>
    exact (ih1 hfin).trans (ih2 ((BistellarEquivalent.finite_faces_iff h1).1 hfin))

/-- **Bistellar moves preserve closed combinatorial manifolds.** -/
theorem BistellarEquivalent.isClosedManifold [Infinite ι] (h : BistellarEquivalent M N)
    (hM : IsClosedManifold M n) : IsClosedManifold N n :=
  (isClosedManifold_iff_of_stellarEquivalent (h.stellarEquivalent hM.1)).1 hM

/-! ### Pachner's theorem -/

/-- Two finite complexes have the **same bistellar type** if they are related by bistellar moves
after a numbering of the vertices. The vertices that are inserted by the moves are numbers, too. -/
def SameBistellarType (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ) :
    Prop :=
  ∃ (f : ι → ℕ) (g : κ → ℕ), {x | ({x} : Finset ι) ∈ K}.InjOn f ∧
    {x | ({x} : Finset κ) ∈ L}.InjOn g ∧ BistellarEquivalent (K.map f) (L.map g)

omit [DecidableEq ι] in
theorem exists_injOn_vertices (hK : K.faces.Finite) :
    ∃ f : ι → ℕ, {x | ({x} : Finset ι) ∈ K}.InjOn f :=
  Set.countable_iff_exists_injOn.1
    ((hK.preimage (Finset.singleton_injective.injOn)).countable)

/-- Finite complexes of the same bistellar type have the same stellar type. -/
theorem SameBistellarType.sameStellarType {L : PreAbstractSimplicialComplex κ}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (h : SameBistellarType K L) :
    SameStellarType K L := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  refine (sameStellarType_iff_of_injOn hK hL hf hg).2
    (StellarEquivalent.stellarEquivalentUpToRelabeling ?_)
  exact h.stellarEquivalent (by rw [faces_map]; exact hK.image _)

/-- **Pachner's theorem.** Two closed combinatorial manifolds are piecewise linearly homeomorphic if
and only if they are related by bistellar moves. -/
theorem sameBistellarType_iff_plHomeomorphic {L : PreAbstractSimplicialComplex κ} {m : ℕ}
    (hK : IsClosedManifold K n) (hL : IsClosedManifold L m) :
    SameBistellarType K L ↔ PLHomeomorphic K L := by
  refine ⟨fun h => (h.sameStellarType hK.1 hL.1).plHomeomorphic, fun h => ?_⟩
  obtain ⟨f, hf⟩ := exists_injOn_vertices hK.1
  obtain ⟨g, hg⟩ := exists_injOn_vertices hL.1
  have h1 := (sameStellarType_iff_of_injOn hK.1 hL.1 hf hg).1
    ((sameStellarType_iff_plHomeomorphic hK.1 hL.1).2 h)
  obtain ⟨f', g', h2⟩ := h1.exists_stellarEquivalent_map
  have h3 := h2.map _ (Equiv.natSumNatEquivNat).injective
  rw [PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map,
    PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map] at h3
  have hf2 := (Equiv.natSumNatEquivNat.injective.comp f'.injective).comp_injOn hf
  have hg2 := (Equiv.natSumNatEquivNat.injective.comp g'.injective).comp_injOn hg
  exact ⟨_, _, hf2, hg2,
    ((isClosedManifold_map_iff_of_injOn hf2).2 hK).bistellarEquivalent h3⟩

/-- An injection agrees on a finite set with a permutation, if the type is infinite. -/
theorem exists_perm_eq_on_vertices (hK : K.faces.Finite) (f : ι ↪ ι) :
    ∃ ρ : Equiv.Perm ι, K.map ρ = K.map f := by
  have hfin : {x | ({x} : Finset ι) ∈ K}.Finite :=
    hK.preimage (Finset.singleton_injective.injOn)
  set V := hfin.toFinset
  let x : Fin V.card ↪ ι := V.equivFin.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨ρ, hρ⟩ := (Equiv.Perm.isMultiplyPretransitive ι V.card).exists_smul_eq x (x.trans f)
  refine ⟨ρ, map_congr fun y hy => ?_⟩
  have hyV : y ∈ V := hfin.mem_toFinset.2 hy
  have := DFunLike.congr_fun hρ (V.equivFin ⟨y, hyV⟩)
  simpa [x] using this

/-- **Pachner's theorem on one infinite vertex type.** Two closed manifolds are piecewise linearly
homeomorphic if and only if a relabeling of the second one arises from the first by bistellar
moves. -/
theorem exists_bistellarEquivalent_map_iff_plHomeomorphic [Infinite ι] {m : ℕ}
    (hK : IsClosedManifold K n) (hL : IsClosedManifold L m) :
    (∃ e : Equiv.Perm ι, BistellarEquivalent K (L.map e)) ↔ PLHomeomorphic K L := by
  constructor
  · rintro ⟨e, h⟩
    exact (h.stellarEquivalent hK.1).stellarEquivalentUpToRelabeling.plHomeomorphic.trans
      (PLHomeomorphic.relabeling L e.toEmbedding).symm
  · intro h
    have h1 := (stellarEquivalentUpToRelabeling_iff_plHomeomorphic hK.1 hL.1).2 h
    obtain ⟨f, g, h2⟩ := h1.exists_stellarEquivalent_map
    obtain ⟨φ⟩ : Nonempty (ι ⊕ ℕ ≃ ι) := by
      rw [← Cardinal.lift_mk_eq']
      simp [Cardinal.add_eq_left (Cardinal.aleph0_le_mk ι) (Cardinal.aleph0_le_mk ι)]
    have h3 := h2.map _ φ.injective
    rw [PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map] at h3
    obtain ⟨ρ, hρ⟩ := exists_perm_eq_on_vertices hK.1 (f.trans φ.toEmbedding)
    obtain ⟨ρ', hρ'⟩ := exists_perm_eq_on_vertices hL.1 (g.trans φ.toEmbedding)
    have h4 : StellarEquivalent (K.map ρ) (L.map ρ') := by
      rw [hρ, hρ']; exact h3
    have h5 := h4.map _ ρ.symm.injective
    rw [PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map] at h5
    have h6 : K.map (ρ.symm ∘ ρ) = K := by rw [Equiv.symm_comp_self, map_id]
    rw [h6] at h5
    exact ⟨ρ'.trans ρ.symm, hK.bistellarEquivalent h5⟩

/-- **Combinatorial spheres are related to the boundary of a simplex by bistellar moves.** -/
theorem sameBistellarType_simplexBoundary (hK : IsCombinatorialSphere K n) :
    SameBistellarType K (simplexBoundary (Finset.univ : Finset (Fin (n + 2)))) := by
  have hS : IsCombinatorialSphere (simplexBoundary (Finset.univ : Finset (Fin (n + 2)))) n :=
    isCombinatorialSphere_simplexBoundary (by simp)
  refine (sameBistellarType_iff_plHomeomorphic (isClosedManifold_of_isCombinatorialSphere hK)
    (isClosedManifold_of_isCombinatorialSphere hS)).2 ?_
  obtain ⟨V, hV, he⟩ := isCombinatorialSphere_iff.1 hK
  let e : Fin (n + 2) ↪ ι :=
    (V.equivFinOfCardEq hV).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have himg : (Finset.univ : Finset (Fin (n + 2))).image e = V := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((V.equivFinOfCardEq hV).symm i).2
    · intro hx
      exact ⟨V.equivFinOfCardEq hV ⟨x, hx⟩, by simp [e]⟩
  have h1 := (PLHomeomorphic.relabeling
    (simplexBoundary (Finset.univ : Finset (Fin (n + 2)))) e).symm
  rw [map_simplexBoundary, himg] at h1
  exact (StellarEquivalentUpToRelabeling.plHomeomorphic he).trans h1

end TopComb.StellarMoves
