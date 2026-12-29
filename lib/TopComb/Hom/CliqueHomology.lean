module

public import TopComb.Connectivity.FullSkeleton
public import TopComb.Hom.InfiniteNeighborhood
public import TopComb.InjectiveWords.ReducedCoefficients
public import TopComb.Simplicial.Homology.FreeInvolution

/-!
# Cliques and the homology of the neighbourhood complex

The reduced homology modulo two of the neighbourhood complex of a finite graph with a clique of
`m ≥ 2` vertices does not vanish in some degree `d ≥ m - 2`.

* `TopComb.exists_nontrivial_simplicialRedHom_neighborhoodPre`: the statement modulo two;
* `TopComb.exists_nontrivial_simplicialRedHom_int_neighborhoodPre`: with integral coefficients some
  degree `d ≥ m - 3`, and some degree `d ≥ m - 2` if the integral homology is torsion-free.

The order complex of the poset `Bip(G)` of complete bipartite subgraphs is homotopy equivalent to
`N(G)`, and the exchange of the two sets is an involution of it that maps no face to itself. For the
complete graph on `m` vertices this complex is `(m - 3)`-connected, so it has a tower of height
`m - 2` (`TopComb.SetChain.IsTower`), and a clique gives an equivariant injective map to `Bip(G)`.

## References

* T. Matsushita, S. Wakatsuki, *Dominance complexes, neighborhood complexes and combinatorial
  Alexander duals*, J. Combin. Theory Ser. A 211 (2025).
* H. Adams, E. Jauhari, S. Mallick, *Homotopy connectivity of Čech complexes of spheres*,
  arXiv:2502.00122, Section 7.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopologicalSpace
open scoped ContinuousMap

namespace TopComb

open Nerve ProductComplex SetChain Lovasz

/-- A monotone map sends chains to chains. -/
theorem image_mem_augFaces_orderComplex {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [DecidableEq Q] (f : P →o Q) {s : Finset P}
    (hs : s ∈ augFaces (orderComplex P).toPreAbstractSimplicialComplex) :
    s.image f ∈ augFaces (orderComplex Q).toPreAbstractSimplicialComplex := by
  rcases hs with rfl | hs
  · exact .inl (Finset.image_empty _)
  · have h : s ∈ orderComplex P := hs
    rw [mem_orderComplex_iff] at h
    refine .inr (mem_orderComplex_iff.2 ⟨h.1.image _, ?_⟩)
    rintro _ hx _ hy -
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact (h.2.total (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy')).imp
      (fun h => f.monotone h) fun h => f.monotone h

section Flip

variable {V : Type*} (G : SimpleGraph V)

theorem bipFlip_involutive : Function.Involutive (bipFlip G.Adj) := fun _ => rfl

theorem image_bipFlip_mem_augFaces [DecidableEq (bipCells G.Adj)] (s : Finset (bipCells G.Adj))
    (hs : s ∈ augFaces (orderComplex (bipCells G.Adj)).toPreAbstractSimplicialComplex) :
    s.image (bipFlip G.Adj) ∈
      augFaces (orderComplex (bipCells G.Adj)).toPreAbstractSimplicialComplex :=
  image_mem_augFaces_orderComplex (OrderHom.ofClass (bipFlip G.Adj)) hs


theorem image_bipFlip_ne [DecidableEq (bipCells G.Adj)] (s : Finset (bipCells G.Adj))
    (hs : s ∈ augFaces (orderComplex (bipCells G.Adj)).toPreAbstractSimplicialComplex)
    (hne : s.Nonempty) : s.image (bipFlip G.Adj) ≠ s := by
  intro h
  have hc : s ∈ orderComplex (bipCells G.Adj) := hs.resolve_left hne.ne_empty
  rw [mem_orderComplex_iff] at hc
  obtain ⟨p, hp⟩ := hne
  have hq : bipFlip G.Adj p ∈ s := h ▸ Finset.mem_image_of_mem _ hp
  rcases hc.2.total hq hp with h1 | h1
  · exact not_bipFlip_le p h1
  · exact not_bipFlip_le (bipFlip G.Adj p) h1

end Flip

/-- The order complex of `Bip(K_m)`, `m ≥ 2`, has a tower of height `m - 2`. -/
theorem exists_isTower_bipCells_top {m : ℕ} (hm : 2 ≤ m)
    [LinearOrder (bipCells (⊤ : SimpleGraph (Fin m)).Adj)] :
    ∃ x, IsTower (augFaces
      (orderComplex (bipCells (⊤ : SimpleGraph (Fin m)).Adj)).toPreAbstractSimplicialComplex)
        (bipFlip (⊤ : SimpleGraph (Fin m)).Adj) (m - 2) x := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have h1 : IsConnBelow (m - 2) (Poly (neighborhoodPre (⊤ : SimpleGraph (Fin m)))) := by
    refine isConnBelow_poly_of_forall_card_le _ fun σ hσ hc => ⟨hσ, ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, v ∉ σ := by
      by_contra! h
      have := Finset.card_eq_of_equiv_fin (Equiv.subtypeUnivEquiv h)
      omega
    exact ⟨v, fun a ha h => hv (h ▸ ha)⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_bipCells_neighborhoodPre (⊤ : SimpleGraph (Fin m))
  have h2 : IsConnBelow (m - 2)
      (Poly (orderComplex (bipCells (⊤ : SimpleGraph (Fin m)).Adj)).toPreAbstractSimplicialComplex)
      := (IsConnBelow.homeomorph_iff (realizationHomeomorph _) _).1
        (connGE_sub_one_iff.1 ((connGE_sub_one_iff.2 h1).of_homotopyEquiv e))
  have h3 := isAcyclicBelow_iff.1 (isAcyclicBelow_of_isConnBelow (R := ZMod 2) h2)
  let v₀ : Fin m := ⟨0, by omega⟩
  let v₁ : Fin m := ⟨1, by omega⟩
  let p : bipCells (⊤ : SimpleGraph (Fin m)).Adj :=
    ⟨(⟨{v₀}, Finset.singleton_nonempty _⟩, ⟨{v₁}, Finset.singleton_nonempty _⟩),
      fun a ha b hb => by
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
        exact fun h => absurd (congrArg Fin.val h) zero_ne_one⟩
  have hv : ({p} : Finset _) ∈ augFaces
      (orderComplex (bipCells (⊤ : SimpleGraph (Fin m)).Adj)).toPreAbstractSimplicialComplex :=
    .inr ((orderComplex _).singleton_mem p)
  exact exists_isTower (bipFlip_involutive _)
    (fun s hs => by convert image_bipFlip_mem_augFaces _ s hs)
    hv fun j hj => h3 (j + 1) (by omega)

/-- **Homotopy invariance** of the reduced simplicial homology, in every degree `d ≥ 0`. -/
theorem nontrivial_simplicialRedHom_iff_of_homotopyEquiv {V W R : Type} [CommRing R]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (e : Poly K ≃ₕ Poly L) (d : ℕ) :
    Nontrivial (simplicialRedHom R K d) ↔ Nontrivial (simplicialRedHom R L d) := by
  obtain ⟨e'⟩ := nonempty_homology_augmentedChains_equiv_of_homotopyEquiv
    (R := R) e (d + 1)
  exact (((simplicialRedHomEquiv K d).trans e').trans
    (simplicialRedHomEquiv L d).symm).toEquiv.nontrivial_congr

variable {V : Type} [Finite V] {G : SimpleGraph V} {s : Finset V} {m : ℕ}

omit [Finite V] in
/-- A clique of `m ≥ 2` vertices of `G` gives a tower of height `m - 2` in the order complex of
`Bip(G)`. -/
theorem exists_isTower_bipCells_of_isNClique [LinearOrder (bipCells G.Adj)] (hm : 2 ≤ m)
    (hs : G.IsNClique m s) :
    ∃ x, IsTower (augFaces (orderComplex (bipCells G.Adj)).toPreAbstractSimplicialComplex)
      (bipFlip G.Adj) (m - 2) x := by
  have hdec : DecidableEq V := Classical.decEq V
  let := Classical.choice (exists_linearOrder (bipCells (⊤ : SimpleGraph (Fin m)).Adj))
  let c : Fin m ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs.2])).symm
  have hcinj : Function.Injective fun i => (c i : V) := Subtype.val_injective.comp c.injective
  let c' : (⊤ : SimpleGraph (Fin m)).Adj →r G.Adj :=
    ⟨fun i => c i, fun {i j} h => hs.1 (c i).2 (c j).2 fun h' => h (hcinj h')⟩
  have hf : Function.Injective (bipMap c') := by
    intro p q h
    have h1 := congrArg (fun r : bipCells G.Adj => r.1.1.1) h
    have h2 := congrArg (fun r : bipCells G.Adj => r.1.2.1) h
    exact Subtype.ext (Prod.ext (Subtype.ext (Finset.image_injective hcinj h1))
      (Subtype.ext (Finset.image_injective hcinj h2)))
  obtain ⟨x, hx⟩ := exists_isTower_bipCells_top hm
  exact ⟨_, hx.map (σ := bipFlip G.Adj) hf
    (fun t ht => by convert image_mem_augFaces_orderComplex (bipMap c') ht) rfl⟩

/-- **The homology of neighbourhood complexes and cliques.** If a finite graph `G` has a clique of
`m ≥ 2` vertices, then the reduced homology modulo two of the neighbourhood complex `N(G)` does not
vanish in some degree `d ≥ m - 2`. -/
theorem exists_nontrivial_simplicialRedHom_neighborhoodPre (hm : 2 ≤ m) (hs : G.IsNClique m s) :
    ∃ d, m ≤ d + 2 ∧ Nontrivial (simplicialRedHom (ZMod 2) (neighborhoodPre G) d) := by
  let o := Classical.choice (exists_linearOrder (bipCells G.Adj))
  have : Finite (bipCells G.Adj) := Subtype.finite
  have := Fintype.ofFinite (bipCells G.Adj)
  obtain ⟨x, hx⟩ := exists_isTower_bipCells_of_isNClique hm hs
  obtain ⟨d, hd, hnt⟩ := hx.exists_nontrivial_redHom augFaces_down (bipFlip_involutive _)
    (@image_bipFlip_mem_augFaces _ G _) (@image_bipFlip_ne _ G _)
    (N := Fintype.card (bipCells G.Adj)) fun t _ => Finset.card_le_univ t
  obtain ⟨e⟩ := nonempty_homotopyEquiv_bipCells_neighborhoodPre G
  exact ⟨d, by omega, (nontrivial_simplicialRedHom_iff_of_homotopyEquiv
    ((realizationHomeomorph (orderComplex (bipCells G.Adj))).symm.toHomotopyEquiv.trans e) d).1 hnt⟩

/-- **The integral homology of neighbourhood complexes and cliques.** If a finite graph `G` has a
clique of `m ≥ 2` vertices, then the integral reduced homology of the neighbourhood complex `N(G)`
does not vanish in some degree `d ≥ m - 3`; if this homology is torsion-free, it does not vanish in
some degree `d ≥ m - 2`. -/
theorem exists_nontrivial_simplicialRedHom_int_neighborhoodPre (hm : 2 ≤ m)
    (hs : G.IsNClique m s) :
    (∃ d, m ≤ d + 3 ∧ Nontrivial (simplicialRedHom ℤ (neighborhoodPre G) d)) ∧
      ((∀ d, IsAddTorsionFree (simplicialRedHom ℤ (neighborhoodPre G) d)) →
        ∃ d, m ≤ d + 2 ∧ Nontrivial (simplicialRedHom ℤ (neighborhoodPre G) d)) := by
  obtain ⟨d, hd, h⟩ := exists_nontrivial_simplicialRedHom_neighborhoodPre hm hs
  let := Classical.choice (exists_linearOrder V)
  rcases d with _ | d
  · -- in degree zero the integral homology does not vanish either
    have h0 : Nontrivial (simplicialRedHom ℤ (neighborhoodPre G) 0) := by
      refine not_subsingleton_iff_nontrivial.1 fun hsub => not_subsingleton_iff_nontrivial.2 h ?_
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hs.2 ▸ hm : 1 < s.card)
      have hmem : ({a} : Finset V) ∈ neighborhoodPre G :=
        ⟨Finset.singleton_nonempty a, b, fun v hv => by
          rw [Finset.mem_singleton.1 hv]
          exact hs.1 ha hb hab⟩
      have hac := (isAcyclicBelow_iff_subsingleton (R := ℤ) hmem 2).2 fun d hd => by
        rwa [show d = 0 by omega]
      exact (isAcyclicBelow_iff_subsingleton hmem 2).1 (hac.of_int (R := ZMod 2)) 0 (by omega)
    exact ⟨⟨0, by omega, h0⟩, fun _ => ⟨0, by omega, h0⟩⟩
  · rcases nontrivial_redHom_int_or augFaces_down h with h1 | ⟨x, hx, h2⟩
    · exact ⟨⟨d + 1, by omega, h1⟩, fun _ => ⟨d + 1, by omega, h1⟩⟩
    · refine ⟨⟨d, by omega, ⟨x, 0, hx⟩⟩, fun htf => absurd ?_ hx⟩
      have := htf d
      exact two_nsmul_eq_zero.1 ((natCast_zsmul x 2).symm.trans h2)

end TopComb
