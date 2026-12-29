module

public import TopComb.StellarMoves.Alexander
public import TopComb.StellarMoves.BarycentricEdges

/-!
# Subdivisions of edges and piecewise linear homeomorphisms of flag complexes

A simplicial complex is a flag complex if its minimal non-faces have two vertices. By a theorem of
J. W. Alexander two finite simplicial complexes are piecewise linearly homeomorphic if and only if
they are connected by stellar subdivisions and their inverses.

* `TopComb.StellarMoves.plHomeomorphic_iff_exists_edge_sequence`: subdivisions of edges suffice.
* `TopComb.StellarMoves.plHomeomorphic_iff_exists_flag_sequence`: **two finite flag complexes are
  piecewise linearly homeomorphic if and only if they are connected by a sequence of flag complexes
  in which subsequent complexes differ by the subdivision of an edge**.

For the proof let `br Δ` be the barycentric subdivision. A flag complex `Δ` is connected to `br Δ`
through flag complexes by `TopComb.StellarMoves.reflTransGen_barycentricSubdivision`. Stellar
subdivisions reduce to subdivisions of edges, and for a subdivision `Δ'` of an edge of an arbitrary
complex `Δ` the complexes `br Δ` and `br Δ'` are connected through flag complexes by
`TopComb.StellarMoves.sameEdgeType_faceChains`.

## References

* F. H. Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}

omit [DecidableEq ι] in
/-- Chains of faces and injective relabelings. -/
theorem faceChains_map {f : ι → κ} (hf : Function.Injective f) :
    faceChains (K.map f) = (faceChains K).map (Finset.image f) := by
  have hinj := Finset.image_injective hf
  refine (FlipVertex.map_supportedCliqueComplex hinj.injOn ?_ fun X _ Y _ h => ?_).symm
  · ext X
    exact mem_map_iff.symm
  · rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, Finset.image_subset_image_iff hf,
      Finset.image_subset_image_iff hf, hinj.ne_iff]

/-- Stellar equivalent complexes have the same edge type, and their barycentric subdivisions are
connected through flag complexes. -/
private theorem sameEdgeType_of_stellarEquivalent [Countable ι] [Infinite ι]
    {K L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (h : StellarEquivalent K L) :
    SameEdgeType False K L ∧ SameEdgeType True (faceChains K) (faceChains L) := by
  have hfc : ∀ {K : PreAbstractSimplicialComplex ι}, K.faces.Finite →
      (faceChains K).faces.Finite := fun h => finite_faces_supportedCliqueComplex h
  have key : ∀ {K L : PreAbstractSimplicialComplex ι}, StellarEquivalent K L →
      (K.faces.Finite → SameEdgeType False K L ∧
        SameEdgeType True (faceChains K) (faceChains L)) := by
    intro K L h
    induction h using StellarEquivalent.induction with
    | rel A B h =>
      intro hA
      obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.1 h
      refine stellarSubdivision_induction
        (R := fun K L => SameEdgeType False K L ∧ SameEdgeType True (faceChains K) (faceChains L))
        (fun K L h => ⟨h.1.symm, h.2.symm⟩)
        (fun K L M hL h h' => ⟨h.1.trans hL h'.1, h.2.trans (hfc hL) h'.2⟩) ?_ ?_ hA hσ hv
      · intro K x v hK hx hv
        rw [stellarSubdivision_singleton hx hv]
        refine ⟨.of_map hK (Equiv.injective _).injOn, ?_⟩
        rw [faceChains_map (Equiv.injective _)]
        exact .of_map (hfc hK) (Finset.image_injective (Equiv.injective _)).injOn
      · rintro K L hK h
        refine ⟨.of_edgeConnected (.of_isEdgeSubdivision h False.elim), ?_⟩
        obtain ⟨a, b, v, hab, -, hv, rfl⟩ := h
        exact sameEdgeType_faceChains hK hab hv
    | refl A => exact fun hA => ⟨.refl hA, .refl (hfc hA)⟩
    | symm A B h ih =>
      exact fun hB => ⟨(ih (h.finite_faces_iff.2 hB)).1.symm, (ih (h.finite_faces_iff.2 hB)).2.symm⟩
    | trans A B D h h' ih ih' =>
      intro hA
      have hB := h.finite_faces_iff.1 hA
      exact ⟨(ih hA).1.trans hB (ih' hB).1, (ih hA).2.trans (hfc hB) (ih' hB).2⟩
  exact key h hK

/-- Piecewise linearly homeomorphic finite complexes have the same edge type, and two flag complexes
are connected through flag complexes. -/
theorem sameEdgeType_of_plHomeomorphic (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : PLHomeomorphic K L) :
    SameEdgeType False K L ∧ (K.IsFlag → L.IsFlag → SameEdgeType True K L) := by
  have h1 := (sameStellarType_iff_plHomeomorphic hK hL).2 h
  obtain ⟨k, hk⟩ := Set.countable_iff_exists_injOn.1 (finite_setOf_singleton_mem hK).countable
  obtain ⟨l, hl⟩ := Set.countable_iff_exists_injOn.1 (finite_setOf_singleton_mem hL).countable
  obtain ⟨f, g, h2⟩ :=
    ((sameStellarType_iff_of_injOn hK hL hk hl).1 h1).exists_stellarEquivalent_map
  have hkf : {v | ({v} : Finset ι) ∈ K}.InjOn (f ∘ k) := f.injective.comp_injOn hk
  have hlg : {v | ({v} : Finset κ) ∈ L}.InjOn (g ∘ l) := g.injective.comp_injOn hl
  rw [map_map, map_map] at h2
  have fK := finite_faces_map hK (f ∘ k)
  have fL := finite_faces_map hL (g ∘ l)
  obtain ⟨h3, h4⟩ := sameEdgeType_of_stellarEquivalent fK h2
  refine ⟨((SameEdgeType.of_map hK hkf).trans fK h3).trans fL (SameEdgeType.of_map hL hlg).symm,
    fun hKf hLf => ?_⟩
  have h5 := sameEdgeType_self_faceChains (b := True) fK fun _ => isFlag_map hkf hKf
  have h6 := sameEdgeType_self_faceChains (b := True) fL fun _ => isFlag_map hlg hLf
  exact ((((SameEdgeType.of_map hK hkf).trans fK h5).trans
    (finite_faces_supportedCliqueComplex fK) h4).trans
    (finite_faces_supportedCliqueComplex fL) h6.symm).trans fL (SameEdgeType.of_map hL hlg).symm

/-- **Subdivisions of edges suffice.** Two finite simplicial complexes are piecewise linearly
homeomorphic if and only if they are connected, up to a relabeling of the vertices with natural
numbers, by a sequence of subdivisions of edges and their inverses. This is Corollary 4.1 of F. H.
Lutz, E. Nevo, *Stellar theory for flag complexes*, arXiv:1302.5197, a theorem of J. W. Alexander.
-/
theorem plHomeomorphic_iff_exists_edge_sequence (hK : K.faces.Finite) (hL : L.faces.Finite) :
    PLHomeomorphic K L ↔ ∃ (f : ι → ℕ) (g : κ → ℕ), {v | ({v} : Finset ι) ∈ K}.InjOn f ∧
      {v | ({v} : Finset κ) ∈ L}.InjOn g ∧
      ∃ (n : ℕ) (Δ : ℕ → PreAbstractSimplicialComplex ℕ), Δ 0 = K.map f ∧ Δ n = L.map g ∧
        ∀ i < n, IsEdgeSubdivision (Δ i) (Δ (i + 1)) ∨ IsEdgeSubdivision (Δ (i + 1)) (Δ i) := by
  constructor
  · intro h
    obtain ⟨f, g, hf, hg, h1⟩ := (sameEdgeType_of_plHomeomorphic hK hL h).1
    obtain ⟨n, Δ, h0, hn, -, h2⟩ := h1.exists_sequence False.elim
    exact ⟨f, g, hf, hg, n, Δ, h0, hn, h2⟩
  · rintro ⟨f, g, hf, hg, n, Δ, h0, hn, h⟩
    refine SameEdgeType.plHomeomorphic (b := False) ⟨f, g, hf, hg, ?_⟩ hK hL
    rw [← h0, ← hn]
    exact EdgeConnected.of_sequence h fun h => h.elim

/-- **Flag complexes and subdivisions of edges.** Two finite flag complexes are piecewise linearly
homeomorphic if and only if they are connected, up to a relabeling of the vertices with natural
numbers, by a sequence of flag complexes in which each complex arises from the preceding one by the
subdivision of an edge or by the inverse operation. This is Main Theorem 1.2 of F. H. Lutz, E. Nevo,
*Stellar theory for flag complexes*, arXiv:1302.5197. -/
theorem plHomeomorphic_iff_exists_flag_sequence (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hKf : K.IsFlag) (hLf : L.IsFlag) :
    PLHomeomorphic K L ↔ ∃ (f : ι → ℕ) (g : κ → ℕ), {v | ({v} : Finset ι) ∈ K}.InjOn f ∧
      {v | ({v} : Finset κ) ∈ L}.InjOn g ∧
      ∃ (n : ℕ) (Δ : ℕ → PreAbstractSimplicialComplex ℕ), Δ 0 = K.map f ∧ Δ n = L.map g ∧
        (∀ i ≤ n, (Δ i).IsFlag) ∧
        ∀ i < n, IsEdgeSubdivision (Δ i) (Δ (i + 1)) ∨ IsEdgeSubdivision (Δ (i + 1)) (Δ i) := by
  constructor
  · intro h
    obtain ⟨f, g, hf, hg, h1⟩ := (sameEdgeType_of_plHomeomorphic hK hL h).2 hKf hLf
    obtain ⟨n, Δ, h0, hn, h2, h3⟩ := h1.exists_sequence fun _ => isFlag_map hg hLf
    exact ⟨f, g, hf, hg, n, Δ, h0, hn, h2 trivial, h3⟩
  · rintro ⟨f, g, hf, hg, n, Δ, h0, hn, -, h⟩
    exact (plHomeomorphic_iff_exists_edge_sequence hK hL).2 ⟨f, g, hf, hg, n, Δ, h0, hn, h⟩

end TopComb.StellarMoves
