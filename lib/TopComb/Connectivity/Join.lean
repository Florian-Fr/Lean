module

public import TopComb.Connectivity.JoinLow
public import TopComb.Connectivity.JoinChains
public import TopComb.Connectivity.TensorConn

/-!
# Connectivity of joins of simplicial complexes

`TopComb.isConnBelow_join`: for finite abstract simplicial complexes `K` and `L`, if `|K|` is
`IsConnBelow a` and `|L|` is `IsConnBelow b`, then `|K ∗ L|` is `IsConnBelow (a + b + 1)`. In the
papers' convention, `conn (K ∗ L) ≥ conn K + conn L + 2`. This is the inequality of Lemma 2.1 of
arXiv:2005.05251, after J. Matoušek, *Using the Borsuk–Ulam theorem*, Proposition 4.4.3, and
J. Milnor, *Construction of universal bundles. II*, Ann. of Math. 63 (1956), §2.

The proof:
* `π₀` and `π₁`: `TopComb.isConnBelow_one_join`, `TopComb.isConnBelow_two_join_of_left`;
* homology: the augmented chains of the join are the tensor product of those of the factors
  (`TopComb.augChainsJoinIso`), so its reduced homology vanishes up to degree `a + b`
  (`TopComb.isZero_homology_tensorObj_succ`);
* the Hurewicz theorem (`TopComb.isConnBelow_add_two_of_homology`).

Also: the `IsNConnected` form `TopComb.isNConnected_join`, the form for polyhedra of precomplexes
`TopComb.isConnBelow_poly_join`, and `TopComb.isConnBelow_one_of_connected_graph` (a complex whose
`1`-skeleton is connected has path-connected realization).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AbstractSimplicialComplex

namespace TopComb

variable {α β : Type} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

theorem nonempty_of_isConnBelow {M : AbstractSimplicialComplex α} {a : ℕ}
    (h : IsConnBelow a M.Realization) : Nonempty α := by
  obtain ⟨x⟩ := (isConnBelow_zero _).1 (h.mono (Nat.zero_le a))
  obtain ⟨v, -⟩ := (M.isRelLowerSet_faces (support_mem M x)).1
  exact ⟨v⟩

instance (γ : Type) [LinearOrder γ] (M : AbstractSimplicialComplex γ) (n : ℕ) :
    Module.Free ℤ ((augChains M).X n) :=
  Module.Free.of_basis (Finsupp.basisSingleOne (R := ℤ) (ι := AugFace M n))

/-- The reduced homology of `|K ∗ L|` vanishes in degrees `1, …, a + b` when `|K|` is
`IsConnBelow a` and `|L|` is `IsConnBelow b`. -/
theorem isZero_homology_join [LinearOrder α] [LinearOrder β] {a b : ℕ}
    (hK : IsConnBelow a K.Realization) (hL : IsConnBelow b L.Realization) {m : ℕ}
    (hm : m + 1 ≤ a + b) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (K.join L).Realization)) := by
  have h := isZero_homology_tensorObj_succ (C := augChains K) (D := augChains L)
    (fun i hi => isZero_augChains_homology hK hi) (fun j hj => isZero_augChains_homology hL hj)
    (m := m + 1) hm
  exact (h.of_iso ((HomologicalComplex.homologyFunctor _ _ (m + 2)).mapIso
    (augChainsJoinIso K L))).of_iso
      (@augChainsHomologyIso (α ⊕ β) (K.join L) (sumLexOrder α β) m).symm

/-- **Connectivity of joins.** If `|K|` is `IsConnBelow a` and `|L|` is `IsConnBelow b`, then
`|K ∗ L|` is `IsConnBelow (a + b + 1)`: `conn (K ∗ L) ≥ conn K + conn L + 2`. This is Lemma 2.1 of
arXiv:2005.05251 (J. Matoušek, *Using the Borsuk–Ulam theorem*, Proposition 4.4.3), as an
inequality, for finite complexes; see also J. Milnor, *Construction of universal bundles. II*,
§2. -/
theorem isConnBelow_join [Finite α] [Finite β] {a b : ℕ}
    (hK : IsConnBelow a K.Realization) (hL : IsConnBelow b L.Realization) :
    IsConnBelow (a + b + 1) (K.join L).Realization := by
  have := nonempty_of_isConnBelow hK
  have := nonempty_of_isConnBelow hL
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · rw [hab]
    exact isConnBelow_one_join
  obtain ⟨na, ⟨ea⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨nb, ⟨eb⟩⟩ := Finite.exists_equiv_fin β
  let : LinearOrder α := LinearOrder.lift' ea ea.injective
  let : LinearOrder β := LinearOrder.lift' eb eb.injective
  have : SimplyConnectedSpace (K.join L).Realization := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · exact (isConnBelow_two_join_of_right (hL.mono (by omega))).simplyConnectedSpace
    · exact (isConnBelow_two_join_of_left (hK.mono (by omega))).simplyConnectedSpace
  obtain ⟨n, hn⟩ : ∃ n, a + b + 1 = n + 2 := ⟨a + b - 1, by omega⟩
  rw [hn]
  refine isConnBelow_add_two_of_homology fun j hj₂ hj => ?_
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact isZero_homology_join hK hL (by omega)

/-- **Connectivity of joins**, `IsNConnected` form: if `|K|` is `k`-connected and `|L|` is
`l`-connected, then `|K ∗ L|` is `(k + l + 2)`-connected. -/
theorem isNConnected_join [Finite α] [Finite β] {k l : ℕ}
    (hK : IsNConnected k K.Realization) (hL : IsNConnected l L.Realization) :
    IsNConnected (k + l + 2) (K.join L).Realization := by
  have h := isConnBelow_join (isConnBelow_succ_iff_isNConnected'.2 hK)
    (isConnBelow_succ_iff_isNConnected'.2 hL)
  rw [show k + 1 + (l + 1) + 1 = k + l + 2 + 1 by omega] at h
  exact isConnBelow_succ_iff_isNConnected'.1 h

/-- **Connectivity of joins of polyhedra.** For precomplexes `P ≤ K` and `Q ≤ L` of finite
complexes, if the polyhedron of `P` is `IsConnBelow a` and that of `Q` is `IsConnBelow b`, then
the polyhedron of `P ∗ Q` in `|K ∗ L|` is `IsConnBelow (a + b + 1)`. -/
theorem isConnBelow_poly_join [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    {P : PreAbstractSimplicialComplex α} {Q : PreAbstractSimplicialComplex β} {a b : ℕ}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) (hQ : Q ≤ L.toPreAbstractSimplicialComplex)
    (hP' : IsConnBelow a (poly K P)) (hQ' : IsConnBelow b (poly L Q)) :
    IsConnBelow (a + b + 1) (poly (K.join L) (P.join Q)) := by
  classical
  have hJ := isConnBelow_join
    ((IsConnBelow.homeomorph_iff (PreCx.polyHomeomorph K hP) a).2 hP')
    ((IsConnBelow.homeomorph_iff (PreCx.polyHomeomorph L hQ) b).2 hQ')
  let f := Function.Embedding.sumMap (Function.Embedding.subtype fun x : α => ({x} : Finset α) ∈ P)
    (Function.Embedding.subtype fun x : β => ({x} : Finset β) ∈ Q)
  have hmap : ((PreCx.toCx P).join (PreCx.toCx Q)).toPreAbstractSimplicialComplex.map f =
      P.join Q := by
    rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
    rw [show (⇑f : _ → α ⊕ β) = Sum.map Subtype.val Subtype.val from rfl,
      PreAbstractSimplicialComplex.map_join]
    rw [show (Subtype.val : {x : α // ({x} : Finset α) ∈ P} → α) =
      ⇑(Function.Embedding.subtype _) from rfl, PreCx.toCx_map,
      show (Subtype.val : {x : β // ({x} : Finset β) ∈ Q} → β) =
      ⇑(Function.Embedding.subtype _) from rfl, PreCx.toCx_map]
  have hPQ : P.join Q ≤ (K.join L).toPreAbstractSimplicialComplex := by
    rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.join_mono hP hQ
  exact (IsConnBelow.homeomorph_iff (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    ((PreCx.toCx P).join (PreCx.toCx Q)).toPreAbstractSimplicialComplex f hmap rfl hPQ) _).1 hJ

/-- A complex whose `1`-skeleton is a connected graph has path-connected realization. -/
theorem isConnBelow_one_of_connected_graph {γ : Type*} [Finite γ] [DecidableEq γ] [Nonempty γ]
    (M : AbstractSimplicialComplex γ)
    (h : ∀ v w : γ, VertexComponents.ofVertex M v = VertexComponents.ofVertex M w) :
    IsConnBelow 1 M.Realization := by
  obtain ⟨v₀⟩ := ‹Nonempty γ›
  have hsub : Subsingleton (ZerothHomotopy M.Realization) :=
    ⟨fun x y => by
      obtain ⟨u, rfl⟩ := (VertexComponents.realizationEquiv M).surjective x
      obtain ⟨w, rfl⟩ := (VertexComponents.realizationEquiv M).surjective y
      induction u using Quot.ind with
      | _ u =>
        induction w using Quot.ind with
        | _ w => exact congrArg _ (h u w)⟩
  refine (isConnBelow_one_iff _).2 ⟨⟨M.vertex v₀⟩, ?_⟩
  rw [pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨⟨ZerothHomotopy.mk (M.vertex v₀)⟩, hsub⟩

end TopComb
