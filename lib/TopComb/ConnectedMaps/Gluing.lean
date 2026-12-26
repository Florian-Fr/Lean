module

public import TopComb.ConnectedMaps.Criterion
public import TopComb.ConnectedMaps.HomotopyGroups
public import TopComb.Connectivity.GlueCover
public import TopComb.Nerve.NerveLemma

/-!
# Gluing highly connected subcomplexes, in all universes

Let `A` and `B` be subcomplexes of a simplicial complex `K`. If `A` and `B` are `m`-connected and
`A ∩ B` is `(m - 1)`-connected, then `A ∪ B` is `m`-connected. By induction, a union of finitely
many subcomplexes `A i` is `(c - 1)`-connected if every intersection of `t ≥ 1` of them is
`(c - t)`-connected.

* `TopComb.ConnectedMaps.isConnBelow_realization_of_cover`: the case `K = A ∪ B`.
* `TopComb.ConnectedMaps.isConnBelow_poly_sup`: two subcomplexes.
* `TopComb.ConnectedMaps.isConnBelow_poly_biSup`: finitely many subcomplexes.

The last two statements extend `TopComb.isConnBelow_poly_sup` and `TopComb.isConnBelow_poly_biSup`,
which are proved with the Mayer–Vietoris sequence and the Hurewicz theorem for vertex sets in
`Type`, to vertex sets in all universes. The proof here uses neither homology nor the theorem of
Seifert and van Kampen: by the criterion of `TopComb.ConnectedMaps.Criterion` the inclusion of `B`
into `A ∪ B` is an `m`-connected map.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Lemma 10.3 and Theorem 10.6 (ii).
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TopologicalSpace TopComb.Nerve TopComb.Carriers

namespace TopComb.ConnectedMaps

variable {V : Type*} {K : AbstractSimplicialComplex V}

/-- **Gluing two subcomplexes that cover the complex.** Let every face of `K` be a face of `A` or
of `B`. If the polyhedra of `A` and `B` are `m`-connected and the polyhedron of `A ⊓ B` is
`(m - 1)`-connected, then `|K|` is `m`-connected. -/
theorem isConnBelow_realization_of_cover {A B : PreAbstractSimplicialComplex V} {m : ℕ}
    (hK : ∀ σ ∈ K, σ ∈ A ∨ σ ∈ B) (hA : IsConnBelow (m + 1) (poly K A))
    (hB : IsConnBelow (m + 1) (poly K B)) (hAB : IsConnBelow m (poly K (A ⊓ B))) :
    IsConnBelow (m + 1) K.Realization := by
  classical
  have hdown : ∀ {σ τ : Face K}, σ ≤ τ → τ.1 ∈ A → σ.1 ∈ A := fun {σ τ} h hτ =>
    (A.isRelLowerSet_faces hτ).2 h (K.isRelLowerSet_faces σ.2).1
  let Φ : Face K →o Set (poly K B) := ⟨fun σ => {x | σ.1 ∈ A → x.1.1.support ∈ A ⊓ B},
    fun σ τ h x hx hτ => hx (hdown h hτ)⟩
  let Ψ : Face K →o Set K.Realization := ⟨fun σ => {x | σ.1 ∈ A → x ∈ poly K A},
    fun σ τ h x hx hτ => hx (hdown h hτ)⟩
  refine isConnBelow_succ_of_isNConnected (isNConnected_poly_of_carriers (P := B) (n := m) Φ Ψ
    (fun σ hσ hc => ?_) (fun σ hσ hc => ?_) (fun x hx => ⟨?_, x.2⟩) (fun x hx => ?_)
    fun σ y hy hσ => (hy hσ).1) hB
  · have hσA := (hK σ.1 σ.2).resolve_right hσ
    have h1 : (Φ σ : Set (poly K B)) = {x | x.1.1.support ∈ A ⊓ B} :=
      Set.ext fun x => ⟨fun h => h hσA, fun h _ => h⟩
    rw [h1]
    exact ((IsConnBelow.homeomorph_iff (polyInPolyHomeomorph inf_le_right) _).2 hAB).mono
      (by omega)
  · have hσA := (hK σ.1 σ.2).resolve_right hσ
    have h1 : (Ψ σ : Set K.Realization) = poly K A :=
      Set.ext fun x => ⟨fun h => h hσA, fun h _ => h⟩
    rw [h1]
    exact hA.mono hc
  · rwa [carrier_val] at hx
  · rwa [carrier_val] at hx

variable (K)

/-- **Gluing two subcomplexes.** If the polyhedra of `A` and `B` are `m`-connected and the
polyhedron of `A ⊓ B` is `(m - 1)`-connected, then the polyhedron of `A ⊔ B` is `m`-connected. For
vertex sets in `Type` this is `TopComb.isConnBelow_poly_sup`. -/
theorem isConnBelow_poly_sup {A B : PreAbstractSimplicialComplex V} {m : ℕ}
    (hA : IsConnBelow (m + 1) (poly K A)) (hB : IsConnBelow (m + 1) (poly K B))
    (hAB : IsConnBelow m (poly K (A ⊓ B))) : IsConnBelow (m + 1) (poly K (A ⊔ B)) := by
  classical
  let U : PreAbstractSimplicialComplex V := (A ⊔ B) ⊓ K.toPreAbstractSimplicialComplex
  have hU : U ≤ K.toPreAbstractSimplicialComplex := inf_le_right
  let e : (PreCx.toCx U).Realization ≃ₜ poly K U := PreCx.polyHomeomorph K hU
  have key : ∀ (C : PreAbstractSimplicialComplex V), C ≤ A ⊔ B → ∀ {l : ℕ},
      IsConnBelow l (poly (PreCx.toCx U) (comap (Function.Embedding.subtype _) C)) ↔
        IsConnBelow l (poly K C) := by
    intro C hC l
    have hC' : poly K (C ⊓ K.toPreAbstractSimplicialComplex) = poly K C :=
      Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, support_mem K x⟩⟩
    have h1 : poly (PreCx.toCx U) (comap (Function.Embedding.subtype _) C) =
        e ⁻¹' {x | x.1.1.support ∈ C ⊓ K.toPreAbstractSimplicialComplex} := by
      ext x
      change x.1.support.map _ ∈ C ↔ (e x).1.1.support ∈ C ∧ (e x).1.1.support ∈ K
      rw [support_polyHomeomorph K hU x]
      exact ⟨fun h => ⟨h, (support_mem (PreCx.toCx U) x).2⟩, fun h => h.1⟩
    rw [h1, ← hC']
    exact IsConnBelow.homeomorph_iff ((e.subtype fun _ => Iff.rfl).trans
      (polyInPolyHomeomorph (inf_le_inf_right _ hC))) _
  have hU' : IsConnBelow (m + 1) (PreCx.toCx U).Realization := by
    refine isConnBelow_realization_of_cover (A := comap (Function.Embedding.subtype _) A)
      (B := comap (Function.Embedding.subtype _) B) (fun σ hσ => hσ.1)
      ((key A le_sup_left).2 hA) ((key B le_sup_right).2 hB) ?_
    exact (key (A ⊓ B) (inf_le_left.trans le_sup_left)).2 hAB
  have h2 : poly K U = poly K (A ⊔ B) :=
    Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, support_mem K x⟩⟩
  rw [← h2]
  exact (IsConnBelow.homeomorph_iff e _).1 hU'

/-- **Gluing along a finite cover.** Let `S` be a nonempty finite set of indices. If for every
nonempty `T ⊆ S` with `t = #T ≤ c + 1` elements the polyhedron of `⋂_{i ∈ T} A i` is
`(c - t)`-connected, then the polyhedron of `⋃_{i ∈ S} A i` is `(c - 1)`-connected. For vertex and
index sets in `Type` this is `TopComb.isConnBelow_poly_biSup`. -/
theorem isConnBelow_poly_biSup {κ : Type*} {S : Finset κ} (hS : S.Nonempty)
    {A : κ → PreAbstractSimplicialComplex V} {c : ℕ}
    (h : ∀ T ⊆ S, T.Nonempty → T.card ≤ c + 1 →
      IsConnBelow (c + 1 - T.card) (poly K (⨅ i ∈ T, A i))) :
    IsConnBelow c (poly K (⨆ i ∈ S, A i)) := by
  classical
  have hSup : ∀ (S : Finset κ) (A : κ → PreAbstractSimplicialComplex V) (σ : Finset V),
      σ ∈ ⨆ i ∈ S, A i ↔ ∃ i ∈ S, σ ∈ A i := fun S A σ => by
    simp only [mem_iSup_iff, exists_prop]
  have hInf : ∀ (T : Finset κ) (A : κ → PreAbstractSimplicialComplex V) (σ : Finset V),
      T.Nonempty → (σ ∈ ⨅ i ∈ T, A i ↔ ∀ i ∈ T, σ ∈ A i) := fun T A σ ⟨i, hi⟩ => by
    rw [Nerve.mem_iInf_finset]
    exact ⟨fun h => h.2, fun h => ⟨((A i).isRelLowerSet_faces (h i hi)).1, h⟩⟩
  induction S using Finset.induction_on generalizing A c with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a S ha ih =>
    -- the single piece `A a`
    have hsingle : (⨅ i ∈ ({a} : Finset κ), A i) = A a := by
      refine SetLike.ext fun σ => ?_
      rw [hInf _ _ _ (Finset.singleton_nonempty a)]
      simp
    have hA : IsConnBelow c (poly K (A a)) := by
      have := h {a} (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a S))
        (Finset.singleton_nonempty a) (by simp)
      rwa [hsingle, Finset.card_singleton, Nat.add_sub_cancel] at this
    have hsup : (⨆ i ∈ insert a S, A i) = A a ⊔ ⨆ i ∈ S, A i := by
      refine SetLike.ext fun σ => ?_
      change σ ∈ ⨆ i ∈ insert a S, A i ↔ σ ∈ A a ∨ σ ∈ ⨆ i ∈ S, A i
      rw [hSup, hSup]
      simp
    rcases S.eq_empty_or_nonempty with rfl | hS'
    · have : (⨆ i ∈ insert a (∅ : Finset κ), A i) = A a := by
        refine SetLike.ext fun σ => ?_
        rw [hSup]
        simp
      rw [this]
      exact hA
    rw [hsup]
    cases c with
    | zero =>
      obtain ⟨y⟩ := hA.1
      exact (isConnBelow_zero _).2 ⟨⟨y.1, Or.inl y.2⟩⟩
    | succ m =>
      -- the union of the remaining pieces
      have hB : IsConnBelow (m + 1) (poly K (⨆ i ∈ S, A i)) :=
        ih hS' fun T hT hTne hTc => h T (hT.trans (Finset.subset_insert a S)) hTne hTc
      -- its intersection with `A a` is the union of the pieces `A a ⊓ A i`
      have hdist : A a ⊓ (⨆ i ∈ S, A i) = ⨆ i ∈ S, (A a ⊓ A i) := by
        refine SetLike.ext fun σ => ?_
        change σ ∈ A a ∧ σ ∈ ⨆ i ∈ S, A i ↔ _
        rw [hSup, hSup]
        exact ⟨fun ⟨h1, i, hi, h2⟩ => ⟨i, hi, h1, h2⟩, fun ⟨i, hi, h1, h2⟩ => ⟨h1, i, hi, h2⟩⟩
      refine isConnBelow_poly_sup K hA hB ?_
      rw [hdist]
      refine ih hS' fun T hT hTne hTc => ?_
      have haT : a ∉ T := fun h' => ha (hT h')
      have hT' := h (insert a T) (Finset.insert_subset_insert a hT) (Finset.insert_nonempty a T)
        (by rw [Finset.card_insert_of_notMem haT]; omega)
      have hinf : (⨅ i ∈ T, (A a ⊓ A i)) = ⨅ i ∈ insert a T, A i := by
        refine SetLike.ext fun σ => ?_
        rw [hInf _ _ _ hTne, hInf _ _ _ (Finset.insert_nonempty a T)]
        constructor
        · intro h' i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · obtain ⟨j, hj⟩ := hTne
            exact (h' j hj).1
          · exact (h' i hi).2
        · exact fun h' i hi =>
            ⟨h' a (Finset.mem_insert_self a T), h' i (Finset.mem_insert_of_mem hi)⟩
      rw [hinf]
      rw [Finset.card_insert_of_notMem haT] at hT'
      exact hT'.mono (by omega)

end TopComb.ConnectedMaps
