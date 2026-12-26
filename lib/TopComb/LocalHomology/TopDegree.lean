module

public import TopComb.CohenMacaulay.TopHomology
public import TopComb.LocalHomology.Buchsbaum

/-!
# The local homology in the dimension of the complex

Let `L` be a finite complex whose faces have at most `d + 1` vertices, and suppose that the reduced
homology of `L` over a field `k` vanishes below the degree `d`. Then the dimension of `H̃_d(|L|; k)`
is `(-1) ^ d χ̃(L)`, see `TopComb.LocalHomology.finrank_reducedHomology_eq`. Here the homology is
the singular homology of the polyhedron. The degree `d = 0` is included.

For a complex `K` of dimension at most `d` whose local homology vanishes below `d`, this computes
the local homology in the degree `d`: at a point with the carrier `σ` its dimension is
`(-1) ^ (d - |σ|) χ̃(link K σ)`, see `TopComb.LocalHomology.finrank_localHomology_eq`.
-/

public section

open CategoryTheory Limits TauCeti PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain

namespace TopComb.LocalHomology

variable (k : Type) [Field k] {ι : Type} [Finite ι] {d : ℕ}

omit [Finite ι] in
theorem reducedEulerChar_toCx (L : PreAbstractSimplicialComplex ι) :
    (PreCx.toCx L).toPreAbstractSimplicialComplex.reducedEulerChar = L.reducedEulerChar := by
  classical
  rw [← reducedEulerChar_map_of_injective (Function.Embedding.subtype _).injective,
    PreCx.toCx_map L]

omit [Finite ι] in
theorem isAcyclicBelow_toCx_iff {L : PreAbstractSimplicialComplex ι} {m : ℕ} :
    IsAcyclicBelow k (PreCx.toCx L).toPreAbstractSimplicialComplex m ↔ IsAcyclicBelow k L m := by
  classical
  rw [← isAcyclicBelow_map_iff (Function.Embedding.subtype _).injective, PreCx.toCx_map L]

/-- The components of a complex without edges are its vertices. -/
theorem card_zerothHomotopy {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (hK : ∀ σ ∈ K, σ.card ≤ 1) : Nat.card (ZerothHomotopy K.Realization) = Nat.card V := by
  classical
  refine Nat.card_congr ((VertexComponents.realizationEquiv K).symm.trans
    (Equiv.ofBijective (VertexComponents.ofVertex K) ⟨fun v w h => ?_, Quot.mk_surjective⟩).symm)
  have h' : ∀ v w : V, ({v, w} : Finset V) ∈ K → v = w := fun v w h =>
    Finset.card_le_one.mp (hK _ h) v (by simp) w (by simp)
  exact congrArg (Quot.lift id h') h

/-- **The top homology of a polyhedron.** Let `L` be a complex of dimension at most `d` on a finite
set of vertices whose reduced homology over the field `k` vanishes below the degree `d`. Then
`dim H̃_d(|L|; k) = (-1) ^ d χ̃(L)`. -/
theorem finrank_reducedHomology_eq {L : PreAbstractSimplicialComplex ι}
    (hd : ∀ τ ∈ L, τ.card ≤ d + 1) (h : IsAcyclicBelow k L (d + 1)) :
    (Module.finrank k ((reducedSingularHomologyFunctor (ModuleCat.of k k) d).obj
      (TopCat.of (Nerve.Poly L))) : ℤ) = (-1) ^ d * L.reducedEulerChar := by
  classical
  let C := PreCx.toCx L
  have e : C.Realization ≃ₜ Nerve.Poly L :=
    PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top L)
  have hdC : ∀ τ ∈ C, τ.card ≤ d + 1 := fun τ hτ => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    exact hd _ ((PreCx.mem_toCx L).mp hτ)
  have hC : IsAcyclicBelow k C.toPreAbstractSimplicialComplex (d + 1) :=
    (isAcyclicBelow_toCx_iff k).mpr h
  rw [← (e.toHomotopyEquiv.reducedSingularHomologyIso
      (ModuleCat.of k k) d).toLinearEquiv.finrank_eq,
    ← reducedEulerChar_toCx L]
  obtain ⟨o⟩ := exists_linearOrder {a : ι // ({a} : Finset ι) ∈ L}
  cases d with
  | succ d =>
    rw [← finrank_redHom_of_isAcyclicBelow (Set.toFinite _) hdC hC,
      reducedSingularHomologyFunctor_succ]
    exact_mod_cast (redHomSingularLinearEquiv C k d).finrank_eq.symm
  | zero =>
    obtain ⟨v, hv⟩ := (h.mono (by simp)).exists_mem
    let x : C.Realization := C.vertex ⟨v, hv⟩
    have hrank := rank_reducedSingularHomologyFunctor_zero (K := k) (X := TopCat.of C.Realization) x
    have hcard := card_zerothHomotopy C hdC
    have : Finite (VertexComponents.Components C) := Finite.of_surjective _ Quot.mk_surjective
    have hfin : Finite (ZerothHomotopy C.Realization) :=
      Finite.of_equiv _ (VertexComponents.realizationEquiv C)
    have := Fintype.ofFinite (ZerothHomotopy C.Realization)
    have h1 : Module.finrank k ((reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj
        (TopCat.of C.Realization)) + 1 = Nat.card (ZerothHomotopy C.Realization) := by
      have hpos : 0 < Fintype.card (ZerothHomotopy C.Realization) :=
        Fintype.card_pos_iff.mpr ⟨ZerothHomotopy.mk x⟩
      have h2 : Module.finrank k ((reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj
          (TopCat.of C.Realization)) = Fintype.card (ZerothHomotopy C.Realization) - 1 := by
        rw [Module.finrank, hrank]
        change Cardinal.toNat (Cardinal.mk {c : ZerothHomotopy C.Realization // c ≠ _}) = _
        rw [Cardinal.mk_fintype, Cardinal.toNat_natCast, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]
      rw [h2, Nat.card_eq_fintype_card]
      omega
    have h3 := neg_reducedEulerChar_eq_sum_ncard (K := C.toPreAbstractSimplicialComplex)
      (Set.toFinite _) hdC
    have h4 : (faces (augFaces C.toPreAbstractSimplicialComplex) 0).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨∅, Set.ext fun s => ⟨fun h => Finset.card_eq_zero.mp h.2, ?_⟩⟩
      rintro rfl
      exact ⟨.inl rfl, rfl⟩
    have h5 : (faces (augFaces C.toPreAbstractSimplicialComplex) 1).ncard =
        Nat.card {a : ι // ({a} : Finset ι) ∈ L} := by
      rw [← Set.ncard_univ, ← Set.ncard_image_of_injective (Set.univ : Set {a : ι // {a} ∈ L})
        Finset.singleton_injective]
      refine congrArg Set.ncard (Set.ext fun s => ?_)
      constructor
      · rintro ⟨-, hs⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
        exact ⟨a, trivial, rfl⟩
      · rintro ⟨a, -, rfl⟩
        exact ⟨.inr (C.singleton_mem a), Finset.card_singleton a⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one, h4, h5, ← hcard, ← h1] at h3
    push_cast at h3
    linear_combination h3

/-- **The local homology in the top degree.** Let `K` be a complex of dimension at most `d` on a
finite set of vertices, let `x` be a point of `|K|` with the carrier `σ`, and suppose that the
reduced homology of the link of `σ` vanishes below its top degree `d - |σ|`. Then
`dim H_d(|K|, |K| ∖ {x}; k) = (-1) ^ (d + 1 - |σ|) (1 - χ(link K σ))`. -/
theorem finrank_localHomology_eq [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hd : ∀ τ ∈ K, τ.card ≤ d + 1) (x : Nerve.Poly K)
    (h : IsAcyclicBelow k (link K x.1.1.support) (d + 1 - x.1.1.support.card)) :
    (Module.finrank k (localHomology (ModuleCat.of k k) {x} d : ModuleCat.{0} k) : ℤ) =
      (-1) ^ (d + 1 - x.1.1.support.card) * (1 - (link K x.1.1.support).eulerChar) := by
  have := Fintype.ofFinite ι
  have hx := hd _ x.2
  have hl : ∀ τ ∈ link K x.1.1.support, τ.card + x.1.1.support.card ≤ d + 1 := fun τ hτ => by
    obtain ⟨-, hdis, hτ⟩ := mem_link.mp hτ
    rw [← Finset.card_union_of_disjoint hdis]
    exact hd _ hτ
  rcases hx.eq_or_lt with hc | hc
  · have hbot : link K x.1.1.support = ⊥ := by
      by_contra hne
      obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot hne
      have := ((link K x.1.1.support).isRelLowerSet_faces hτ).1.card_pos
      have := hl τ hτ
      omega
    obtain ⟨e⟩ := nonempty_iso_of_link_eq_bot (A := ModuleCat.{0} k) (ModuleCat.of k k) x
      hbot hc.symm
    rw [e.toLinearEquiv.finrank_eq, hbot, hc]
    simp
  · obtain ⟨e⟩ := nonempty_iso_link (A := ModuleCat.{0} k) (ModuleCat.of k k) x
      (d - x.1.1.support.card)
    have hs : d - x.1.1.support.card + x.1.1.support.card = d := by omega
    rw [hs] at e
    have hn : d + 1 - x.1.1.support.card = d - x.1.1.support.card + 1 := by omega
    rw [e.toLinearEquiv.finrank_eq, finrank_reducedHomology_eq k
      (fun τ hτ => by have := hl τ hτ; omega) (hn ▸ h), hn, reducedEulerChar_def, pow_succ]
    ring

end TopComb.LocalHomology
