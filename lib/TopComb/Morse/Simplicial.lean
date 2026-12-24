module

public import TopComb.Morse.Matching
public import Mathlib.Data.Finset.Grade
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

@[expose] public section

/-!
# Acyclic matchings on simplicial complexes and collapses

Let `K` be an abstract simplicial complex, given as a `PreAbstractSimplicialComplex`, and let `M` be
a `PosetMatching` on its face poset `Face K`; the empty set is not a face.

* `PosetMatching.card_up`: the upper face of a pair has one vertex more than the lower one.
* `PosetMatching.isAcyclic_iff_covBy_face`: on a face poset it does not matter whether cycles are
  formed with the strict order or with the covering relation.
* `PosetMatching.collapsesTo_of_isAcyclic`: if `M` is acyclic and `L ≤ K` is a subcomplex that
  contains all critical faces and that respects the pairs, and only finitely many faces of `K` are
  not in `L`, then `K` collapses to `L`.
* `PosetMatching.collapsesTo_of_critical_eq`: in particular a finite complex collapses to the
  subcomplex of the critical faces, if these form a subcomplex.
* `PosetMatching.collapsesTo_iff_exists_isAcyclic`: conversely, each collapse of `K` to `L` gives an
  acyclic matching whose critical faces are the faces of `L`.
* `PosetMatching.collapsible_of_critical_eq`: a finite complex with an acyclic matching that has one
  vertex as its only critical face is collapsible.

The collapses are those of TauCeti (`PreAbstractSimplicialComplex.CollapsesTo`), where also their
topological meaning is proved (a collapse gives a strong deformation retraction of the
realizations).

For matchings in examples see `PosetMatching.patch` and `PosetMatching.insertMatching` in
`TopComb.Morse.Patchwork`; `insertMatching (· ∈ K) x` is a matching on `Face K`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Sections 11.1 and 11.2, pp.
  179–190.
* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
-/

open TauCeti.SetLike PreAbstractSimplicialComplex

namespace TopComb.PosetMatching

universe u

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {M : PosetMatching (Face K)}

/-- A face of a simplicial complex that covers another one has exactly one vertex more. -/
theorem card_eq_of_covBy_face {σ τ : Face K} (h : σ ⋖ τ) : τ.1.card = σ.1.card + 1 := by
  classical
  have hlt : σ.1 ⊂ τ.1 := h.lt
  obtain ⟨x, hx, hxσ⟩ := Finset.exists_of_ssubset hlt
  have hsub : insert x σ.1 ⊆ τ.1 := Finset.insert_subset hx hlt.subset
  have hK : insert x σ.1 ∈ K :=
    (K.isRelLowerSet_faces τ.2).2 hsub (Finset.insert_nonempty x σ.1)
  have h₁ : σ < ⟨insert x σ.1, hK⟩ := Finset.ssubset_insert hxσ
  have h₂ : (⟨insert x σ.1, hK⟩ : Face K) ≤ τ := hsub
  have e : insert x σ.1 = τ.1 := congrArg Subtype.val (h₂.eq_of_not_lt (h.2 h₁))
  rw [← e, Finset.card_insert_of_notMem hxσ]

/-- The upper face of a matched pair has one vertex more than the lower face. -/
theorem card_up {σ : Face K} (h : σ ∈ M.lower) : (M.up σ).1.card = σ.1.card + 1 :=
  card_eq_of_covBy_face (M.covBy_up h)

/-- A matching on the face poset of a simplicial complex is acyclic if and only if it is acyclic
with the covering relation in place of the strict order. -/
theorem isAcyclic_iff_covBy_face : M.IsAcyclic ↔
    ∀ σ, ¬ Relation.TransGen (fun σ' σ => M.Step σ' σ ∧ σ' ⋖ M.up σ) σ σ :=
  isAcyclic_iff_covBy_of_rank (rk := fun σ : Face K => σ.1.card)
    (fun _ _ h => Finset.card_lt_card h) fun σ h => by
      rw [card_up h]
      exact Order.covBy_add_one _

/-- The step of the collapse, for subcomplexes `K'` of `K` that contain `L`. -/
private theorem collapsesTo_aux (hM : M.IsAcyclic) {L : PreAbstractSimplicialComplex ι}
    (hcrit : ∀ σ ∈ M.critical, σ.1 ∈ L) (hinv : M.IsInvariant {σ | σ.1 ∈ L}) (n : ℕ) :
    ∀ K' : PreAbstractSimplicialComplex ι, K' ≤ K → L ≤ K' → M.IsInvariant {σ | σ.1 ∈ K'} →
      ({σ | σ.1 ∈ K' ∧ σ.1 ∉ L} : Set (Face K)).Finite →
      ({σ | σ.1 ∈ K' ∧ σ.1 ∉ L} : Set (Face K)).ncard ≤ n → CollapsesTo K' L := by
  induction n with
  | zero =>
    intro K' hK' hL _ hfin hn
    have hempty := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hn)
    have e : K' = L := le_antisymm (fun σ hσ => by
      by_contra hσL
      exact Set.notMem_empty (⟨σ, hK' hσ⟩ : Face K) (hempty ▸ ⟨hσ, hσL⟩)) hL
    exact e ▸ CollapsesTo.refl K'
  | succ n ih =>
    intro K' hK' hL hinv' hfin hn
    rcases Set.eq_empty_or_nonempty ({σ | σ.1 ∈ K' ∧ σ.1 ∉ L} : Set (Face K)) with hempty | hne
    · exact ih K' hK' hL hinv' hfin (by simp [hempty])
    have hlow : IsLowerSet {σ : Face K | σ.1 ∈ L} := fun σ τ h hσ =>
      (L.isRelLowerSet_faces hσ).2 h (K.isRelLowerSet_faces τ.2).1
    obtain ⟨a, ha, haK, hbK, hfree⟩ := hM.exists_freePair hinv' hinv hlow
      (fun σ hσ => hcrit σ hσ.2) hfin hne
    have hpair : IsFreePair K' a.1 (M.up a).1 :=
      { lower_mem := haK.1
        upper_mem := hbK.1
        lower_ssubset_upper := lt_up ha
        eq_lower_or_eq_upper := fun ω hω h =>
          (hfree ⟨ω, hK' hω⟩ hω h).imp (congrArg Subtype.val) (congrArg Subtype.val) }
    have hmem : ∀ σ : Face K, σ.1 ∈ deletion K' a.1 ↔ σ.1 ∈ K' ∧ σ ≠ a ∧ σ ≠ M.up a := fun σ =>
      mem_deletion.trans ((mem_deletion_of_isFreePair K' hpair).trans (by
        simp only [ne_eq, Subtype.ext_iff]))
    have hsub : ({σ | σ.1 ∈ deletion K' a.1 ∧ σ.1 ∉ L} : Set (Face K)) ⊂
        {σ | σ.1 ∈ K' ∧ σ.1 ∉ L} :=
      ⟨fun σ h => ⟨((hmem σ).mp h.1).1, h.2⟩, fun h => ((hmem a).mp (h haK).1).2.1 rfl⟩
    refine CollapsesTo.head (.of_isFreePair hpair rfl) (ih _ (deletion_le.trans hK') ?_ ?_
      (hfin.subset hsub.subset) (Nat.le_of_lt_succ ((Set.ncard_lt_ncard hsub hfin).trans_le hn)))
    · exact fun σ hσ => mem_deletion.mpr ⟨hL hσ, fun h => haK.2
        ((L.isRelLowerSet_faces hσ).2 h (K.isRelLowerSet_faces a.2).1)⟩
    · intro c hc
      refine (hmem _).trans (Iff.trans ?_ (hmem c).symm)
      refine and_congr (hinv' c hc) ?_
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨fun e => h₂ (e ▸ rfl), fun e => M.up_notMem ha (e ▸ hc)⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨fun e => M.up_notMem hc (e ▸ ha), fun e => h₁ (M.injOn_up hc ha e)⟩

/-- **Acyclic matchings give collapses.** Let `M` be an acyclic matching on the face poset of a
simplicial complex `K`. Let `L` be a subcomplex that contains the critical faces and, with one face
of a matched pair, also the other one, and suppose that only finitely many faces of `K` are not in
`L`. Then `K` collapses to `L`. -/
theorem collapsesTo_of_isAcyclic (hM : M.IsAcyclic) {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ K) (hcrit : ∀ σ ∈ M.critical, σ.1 ∈ L) (hup : ∀ σ ∈ M.lower, σ.1 ∈ L → (M.up σ).1 ∈ L)
    (hfin : (K.faces \ L.faces).Finite) : CollapsesTo K L := by
  refine collapsesTo_aux hM hcrit (fun σ hσ => ⟨fun h => ?_, hup σ hσ⟩) _ K le_rfl hL
    (fun σ _ => iff_of_true (M.up σ).2 σ.2) ?_ le_rfl
  · exact (L.isRelLowerSet_faces h).2 (lt_up hσ).le (K.isRelLowerSet_faces σ.2).1
  · exact Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact hσ)) Subtype.val_injective.injOn

/-- If the critical faces of an acyclic matching on a finite simplicial complex `K` are the faces of
a subcomplex `L`, then `K` collapses to `L`. -/
theorem collapsesTo_of_critical_eq (hM : M.IsAcyclic) (hK : K.faces.Finite)
    {L : PreAbstractSimplicialComplex ι} (hL : L ≤ K)
    (hcrit : ∀ σ : Face K, σ ∈ M.critical ↔ σ.1 ∈ L) : CollapsesTo K L :=
  collapsesTo_of_isAcyclic hM hL (fun σ h => (hcrit σ).mp h)
    (fun σ hσ h => (((hcrit σ).mpr h).1 hσ).elim) (hK.subset Set.sdiff_subset)

/-- A finite simplicial complex with an acyclic matching whose only critical face is a vertex is
collapsible. -/
theorem collapsible_of_critical_eq (hM : M.IsAcyclic) (hK : K.faces.Finite) {v : ι}
    (hv : ({v} : Finset ι) ∈ K) (hcrit : M.critical = {⟨{v}, hv⟩}) : Collapsible K :=
  collapsible_iff.mpr ⟨v, collapsesTo_of_critical_eq hM hK (point_le_iff.mpr hv) fun σ => by
    rw [hcrit, Set.mem_singleton_iff, mem_point, Subtype.ext_iff]⟩

/-- A collapse of `K` to `L` gives an acyclic matching on the set of all finite sets, whose
non-critical elements are the faces of `K` that are not in `L`. -/
theorem exists_isAcyclic_finset_of_collapsesTo {L : PreAbstractSimplicialComplex ι}
    (h : CollapsesTo K L) : ∃ N : PosetMatching (Finset ι), N.IsAcyclic ∧
      ∀ σ, σ ∈ N.critical ↔ (σ ∈ K → σ ∈ L) := by
  classical
  suffices key : ∀ L' ≤ L, (∃ N : PosetMatching (Finset ι), N.IsAcyclic ∧
      ∀ σ, σ ∈ N.critical ↔ (σ ∈ L → σ ∈ L')) → ∃ N : PosetMatching (Finset ι), N.IsAcyclic ∧
        ∀ σ, σ ∈ N.critical ↔ (σ ∈ K → σ ∈ L') by
    refine key L le_rfl
      ⟨default, fun a ha => ?_, fun σ => iff_of_true ⟨fun h => h, fun ⟨_, h, _⟩ => h⟩ id⟩
    obtain ⟨_, h, _⟩ := Relation.TransGen.head'_iff.mp ha
    exact h.1
  refine h.property_of_elementaryCollapsesTo (p := fun X => ∀ L' ≤ X,
    (∃ N : PosetMatching (Finset ι), N.IsAcyclic ∧ ∀ σ, σ ∈ N.critical ↔ (σ ∈ X → σ ∈ L')) →
      ∃ N : PosetMatching (Finset ι), N.IsAcyclic ∧ ∀ σ, σ ∈ N.critical ↔ (σ ∈ K → σ ∈ L'))
    (fun K₁ K₂ h₁₂ ih L' hL' hN => ih L' (hL'.trans h₁₂.le) ?_) fun _ _ => id
  obtain ⟨N, hN, hcrit⟩ := hN
  obtain ⟨σ, τ, hfree, hcov, hmem⟩ := h₁₂.exists_pair
  have hσ : σ ∉ K₂ := fun h => ((hmem σ).mp h).2.1 rfl
  have hτ : τ ∉ K₂ := fun h => ((hmem τ).mp h).2.2 rfl
  refine ⟨N.insertPair σ τ hcov ((hcrit σ).mpr fun h => (hσ h).elim)
    ((hcrit τ).mpr fun h => (hτ h).elim), hN.insertPair fun c hc hlt => ?_, fun ω => ?_⟩
  · have hup : N.up c ∈ K₂ := by
      by_contra hup
      exact ((hcrit _).mpr fun h => (hup h).elim).2 (up_mem_upper hc)
    exact hσ ((K₂.isRelLowerSet_faces hup).2 hlt.le (K₁.isRelLowerSet_faces hfree.lower_mem).1)
  · rw [mem_critical_insertPair, hcrit, hmem]
    constructor
    · rintro ⟨h, h₁, h₂⟩ hω
      exact h ⟨hω, h₁, h₂⟩
    · refine fun h => ⟨fun hω => h hω.1, ?_, ?_⟩
      · rintro rfl
        exact hσ (hL' (h hfree.lower_mem))
      · rintro rfl
        exact hτ (hL' (h hfree.upper_mem))

/-- If `K` collapses to `L`, there is an acyclic matching on the face poset of `K` whose critical
faces are the faces of `L`. -/
theorem exists_isAcyclic_of_collapsesTo {L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    ∃ M : PosetMatching (Face K), M.IsAcyclic ∧ ∀ σ : Face K, σ ∈ M.critical ↔ σ.1 ∈ L := by
  obtain ⟨N, hN, hcrit⟩ := exists_isAcyclic_finset_of_collapsesTo h
  have hmem : ∀ σ, σ ∉ N.critical → σ ∈ K := fun σ hσ => by
    by_contra hK
    exact hσ ((hcrit σ).mpr fun h => (hK h).elim)
  have hinv : N.IsInvariant {σ | σ ∈ K} := fun a ha =>
    iff_of_true (hmem _ fun h => h.2 (up_mem_upper ha)) (hmem _ fun h => h.1 ha)
  exact ⟨N.restrict {σ | σ ∈ K}, hN.comap _, fun σ =>
    (hinv.mem_critical_restrict (x := σ)).trans ((hcrit σ.1).trans ⟨fun h => h σ.2, fun h _ => h⟩)⟩

/-- **Collapses and acyclic matchings.** A finite simplicial complex `K` collapses to a subcomplex
`L` if and only if there is an acyclic matching on the face poset of `K` whose critical faces are
the faces of `L`. -/
theorem collapsesTo_iff_exists_isAcyclic (hK : K.faces.Finite) {L : PreAbstractSimplicialComplex ι}
    (hL : L ≤ K) : CollapsesTo K L ↔
      ∃ M : PosetMatching (Face K), M.IsAcyclic ∧ ∀ σ : Face K, σ ∈ M.critical ↔ σ.1 ∈ L :=
  ⟨exists_isAcyclic_of_collapsesTo, fun ⟨_, hM, h⟩ => collapsesTo_of_critical_eq hM hK hL h⟩

end TopComb.PosetMatching
