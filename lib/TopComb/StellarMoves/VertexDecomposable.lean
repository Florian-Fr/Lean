module

public import TopComb.StellarMoves.LinkFormulas
public import TopComb.Evasive.Decomposable
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Pure

/-!
# Vertex-decomposable complexes and stellar subdivisions

Links of vertex-decomposable complexes, joins of vertex-decomposable complexes with simplices, and
stellar subdivisions of vertex-decomposable complexes are vertex-decomposable (J. S. Provan and
L. J. Billera 1980 introduced vertex decompositions and studied their behavior under subdivisions).

* `TopComb.StellarMoves.isVertexDecomposable_link`: links.
* `TopComb.StellarMoves.isVertexDecomposable_simplexBoundary`: boundaries of simplices.
* `TopComb.StellarMoves.isVertexDecomposable_simplexJoin`: joins with a simplex.
* `TopComb.StellarMoves.isVertexDecomposable_stellarSubdivision`: **stellar subdivisions**.

For the last statement let `u` be a vertex of the decomposition of `K`. If `u ∉ σ`, then link and
deletion of `u` in the subdivision are subdivisions of link and deletion of `u` in `K`. If `u ∈ σ`
and `K` is not a cone with apex `u`, then the subdivision is decomposed at `u` and then at the
vertex of the subdivision. For cones the statement is proved for joins of simplices `A ⊆ σ` with
vertex-decomposable complexes.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

variable {ι : Type*} [DecidableEq ι] {K L D : PreAbstractSimplicialComplex ι}
  {A σ τ ρ : Finset ι} {u v : ι} {d : ℕ}

/-! ### Links, deletions and joins with simplices -/

/-- The join of the simplex `A` and the complex `L`. -/
def simplexJoin (A : Finset ι) (L : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex ι :=
  disjJoin (PreAbstractSimplicialComplex.simplex A) L

theorem augMem_simplexJoin :
    AugMem (simplexJoin A L) ρ ↔ AugMem L (ρ \ A) := by
  rw [simplexJoin, augMem_disjJoin]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    have hαA : α ⊆ A := by
      rcases hα with rfl | hα
      exacts [empty_subset _, (mem_simplex.1 hα).2]
    refine hβ.mono fun x hx => ?_
    rw [mem_sdiff, mem_union] at hx
    exact hx.1.resolve_left fun h' => hx.2 (hαA h')
  · intro hρ
    refine ⟨ρ ∩ A, ρ \ A, ?_, hρ, by rw [union_comm, sdiff_union_inter]⟩
    exact (ρ ∩ A).eq_empty_or_nonempty.imp_right fun h' => mem_simplex.2 ⟨h', inter_subset_right⟩

theorem mem_simplexJoin :
    ρ ∈ simplexJoin A L ↔ ρ.Nonempty ∧ AugMem L (ρ \ A) := by
  rw [mem_iff_augMem, augMem_simplexJoin]

theorem simplexJoin_bot : simplexJoin A (⊥ : PreAbstractSimplicialComplex ι) =
    PreAbstractSimplicialComplex.simplex A :=
  disjJoin_bot_right _

omit [DecidableEq ι] in
theorem augMem_deletion : AugMem (deletion K {u}) ρ ↔ AugMem K ρ ∧ u ∉ ρ := by
  rw [AugMem, AugMem, mem_deletion, Finset.singleton_subset_iff]
  constructor
  · rintro (rfl | h)
    exacts [⟨.inl rfl, notMem_empty _⟩, ⟨.inr h.1, h.2⟩]
  · rintro ⟨rfl | h, h'⟩
    exacts [.inl rfl, .inr ⟨h, h'⟩]

theorem disjoint_link (h : ∀ σ ∈ L, Disjoint σ A) : ∀ σ ∈ link L τ, Disjoint σ A :=
  fun σ hσ => h σ (mem_link.1 hσ).1

omit [DecidableEq ι] in
theorem disjoint_deletion (h : ∀ σ ∈ L, Disjoint σ A) : ∀ σ ∈ deletion L τ, Disjoint σ A :=
  fun σ hσ => h σ (mem_deletion.1 hσ).1

theorem singleton_mem_simplexJoin (h : ∀ σ ∈ L, Disjoint σ A) (hu : ({u} : Finset ι) ∈ L) :
    ({u} : Finset ι) ∈ simplexJoin A L := by
  rw [mem_simplexJoin, sdiff_eq_self_of_disjoint (h _ hu)]
  exact ⟨Finset.singleton_nonempty u, .inr hu⟩

theorem link_simplexJoin (h : ∀ σ ∈ L, Disjoint σ A) (hu : ({u} : Finset ι) ∈ L) :
    link (simplexJoin A L) {u} = simplexJoin A (link L {u}) := by
  have huA : u ∉ A := Finset.disjoint_singleton_left.1 (h _ hu)
  refine ext_augMem fun ρ => ?_
  rw [augMem_link (singleton_mem_simplexJoin h hu), augMem_simplexJoin,
    augMem_link hu, mem_simplexJoin, union_sdiff_distrib,
    sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.2 huA),
    Finset.disjoint_singleton_right, Finset.disjoint_singleton_right, mem_sdiff]
  constructor
  · rintro ⟨h1, -, h2⟩
    refine ⟨fun h' => h1 h'.1, h2.resolve_left fun h3 => ?_⟩
    exact notMem_empty u (h3 ▸ mem_union_right _ (Finset.mem_singleton_self u))
  · rintro ⟨h1, h2⟩
    exact ⟨fun h' => h1 ⟨h', huA⟩, (Finset.singleton_nonempty u).mono subset_union_right, .inr h2⟩

theorem deletion_simplexJoin (huA : u ∉ A) :
    deletion (simplexJoin A L) {u} = simplexJoin A (deletion L {u}) := by
  refine ext_augMem fun ρ => ?_
  rw [augMem_deletion, augMem_simplexJoin, augMem_simplexJoin,
    augMem_deletion, mem_sdiff]
  tauto

theorem isPure_simplexJoin (h : ∀ σ ∈ L, Disjoint σ A) (hL : L.IsPure d) (hne : L ≠ ⊥) :
    (simplexJoin A L).IsPure (A.card + d) := by
  rw [isPure_iff]
  intro ρ hρ
  have h1 := (mem_simplexJoin.1 hρ).2
  obtain ⟨F, hF, hρF, hc⟩ : ∃ F ∈ L, ρ \ A ⊆ F ∧ F.card = d + 1 := by
    rcases h1 with h1 | h1
    · obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.2 hne)
      obtain ⟨F, hF, -, hc⟩ := isPure_iff.1 hL σ hσ
      exact ⟨F, hF, by rw [h1]; exact empty_subset _, hc⟩
    · exact isPure_iff.1 hL _ h1
  refine ⟨A ∪ F, mem_simplexJoin.2 ⟨(nonempty_of_mem hF).mono subset_union_right, ?_⟩, ?_, ?_⟩
  · rw [union_sdiff_left, sdiff_eq_self_of_disjoint (h F hF)]
    exact .inr hF
  · exact sdiff_le_iff.1 hρF
  · rw [card_union_of_disjoint (h F hF).symm, hc, Nat.add_assoc]

theorem exists_isPure_simplexJoin (h : ∀ σ ∈ L, Disjoint σ A) (hL : ∃ d, L.IsPure d) :
    ∃ d, (simplexJoin A L).IsPure d := by
  obtain ⟨d, hL⟩ := hL
  by_cases hne : L = ⊥
  · rw [hne, simplexJoin_bot]
    exact (isVertexDecomposable_simplex A).exists_isPure
  · exact ⟨_, isPure_simplexJoin h hL hne⟩

/-- **Joins of simplices and vertex-decomposable complexes** are vertex-decomposable. -/
theorem isVertexDecomposable_simplexJoin (hL : IsVertexDecomposable L)
    (h : ∀ σ ∈ L, Disjoint σ A) : IsVertexDecomposable (simplexJoin A L) := by
  induction hL using IsVertexDecomposable.induction with
  | bot => rw [simplexJoin_bot]; exact isVertexDecomposable_simplex A
  | step L u hpure hu _ _ ih1 ih2 =>
    refine .of_link_deletion (v := u) (exists_isPure_simplexJoin h hpure)
      (singleton_mem_simplexJoin h hu) ?_ ?_
    · rw [link_simplexJoin h hu]; exact ih1 (disjoint_link h)
    · rw [deletion_simplexJoin (Finset.disjoint_singleton_left.1 (h _ hu))]
      exact ih2 (disjoint_deletion h)

/-- **Links of vertex-decomposable complexes** are vertex-decomposable. -/
theorem isVertexDecomposable_link (hK : IsVertexDecomposable K) (hσ : σ.Nonempty) :
    IsVertexDecomposable (link K σ) := by
  induction hK using IsVertexDecomposable.induction generalizing σ with
  | bot =>
    have : link (⊥ : PreAbstractSimplicialComplex ι) σ = ⊥ :=
      eq_bot_iff.2 fun ρ hρ => (mem_link.1 (show ρ ∈ link _ _ from hρ)).1
    rw [this]; exact .bot
  | step K u hpure hu hlink _ ih1 ih2 =>
    by_cases hσK : σ ∈ K
    swap
    · rw [link_eq_bot_of_notMem hσ hσK]; exact .bot
    by_cases huσ : u ∈ σ
    · rcases (σ.erase u).eq_empty_or_nonempty with he | hne
      · have : σ = {u} := by rw [← insert_erase huσ, he]; rfl
        rw [this]; exact hlink
      · rw [← link_link_singleton_erase huσ]; exact ih1 hne
    · have e2 : deletion (link K σ) {u} = link (deletion K {u}) σ := by
        have hσD : σ ∈ deletion K {u} :=
          mem_deletion.2 ⟨hσK, fun h => huσ (Finset.singleton_subset_iff.1 h)⟩
        refine ext_augMem fun ρ => ?_
        rw [augMem_deletion, augMem_link hσK, augMem_link hσD, mem_deletion,
          Finset.singleton_subset_iff, mem_union]
        tauto
      by_cases hul : ({u} : Finset ι) ∈ link K σ
      · refine .of_link_deletion (v := u) ?_ hul ?_ (e2 ▸ ih2 hσ)
        · obtain ⟨d, hd⟩ := hpure
          exact ⟨_, hd.link⟩
        · have hdis : Disjoint σ ({u} : Finset ι) := Finset.disjoint_singleton_right.2 huσ
          rw [link_link hdis, union_comm, ← link_link hdis.symm]
          exact ih1 hσ
      · have e3 : deletion (link K σ) {u} = link K σ := by
          refine SetLike.ext fun ρ => ?_
          rw [mem_deletion, Finset.singleton_subset_iff]
          exact and_iff_left_of_imp fun h => notMem_of_singleton_notMem hul h
        rw [← e3, e2]; exact ih2 hσ

theorem insert_ssubset_insert_iff_of_notMem {a : ι} (hρ : a ∉ ρ) (hσ : a ∉ σ) :
    insert a ρ ⊂ insert a σ ↔ ρ ⊂ σ := by
  rw [Finset.ssubset_def, Finset.ssubset_def, Finset.insert_subset_insert_iff hρ,
    Finset.insert_subset_insert_iff hσ]

/-- **Boundaries of simplices** are vertex-decomposable. -/
theorem isVertexDecomposable_simplexBoundary (A : Finset ι) :
    IsVertexDecomposable (simplexBoundary A) := by
  induction A using Finset.induction_on with
  | empty =>
    have : simplexBoundary (∅ : Finset ι) = ⊥ :=
      eq_bot_iff.2 fun σ hσ => ((mem_simplexBoundary.1 hσ).2.ne_bot rfl).elim
    rw [this]; exact .bot
  | insert a B ha ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · have : simplexBoundary (insert a (∅ : Finset ι)) = ⊥ := by
        refine eq_bot_iff.2 fun σ hσ => ?_
        obtain ⟨h1, h2⟩ := mem_simplexBoundary.1 hσ
        exact absurd (Finset.ssubset_singleton_iff.1 h2) h1.ne_empty
      rw [this]; exact .bot
    · have hne := insert_nonempty a B
      have hmem : ({a} : Finset ι) ∈ simplexBoundary (insert a B) := by
        rw [mem_simplexBoundary]
        refine ⟨by simp, (Finset.singleton_subset_iff.2 (mem_insert_self _ _)).ssubset_of_ne ?_⟩
        intro h
        obtain ⟨b, hb⟩ := hB
        exact ha (Finset.mem_singleton.1 (h.ge (mem_insert_of_mem hb)) ▸ hb)
      refine .of_link_deletion (v := a) ⟨B.card - 1, ?_⟩ hmem ?_ ?_
      · refine isPure_simplexBoundary ?_
        rw [card_insert_of_notMem ha]
        have := card_pos.2 hB
        omega
      · have : link (simplexBoundary (insert a B)) {a} = simplexBoundary B := by
          refine ext_augMem fun ρ => ?_
          rw [augMem_link hmem, augMem_simplexBoundary hB, mem_iff_augMem,
            augMem_simplexBoundary hne, Finset.disjoint_singleton_right, union_comm,
            Finset.singleton_union]
          constructor
          · rintro ⟨h1, -, h2⟩
            exact (insert_ssubset_insert_iff_of_notMem h1 ha).1 h2
          · intro h
            have h1 : a ∉ ρ := fun h' => ha (h.subset h')
            exact ⟨h1, insert_nonempty _ _, (insert_ssubset_insert_iff_of_notMem h1 ha).2 h⟩
        rw [this]; exact ih
      · have : deletion (simplexBoundary (insert a B)) {a} =
            PreAbstractSimplicialComplex.simplex B := by
          refine SetLike.ext fun ρ => ?_
          rw [mem_deletion, mem_simplexBoundary, mem_simplex, Finset.singleton_subset_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨h1, (subset_insert_iff_of_notMem h3).1 h2.subset⟩
          · rintro ⟨h1, h2⟩
            have h3 : a ∉ ρ := fun h => ha (h2 h)
            exact ⟨⟨h1, (h2.trans (subset_insert _ _)).ssubset_of_ne
              fun h => h3 (h ▸ mem_insert_self _ _)⟩, h3⟩
        rw [this]; exact isVertexDecomposable_simplex B

/-! ### Stellar subdivisions -/

/-- Link and deletion of a vertex of the decomposition: if they are different, the deletion has the
dimension of the complex. -/
theorem isPure_deletion_of_ne (hL : L.IsPure d) {e : ℕ} (hD : (deletion L {u}).IsPure e)
    (hne : deletion L {u} ≠ link L {u}) : (deletion L {u}).IsPure d := by
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ ∈ deletion L {u}, ρ ∉ link L {u} := by
    by_contra! h
    exact hne (le_antisymm h (link_le_deletion_of_nonempty (Finset.singleton_nonempty u)))
  obtain ⟨F, hF, hρF, hc⟩ := isPure_iff.1 hD ρ hρ
  obtain ⟨hFL, huF⟩ := mem_deletion.1 hF
  obtain ⟨G, hG, hFG, hc'⟩ := isPure_iff.1 hL F hFL
  rw [Finset.singleton_subset_iff] at huF
  have huG : u ∉ G := by
    intro huG
    refine hρ' (mem_link.2 ⟨(mem_deletion.1 hρ).1, ?_, ?_⟩)
    · exact Finset.disjoint_singleton_right.2 fun h => huF (hρF h)
    · exact mem_of_subset hG (union_subset (hρF.trans hFG) (Finset.singleton_subset_iff.2 huG))
        ((Finset.singleton_nonempty u).mono subset_union_right)
  have hGD : G ∈ deletion L {u} :=
    mem_deletion.2 ⟨hG, fun h => huG (Finset.singleton_subset_iff.1 h)⟩
  have h1 := hD.card_le hGD
  have h2 := card_le_card hFG
  obtain rfl : e = d := by omega
  exact hD

theorem deletion_stellarSubdivision_of_notMem (huσ : u ∉ σ) (huv : u ≠ v) :
    deletion (stellarSubdivision K σ v) {u} = stellarSubdivision (deletion K {u}) σ v := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_deletion, mem_stellarSubdivision_iff, mem_stellarSubdivision_iff, mem_deletion,
    mem_deletion, Finset.singleton_subset_iff, Finset.singleton_subset_iff, mem_union, mem_erase]
  tauto

/-- The induction: the statement for joins of a simplex `A ⊆ σ` and a vertex-decomposable
complex. -/
theorem isVertexDecomposable_stellarSubdivision_simplexJoin (hL : IsVertexDecomposable L)
    (h : ∀ σ ∈ L, Disjoint σ A) (hAσ : A ⊆ σ) (hσ : σ ∈ simplexJoin A L)
    (hv : ({v} : Finset ι) ∉ simplexJoin A L) :
    IsVertexDecomposable (stellarSubdivision (simplexJoin A L) σ v) := by
  induction hL using IsVertexDecomposable.induction generalizing A σ with
  | bot =>
    rw [simplexJoin_bot] at hσ hv ⊢
    obtain rfl : σ = A := (mem_simplex.1 hσ).2.antisymm hAσ
    have hσne := nonempty_of_mem hσ
    have hvσ := notMem_of_singleton_notMem hv hσ
    have hvS := singleton_mem_stellarSubdivision_iff (v := v).2 hσ
    have e1 : link (stellarSubdivision (PreAbstractSimplicialComplex.simplex σ) σ v) {v} =
        simplexBoundary σ := by
      refine ext_augMem fun ρ => ?_
      rw [augMem_link hvS, augMem_simplexBoundary hσne, Finset.disjoint_singleton_right, union_comm,
        Finset.singleton_union]
      constructor
      · rintro ⟨h1, h2⟩
        rw [insert_mem_stellarSubdivision_iff h1, mem_simplex] at h2
        exact ⟨subset_union_left.trans h2.2.2, h2.1⟩
      · intro h1
        have h2 : v ∉ ρ := fun h' => hvσ (h1.subset h')
        rw [insert_mem_stellarSubdivision_iff h2, mem_simplex]
        exact ⟨h2, h1.not_subset, hσne.mono subset_union_right,
          union_subset h1.subset Finset.Subset.rfl⟩
    have e2 : deletion (stellarSubdivision (PreAbstractSimplicialComplex.simplex σ) σ v) {v} =
        simplexBoundary σ := by
      refine SetLike.ext fun ρ => ?_
      rw [mem_deletion, Finset.singleton_subset_iff, mem_simplexBoundary]
      constructor
      · rintro ⟨h1, h2⟩
        rw [mem_stellarSubdivision_iff_of_notMem h2, mem_simplex] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      · rintro ⟨h1, h2⟩
        have h3 : v ∉ ρ := fun h' => hvσ (h2.subset h')
        rw [mem_stellarSubdivision_iff_of_notMem h3, mem_simplex]
        exact ⟨⟨⟨h1, h2.subset⟩, h2.not_subset⟩, h3⟩
    refine .of_link_deletion (v := v) ?_ hvS ?_ ?_
    · obtain ⟨d, hd⟩ := (isVertexDecomposable_simplex σ).exists_isPure
      exact ⟨d, hd.stellarSubdivision hv⟩
    · rw [e1]; exact isVertexDecomposable_simplexBoundary σ
    · rw [e2]; exact isVertexDecomposable_simplexBoundary σ
  | step L u hpure hu hlink hdel ih1 ih2 =>
    have huA : u ∉ A := Finset.disjoint_singleton_left.1 (h _ hu)
    have huK := singleton_mem_simplexJoin h hu
    have huv : u ≠ v := fun h' => hv (h' ▸ huK)
    have hvσ := notMem_of_singleton_notMem hv hσ
    have eL := link_simplexJoin h hu
    have eD := deletion_simplexJoin (L := L) huA
    have hvL : ({v} : Finset ι) ∉ simplexJoin A (link L {u}) := fun h' =>
      hv (mem_link.1 (eL ▸ h')).1
    have hvD : ({v} : Finset ι) ∉ simplexJoin A (deletion L {u}) := fun h' =>
      hv (mem_deletion.1 (eD ▸ h')).1
    have hVL := isVertexDecomposable_simplexJoin hlink (disjoint_link h)
    have hVD := isVertexDecomposable_simplexJoin hdel (disjoint_deletion h)
    have hσne := nonempty_of_mem hσ
    have hpureK := exists_isPure_simplexJoin h hpure
    have hpureS : ∃ d, (stellarSubdivision (simplexJoin A L) σ v).IsPure d := by
      obtain ⟨d, hd⟩ := hpureK
      exact ⟨d, hd.stellarSubdivision hv⟩
    by_cases huσ : u ∈ σ
    · by_cases hu1 : σ = {u}
      · -- the subdivision at a vertex
        subst hu1
        have hvS := singleton_mem_stellarSubdivision_iff (v := v).2 hσ
        have e1 : link (stellarSubdivision (simplexJoin A L) {u} v) {v} =
            link (simplexJoin A L) {u} := by
          refine ext_augMem fun ρ => ?_
          rw [augMem_link hvS, augMem_link huK, Finset.disjoint_singleton_right,
            Finset.disjoint_singleton_right, union_comm ρ {v}, Finset.singleton_union]
          constructor
          · rintro ⟨h1, h2⟩
            rw [insert_mem_stellarSubdivision_iff h1, Finset.singleton_subset_iff] at h2
            exact h2
          · rintro ⟨h1, h2⟩
            have h3 : v ∉ ρ := fun h' => notMem_of_singleton_notMem hv h2 (mem_union_left _ h')
            rw [insert_mem_stellarSubdivision_iff h3, Finset.singleton_subset_iff]
            exact ⟨h3, h1, h2⟩
        refine .of_link_deletion (v := v) hpureS hvS ?_ ?_
        · rw [e1, eL]; exact hVL
        · have e2 : deletion (stellarSubdivision (simplexJoin A L) {u} v) {v} =
              deletion (simplexJoin A L) {u} := by
            refine SetLike.ext fun ρ => ?_
            rw [mem_deletion, mem_deletion, Finset.singleton_subset_iff]
            constructor
            · rintro ⟨h1, h2⟩
              exact (mem_stellarSubdivision_iff_of_notMem h2).1 h1
            · intro h1
              have h3 := notMem_of_singleton_notMem hv h1.1
              exact ⟨(mem_stellarSubdivision_iff_of_notMem h3).2 h1, h3⟩
          rw [e2, eD]; exact hVD
      have hτne : (σ.erase u).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h'
        exact hu1 (by rw [← insert_erase huσ, h']; rfl)
      by_cases hcone : deletion L {u} = link L {u}
      · -- `L` is a cone with apex `u`
        have hL' : simplexJoin A L = simplexJoin (insert u A) (link L {u}) := by
          have hdis : ∀ τ ∈ link L {u}, Disjoint τ (insert u A) := fun τ hτ => by
            obtain ⟨h1, h2, -⟩ := mem_link.1 hτ
            exact disjoint_insert_right.2 ⟨Finset.disjoint_singleton_right.1 h2, h τ h1⟩
          refine ext_augMem fun ρ => ?_
          rw [augMem_simplexJoin, augMem_simplexJoin]
          have e : ρ \ insert u A = (ρ \ A).erase u := by
            ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
          rw [e]
          constructor
          · intro h1
            rw [← hcone, augMem_deletion]
            exact ⟨h1.mono (erase_subset _ _), notMem_erase _ _⟩
          · intro h1
            have h2 := ((augMem_link hu).1 h1).2
            refine AugMem.mono (.inr h2) fun x hx => ?_
            by_cases hxu : x = u
            · exact mem_union_right _ (Finset.mem_singleton.2 hxu)
            · exact mem_union_left _ (mem_erase.2 ⟨hxu, hx⟩)
        rw [hL'] at hσ hv ⊢
        refine ih1 (fun τ hτ => ?_) (Finset.insert_subset huσ hAσ) hσ hv
        obtain ⟨h1, h2, -⟩ := mem_link.1 hτ
        exact disjoint_insert_right.2 ⟨Finset.disjoint_singleton_right.1 h2, h τ h1⟩
      · -- the decomposition at `u` and then at `v`
        have huS : ({u} : Finset ι) ∈ stellarSubdivision (simplexJoin A L) σ v := by
          rw [mem_stellarSubdivision_iff_of_notMem (by simpa using huv.symm)]
          refine ⟨huK, fun h' => hu1 (h'.antisymm (Finset.singleton_subset_iff.2 huσ))⟩
        have hτ : σ.erase u ∈ simplexJoin A (link L {u}) := by
          rw [← eL, mem_link]
          refine ⟨mem_of_subset hσ (erase_subset _ _) hτne,
            Finset.disjoint_singleton_right.2 (notMem_erase _ _), ?_⟩
          rwa [union_comm, Finset.singleton_union, insert_erase huσ]
        refine .of_link_deletion (v := u) hpureS huS ?_ ?_
        · rw [link_stellarSubdivision_of_notMem (by simpa using huv.symm), eL,
            sdiff_singleton_eq_erase]
          refine ih1 (disjoint_link h) (fun x hx => mem_erase.2 ⟨fun h' => huA (h' ▸ hx), hAσ hx⟩)
            hτ hvL
        -- the deletion of `u`
        have hvS := singleton_mem_stellarSubdivision_iff (v := v).2 hσ
        have hvE : ({v} : Finset ι) ∈
            deletion (stellarSubdivision (simplexJoin A L) σ v) {u} :=
          mem_deletion.2 ⟨hvS, fun h' => huv (by simpa using h')⟩
        have hsplit : ∀ ρ : Finset ι, u ∉ ρ →
            (ρ ∪ σ ∈ simplexJoin A L ↔ ρ ∪ σ.erase u ∈ link (simplexJoin A L) {u}) := by
          intro ρ hρ
          have e : ρ ∪ σ.erase u ∪ {u} = ρ ∪ σ := by
            rw [union_assoc, union_comm (σ.erase u), Finset.singleton_union, insert_erase huσ]
          rw [mem_link, e]
          constructor
          · intro h1
            refine ⟨mem_of_subset h1 (union_subset_union Finset.Subset.rfl (erase_subset _ _))
              (hτne.mono subset_union_right), ?_, h1⟩
            exact Finset.disjoint_singleton_right.2 fun h' =>
              (mem_union.1 h').elim hρ (notMem_erase _ _)
          · exact fun h1 => h1.2.2
        have hτl : σ.erase u ∈ link (simplexJoin A L) {u} := eL ▸ hτ
        have hdis : ∀ α ∈ link (link (simplexJoin A L) {u}) (σ.erase u),
            Disjoint α (σ.erase u) := fun α hα => (mem_link.1 hα).2.1
        have e1 : link (deletion (stellarSubdivision (simplexJoin A L) σ v) {u}) {v} =
            simplexJoin (σ.erase u) (link (link (simplexJoin A L) {u}) (σ.erase u)) := by
          refine ext_augMem fun ρ => ?_
          rw [augMem_link hvE, augMem_simplexJoin, augMem_link hτl, sdiff_union_self_eq_union,
            mem_deletion, Finset.singleton_subset_iff, Finset.disjoint_singleton_right,
            union_comm ρ {v}, Finset.singleton_union, mem_insert, not_or]
          constructor
          · rintro ⟨h1, h2, -, h3⟩
            rw [insert_mem_stellarSubdivision_iff h1] at h2
            exact ⟨sdiff_disjoint, (hsplit ρ h3).1 h2.2⟩
          · rintro ⟨-, h2⟩
            have h3 : u ∉ ρ := fun h' => Finset.disjoint_singleton_right.1 (mem_link.1 h2).2.1
              (mem_union_left _ h')
            have h4 := (hsplit ρ h3).2 h2
            have h5 : v ∉ ρ := fun h' => notMem_of_singleton_notMem hv h4 (mem_union_left _ h')
            rw [insert_mem_stellarSubdivision_iff h5]
            exact ⟨h5, ⟨fun h' => h3 (h' huσ), h4⟩, huv, h3⟩
        have e2 : deletion (deletion (stellarSubdivision (simplexJoin A L) σ v) {u}) {v} =
            simplexJoin A (deletion L {u}) := by
          rw [← eD]
          refine SetLike.ext fun ρ => ?_
          rw [mem_deletion, mem_deletion, mem_deletion, Finset.singleton_subset_iff,
            Finset.singleton_subset_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨((mem_stellarSubdivision_iff_of_notMem h3).1 h1).1, h2⟩
          · rintro ⟨h1, h2⟩
            have h3 := notMem_of_singleton_notMem hv h1
            exact ⟨⟨(mem_stellarSubdivision_iff_of_notMem h3).2 ⟨h1, fun h' => h2 (h' huσ)⟩,
              h2⟩, h3⟩
        refine .of_link_deletion (v := v) ?_ hvE ?_ ?_
        · -- purity
          obtain ⟨d, hd⟩ := hpure
          obtain ⟨e, he⟩ := hdel.exists_isPure
          have hD := isPure_deletion_of_ne hd he hcone
          have hLne : L ≠ ⊥ := by rintro rfl; exact hu.elim
          have hDne : deletion L {u} ≠ ⊥ := fun h' => hcone (h'.trans (eq_bot_iff.2
            (h' ▸ link_le_deletion_of_nonempty (Finset.singleton_nonempty u))).symm)
          have p1 := isPure_simplexJoin h hd hLne
          have p2 := isPure_simplexJoin (disjoint_deletion h) hD hDne
          refine ⟨A.card + d, isPure_iff.2 fun ρ hρ => ?_⟩
          by_cases hvρ : v ∈ ρ
          · obtain ⟨h1, h2⟩ := mem_deletion.1 hρ
            rw [Finset.singleton_subset_iff] at h2
            rw [mem_stellarSubdivision_iff] at h1
            obtain ⟨-, -, h3⟩ := h1.resolve_left fun h' => h'.1 hvρ
            obtain ⟨G, hG, hsub, hc⟩ := isPure_iff.1 p1 _ h3
            have huG : u ∈ G := hsub (mem_union_right _ huσ)
            have hvG := notMem_of_singleton_notMem hv hG
            have hvG' : v ∉ G.erase u := fun h' => hvG (mem_of_mem_erase h')
            refine ⟨insert v (G.erase u), mem_deletion.2 ⟨?_, ?_⟩, ?_, ?_⟩
            · rw [insert_mem_stellarSubdivision_iff hvG']
              refine ⟨fun h' => notMem_erase u G (h' huσ), ?_⟩
              refine mem_of_subset hG (union_subset (erase_subset _ _) ?_)
                (hσne.mono subset_union_right)
              exact subset_union_right.trans hsub
            · rw [Finset.singleton_subset_iff, mem_insert, not_or]
              exact ⟨huv, notMem_erase _ _⟩
            · refine subset_insert_iff.2 fun x hx => mem_erase.2 ⟨fun h' => ?_, ?_⟩
              · exact h2 (h' ▸ mem_of_mem_erase hx)
              · exact hsub (mem_union_left _ hx)
            · rw [card_insert_of_notMem hvG', card_erase_of_mem huG, hc, Nat.add_sub_cancel]
          · have h1 : ρ ∈ simplexJoin A (deletion L {u}) := by
              rw [← e2]
              exact mem_deletion.2 ⟨hρ, fun h' => hvρ (Finset.singleton_subset_iff.1 h')⟩
            obtain ⟨F, hF, hsub, hc⟩ := isPure_iff.1 p2 ρ h1
            rw [← e2] at hF
            exact ⟨F, (mem_deletion.1 hF).1, hsub, hc⟩
        · rw [e1]
          refine isVertexDecomposable_simplexJoin (isVertexDecomposable_link ?_ hτne) hdis
          rw [eL]; exact hVL
        · rw [e2]; exact hVD
    · -- the vertex `u` does not belong to `σ`
      have huS : ({u} : Finset ι) ∈ stellarSubdivision (simplexJoin A L) σ v := by
        rw [mem_stellarSubdivision_iff_of_notMem (by simpa using huv.symm)]
        refine ⟨huK, fun h' => ?_⟩
        obtain ⟨x, hx⟩ := hσne
        exact huσ (Finset.mem_singleton.1 (h' hx) ▸ hx)
      refine .of_link_deletion (v := u) hpureS huS ?_ ?_
      · rw [link_stellarSubdivision_of_notMem (by simpa using huv.symm), eL,
          sdiff_singleton_eq_erase, erase_eq_of_notMem huσ]
        by_cases hσL : σ ∈ simplexJoin A (link L {u})
        · exact ih1 (disjoint_link h) hAσ hσL hvL
        · rw [stellarSubdivision_eq_self_of_notMem hvL hσne hσL]; exact hVL
      · rw [deletion_stellarSubdivision_of_notMem huσ huv, eD]
        by_cases hσL : σ ∈ simplexJoin A (deletion L {u})
        · exact ih2 (disjoint_deletion h) hAσ hσL hvD
        · rw [stellarSubdivision_eq_self_of_notMem hvD hσne hσL]; exact hVD

/-- **Stellar subdivisions of vertex-decomposable complexes are vertex-decomposable.** -/
theorem isVertexDecomposable_stellarSubdivision (hK : IsVertexDecomposable K) (hσ : σ.Nonempty)
    (hv : ({v} : Finset ι) ∉ K) : IsVertexDecomposable (stellarSubdivision K σ v) := by
  by_cases hσK : σ ∈ K
  · have h : ∀ τ ∈ K, Disjoint τ (∅ : Finset ι) := fun τ _ => disjoint_empty_right τ
    have e : simplexJoin ∅ K = K := by
      refine ext_augMem fun ρ => ?_
      rw [augMem_simplexJoin, sdiff_empty]
    have := isVertexDecomposable_stellarSubdivision_simplexJoin (A := ∅) (σ := σ) (v := v) hK h
      (empty_subset _) (by rwa [e]) (by rwa [e])
    rwa [e] at this
  · rwa [stellarSubdivision_eq_self_of_notMem hv hσ hσK]

end TopComb.StellarMoves
