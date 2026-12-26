module

public import TopComb.StellarMoves.LinkFormulas
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex

/-!
# Bistellar moves and faces whose links are spheres

A stellar subdivision of a finite complex `M` at a face `A` is a composition of bistellar moves if
the link of `A` is a combinatorial sphere. For the proof the link is written as a join `L ⋆ S`,
where `L` is a combinatorial sphere and `S` is two-sided shellable (for example, a join of
boundaries of simplices). The proof is an induction on the dimension of `L` and on the number of
stellar moves that relate `L` to the boundary of a simplex.

* `TopComb.StellarMoves.SphereJoinHypothesis`: the statement for spheres of dimension less than `n`.
* `TopComb.StellarMoves.SphereJoinHypothesis.of_stellarSubdivision`,
  `TopComb.StellarMoves.SphereJoinHypothesis.of_stellarSubdivision_eq`: the two directions of the
  induction on the number of stellar moves.
* `TopComb.StellarMoves.bistellarEquivalent_stellarSubdivision_of_link`: the statement for faces
  whose links have no faces or are combinatorial spheres.
* `TopComb.StellarMoves.bistellarEquivalentRel_stellarSubdivision_of_link`: the same with moves that
  keep the vertices from a set `W`, if `A` is not a vertex from this set.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2 (1999),
  299–320, arXiv:math/9911256, Section 5.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

variable {ι : Type*} [DecidableEq ι] {M K L L' R S : PreAbstractSimplicialComplex ι}
  {A C D P σ τ : Finset ι} {a d : ι} {n : ℕ} {W : Set ι}

/-! ### The induction hypothesis -/

theorem union_ne_singleton (hA : A.Nonempty) (hC : C.Nonempty) (h : Disjoint A C) (w : ι) :
    A ∪ C ≠ {w} := by
  intro e
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hC
  have h1 := Finset.mem_singleton.1 (e.le (mem_union_left C hx))
  have h2 := Finset.mem_singleton.1 (e.le (mem_union_right A hy))
  exact disjoint_left.1 h hx (h1.trans h2.symm ▸ hy)

/-- Vertices are kept by subdivisions at other faces. -/
theorem singleton_mem_stellarSubdivision_of_ne {w : ι} (hw : ({w} : Finset ι) ∈ M)
    (ha : ({a} : Finset ι) ∉ M) (hA : A.Nonempty) (hAw : A ≠ {w}) :
    ({w} : Finset ι) ∈ stellarSubdivision M A a := by
  refine (mem_stellarSubdivision_iff_of_notMem fun h => ?_).2 ⟨hw, fun h => ?_⟩
  · rw [Finset.mem_singleton] at h
    exact ha (h ▸ hw)
  · exact hAw ((Finset.Nonempty.subset_singleton_iff hA).1 h)

theorem insert_ne_singleton_of_notMem {w : ι} (hw : ({w} : Finset ι) ∈ M)
    (ha : ({a} : Finset ι) ∉ M) : insert a C ≠ {w} := fun h =>
  ha (Finset.mem_singleton.1 (h.le (mem_insert_self a C)) ▸ hw)

/-- Every stellar subdivision at a face with link `K` is a composition of bistellar moves that keep
the vertices from `W`. -/
def IsLinkOfBistellar (W : Set ι) (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ (M : PreAbstractSimplicialComplex ι) (A : Finset ι) (a : ι), M.faces.Finite → A ∈ M →
    ({a} : Finset ι) ∉ M → (∀ w ∈ W, ({w} : Finset ι) ∈ M ∧ A ≠ {w}) → link M A = K →
      BistellarEquivalentRel W M (stellarSubdivision M A a)

/-- The induction hypothesis: the statement holds for joins `L ⋆ S`, where `S` is two-sided
shellable and `L` has no faces or is a sphere of dimension less than `n`. -/
def SphereJoinHypothesis (W : Set ι) (n : ℕ) : Prop :=
  ∀ L S : PreAbstractSimplicialComplex ι, (L = ⊥ ∨ ∃ k < n, IsCombinatorialSphere L k) →
    IsTwoSidedShellable S → VertexDisjoint L S → IsLinkOfBistellar W (disjJoin L S)

/-- The link of a face of a sphere has no faces or is a sphere of smaller dimension. -/
theorem link_eq_bot_or_isCombinatorialSphere (hL : IsCombinatorialSphere L n) (hC : C ∈ L) :
    link L C = ⊥ ∨ ∃ k < n, IsCombinatorialSphere (link L C) k := by
  have hpos : 0 < C.card := card_pos.2 (nonempty_of_mem hC)
  by_cases hcard : C.card ≤ n
  · exact .inr ⟨n - C.card, by omega, hL.isCombinatorialSphere_link hC hcard⟩
  · refine .inl (eq_bot_iff.2 fun σ hσ => ?_)
    obtain ⟨h1, h2, h3⟩ := mem_link.1 (show σ ∈ link L C from hσ)
    have h4 := dimension_le_iff.1 hL.dimension_eq.le _ h3
    have h5 : (σ ∪ C).card - 1 ≤ n := by exact_mod_cast h4
    rw [card_union_of_disjoint h2] at h5
    have : 0 < σ.card := card_pos.2 (nonempty_of_mem h1)
    omega

omit [DecidableEq ι] in
theorem VertexDisjoint.mono_left (h : VertexDisjoint L S) (hL : L' ≤ L) : VertexDisjoint L' S :=
  fun σ hσ τ hτ => h σ (hL hσ) τ hτ

theorem link_le_self : link L C ≤ L := fun _ hσ => (mem_link.1 hσ).1

/-- Join with the boundary of a simplex, in the second factor. -/
theorem SphereJoinHypothesis.join_simplexBoundary (h : SphereJoinHypothesis W n)
    (hL : L = ⊥ ∨ ∃ k < n, IsCombinatorialSphere L k) (hS : IsTwoSidedShellable S)
    (hLS : VertexDisjoint L S) (hD : D.Nonempty) (hLD : ∀ σ ∈ L, Disjoint σ D)
    (hSD : ∀ σ ∈ S, Disjoint σ D) :
    IsLinkOfBistellar W (disjJoin (simplexBoundary D) (disjJoin L S)) := by
  have e : disjJoin (simplexBoundary D) (disjJoin L S) =
      disjJoin L (disjJoin (simplexBoundary D) S) := by
    rw [← disjJoin_assoc, disjJoin_comm (simplexBoundary D) L, disjJoin_assoc]
  rw [e]
  refine h _ _ hL (hS.disjJoin_simplexBoundary hD hSD) fun σ hσ τ hτ => ?_
  obtain ⟨α, β, hα, hβ, rfl⟩ := augMem_disjJoin.1 (.inr hτ)
  rw [augMem_simplexBoundary hD] at hα
  exact disjoint_union_right.2 ⟨disjoint_of_subset_right hα.1 (hLD σ hσ),
    hLS.disjoint_of_augMem (.inr hσ) hβ⟩

theorem disjoint_of_mem_disjJoin (hD : ∀ σ ∈ L, Disjoint σ D) (hD' : ∀ σ ∈ S, Disjoint σ D) :
    ∀ σ ∈ disjJoin L S, Disjoint σ D := by
  intro σ hσ
  obtain ⟨α, β, hα, hβ, rfl⟩ := augMem_disjJoin.1 (.inr hσ)
  refine disjoint_union_left.2 ⟨?_, ?_⟩
  · rcases hα with rfl | hα
    exacts [disjoint_empty_left _, hD _ hα]
  · rcases hβ with rfl | hβ
    exacts [disjoint_empty_left _, hD' _ hβ]

/-- Join with the boundaries of two simplices. -/
theorem SphereJoinHypothesis.join_join (h : SphereJoinHypothesis W n)
    (hL : L = ⊥ ∨ ∃ k < n, IsCombinatorialSphere L k) (hS : IsTwoSidedShellable S)
    (hLS : VertexDisjoint L S) (hD : D.Nonempty) (hP : P.Nonempty) (hDP : Disjoint P D)
    (hLD : ∀ σ ∈ L, Disjoint σ D) (hSD : ∀ σ ∈ S, Disjoint σ D) (hLP : ∀ σ ∈ L, Disjoint σ P)
    (hSP : ∀ σ ∈ S, Disjoint σ P) :
    IsLinkOfBistellar W
      (disjJoin (simplexBoundary D) (disjJoin (simplexBoundary P) (disjJoin L S))) := by
  have e : disjJoin (simplexBoundary P) (disjJoin L S) =
      disjJoin L (disjJoin (simplexBoundary P) S) := by
    rw [← disjJoin_assoc, disjJoin_comm (simplexBoundary P) L, disjJoin_assoc]
  have hPb : ∀ σ ∈ simplexBoundary P, σ ⊆ P := fun σ hσ => (mem_simplexBoundary.1 hσ).2.subset
  rw [e]
  refine h.join_simplexBoundary hL (hS.disjJoin_simplexBoundary hP hSP) ?_ hD hLD ?_
  · intro σ hσ τ hτ
    exact (disjoint_of_mem_disjJoin (D := σ)
      (fun ρ hρ => disjoint_of_subset_left (hPb ρ hρ) (hLP σ hσ).symm)
      (fun ρ hρ => (hLS σ hσ ρ hρ).symm) τ hτ).symm
  · exact disjoint_of_mem_disjJoin (fun ρ hρ => disjoint_of_subset_left (hPb ρ hρ) hDP) hSD

/-! ### Subdivision of the first factor of a link -/

/-- **Subdivision of the link.** The statement for `M` follows from the statement for the
subdivision of `M` at `A ∪ C`, where `C` is a face of `L` and the link of `A` is `L ⋆ S`. -/
theorem SphereJoinHypothesis.of_stellarSubdivision (ih : SphereJoinHypothesis W n)
    (hL : IsCombinatorialSphere L n) (hS : IsTwoSidedShellable S) (hLS : VertexDisjoint L S)
    (hfin : M.faces.Finite) (hA : A ∈ M) (ha : ({a} : Finset ι) ∉ M)
    (hW : ∀ w ∈ W, ({w} : Finset ι) ∈ M ∧ A ≠ {w}) (hl : link M A = disjJoin L S)
    (hC : C ∈ L) (hd : ({d} : Finset ι) ∉ M) (had : a ≠ d)
    (h : BistellarEquivalentRel W (stellarSubdivision M (A ∪ C) d)
      (stellarSubdivision (stellarSubdivision M (A ∪ C) d) A a)) :
    BistellarEquivalentRel W M (stellarSubdivision M A a) := by
  have hCl : C ∈ link M A := by rw [hl, mem_disjJoin_iff]; exact .inl hC
  obtain ⟨-, hCA, hCM⟩ := mem_link.1 hCl
  rw [union_comm] at hCM
  have hAne := nonempty_of_mem hA
  have hSl : ∀ σ ∈ S, Disjoint σ A := fun σ hσ => by
    have : σ ∈ link M A := by rw [hl, mem_disjJoin_iff]; exact .inr (.inl hσ)
    exact (mem_link.1 this).2.1
  have hLl : ∀ σ ∈ L, Disjoint σ A := fun σ hσ => by
    have : σ ∈ link M A := by rw [hl, mem_disjJoin_iff]; exact .inl hσ
    exact (mem_link.1 this).2.1
  have hlC := link_eq_bot_or_isCombinatorialSphere hL hC
  have hdisj : VertexDisjoint (link L C) S := hLS.mono_left link_le_self
  -- the link of `A ∪ C`
  have e1 : link M (A ∪ C) = disjJoin (link L C) S := by
    rw [← link_disjJoin_left hLS hC, ← hl]
    refine ext_augMem fun σ => ?_
    rw [augMem_link hCM, augMem_link hCl, mem_link_nonempty]
    rw [disjoint_union_right, union_assoc, union_comm C A, disjoint_union_left]
    have := nonempty_of_mem hC
    have h2 : (σ ∪ C).Nonempty := this.mono subset_union_right
    tauto
  have s1 : BistellarEquivalentRel W M (stellarSubdivision M (A ∪ C) d) :=
    ih _ _ hlC hS hdisj M _ _ hfin hCM hd (fun w hw =>
      ⟨(hW w hw).1, union_ne_singleton hAne (nonempty_of_mem hC) hCA.symm w⟩) e1
  -- the link of `a ⋆ C` after the subdivision at `A`
  have hfin' : (stellarSubdivision M A a).faces.Finite := finite_faces_stellarSubdivision hfin
  have haAC := notMem_of_singleton_notMem ha hCM
  rw [mem_union, not_or] at haAC
  have e2 := link_stellarSubdivision_insert_eq ha hAne hCA hCM
  rw [e1] at e2
  have hmem : insert a C ∈ stellarSubdivision M A a := by
    rw [insert_mem_stellarSubdivision_iff haAC.2, union_comm]
    refine ⟨fun h => ?_, hCM⟩
    obtain ⟨x, hx⟩ := hAne
    exact disjoint_left.1 hCA (h hx) hx
  have hd' : ({d} : Finset ι) ∉ stellarSubdivision M A a := fun h' =>
    (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h').elim had.symm hd
  have s2 : BistellarEquivalentRel W (stellarSubdivision M A a)
      (stellarSubdivision (stellarSubdivision M A a) (insert a C) d) :=
    ih.join_simplexBoundary hlC hS hdisj hAne (fun σ hσ => hLl σ (link_le_self hσ))
      hSl _ _ _ hfin' hmem hd' (fun w hw =>
        ⟨singleton_mem_stellarSubdivision_of_ne (hW w hw).1 ha hAne (hW w hw).2,
          insert_ne_singleton_of_notMem (hW w hw).1 ha⟩) e2
  rw [stellarSubdivision_stellarSubdivision_union ha hd had hCA hCM] at h
  exact (s1.trans h).trans s2.symm

/-- **Inverse subdivision of the link.** If the link of `A` is the subdivision of `L ⋆ S` at a face
`C` of `L`, where `C` is not a face of `M`, then the statement for `M` follows from the statement
for faces with link `L ⋆ S`. -/
theorem SphereJoinHypothesis.of_stellarSubdivision_eq [Infinite ι] (ih : SphereJoinHypothesis W n)
    (hL : IsCombinatorialSphere L n) (hS : IsTwoSidedShellable S) (hLS : VertexDisjoint L S)
    (hfin : M.faces.Finite) (hA : A ∈ M) (ha : ({a} : Finset ι) ∉ M)
    (hW : ∀ w ∈ W, ({w} : Finset ι) ∈ M ∧ A ≠ {w}) (hC : C ∈ L) (hCM : C ∉ M)
    (hdL : ({d} : Finset ι) ∉ L) (hdS : ({d} : Finset ι) ∉ S)
    (haC : a ∉ C) (hl : link M A = stellarSubdivision (disjJoin L S) C d)
    (h : IsLinkOfBistellar W (disjJoin L S)) :
    BistellarEquivalentRel W M (stellarSubdivision M A a) := by
  have hAne := nonempty_of_mem hA
  have hCne := nonempty_of_mem hC
  have hdj : ({d} : Finset ι) ∉ disjJoin L S := by
    rw [mem_iff_augMem, augMem_disjJoin]
    rintro ⟨-, α, β, hα, hβ, he⟩
    rcases Finset.mem_union.1 (he.ge (Finset.mem_singleton_self d)) with h' | h'
    exacts [notMem_of_augMem hdL hα h', notMem_of_augMem hdS hβ h']
  have hCj : C ∈ disjJoin L S := mem_disjJoin_iff.2 (.inl hC)
  have hdC := notMem_of_singleton_notMem hdL hC
  have hdl : ({d} : Finset ι) ∈ link M A := by
    rw [hl, singleton_mem_stellarSubdivision_iff]; exact hCj
  obtain ⟨-, hdA, hP⟩ := mem_link.1 hdl
  rw [Finset.singleton_union] at hP
  rw [disjoint_singleton_left] at hdA
  set P := insert d A with hPdef
  set R := disjJoin (link L C) S with hR
  have hlC := link_eq_bot_or_isCombinatorialSphere hL hC
  have hdisj : VertexDisjoint (link L C) S := hLS.mono_left link_le_self
  have hlinkC : ∀ σ ∈ link L C, Disjoint σ C := fun σ hσ => (mem_link.1 hσ).2.1
  have hSC : ∀ σ ∈ S, Disjoint σ C := fun σ hσ => (hLS C hC σ hσ).symm
  have hRC : ∀ σ ∈ R, Disjoint σ C := disjoint_of_mem_disjJoin hlinkC hSC
  -- the link of `d ⋆ A`
  have e1 : link M P = disjJoin (simplexBoundary C) R := by
    have h1 := link_stellarSubdivision_insert_eq (C := ∅) hdj hCne (disjoint_empty_left _)
      (by rwa [union_empty])
    rw [union_empty, insert_empty_eq, link_disjJoin_left hLS hC, ← hl] at h1
    rw [← h1]
    refine ext_augMem fun σ => ?_
    rw [augMem_link hP, augMem_link hdl, mem_link_nonempty, hPdef, disjoint_insert_right,
      disjoint_singleton_right, disjoint_union_left, disjoint_singleton_left, union_assoc,
      Finset.singleton_union]
    have h2 : (σ ∪ {d}).Nonempty := (Finset.singleton_nonempty d).mono subset_union_right
    tauto
  have hex : IsExchangeable M P C R := ⟨hP, hCne, hCM, e1, hRC⟩
  set M₁ := stellarExchange M P C R with hM₁
  have hPne : P.Nonempty := insert_nonempty _ _
  have hRP : ∀ σ ∈ R, Disjoint σ P := fun σ hσ => hex.disjoint_left_of_mem hσ
  have hlP : ∀ σ ∈ link L C, Disjoint σ P := fun σ hσ => hRP σ (mem_disjJoin_iff.2 (.inl hσ))
  have hSP : ∀ σ ∈ S, Disjoint σ P := fun σ hσ => hRP σ (mem_disjJoin_iff.2 (.inr (.inl hσ)))
  have hPC := hex.disjoint_faces
  have hlA : ∀ σ ∈ link L C, Disjoint σ A := fun σ hσ => (disjoint_insert_right.1 (hlP σ hσ)).2
  have hSA : ∀ σ ∈ S, Disjoint σ A := fun σ hσ => (disjoint_insert_right.1 (hSP σ hσ)).2
  have hAC : Disjoint A C := (disjoint_insert_left.1 hPC).2
  -- a vertex that does not occur
  obtain ⟨x, hxa, hx⟩ := exists_fresh_vertex hfin (insert a C)
  rw [Finset.mem_insert, not_or] at hxa
  obtain ⟨hxa, hxC⟩ := hxa
  have haA := notMem_of_singleton_notMem ha hA
  have hxA := notMem_of_singleton_notMem hx hA
  have had : a ≠ d := fun h' =>
    notMem_of_singleton_notMem ha hP (h' ▸ mem_insert_self _ _)
  have hvert : ∀ y, ({y} : Finset ι) ∉ M → y ∉ C → ({y} : Finset ι) ∉ M₁ := by
    intro y hy hyC h'
    rw [hM₁, hex.mem_stellarExchange_iff] at h'
    rcases h'.2 with h2 | ⟨-, h2⟩
    · exact hy h2
    · have hyP : y ∉ P := notMem_of_singleton_notMem hy hP
      rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hyP),
        sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hyC)] at h2
      have h3 : ({y} : Finset ι) ∈ link M P := by
        rw [e1, mem_disjJoin_iff]
        exact .inr (.inl (h2.resolve_left (by simp)))
      exact hy (mem_link.1 h3).1
  have haM₁ := hvert a ha haC
  have hxM₁ := hvert x hx hxC
  have hfin₁ : M₁.faces.Finite := by
    refine (hfin.toFinset.biUnion id ∪ (P ∪ C)).powerset.finite_toSet.subset fun τ hτ => ?_
    have hτ' : τ ∈ M₁ := hτ
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro y hy
    by_contra hy'
    simp only [mem_union, mem_biUnion, not_or] at hy'
    refine hvert y (fun h' => hy'.1 ⟨{y}, hfin.mem_toFinset.2 h', by simp⟩) hy'.2.2 ?_
    exact mem_of_subset hτ' (Finset.singleton_subset_iff.2 hy) (by simp)
  have hAM₁ : A ∈ M₁ := by
    rw [hM₁, hex.mem_stellarExchange_iff]
    exact ⟨fun h' => hdA (h' (mem_insert_self _ _)), .inl hA⟩
  have hCM₁ : C ∈ M₁ := hex.mem_exchange
  have hAsubC : ¬ A ⊆ C := fun h' => by
    obtain ⟨y, hy⟩ := hAne
    exact disjoint_left.1 hAC hy (h' hy)
  -- the vertices from `W`
  have hPw : ∀ w, P ≠ {w} := fun w => by
    rw [hPdef, ← Finset.singleton_union]
    exact union_ne_singleton (Finset.singleton_nonempty d) hAne (disjoint_singleton_left.2 hdA) w
  have hWM₁ : ∀ w ∈ W, ({w} : Finset ι) ∈ M₁ := fun w hw => by
    rw [hM₁, hex.mem_stellarExchange_iff]
    exact ⟨fun h' => hPw w ((Finset.Nonempty.subset_singleton_iff hPne).1 h'), .inl (hW w hw).1⟩
  have hCw : ∀ w ∈ W, C ≠ {w} := fun w hw h' => hCM (h' ▸ (hW w hw).1)
  -- the subdivision at `d ⋆ A` and the exchange
  have s1 : BistellarEquivalentRel W M (stellarSubdivision M P x) :=
    ih.join_simplexBoundary hlC hS hdisj hCne hlinkC hSC _ _ _ hfin hP hx
      (fun w hw => ⟨(hW w hw).1, hPw w⟩) e1
  have s2 : BistellarEquivalentRel W M₁ (stellarSubdivision M₁ C x) :=
    ih.join_simplexBoundary hlC hS hdisj hPne hlP hSP _ _ _ hfin₁ hCM₁ hxM₁
      (fun w hw => ⟨hWM₁ w hw, hCw w hw⟩) hex.link_stellarExchange
  rw [hM₁, hex.stellarSubdivision_stellarExchange hx, ← hM₁] at s2
  -- the subdivision of the exchanged complex at `A`
  have s3 : BistellarEquivalentRel W M₁ (stellarSubdivision M₁ A a) :=
    h _ _ _ hfin₁ hAM₁ haM₁ (fun w hw => ⟨hWM₁ w hw, (hW w hw).2⟩)
      (hex.link_stellarExchange_of_link hA hdA hdj hl)
  have hRad : ∀ σ ∈ R, Disjoint σ ({a, d} : Finset ι) := fun σ hσ => by
    have h1 : σ ∈ M := by
      have : σ ∈ link M P := by rw [e1, mem_disjJoin_iff]; exact .inr (.inl hσ)
      exact (mem_link.1 this).1
    rw [disjoint_insert_right, disjoint_singleton_right]
    exact ⟨notMem_of_singleton_notMem ha h1, (disjoint_insert_right.1 (hRP σ hσ)).1⟩
  have hadA : Disjoint ({a, d} : Finset ι) A := by
    rw [disjoint_insert_left, disjoint_singleton_left]; exact ⟨haA, hdA⟩
  have e4 := link_stellarSubdivision_of_link_eq haM₁ hCM₁ hAne hdA had hPC
    hex.link_stellarExchange hRP
  have s4 : BistellarEquivalentRel W (stellarSubdivision M₁ A a)
      (stellarSubdivision (stellarSubdivision M₁ A a) C x) := by
    refine ih.join_join hlC hS hdisj hAne (insert_nonempty _ _) hadA hlA hSA
      (fun σ hσ => hRad σ (mem_disjJoin_iff.2 (.inl hσ)))
      (fun σ hσ => hRad σ (mem_disjJoin_iff.2 (.inr (.inl hσ)))) _ _ _
      (finite_faces_stellarSubdivision hfin₁) ?_ ?_ (fun w hw =>
        ⟨singleton_mem_stellarSubdivision_of_ne (hWM₁ w hw) haM₁ hAne (hW w hw).2, hCw w hw⟩) e4
    · exact (mem_stellarSubdivision_iff_of_notMem haC).2 ⟨hCM₁, hAsubC⟩
    · exact fun h' => (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h').elim hxa hxM₁
  rw [stellarSubdivision_comm_of_disjoint hAC (Ne.symm hxa) haA haC hxA hxC, hM₁,
    hex.stellarSubdivision_stellarExchange hx, ← hM₁] at s4
  -- the subdivision of `M` at `A`
  have hPe : P = A ∪ {d} := by rw [hPdef, union_comm, Finset.singleton_union]
  have hP' : A ∪ {d} ∈ M := hPe ▸ hP
  have hdA' : Disjoint ({d} : Finset ι) A := disjoint_singleton_left.2 hdA
  have e5 := link_stellarSubdivision_insert_eq ha hAne hdA' hP'
  rw [← hPe, e1] at e5
  have s5 : BistellarEquivalentRel W (stellarSubdivision M A a)
      (stellarSubdivision (stellarSubdivision M A a) (insert a {d}) x) := by
    refine ih.join_join hlC hS hdisj hAne hCne hAC.symm hlA hSA hlinkC hSC _ _ _
      (finite_faces_stellarSubdivision hfin) ?_ ?_ (fun w hw =>
        ⟨singleton_mem_stellarSubdivision_of_ne (hW w hw).1 ha hAne (hW w hw).2,
          insert_ne_singleton_of_notMem (hW w hw).1 ha⟩) e5
    · rw [insert_mem_stellarSubdivision_iff (by simpa using had), union_comm]
      refine ⟨fun h' => ?_, hP'⟩
      obtain ⟨y, hy⟩ := hAne
      exact disjoint_left.1 hdA' (h' hy) hy
    · exact fun h' => (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h').elim hxa hx
  rw [← stellarSubdivision_stellarSubdivision_union ha hx (Ne.symm hxa) hdA' hP', ← hPe] at s5
  exact (((s1.trans s2.symm).trans s3).trans s4).trans s5.symm

/-! ### Induction on the number of stellar moves -/

omit [DecidableEq ι] in
theorem vertexDisjoint_iff : VertexDisjoint L S ↔
    ∀ x, ({x} : Finset ι) ∈ L → ({x} : Finset ι) ∉ S := by
  constructor
  · intro h x hL hS
    exact Finset.disjoint_left.1 (h _ hL _ hS) (Finset.mem_singleton_self x)
      (Finset.mem_singleton_self x)
  · intro h σ hσ τ hτ
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact h x (mem_of_subset hσ (Finset.singleton_subset_iff.2 hx) (by simp))
      (mem_of_subset hτ (Finset.singleton_subset_iff.2 hx') (by simp))

theorem map_swap_eq_self (hd : ({d} : Finset ι) ∉ L) (ha : ({a} : Finset ι) ∉ L) :
    L.map (Equiv.swap a d) = L := by
  conv_rhs => rw [← map_id (K := L)]
  exact map_congr fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hd (h ▸ hx))

/-- The statement for all joins of a relabeled copy of `L` with a two-sided shellable complex. -/
def IsBistellarFactor (W : Set ι) (L : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ (ρ : Equiv.Perm ι) (S : PreAbstractSimplicialComplex ι), IsTwoSidedShellable S →
    VertexDisjoint (L.map ρ) S → IsLinkOfBistellar W (disjJoin (L.map ρ) S)

theorem isBistellarFactor_simplexBoundary {V : Finset ι} (hV : V.Nonempty) :
    IsBistellarFactor W (simplexBoundary V) := by
  intro ρ S hS hLS M A a _ hA ha hW hl
  refine IsTwoSidedShellable.bistellarEquivalentRel ?_ hA ha hW
  have e : (simplexBoundary V).map ρ = simplexBoundary (V.image ρ) :=
    map_simplexBoundary V ρ.toEmbedding
  rw [hl, e]
  rw [e] at hLS
  by_cases hV1 : ∃ x, V.image ρ = {x}
  · obtain ⟨x, hx⟩ := hV1
    have : simplexBoundary (V.image ρ) = ⊥ := by
      refine eq_bot_iff.2 fun σ hσ => ?_
      rw [hx] at hσ
      obtain ⟨h1, h2⟩ := mem_simplexBoundary.1 hσ
      exact absurd (Finset.ssubset_singleton_iff.1 h2) h1.ne_empty
    rwa [this, disjJoin_bot_left]
  · refine hS.disjJoin_simplexBoundary (hV.image _) fun σ hσ => Finset.disjoint_right.2 ?_
    intro x hx hxσ
    have : ({x} : Finset ι) ∈ simplexBoundary (V.image ρ) := mem_simplexBoundary.2 ⟨by simp,
      (Finset.singleton_subset_iff.2 hx).ssubset_of_ne fun h => hV1 ⟨x, h.symm⟩⟩
    exact Finset.disjoint_left.1 (hLS _ this _ hσ) (Finset.mem_singleton_self x) hxσ

theorem link_union_eq_stellarSubdivision (hA : A ∈ M) (hd : ({d} : Finset ι) ∉ M)
    (hCA : Disjoint C A) :
    link (stellarSubdivision M (A ∪ C) d) A = stellarSubdivision (link M A) C d := by
  rw [link_stellarSubdivision_of_notMem (notMem_of_singleton_notMem hd hA), union_sdiff_left,
    sdiff_eq_self_of_disjoint hCA]

theorem IsBistellarFactor.of_stellarSubdivision [Infinite ι] (ih : SphereJoinHypothesis W n)
    (hL : IsCombinatorialSphere L n) (hC : C ∈ L) (hd : ({d} : Finset ι) ∉ L)
    (h : IsBistellarFactor W (stellarSubdivision L C d)) : IsBistellarFactor W L := by
  intro ρ S hS hLS M A a hfin hA ha hW hl
  obtain ⟨e, hea, he⟩ := exists_fresh_vertex hfin {a}
  rw [Finset.mem_singleton] at hea
  have hsub : ∀ σ, σ ∈ L.map ρ ∨ σ ∈ S → σ ∈ link M A := fun σ hσ => by
    rw [hl, mem_disjJoin_iff]; exact hσ.imp_right .inl
  have heL : ({e} : Finset ι) ∉ L.map ρ := fun h' => he (mem_link.1 (hsub _ (.inl h'))).1
  have heS : ({e} : Finset ι) ∉ S := fun h' => he (mem_link.1 (hsub _ (.inr h'))).1
  have hdL : ({ρ d} : Finset ι) ∉ L.map ρ := by
    rw [singleton_mem_map_iff]
    rintro ⟨x, hx, hxd⟩
    exact hd (ρ.injective hxd ▸ hx)
  have hCρ : C.image ρ ∈ L.map ρ := mem_map_iff.2 ⟨C, hC, rfl⟩
  have hCA : Disjoint (C.image ρ) A := (mem_link.1 (hsub _ (.inl hCρ))).2.1
  -- the relabeled subdivision
  have e1 : (stellarSubdivision L C d).map (ρ.trans (Equiv.swap e (ρ d))) =
      stellarSubdivision (L.map ρ) (C.image ρ) e := by
    have h1 : ((stellarSubdivision L C d).map ρ).map (Equiv.swap e (ρ d)) =
        (stellarSubdivision L C d).map (ρ.trans (Equiv.swap e (ρ d))) := by
      rw [PreAbstractSimplicialComplex.map_map]; rfl
    rw [← h1, map_stellarSubdivision _ ρ.injective,
      map_stellarSubdivision _ (Equiv.injective _), map_swap_eq_self hdL heL,
      Equiv.swap_apply_right]
    congr 1
    rw [Finset.image_congr (g := id), Finset.image_id]
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h' => notMem_of_singleton_notMem heL hCρ (h' ▸ hx))
      (fun h' => notMem_of_singleton_notMem hdL hCρ (h' ▸ hx))
  have hdis : VertexDisjoint (stellarSubdivision (L.map ρ) (C.image ρ) e) S := by
    rw [vertexDisjoint_iff] at hLS ⊢
    intro x hx
    rcases eq_or_singleton_mem_of_singleton_mem_stellarSubdivision hx with rfl | hx
    exacts [heS, hLS x hx]
  refine ih.of_stellarSubdivision (hL.map ρ ρ.injective) hS hLS hfin hA ha hW hl hCρ he
    (Ne.symm hea) ?_
  have hAM : A ∈ stellarSubdivision M (A ∪ C.image ρ) e := by
    rw [mem_stellarSubdivision_iff_of_notMem (notMem_of_singleton_notMem he hA)]
    refine ⟨hA, fun h' => ?_⟩
    obtain ⟨x, hx⟩ := nonempty_of_mem hCρ
    exact Finset.disjoint_left.1 hCA hx (h' (mem_union_right _ hx))
  refine h (ρ.trans (Equiv.swap e (ρ d))) S hS (e1 ▸ hdis) _ A a
    (finite_faces_stellarSubdivision hfin) hAM ?_ (fun w hw =>
      ⟨singleton_mem_stellarSubdivision_of_ne (hW w hw).1 he
        ((nonempty_of_mem hA).mono subset_union_left)
        (union_ne_singleton (nonempty_of_mem hA) (nonempty_of_mem hCρ) hCA.symm w),
        (hW w hw).2⟩) ?_
  · exact fun h' => (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h').elim
      (Ne.symm hea) ha
  · rw [link_union_eq_stellarSubdivision hA he hCA, hl, e1,
      stellarSubdivision_disjJoin_left hLS hCρ heL heS]

theorem IsBistellarFactor.of_isBistellarFactor [Infinite ι] (ih : SphereJoinHypothesis W n)
    (hL : IsCombinatorialSphere L n) (hC : C ∈ L) (hd : ({d} : Finset ι) ∉ L)
    (h : IsBistellarFactor W L) : IsBistellarFactor W (stellarSubdivision L C d) := by
  intro ρ S hS
  -- the relabeling by `ρ`
  have hL' : IsCombinatorialSphere (L.map ρ) n := hL.map ρ ρ.injective
  have hCρ : C.image ρ ∈ L.map ρ := mem_map_iff.2 ⟨C, hC, rfl⟩
  have hdL : ({ρ d} : Finset ι) ∉ L.map ρ := by
    rw [singleton_mem_map_iff]
    rintro ⟨x, hx, hxd⟩
    exact hd (ρ.injective hxd ▸ hx)
  have h' : IsBistellarFactor W (L.map ρ) := by
    intro ρ' S' hS' hd'
    have e : (L.map ρ).map ρ' = L.map (ρ.trans ρ') := by
      rw [PreAbstractSimplicialComplex.map_map]; rfl
    rw [e] at hd' ⊢
    exact h _ S' hS' hd'
  rw [map_stellarSubdivision _ ρ.injective]
  generalize L.map ρ = L at *
  generalize C.image ρ = C at *
  generalize ρ d = d at *
  clear h ρ
  intro hLS M A a hfin hA ha hW hl
  by_cases hC1 : ∃ y, C = {y}
  · obtain ⟨y, rfl⟩ := hC1
    rw [stellarSubdivision_singleton_eq_map_swap hCρ hdL] at hl hLS
    exact h' _ S hS hLS M A a hfin hA ha hW hl
  have hdC := notMem_of_singleton_notMem hdL hCρ
  have hvC : ∀ x ∈ C, ({x} : Finset ι) ∈ stellarSubdivision L C d := by
    intro x hx
    rw [mem_stellarSubdivision_iff_of_notMem (by simpa using fun h : d = x => hdC (h ▸ hx))]
    refine ⟨mem_of_subset hCρ (Finset.singleton_subset_iff.2 hx) (by simp), fun h => hC1 ⟨x, ?_⟩⟩
    exact h.antisymm (Finset.singleton_subset_iff.2 hx)
  have hvL : ∀ x, ({x} : Finset ι) ∈ L → ({x} : Finset ι) ∈ stellarSubdivision L C d := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact hvC x hxC
    rw [mem_stellarSubdivision_iff_of_notMem (by simpa using fun h : d = x => hdL (h ▸ hx))]
    refine ⟨hx, fun h => ?_⟩
    obtain ⟨y, hy⟩ := nonempty_of_mem hCρ
    exact hxC (Finset.mem_singleton.1 (h hy) ▸ hy)
  have hsub : ∀ σ, σ ∈ stellarSubdivision L C d ∨ σ ∈ S → σ ∈ link M A := fun σ hσ => by
    rw [hl, mem_disjJoin_iff]; exact hσ.imp_right .inl
  have hdst : ({d} : Finset ι) ∈ stellarSubdivision L C d :=
    singleton_mem_stellarSubdivision_iff.2 hCρ
  obtain ⟨u, hu⟩ := nonempty_of_mem hCρ
  obtain ⟨v, hva, hv⟩ := exists_fresh_vertex hfin {a}
  rw [Finset.mem_singleton] at hva
  have hvst : ({v} : Finset ι) ∉ stellarSubdivision L C d := fun h =>
    hv (mem_link.1 (hsub _ (.inl h))).1
  have hvS : ({v} : Finset ι) ∉ S := fun h => hv (mem_link.1 (hsub _ (.inr h))).1
  have hvL' : ({v} : Finset ι) ∉ L := fun h => hvst (hvL v h)
  have hvd : v ≠ d := fun h => hvst (h ▸ hdst)
  have hud : u ≠ d := fun h => hdC (h ▸ hu)
  have hdS : ({d} : Finset ι) ∉ S := vertexDisjoint_iff.1 hLS d hdst
  have huA : Disjoint ({u} : Finset ι) A := (mem_link.1 (hsub _ (.inl (hvC u hu)))).2.1
  have haC : a ∉ C := fun h => ha (mem_link.1 (hsub _ (.inl (hvC a h)))).1
  have hvC' : v ∉ C := notMem_of_singleton_notMem hvL' hCρ
  -- the vertex `u` of `C` is replaced by `v`
  refine ih.of_stellarSubdivision (hL'.stellarSubdivision hCρ hdL) hS hLS hfin hA ha hW hl
    (hvC u hu) hv (Ne.symm hva) ?_
  have hAM : A ∈ PreAbstractSimplicialComplex.stellarSubdivision M (A ∪ {u}) v := by
    rw [mem_stellarSubdivision_iff_of_notMem (notMem_of_singleton_notMem hv hA)]
    exact ⟨hA, fun h => Finset.disjoint_singleton_left.1 huA (h (by simp))⟩
  have hcond : ({d} : Finset ι) ∉ L.map (Equiv.swap u v) := by
    rw [singleton_mem_map_iff]
    rintro ⟨x, hx, hxd⟩
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hud.symm hvd.symm] at hxd
    exact hdL (hxd ▸ hx)
  have hLS' : VertexDisjoint (L.map (Equiv.swap u v)) S := by
    rw [vertexDisjoint_iff] at hLS ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := singleton_mem_map_iff.1 hx
    by_cases hyu : y = u
    · rw [hyu, Equiv.swap_apply_left]; exact hvS
    · rw [Equiv.swap_apply_of_ne_of_ne hyu (fun h : y = v => hvL' (h ▸ hy))]
      exact hLS y (hvL y hy)
  have himg : C.image (Equiv.swap u v) = insert v (C.erase u) := by
    conv_lhs => rw [← insert_erase hu]
    rw [Finset.image_insert, Equiv.swap_apply_left]
    congr 1
    conv_rhs => rw [← Finset.image_id (s := C.erase u)]
    refine Finset.image_congr fun x hx => ?_
    have hx := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
    exact Equiv.swap_apply_of_ne_of_ne hx.1 fun h => hvC' (h ▸ hx.2)
  refine ih.of_stellarSubdivision_eq (L := L.map (Equiv.swap u v)) (C := C.image (Equiv.swap u v))
    (d := d) (hL'.map _ (Equiv.injective _)) hS hLS' (finite_faces_stellarSubdivision hfin) hAM ?_
    (fun w hw => ⟨singleton_mem_stellarSubdivision_of_ne (hW w hw).1 hv
      ((nonempty_of_mem hA).mono subset_union_left) (union_ne_singleton (nonempty_of_mem hA)
        (Finset.singleton_nonempty u) huA.symm w), (hW w hw).2⟩)
    (mem_map_iff.2 ⟨C, hCρ, rfl⟩) ?_ hcond hdS ?_ ?_ (h' _ S hS hLS')
  · exact fun h => (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision h).elim
      (Ne.symm hva) ha
  · -- the face is not present after the subdivision
    rw [himg, insert_mem_stellarSubdivision_iff (fun h => hvC' (Finset.mem_of_mem_erase h))]
    rintro ⟨-, h2⟩
    have e : C.erase u ∪ (A ∪ {u}) = C ∪ A := by
      ext x
      simp only [mem_union, mem_erase, Finset.mem_singleton]
      by_cases hx : x = u
      · simp [hx, hu]
      · simp [hx]
    rw [e] at h2
    have hCA : Disjoint C A := by
      rw [Finset.disjoint_left]
      intro x hx
      exact Finset.disjoint_singleton_left.1 (mem_link.1 (hsub _ (.inl (hvC x hx)))).2.1
    have h3 : C ∈ link M A :=
      mem_link.2 ⟨mem_of_subset h2 subset_union_left ⟨u, hu⟩, hCA, h2⟩
    rw [hl] at h3
    obtain ⟨α, β, hα, hβ, he⟩ := augMem_disjJoin.1 (.inr h3)
    have hβ' : β = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h4 : ({x} : Finset ι) ∈ S := by
        rcases hβ with rfl | hβ
        · exact absurd hx (notMem_empty _)
        · exact mem_of_subset hβ (Finset.singleton_subset_iff.2 hx) (by simp)
      exact vertexDisjoint_iff.1 hLS x (hvC x (he ▸ mem_union_right _ hx)) h4
    rw [hβ', union_empty] at he
    rcases hα with hα | hα
    · exact notMem_empty u (hα ▸ he.symm ▸ hu)
    · rw [he, mem_stellarSubdivision_iff_of_notMem hdC] at hα
      exact hα.2 Finset.Subset.rfl
  · rw [himg, Finset.mem_insert, not_or]
    exact ⟨Ne.symm hva, fun h => haC (Finset.mem_of_mem_erase h)⟩
  · have hne := nonempty_of_mem hCρ
    rw [link_union_eq_stellarSubdivision hA hv huA, hl,
      stellarSubdivision_disjJoin_left hLS (hvC u hu) hvst hvS,
      stellarSubdivision_singleton_eq_map_swap (hvC u hu) hvst,
      map_stellarSubdivision _ (Equiv.injective _),
      Equiv.swap_apply_of_ne_of_ne hud.symm hvd.symm,
      stellarSubdivision_disjJoin_left hLS' (mem_map_iff.2 ⟨C, hCρ, rfl⟩) hcond hdS]

/-- The property is invariant under stellar moves of spheres. -/
theorem isBistellarFactor_iff [Infinite ι] (ih : SphereJoinHypothesis W n)
    (h : StellarEquivalent K L) (hK : IsCombinatorialSphere K n) :
    IsBistellarFactor W K ↔ IsBistellarFactor W L := by
  induction h using StellarEquivalent.induction with
  | rel K L h =>
    obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.1 h
    exact ⟨.of_isBistellarFactor ih hK hσ hv, .of_stellarSubdivision ih hK hσ hv⟩
  | refl => rfl
  | symm K L h ih' => exact (ih' (h.isCombinatorialSphere_iff.2 hK)).symm
  | trans K L N h1 _ ih1 ih2 => exact (ih1 hK).trans (ih2 (h1.isCombinatorialSphere_iff.1 hK))

/-- The statement for joins of spheres and two-sided shellable complexes, for all dimensions. -/
theorem sphereJoinHypothesis [Infinite ι] (W : Set ι) (n : ℕ) :
    SphereJoinHypothesis W n := by
  induction n with
  | zero =>
    rintro L S (rfl | ⟨k, hk, -⟩) hS - M A a _ hA ha hW hl
    · rw [disjJoin_bot_left] at hl
      exact IsTwoSidedShellable.bistellarEquivalentRel (hl ▸ hS) hA ha hW
    · exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    rintro L S (rfl | ⟨k, hk, hL⟩) hS hLS
    · exact ih ⊥ S (.inl rfl) hS hLS
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact ih L S (.inr ⟨k, hk, hL⟩) hS hLS
      · obtain ⟨V, hV, he⟩ := hL.exists_simplexBoundary_stellarEquivalent
        have h1 : IsBistellarFactor W L := (isBistellarFactor_iff ih he hL).2
          (isBistellarFactor_simplexBoundary (card_pos.1 (by omega)))
        have h2 : L.map (Equiv.refl ι) = L := map_id
        have := h1 (Equiv.refl ι) S hS
        rw [h2] at this
        exact this hLS

/-- **Subdivisions at faces whose links are spheres** are compositions of bistellar moves that keep
the vertices from `W`: `M` is a finite complex, the link of `A` has no faces or is a combinatorial
sphere, `A` is not a vertex from `W`, and `a` is not a vertex of `M`. -/
theorem bistellarEquivalentRel_stellarSubdivision_of_link [Infinite ι] (hfin : M.faces.Finite)
    (hA : A ∈ M) (ha : ({a} : Finset ι) ∉ M) (hW : ∀ w ∈ W, ({w} : Finset ι) ∈ M ∧ A ≠ {w})
    (hl : link M A = ⊥ ∨ ∃ k, IsCombinatorialSphere (link M A) k) :
    BistellarEquivalentRel W M (stellarSubdivision M A a) := by
  have hbot : VertexDisjoint (link M A) ⊥ := fun _ _ _ h => h.elim
  rcases hl with hl | ⟨k, hl⟩
  · exact sphereJoinHypothesis W 0 _ ⊥ (.inl hl) isTwoSidedShellable_bot hbot M A a hfin hA ha
      hW (disjJoin_bot_right _).symm
  · exact sphereJoinHypothesis W (k + 1) _ ⊥ (.inr ⟨k, k.lt_succ_self, hl⟩)
      isTwoSidedShellable_bot hbot M A a hfin hA ha hW (disjJoin_bot_right _).symm

/-- **Subdivisions at faces whose links are spheres** are compositions of bistellar moves: `M` is a
finite complex, the link of `A` has no faces or is a combinatorial sphere, and `a` is not a vertex
of `M`. -/
theorem bistellarEquivalent_stellarSubdivision_of_link [Infinite ι] (hfin : M.faces.Finite)
    (hA : A ∈ M) (ha : ({a} : Finset ι) ∉ M)
    (hl : link M A = ⊥ ∨ ∃ k, IsCombinatorialSphere (link M A) k) :
    BistellarEquivalent M (stellarSubdivision M A a) :=
  (bistellarEquivalentRel_stellarSubdivision_of_link (W := ∅) hfin hA ha
    (fun _ h => h.elim) hl).bistellarEquivalent

end TopComb.StellarMoves
