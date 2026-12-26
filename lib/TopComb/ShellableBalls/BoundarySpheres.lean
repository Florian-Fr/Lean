module

public import TopComb.Evasive.Decomposable
public import TopComb.StellarMoves.ManifoldMoves
import TopComb.ConstructibleComplexes.Basic
import TopComb.StellarMoves.Preservation

/-!
# Every combinatorial sphere is the boundary of a shellable ball

Let `S` be a combinatorial sphere of dimension `n`. Then there is a shellable combinatorial ball of
dimension `n + 1` whose boundary is `S`. This is a theorem of U. Pachner.

By Pachner's theorem on bistellar moves, `S` arises from the boundary of a simplex by bistellar
moves. The simplex is a shellable ball. Let `B` be a shellable ball with boundary `M`, and consider
the bistellar move of `M` that replaces `P ⋆ ∂D` by `∂P ⋆ D`.

* If `D` is not a face of `B`, the complex `B'` is the union of `B` and the simplex `P ∪ D`. This
  simplex meets `B` in the union of the facets `(P ∪ D) ∖ d` of its boundary, for `d ∈ D`. Hence it
  is the last facet of a shelling of `B'`. The boundary of `B'` is the result of the bistellar move.
* If `D` is a face of `B`, it is not in the boundary. The stellar subdivision of `B` at `D` is a
  shellable ball with the same boundary, and `D` is not one of its faces. So the first case applies.

The inverse of a bistellar move is a bistellar move. So the ball is only subdivided and enlarged,
and no facet is ever removed.

## Main results

* `TopComb.ShellableBalls.isCombinatorialBall_sup_simplex`: the union of a ball and one new simplex
  as above is a ball, and the boundary changes by the bistellar move.
* `TopComb.ShellableBalls.isShellable_sup_simplex_of_link`: this union is shellable.
* `TopComb.ShellableBalls.isCombinatorialSphere_iff_exists_shellable_ball`: **a complex is a
  combinatorial sphere if and only if it is the boundary of a shellable combinatorial ball**, for
  complexes on an infinite set of vertices.
* `TopComb.ShellableBalls.isCombinatorialSphere_iff_exists_shellable_ball_sum`: the same for an
  arbitrary set `ι` of vertices. The ball has finitely many further vertices.
* `TopComb.ShellableBalls.mem_manifoldBoundary_iff_encard`: the boundary of a ball in terms of the
  numbers of facets that contain a given ridge.

## References

* U. Pachner, *Konstruktionsmethoden und das kombinatorische Homöomorphieproblem für
  Triangulationen kompakter semilinearer Mannigfaltigkeiten*, Abh. Math. Sem. Univ. Hamburg 57
  (1987), 69–86.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872, 11.10.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.StellarMoves

namespace TopComb.ShellableBalls

variable {ι : Type*} [DecidableEq ι] {B K M N : PreAbstractSimplicialComplex ι} {D P : Finset ι}
  {n : ℕ}

/-! ### Attaching a simplex -/

/-- **A new simplex on a ball.** Let `P` be a face of the boundary of the ball `B`, and let `D` be a
nonempty set that is not a face of `B`, such that the link of `P` in the boundary is the boundary
of `D`. Then the union of `B` and the simplex `P ∪ D` is a ball, and its boundary arises from the
boundary of `B` by the bistellar move at `P` and `D`. -/
theorem isCombinatorialBall_sup_simplex [Infinite ι] (hB : IsCombinatorialBall B n)
    (hP : P ∈ B.manifoldBoundary) (hDne : D.Nonempty) (hD : D ∉ B)
    (hl : link B.manifoldBoundary P = simplexBoundary D) :
    IsCombinatorialBall (B ⊔ PreAbstractSimplicialComplex.simplex (P ∪ D)) n ∧
      (B ⊔ PreAbstractSimplicialComplex.simplex (P ∪ D)).manifoldBoundary =
        bistellarMove B.manifoldBoundary P D := by
  obtain ⟨v, hvD, hv⟩ := exists_fresh_vertex hB.finite_faces D
  have hPne := nonempty_of_mem hP
  have hvb : ({v} : Finset ι) ∉ B.manifoldBoundary := fun h => hv (manifoldBoundary_le h)
  have hvP : v ∉ P := notMem_of_singleton_notMem hvb hP
  have hPD : Disjoint P D := disjoint_of_link_eq hP (fun h => hD (manifoldBoundary_le h)) hl
  have hN := isConedManifold_coneOff hB.isCombinatorialManifold hB.finite_faces hv
  -- the bistellar move of the sphere `coneOff B v`
  have h1 : insert v P ∈ coneOff B v := by
    rw [mem_iff_augMem, augMem_coneOff hv]
    exact ⟨insert_nonempty _ _, .inr ⟨mem_insert_self _ _, by rw [erase_insert hvP]; exact .inr hP⟩⟩
  have h2 : D ∉ coneOff B v := by
    rw [mem_iff_augMem, augMem_coneOff hv]
    rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [hD (h.resolve_left hDne.ne_empty), hvD h]
  have h3 : link (coneOff B v) (insert v P) = simplexBoundary D := by
    rw [← hl]
    refine ext_augMem fun ρ => ?_
    rw [augMem_link h1, augMem_link hP, mem_iff_augMem, augMem_coneOff hv, disjoint_insert_right]
    have h4 : v ∈ ρ ∪ insert v P := mem_union_right _ (mem_insert_self _ _)
    have h5 : v ∉ ρ → (ρ ∪ insert v P).erase v = ρ ∪ P := fun h => by
      rw [union_insert, erase_insert (by simp [h, hvP])]
    have h6 : (ρ ∪ insert v P).Nonempty := ⟨v, h4⟩
    have h7 : (ρ ∪ P) ≠ ∅ := (hPne.mono subset_union_right).ne_empty
    constructor
    · rintro ⟨⟨h8, h9⟩, -, ⟨h, -⟩ | ⟨-, h⟩⟩
      · exact absurd h4 h
      · rw [h5 h8] at h
        exact ⟨h9, h.resolve_left h7⟩
    · rintro ⟨h9, h⟩
      have h8 : v ∉ ρ := fun h' => notMem_of_singleton_notMem hvb h (mem_union_left _ h')
      exact ⟨⟨h8, h9⟩, h6, .inr ⟨h4, by rw [h5 h8]; exact .inr h⟩⟩
  have hmove : IsBistellarMove (coneOff B v) (bistellarMove (coneOff B v) (insert v P) D) :=
    ⟨_, _, h1, hDne, h2, h3, rfl⟩
  have hPD' : Disjoint (insert v P) D := disjoint_of_link_eq h1 h2 h3
  have hmem : ∀ {τ}, τ ∈ bistellarMove (coneOff B v) (insert v P) D ↔ _ :=
    mem_bistellarMove (insert_nonempty v P) hPD'
  have hvN : ({v} : Finset ι) ∈ bistellarMove (coneOff B v) (insert v P) D := by
    refine hmem.2 (.inl ⟨singleton_mem_coneOff, fun h => ?_⟩)
    obtain ⟨x, hx⟩ := hPne
    exact hvP (Finset.mem_singleton.1 (h (mem_insert_of_mem hx)) ▸ hx)
  -- the deletion of `v` is the union
  have e : deletion (bistellarMove (coneOff B v) (insert v P) D) {v} =
      B ⊔ PreAbstractSimplicialComplex.simplex (P ∪ D) := by
    refine SetLike.ext fun τ => ?_
    rw [mem_deletion_singleton, hmem, PreAbstractSimplicialComplex.mem_sup, mem_simplex,
      ← deletion_coneOff hv, mem_deletion_singleton, deletion_coneOff hv]
    have h4 : v ∉ τ → ¬ insert v P ⊆ τ := fun h h' => h (h' (mem_insert_self _ _))
    have h5 : v ∉ τ → (τ ⊆ insert v P ∪ D ↔ τ ⊆ P ∪ D) := fun h => by
      rw [insert_union, subset_insert_iff_of_notMem h]
    have h6 : τ ⊆ P ∪ D → v ∉ τ := fun h h' => (mem_union.1 (h h')).elim hvP hvD
    tauto
  have hsph : IsCombinatorialSphere (bistellarMove (coneOff B v) (insert v P) D) n :=
    (hmove.stellarEquivalent hN.finite_faces).isCombinatorialSphere_iff.1
      (isCombinatorialSphere_coneOff hB hv)
  refine ⟨e ▸ isCombinatorialBall_deletion_singleton hsph hvN, ?_⟩
  have hb := (hN.of_isBistellarMove hmove hvN).manifoldBoundary_deletion
  rw [e] at hb
  rw [hb]
  refine SetLike.ext fun τ => ?_
  rw [mem_link, hmem, hmem, mem_bistellarMove hPne hPD, Finset.disjoint_singleton_right]
  by_cases hvτ : v ∈ τ
  · have h4 : ¬ τ ⊆ P ∪ D := fun h => (mem_union.1 (h hvτ)).elim hvP hvD
    have h5 : τ ∉ B.manifoldBoundary := fun h => notMem_of_singleton_notMem hvb h hvτ
    simp [hvτ, h4, h5]
  · have e1 : τ ∪ {v} = insert v τ := by rw [union_comm, Finset.singleton_union]
    have h4 : insert v P ⊆ insert v τ ↔ P ⊆ τ := Finset.insert_subset_insert_iff hvP
    have h5 : insert v τ ⊆ insert v P ∪ D ↔ τ ⊆ P ∪ D := by
      rw [insert_union, Finset.insert_subset_insert_iff hvτ]
    have h6 : ¬ insert v P ⊆ τ := fun h => hvτ (h (mem_insert_self _ _))
    have h7 : τ ⊆ insert v P ∪ D ↔ τ ⊆ P ∪ D := by
      rw [insert_union, subset_insert_iff_of_notMem hvτ]
    have h8 : insert v τ ∈ coneOff B v ↔ AugMem B.manifoldBoundary τ := by
      rw [mem_iff_augMem, augMem_coneOff hv, erase_insert hvτ]
      simp
    have h9 : τ ∈ B.manifoldBoundary → τ ∈ coneOff B v := fun h => by
      rw [mem_iff_augMem, augMem_coneOff hv]
      exact ⟨nonempty_of_mem h, .inl ⟨hvτ, .inr (manifoldBoundary_le h)⟩⟩
    have h10 : τ ∈ B.manifoldBoundary → τ.Nonempty := nonempty_of_mem
    have h11 : τ ∈ coneOff B v → τ.Nonempty := nonempty_of_mem
    have h12 : AugMem B.manifoldBoundary τ → τ.Nonempty → τ ∈ B.manifoldBoundary :=
      fun h h' => h.resolve_left h'.ne_empty
    have h13 : τ ∈ B.manifoldBoundary → AugMem B.manifoldBoundary τ := .inr
    rw [e1, h4, h5, h7, h8]
    simp only [h6, hvτ, not_false_eq_true, and_true, true_and, insert_nonempty]
    by_cases hτ : τ.Nonempty
    · by_cases hPτ : P ⊆ τ
      · simp [hPτ]
      · simp only [hPτ, hτ, not_false_eq_true, and_true, true_and]
        constructor
        · rintro ⟨-, h | h⟩
          exacts [.inl (h12 h hτ), .inr h]
        · rintro (h | h)
          exacts [⟨.inl (h9 h), .inl (h13 h)⟩, ⟨.inr h, .inr h⟩]
    · have h14 : τ ∉ B.manifoldBoundary := fun h => hτ (h10 h)
      have h15 : τ ∉ coneOff B v := fun h => hτ (h11 h)
      simp only [hτ, h14, h15, false_and, or_false]

/-- The new simplex has the dimension of the ball. -/
theorem card_union_of_link [Infinite ι] (hB : IsCombinatorialBall B n)
    (hP : P ∈ B.manifoldBoundary) (hDne : D.Nonempty) (hD : D ∉ B)
    (hl : link B.manifoldBoundary P = simplexBoundary D) : (P ∪ D).card = n + 1 := by
  have h := (isCombinatorialBall_sup_simplex hB hP hDne hD hl).1.isCombinatorialManifold.isPure
  have hW : (P ∪ D).Nonempty := hDne.mono subset_union_right
  obtain ⟨F, hF, hWF, hc⟩ := isPure_iff.1 h (P ∪ D) (by
    rw [PreAbstractSimplicialComplex.mem_sup]
    exact .inr (mem_simplex.2 ⟨hW, Finset.Subset.rfl⟩))
  rw [PreAbstractSimplicialComplex.mem_sup, mem_simplex] at hF
  rcases hF with hF | ⟨-, hF⟩
  · exact absurd (mem_of_subset hF (subset_union_right.trans hWF) hDne) hD
  · rw [← hc, hWF.antisymm hF]

/-- **The new simplex is the last facet of a shelling.** Under the conditions of
`isCombinatorialBall_sup_simplex` the union of a shellable ball `B` and the simplex `P ∪ D` is
shellable. -/
theorem isShellable_sup_simplex_of_link [Infinite ι] (hB : IsCombinatorialBall B n)
    (hs : B.IsShellable n) (hP : P ∈ B.manifoldBoundary) (hDne : D.Nonempty) (hD : D ∉ B)
    (hl : link B.manifoldBoundary P = simplexBoundary D) :
    (B ⊔ PreAbstractSimplicialComplex.simplex (P ∪ D)).IsShellable n := by
  have hPD : Disjoint P D := disjoint_of_link_eq hP (fun h => hD (manifoldBoundary_le h)) hl
  have key : ∀ d ∈ D, (P ∪ D).erase d ∈ B := by
    intro d hd
    have h1 : AugMem (link B.manifoldBoundary P) (D.erase d) := by
      rw [hl, augMem_simplexBoundary hDne]
      exact erase_ssubset hd
    have h2 := ((augMem_link hP).1 h1).2
    have h3 : (P ∪ D).erase d = D.erase d ∪ P := by
      rw [erase_union_distrib, erase_eq_of_notMem (Finset.disjoint_right.1 hPD hd), union_comm]
    rw [h3]
    exact manifoldBoundary_le h2
  refine isShellable_sup_simplex hs (card_union_of_link hB hP hDne hD hl) (fun _ => ?_) ?_
  · obtain ⟨d, hd⟩ := hDne
    exact ⟨d, mem_union_right _ hd, .inr (key d hd)⟩
  · intro σ hσ hσW
    obtain ⟨d, hd, hdσ⟩ := Finset.not_subset.1 fun h => hD (mem_of_subset hσ h hDne)
    exact ⟨d, mem_union_right _ hd, subset_erase.2 ⟨hσW, hdσ⟩, key d hd⟩

/-! ### Balls with a given boundary -/

/-- The complex `M` is the boundary of a shellable combinatorial ball of dimension `n` with vertices
in the same type. -/
def BoundsShellableBall (M : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ B : PreAbstractSimplicialComplex ι,
    IsCombinatorialBall B n ∧ B.IsShellable n ∧ B.manifoldBoundary = M

/-- An interior face of a ball can be removed by a stellar subdivision, which does not change the
boundary: if `M` bounds a shellable ball and `D` is not a face of `M`, then `M` bounds a shellable
ball that does not contain `D`. -/
theorem BoundsShellableBall.exists_notMem [Infinite ι] (h : BoundsShellableBall M n)
    (hDne : D.Nonempty) (hD : D ∉ M) : ∃ B : PreAbstractSimplicialComplex ι,
      IsCombinatorialBall B n ∧ B.IsShellable n ∧ B.manifoldBoundary = M ∧ D ∉ B := by
  obtain ⟨B, hB, hs, rfl⟩ := h
  obtain ⟨x, hxD, hx⟩ := exists_fresh_vertex hB.finite_faces D
  refine ⟨stellarSubdivision B D x, ?_, isShellable_stellarSubdivision hs hDne hx,
    hB.isCombinatorialManifold.manifoldBoundary_stellarSubdivision_of_notMem hDne hD hx, ?_⟩
  · exact (stellarEquivalent_stellarSubdivision_of_nonempty hDne hx).isCombinatorialBall_iff.1 hB
  · rw [mem_stellarSubdivision_iff]
    simp [hxD]

/-- **Bistellar moves preserve boundaries of shellable balls.** -/
theorem BoundsShellableBall.of_isBistellarMove [Infinite ι] (h : BoundsShellableBall M n)
    (hm : IsBistellarMove M N) : BoundsShellableBall N n := by
  obtain ⟨P, D, hP, hDne, hD, hl, rfl⟩ := hm
  obtain ⟨B, hB, hs, rfl, hDB⟩ := h.exists_notMem hDne hD
  have h1 := isCombinatorialBall_sup_simplex hB hP hDne hDB hl
  exact ⟨_, h1.1, isShellable_sup_simplex_of_link hB hs hP hDne hDB hl, h1.2⟩

/-- The inverse of a bistellar move is a bistellar move. -/
theorem isBistellarMove_symm (h : IsBistellarMove M N) : IsBistellarMove N M := by
  obtain ⟨P, D, hP, hDne, hD, hl, rfl⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := bistellarMove_bistellarMove hP hDne hD hl
  exact ⟨D, P, h1, nonempty_of_mem hP, h2, h3, h4.symm⟩

/-- Of two complexes that are related by bistellar moves, one is the boundary of a shellable ball if
and only if the other is. -/
theorem boundsShellableBall_iff_of_bistellarEquivalent [Infinite ι]
    (h : BistellarEquivalent M N) : BoundsShellableBall M n ↔ BoundsShellableBall N n := by
  unfold BistellarEquivalent at h
  induction h with
  | rel _ _ h => exact ⟨fun h' => h'.of_isBistellarMove h,
      fun h' => h'.of_isBistellarMove (isBistellarMove_symm h)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The boundary of a simplex is the boundary of a shellable ball, which is the simplex. -/
theorem boundsShellableBall_simplexBoundary {V : Finset ι} (hV : V.card = n + 1) :
    BoundsShellableBall (simplexBoundary V) n := by
  refine ⟨_, isCombinatorialBall_simplex hV, isShellable_iff.2 ⟨1, fun _ => V, ?_, ?_⟩,
    manifoldBoundary_simplex V⟩
  · exact isShellingOrder_iff.2 ⟨fun _ => hV, fun i j h => absurd h (by omega)⟩
  · exact (ofFacets_singleton V).symm

/-- **Pachner's theorem on shellable balls.** On an infinite set of vertices, a complex `K` is a
combinatorial sphere of dimension `n` if and only if there is a shellable combinatorial ball of
dimension `n + 1` with boundary `K`. -/
theorem isCombinatorialSphere_iff_exists_shellable_ball [Infinite ι] :
    IsCombinatorialSphere K n ↔ ∃ B : PreAbstractSimplicialComplex ι,
      IsCombinatorialBall B (n + 1) ∧ B.IsShellable (n + 1) ∧ B.manifoldBoundary = K := by
  constructor
  · intro hK
    obtain ⟨V, hV⟩ := Infinite.exists_subset_card_eq ι (n + 2)
    have hS := isCombinatorialSphere_simplexBoundary hV
    obtain ⟨W, hW, he⟩ := isCombinatorialSphere_iff.1 hK
    obtain ⟨e, h⟩ := (exists_bistellarEquivalent_map_iff_plHomeomorphic
      (isClosedManifold_of_isCombinatorialSphere hK)
      (isClosedManifold_of_isCombinatorialSphere (isCombinatorialSphere_simplexBoundary hW))).2
        he.plHomeomorphic
    refine (boundsShellableBall_iff_of_bistellarEquivalent h).2 ?_
    have h1 := map_simplexBoundary W e.toEmbedding
    rw [Equiv.coe_toEmbedding] at h1
    rw [h1]
    exact boundsShellableBall_simplexBoundary (by rw [card_image_of_injective _ e.injective, hW])
  · rintro ⟨B, hB, -, rfl⟩
    exact hB.isCombinatorialSphere_manifoldBoundary

/-- **Pachner's theorem on shellable balls, arbitrary sets of vertices.** A complex `K` on the set
`ι` is a combinatorial sphere of dimension `n` if and only if there is a shellable combinatorial
ball of dimension `n + 1` on the set `ι ⊕ {0, …, m - 1}`, for some `m`, with boundary `K`. The
additional vertices of the ball are not in the boundary. -/
theorem isCombinatorialSphere_iff_exists_shellable_ball_sum :
    IsCombinatorialSphere K n ↔ ∃ (m : ℕ) (B : PreAbstractSimplicialComplex (ι ⊕ Fin m)),
      IsCombinatorialBall B (n + 1) ∧ B.IsShellable (n + 1) ∧
        B.manifoldBoundary = K.map Sum.inl := by
  constructor
  · intro hK
    obtain ⟨B, hB, hs, hb⟩ := isCombinatorialSphere_iff_exists_shellable_ball.1
      ((isCombinatorialSphere_map_iff (f := (Sum.inl : ι → ι ⊕ ℕ)) Sum.inl_injective).2 hK)
    -- a bound for the numbers of the new vertices
    have hfin : {k : ℕ | ({Sum.inr k} : Finset (ι ⊕ ℕ)) ∈ B}.Finite :=
      hB.finite_faces.preimage ((Finset.singleton_injective.comp Sum.inr_injective).injOn)
    obtain ⟨m, hm⟩ := hfin.bddAbove
    let f : ι ⊕ Fin (m + 1) ↪ ι ⊕ ℕ := (Function.Embedding.refl ι).sumMap Fin.valEmbedding
    have hf : B = (Nerve.comap f B).map f := by
      refine (ConstructibleComplexes.map_comap f ?_).symm
      rintro (i | k) hk
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨k, Nat.lt_succ_of_le (hm hk)⟩, rfl⟩
    rw [hf] at hB hs hb
    refine ⟨m + 1, Nerve.comap f B, (isCombinatorialBall_map_iff f.injective).1 hB,
      (isShellable_map_iff f.injective).1 hs, map_injective f.injective ?_⟩
    dsimp only
    rw [map_manifoldBoundary f f.injective, hb, PreAbstractSimplicialComplex.map_map]
    rfl
  · rintro ⟨m, B, hB, -, hb⟩
    have h := hB.isCombinatorialSphere_manifoldBoundary
    rwa [hb, isCombinatorialSphere_map_iff Sum.inl_injective] at h

/-! ### The boundary in terms of ridges -/

/-- The faces of the boundary of a combinatorial manifold of dimension `n + 1` are the nonempty
subsets of the faces of dimension `n` that are contained in exactly one face of dimension
`n + 1`. -/
theorem mem_manifoldBoundary_iff_encard (hB : IsCombinatorialManifold B (n + 1)) {σ : Finset ι} :
    σ ∈ B.manifoldBoundary ↔ σ.Nonempty ∧ ∃ ρ ∈ B, σ ⊆ ρ ∧ ρ.card = n + 1 ∧
      {τ | τ ∈ B ∧ ρ ⊆ τ ∧ τ.card = n + 2}.encard = 1 := by
  rw [← pseudomanifoldBoundary_eq_manifoldBoundary hB (by omega), mem_pseudomanifoldBoundary_iff]
  refine and_congr_right fun _ => exists_congr fun ρ => ?_
  rw [isBoundaryRidge_iff, isRidge_iff, incidentFacets_def]
  tauto

end TopComb.ShellableBalls
