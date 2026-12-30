module

public import TopComb.BorelDiagonal.BlockJoinCertificate
public import TopComb.EquivariantDiagonal.DiagonalData
public import TopComb.EquivariantDiagonal.ManifoldCollar

/-!
# Forbidden homological minors of all manifolds

Let `r, s ≥ 0` with `2r + s = d + 1` and `d ≥ 1`. The complex `[3]^{*r} * Δ^s` is the join of `r`
copies of the discrete set with three elements and a simplex of dimension `s`. It has no homological
almost embedding in any manifold of dimension `d`
(`TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding`), also if the manifold has a
boundary (`TopComb.EquivariantDiagonal.not_isHomologicalAlmostEmbedding_of_boundary`). The manifold
need not be compact or connected. The largest number of vertices of a pair of disjoint faces of this
complex is `d + 2` (`TopComb.EquivariantDiagonal.isGreatest_card_triplesJoinSimplex`).

For `r = 0` the complex is the simplex of dimension `d + 1`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.BorelDiagonal TopComb.BorelDiagonal.Pair TopComb TopComb.InvolutionDegree
open scoped BigOperators

namespace TopComb.EquivariantDiagonal

/-- The join `[3]^{*r} * Δ^s`. The vertices are the pairs `(i, a)` with `i < r` and `a < 3` and the
`s + 1` vertices of the simplex; the faces are the nonempty sets that contain at most one of the
pairs `(i, 0)`, `(i, 1)`, `(i, 2)` for every `i`. -/
def triplesJoinSimplex (r s : ℕ) : PreAbstractSimplicialComplex (Fin r × Fin 3 ⊕ Fin (s + 1)) where
  faces := {σ | σ.Nonempty ∧ ∀ i a b, Sum.inl (i, a) ∈ σ → Sum.inl (i, b) ∈ σ → a = b}
  isRelLowerSet_faces := fun _ hσ ↦
    ⟨hσ.1, fun _ h hτ ↦ ⟨hτ, fun i a b ha hb ↦ hσ.2 i a b (h ha) (h hb)⟩⟩

variable {r s d : ℕ}

/-- The set of the three vertices `(i, 0)`, `(i, 1)`, `(i, 2)`. -/
def tripleBlock (s : ℕ) (i : Fin r) : Finset (Fin r × Fin 3 ⊕ Fin (s + 1)) :=
  univ.image fun a ↦ Sum.inl (i, a)

/-- The parts of the join, where every vertex of the simplex is one part. -/
def joinParts (r s : ℕ) : List (Finset (Fin r × Fin 3 ⊕ Fin (s + 1))) :=
  List.ofFn (tripleBlock s) ++ List.ofFn fun j ↦ {Sum.inr j}

theorem mem_joinParts {A : Finset (Fin r × Fin 3 ⊕ Fin (s + 1))} :
    A ∈ joinParts r s ↔ (∃ i, tripleBlock s i = A) ∨ ∃ j, {Sum.inr j} = A := by
  rw [joinParts, List.mem_append, List.mem_ofFn, List.mem_ofFn]

theorem mem_tripleBlock {i i' : Fin r} {a : Fin 3} :
    (Sum.inl (i, a) : Fin r × Fin 3 ⊕ Fin (s + 1)) ∈ tripleBlock s i' ↔ i = i' := by
  simp [tripleBlock, eq_comm]

theorem card_tripleBlock (i : Fin r) : (tripleBlock s i).card = 3 := by
  rw [tripleBlock, card_image_of_injective _ fun a b h ↦ by simpa using h, card_univ,
    Fintype.card_fin]

theorem pairwise_joinParts : (joinParts r s).Pairwise Disjoint := by
  rw [joinParts, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
  refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun A hA B hB ↦ ?_⟩
  · refine disjoint_left.2 fun v hv hv' ↦ h.ne ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hv
    exact mem_tripleBlock.1 hv'
  · simpa using h.ne
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB
    simp [tripleBlock]

theorem card_joinParts {A : Finset (Fin r × Fin 3 ⊕ Fin (s + 1))} (hA : A ∈ joinParts r s) :
    A.card = 1 ∨ A.card = 3 := by
  rcases mem_joinParts.1 hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inr (card_tripleBlock i)
  · exact Or.inl (card_singleton _)

theorem totalCapacity_append {V : Type*} (L L' : List (Finset V)) :
    totalCapacity (L ++ L') = totalCapacity L + totalCapacity L' := by
  induction L with
  | nil => exact (zero_add _).symm
  | cons A L ih => rw [List.cons_append, totalCapacity, totalCapacity, ih, add_assoc]

theorem totalCapacity_const {V : Type*} {c : ℕ} :
    ∀ {L : List (Finset V)}, (∀ A ∈ L, blockCapacity A = c) → totalCapacity L = L.length * c
  | [], _ => (zero_mul c).symm
  | A :: L, h => by
    rw [totalCapacity, h A List.mem_cons_self,
      totalCapacity_const fun B hB ↦ h B (List.mem_cons_of_mem _ hB), List.length_cons, add_mul,
      one_mul, add_comm]

theorem totalCapacity_joinParts : totalCapacity (joinParts r s) = 2 * r + s + 1 := by
  rw [joinParts, totalCapacity_append, totalCapacity_const (c := 2), totalCapacity_const (c := 1),
    List.length_ofFn, List.length_ofFn]
  · ring
  · intro A hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hA
    rw [blockCapacity, card_singleton]
    rfl
  · intro A hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
    rw [blockCapacity, card_tripleBlock]
    rfl

theorem blockJoin_card_inter {V : Type*} [DecidableEq V] :
    ∀ {L : List (Finset V)}, L.Pairwise Disjoint → ∀ {A : Finset V}, A ∈ L →
      ∀ {σ : Finset V}, σ ∈ blockJoin L → (σ ∩ A).card ≤ 1
  | [], _, _, hA, _, _ => (List.not_mem_nil hA).elim
  | B :: L, hL, A, hA, σ, hσ => by
    obtain ⟨σ₁, h1, σ₂, h2, rfl⟩ := hσ
    obtain ⟨h3, h4⟩ := List.pairwise_cons.1 hL
    have h5 : Disjoint B (blockCarrier L) := disjoint_blockCarrier B L h3
    rcases List.mem_cons.1 hA with rfl | hA
    · refine (card_le_card fun v hv ↦ ?_).trans h1.2
      obtain ⟨h6, h7⟩ := mem_inter.1 hv
      exact (mem_union.1 h6).resolve_right fun h ↦
        disjoint_left.1 h5 h7 (blockJoin_carrier L _ h2 h)
    · refine (card_le_card fun v hv ↦ ?_).trans (blockJoin_card_inter h4 hA h2)
      obtain ⟨h6, h7⟩ := mem_inter.1 hv
      exact mem_inter.2 ⟨(mem_union.1 h6).resolve_left fun h ↦
        disjoint_left.1 (h3 A hA) (h1.1 h) h7, h7⟩

theorem mem_faces_of_blockJoin {σ : Finset (Fin r × Fin 3 ⊕ Fin (s + 1))}
    (hσ : σ ∈ blockJoin (joinParts r s)) (h : σ.Nonempty) :
    σ ∈ (triplesJoinSimplex r s).faces := by
  refine ⟨h, fun i a b ha hb ↦ ?_⟩
  have h1 := card_le_one.1 (blockJoin_card_inter pairwise_joinParts
    (mem_joinParts.2 (Or.inl ⟨i, rfl⟩)) hσ) _ (mem_inter.2 ⟨ha, mem_tripleBlock.2 rfl⟩) _
    (mem_inter.2 ⟨hb, mem_tripleBlock.2 rfl⟩)
  simpa using h1

variable {M : Type} [TopologicalSpace M] {f : ∀ q, Cochain (M × M) q}

/-- There is no function on the pairs of faces of `[3]^{*r} * Δ^s` with the properties of an
equivariant cocycle of degree `d = 2r + s - 1` that is zero on pairs of disjoint faces and has the
value one on every pair `(v, v)`. -/
theorem not_isPairing_triplesJoinSimplex (hd : 2 * r + s = d + 1)
    (w : Finset (Fin r × Fin 3 ⊕ Fin (s + 1)) → Finset (Fin r × Fin 3 ⊕ Fin (s + 1)) → ZMod 2) :
    ¬ IsPairing {σ | σ.Nonempty → σ ∈ (triplesJoinSimplex r s).faces} d w := by
  intro hw
  have hn : joinParts r s ≠ [] := by
    intro h
    have h1 := totalCapacity_joinParts (r := r) (s := s)
    rw [h] at h1
    simp [totalCapacity] at h1
  obtain ⟨X, hX⟩ := block_certificate (joinParts r s) hn pairwise_joinParts
    fun A hA ↦ card_joinParts hA
  rw [totalCapacity_joinParts, show 2 * r + s + 1 - 1 = d + 1 by omega] at hX
  have hv : ({Sum.inr 0} : Finset (Fin r × Fin 3 ⊕ Fin (s + 1))) ∈ joinParts r s :=
    mem_joinParts.2 (Or.inr ⟨0, rfl⟩)
  exact cone_certificate_obstruction _ (Sum.inr 0) (blockJoin_vertex _ _ hv) (blockJoin_empty _)
    (blockJoin_cone _ _ hv) d _
    (hw.mono fun _ h h' ↦ mem_faces_of_blockJoin h h').diagonalData X hX

/-- The join `[3]^{*r} * Δ^s` has no homological almost embedding in a space with an equivariant
diagonal cocycle of degree `d = 2r + s - 1`. -/
theorem not_isHomologicalAlmostEmbedding_of_cocycle (hd : 2 * r + s = d + 1)
    (hf : IsEquivDiagonal d f)
    (a : ∀ q, Finset (Fin r × Fin 3 ⊕ Fin (s + 1)) → InvolutionDegree.Chain M q) :
    ¬ IsHomologicalAlmostEmbedding (triplesJoinSimplex r s) a := fun ha ↦
  not_isPairing_triplesJoinSimplex hd _ (isPairing_of_almostEmbedding hf ha fun _ h h' ↦ h h')

/-- **Forbidden homological minors of all manifolds.** Let `2r + s - 1 = d ≥ 1`. The join
`[3]^{*r} * Δ^s` has no homological almost embedding in a manifold of dimension `d` without
boundary. -/
theorem not_isHomologicalAlmostEmbedding [T2Space M] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] (hE : Module.finrank ℝ E = d)
    (hd : 1 ≤ d) (hrs : 2 * r + s = d + 1)
    (a : ∀ q, Finset (Fin r × Fin 3 ⊕ Fin (s + 1)) → InvolutionDegree.Chain M q) :
    ¬ IsHomologicalAlmostEmbedding (triplesJoinSimplex r s) a := by
  obtain ⟨f, h1, h2, h3⟩ := (isDiagonalCocycle_diagonalCocycle
    (exists_isDiagonalCocycle (M := M) (E := E) hE hd)).exists_isEquivCocycle hE hd
  exact not_isHomologicalAlmostEmbedding_of_cocycle hrs ⟨h1, h2, h3⟩ a

/-- **Forbidden homological minors of all manifolds, with boundary.** Let `2r + s - 1 = d + 1`. The
join `[3]^{*r} * Δ^s` has no homological almost embedding in a manifold of dimension `d + 1` with
boundary. -/
theorem not_isHomologicalAlmostEmbedding_of_boundary [T2Space M]
    (hM : IsManifoldWithBoundaryOfDim M d) (hrs : 2 * r + s = d + 2)
    (a : ∀ q, Finset (Fin r × Fin 3 ⊕ Fin (s + 1)) → InvolutionDegree.Chain M q) :
    ¬ IsHomologicalAlmostEmbedding (triplesJoinSimplex r s) a := by
  intro ha
  obtain ⟨hc⟩ := nonempty_chartedSpace_withCollar hM
  exact not_isHomologicalAlmostEmbedding (E := EuclideanSpace ℝ (Fin (d + 1)))
    finrank_euclideanSpace_fin (by omega) hrs _
    (ha.push (collarIncl M d) isClosedEmbedding_collarIncl.injective)

/-- The largest number of vertices of a pair of disjoint faces of `[3]^{*r} * Δ^s` is
`2r + s + 1`. -/
theorem isGreatest_card_triplesJoinSimplex (h : 2 ≤ 2 * r + s) :
    IsGreatest {n | ∃ σ ∈ (triplesJoinSimplex r s).faces, ∃ τ ∈ (triplesJoinSimplex r s).faces,
      Disjoint σ τ ∧ σ.card + τ.card = n} (2 * r + s + 1) := by
  constructor
  · let g : Fin 3 → Fin r → Fin r × Fin 3 ⊕ Fin (s + 1) := fun a i ↦ Sum.inl (i, a)
    have hg : ∀ a, Function.Injective (g a) := fun a i j h ↦ by simpa [g] using h
    refine ⟨univ.image (g 0) ∪ {Sum.inr 0}, ⟨⟨Sum.inr 0, by simp⟩, ?_⟩,
      univ.image (g 1) ∪ (univ.erase 0).image Sum.inr, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i a b ha hb
      simp only [g, mem_union, mem_image, mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq,
        exists_eq_left, mem_singleton, reduceCtorEq, or_false] at ha hb
      exact ha.symm.trans hb
    · rw [← card_pos, card_union_of_disjoint (by simp [disjoint_left, g]),
        card_image_of_injective _ (hg 1), card_image_of_injective _ Sum.inr_injective,
        card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    · intro i a b ha hb
      simp only [g, mem_union, mem_image, mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq,
        exists_eq_left, mem_erase, reduceCtorEq, and_false, exists_false, or_false] at ha hb
      exact ha.symm.trans hb
    · simp [disjoint_left, g]
    · rw [card_union_of_disjoint (by simp [g]), card_union_of_disjoint (by simp [disjoint_left, g]),
        card_image_of_injective _ (hg 1), card_image_of_injective _ (hg 0),
        card_image_of_injective _ Sum.inr_injective, card_singleton,
        card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
  · rintro n ⟨σ, hσ, τ, hτ, hd, rfl⟩
    let g : Fin r × Fin 3 ⊕ Fin (s + 1) → (Fin r × Bool) ⊕ Fin (s + 1) :=
      Sum.map (fun p ↦ (p.1, decide (Sum.inl p ∈ σ))) id
    rw [← card_union_of_disjoint hd]
    have h1 : (σ ∪ τ).card ≤ (univ : Finset ((Fin r × Bool) ⊕ Fin (s + 1))).card := by
      refine card_le_card_of_injOn g (fun _ _ ↦ mem_univ _) ?_
      rintro (⟨i, x⟩ | x) hx (⟨j, y⟩ | y) hy hxy
      · simp only [g, Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq, decide_eq_decide] at hxy
        obtain ⟨rfl, h2⟩ := hxy
        by_cases h3 : Sum.inl (i, x) ∈ σ
        · rw [hσ.2 i x y h3 (h2.1 h3)]
        · rw [hτ.2 i x y ((mem_union.1 hx).resolve_left h3)
            ((mem_union.1 hy).resolve_left (mt h2.2 h3))]
      · simp [g] at hxy
      · simp [g] at hxy
      · simpa [g] using hxy
    refine h1.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fin]
    ring

end TopComb.EquivariantDiagonal
