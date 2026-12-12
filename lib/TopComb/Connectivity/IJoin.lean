module

public import TopComb.Connectivity.Join
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed

/-!
# Joins of families of simplicial complexes

For a family of abstract simplicial complexes `K i` on `A i`, `TopComb.iJoin K` is their join, on
`Σ i, A i`: a nonempty finite set is a face when each of its nonempty fibres is a face. For the
discrete complexes it is TauCeti's indexed join (`TopComb.iJoin_bot`).

* `TopComb.isConnBelow_iJoin`: for `n + 1` finite factors with `|K i|` `IsConnBelow (a i)`, the
  join is `IsConnBelow (∑ i, a i + n)`; that is, `conn (K₀ ∗ ⋯ ∗ Kₙ) ≥ ∑ conn Kᵢ + 2n`.
* `TopComb.isConnBelow_iJoin_const`: `conn Σ^{∗(n+1)} ≥ (n + 1) conn Σ + 2n`, the step of
  Lemma 4.1 of arXiv:2005.05251.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex

namespace TopComb

section Defs

variable {ι : Type*} {A : ι → Type*}

/-- The fibre over `i` of a finite set of vertices of `Σ i, A i`. -/
def fiber (σ : Finset (Σ i, A i)) (i : ι) : Finset (A i) :=
  σ.preimage (Sigma.mk i) sigma_mk_injective.injOn

@[simp]
theorem mem_fiber {σ : Finset (Σ i, A i)} {i : ι} {a : A i} : a ∈ fiber σ i ↔ ⟨i, a⟩ ∈ σ :=
  Finset.mem_preimage

theorem fiber_mono {σ τ : Finset (Σ i, A i)} (h : σ ⊆ τ) (i : ι) : fiber σ i ⊆ fiber τ i :=
  fun _ ha => mem_fiber.2 (h (mem_fiber.1 ha))

/-- The join of a family of complexes: the nonempty finite sets whose nonempty fibres are faces. -/
def iJoin (K : ∀ i, AbstractSimplicialComplex (A i)) : AbstractSimplicialComplex (Σ i, A i) where
  faces := {σ | σ.Nonempty ∧ ∀ i, fiber σ i = ∅ ∨ fiber σ i ∈ K i}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    refine ⟨hne, fun τ hτσ hτ => ⟨hτ, fun i => ?_⟩⟩
    by_cases h : fiber τ i = ∅
    · exact Or.inl h
    · rcases hσ i with h' | h'
      · exact absurd (Finset.subset_empty.1 (h' ▸ fiber_mono hτσ i)) h
      · exact Or.inr ((K i).isRelLowerSet_faces.mem_of_le h' (fiber_mono hτσ i)
          (Finset.nonempty_iff_ne_empty.2 h))
  singleton_mem v := by
    classical
    obtain ⟨j, b⟩ := v
    refine ⟨Finset.singleton_nonempty _, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi
      right
      have : fiber {(⟨i, b⟩ : Σ i, A i)} i = {b} := by
        ext a
        simp
      rw [this]
      exact (K i).singleton_mem b
    · left
      ext a
      simp only [mem_fiber, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      intro h
      exact hi (congrArg Sigma.fst h)

theorem mem_iJoin_iff {K : ∀ i, AbstractSimplicialComplex (A i)} {σ : Finset (Σ i, A i)} :
    σ ∈ iJoin K ↔ σ.Nonempty ∧ ∀ i, fiber σ i = ∅ ∨ fiber σ i ∈ K i :=
  Iff.rfl

/-- For discrete complexes the join of the family is TauCeti's indexed join. -/
theorem iJoin_bot :
    iJoin (fun i => (⊥ : AbstractSimplicialComplex (A i))) = TauCeti.indexedJoin A := by
  refine SetLike.ext fun σ => ?_
  rw [mem_iJoin_iff, TauCeti.mem_indexedJoin_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h i => ?_⟩
  · rintro ⟨i, a⟩ ha ⟨j, b⟩ hb (hij : i = j)
    subst hij
    rcases h i with h | ⟨v, hv⟩
    · exact absurd (h ▸ mem_fiber.2 ha) (Finset.notMem_empty a)
    · have ha' : a ∈ fiber σ i := mem_fiber.2 ha
      have hb' : b ∈ fiber σ i := mem_fiber.2 hb
      rw [hv, Finset.mem_singleton] at ha' hb'
      rw [ha', hb']
  · by_cases hne : fiber σ i = ∅
    · exact Or.inl hne
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
      refine Or.inr ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩⟩
      have := h (mem_fiber.1 hb) (mem_fiber.1 ha) rfl
      exact eq_of_heq (Sigma.mk.inj this).2

end Defs

/-- A bijection of vertex sets carrying one complex onto another identifies their realizations. -/
def realizationHomeomorphOfEquiv {V W : Type*} [DecidableEq W] {M : AbstractSimplicialComplex V}
    {N : AbstractSimplicialComplex W} (e : V ≃ W)
    (h : M.toPreAbstractSimplicialComplex.map e.toEmbedding = N.toPreAbstractSimplicialComplex) :
    M.Realization ≃ₜ N.Realization :=
  (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph _ e.toEmbedding h rfl le_rfl).trans
    ((Homeomorph.setCongr (poly_self N)).trans (Homeomorph.Set.univ _))

/-- A face of the image of a complex under a bijection is the image of its preimage. -/
theorem mem_map_equiv_iff {V W : Type*} [DecidableEq W] (P : PreAbstractSimplicialComplex V)
    (e : V ≃ W) {ρ : Finset W} : ρ ∈ P.map e.toEmbedding ↔ ρ.map e.symm.toEmbedding ∈ P := by
  classical
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    convert hσ
    ext x
    simp
  · intro h
    refine ⟨_, h, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_map_equiv, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ by simpa using ha, fun hx => ⟨e.symm x, by simpa using hx,
      by simp⟩⟩

section Fin

variable {n : ℕ}

theorem eq_empty_or_mem_iJoin_iff {ι : Type*} {B : ι → Type*}
    {K : ∀ i, AbstractSimplicialComplex (B i)} {τ : Finset (Σ i, B i)} :
    (τ = ∅ ∨ τ ∈ iJoin K) ↔ ∀ i, fiber τ i = ∅ ∨ fiber τ i ∈ K i := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · rcases h with rfl | h
    · left; ext a; simp
    · exact h.2 i
  · by_cases hτ : τ = ∅
    · exact Or.inl hτ
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.2 hτ, h⟩

/-- Splitting off the last factor of `Σ i : Fin (n + 1), A i`. -/
def sigmaFinSuccEquiv (A : Fin (n + 1) → Type) :
    (Σ i, A i) ≃ (Σ i : Fin n, A i.castSucc) ⊕ A (Fin.last n) where
  toFun x := Fin.lastCases (motive := fun i => A i → (Σ i : Fin n, A i.castSucc) ⊕ A (Fin.last n))
    (fun a => Sum.inr a) (fun j a => Sum.inl ⟨j, a⟩) x.1 x.2
  invFun := Sum.elim (fun y => ⟨y.1.castSucc, y.2⟩) (fun a => ⟨Fin.last n, a⟩)
  left_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv := by
    rintro (⟨j, a⟩ | a) <;> simp

/-- The join of `n + 2` complexes is the join of the first `n + 1` with the last one. -/
theorem iJoin_map_sigmaFinSuccEquiv {A : Fin (n + 1) → Type}
    [DecidableEq ((Σ i : Fin n, A i.castSucc) ⊕ A (Fin.last n))]
    (K : ∀ i, AbstractSimplicialComplex (A i)) :
    (iJoin K).toPreAbstractSimplicialComplex.map (sigmaFinSuccEquiv A).toEmbedding =
      ((iJoin fun j : Fin n => K j.castSucc).join
        (K (Fin.last n))).toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun ρ => ?_
  rw [mem_map_equiv_iff]
  change ρ.map (sigmaFinSuccEquiv A).symm.toEmbedding ∈ iJoin K ↔ ρ ∈ _
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_join_iff, mem_iJoin_iff, Finset.map_nonempty,
    Fin.forall_fin_succ', eq_empty_or_mem_iJoin_iff]
  have hl : ∀ j, fiber ρ.toLeft j = fiber (ρ.map (sigmaFinSuccEquiv A).symm.toEmbedding)
      j.castSucc := by
    intro j
    ext a
    simp [Finset.mem_map_equiv, sigmaFinSuccEquiv]
  have hr : ρ.toRight = fiber (ρ.map (sigmaFinSuccEquiv A).symm.toEmbedding) (Fin.last n) := by
    ext a
    simp [Finset.mem_map_equiv, sigmaFinSuccEquiv]
  simp only [hl, hr]

/-- The join of a single complex is that complex. -/
theorem iJoin_map_uniqueSigma {A : Fin 1 → Type} [DecidableEq (A 0)]
    (K : ∀ i, AbstractSimplicialComplex (A i)) :
    (iJoin K).toPreAbstractSimplicialComplex.map (Equiv.uniqueSigma A).toEmbedding =
      (K 0).toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun ρ => ?_
  rw [mem_map_equiv_iff]
  change ρ.map (Equiv.uniqueSigma A).symm.toEmbedding ∈ iJoin K ↔ ρ ∈ K 0
  have h0 : fiber (ρ.map (Equiv.uniqueSigma A).symm.toEmbedding) 0 = ρ := by
    ext a
    simp [Finset.mem_map_equiv, Equiv.uniqueSigma]
  rw [mem_iJoin_iff, Finset.map_nonempty, Fin.forall_fin_one, h0]
  exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne.ne_empty,
    fun h => ⟨((K 0).isRelLowerSet_faces h).1, Or.inr h⟩⟩

/-- **Connectivity of joins of families.** If `|K i|` is `IsConnBelow (a i)` for each of `n + 1`
finite complexes, their join is `IsConnBelow (∑ i, a i + n)`:
`conn (K₀ ∗ ⋯ ∗ Kₙ) ≥ ∑ conn Kᵢ + 2n`. This iterates Lemma 2.1 of arXiv:2005.05251. -/
theorem isConnBelow_iJoin : ∀ {n : ℕ} {A : Fin (n + 1) → Type} [∀ i, Finite (A i)]
    (K : ∀ i, AbstractSimplicialComplex (A i)) (a : Fin (n + 1) → ℕ)
    (_ : ∀ i, IsConnBelow (a i) (K i).Realization),
    IsConnBelow (∑ i, a i + n) (iJoin K).Realization
  | 0, A, _, K, a, hK => by
    classical
    rw [Fin.sum_univ_one, add_zero]
    exact (IsConnBelow.homeomorph_iff (realizationHomeomorphOfEquiv (N := K 0) _
      (iJoin_map_uniqueSigma K)) _).2 (hK 0)
  | n + 1, A, _, K, a, hK => by
    classical
    have ih := isConnBelow_iJoin (fun j : Fin (n + 1) => K j.castSucc) (fun j => a j.castSucc)
      fun j => hK _
    have hJ := isConnBelow_join ih (hK (Fin.last _))
    rw [Fin.sum_univ_castSucc, show ∑ i : Fin (n + 1), a i.castSucc + a (Fin.last (n + 1)) +
      (n + 1) = ∑ i : Fin (n + 1), a i.castSucc + n + a (Fin.last (n + 1)) + 1 by ring]
    exact (IsConnBelow.homeomorph_iff (realizationHomeomorphOfEquiv (sigmaFinSuccEquiv A)
      (iJoin_map_sigmaFinSuccEquiv K)) _).2 hJ

/-- The `(n + 1)`-fold join of one complex: `conn Σ^{∗(n+1)} ≥ (n + 1) conn Σ + 2n`. With
`IsConnBelow a |Σ|`, that is `conn Σ ≥ a - 1`, the join is `IsConnBelow ((n + 1) a + n)`. This is
the step of the proof of Lemma 4.1 of arXiv:2005.05251. -/
theorem isConnBelow_iJoin_const {n a : ℕ} {A : Type} [Finite A] (S : AbstractSimplicialComplex A)
    (hS : IsConnBelow a S.Realization) :
    IsConnBelow ((n + 1) * a + n) (iJoin fun _ : Fin (n + 1) => S).Realization := by
  have h := isConnBelow_iJoin (fun _ : Fin (n + 1) => S) (fun _ => a) fun _ => hS
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h

end Fin

end TopComb
