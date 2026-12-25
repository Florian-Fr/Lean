module

public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Simplicial complexes with many edges that lie in no triangle

An edge of a simplicial complex that lies in no triangle does not occur in the boundary of a
two-dimensional chain. Its coefficient is therefore a linear functional on the first homology group.
This gives a lower bound for the dimension of the first homology group of the realization.

* `TopComb.card_le_rank_homology_one_of_isolatedEdges`: let `p j`, `q j`, `j ∈ J`, be distinct
  vertices such that all pairs `{p i, p j}`, all pairs `{q i, q j}` and the pairs `{p j, q j}` are
  simplices, and such that the edges `{p j, q j}` lie in no triangle. If `J` is infinite, then the
  first homology group has dimension at least the cardinality of `J`. -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex TauCeti TauCeti.OrderedSimplicialChain

universe u

namespace TopComb

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

section Chain

variable [LinearOrder ι] (k : Type u) [Field k]

theorem tupleChain_apply_eq_zero {n : ℕ} {g : Fin (n + 1) → ι} {c : RealizationCell K n}
    (h : c.1.1 ≠ Finset.univ.image g) : tupleChain k g c = 0 := by
  by_cases hg : Function.Injective g
  · by_cases hK : Finset.univ.image g ∈ K
    · obtain ⟨d, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hg hK
      have hd : d ≠ c := by
        rintro rfl
        apply h
        rw [← Finset.image_image, Finset.image_univ_equiv, RealizationCell.image_vertexEmbedding]
      rw [tupleChain_vertexEmbedding_comp, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hd,
        smul_zero]
    · rw [tupleChain_eq_zero_of_image_notMem hK, Finsupp.zero_apply]
  · rw [tupleChain_eq_zero_of_not_injective hg, Finsupp.zero_apply]

theorem tupleChain_apply_ne_zero {n : ℕ} {g : Fin (n + 1) → ι} {c : RealizationCell K n}
    (hg : Function.Injective g) (h : c.1.1 = Finset.univ.image g) : tupleChain k g c ≠ 0 := by
  obtain ⟨d, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp (K := K) hg (h ▸ c.1.2)
  have hd : d = c := RealizationCell.ext (by
    rw [h, ← Finset.image_image, Finset.image_univ_equiv, RealizationCell.image_vertexEmbedding])
  subst hd
  rw [tupleChain_vertexEmbedding_comp, Finsupp.smul_apply, Finsupp.single_eq_same]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The chain of the oriented edge from `x` to `y`. -/
abbrev edgeChain (K : AbstractSimplicialComplex ι) (x y : ι) : OrderedSimplicialChain K k 1 :=
  tupleChain k ![x, y]

theorem image_pair (x y : ι) : Finset.univ.image ![x, y] = {x, y} := by
  ext a
  simp [Fin.exists_fin_two, eq_comm]

theorem boundary_edgeChain {x y : ι} (h : {x, y} ∈ K) :
    boundary k 0 (edgeChain k K x y) = tupleChain k ![y] - tupleChain k ![x] := by
  rw [edgeChain, boundary_tupleChain (by rwa [image_pair]), Fin.sum_univ_two]
  have h0 : ![x, y] ∘ Fin.succAbove 0 = ![y] := by ext i; fin_cases i; rfl
  have h1 : ![x, y] ∘ Fin.succAbove 1 = ![x] := by ext i; fin_cases i; rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

/-- An edge that lies in no triangle has coefficient zero in every boundary. -/
theorem boundary_apply_eq_zero {c : RealizationCell K 1}
    (hc : ∀ d : RealizationCell K 2, ¬ c.1.1 ⊆ d.1.1) (x : OrderedSimplicialChain K k 2) :
    boundary k 1 x c = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | single d a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, boundary_single_one,
      Finsupp.smul_apply, boundaryCell_apply_eq_zero_of_not_subset _ _ _ (hc d), smul_zero]

end Chain

section Homology

variable [LinearOrder ι] {k : Type u} [Field k]

/-- A family of one-dimensional cycles, given by a linear map `z` from `A`, and a linear map `f`
that vanishes on boundaries, such that `f ∘ z` is injective: the dimension of `A` is at most that of
the first homology group. -/
theorem rank_le_rank_homology_one {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] (z : A →ₗ[k] OrderedSimplicialChain K k 1)
    (f : OrderedSimplicialChain K k 1 →ₗ[k] B)
    (hz : boundary k 0 ∘ₗ z = 0) (hf : f ∘ₗ boundary k 1 = 0) (hfz : Function.Injective (f ∘ₗ z)) :
    Module.rank k A ≤ Module.rank k ((orderedSimplicialChainComplex K k).homology 1) := by
  let C := orderedSimplicialChainComplex K k
  let ζ : ModuleCat.of k A ⟶ C.X 1 :=
    ModuleCat.ofHom z ≫ eqToHom (orderedSimplicialChainComplex_X k 1).symm
  let ψ : C.X 1 ⟶ ModuleCat.of k B :=
    eqToHom (orderedSimplicialChainComplex_X k 1) ≫ ModuleCat.ofHom f
  have hζ : ζ ≫ C.d 1 0 = 0 := by
    simp only [ζ, C, orderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← ModuleCat.ofHom_comp, hz, ModuleCat.ofHom_zero, Limits.zero_comp]
  have hψ : C.d 2 1 ≫ ψ = 0 := by
    simp only [ψ, C, orderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [← ModuleCat.ofHom_comp, hf, ModuleCat.ofHom_zero, Limits.comp_zero]
  let g : ModuleCat.of k A ⟶ C.homology 1 :=
    C.liftCycles ζ 0 (by simp) hζ ≫ C.homologyπ 1
  have hg : g ≫ C.homologyι 1 ≫ C.descOpcycles ψ 2 (by simp) hψ = ModuleCat.ofHom (f ∘ₗ z) := by
    simp [g, ζ, ψ]
  refine LinearMap.rank_le_of_injective g.hom (Function.Injective.of_comp (f :=
    (C.homologyι 1 ≫ C.descOpcycles ψ 2 (by simp) hψ).hom) ?_)
  have := congrArg ModuleCat.Hom.hom hg
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom] at this
  rw [← LinearMap.coe_comp, this]
  exact hfz

end Homology

/-- **Isolated edges**: let `J` be an infinite set and let `p j`, `q j`, `j ∈ J`, be vertices of a
simplicial complex, where the `p j` are distinct and different from all `q i`, such that all sets
`{p i, p j}`, `{q i, q j}` and `{p j, q j}` are simplices, and such that `p j` and `q j` are the
only vertices `x` for which `{p j, q j, x}` is a simplex. Then the first singular homology group of
the realization has dimension at least the cardinality of `J`. -/
theorem card_le_rank_homology_one_of_isolatedEdges (k : Type u) [Field k] {J : Type u} [Infinite J]
    {p q : J → ι} (hp : Function.Injective p) (hpq : ∀ i j, p i ≠ q j)
    (hpp : ∀ i j, ∃ σ ∈ K, p i ∈ σ ∧ p j ∈ σ) (hqq : ∀ i j, ∃ σ ∈ K, q i ∈ σ ∧ q j ∈ σ)
    (hK : ∀ j, ∃ σ ∈ K, p j ∈ σ ∧ q j ∈ σ)
    (hiso : ∀ j, ∀ σ ∈ K, p j ∈ σ → q j ∈ σ → ∀ x ∈ σ, x = p j ∨ x = q j) :
    Cardinal.mk J ≤ Module.rank k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 1).obj
      (ModuleCat.of k k)).obj (TopCat.of (Realization K))) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hsub {x y : ι} (h : ∃ σ ∈ K, x ∈ σ ∧ y ∈ σ) : ({x, y} : Finset ι) ∈ K := by
    obtain ⟨σ, hσ, hx, hy⟩ := h
    exact (K.isRelLowerSet_faces hσ).2 (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
      (Finset.insert_nonempty _ _)
  obtain ⟨j₀⟩ : Nonempty J := inferInstance
  let J' := {j : J // j ≠ j₀}
  let c (j : J') : RealizationCell K 1 := ⟨⟨{p j, q j}, hsub (hK j)⟩, Finset.card_pair (hpq _ _)⟩
  -- The loops through the vertices `p j₀`, `p j`, `q j`, `q j₀`.
  let z (j : J') : OrderedSimplicialChain K k 1 :=
    edgeChain k K (p j₀) (p j) + edgeChain k K (p j) (q j) - edgeChain k K (q j₀) (q j) -
      edgeChain k K (p j₀) (q j₀)
  have hz (j : J') : boundary k 0 (z j) = 0 := by
    simp only [z, map_add, map_sub]
    rw [boundary_edgeChain k (hsub (hpp _ _)), boundary_edgeChain k (hsub (hK _)),
      boundary_edgeChain k (hsub (hqq _ _)), boundary_edgeChain k (hsub (hK _))]
    abel
  have hne {x y : ι} {j : J'} (h : ({p j, q j} : Finset ι) ≠ {x, y}) :
      edgeChain k K x y (c j) = 0 :=
    tupleChain_apply_eq_zero k (by rw [image_pair]; exact h)
  have hpair {i j : J} (h : i ≠ j) : ({p i, q i} : Finset ι) ≠ {p j, q j} := by
    intro he
    have hi : p i ∈ ({p j, q j} : Finset ι) := he ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hi with h' | h'
    · exact h (hp h')
    · exact hpq _ _ (Finset.mem_singleton.1 h')
  have hpp' (i j j' : J) : ({p i, q i} : Finset ι) ≠ {p j, p j'} := by
    intro he
    have hi : q i ∈ ({p j, p j'} : Finset ι) := he ▸ by simp
    rcases Finset.mem_insert.1 hi with h' | h'
    · exact hpq _ _ h'.symm
    · exact hpq _ _ (Finset.mem_singleton.1 h').symm
  have hqq' (i j j' : J) : ({p i, q i} : Finset ι) ≠ {q j, q j'} := by
    intro he
    have hi : p i ∈ ({q j, q j'} : Finset ι) := he ▸ by simp
    rcases Finset.mem_insert.1 hi with h' | h'
    · exact hpq _ _ h'
    · exact hpq _ _ (Finset.mem_singleton.1 h')
  have hzc (i j : J') : z i (c j) = edgeChain k K (p i) (q i) (c j) := by
    simp only [z, Finsupp.add_apply, Finsupp.sub_apply]
    rw [hne (hpp' _ _ _), hne (hqq' _ _ _), hne (hpair j.2)]
    ring
  have hrank := rank_le_rank_homology_one (K := K) (Finsupp.linearCombination k z)
    (LinearMap.pi fun j ↦ Finsupp.lapply (c j)) ?_ ?_ ?_
  · rw [rank_finsupp_self'] at hrank
    have hJ : Cardinal.mk J' = Cardinal.mk J :=
      Cardinal.mk_compl_of_infinite {j₀} (by
        rw [Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk J))
    exact hJ ▸ hrank.trans_eq
      (orderedSimplicialHomologyIsoSingularHomology K k 1).toLinearEquiv.rank_eq
  · refine Finsupp.lhom_ext fun j a ↦ ?_
    simp [hz]
  · refine LinearMap.ext fun x ↦ funext fun j ↦ boundary_apply_eq_zero k (fun d hd ↦ ?_) x
    have h1 : d.1.1 ⊆ {p j, q j} := fun x hx ↦ by
      rcases hiso j d.1.1 d.1.2 (hd (Finset.mem_insert_self _ _)) (hd (by simp [c])) x hx
        with h | h <;>
        simp [h]
    have h2 := Finset.card_le_card h1
    rw [d.2, Finset.card_pair (hpq _ _)] at h2
    omega
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    ext j
    have h := congrFun hx j
    change (Finsupp.linearCombination k z x) (c j) = 0 at h
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j] at h
    · rw [Finsupp.smul_apply, hzc, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right (tupleChain_apply_ne_zero k (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [(hpq _ _).symm]) (image_pair _ _).symm)
    · intro i _ hij
      rw [Finsupp.smul_apply, hzc, hne (hpair fun h ↦ hij (Subtype.ext h).symm), smul_zero]
    · intro hj
      rw [Finsupp.notMem_support_iff.1 hj, zero_smul, Finsupp.zero_apply]

end TopComb
