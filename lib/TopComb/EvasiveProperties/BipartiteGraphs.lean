module

public import TopComb.Evasive.EdgeAction
public import TopComb.EvasiveProperties.OrbitSums
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.Fintype

/-!
# Monotone properties of bipartite graphs

A. C.-C. Yao, *Monotone bipartite graph properties are evasive*, SIAM J. Comput. 17 (1988).

Let `A` and `B` be finite sets. A property of bipartite graphs with the classes `A` and `B` is a set
of graphs on `A ⊕ B` without edges inside `A` or inside `B` that is invariant under isomorphisms
that map `A` to `A` and `B` to `B`. The possible questions are "is `{a, b}` an edge?" for `a` in `A`
and `b` in `B`. If the property is closed under the removal of edges, and some but not every graph
has it, then it is evasive: in the worst case one has to ask all `|A| |B|` questions.

For the proof a cyclic group acts transitively on `B`. The orbits on the pairs are the sets
`{a} × B`, and by the symmetry in `A` the unions of orbits in the property are those with at most
`r` orbits, for some `r`. If the property were not evasive, the alternating sum of the binomial
coefficients `|A|.choose i` over `i ≤ r` would be `0`, hence `r = |A|`.

* `univ_mem_of_not_isEvasiveFamily_prod`: the statement for families of subsets of `A × B` that are
  invariant under the permutations of `A` and under a group that acts transitively on `B` and has a
  normal `p`-subgroup with cyclic quotient;
* `BipartiteGraph A B`: the bipartite graphs with the classes `A` and `B`; they correspond to the
  sets of pairs (`BipartiteGraph.crossEquiv`);
* `IsBipartiteGraphProperty`, `IsEvasiveBipartiteGraphProperty`;
* `isEvasiveBipartiteGraphProperty`: the theorem of Yao.
-/

@[expose] public section

open Finset TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Smith

namespace TopComb.EvasiveProperties

/-! ### Skeleta of a simplex -/

section Skeleton

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Two finite sets with the same number of elements are related by a permutation. -/
theorem exists_perm_map_eq {S T : Finset A} (h : S.card = T.card) :
    ∃ σ : Equiv.Perm A, S.map σ.toEmbedding = T := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
  exact e.extendSubtype_mem x hx

open Classical in
/-- **Symmetric families with vanishing Euler characteristic.** If a family of subsets of a nonempty
finite set contains the empty set, contains with a set all its subsets, is invariant under all
permutations, and has as many members of even as of odd size, then it contains all subsets. -/
theorem univ_mem_of_sum_eq_zero {𝒮 : Set (Finset A)} (h : IsLowerSet 𝒮) (hempty : ∅ ∈ 𝒮)
    (hinv : ∀ σ : Equiv.Perm A, ∀ S ∈ 𝒮, S.map σ.toEmbedding ∈ 𝒮)
    (hsum : ∑ S : Finset A with S ∈ 𝒮, (-1 : ℤ) ^ S.card = 0) : univ ∈ 𝒮 := by
  by_contra huniv
  -- the family consists of the sets with at most `r` elements
  obtain ⟨R, hR, hmax⟩ := exists_max_image ({S : Finset A | S ∈ 𝒮} : Finset (Finset A)) card
    ⟨∅, by simpa using hempty⟩
  have hR := (mem_filter.1 hR).2
  have hmem : ∀ S : Finset A, S ∈ 𝒮 ↔ S.card ≤ R.card := fun S => by
    refine ⟨fun hS => hmax S (by simpa using hS), fun hS => ?_⟩
    obtain ⟨S', hS', hcard⟩ := exists_subset_card_eq hS
    obtain ⟨σ, rfl⟩ := exists_perm_map_eq hcard
    exact hinv σ _ (h hS' hR)
  have hlt : R.card < Fintype.card A := by
    by_contra hle
    exact huniv ((hmem univ).2 (by rw [card_univ]; exact not_lt.1 hle))
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card A = n + 1 := ⟨Fintype.card A - 1, by omega⟩
  have key : ∑ S : Finset A with S ∈ 𝒮, (-1 : ℤ) ^ S.card = (-1) ^ R.card * n.choose R.card := by
    rw [← Int.alternating_sum_range_choose_eq_choose,
      ← sum_fiberwise_of_maps_to (t := range (R.card + 1)) (g := card)
        fun S hS => mem_range.2 (Nat.lt_succ_of_le ((hmem S).1 (mem_filter.1 hS).2))]
    refine sum_congr rfl fun k hk => ?_
    have e : {S ∈ ({S : Finset A | S ∈ 𝒮} : Finset (Finset A)) | S.card = k} =
        powersetCard k univ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, hmem]
      exact and_iff_right_of_imp fun h => h ▸ Nat.le_of_lt_succ (mem_range.1 hk)
    rw [e, sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2], sum_const,
      card_powersetCard, card_univ, hn, nsmul_eq_mul, mul_comm]
  rw [key] at hsum
  have hpos : 0 < n.choose R.card := Nat.choose_pos (by omega)
  rcases mul_eq_zero.1 hsum with h0 | h0
  · exact pow_ne_zero _ (by decide) h0
  · exact hpos.ne' (by exact_mod_cast h0)

end Skeleton

/-! ### Families of pairs -/

section Pairs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {𝒜 : Set (Finset (A × B))}

/-- **Families of subsets of a product.** Let `𝒜` be a nonempty family of subsets of `A × B` that
contains with a set all its subsets and is invariant under all permutations of `A`. Let `G` be a
finite group with a normal `p`-subgroup `H` such that `G/H` is cyclic, for instance a cyclic group,
that acts transitively on `B`, and let `𝒜` be invariant under `G`. If `𝒜` is not evasive, then it
contains all subsets. -/
theorem univ_mem_of_not_isEvasiveFamily_prod [Nonempty A] [Nonempty B] {G : Type} [Group G]
    [Finite G] [MulAction G B] [MulAction.IsPretransitive G B] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] (h : IsLowerSet 𝒜)
    (hne : 𝒜.Nonempty)
    (hA : ∀ σ : Equiv.Perm A, ∀ S ∈ 𝒜, S.map (σ.prodCongr (Equiv.refl B)).toEmbedding ∈ 𝒜)
    (hB : ∀ g : G, ∀ S ∈ 𝒜,
      S.map ((Equiv.refl A).prodCongr (MulAction.toPerm g : Equiv.Perm B)).toEmbedding ∈ 𝒜)
    (hev : ¬IsEvasiveFamily 𝒜) : univ ∈ 𝒜 := by
  classical
  let _ : MulAction G (A × B) :=
    { smul := fun g x => (x.1, g • x.2)
      one_smul := fun x => Prod.ext rfl (one_smul G x.2)
      mul_smul := fun g h x => Prod.ext rfl (mul_smul g h x.2) }
  have hsum := sum_orbitUnion_eq_zero h hne hev (fun g S hS => hB g S hS) H hH
    (q := (Prod.fst : A × B → A)) Prod.fst_surjective fun x y => by
      constructor
      · intro hxy
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x.2 y.2
        exact ⟨g, Prod.ext hxy hg⟩
      · rintro ⟨g, rfl⟩
        rfl
  have key := univ_mem_of_sum_eq_zero (𝒮 := {T : Finset A | orbitUnion Prod.fst T ∈ 𝒜})
    (fun S T hTS hS => h (fun x hx => mem_orbitUnion.2 (hTS (mem_orbitUnion.1 hx))) hS)
    (by
      obtain ⟨S, hS⟩ := hne
      change orbitUnion _ ∅ ∈ 𝒜
      rw [orbitUnion_empty]
      exact h (empty_subset S) hS)
    (fun σ T hT => by
      have h1 := hA σ _ hT
      change orbitUnion Prod.fst _ ∈ 𝒜
      convert h1
      ext ⟨a, b⟩
      simp only [mem_orbitUnion, mem_map_equiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
      rfl) (by convert hsum)
  rw [← orbitUnion_univ (q := (Prod.fst : A × B → A))]
  exact key

end Pairs

/-! ### Bipartite graphs -/

section Bipartite

variable {A B : Type*}

/-- **Bipartite graphs with the classes `A` and `B`**: the graphs on `A ⊕ B` without edges inside
`A` or inside `B`. -/
abbrev BipartiteGraph (A B : Type*) : Type _ :=
  {G : SimpleGraph (A ⊕ B) // G ≤ completeBipartiteGraph A B}

namespace BipartiteGraph

/-- The set of the pairs `(a, b)` such that `{a, b}` is an edge of `G`. It contains the information
that the questions "is `{a, b}` an edge of `G`?" give. -/
def crossOracle (G : BipartiteGraph A B) : Set (A × B) :=
  {x | G.1.Adj (.inl x.1) (.inr x.2)}

@[simp]
theorem mem_crossOracle {G : BipartiteGraph A B} {a : A} {b : B} :
    (a, b) ∈ G.crossOracle ↔ G.1.Adj (.inl a) (.inr b) := Iff.rfl

/-- The bipartite graph whose edges are the pairs in `S`. -/
def ofPairs (S : Set (A × B)) : BipartiteGraph A B where
  val :=
    { Adj := fun x y => match x, y with
        | .inl a, .inr b => (a, b) ∈ S
        | .inr b, .inl a => (a, b) ∈ S
        | _, _ => False
      symm := ⟨by
        rintro (a | b) (a' | b') h
        exacts [h, h, h, h]⟩
      loopless := ⟨by rintro (a | b) h <;> exact h⟩ }
  property := by
    rintro (a | b) (a' | b') h
    · exact h.elim
    · simp
    · simp
    · exact h.elim

@[simp]
theorem crossOracle_ofPairs (S : Set (A × B)) : (ofPairs S).crossOracle = S := rfl

theorem not_adj_inl {G : BipartiteGraph A B} {a a' : A} : ¬G.1.Adj (.inl a) (.inl a') :=
  fun h => by simpa using G.2 h

theorem not_adj_inr {G : BipartiteGraph A B} {b b' : B} : ¬G.1.Adj (.inr b) (.inr b') :=
  fun h => by simpa using G.2 h

theorem le_iff {G H : BipartiteGraph A B} : G ≤ H ↔ G.crossOracle ⊆ H.crossOracle := by
  constructor
  · rintro h ⟨a, b⟩ hx
    exact h hx
  · rintro h (a | b) (a' | b') hx
    · exact (not_adj_inl hx).elim
    · exact h (a := (a, b')) hx
    · exact (h (a := (a', b)) hx.symm).symm
    · exact (not_adj_inr hx).elim

/-- Bipartite graphs with the classes `A` and `B` correspond to the subsets of `A × B`. -/
def crossEquiv (A B : Type*) : BipartiteGraph A B ≃o Set (A × B) where
  toFun := crossOracle
  invFun := ofPairs
  left_inv _ := le_antisymm (le_iff.2 subset_rfl) (le_iff.2 subset_rfl)
  right_inv _ := rfl
  map_rel_iff' := le_iff.symm

@[simp]
theorem ofPairs_crossOracle (G : BipartiteGraph A B) : ofPairs G.crossOracle = G :=
  (crossEquiv A B).symm_apply_apply G

end BipartiteGraph

open BipartiteGraph

/-- A **property of bipartite graphs** with the classes `A` and `B`: a set of such graphs that
contains with a graph all graphs that are isomorphic to it by an isomorphism that preserves the two
classes. -/
def IsBipartiteGraphProperty (𝒢 : Set (BipartiteGraph A B)) : Prop :=
  ∀ ⦃G H : BipartiteGraph A B⦄, (∃ f : G.1 ≃g H.1, (∀ a, (f (.inl a)).isLeft) ∧
    ∀ b, (f (.inr b)).isRight) → G ∈ 𝒢 → H ∈ 𝒢

/-- A set of bipartite graphs is a property of bipartite graphs if and only if it is invariant under
all pairs of permutations of the two classes. -/
theorem isBipartiteGraphProperty_iff_perm {𝒢 : Set (BipartiteGraph A B)} :
    IsBipartiteGraphProperty 𝒢 ↔ ∀ (σ : Equiv.Perm A) (τ : Equiv.Perm B), ∀ S : Set (A × B),
      ofPairs S ∈ 𝒢 → ofPairs (σ.prodCongr τ '' S) ∈ 𝒢 := by
  constructor
  · intro h σ τ S hS
    refine h ⟨⟨σ.sumCongr τ, ?_⟩, fun a => rfl, fun b => rfl⟩ hS
    rintro (a | b) (a' | b')
    · exact iff_of_false (fun h => h) fun h => h
    · exact (σ.prodCongr τ).injective.mem_set_image (a := (a, b'))
    · exact (σ.prodCongr τ).injective.mem_set_image (a := (a', b))
    · exact iff_of_false (fun h => h) fun h => h
  · rintro h G H ⟨f, hA, hB⟩ hG
    have hA' : ∀ a : A, (f.symm (.inl a)).isLeft := fun a => by
      rcases hx : f.symm (.inl a) with a' | b'
      · rfl
      · have h1 := hB b'
        rw [← hx, f.apply_symm_apply] at h1
        exact h1
    have hB' : ∀ b : B, (f.symm (.inr b)).isRight := fun b => by
      rcases hx : f.symm (.inr b) with a' | b'
      · have h1 := hA a'
        rw [← hx, f.apply_symm_apply] at h1
        exact h1
      · rfl
    let σ : Equiv.Perm A :=
      { toFun := fun a => (f (.inl a)).getLeft (hA a)
        invFun := fun a => (f.symm (.inl a)).getLeft (hA' a)
        left_inv := fun a => Sum.inl_injective (β := B) (by simp)
        right_inv := fun a => Sum.inl_injective (β := B) (by simp) }
    let τ : Equiv.Perm B :=
      { toFun := fun b => (f (.inr b)).getRight (hB b)
        invFun := fun b => (f.symm (.inr b)).getRight (hB' b)
        left_inv := fun a => Sum.inr_injective (α := A) (by simp)
        right_inv := fun a => Sum.inr_injective (α := A) (by simp) }
    have hσ : ∀ a, f (.inl a) = .inl (σ a) := fun a => (Sum.inl_getLeft _ _).symm
    have hτ : ∀ b, f (.inr b) = .inr (τ b) := fun b => (Sum.inr_getRight _ _).symm
    have key := h σ τ G.crossOracle (by rwa [ofPairs_crossOracle])
    convert key
    refine (ofPairs_crossOracle H).symm.trans (congrArg ofPairs ?_)
    ext ⟨a, b⟩
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := τ.surjective b
    refine Iff.trans ?_ ((σ.prodCongr τ).injective.mem_set_image (a := (a, b))).symm
    change H.1.Adj (.inl (σ a)) (.inr (τ b)) ↔ G.1.Adj (.inl a) (.inr b)
    rw [← hσ, ← hτ, f.map_adj_iff]

/-- **Evasive properties of bipartite graphs**: every strategy that decides by questions "is
`{a, b}` an edge of `G`?", for `a` in `A` and `b` in `B`, whether a bipartite graph `G` with the
classes `A` and `B` belongs to `𝒢` has to ask, in the worst case, about all pairs. -/
abbrev IsEvasiveBipartiteGraphProperty (𝒢 : Set (BipartiteGraph A B)) : Prop :=
  IsEvasiveProblem crossOracle 𝒢

/-- **Monotone properties of bipartite graphs are evasive** (A. C.-C. Yao). Let `A` and `B` be
finite sets, and let `𝒢` be a property of bipartite graphs with the classes `A` and `B` that is
closed under the removal of edges. If some but not every graph belongs to `𝒢`, then `𝒢` is
evasive. -/
theorem isEvasiveBipartiteGraphProperty [Finite A] [Finite B] {𝒢 : Set (BipartiteGraph A B)}
    (h𝒢 : IsBipartiteGraphProperty 𝒢) (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty)
    (huniv : 𝒢 ≠ Set.univ) : IsEvasiveBipartiteGraphProperty 𝒢 := by
  classical
  have hsub : IsEmpty (A × B) → False := fun hAB => by
    obtain ⟨G, hG⟩ := hne
    refine huniv (Set.eq_univ_of_forall fun H => ?_)
    rwa [show H = G from (crossEquiv A B).injective (Set.ext fun x => hAB.elim x)]
  have hAB : Nonempty (A × B) := not_isEmpty_iff.1 hsub
  obtain ⟨hA, hB⟩ := nonempty_prod.1 hAB
  obtain ⟨m, ⟨eA⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨n, ⟨eB⟩⟩ := Finite.exists_equiv_fin B
  have : NeZero n := ⟨by rintro rfl; exact (eB hB.some).elim0⟩
  have : NeZero m := ⟨by rintro rfl; exact (eA hA.some).elim0⟩
  let E : Fin m × ZMod n ≃ A × B := (eA.symm).prodCongr ((ZMod.finEquiv n).symm.toEquiv.trans
    eB.symm)
  let F : Finset (Fin m × ZMod n) → BipartiteGraph A B := fun S => ofPairs (E '' (S : Set _))
  have hF : Function.Surjective F := fun G => by
    refine ⟨(Set.toFinite (E ⁻¹' G.crossOracle)).toFinset, ?_⟩
    change ofPairs _ = G
    rw [Set.Finite.coe_toFinset, E.image_preimage]
    exact ofPairs_crossOracle G
  have hmono : ∀ {S T : Finset (Fin m × ZMod n)}, S ⊆ T → F S ≤ F T := fun hST =>
    le_iff.2 (Set.image_mono (coe_subset.2 hST))
  have hperm := isBipartiteGraphProperty_iff_perm.1 h𝒢
  have hinv : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (ZMod n)), ∀ S ∈ F ⁻¹' 𝒢,
      S.map (σ.prodCongr τ).toEmbedding ∈ F ⁻¹' 𝒢 := fun σ τ S hS => by
    have h1 := hperm (eA.permCongr.symm σ)
      (((ZMod.finEquiv n).symm.toEquiv.trans eB.symm).permCongr τ) _ hS
    change ofPairs _ ∈ 𝒢
    convert h1 using 2
    rw [coe_map, ← Set.image_comp, ← Set.image_comp]
    refine Set.image_congr fun x _ => ?_
    obtain ⟨a, b⟩ := x
    simp [E, Equiv.permCongr_apply]
  by_contra hev
  have hev' : ¬IsEvasiveFamily (F ⁻¹' 𝒢) := by
    rw [IsEvasiveBipartiteGraphProperty, ← isEvasiveProblem_preimage_iff hF,
      ← isEvasiveProblem_preimage_equiv_iff E] at hev
    convert hev using 2
    funext S
    exact (E.preimage_image _).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (Multiplicative (ZMod n) ⧸ (⊥ : Subgroup (Multiplicative (ZMod n)))) :=
    isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)
  have key := univ_mem_of_not_isEvasiveFamily_prod (G := Multiplicative (ZMod n)) (p := 2)
    (𝒜 := F ⁻¹' 𝒢) ⊥ (IsPGroup.of_bot) (fun S T hTS hS => h (hmono hTS) hS)
    (hne.preimage hF) (fun σ => hinv σ _) (fun g => hinv _ _) hev'
  refine huniv (Set.eq_univ_of_forall fun G => ?_)
  obtain ⟨S, rfl⟩ := hF G
  exact h (hmono (subset_univ S)) key

/-- **Evasive monotone properties of bipartite graphs**: if both classes are nonempty and finite,
then a property of bipartite graphs that is closed under the removal of edges is evasive if and only
if some but not every graph has it. -/
theorem isEvasiveBipartiteGraphProperty_iff [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    {𝒢 : Set (BipartiteGraph A B)} (h𝒢 : IsBipartiteGraphProperty 𝒢) (h : IsLowerSet 𝒢) :
    IsEvasiveBipartiteGraphProperty 𝒢 ↔ 𝒢 ≠ ∅ ∧ 𝒢 ≠ Set.univ := by
  refine ⟨fun hev => ?_, fun ⟨h0, h1⟩ =>
    isEvasiveBipartiteGraphProperty h𝒢 h (Set.nonempty_iff_ne_empty.2 h0) h1⟩
  by_contra hcon
  exact (decidedWithin_zero.2 (or_iff_not_and_not.2 hcon)).not_isEvasiveProblem Nat.card_pos hev

end Bipartite

end TopComb.EvasiveProperties
