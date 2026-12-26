module

public import TopComb.SubgroupComplexes.ComplementMatching
public import TopComb.AcyclicCat.HallTheorem
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.OrderIsoNat

/-!
# The subgroup lattice of a finite solvable group

Let `G` be a finite solvable group with a chief series `1 = N₀ < N₁ < ⋯ < N_c = G`, that is, all
`Nᵢ` are normal in `G` and there is no normal subgroup of `G` strictly between `Nᵢ` and `Nᵢ₊₁`. Let
`mᵢ` be the number of the complements of the chief factor `Nᵢ₊₁ / Nᵢ` in `G / Nᵢ`, that is, of the
subgroups `K ≥ Nᵢ` with `K Nᵢ₊₁ = G` and `K ∩ Nᵢ₊₁ = Nᵢ`.

* `TopComb.SubgroupComplexes.IsChiefSeries`, `TopComb.SubgroupComplexes.exists_isChiefSeries`: chief
  series, and their existence for finite groups.
* `TopComb.SubgroupComplexes.complementCount`: the number of the complements of a chief factor.
* `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_subgroupLattice`: **the order
  complex of the proper part of the subgroup lattice of `G` is a wedge of `m₀ m₁ ⋯ m_{c-1}` spheres
  of dimension `c - 2`** (Kratzer and Thévenaz).
* `TopComb.SubgroupComplexes.mu_bot_top_subgroup`: **the Möbius number of the subgroup lattice** is
  `μ(1, G) = (-1) ^ c m₀ m₁ ⋯ m_{c-1}`.

## References

* C. Kratzer, J. Thévenaz, *Type d'homotopie des treillis et treillis des sous-groupes d'un groupe
  fini*, Comment. Math. Helv. 60 (1985), 85–106.
* M. L. Wachs, *Poset topology: tools and applications*, in: Geometric Combinatorics, IAS/Park City
  Math. Ser. 13, Amer. Math. Soc., 2007, 497–615.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap commutatorElement

namespace TopComb.SubgroupComplexes

variable {G : Type*} [Group G]

/-! ### Chief series -/

/-- The first `c + 1` members of the sequence `N` form a chief series
`1 = N 0 < N 1 < ⋯ < N c = G`: they are normal subgroups of `G`, and there is no normal subgroup of
`G` strictly between consecutive members. -/
structure IsChiefSeries (N : ℕ → Subgroup G) (c : ℕ) : Prop where
  /-- The members are normal subgroups. -/
  normal : ∀ i ≤ c, (N i).Normal
  /-- The series starts with the trivial subgroup. -/
  zero : N 0 = ⊥
  /-- The series ends with the group. -/
  last : N c = ⊤
  /-- The series is strictly increasing. -/
  lt : ∀ i < c, N i < N (i + 1)
  /-- There is no normal subgroup strictly between consecutive members. -/
  eq_or_eq : ∀ i < c, ∀ M : Subgroup G, M.Normal → N i ≤ M → M ≤ N (i + 1) →
    M = N i ∨ M = N (i + 1)

/-- Every finite group has a chief series. -/
theorem exists_isChiefSeries (G : Type*) [Group G] [Finite G] :
    ∃ (N : ℕ → Subgroup G) (c : ℕ), IsChiefSeries N c := by
  let b : {N : Subgroup G // N.Normal} := ⟨⊥, inferInstance⟩
  let t : {N : Subgroup G // N.Normal} := ⟨⊤, inferInstance⟩
  obtain ⟨a, h₀, c, hc, h⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le
    (show b ≤ t from (bot_le : (⊥ : Subgroup G) ≤ ⊤))
  refine ⟨fun i => (a i).1, c, fun i _ => (a i).2, congrArg Subtype.val h₀,
    congrArg Subtype.val hc, fun i hi => (h i hi).lt, fun i hi M hM h₁ h₂ => ?_⟩
  rcases (h i hi).eq_or_eq (c := ⟨M, hM⟩) h₁ h₂ with e | e
  exacts [.inl (congrArg Subtype.val e), .inr (congrArg Subtype.val e)]

/-- The number of the subgroups `K ≥ A` with `K ⊔ B = G` and `K ⊓ B = A`. For normal subgroups
`A ≤ B` of `G` this is the number of the complements of `B / A` in `G / A`. -/
noncomputable def complementCount (A B : Subgroup G) : ℕ :=
  Nat.card {K : Subgroup G // A ≤ K ∧ K ⊔ B = ⊤ ∧ K ⊓ B = A}

/-- A chief factor of a solvable group is abelian: `[B, B] ≤ A` for normal subgroups `A < B` without
normal subgroups strictly between them. -/
theorem commutator_le_of_isChiefFactor [Group.IsSolvable G] {A B : Subgroup G} [hA : A.Normal]
    [B.Normal] (hlt : A < B)
    (h : ∀ M : Subgroup G, M.Normal → A ≤ M → M ≤ B → M = A ∨ M = B) : ⁅B, B⁆ ≤ A := by
  rcases h (⁅B, B⁆ ⊔ A) inferInstance le_sup_right
    (sup_le (Subgroup.commutator_le_right B B) hlt.le) with e | e
  · exact sup_eq_right.1 e
  · exfalso
    let q := QuotientGroup.mk' A
    have hq : ⁅B.map q, B.map q⁆ = B.map q := by
      rw [← Subgroup.map_commutator]
      conv_rhs => rw [← e, Subgroup.map_sup, (Subgroup.map_eq_bot_iff A).2
        (QuotientGroup.ker_mk' A).ge, sup_bot_eq]
    have hne : B.map q ≠ ⊥ := fun h' => hlt.not_ge
      (((Subgroup.map_eq_bot_iff B).1 h').trans (QuotientGroup.ker_mk' A).le)
    exact (Group.IsSolvable.commutator_lt_of_ne_bot hne).ne hq

/-- Let `A < B` be normal subgroups of a solvable group `G` without normal subgroups strictly
between them. A proper subgroup `H ≥ A` with `H B = G` satisfies `H ∩ B = A`. -/
theorem inf_eq_of_sup_eq_top [Group.IsSolvable G] {A B : Subgroup G} [A.Normal]
    [hB : B.Normal] (hlt : A < B)
    (h : ∀ M : Subgroup G, M.Normal → A ≤ M → M ≤ B → M = A ∨ M = B) {H : Subgroup G}
    (hAH : A ≤ H) (hHB : H ⊔ B = ⊤) (hH : H ≠ ⊤) : H ⊓ B = A := by
  have hn : (H ⊓ B).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, hk, b, hb, rfl⟩ :=
      Subgroup.mem_sup_of_normal_right.1 (hHB ▸ Subgroup.mem_top g : g ∈ H ⊔ B)
    have hb' : b * x * b⁻¹ ∈ H := by
      have hc : ⁅b, x⁆ ∈ H := hAH (commutator_le_of_isChiefFactor hlt h
        (Subgroup.commutator_mem_commutator hb hx.2))
      have := H.mul_mem hc hx.1
      rwa [commutatorElement_def, inv_mul_cancel_right] at this
    refine ⟨?_, hB.conj_mem x hx.2 _⟩
    have := H.mul_mem (H.mul_mem hk hb') (H.inv_mem hk)
    rwa [show k * (b * x * b⁻¹) * k⁻¹ = k * b * x * (k * b)⁻¹ by group] at this
  rcases h _ hn (le_inf hAH hlt.le) inf_le_right with e | e
  · exact e
  · exact (hH (by rwa [sup_eq_left.2 (inf_eq_right.1 e)] at hHB)).elim

/-- The modular law for a normal subgroup `B`: `(X ⊔ B) ⊓ Y = X ⊔ (B ⊓ Y)` for `X ≤ Y`. -/
theorem sup_inf_le_of_normal {B X Y : Subgroup G} [B.Normal] (hXY : X ≤ Y) :
    (X ⊔ B) ⊓ Y ≤ X ⊔ B ⊓ Y := by
  rintro _ ⟨hg, hY⟩
  obtain ⟨x, hx, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact Subgroup.mul_mem_sup hx ⟨hb, (Y.mul_mem_cancel_left (hXY hx)).1 hY⟩

/-- The modular law for a normal subgroup `B`: `(X ⊔ B) ⊓ Y = (X ⊓ Y) ⊔ B` for `B ≤ Y`. -/
theorem sup_inf_le_of_normal_of_le {B X Y : Subgroup G} [B.Normal] (hBY : B ≤ Y) :
    (X ⊔ B) ⊓ Y ≤ X ⊓ Y ⊔ B := by
  rintro _ ⟨hg, hY⟩
  obtain ⟨x, hx, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  exact Subgroup.mul_mem_sup ⟨hx, (Y.mul_mem_cancel_right (hBY hb)).1 hY⟩ hb

/-! ### The proper part of the subgroup lattice -/

/-- The acyclic matching for the subgroup lattice of a finite solvable group with a chief series of
length `n + 1`. -/
theorem hasSpherePosetMatching_subgroupLattice [Finite G] [Group.IsSolvable G]
    {N : ℕ → Subgroup G} {n : ℕ} (hN : IsChiefSeries N (n + 1)) :
    HasSpherePosetMatching (Set.Ioo (⊥ : Subgroup G) ⊤) n
      (∏ i ∈ Finset.range (n + 1), complementCount (N i) (N (i + 1))) := by
  have h := HasSpherePosetMatching.of_chain n N hN.last (fun i hi => hN.lt i (by omega))
    (fun i hi H h₁ h₂ h₃ => by
      have := hN.normal i (by omega)
      have := hN.normal (i + 1) (by omega)
      exact inf_eq_of_sup_eq_top (hN.lt i (by omega)) (hN.eq_or_eq i (by omega)) h₁ h₂ h₃)
    (fun i hi X Y _ hXY => by
      have := hN.normal (i + 1) (by omega)
      exact sup_inf_le_of_normal hXY)
    fun i hi X Y _ hBY => by
      have := hN.normal (i + 1) (by omega)
      exact sup_inf_le_of_normal_of_le hBY
  rw [hN.zero] at h
  exact h

/-- **The homotopy type of the subgroup lattice of a finite solvable group** (C. Kratzer,
J. Thévenaz, *Type d'homotopie des treillis et treillis des sous-groupes d'un groupe fini*, 1985).
Let `1 = N₀ < N₁ < ⋯ < N_{n+2} = G` be a chief series of a finite solvable group `G`. Then the order
complex of the poset of the subgroups different from `1` and `G` is homotopy equivalent to a wedge
of spheres of dimension `n`, whose number is the product of the numbers of the complements of the
chief factors. -/
theorem nonempty_homotopyEquiv_sphereBouquet_subgroupLattice {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] {N : ℕ → Subgroup G} {n : ℕ} (hN : IsChiefSeries N (n + 2)) :
    Nonempty ((orderComplex (Set.Ioo (⊥ : Subgroup G) ⊤)).Realization ≃ₕ TopCat.sphereBouquet
      (∏ i ∈ Finset.range (n + 2), complementCount (N i) (N (i + 1))) n) :=
  (hasSpherePosetMatching_subgroupLattice hN).nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)

/-- The subgroup lattice of a finite solvable group with a chief factor that has no complement: the
order complex of the proper part is contractible. -/
theorem contractibleSpace_subgroupLattice {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] {N : ℕ → Subgroup G} {c i : ℕ} (hN : IsChiefSeries N c) (hi : i < c)
    (h : complementCount (N i) (N (i + 1)) = 0) :
    ContractibleSpace (orderComplex (Set.Ioo (⊥ : Subgroup G) ⊤)).Realization := by
  obtain _ | _ | n := c
  · omega
  · obtain rfl : i = 0 := by omega
    have := (hasSpherePosetMatching_subgroupLattice hN).2
    rw [zero_add, Finset.prod_range_one, h] at this
    exact absurd this (by omega)
  · have := hasSpherePosetMatching_subgroupLattice hN
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hi) h] at this
    exact this.contractibleSpace (Set.toFinite _)

/-- **The Möbius number of a finite solvable group** (C. Kratzer, J. Thévenaz, 1985): for a chief
series `1 = N₀ < N₁ < ⋯ < N_c = G` the Möbius function of the subgroup lattice satisfies
`μ(1, G) = (-1) ^ c m₀ m₁ ⋯ m_{c-1}`, where `mᵢ` is the number of the complements of the chief
factor `Nᵢ₊₁ / Nᵢ` in `G / Nᵢ`. -/
theorem mu_bot_top_subgroup {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    [DecidableEq (Subgroup G)] [LocallyFiniteOrder (Subgroup G)] {N : ℕ → Subgroup G} {c : ℕ}
    (hN : IsChiefSeries N c) : IncidenceAlgebra.mu ℤ (⊥ : Subgroup G) ⊤ =
      (-1) ^ c * ∏ i ∈ Finset.range c, (complementCount (N i) (N (i + 1)) : ℤ) := by
  cases c with
  | zero =>
    rw [← hN.last, hN.zero]
    simp
  | succ n =>
    have hlt : (⊥ : Subgroup G) < ⊤ := by
      rw [← hN.zero]
      exact (hN.lt 0 (by omega)).trans_le le_top
    rw [AcyclicCat.mu_eq_reducedEulerChar ℤ hlt, Int.cast_id,
      (hasSpherePosetMatching_subgroupLattice hN).reducedEulerChar_eq (Set.toFinite _)]
    push_cast
    rfl

end TopComb.SubgroupComplexes
