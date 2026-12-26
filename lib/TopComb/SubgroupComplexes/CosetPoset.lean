module

public import TopComb.SubgroupComplexes.SubgroupLattice
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Coset.Card

/-!
# The coset poset of a finite group

The coset poset of a group `G` is the poset of the cosets `x H` of the proper subgroups `H` of `G`,
ordered by inclusion. More generally `TopComb.SubgroupComplexes.properCosets A` is the set of the
cosets of the proper subgroups that contain `A`, a subset of `Set G`; the coset poset is
`properCosets ⊥`.

* `TopComb.SubgroupComplexes.reducedEulerChar_properCosets`: **the reduced Euler characteristic** of
  the coset poset of a finite group is `-∑ H, μ(H, G) |G : H|`. This number is `-P(G, -1)` for the
  probabilistic zeta function `P(G, s) = ∑ H, μ(H, G) |G : H| ^ (-s)`
  (`TopComb.SubgroupComplexes.reducedEulerChar_properCosets_eq_zetaSum`).
* `TopComb.SubgroupComplexes.natCard_generating`: P. Hall's formula for the number of the `k`-tuples
  that generate `G`, and `TopComb.SubgroupComplexes.zetaSum_natCast`: for a natural number `k` the
  value `P(G, k)` is the probability that `k` random elements generate `G`.
* `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_properCosets`: **the coset poset
  of a finite solvable group is a wedge of spheres** of dimension `d - 1`, where `d` is the number of
  the complemented chief factors of a chief series, and the number of the spheres is the product of
  the numbers `mᵢ qᵢ - 1` for these chief factors, where `qᵢ` is the order of the chief factor and
  `mᵢ` the number of its complements.

## References

* K. S. Brown, *The coset poset and probabilistic zeta function of a finite group*, J. Algebra 225
  (2000), 989–1012.
* P. Hall, *The Eulerian functions of a group*, Quart. J. Math. 7 (1936), 134–151.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap Pointwise

namespace TopComb.SubgroupComplexes

variable {G : Type*} [Group G]

/-! ### Cosets as sets -/

theorem smul_coe_eq_of_mem {x y : G} {K : Subgroup G} (h : x ∈ y • (K : Set G)) :
    y • (K : Set G) = x • (K : Set G) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ((mul_smul y k (K : Set G)).trans (congrArg (y • ·) (smul_coe_set hk))).symm

theorem mem_smul_coe_self (x : G) (K : Subgroup G) : x ∈ x • (K : Set G) :=
  ⟨1, K.one_mem, mul_one x⟩

theorem smul_coe_subset_smul_coe_iff {x : G} {H K : Subgroup G} :
    x • (H : Set G) ⊆ x • (K : Set G) ↔ H ≤ K :=
  Set.smul_set_subset_smul_set_iff

/-- The subgroup is determined by the coset. -/
theorem eq_of_smul_coe_eq {x y : G} {H K : Subgroup G} (h : x • (H : Set G) = y • (K : Set G)) :
    H = K := by
  have hx : x ∈ y • (K : Set G) := by
    rw [← h]
    exact mem_smul_coe_self x H
  rw [smul_coe_eq_of_mem hx] at h
  exact SetLike.coe_injective (smul_left_cancel x h)

theorem smul_coe_mul_coe (x : G) (H B : Subgroup G) [B.Normal] :
    x • (H : Set G) * (B : Set G) = x • ((H ⊔ B : Subgroup G) : Set G) := by
  rw [smul_mul_assoc, Subgroup.mul_normal]

theorem smul_coe_inter_smul_coe (x : G) (H K : Subgroup G) :
    x • (H : Set G) ∩ x • (K : Set G) = x • ((H ⊓ K : Subgroup G) : Set G) := by
  rw [Subgroup.coe_inf, Set.smul_set_inter]

/-- The cosets of the members of a set `𝓗` of subgroups correspond to the pairs of a member `H` and
an element of `G ⧸ H`. -/
noncomputable def cosetsEquiv (𝓗 : Set (Subgroup G)) :
    (Σ H : 𝓗, G ⧸ H.1) ≃ {S : Set G // ∃ (x : G) (H : Subgroup G), H ∈ 𝓗 ∧ S = x • (H : Set G)} :=
  Equiv.ofBijective (fun p => ⟨p.2.out • (p.1.1 : Set G), p.2.out, p.1.1, p.1.2, rfl⟩) <| by
    constructor
    · rintro ⟨⟨H, hH⟩, q⟩ ⟨⟨K, hK⟩, r⟩ h
      have h : q.out • (H : Set G) = r.out • (K : Set G) := congrArg Subtype.val h
      obtain rfl := eq_of_smul_coe_eq h
      have hq : r.out ∈ q.out • (H : Set G) := h ▸ mem_smul_coe_self _ _
      obtain rfl : q = r := by
        rw [← q.out_eq', ← r.out_eq']
        exact QuotientGroup.eq.2 (Set.mem_smul_set_iff_inv_smul_mem.1 hq)
      rfl
    · rintro ⟨_, x, H, hH, rfl⟩
      refine ⟨⟨⟨H, hH⟩, (x : G ⧸ H)⟩, Subtype.ext ?_⟩
      refine smul_coe_eq_of_mem (Set.mem_smul_set_iff_inv_smul_mem.2 ?_)
      exact QuotientGroup.eq.1 (Quotient.out_eq' (x : G ⧸ H))

/-- The cosets of the proper subgroups that contain `A`. For `A = ⊥` this is the coset poset of
`G`. -/
def properCosets (A : Subgroup G) : Set (Set G) :=
  {S | ∃ (x : G) (H : Subgroup G), A ≤ H ∧ H ≠ ⊤ ∧ S = x • (H : Set G)}

theorem mem_properCosets {A : Subgroup G} {S : Set G} : S ∈ properCosets A ↔
    ∃ (x : G) (H : Subgroup G), A ≤ H ∧ H ≠ ⊤ ∧ S = x • (H : Set G) := Iff.rfl

theorem properCosets_top : properCosets (⊤ : Subgroup G) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, h', _⟩ => h' (top_unique h)

/-! ### The Euler characteristic -/

section EulerCharacteristic

open Finset in
/-- **The reduced Euler characteristic of the coset poset** (K. S. Brown, *The coset poset and
probabilistic zeta function of a finite group*, 2000): for a finite group `G` it is
`-∑ H, μ(H, G) |G : H|`, where `μ` is the Möbius function of the subgroup lattice. -/
theorem reducedEulerChar_properCosets {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    [DecidableEq (Subgroup G)] [LocallyFiniteOrder (Subgroup G)] :
    (orderComplex (properCosets (⊥ : Subgroup G))).reducedEulerChar =
      -∑ H : Subgroup G, IncidenceAlgebra.mu ℤ H ⊤ * H.index := by
  classical
  -- the poset of all cosets and the empty set
  let 𝒞 : Set (Set G) := {S | ∃ (x : G) (H : Subgroup G), H ∈ Set.univ ∧ S = x • (H : Set G)}
  let Q : Type := {S : Set G // S = ∅ ∨ S ∈ 𝒞}
  have := Fintype.ofFinite Q
  let _ : LocallyFiniteOrder Q := Fintype.toLocallyFiniteOrder
  let b : Q := ⟨∅, .inl rfl⟩
  let c (x : G) (H : Subgroup G) : Q := ⟨x • (H : Set G), .inr ⟨x, H, trivial, rfl⟩⟩
  let t : Q := c 1 ⊤
  have ht (S : Q) : S ≤ t := fun x _ => ⟨x, trivial, one_mul x⟩
  have hbS (S : Q) : b ≤ S := Set.empty_subset _
  have hbc (x : G) (H : Subgroup G) : b < c x H :=
    lt_of_le_of_ne (hbS _) fun h => (Set.eq_empty_iff_forall_notMem.1
      (congrArg Subtype.val h).symm) x (mem_smul_coe_self x H)
  have hctop (x : G) : c x ⊤ = t := le_antisymm (ht _) fun y _ => ⟨x⁻¹ * y, trivial, by simp⟩
  have hmu (x : G) (H : Subgroup G) : IncidenceAlgebra.mu ℤ (c x H) t =
      IncidenceAlgebra.mu ℤ H ⊤ := by
    rcases eq_or_ne H ⊤ with rfl | hH
    · rw [hctop, IncidenceAlgebra.mu_self, IncidenceAlgebra.mu_self]
    · have hlt : c x H < t := lt_of_le_of_ne (ht _) fun h =>
        hH (eq_of_smul_coe_eq (congrArg Subtype.val h))
      have hmono (K K' : Subgroup G) : c x K ≤ c x K' ↔ K ≤ K' := smul_coe_subset_smul_coe_iff
      have hmono' (K K' : Subgroup G) : c x K < c x K' ↔ K < K' :=
        lt_iff_lt_of_le_iff_le' (hmono _ _) (hmono _ _)
      rw [AcyclicCat.mu_eq_reducedEulerChar ℤ hlt,
        AcyclicCat.mu_eq_reducedEulerChar ℤ (lt_top_iff_ne_top.2 hH)]
      refine congrArg _ (AcyclicCat.reducedEulerChar_orderComplex_congr ?_).symm
      let f : Set.Ioo H ⊤ ↪o Set.Ioo (c x H) t :=
        OrderEmbedding.ofMapLEIff (fun K => ⟨c x K.1, (hmono' _ _).2 K.2.1,
          (hctop x) ▸ (hmono' _ _).2 K.2.2⟩) fun K K' => hmono _ _
      refine RelIso.ofSurjective f ?_
      rintro ⟨⟨S, hS⟩, h₁, h₂⟩
      have hxS : x ∈ S := h₁.le (mem_smul_coe_self x H)
      obtain rfl | ⟨y, K, -, rfl⟩ := hS
      · exact hxS.elim
      · have he : (⟨y • (K : Set G), .inr ⟨y, K, trivial, rfl⟩⟩ : Q) = c x K :=
          Subtype.ext (smul_coe_eq_of_mem hxS)
        refine ⟨⟨K, (hmono' _ _).1 (he ▸ h₁), (hmono' _ _).1 ((hctop x).symm ▸ he ▸ h₂)⟩, ?_⟩
        exact Subtype.ext he.symm
  have hbt : b < t := hbc 1 ⊤
  have h₁ : IncidenceAlgebra.mu ℤ b t =
      (orderComplex (properCosets (⊥ : Subgroup G))).reducedEulerChar := by
    rw [AcyclicCat.mu_eq_reducedEulerChar ℤ hbt, Int.cast_id]
    refine AcyclicCat.reducedEulerChar_orderComplex_congr ?_
    exact
      { toFun := fun S => ⟨S.1.1, by
          obtain ⟨⟨S, hS⟩, h₁, h₂⟩ := S
          obtain rfl | ⟨y, K, -, rfl⟩ := hS
          · exact (h₁.ne rfl).elim
          · exact ⟨y, K, bot_le, fun h => h₂.ne (by subst h; exact hctop y), rfl⟩⟩
        invFun := fun S => ⟨⟨S.1, .inr (by
            obtain ⟨_, x, H, -, -, rfl⟩ := S
            exact ⟨x, H, trivial, rfl⟩)⟩, by
          obtain ⟨_, x, H, -, hH, rfl⟩ := S
          exact ⟨hbc x H, lt_of_le_of_ne (ht _) fun h =>
            hH (eq_of_smul_coe_eq (congrArg Subtype.val h))⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  have h₂ : ∑ S ∈ Ioc b t, IncidenceAlgebra.mu ℤ S t =
      ∑ H : Subgroup G, IncidenceAlgebra.mu ℤ H ⊤ * H.index := by
    have hF : ∀ H : Subgroup G, Fintype (G ⧸ H) := fun H => Fintype.ofFinite _
    have hs : ∑ H : Subgroup G, IncidenceAlgebra.mu ℤ H ⊤ * H.index =
        ∑ p : Σ H : Subgroup G, G ⧸ H, IncidenceAlgebra.mu ℤ p.1 ⊤ := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun H _ => ?_
      change _ = ∑ _y : G ⧸ H, IncidenceAlgebra.mu ℤ H ⊤
      rw [sum_const, nsmul_eq_mul, mul_comm, card_univ, ← Nat.card_eq_fintype_card,
        Subgroup.index_eq_card]
    rw [hs]
    symm
    let e := cosetsEquiv (Set.univ : Set (Subgroup G))
    refine sum_bij (fun p _ => (⟨(e ⟨⟨p.1, trivial⟩, p.2⟩).1, .inr (e _).2⟩ : Q)) ?_ ?_ ?_ ?_
    · exact fun p _ => mem_Ioc.2 ⟨hbc p.2.out p.1, ht _⟩
    · rintro ⟨H, q⟩ - ⟨K, r⟩ - h
      have := e.injective (a₁ := ⟨⟨H, trivial⟩, q⟩) (a₂ := ⟨⟨K, trivial⟩, r⟩)
        (Subtype.ext (congrArg (fun S : Q => S.1) h))
      rw [Sigma.mk.injEq] at this
      obtain ⟨h₁, h₂⟩ := this
      obtain rfl : H = K := congrArg Subtype.val h₁
      rw [eq_of_heq h₂]
    · rintro ⟨S, hS⟩ hS'
      obtain rfl | hS := hS
      · exact ((mem_Ioc.1 hS').1.ne rfl).elim
      · obtain ⟨⟨⟨H, hH⟩, q⟩, h⟩ := e.surjective ⟨S, hS⟩
        exact ⟨⟨H, q⟩, mem_univ _, Subtype.ext
          (congrArg (fun S : {S // S ∈ 𝒞} => S.1) h)⟩
    · exact fun p _ => (hmu p.2.out p.1).symm
  rw [← h₁, IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hbt.ne, h₂]

end EulerCharacteristic

/-! ### The probabilistic zeta function -/

section Zeta

variable (G)

/-- The probabilistic zeta function `P(G, s) = ∑ H, μ(H, G) |G : H| ^ (-s)` of a finite group at the
integers. -/
noncomputable def zetaSum [Fintype (Subgroup G)] [DecidableEq (Subgroup G)]
    [LocallyFiniteOrder (Subgroup G)] (s : ℤ) : ℚ :=
  ∑ H : Subgroup G, (IncidenceAlgebra.mu ℤ H ⊤ : ℚ) * (H.index : ℚ) ^ (-s)

/-- **P. Hall's formula** (*The Eulerian functions of a group*, 1936): the number of the `k`-tuples
of elements that generate the finite group `G` is `∑ H, μ(H, G) |H| ^ k`. -/
theorem natCard_generating [Finite G] [Fintype (Subgroup G)] [DecidableEq (Subgroup G)]
    [LocallyFiniteOrder (Subgroup G)] (k : ℕ) :
    (Nat.card {f : Fin k → G // Subgroup.closure (Set.range f) = ⊤} : ℤ) =
      ∑ H : Subgroup G, IncidenceAlgebra.mu ℤ H ⊤ * (Nat.card H : ℤ) ^ k := by
  classical
  have := Fintype.ofFinite G
  have hcard (H : Subgroup G) : (Nat.card H : ℤ) ^ k =
      ∑ f : Fin k → G, if Subgroup.closure (Set.range f) ≤ H then 1 else 0 := by
    rw [Finset.sum_boole, ← Nat.cast_pow]
    congr 1
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have h := Nat.card_fun (α := Fin k) (β := H)
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at h
    rw [← h]
    exact Nat.card_congr
      { toFun := fun f => ⟨fun i => (f i).1, (Subgroup.closure_le H).2 (by
          rintro _ ⟨i, rfl⟩
          exact (f i).2)⟩
        invFun := fun f i => ⟨f.1 i, f.2 (Subgroup.subset_closure ⟨i, rfl⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) (a := Subgroup.closure (Set.range f))
    (b := (⊤ : Subgroup G))
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← h]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext H; simp) fun _ _ => rfl

/-- For a natural number `k` the value `P(G, k)` of the probabilistic zeta function is the
probability that `k` random elements of the finite group `G` generate `G`. -/
theorem zetaSum_natCast [Finite G] [Fintype (Subgroup G)] [DecidableEq (Subgroup G)]
    [LocallyFiniteOrder (Subgroup G)] (k : ℕ) : zetaSum G k =
      Nat.card {f : Fin k → G // Subgroup.closure (Set.range f) = ⊤} / (Nat.card G : ℚ) ^ k := by
  have h := congrArg (Int.cast : ℤ → ℚ) (natCard_generating G k)
  push_cast at h
  rw [h, zetaSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  have h₁ : (Nat.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h₂ : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.2 H.index_ne_zero_of_finite
  rw [← H.card_mul_index, zpow_neg, zpow_natCast]
  push_cast
  field_simp
  ring

/-- **The coset poset and the probabilistic zeta function** (K. S. Brown, 2000): the reduced Euler
characteristic of the coset poset of a finite group `G` is `-P(G, -1)`. -/
theorem reducedEulerChar_properCosets_eq_zetaSum (G : Type) [Group G] [Finite G]
    [Fintype (Subgroup G)] [DecidableEq (Subgroup G)] [LocallyFiniteOrder (Subgroup G)] :
    ((orderComplex (properCosets (⊥ : Subgroup G))).reducedEulerChar : ℚ) = -zetaSum G (-1) := by
  rw [reducedEulerChar_properCosets, zetaSum]
  push_cast
  simp

end Zeta

/-! ### Solvable groups -/

section Solvable

variable {A B : Subgroup G} [B.Normal] {n β : ℕ}

/-- The complements of `B / A` in `G / A` are maximal subgroups. -/
theorem eq_top_of_complement_lt
    (h₁ : ∀ H : Subgroup G, A ≤ H → H ⊔ B = ⊤ → H ≠ ⊤ → H ⊓ B = A) {K H : Subgroup G}
    (hAK : A ≤ K) (hK : K ⊔ B = ⊤) (hKH : K < H) : H = ⊤ := by
  by_contra hH
  have hHB : H ⊔ B = ⊤ := top_unique (hK ▸ sup_le_sup_right hKH.le B)
  have h := sup_inf_le_of_normal (B := B) hKH.le
  rw [hK, top_inf_eq, inf_comm, h₁ H (hAK.trans hKH.le) hHB hH, sup_eq_left.2 hAK] at h
  exact hKH.not_ge h

variable [Finite G]

/-- The index of a complement of `B / A` in `G / A` is the order of `B / A`. -/
theorem index_eq_relIndex_of_complement {K : Subgroup G} (hK : K ⊔ B = ⊤) (h : K ⊓ B = A) :
    K.index = A.relIndex B := by
  have h₁ : A.relIndex K = B.index := by
    rw [← h, Subgroup.inf_relIndex_left, ← Subgroup.relIndex_sup_right, hK,
      Subgroup.relIndex_top_right]
  have h₂ := (Subgroup.relIndex_mul_index (h ▸ inf_le_left : A ≤ K)).trans
    (Subgroup.relIndex_mul_index (h ▸ inf_le_right : A ≤ B)).symm
  rw [h₁, mul_comm] at h₂
  exact mul_right_cancel₀ B.index_ne_zero_of_finite h₂

/-- **The coset posets of `G / A` and `G / B`, first case.** If the chief factor `B / A` has no
complement, the order complexes have the same homotopy type. -/
theorem hasSpherePosetMatching_properCosets_of_eq_zero (hlt : A < B)
    (h₁ : ∀ H : Subgroup G, A ≤ H → H ⊔ B = ⊤ → H ≠ ⊤ → H ⊓ B = A)
    (h₀ : complementCount A B = 0) (h : HasSpherePosetMatching (properCosets B) n β) :
    HasSpherePosetMatching (properCosets A) n β := by
  have hno : ∀ K : Subgroup G, A ≤ K → K ≠ ⊤ → K ⊔ B ≠ ⊤ := fun K hK hK' h => by
    rw [complementCount, Finite.card_eq_zero_iff] at h₀
    exact h₀.elim ⟨K, hK, h, h₁ K hK h hK'⟩
  have hsub : properCosets B ⊆ properCosets A := by
    rintro _ ⟨x, H, hH, hH', rfl⟩
    exact ⟨x, H, hlt.le.trans hH, hH', rfl⟩
  have hmaps : Set.MapsTo (· * (B : Set G)) (properCosets A) (properCosets B) := by
    rintro _ ⟨x, H, hH, hH', rfl⟩
    exact ⟨x, H ⊔ B, le_sup_right, hno H hH hH', smul_coe_mul_coe x H B⟩
  refine .of_ascending (Set.toFinite _) hsub (· * (B : Set G))
    (fun x _ y _ hxy => Set.mul_subset_mul_right hxy) hmaps ?_
    (fun x _ => Set.subset_mul_left _ B.one_mem) h
  rintro _ ⟨x, H, hH, hH', rfl⟩
  exact (smul_coe_mul_coe x H B).trans (by rw [sup_eq_left.2 hH])

/-- **The coset posets of `G / A` and `G / B`, second case.** Let the chief factor `B / A` have
`m > 0` complements, and let `q` be its order. If the order complex of the coset poset of `G / B` is
a wedge of `β` spheres of dimension `n - 1`, then that of `G / A` is a wedge of `(m q - 1) β` spheres
of dimension `n`. -/
theorem hasSpherePosetMatching_properCosets_of_ne_zero (hlt : A < B)
    (h₁ : ∀ H : Subgroup G, A ≤ H → H ⊔ B = ⊤ → H ≠ ⊤ → H ⊓ B = A)
    (h₀ : complementCount A B ≠ 0) (h : HasSpherePosetMatching (properCosets B) n β) :
    HasSpherePosetMatching (properCosets A) (n + 1)
      ((complementCount A B * A.relIndex B - 1) * β) := by
  classical
  let 𝓚 : Set (Subgroup G) := {K | A ≤ K ∧ K ⊔ B = ⊤ ∧ K ⊓ B = A}
  let C : Set (Set G) := {S | ∃ (x : G) (K : Subgroup G), K ∈ 𝓚 ∧ S = x • (K : Set G)}
  have hKtop {K : Subgroup G} (hK : K ∈ 𝓚) : K ≠ ⊤ := fun h => by
    have := hK.2.2
    rw [h, top_inf_eq] at this
    exact hlt.ne' this
  have hCS : C ⊆ properCosets A := by
    rintro _ ⟨x, K, hK, rfl⟩
    exact ⟨x, K, hK.1, hKtop hK, rfl⟩
  -- the cosets of the complements are maximal
  have hmax {c y : Set G} (hc : c ∈ C) (hy : y ∈ properCosets A) : ¬ c < y := by
    obtain ⟨x, K, hK, rfl⟩ := hc
    obtain ⟨x', H, hH, hH', rfl⟩ := hy
    intro hcy
    rw [smul_coe_eq_of_mem (hcy.le (mem_smul_coe_self x K))] at hcy
    refine hH' (eq_top_of_complement_lt h₁ hK.1 hK.2.1 (lt_of_le_of_ne
      (smul_coe_subset_smul_coe_iff.1 hcy.le) ?_))
    rintro rfl
    exact hcy.ne rfl
  have hTS : properCosets B ⊆ properCosets A := by
    rintro _ ⟨x, H, hH, hH', rfl⟩
    exact ⟨x, H, hlt.le.trans hH, hH', rfl⟩
  have hTC {y : Set G} (hy : y ∈ properCosets B) : y ∉ C := by
    rintro ⟨x, K, hK, rfl⟩
    obtain ⟨x', H, hH, hH', h⟩ := hy
    rw [← eq_of_smul_coe_eq h] at hH hH'
    exact hH' ((sup_eq_left.2 hH).symm.trans hK.2.1)
  have hmul {y : Set G} (hy : y ∈ properCosets A) (hyC : y ∉ C) :
      y * (B : Set G) ∈ properCosets B := by
    obtain ⟨x, H, hH, hH', rfl⟩ := hy
    exact ⟨x, H ⊔ B, le_sup_right, fun h => hyC ⟨x, H, ⟨hH, h, h₁ H hH h hH'⟩, rfl⟩,
      smul_coe_mul_coe x H B⟩
  have hmulT {y : Set G} (hy : y ∈ properCosets B) : y * (B : Set G) = y := by
    obtain ⟨x, H, hH, hH', rfl⟩ := hy
    rw [smul_coe_mul_coe, sup_eq_left.2 hH]
  have hinter {y c : Set G} (hy : y ∈ properCosets B) (hc : c ∈ C) :
      y ∩ c ∈ properCosets A ∧ y ∩ c * (B : Set G) = y ∧ y ∩ c < c := by
    obtain ⟨x', H, hH, hH', rfl⟩ := hy
    obtain ⟨x, K, hK, rfl⟩ := hc
    obtain ⟨k, hk, b, hb, hkb⟩ := Subgroup.mem_sup_of_normal_right.1
      (hK.2.1 ▸ Subgroup.mem_top (x⁻¹ * x') : x⁻¹ * x' ∈ K ⊔ B)
    have hz : x * k ∈ x • (K : Set G) := ⟨k, hk, rfl⟩
    have hz' : x * k ∈ x' • (H : Set G) := ⟨b⁻¹, H.inv_mem (hH hb), by
      change x' * b⁻¹ = x * k
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hkb, mul_inv_cancel_left]⟩
    rw [smul_coe_eq_of_mem hz, smul_coe_eq_of_mem hz', smul_coe_inter_smul_coe]
    have hne : ¬ K ≤ H := fun h => hH' (top_unique (hK.2.1 ▸ sup_le h hH))
    refine ⟨⟨_, _, le_inf (hlt.le.trans hH) hK.1, fun h => hKtop hK (inf_eq_top_iff.1 h).2, rfl⟩,
      ?_, lt_of_le_not_ge (smul_coe_subset_smul_coe_iff.2 inf_le_right) fun h =>
        hne ((smul_coe_subset_smul_coe_iff.1 h).trans inf_le_left)⟩
    rw [smul_coe_mul_coe]
    congr 2
    refine le_antisymm (sup_le inf_le_left hH) ?_
    have := sup_inf_le_of_normal_of_le (X := K) hH
    rwa [hK.2.1, top_inf_eq, inf_comm] at this
  have hinter' {y c : Set G} (hy : y ∈ properCosets A) (hc : c ∈ C) (hyc : y ⊆ c) :
      y * (B : Set G) ∩ c = y := by
    obtain ⟨x, H, hH, hH', rfl⟩ := hy
    obtain ⟨x', K, hK, rfl⟩ := hc
    have hx := smul_coe_eq_of_mem (hyc (mem_smul_coe_self x H))
    rw [hx] at hyc ⊢
    have hHK := smul_coe_subset_smul_coe_iff.1 hyc
    rw [smul_coe_mul_coe, smul_coe_inter_smul_coe]
    congr 2
    refine le_antisymm ((sup_inf_le_of_normal hHK).trans_eq ?_) (le_inf le_sup_left hHK)
    rw [inf_comm, hK.2.2, sup_eq_left.2 hH]
  obtain ⟨K₀, hK₀⟩ : ∃ K, K ∈ 𝓚 := by
    by_contra h
    push Not at h
    exact h₀ (Nat.card_eq_zero.2 (.inl ⟨fun K => h K.1 K.2⟩))
  let c₀ : Set G := K₀
  have hc₀ : c₀ ∈ C := ⟨1, K₀, hK₀, (one_smul G _).symm⟩
  -- one complement gives a contractible complex
  have hS₁ : HasSpherePosetMatching (properCosets A \ C ∪ {c₀}) (n + 1) 0 := by
    have hsub : {y | y ∈ properCosets A ∧ y ⊆ c₀} ∪ properCosets B ⊆ properCosets A \ C ∪ {c₀} := by
      rintro y (⟨hy, hyc⟩ | hy)
      · by_cases e : y = c₀
        · exact .inr e
        · exact .inl ⟨hy, fun hyC => hmax hyC (hCS hc₀) (lt_of_le_of_ne hyc e)⟩
      · exact .inl ⟨hTS hy, hTC hy⟩
    have hmaps : Set.MapsTo (fun y : Set G => if y ⊆ c₀ then y else y * (B : Set G))
        (properCosets A \ C ∪ {c₀}) ({y | y ∈ properCosets A ∧ y ⊆ c₀} ∪ properCosets B) := by
      intro y hy
      by_cases hyc : y ⊆ c₀
      · simp only [ite_eq_left hyc]
        exact .inl ⟨hy.elim (fun h => h.1) fun h => (show y = c₀ from h) ▸ hCS hc₀, hyc⟩
      · simp only [ite_eq_right hyc]
        rcases hy with hy | rfl
        · exact .inr (hmul hy.1 hy.2)
        · exact (hyc le_rfl).elim
    have hmaps' : Set.MapsTo (· ∩ c₀) ({y | y ∈ properCosets A ∧ y ⊆ c₀} ∪ properCosets B)
        {y | y ∈ properCosets A ∧ y ⊆ c₀} := by
      rintro y (⟨hy, hyc⟩ | hy)
      · exact ⟨by simpa only [Set.inter_eq_left.2 hyc] using hy, Set.inter_subset_right⟩
      · exact ⟨(hinter hy hc₀).1, Set.inter_subset_right⟩
    have hgr : IsGreatest {y | y ∈ properCosets A ∧ y ⊆ c₀} c₀ :=
      ⟨⟨hCS hc₀, le_rfl⟩, fun y hy => hy.2⟩
    refine .of_ascending (Set.toFinite _) hsub _ (fun y _ z _ hyz => ?_) hmaps (fun y hy => ?_)
      (fun y _ => ?_) (.of_descending (Set.toFinite _) Set.subset_union_left (· ∩ c₀)
        (fun y _ z _ hyz => Set.inter_subset_inter_left _ hyz) hmaps'
        (fun y hy => Set.inter_eq_left.2 hy.2) (fun y _ => Set.inter_subset_left)
        (.of_isGreatest (Set.toFinite _) hgr n))
    · have hle : y ≤ y * (B : Set G) := Set.subset_mul_left _ B.one_mem
      have hle' : z ≤ z * (B : Set G) := Set.subset_mul_left _ B.one_mem
      by_cases hz : z ⊆ c₀
      · simpa only [ite_eq_left hz, ite_eq_left (hyz.trans hz)] using hyz
      · simp only [ite_eq_right hz]
        split_ifs
        · exact hyz.trans hle'
        · exact Set.mul_subset_mul_right hyz
    · split_ifs with hyc
      · rfl
      · exact hmulT (hy.resolve_left fun h => hyc h.2)
    · split_ifs
      · exact le_rfl
      · exact Set.subset_mul_left _ B.one_mem
  have hfin : (C \ {c₀}).Finite := Set.toFinite _
  have key := hS₁.union (F := hfin.toFinset) (β := β) (fun c hc h' => ?_) (fun c hc c' hc' =>
    hmax (hfin.mem_toFinset.1 hc).1 (hCS (hfin.mem_toFinset.1 hc').1)) fun c hc => ?_
  · have hcard : hfin.toFinset.card = complementCount A B * A.relIndex B - 1 := by
      rw [← Set.ncard_eq_toFinset_card _ hfin, Set.ncard_sdiff_singleton_of_mem hc₀,
        ← Nat.card_coe_set_eq]
      congr 1
      have := Fintype.ofFinite 𝓚
      refine (Nat.card_congr (cosetsEquiv 𝓚).symm).trans ?_
      rw [Nat.card_sigma, Finset.sum_congr rfl (g := fun _ => A.relIndex B), Finset.sum_const,
        smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
      · rfl
      · intro K _
        exact index_eq_relIndex_of_complement K.2.2.1 K.2.2.2
    have hunion : properCosets A \ C ∪ {c₀} ∪ ↑hfin.toFinset = properCosets A := by
      rw [hfin.coe_toFinset]
      ext y
      constructor
      · rintro ((hy | rfl) | hy)
        exacts [hy.1, hCS hc₀, hCS hy.1]
      · intro hy
        by_cases hyC : y ∈ C
        · by_cases e : y = c₀
          · exact .inl (.inr e)
          · exact .inr ⟨hyC, e⟩
        · exact .inl (.inl ⟨hy, hyC⟩)
    rwa [hunion, zero_add, hcard] at key
  · have hc := hfin.mem_toFinset.1 hc
    exact h'.elim (fun h => h.2 hc.1) hc.2
  · have hc := (hfin.mem_toFinset.1 hc).1
    have hset : {y | y ∈ properCosets A \ C ∪ {c₀} ∧ (y < c ∨ c < y)} =
        {y | y ∈ properCosets A ∧ y < c} := by
      ext y
      constructor
      · rintro ⟨hy, h⟩
        have hy' : y ∈ properCosets A := hy.elim (fun h => h.1) fun h =>
          (show y = c₀ from h) ▸ hCS hc₀
        exact ⟨hy', h.resolve_right (hmax hc hy')⟩
      · exact fun ⟨hy, h⟩ => ⟨.inl ⟨hy, fun hyC => hmax hyC (hCS hc) h⟩, .inl h⟩
    rw [hset]
    refine .of_orderIso (S := properCosets B) ?_ h
    exact
      { toFun := fun y => ⟨y.1 ∩ c, (hinter y.2 hc).1, (hinter y.2 hc).2.2⟩
        invFun := fun y => ⟨y.1 * (B : Set G), hmul y.2.1 fun hyC => hmax hyC (hCS hc) y.2.2⟩
        left_inv := fun y => Subtype.ext (hinter y.2 hc).2.1
        right_inv := fun y => Subtype.ext (hinter' y.2.1 hc y.2.2.le)
        map_rel_iff' := fun {y y'} => ⟨fun h => (hinter y.2 hc).2.1.symm.trans_le
          ((Set.mul_subset_mul_right (show y.1 ∩ c ⊆ y'.1 ∩ c from h)).trans_eq (hinter y'.2 hc).2.1),
          fun h => Set.inter_subset_inter_left c h⟩ }

/-- The acyclic matching for the coset posets of the quotients in a series. -/
theorem hasSpherePosetMatching_properCosets_of_series (c : ℕ) (N : ℕ → Subgroup G)
    (hn : ∀ i ≤ c, (N i).Normal) (hc : N c = ⊤) (hlt : ∀ i < c, N i < N (i + 1))
    (h₁ : ∀ i < c, ∀ H : Subgroup G, N i ≤ H → H ⊔ N (i + 1) = ⊤ → H ≠ ⊤ →
      H ⊓ N (i + 1) = N i) :
    HasSpherePosetMatching (properCosets (N 0))
      (∑ i ∈ Finset.range c, if complementCount (N i) (N (i + 1)) ≠ 0 then 1 else 0)
      (∏ i ∈ Finset.range c, if complementCount (N i) (N (i + 1)) ≠ 0 then
        complementCount (N i) (N (i + 1)) * (N i).relIndex (N (i + 1)) - 1 else 1) := by
  induction c generalizing N with
  | zero =>
    rw [hc, properCosets_top]
    exact .empty
  | succ c ih =>
    have h := ih (fun i => N (i + 1)) (fun i hi => hn (i + 1) (by omega)) hc
      (fun i hi => hlt (i + 1) (by omega)) fun i hi => h₁ (i + 1) (by omega)
    have := hn 1 (by omega)
    rw [Finset.sum_range_succ', Finset.prod_range_succ']
    by_cases h₀ : complementCount (N 0) (N (0 + 1)) = 0
    · rw [ite_eq_right (not_not_intro h₀), ite_eq_right (not_not_intro h₀), add_zero, mul_one]
      exact hasSpherePosetMatching_properCosets_of_eq_zero (hlt 0 (by omega)) (h₁ 0 (by omega)) h₀ h
    · rw [ite_eq_left h₀, ite_eq_left h₀, mul_comm]
      exact hasSpherePosetMatching_properCosets_of_ne_zero (hlt 0 (by omega)) (h₁ 0 (by omega)) h₀ h

/-- **The coset poset of a finite solvable group** (K. S. Brown, *The coset poset and probabilistic
zeta function of a finite group*, 2000), as a statement on acyclic matchings: for a chief series
`1 = N₀ < ⋯ < N_c = G` of a finite solvable group there is an acyclic matching with one critical
vertex and `∏ (mᵢ qᵢ - 1)` critical faces with `d` elements. Here `mᵢ` is the number of the
complements of the chief factor `Nᵢ₊₁ / Nᵢ` in `G / Nᵢ`, `qᵢ` is its order, the product is over the
`i` with `mᵢ ≠ 0`, and `d` is the number of these `i`. -/
theorem hasSpherePosetMatching_properCosets [Group.IsSolvable G] {N : ℕ → Subgroup G} {c : ℕ}
    (hN : IsChiefSeries N c) :
    HasSpherePosetMatching (properCosets (⊥ : Subgroup G))
      {i ∈ Finset.range c | complementCount (N i) (N (i + 1)) ≠ 0}.card
      (∏ i ∈ Finset.range c with complementCount (N i) (N (i + 1)) ≠ 0,
        (complementCount (N i) (N (i + 1)) * (N i).relIndex (N (i + 1)) - 1)) := by
  have h := hasSpherePosetMatching_properCosets_of_series c N hN.normal hN.last hN.lt
    fun i hi H h₁ h₂ h₃ => by
      have := hN.normal i hi.le
      have := hN.normal (i + 1) hi
      exact inf_eq_of_sup_eq_top (hN.lt i hi) (hN.eq_or_eq i hi) h₁ h₂ h₃
  rwa [hN.zero, ← Finset.card_filter, ← Finset.prod_filter] at h

/-- **The homotopy type of the coset poset of a finite solvable group** (K. S. Brown, *The coset
poset and probabilistic zeta function of a finite group*, 2000). Let `1 = N₀ < ⋯ < N_c = G` be a
chief series of a finite solvable group with exactly `d + 1` complemented chief factors. Then the
order complex of the poset of the cosets of the proper subgroups of `G` is homotopy equivalent to a
wedge of `∏ (mᵢ qᵢ - 1)` spheres of dimension `d`, where the product is over the complemented chief
factors, `qᵢ` is the order of the chief factor and `mᵢ` is the number of its complements. -/
theorem nonempty_homotopyEquiv_sphereBouquet_properCosets {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] {N : ℕ → Subgroup G} {c d : ℕ} (hN : IsChiefSeries N c)
    (hd : {i ∈ Finset.range c | complementCount (N i) (N (i + 1)) ≠ 0}.card = d + 1) :
    Nonempty ((orderComplex (properCosets (⊥ : Subgroup G))).Realization ≃ₕ TopCat.sphereBouquet
      (∏ i ∈ Finset.range c with complementCount (N i) (N (i + 1)) ≠ 0,
        (complementCount (N i) (N (i + 1)) * (N i).relIndex (N (i + 1)) - 1)) d) :=
  (hd ▸ hasSpherePosetMatching_properCosets hN).nonempty_homotopyEquiv_sphereBouquet
    (Set.toFinite _)

end Solvable

end TopComb.SubgroupComplexes
