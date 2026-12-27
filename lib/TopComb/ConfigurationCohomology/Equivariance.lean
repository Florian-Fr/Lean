module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Basic
public import TopComb.ConfigurationCohomology.Decomposition

/-!
# The action of permutations on the cohomology of configuration spaces

The permutations of a finite set `ι` act on the cohomology of the space `F(V, ι)` of the injective
families `ι → V`. A permutation `σ` carries the summand of a partition `π` onto the summand of the
partition `σ • π`. So for a group `G` that acts on `ι` the cohomology in degree `(d - 1) (n - j)` is
a direct sum of submodules that are permuted by `G` in the same way as the partitions with `j`
blocks.

If `G` is a finite `p`-group that acts transitively on `p ^ k` points, then the number of blocks of
an invariant partition is a power of `p`. Hence no summand in the degrees `i` with
`0 < i < (d - 1) (p ^ k - p ^ (k - 1))` is invariant. If `G` is commutative, the invariant
partitions are the partitions into the orbits of the subgroups.

## Main definitions and results

* `permuteRep R V ι i`: the representation of the permutations of `ι` on `Hⁱ(F(V, ι); R)`.
* `map_permuteRep_partitionSummand`: the permutations permute the summands.
* `exists_card_quotient_eq_pow`: the number of blocks of an invariant partition.
* `exists_isInternal_permuted_summands`: the decomposition for a `p`-group without an invariant
  summand.
* `forall_smul_setoid_eq_iff_exists_subgroup`: the invariant partitions for a commutative group.
* `card_quotient_orbitRel_eq_index`: the number of orbits of a subgroup, for a regular action.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
-/

@[expose] public section

noncomputable section

open Set Function CategoryTheory TauCeti TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.ConfigurationCohomology

variable (R : Type) [CommRing R]

/-! ### The representation -/

section Representation

variable (V : Type) [TopologicalSpace V] (ι : Type)

/-- **The representation of the permutations of `ι` on the cohomology of the configuration space**:
the permutation `σ` acts as the pullback along `x ↦ x ∘ σ`, that is, along the action of `σ⁻¹`. -/
def permuteRep (i : ℕ) :
    Representation R (Equiv.Perm ι) (CohomologyGroup R (TopCat.of (InjTuple V ι)) i) where
  toFun σ := degPull R (permuteMap σ) i
  map_one' := LinearMap.ext fun x => degPull_id R i x
  map_mul' σ τ := LinearMap.ext fun x => degPull_comp R (permuteMap τ) (permuteMap σ) i x

variable {V ι}

theorem permuteRep_apply (i : ℕ) (σ : Equiv.Perm ι)
    (x : CohomologyGroup R (TopCat.of (InjTuple V ι)) i) :
    permuteRep R V ι i σ x = degPull R (permuteMap σ) i x := rfl

end Representation

section Summands

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}

omit [NormedSpace ℝ V] in
/-- **The permutations permute the summands of the partitions**: `σ` carries the summand of `π` onto
the summand of `σ • π`. -/
theorem map_permuteRep_partitionSummand (i : ℕ) (σ : Equiv.Perm ι) (π : Setoid ι) :
    (partitionSummand R V π i).map (permuteRep R V ι i σ) = partitionSummand R V (σ • π) i := by
  have h (x : CohomologyGroup R (TopCat.of (blockConfiguration V π)) i) :
      permuteRep R V ι i σ (degPull R (blockInclusion π) i x) =
        degPull R (blockInclusion (σ • π)) i (degPull R (blockPermuteMap σ π) i x) := by
    rw [permuteRep_apply, ← degPull_comp, ← degPull_comp, blockPermuteMap_comp_blockInclusion]
  have hs : Surjective (degPull R (blockPermuteMap (V := V) σ π) i) :=
    (degPullEquiv R (blockPermuteHomeomorph (V := V) σ π).toHomotopyEquiv i).surjective
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (h x).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨_, ⟨x, rfl⟩, h x⟩

end Summands

/-! ### Invariant partitions -/

section Invariant

variable {G ι : Type} [Group G] [MulAction G ι]

/-- An invariant partition: the group permutes the blocks. -/
theorem smul_rel_smul_iff {π : Setoid ι} (h : ∀ g : G, MulAction.toPermHom G ι g • π = π) (g : G)
    (i j : ι) : π (g • i) (g • j) ↔ π i j := by
  have := smul_setoid_apply_apply (MulAction.toPermHom G ι g) π i j
  rwa [h g] at this

/-- **The number of blocks of an invariant partition**: if a finite `p`-group acts transitively, the
number of blocks of every invariant partition is a power of `p`. -/
theorem exists_card_quotient_eq_pow [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    [MulAction.IsPretransitive G ι] [Nonempty ι] {π : Setoid ι}
    (h : ∀ g : G, MulAction.toPermHom G ι g • π = π) :
    ∃ m, Nat.card (Quotient π) = p ^ m := by
  let _ : MulAction G (Quotient π) :=
    { smul g := Quotient.map (g • ·) fun i j hij => (smul_rel_smul_iff h g i j).2 hij
      one_smul q := q.inductionOn fun i => congrArg (Quotient.mk π) (one_smul G i)
      mul_smul g g' q := q.inductionOn fun i => congrArg (Quotient.mk π) (mul_smul g g' i) }
  have : MulAction.IsPretransitive G (Quotient π) := ⟨fun q q' =>
    Quotient.inductionOn₂ q q' fun i j => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G i j
      exact ⟨g, congrArg (Quotient.mk π) hg⟩⟩
  let q₀ : Quotient π := Quotient.mk π (Classical.arbitrary ι)
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card.1 hG)
  have h₁ : Nat.card (Quotient π) ∣ p ^ n := by
    rw [← hn, ← MulAction.index_stabilizer_of_transitive G q₀]
    exact Subgroup.index_dvd_card _
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Fact.out).1 h₁
  exact ⟨m, hm⟩

/-- For a commutative group with a transitive action **the invariant partitions are the partitions
into the orbits of the subgroups**. Section 3.5 of P. V. M. Blagojević, W. Lück and G. M. Ziegler,
*Equivariant topology of configuration spaces*, arXiv:1207.2852, states this for the regular action
of `(ℤ/p)^k`; the trivial subgroup corresponds to the partition into single points. -/
theorem forall_smul_setoid_eq_iff_exists_subgroup {A : Type} [CommGroup A] [MulAction A ι]
    [MulAction.IsPretransitive A ι] (π : Setoid ι) :
    (∀ g : A, MulAction.toPermHom A ι g • π = π) ↔
      ∃ H : Subgroup A, π = MulAction.orbitRel H ι := by
  constructor
  · intro h
    have hinv := smul_rel_smul_iff h
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨⊥, Setoid.ext fun i => isEmptyElim i⟩
    let H : Subgroup A :=
      { carrier := {g | π (g • i₀) i₀}
        one_mem' := by
          change π ((1 : A) • i₀) i₀
          rw [one_smul]
        mul_mem' {a b} ha hb := by
          change π ((a * b) • i₀) i₀
          rw [mul_smul]
          exact π.trans ((hinv a _ _).2 hb) ha
        inv_mem' {a} ha := by
          change π (a⁻¹ • i₀) i₀
          rw [← hinv a, smul_inv_smul]
          exact π.symm ha }
    refine ⟨H, Setoid.ext fun i j => ?_⟩
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A i₀ i
    obtain ⟨b, rfl⟩ := MulAction.exists_smul_eq A i₀ j
    rw [MulAction.orbitRel_apply]
    have key : π (a • i₀) (b • i₀) ↔ b⁻¹ * a ∈ H := by
      rw [← hinv b⁻¹, inv_smul_smul, ← mul_smul]
      rfl
    rw [key]
    constructor
    · intro ha
      refine ⟨⟨_, ha⟩, ?_⟩
      change (b⁻¹ * a) • b • i₀ = _
      rw [← mul_smul, mul_comm (b⁻¹ * a), mul_inv_cancel_left]
    · rintro ⟨⟨c, hc⟩, hc'⟩
      have hc' : c • b • i₀ = a • i₀ := hc'
      change π ((b⁻¹ * a) • i₀) i₀
      rw [mul_smul, ← hc', ← mul_smul c, mul_comm c, mul_smul, inv_smul_smul]
      exact hc
  · rintro ⟨H, rfl⟩ g
    refine Setoid.ext fun i j => ?_
    obtain ⟨i, rfl⟩ := (MulAction.toPerm g).surjective i
    obtain ⟨j, rfl⟩ := (MulAction.toPerm g).surjective j
    refine (smul_setoid_apply_apply _ _ _ _).trans ?_
    rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
    refine exists_congr fun h => ?_
    change h.1 • j = i ↔ h.1 • g • j = g • i
    rw [smul_comm, smul_left_cancel_iff]

/-- For a commutative group with a regular action the number of orbits of a subgroup is its index.
-/
theorem card_quotient_orbitRel_eq_index {A : Type} [CommGroup A] [MulAction A ι]
    [MulAction.IsPretransitive A ι] [Nonempty ι] (hfree : ∀ (g : A) (i : ι), g • i = i → g = 1)
    (H : Subgroup A) : Nat.card (Quotient (MulAction.orbitRel H ι)) = H.index := by
  let i₀ := Classical.arbitrary ι
  have hrel (a b : A) : MulAction.orbitRel H ι (a • i₀) (b • i₀) ↔ a⁻¹ * b ∈ H := by
    rw [MulAction.orbitRel_apply]
    constructor
    · rintro ⟨⟨c, hc⟩, hc'⟩
      have hc' : c • b • i₀ = a • i₀ := hc'
      have h₁ : (a⁻¹ * c * b) • i₀ = i₀ := by
        rw [mul_smul, mul_smul, hc', inv_smul_smul]
      have h₂ : a⁻¹ * b = c⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← hfree _ _ h₁]
        exact mul_right_comm _ _ _
      exact h₂ ▸ H.inv_mem hc
    · intro h
      refine ⟨⟨_, H.inv_mem h⟩, ?_⟩
      change (a⁻¹ * b)⁻¹ • b • i₀ = a • i₀
      rw [← mul_smul]
      refine congrArg (· • i₀) ?_
      rw [mul_inv_rev, inv_inv, mul_right_comm, inv_mul_cancel, one_mul]
  let f : A ⧸ H → Quotient (MulAction.orbitRel H ι) :=
    Quotient.map' (· • i₀) fun a b hab => (hrel a b).2 (QuotientGroup.leftRel_apply.1 hab)
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun x y => ?_, fun q => ?_⟩)).symm
  · refine Quotient.inductionOn₂' x y fun a b h => ?_
    exact Quotient.sound' (QuotientGroup.leftRel_apply.2 ((hrel a b).1 (Quotient.exact h)))
  · refine q.inductionOn fun i => ?_
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A i₀ i
    exact ⟨Quotient.mk'' a, rfl⟩

end Invariant

/-! ### Summands that are permuted without fixed summand -/

section Permuted

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Finite ι] {G : Type}
  [Group G] [MulAction G ι] {d : ℕ}

instance finite_blocks (j : ℕ) : Finite (Blocks ι j) :=
  have : Finite (Setoid ι) := Finite.of_injective (fun π : Setoid ι => {p : ι × ι | π p.1 p.2})
    fun _ _ h => Setoid.ext fun i i' => Set.ext_iff.1 h (i, i')
  Subtype.finite

omit [Finite ι] in
/-- No partition with `j` blocks is invariant under a transitive `p`-group if
`p ^ (k - 1) < j < p ^ k`. -/
theorem exists_smul_blocks_ne [Finite G] {p k j : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    [MulAction.IsPretransitive G ι] (hj : p ^ (k - 1) < j) (hj' : j < p ^ k) (π : Blocks ι j) :
    ∃ g : G, MulAction.toPermHom G ι g • π ≠ π := by
  by_contra! h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : j = 0 := by rw [← π.2, Nat.card_of_isEmpty]
    omega
  obtain ⟨m, hm⟩ := exists_card_quotient_eq_pow hG fun g => congrArg Subtype.val (h g)
  rw [π.2] at hm
  subst hm
  have h₁ := (Nat.pow_lt_pow_iff_right hp).1 hj
  have h₂ := (Nat.pow_lt_pow_iff_right hp).1 hj'
  omega

/-- **The cohomology of the configuration space as a sum of permuted summands without an invariant
summand.** Let a finite `p`-group `G` act transitively on a set `ι` with `p ^ k` elements, for
instance `G = (ℤ/p)^k` by translations on itself, and let `V` be a real vector space of dimension
`d ≥ 2`. For `0 < i < (d - 1) (p ^ k - p ^ (k - 1))` the representation of `G` on `Hⁱ(F(V, ι); R)`
is an internal direct sum of finitely many submodules `N a` that are permuted by `G` like their
indices `a`, and no index is fixed by all elements of `G`. In the degrees with nonzero cohomology
the submodules are the summands of the partitions with a fixed number of blocks. -/
theorem exists_isInternal_permuted_summands [Finite G] {p k : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    [MulAction.IsPretransitive G ι] (hι : Nat.card ι = p ^ k) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {i : ℕ} (hi : 0 < i)
    (hi' : i < (d - 1) * (p ^ k - p ^ (k - 1))) :
    ∃ (I : Type) (_ : Finite I) (_ : DecidableEq I) (_ : MulAction G I)
      (N : I → Submodule R (CohomologyGroup R (TopCat.of (InjTuple V ι)) i)),
      DirectSum.IsInternal N ∧
      (∀ g a, (N a).map (permuteRep R V ι i (MulAction.toPermHom G ι g)) = N (g • a)) ∧
      ∀ a : I, ∃ g : G, g • a ≠ a := by
  classical
  have : Nonempty ι := (Nat.card_pos_iff.1 (hι ▸ pow_pos (Fact.out : p.Prime).pos k)).1
  by_cases h : ∃ j, 1 ≤ j ∧ j ≤ Nat.card ι ∧ i = (d - 1) * (Nat.card ι - j)
  · obtain ⟨j, -, hj, rfl⟩ := h
    refine ⟨Blocks ι j, inferInstance, inferInstance, MulAction.compHom _ (MulAction.toPermHom G ι),
      fun π => partitionSummand R V π.1 _, isInternal_partitionSummand R hd hV hj,
      fun g π => map_permuteRep_partitionSummand R _ _ _, fun π => ?_⟩
    rw [hι] at hi hi' hj
    refine exists_smul_blocks_ne (k := k) hG ?_ ?_ π
    · have := lt_of_mul_lt_mul_left hi' (Nat.zero_le _)
      omega
    · have := Nat.pos_of_mul_pos_left hi
      omega
  · have : Subsingleton (CohomologyGroup R (TopCat.of (InjTuple V ι)) i) := by
      rcases subsingleton_or_nontrivial R with hR | hR
      · exact Module.subsingleton R _
      · exact not_nontrivial_iff_subsingleton.1
          fun h' => h ((nontrivial_cohomology_injTuple_iff R hd hV i).1 h')
    refine ⟨Empty, inferInstance, inferInstance,
      { smul := fun _ a => a, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl },
      fun a => a.elim,
      ⟨fun x y _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun _ a => a.elim, fun a => a.elim⟩

end Permuted

end TopComb.ConfigurationCohomology
