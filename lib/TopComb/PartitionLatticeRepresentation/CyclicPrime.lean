module

public import TopComb.PartitionLatticeRepresentation.CyclicRepresentation
public import TopComb.PartitionLatticeRepresentation.DimensionShift
public import TopComb.PartitionLatticeRepresentation.TopCohomology
public import TopComb.PosetHomology.PartitionLatticeCharacter
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.NumberTheory.Wilson

/-!
# The homology of the partition lattice as a representation of a cyclic group of prime order

Let `p` be an odd prime, let `k` be a field of characteristic `p`, and let the group `G = ℤ/p` act
on a set `V` with `p` elements by a nontrivial action. This module proves that

`H̃_{p-3}(Π̄_V; k) ≅ k[G]^{((p-1)!-p+1)/p} ⊕ ker (k[G] → k)`

as representations of `G`, where the last summand is the kernel of the augmentation, and the same
for the top cohomology of the configuration space `F(ℝ^d, V)`.

## Main results

* `eq_one_of_smul_eq`: no partition different from `⊥` and `⊤` is mapped to itself by an element
  `g ≠ 1` of `G`.
* `finrank_fixed_partitionHomologyRep`: the fixed vectors in `H̃_{p-3}(Π̄_V; k)` modulo the norms
  have the dimension `1`.
* `nonempty_equiv_partitionHomologyRep`: the decomposition.
* `nonempty_equiv_topCohomology`: the decomposition of `H^{(d-1)(p-1)}(F(W, V); k)`.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 6.
-/

@[expose] public section

noncomputable section

open Module Finset TopComb.SetChain TopComb.Nerve TauCeti TopComb.ConfigurationCohomology
open scoped Nat

namespace TopComb.PartitionRep

/-! ### Invariant partitions -/

section Invariant

variable {G V : Type*} [Group G] [MulAction G V]

/-- A group of prime order `p` with a nontrivial action on a set with `p` elements acts
transitively. -/
theorem isPretransitive_of_prime (hG : (Nat.card G).Prime) (hV : Nat.card V = Nat.card G)
    (hne : ∃ (g : G) (x : V), g • x ≠ x) : MulAction.IsPretransitive G V := by
  obtain ⟨g, x, hgx⟩ := hne
  have : Finite G := (Nat.card_ne_zero.1 hG.ne_zero).2
  have : Fact (Nat.card G).Prime := ⟨hG⟩
  have hs : MulAction.stabilizer G x = ⊥ :=
    ((MulAction.stabilizer G x).eq_bot_or_eq_top_of_prime_card).resolve_right fun h =>
      hgx (MulAction.mem_stabilizer_iff.1 (h ▸ Subgroup.mem_top g))
  have hinj : Function.Injective fun h : G => h • x := fun h h' e => by
    have : h'⁻¹ * h ∈ MulAction.stabilizer G x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul]
      exact inv_smul_eq_iff.2 e
    rw [hs, Subgroup.mem_bot] at this
    exact (inv_mul_eq_one.1 this).symm
  have : Finite V := (Nat.card_ne_zero.1 (hV.trans_ne hG.ne_zero)).2
  have hsurj := (hinj.bijective_of_nat_card_le hV.le).2
  refine ⟨fun a b => ?_⟩
  obtain ⟨h, rfl⟩ := hsurj a
  obtain ⟨h', rfl⟩ := hsurj b
  exact ⟨h' * h⁻¹, by simp [smul_smul]⟩

/-- A partition that is invariant under a transitive action on a set with a prime number of elements
is the partition into points or the partition with one block. -/
theorem eq_bot_or_eq_top_of_invariant [MulAction.IsPretransitive G V] (hV : (Nat.card V).Prime)
    {r : Setoid V} (hr : ∀ (g : G) (x y : V), r x y → r (g • x) (g • y)) : r = ⊥ ∨ r = ⊤ := by
  have hprim := MulAction.IsPreprimitive.of_prime_card (G := G) hV
  have : Nonempty V := (Nat.card_ne_zero.1 hV.ne_zero).1
  obtain ⟨x⟩ := this
  have hB : MulAction.IsBlock G {y | r x y} := by
    refine MulAction.isBlock_iff_smul_eq_of_mem.2 fun {g a} ha hga => ?_
    have h₁ : r x (g • x) := r.trans hga (r.symm (hr g _ _ ha))
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro hy
      have := hr g _ _ hy
      rw [smul_inv_smul] at this
      exact r.trans h₁ this
    · intro hy
      have := hr g⁻¹ _ _ (r.trans (r.symm h₁) hy)
      rwa [inv_smul_smul] at this
  rcases hprim.isTrivialBlock_of_isBlock hB with h | h
  · refine Or.inl (Setoid.ext fun a b => ⟨fun hab => ?_, fun hab => hab ▸ r.refl a⟩)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x a
    have h₁ := hr g⁻¹ _ _ hab
    rw [inv_smul_smul] at h₁
    have h₂ : x = g⁻¹ • b := h (r.refl x) h₁
    rw [h₂, smul_inv_smul]
  · refine Or.inr (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => ?_⟩)
    have h₁ (c) : r x c := (Set.eq_univ_iff_forall.1 h) c
    exact r.trans (r.symm (h₁ a)) (h₁ b)

/-- **There are no invariant proper partitions**: if a group of prime order `p` acts nontrivially on
a set with `p` elements, then an element that maps a partition different from `⊥` and `⊤` to itself
is `1`. -/
theorem eq_one_of_smul_eq (hG : (Nat.card G).Prime) (hV : Nat.card V = Nat.card G)
    (hne : ∃ (g : G) (x : V), g • x ≠ x) {g : G} {r : Setoid V} (hr : r ≠ ⊥) (hr' : r ≠ ⊤)
    (h : ∀ x y, r x y → r (g • x) (g • y)) : g = 1 := by
  by_contra hg
  have := isPretransitive_of_prime hG hV hne
  have : Fact (Nat.card G).Prime := ⟨hG⟩
  refine (eq_bot_or_eq_top_of_invariant (G := G) (hV ▸ hG) fun g' => ?_).elim hr hr'
  obtain ⟨n, rfl⟩ := mem_powers_of_prime_card (G := G) rfl hg (g' := g')
  change ∀ x y, r x y → r (g ^ n • x) (g ^ n • y)
  induction n with
  | zero => simp
  | succ n ih =>
    intro x y hxy
    rw [pow_succ', mul_smul, mul_smul]
    exact h _ _ (ih x y hxy)

end Invariant

/-! ### The homology of the partition lattice -/

/-- The dimensions of the kernels and of the images under an isomorphism from a submodule. -/
theorem finrank_ker_and_range_of_equiv {k M H : Type*} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [AddCommGroup H] [Module k H] {U : Submodule k M} (e : U ≃ₗ[k] H)
    (T : End k M) (T' : End k H) (h : ∀ u, ((e.symm (T' (e u)) : U) : M) = T u) :
    finrank k (LinearMap.ker T') = finrank k ↥(U ⊓ LinearMap.ker T) ∧
      finrank k (LinearMap.range T') = finrank k (U.map T) := by
  have : FiniteDimensional k H := e.finiteDimensional
  have h₁ : U.map T = (LinearMap.range T').map (U.subtype ∘ₗ e.symm.toLinearMap) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨e ⟨u, hu⟩, rfl⟩, h ⟨u, hu⟩⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨e.symm y, (e.symm y).2, ?_⟩
      rw [← h, e.apply_symm_apply]
      rfl
  have h₂ : finrank k (LinearMap.range T') = finrank k (U.map T) := by
    rw [h₁]
    have hinj : Function.Injective (U.subtype ∘ₗ e.symm.toLinearMap) :=
      Subtype.val_injective.comp e.symm.injective
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq
  have h₃ := finrank_map_add_finrank_inf_ker U T
  have h₄ := LinearMap.finrank_range_add_finrank_ker T'
  have h₅ := e.finrank_eq
  exact ⟨by omega, h₂⟩

/-- For a prime number `p ≥ 3` the number `(p - 1)! - p + 1` is divisible by `p`, by Wilson's
theorem. -/
theorem factorial_eq_mul_add (m : ℕ) [Fact (m + 3).Prime] :
    (m + 2)! = ((m + 2)! + 1 - (m + 3)) / (m + 3) * (m + 3) + (m + 2) := by
  have h : (m + 3) ∣ (m + 2)! + 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod (m + 3)), Nat.cast_add, Nat.cast_one]
    have := ZMod.wilsons_lemma (m + 3)
    rw [show m + 3 - 1 = m + 2 from rfl] at this
    rw [this, neg_add_cancel]
  have h₁ : m + 2 ≤ (m + 2)! := Nat.self_le_factorial _
  rw [Nat.div_mul_cancel (Nat.dvd_sub h dvd_rfl)]
  omega

/-- The same for the fixed vectors and the norms of a representation. -/
theorem finrank_fixed_of_equiv {k G M H : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] [AddCommGroup H] [Module k H] {U : Submodule k M}
    (e : U ≃ₗ[k] H) (ρ' : Representation k G M) (ρ : Representation k G H)
    (he : ∀ g z, ((e.symm (ρ g (e z)) : U) : M) = ρ' g z) {t : G}
    (h : finrank k ↥(U ⊓ LinearMap.ker (ρ' t - 1)) = finrank k (U.map ρ'.norm) + 1) :
    finrank k (LinearMap.ker (ρ t - 1)) = finrank k (LinearMap.range ρ.norm) + 1 := by
  rw [(finrank_ker_and_range_of_equiv e (ρ' t - 1) (ρ t - 1) fun z => ?_).1,
    (finrank_ker_and_range_of_equiv e ρ'.norm ρ.norm fun z => ?_).2, h]
  · rw [Representation.norm, Representation.norm, LinearMap.sum_apply, map_sum,
      Submodule.coe_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun g _ => he g z
  · rw [LinearMap.sub_apply, map_sub, Submodule.coe_sub, he, one_apply_eq_self,
      e.symm_apply_apply]
    rfl

section Homology

attribute [local instance] properPartitionMulAction covariantClass_properPartition

variable {m : ℕ} [Fact (m + 3).Prime] (k : Type) [Field k] [CharP k (m + 3)] {V : Type}
  {G : Type} [Group G] [Fintype G]

/-- **The fixed vectors in the homology of the partition lattice.** Let the cyclic group `G` with
`p = m + 3` elements act nontrivially on a set `V` with `p` elements, where `p` is an odd prime. In
`H̃_{p-3}(Π̄_V; k)`, for a field `k` of characteristic `p`, the space of the fixed vectors has one
dimension more than the space of the norms. -/
theorem finrank_fixed_partitionHomologyRep (hV : Nat.card V = m + 3) (hG : Fintype.card G = m + 3)
    {t : G} (ht : ∀ g, g ∈ Submonoid.powers t) {τ : G →* Equiv.Perm V} (hτ : τ ≠ 1) :
    let ρ : Representation k G _ := (partitionHomologyRep k V m).comp τ
    finrank k (LinearMap.ker (ρ t - 1)) = finrank k (LinearMap.range ρ.norm) + 1 := by
  intro ρ
  classical
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (PartitionVertex V) := inferInstanceAs (Finite (ProperPartition V))
  let : MulAction G V := MulAction.compHom V τ
  let : MulAction G (PartitionVertex V) := MulAction.compHom (PartitionVertex V) τ
  have hne : ∃ (g : G) (x : V), g • x ≠ x := by
    by_contra h
    push Not at h
    exact hτ (MonoidHom.ext fun g => Equiv.ext fun x => h g x)
  have hp : (m + 3).Prime := Fact.out
  have hG' : Nat.card G = m + 3 := Nat.card_eq_fintype_card.trans hG
  have hS (g : G) (s) (hs : s ∈ cxFaces (partitionComplex V)) :
      s.image (g • ·) ∈ cxFaces (partitionComplex V) :=
    image_smul_mem_linearOrderComplex (P := ProperPartition V) (τ g) s hs
  have hfree (g : G) (s) (hs : s ∈ cxFaces (partitionComplex V)) (hs' : s.Nonempty)
      (h : s.image (g • ·) = s) : g = 1 := by
    obtain ⟨v, hv⟩ := hs'
    have hs : s ∈ linearOrderComplex (ProperPartition V) :=
      hs.resolve_left fun h => (h ▸ hv : v ∈ (∅ : Finset _)) |> notMem_empty v
    have h₁ : τ g • (v : ProperPartition V) = v :=
      smul_eq_of_image_eq_linearOrderComplex (P := ProperPartition V) (τ g) s hs h v hv
    refine eq_one_of_smul_eq (hG' ▸ hp) (hV.trans hG'.symm) hne v.2.1 v.2.2 fun x y hxy => ?_
    have h₂ : setoidCongr (τ g) v.1 = v.1 := congrArg Subtype.val h₁
    rw [← h₂]
    exact (setoidCongr_apply_apply (e := τ g)).2 hxy
  have key := finrank_fixed_cycles (k := k) (ι := PartitionVertex V)
    (S := cxFaces (partitionComplex V)) (m := m) ht
    (by rw [hG]; exact CharP.cast_eq_zero k (m + 3)) hS (cxFaces_down _) (Or.inl rfl) hfree
    (isAcyclicBelow_iff.1 (isAcyclicBelow_properPartition k hV))
  refine finrank_fixed_of_equiv (partitionCyclesEquiv k hV) (chainRep k G (PartitionVertex V)) ρ
    (fun g z => ?_) key
  have h₁ : ρ g (partitionCyclesEquiv k hV z) = partitionCyclesEquiv k hV ⟨chainMap k (τ g • ·) z,
    chainMap_mem_cycles (MulAction.injective (τ g)) (hS g) z.2⟩ := rfl
  rw [h₁, (partitionCyclesEquiv k hV).symm_apply_apply]
  rfl

/-- **The homology of the partition lattice as a representation of `ℤ/p`.** Let `p = m + 3` be an
odd prime, let `k` be a field of characteristic `p`, and let a group `G` with `p` elements act
nontrivially on a set `V` with `p` elements. Then `H̃_{p-3}(Π̄_V; k)` is isomorphic, as a
representation of `G`, to the sum of `((p - 1)! - p + 1) / p` copies of the group ring `k[G]` and
one copy of the kernel of the augmentation `k[G] → k`. -/
theorem nonempty_equiv_partitionHomologyRep (hV : Nat.card V = m + 3)
    (hG : Nat.card G = m + 3) {τ : G →* Equiv.Perm V} (hτ : τ ≠ 1) :
    Nonempty (Representation.Equiv ((partitionHomologyRep k V m).comp τ)
      (((Representation.leftRegular k G).finsupp
        (Fin (((m + 2)! + 1 - (m + 3)) / (m + 3)))).prod (augmentationRep k G))) := by
  have hG' : Fintype.card G = m + 3 := Nat.card_eq_fintype_card.symm.trans hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨t, ht⟩ := IsCyclic.exists_monoid_generator (α := G)
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hfin := finrank_redHom_properPartition k hV
  have : FiniteDimensional k (RedHom k (cxFaces (partitionComplex V)) m) :=
    FiniteDimensional.of_finrank_pos (by rw [hfin]; exact Nat.factorial_pos _)
  exact nonempty_equiv_free_prod_augmentation (p := m + 3) _ ht hG'
    (finrank_fixed_partitionHomologyRep k hV hG' ht hτ) (hfin.trans (factorial_eq_mul_add m))

/-- The same with the conventions of `LatticeHomology`, for a prime number `p ≠ 2`. -/
theorem nonempty_equiv_latticeRep {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP k p]
    (hV : Nat.card V = p) (hG : Nat.card G = p) {τ : G →* Equiv.Perm V} (hτ : τ ≠ 1) :
    Nonempty (Representation.Equiv ((latticeRep k V p).comp τ)
      (((Representation.leftRegular k G).finsupp (Fin (((p - 1)! + 1 - p) / p))).prod
        (augmentationRep k G))) := by
  have h₂ := (Fact.out : p.Prime).two_le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ p by omega)
  exact nonempty_equiv_partitionHomologyRep k hV hG hτ

/-- **The top cohomology of the configuration space as a representation of `ℤ/p`** (P. V. M.
Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*, Section 6). Let
`p` be an odd prime, let `k` be a field of characteristic `p`, let `W` be a real vector space of
dimension `d ≥ 2`, and let a group `G` with `p` elements act nontrivially on a set `V` with `p`
elements. Then `H^{(d-1)(p-1)}(F(W, V); k)` is isomorphic, as a representation of `G`, to the sum of
`((p - 1)! - p + 1) / p` copies of the group ring and one copy of the kernel of the
augmentation. -/
theorem nonempty_equiv_topCohomology {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP k p]
    [Fintype V] (hV : Fintype.card V = p) (hG : Nat.card G = p) {τ : G →* Equiv.Perm V}
    (hτ : τ ≠ 1) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} (hd : 2 ≤ d)
    (hW : Module.finrank ℝ W = d) :
    Nonempty (Representation.Equiv ((permuteRep k W V ((d - 1) * (p - 1))).comp τ)
      (((Representation.leftRegular k G).finsupp (Fin (((p - 1)! + 1 - p) / p))).prod
        (augmentationRep k G))) := by
  classical
  have hp' : p.Prime := Fact.out
  have : Nonempty V := Fintype.card_pos_iff.1 (hV ▸ hp'.pos)
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_topCohomology k (ι := V) hd hW
  obtain ⟨E⟩ := nonempty_equiv_latticeRep k hp (Nat.card_eq_fintype_card.trans hV) hG hτ
  subst hV
  have hsign (g : G) : Equiv.Perm.sign (τ g) = 1 := by
    have h₁ : Equiv.Perm.sign (τ g) ^ Fintype.card V = 1 := by
      rw [← map_pow, ← map_pow, ← hG, pow_card_eq_one', map_one, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (τ g)) with h | h
    · exact h
    · rw [h, (hp'.odd_of_ne_two hp).neg_one_pow] at h₁
      exact absurd h₁ (by decide)
  let Ψ : Representation.Equiv ((latticeRep k V (Fintype.card V)).comp τ)
      ((permuteRep k W V ((d - 1) * (Fintype.card V - 1))).comp τ) :=
    Representation.Equiv.mk Φ fun g => LinearMap.ext fun x => by
      have := hΦ (τ g) x
      rw [hsign, one_pow, one_smul] at this
      exact this.symm
  exact ⟨Ψ.symm.trans E⟩

end Homology

end TopComb.PartitionRep
