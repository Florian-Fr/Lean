module

public import TopComb.PartitionLatticeRepresentation.CyclicModules
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Representations of cyclic groups of prime order in characteristic `p`

Let `k` be a field of characteristic `p`, and let `G` be a group with `p` elements and with the
generator `t`. This module identifies the group ring `k[G]` and the kernel of the augmentation
`k[G] → k` with the Jordan blocks of the sizes `p` and `p - 1`, and gives a criterion for a
representation of `G` to be the sum of copies of the group ring and of one copy of the kernel of the
augmentation.

## Main definitions and results

* `augmentationMap k G`, `augmentationRep k G`: the augmentation, and its kernel as a
  representation.
* `nonempty_equiv_free_prod_augmentation`: a representation `W` such that the fixed vectors modulo
  the norms have the dimension `1` and with `dim W = c p + (p - 1)` is isomorphic to
  `k[G]^c ⊕ ker (k[G] → k)`.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.PartitionRep

variable (k G : Type*) [Field k] [Group G]

/-- The augmentation `k[G] → k`, the sum of the coefficients. -/
def augmentationMap : MonoidAlgebra k G →ₗ[k] k :=
  Finsupp.linearCombination k (fun _ => (1 : k)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

variable {k G} in
omit [Group G] in
theorem augmentationMap_single (g : G) (r : k) :
    augmentationMap k G (MonoidAlgebra.single g r) = r :=
  (Finsupp.linearCombination_single k r g).trans (mul_one r)

theorem augmentationMap_leftRegular (g : G) (x : MonoidAlgebra k G) :
    augmentationMap k G (Representation.leftRegular k G g x) = augmentationMap k G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single h r => rw [Representation.ofMulAction_single, augmentationMap_single,
      augmentationMap_single]

/-- **The kernel of the augmentation** `k[G] → k` as a representation of `G`. -/
def augmentationRep : Representation k G (LinearMap.ker (augmentationMap k G)) :=
  (Representation.leftRegular k G).subrepresentation _ fun g x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker, augmentationMap_leftRegular, LinearMap.mem_ker.1 hx]

theorem coe_augmentationRep (g : G) (x : LinearMap.ker (augmentationMap k G)) :
    (augmentationRep k G g x : MonoidAlgebra k G) = Representation.leftRegular k G g x := rfl

variable {k G} {t : G}

omit [Group G] in
theorem finrank_monoidAlgebra [Fintype G] : finrank k (MonoidAlgebra k G) = Fintype.card G :=
  finrank_eq_card_basis (MonoidAlgebra.basis G k)

instance finite_monoidAlgebra [Finite G] : FiniteDimensional k (MonoidAlgebra k G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G k)

theorem finrank_ker_augmentationMap [Fintype G] :
    finrank k (LinearMap.ker (augmentationMap k G)) = Fintype.card G - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (augmentationMap k G)
  have hs : LinearMap.range (augmentationMap k G) = ⊤ :=
    LinearMap.range_eq_top.2 fun r => ⟨_, augmentationMap_single 1 r⟩
  rw [hs, finrank_top, finrank_self, finrank_monoidAlgebra] at h
  omega

/-- A representation of `G` on `W` with its values at a generator. -/
theorem apply_eq_of_generator_eq {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W']
    [Module k W'] (ρ : Representation k G W) (ρ' : Representation k G W') (E : W ≃ₗ[k] W')
    (ht : ∀ g, g ∈ Submonoid.powers t) (h : ∀ x, E (ρ t x) = ρ' t (E x)) (g : G) (x : W) :
    E (ρ g x) = ρ' g (E x) := by
  obtain ⟨n, rfl⟩ := ht g
  change E (ρ (t ^ n) x) = ρ' (t ^ n) (E x)
  induction n with
  | zero => rw [pow_zero, map_one, map_one, one_apply_eq_self, one_apply_eq_self]
  | succ n ih => rw [pow_succ', map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

section Prime

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Fintype G]

/-- The group ring of a cyclic group with `p` elements is a Jordan block of size `p`. -/
theorem exists_shiftSpace_equiv_groupRing (ht : ∀ g, g ∈ Submonoid.powers t)
    (hG : Fintype.card G = p) : ∃ e : ShiftSpace k p ≃ₗ[k] MonoidAlgebra k G,
      ∀ x, e (shiftMap k p x) = (Representation.leftRegular k G t - 1) (e x) := by
  have hpow : Representation.leftRegular k G t ^ p = 1 := by
    rw [← map_pow, ← hG, pow_card_eq_one, map_one]
  refine exists_equiv_shiftSpace_of_cyclic _ (MonoidAlgebra.single 1 1)
    (by rw [sub_one_pow_eq_zero (k := k) hpow, LinearMap.zero_apply])
    (finrank_monoidAlgebra.trans hG) fun U hU hU' => ?_
  have h (n : ℕ) : MonoidAlgebra.single (t ^ n) (1 : k) ∈ U := by
    induction n with
    | zero => exact (pow_zero t).symm ▸ hU
    | succ n ih =>
      have h₁ := add_mem (hU' _ ih) ih
      rw [LinearMap.sub_apply, one_apply_eq_self, sub_add_cancel,
        Representation.ofMulAction_single, smul_eq_mul, ← pow_succ'] at h₁
      exact h₁
  rw [eq_top_iff, ← (MonoidAlgebra.basis G k).span_eq, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨n, rfl⟩ := ht g
  rw [MonoidAlgebra.basis_apply]
  exact h n

/-- The kernel of the augmentation of the group ring of a cyclic group with `p` elements is a Jordan
block of size `p - 1`. -/
theorem exists_shiftSpace_equiv_augmentation (ht : ∀ g, g ∈ Submonoid.powers t)
    (hG : Fintype.card G = p) :
    ∃ e : ShiftSpace k (p - 1) ≃ₗ[k] LinearMap.ker (augmentationMap k G),
      ∀ x, e (shiftMap k (p - 1) x) = (augmentationRep k G t - 1) (e x) := by
  have hp : p.Prime := Fact.out
  have hpow : Representation.leftRegular k G t ^ p = 1 := by
    rw [← map_pow, ← hG, pow_card_eq_one, map_one]
  let δ (g : G) : MonoidAlgebra k G := MonoidAlgebra.single g 1
  have hδ (g : G) : δ g - δ 1 ∈ LinearMap.ker (augmentationMap k G) := by
    rw [LinearMap.mem_ker, map_sub, augmentationMap_single, augmentationMap_single, sub_self]
  have hcoe (j : ℕ) (x : LinearMap.ker (augmentationMap k G)) :
      (((augmentationRep k G t - 1) ^ j) x : MonoidAlgebra k G) =
        ((Representation.leftRegular k G t - 1) ^ j) x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      rfl
  refine exists_equiv_shiftSpace_of_cyclic _ ⟨δ t - δ 1, hδ t⟩ ?_
    (finrank_ker_augmentationMap.trans (by rw [hG])) fun U hU hU' => ?_
  · refine Subtype.ext ((hcoe _ _).trans ?_)
    have h₁ : δ t - δ 1 = (Representation.leftRegular k G t - 1) (δ 1) := by
      rw [LinearMap.sub_apply, one_apply_eq_self, Representation.ofMulAction_single, smul_eq_mul,
        mul_one]
    change ((Representation.leftRegular k G t - 1) ^ (p - 1)) (δ t - δ 1) = 0
    rw [h₁, ← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel hp.one_le,
      sub_one_pow_eq_zero (k := k) hpow, LinearMap.zero_apply]
  · have h (n : ℕ) : δ (t ^ n) - δ 1 ∈ U.map (LinearMap.ker (augmentationMap k G)).subtype := by
      induction n with
      | zero =>
        rw [pow_zero, sub_self]
        exact zero_mem _
      | succ n ih =>
        obtain ⟨u, hu, hu'⟩ := ih
        refine ⟨((augmentationRep k G t - 1) u + u) + ⟨δ t - δ 1, hδ t⟩,
          add_mem (add_mem (hU' u hu) hu) hU, ?_⟩
        rw [LinearMap.sub_apply, one_apply_eq_self, sub_add_cancel]
        change Representation.leftRegular k G t u + (δ t - δ 1) = _
        change (u : MonoidAlgebra k G) = _ at hu'
        rw [hu', map_sub, Representation.ofMulAction_single, Representation.ofMulAction_single,
          smul_eq_mul, smul_eq_mul, mul_one, ← pow_succ', sub_add_sub_cancel]
    have h' (x : MonoidAlgebra k G) : x - augmentationMap k G x • δ 1 ∈
        U.map (LinearMap.ker (augmentationMap k G)).subtype := by
      induction x using MonoidAlgebra.induction_linear with
      | zero =>
        rw [map_zero, zero_smul, sub_zero]
        exact zero_mem _
      | add x y hx hy =>
        rw [map_add, add_smul, add_sub_add_comm]
        exact add_mem hx hy
      | single g r =>
        obtain ⟨n, rfl⟩ := ht g
        have h₁ : MonoidAlgebra.single (t ^ n) r = r • δ (t ^ n) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        change MonoidAlgebra.single (t ^ n) r -
          augmentationMap k G (MonoidAlgebra.single (t ^ n) r) • δ 1 ∈ _
        rw [augmentationMap_single, h₁, ← smul_sub]
        exact Submodule.smul_mem _ r (h n)
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨u, hu, hu'⟩ := h' x
    rw [LinearMap.mem_ker.1 x.2, zero_smul, sub_zero] at hu'
    exact Subtype.ext hu' ▸ hu

/-- **Representations with one summand that is not free.** Let `G` be a cyclic group with `p`
elements and the generator `t`, let `k` be a field of characteristic `p`, and let `W` be a
representation of `G` such that the space of the fixed vectors has one dimension more than the space
of the norms, and `dim W = c p + (p - 1)`. Then `W` is isomorphic to the sum of `c` copies of the
group ring and one copy of the kernel of the augmentation `k[G] → k`. -/
theorem nonempty_equiv_free_prod_augmentation {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ : Representation k G W) (ht : ∀ g, g ∈ Submonoid.powers t)
    (hG : Fintype.card G = p)
    (h : finrank k (LinearMap.ker (ρ t - 1)) = finrank k (LinearMap.range ρ.norm) + 1) {c : ℕ}
    (hc : finrank k W = c * p + (p - 1)) :
    Nonempty (ρ.Equiv (((Representation.leftRegular k G).finsupp (Fin c)).prod
      (augmentationRep k G))) := by
  have hp : p.Prime := Fact.out
  have hpow : ρ t ^ p = 1 := by rw [← map_pow, ← hG, pow_card_eq_one, map_one]
  have hord : orderOf t = p := (orderOf_eq_card_of_forall_mem_powers ht).trans
    (Nat.card_eq_fintype_card.trans hG)
  have hnorm : ρ.norm = ∑ i ∈ range p, ρ t ^ i := by
    rw [Representation.norm, ← hord]
    refine (sum_bij (fun i _ => t ^ i) (fun _ _ => mem_univ _) (fun i hi j hj hij => ?_)
      (fun g _ => ?_) fun i _ => (map_pow ρ t i).symm).symm
    · exact pow_injOn_Iio_orderOf (Set.mem_Iio.2 (mem_range.1 hi)) (Set.mem_Iio.2 (mem_range.1 hj))
        hij
    · obtain ⟨n, hn⟩ := ht g
      exact ⟨n % orderOf t, mem_range.2 (Nat.mod_lt _ (hord ▸ hp.pos)),
        (pow_mod_orderOf t n).trans hn⟩
  rw [hnorm] at h
  obtain ⟨E, hE⟩ := exists_equiv_of_finrank hpow h hc
  obtain ⟨e, he⟩ := exists_shiftSpace_equiv_groupRing (k := k) ht hG
  obtain ⟨e', he'⟩ := exists_shiftSpace_equiv_augmentation (k := k) ht hG
  let F : W ≃ₗ[k] (Fin c →₀ MonoidAlgebra k G) × LinearMap.ker (augmentationMap k G) :=
    E.trans (LinearEquiv.prodCongr
      ((LinearEquiv.piCongrRight fun _ => e).trans (Finsupp.linearEquivFunOnFinite k _ _).symm) e')
  have hfin (f : Fin c →₀ MonoidAlgebra k G) (i : Fin c) :
      (Representation.leftRegular k G).finsupp (Fin c) t f i =
        Representation.leftRegular k G t (f i) := by
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, Finsupp.zero_apply, map_zero]
    | add f f' hf hf' => rw [map_add, Finsupp.add_apply, hf, hf', Finsupp.add_apply, map_add]
    | single j x =>
      rw [Representation.finsupp_single]
      by_cases hj : i = j
      · rw [hj, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj, map_zero]
  have hF (x : W) : F (ρ t x) =
      ((Representation.leftRegular k G).finsupp (Fin c)).prod (augmentationRep k G) t (F x) := by
    have h₁ : ρ t x = (ρ t - 1) x + x := by
      rw [LinearMap.sub_apply, one_apply_eq_self, sub_add_cancel]
    refine Prod.ext (Finsupp.ext fun i => ?_) ?_
    · refine Eq.trans ?_ (hfin (F x).1 i).symm
      change e ((E (ρ t x)).1 i) = Representation.leftRegular k G t (e ((E x).1 i))
      rw [h₁, map_add, hE, Prod.fst_add, Pi.add_apply, map_add, he, LinearMap.sub_apply,
        one_apply_eq_self, sub_add_cancel]
    · change e' (E (ρ t x)).2 = augmentationRep k G t (e' (E x).2)
      rw [h₁, map_add, hE, Prod.snd_add, map_add, he', LinearMap.sub_apply, one_apply_eq_self,
        sub_add_cancel]
  exact ⟨Representation.Equiv.mk F fun g => LinearMap.ext fun x =>
    apply_eq_of_generator_eq ρ _ F ht hF g x⟩

end Prime

end TopComb.PartitionRep
