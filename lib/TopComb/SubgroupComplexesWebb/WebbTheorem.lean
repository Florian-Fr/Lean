module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TopComb.SubgroupComplexes.Brown
public import TopComb.SubgroupComplexesWebb.AugmentedChains
public import TopComb.SubgroupComplexesWebb.ProjectiveChains

/-!
# Webb's theorem on the chain complexes of posets of `p`-subgroups

Let `G` be a finite group, let `p` be a prime and let `P` be a finite poset with an action of `G`,
for instance the poset `S_p(G)` of the nontrivial `p`-subgroups with the action by conjugation. If
the fixed points `P^H` are contractible for all `p`-subgroups `H ≠ 1` of `G`, then the augmented
chain complex of `P` over a field of characteristic `p`, or over a complete ring like the `p`-adic
integers, is as a complex of representations of `G` the direct sum of a complex of projective
modules and a contractible (split acyclic) complex.

* `TopComb.SubgroupComplexes.posetChainComplex`: the augmented chain complex of a poset with an
  action of `G`, as a complex in the category of representations. The chains with `n` elements are
  in degree `n`, and the empty chain is in degree `0`.
* `TopComb.SubgroupComplexes.HasContractibleFixedPoints`: the assumption on the fixed points. It
  holds for the posets `S_p(G)`, `A_p(G)` and `B_p(G)`.
* `TopComb.SubgroupComplexes.exists_iso_biprod_projective_posetChainComplex`: **Webb's theorem**.
* `TopComb.SubgroupComplexes.exists_homotopy_map_posetChainComplex_zero`: every additive functor
  that vanishes on projective modules maps the augmented chain complex to a contractible complex.
  This is true over every commutative ring in which the integers prime to `p` are units.
* `TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset`,
  `TopComb.SubgroupComplexes.exists_iso_biprod_projective_pSubgroupPoset_padicInt`: the cases of
  the poset `S_p(G)` and a field of characteristic `p` or the `p`-adic integers.

The proof constructs an equivariant contraction for a Sylow `p`-subgroup on the chains with a
nontrivial stabilizer, takes the average over the cosets, and splits an idempotent.

## References

* P. J. Webb, *A local method in group cohomology*, Comment. Math. Helv. 62 (1987), 135–167.
* P. J. Webb, *A split exact sequence of Mackey functors*, Comment. Math. Helv. 66 (1991), 34–69.
* S. Bouc, *Résolutions de foncteurs de Mackey*, Proc. Sympos. Pure Math. 63 (1998), 31–83.
-/

@[expose] public section

universe u v w

noncomputable section

open CategoryTheory CategoryTheory.Limits MulAction TauCeti.AbstractSimplicialComplex

namespace TopComb.SubgroupComplexes

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-! ### Rings in which the integers prime to `p` are units -/

/-- The integers prime to `p` are units of `k`. -/
def IsPLocal (p : ℕ) (k : Type*) [CommRing k] : Prop := ∀ n : ℕ, n.Coprime p → IsUnit (n : k)

theorem isPLocal_of_charP (p : ℕ) (k : Type*) [Field k] [CharP k p] [Fact p.Prime] :
    IsPLocal p k := by
  intro n hn
  rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff k p]
  exact fun h => (Fact.out : p.Prime).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hn h dvd_rfl)

/-- A local ring whose residue field has characteristic `p` is `p`-local. -/
theorem isPLocal_of_isLocalRing (p : ℕ) (k : Type*) [CommRing k] [IsLocalRing k]
    [CharP (IsLocalRing.ResidueField k) p] [Fact p.Prime] : IsPLocal p k := by
  intro n hn
  have := isPLocal_of_charP p (IsLocalRing.ResidueField k) n hn
  rw [← map_natCast (IsLocalRing.residue k)] at this
  exact (isUnit_map_iff (IsLocalRing.residue k) _).1 this

theorem isPLocal_padicInt (p : ℕ) [Fact p.Prime] : IsPLocal p ℤ_[p] := by
  intro n hn
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact hn.symm

/-- The `p`-adic integers have the finite exchange property. -/
theorem hasFiniteExchange_padicInt (p : ℕ) [Fact p.Prime] : HasFiniteExchange ℤ_[p] :=
  have : IsArtinianRing (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) :=
    inferInstanceAs (IsArtinianRing (IsLocalRing.ResidueField ℤ_[p]))
  hasFiniteExchange_of_isAdicComplete (IsLocalRing.maximalIdeal ℤ_[p])

/-! ### Webb's theorem for posets with contractible fixed points -/

section Poset

variable (p : ℕ) (k G : Type u) [CommRing k] [Group G] [Finite G] (P : Type u) [PartialOrder P]
  [MulAction G P]

/-- The posets of the fixed points `P^H` are contractible for all `p`-subgroups `H ≠ 1` of `G`. -/
def HasContractibleFixedPoints (p : ℕ) (G : Type*) [Group G] (P : Type*) [PartialOrder P]
    [MulAction G P] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H →
    ContractibleSpace (orderComplex (fixedPoints H P)).Realization

variable [CovariantClass G P (· • ·) (· ≤ ·)]

/-- The augmented chain complex of a poset with an action of `G`, as a chain complex of
representations of `G`. The chains with `n` elements form a basis of the module in degree `n`. -/
def posetChainComplex : ChainComplex (Rep.{u} k G) ℕ :=
  permComplex (isPermComplex_chainBoundary P G k)

variable {p k G P} [Finite P]

private theorem isFixedAcyclic_of_hasContractibleFixedPoints
    (hP : HasContractibleFixedPoints p G P) (S : Sylow p G) (H : Subgroup G) (hH : H ≤ S.1)
    (hne : H ≠ ⊥) : IsFixedAcyclic (chainBoundary P k) H :=
  have := hP H hne (S.isPGroup.to_le hH)
  isFixedAcyclic_chainBoundary_of_contractibleSpace k H

private theorem isUnit_index_sylow [Fact p.Prime] (hk : IsPLocal p k) (S : Sylow p G) :
    IsUnit (S.1.index : k) :=
  hk _ (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 S.not_dvd_index).symm)

/-- The augmented chain complex is projective up to homotopy: there is an endomorphism `φ` that is
homotopic to zero, such that `1 - φ` factors in every degree through a projective module. This holds
over every commutative ring in which the integers prime to `p` are units. -/
theorem exists_homotopy_zero_factor_projective_posetChainComplex [Fact p.Prime]
    (hk : IsPLocal p k) (hP : HasContractibleFixedPoints p G P) :
    ∃ φ : posetChainComplex k G P ⟶ posetChainComplex k G P, Nonempty (Homotopy φ 0) ∧
      ∀ n, ∃ (F : Rep.{u} k G) (_ : Projective F) (a : (posetChainComplex k G P).X n ⟶ F)
        (b : F ⟶ (posetChainComplex k G P).X n),
          (𝟙 (posetChainComplex k G P) - φ).f n = a ≫ b := by
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  exact exists_homotopy_zero_factor_projective _ S.1 (isUnit_index_sylow hk S)
    (isFixedAcyclic_of_hasContractibleFixedPoints hP S)

/-- **Webb's split exact sequences** (P. J. Webb, *A local method in group cohomology*, 1987, and
*A split exact sequence of Mackey functors*, 1991). Let `P` be a finite poset with an action of a
finite group `G` such that the fixed points of all `p`-subgroups `H ≠ 1` are contractible, and let
`k` be a commutative ring in which the integers prime to `p` are units. Then every additive functor
on the category of representations that vanishes on projective modules maps the augmented chain
complex of `P` to a contractible complex. -/
theorem exists_homotopy_map_posetChainComplex_zero [Fact p.Prime] (hk : IsPLocal p k)
    (hP : HasContractibleFixedPoints p G P) {𝒟 : Type v} [Category.{w} 𝒟] [Preadditive 𝒟]
    (F : Rep.{u} k G ⥤ 𝒟) [F.Additive] (hF : ∀ A : Rep.{u} k G, Projective A → 𝟙 (F.obj A) = 0) :
    Nonempty (Homotopy (𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (posetChainComplex k G P))) 0) := by
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  exact exists_homotopy_map_zero _ S.1 (isUnit_index_sylow hk S)
    (isFixedAcyclic_of_hasContractibleFixedPoints hP S) F hF

/-- **Webb's theorem** (P. J. Webb, *A split exact sequence of Mackey functors*, 1991). Let `P` be a
finite poset with an action of a finite group `G` such that the fixed points of all `p`-subgroups
`H ≠ 1` are contractible. Let `k` be a field of characteristic `p`, or a complete Noetherian local
ring whose residue field has characteristic `p`. Then the augmented chain complex of `P` with
coefficients in `k` is, as a complex of representations of `G`, the direct sum of a complex of
projective modules and a contractible complex. -/
theorem exists_iso_biprod_projective_posetChainComplex [Fact p.Prime] (hk : IsPLocal p k)
    (hk' : HasFiniteExchange k) (hP : HasContractibleFixedPoints p G P) :
    ∃ Q A : ChainComplex (Rep.{u} k G) ℕ, (∀ n, Projective (Q.X n)) ∧
      Nonempty (Homotopy (𝟙 A) 0) ∧ Nonempty (posetChainComplex k G P ≅ Q ⊞ A) := by
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  have := Fintype.ofFinite P
  refine exists_iso_biprod_projective_permComplex hk' (Fintype.card P + 1) (fun n hn => ⟨fun s =>
    ?_⟩) _ S.1 (isUnit_index_sylow hk S) (isFixedAcyclic_of_hasContractibleFixedPoints hP S)
  have := s.1.card_le_univ
  rw [s.2.2] at this
  omega

end Poset

/-! ### The posets of `p`-subgroups -/

section PSubgroups

variable (p : ℕ) (G : Type*) [Group G] [Fact p.Prime]

/-- **Fixed points in `S_p(G)`** (D. Quillen, *Homotopy properties of the poset of nontrivial
`p`-subgroups of a group*, 1978): they are contractible for every `p`-subgroup `H ≠ 1`. -/
theorem hasContractibleFixedPoints_pSubgroupPoset [Finite G] :
    HasContractibleFixedPoints p G (PSubgroupPoset p G) := fun H hne hH =>
  contractibleSpace_fixedPoints_pSubgroupPoset ⟨H, hne, (natCard_eq_pow_iff_isPGroup p).2 hH⟩ le_rfl
    Subgroup.le_normalizer

variable {p G}

/-- An equivariant homotopy restricts to the fixed points. -/
theorem homotopic_fixedPoints {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {f f' : EquivariantMap G X Y}
    (h : EquivariantHomotopic f f') (H : Subgroup G) (r r' : C(fixedPoints H X, fixedPoints H Y))
    (hr : ∀ x, (r x : Y) = f x) (hr' : ∀ x, (r' x : Y) = f' x) : r.Homotopic r' := by
  obtain ⟨F⟩ := h
  refine ⟨⟨⟨fun z => ⟨F.toHomotopy (z.1, z.2.1), fun g => ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · change g.1 • F.toHomotopy (z.1, z.2.1) = _
    rw [← F.prop', show g.1 • z.2.1 = z.2.1 from z.2.2 g]
  · exact (F.toHomotopy.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact Subtype.ext ((F.toHomotopy.map_zero_left x.1).trans (hr x).symm)
  · exact Subtype.ext ((F.toHomotopy.map_one_left x.1).trans (hr' x).symm)

/-- An equivariant homotopy equivalence restricts to a homotopy equivalence of the fixed points. -/
def fixedPointsHomotopyEquiv {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (e : EquivariantHomotopyEquiv G X Y)
    (H : Subgroup G) : ContinuousMap.HomotopyEquiv (fixedPoints H X) (fixedPoints H Y) where
  toFun := ⟨fun x => ⟨e.toFun x.1, fun g => (e.toFun.map_smul g.1 x.1).symm.trans
    (congrArg e.toFun (x.2 g))⟩, (e.toFun.toContinuousMap.continuous.comp
      continuous_subtype_val).subtype_mk _⟩
  invFun := ⟨fun x => ⟨e.invFun x.1, fun g => (e.invFun.map_smul g.1 x.1).symm.trans
    (congrArg e.invFun (x.2 g))⟩, (e.invFun.toContinuousMap.continuous.comp
      continuous_subtype_val).subtype_mk _⟩
  left_inv := homotopic_fixedPoints e.left_inv H _ _ (fun _ => rfl) fun _ => rfl
  right_inv := homotopic_fixedPoints e.right_inv H _ _ (fun _ => rfl) fun _ => rfl

omit [Fact p.Prime] in
/-- The contractibility of the fixed points is invariant under equivariant homotopy equivalences. -/
theorem HasContractibleFixedPoints.of_equivariantHomotopyEquiv [Finite G] {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] [MulAction G P] [MulAction G Q]
    [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)]
    (hQ : HasContractibleFixedPoints p G Q)
    (e : EquivariantHomotopyEquiv G (orderComplex P).Realization (orderComplex Q).Realization) :
    HasContractibleFixedPoints p G P := by
  classical
  intro H hne hH
  have := hQ H hne hH
  have h1 := fixedPointsOrderComplexHomeomorph (P := P) (smul_eq_of_smul_le_of_finite (G := G)) H
  have h2 := fixedPointsOrderComplexHomeomorph (P := Q) (smul_eq_of_smul_le_of_finite (G := G)) H
  exact ((h1.toHomotopyEquiv.trans (fixedPointsHomotopyEquiv e H)).trans
    h2.symm.toHomotopyEquiv).contractibleSpace

variable (p G)

/-- The fixed points of the `p`-subgroups `H ≠ 1` in the poset `A_p(G)` of the nontrivial elementary
abelian `p`-subgroups are contractible. -/
theorem hasContractibleFixedPoints_elementaryPSubgroupPoset [Finite G] :
    HasContractibleFixedPoints p G (ElementaryPSubgroupPoset p G) := by
  classical
  obtain ⟨e, -⟩ := exists_equivariantHomotopyEquiv_elementaryPSubgroupPoset p G
  exact (hasContractibleFixedPoints_pSubgroupPoset p G).of_equivariantHomotopyEquiv e

/-- The fixed points of the `p`-subgroups `H ≠ 1` in the poset `B_p(G)` of the nontrivial radical
`p`-subgroups are contractible. -/
theorem hasContractibleFixedPoints_radicalPSubgroupPoset [Finite G] :
    HasContractibleFixedPoints p G (RadicalPSubgroupPoset p G) := by
  classical
  obtain ⟨e, -⟩ := exists_equivariantHomotopyEquiv_radicalPSubgroupPoset p G
  exact (hasContractibleFixedPoints_pSubgroupPoset p G).of_equivariantHomotopyEquiv e

end PSubgroups

section Main

variable (p : ℕ) [Fact p.Prime]

/-- **Webb's theorem for the poset of `p`-subgroups** (P. J. Webb, *A split exact sequence of Mackey
functors*, 1991). Let `G` be a finite group and let `k` be a field of characteristic `p`. The
augmented chain complex over `k` of the poset `S_p(G)` of the nontrivial `p`-subgroups is, as a
complex of representations of `G`, the direct sum of a complex of projective modules and a
contractible complex. -/
theorem exists_iso_biprod_projective_pSubgroupPoset (k G : Type u) [Field k] [CharP k p] [Group G]
    [Finite G] :
    ∃ Q A : ChainComplex (Rep.{u} k G) ℕ, (∀ n, Projective (Q.X n)) ∧
      Nonempty (Homotopy (𝟙 A) 0) ∧
        Nonempty (posetChainComplex k G (PSubgroupPoset p G) ≅ Q ⊞ A) :=
  exists_iso_biprod_projective_posetChainComplex (isPLocal_of_charP p k)
    (hasFiniteExchange_of_isArtinianRing k) (hasContractibleFixedPoints_pSubgroupPoset p G)

/-- **Webb's theorem over the `p`-adic integers.** The augmented chain complex over `ℤ_[p]` of the
poset `S_p(G)` of the nontrivial `p`-subgroups of a finite group `G` is the direct sum of a complex
of projective modules and a contractible complex. -/
theorem exists_iso_biprod_projective_pSubgroupPoset_padicInt (G : Type) [Group G] [Finite G] :
    ∃ Q A : ChainComplex (Rep.{0} ℤ_[p] G) ℕ, (∀ n, Projective (Q.X n)) ∧
      Nonempty (Homotopy (𝟙 A) 0) ∧
        Nonempty (posetChainComplex ℤ_[p] G (PSubgroupPoset p G) ≅ Q ⊞ A) :=
  exists_iso_biprod_projective_posetChainComplex (isPLocal_padicInt p)
    (hasFiniteExchange_padicInt p) (hasContractibleFixedPoints_pSubgroupPoset p G)

end Main

end TopComb.SubgroupComplexes
