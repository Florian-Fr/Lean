module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import TopComb.CohenMacaulay.SubspaceLattice
public import TopComb.SubgroupComplexes.Stabilizers

/-!
# The poset of `p`-subgroups of the general linear group

Let `K` be a finite field of characteristic `p` and `V` a finite-dimensional vector space over `K`.

* `TopComb.SubgroupComplexes.contractibleSpace_fixedPoints_properSubspaces`: if a group `H` of
  linear automorphisms of `V` has a normal `p`-subgroup different from `1`, then the poset of the
  subspaces `W` with `H W = W` that are different from `0` and `V` is contractible.
* `TopComb.SubgroupComplexes.nonempty_equivariantHomotopyEquiv_generalLinear`: **Quillen's theorem**:
  the poset `S_p(GL(V))` is `GL(V)`-homotopy equivalent to the poset of the subspaces of `V` that are
  different from `0` and `V`, that is, to the building of `GL(V)`.
* `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereWedge_generalLinear`,
  `TopComb.SubgroupComplexes.nonempty_homotopyEquiv_sphereBouquet_matrix`: for `n = dim V ≥ 2` and
  `q = |K|` the poset `S_p(GL_n(K))` is homotopy equivalent to a wedge of `q ^ (n choose 2)` spheres
  of dimension `n - 2`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial `p`-subgroups of a group*, Adv. Math.
  28 (1978), 101–128.
* L. Solomon, *The Steinberg character of a finite group with BN-pair*, in: Theory of Finite Groups
  (Harvard, 1968), Benjamin, 1969, 213–221.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike Module
open scoped ContinuousMap Pointwise

namespace TopComb.SubgroupComplexes

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

universe u

variable {p : ℕ} {K : Type*} {V : Type u} [Field K] [AddCommGroup V] [Module K V]

variable (K V) in
/-- The poset of the subspaces of `V` that are different from `0` and `V`. -/
abbrev ProperSubspace : Type _ := {W : Submodule K V // W ≠ ⊥ ∧ W ≠ ⊤}

/-- The group of the linear automorphisms of `V` acts on the poset of the proper subspaces. -/
scoped instance properSubspaceMulAction : MulAction (V ≃ₗ[K] V) (ProperSubspace K V) where
  smul g W := ⟨g • W.1, fun h => W.2.1 (by
      rw [← inv_smul_smul g W.1, h, Submodule.smul_bot']), fun h => W.2.2 (by
      rw [← inv_smul_smul g W.1, h]
      exact (Submodule.map_equiv_eq_comap_symm (g⁻¹ : V ≃ₗ[K] V) ⊤).trans (Submodule.comap_top _))⟩
  one_smul W := Subtype.ext (one_smul _ W.1)
  mul_smul g h W := Subtype.ext (mul_smul g h W.1)

scoped instance covariantClass_properSubspace :
    CovariantClass (V ≃ₗ[K] V) (ProperSubspace K V) (· • ·) (· ≤ ·) :=
  ⟨fun g W W' h => show g • W.1 ≤ g • W'.1 from smul_mono_right g h⟩

theorem smul_properSubspace_eq_iff [Finite V] {g : V ≃ₗ[K] V} {W : ProperSubspace K V} :
    g • W = W ↔ ∀ w ∈ W.1, g w ∈ W.1 := by
  constructor
  · intro h w hw
    have : g • w ∈ g • W.1 := Submodule.smul_mem_pointwise_smul w g W.1 hw
    rwa [show g • W.1 = W.1 from congrArg Subtype.val h] at this
  · intro h
    have hle : g • W.1 ≤ W.1 := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      exact h w hw
    refine Subtype.ext (SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle ?_
      (Set.toFinite _)))
    exact (Set.ncard_smul_set g (W.1 : Set V)).ge

/-- The subspace of the vectors fixed by a group `P` of linear automorphisms. -/
def fixedSubspace (P : Subgroup (V ≃ₗ[K] V)) : Submodule K V where
  carrier := {v | ∀ g ∈ P, g v = v}
  add_mem' hv hw g hg := by rw [map_add, hv g hg, hw g hg]
  zero_mem' g _ := map_zero g
  smul_mem' c v hv g hg := by rw [map_smul, hv g hg]

theorem mem_fixedSubspace {P : Subgroup (V ≃ₗ[K] V)} {v : V} :
    v ∈ fixedSubspace P ↔ ∀ g ∈ P, g v = v := Iff.rfl

section Prime

variable [Fact p.Prime] [CharP K p] [Finite V]

/-- A `p`-group of linear automorphisms in characteristic `p` that maps a subspace `W ≠ 0` to itself
fixes a vector of `W` different from `0`. -/
theorem inf_fixedSubspace_ne_bot {P : Subgroup (V ≃ₗ[K] V)} (hP : IsPGroup p P) {W : Submodule K V}
    (hW : W ≠ ⊥) (hPW : ∀ g ∈ P, ∀ w ∈ W, g w ∈ W) : W ⊓ fixedSubspace P ≠ ⊥ := by
  let _ : MulAction P W :=
    { smul := fun g w => ⟨g.1 w.1, hPW g.1 g.2 w.1 w.2⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨w, hwW, hw⟩ := W.exists_mem_ne_zero_of_ne_bot hW
  have hdvd : p ∣ Nat.card W := by
    have ho : addOrderOf (⟨w, hwW⟩ : W) = p := by
      refine addOrderOf_eq_prime ?_ fun h => hw (congrArg Subtype.val h)
      refine Subtype.ext ?_
      change p • w = 0
      rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
    exact ho ▸ addOrderOf_dvd_natCard _
  obtain ⟨v, hv, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hdvd
    (a := 0) fun g => Subtype.ext (map_zero g.1)
  exact fun h => hne (Subtype.ext ((Submodule.eq_bot_iff _).1 h v.1
    ⟨v.2, fun g hg => congrArg Subtype.val (hv ⟨g, hg⟩)⟩).symm)

/-- **Invariant subspaces** (D. Quillen, 1978). Let `H` be a group of linear automorphisms
of `V` with a normal `p`-subgroup `P ≠ 1`, where `p` is the characteristic. Then the poset of the
subspaces `W` with `H W = W` that are different from `0` and `V` is contractible, through
`W ≥ W^P ≤ V^P`. -/
theorem contractibleSpace_fixedPoints_properSubspaces {H : Subgroup (V ≃ₗ[K] V)}
    (P : PSubgroupPoset p (V ≃ₗ[K] V)) (hPH : P.1 ≤ H)
    (hHP : H ≤ Subgroup.normalizer (P.1 : Set (V ≃ₗ[K] V))) :
    ContractibleSpace
      (orderComplex (MulAction.fixedPoints H (ProperSubspace K V))).Realization := by
  classical
  have := finite_of_natCard_eq_pow P.2.2
  have hP : IsPGroup p P.1 := IsPGroup.iff_card.2 P.2.2
  have htop : fixedSubspace P.1 ≠ ⊤ := fun h => P.2.1 ((Subgroup.eq_bot_iff_forall _).2
    fun g hg => LinearEquiv.ext fun v => mem_fixedSubspace.1 (h ▸ Submodule.mem_top) g hg)
  have hV : (⊤ : Submodule K V) ≠ ⊥ := fun h => htop (by
    rw [eq_top_iff, h]
    exact bot_le)
  have hbot : fixedSubspace P.1 ≠ ⊥ := by
    simpa using inf_fixedSubspace_ne_bot hP hV fun _ _ _ _ => Submodule.mem_top
  have hH {h : V ≃ₗ[K] V} (hh : h ∈ H) {v : V} (hv : v ∈ fixedSubspace P.1) :
      h v ∈ fixedSubspace P.1 := fun g hg => by
    have := hv _ ((Subgroup.mem_normalizer_iff'.1 (hHP hh) (h⁻¹ * g)).2 (by
      rwa [mul_inv_cancel_left]))
    exact (LinearEquiv.symm_apply_eq h).1 this
  let Y := MulAction.fixedPoints H (ProperSubspace K V)
  let f : Y →o Y :=
    { toFun := fun W => ⟨⟨W.1.1 ⊓ fixedSubspace P.1, inf_fixedSubspace_ne_bot hP W.1.2.1
          fun g hg => smul_properSubspace_eq_iff.1 (W.2 ⟨g, hPH hg⟩),
          fun h => htop (top_le_iff.1 (h.ge.trans inf_le_right))⟩,
        fun h => smul_properSubspace_eq_iff.2 fun w hw =>
          ⟨smul_properSubspace_eq_iff.1 (W.2 h) w hw.1, hH h.2 hw.2⟩⟩
      monotone' := fun W W' h => inf_le_inf_right _ (show W.1.1 ≤ W'.1.1 from h) }
  let W₀ : Y := ⟨⟨fixedSubspace P.1, hbot, htop⟩,
    fun h => smul_properSubspace_eq_iff.2 fun w hw => hH h.2 hw⟩
  have := Nerve.contractibleSpace_realization_orderComplex_of_zigzag' (P := Yᵒᵈ) f.dual
    (OrderHom.const _ (OrderDual.toDual W₀)) (OrderDual.toDual W₀)
    (fun W => show W.ofDual.1.1 ⊓ fixedSubspace P.1 ≤ W.ofDual.1.1 from inf_le_left)
    (fun W => show W.ofDual.1.1 ⊓ fixedSubspace P.1 ≤ fixedSubspace P.1 from inf_le_right)
    fun _ => le_rfl
  exact (Nerve.orderComplexDualHomeomorph Y).contractibleSpace

/-- The group of the linear automorphisms `g` with `g w = w` for `w ∈ W` and `g v - v ∈ W` for all
`v`. It is isomorphic to `Hom(V/W, W)`. -/
def transvectionSubgroup (W : Submodule K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | (∀ w ∈ W, g w = w) ∧ ∀ v, g v - v ∈ W}
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨fun w hw => ?_, fun v => ?_⟩
    · rw [mul_apply_eq_comp, hh w hw, hg w hw]
    · rw [mul_apply_eq_comp, ← sub_add_sub_cancel _ (h v)]
      exact W.add_mem (hg' _) (hh' v)
  one_mem' := ⟨fun _ _ => rfl, fun v => by simp⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    have hg₁ : ∀ w ∈ W, g⁻¹ w = w := fun w hw => (LinearEquiv.symm_apply_eq g).2 (hg w hw).symm
    refine ⟨hg₁, fun v => ?_⟩
    have h : g (g⁻¹ v) = v := LinearEquiv.apply_symm_apply g v
    have := hg' (g⁻¹ v)
    rw [h] at this
    rw [← neg_sub]
    exact W.neg_mem this

omit [Fact p.Prime] [Finite V] in
theorem isPGroup_transvectionSubgroup (W : Submodule K V) :
    IsPGroup p (transvectionSubgroup W) := by
  refine fun g => ⟨1, Subtype.ext (LinearEquiv.ext fun v => ?_)⟩
  have key (n : ℕ) : (g.1 ^ n) v = v + n • (g.1 v - v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_nsmul, g.2.1 _ (g.2.2 v), succ_nsmul]
      abel
  change (g.1 ^ p ^ 1) v = v
  rw [pow_one, key, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul, add_zero]

omit [Finite V] in
theorem transvectionSubgroup_ne_bot (W : ProperSubspace K V) :
    transvectionSubgroup W.1 ≠ ⊥ := by
  obtain ⟨w, hwW, hw⟩ := W.1.exists_mem_ne_zero_of_ne_bot W.2.1
  obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 W.2.2)
  obtain ⟨φ, hφv, hφ⟩ := Submodule.exists_le_ker_of_notMem hv
  intro h
  have hφw : φ w = 0 := LinearMap.mem_ker.1 (hφ hwW)
  have hmem : LinearEquiv.transvection hφw ∈ transvectionSubgroup W.1 := by
    refine ⟨fun u hu => ?_, fun u => ?_⟩
    · rw [LinearEquiv.transvection.apply, LinearMap.mem_ker.1 (hφ hu), zero_smul, add_zero]
    · rw [LinearEquiv.transvection.apply, add_sub_cancel_left]
      exact W.1.smul_mem _ hwW
  rw [h, Subgroup.mem_bot] at hmem
  have h₁ := congrArg (fun g : V ≃ₗ[K] V => g v) hmem
  change v + φ v • w = v at h₁
  exact smul_ne_zero hφv hw (left_eq_add.1 h₁.symm)

/-- **Quillen's theorem for the general linear group, equivariant form** (D. Quillen, *Homotopy
properties of the poset of nontrivial `p`-subgroups of a group*, 1978). Let `V` be a
finite vector space over a field of characteristic `p`. Then the poset `S_p(GL(V))` of the nontrivial
`p`-subgroups is `GL(V)`-homotopy equivalent to the poset of the subspaces of `V` that are different
from `0` and `V`. -/
theorem nonempty_equivariantHomotopyEquiv_generalLinear :
    Nonempty (EquivariantHomotopyEquiv (V ≃ₗ[K] V)
      (orderComplex (PSubgroupPoset p (V ≃ₗ[K] V))).Realization
      (orderComplex (ProperSubspace K V)).Realization) := by
  classical
  have : Finite (V ≃ₗ[K] V) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (Submodule K V) := Finite.of_injective _ SetLike.coe_injective
  refine nonempty_equivariantHomotopyEquiv_of_stabilizers (fun σ hσ => ?_)
    fun H P hPH hHP => contractibleSpace_fixedPoints_properSubspaces P hPH hHP
  rw [mem_orderComplex_iff] at hσ
  obtain ⟨W, hW⟩ := hσ.1
  refine ⟨⟨transvectionSubgroup W.1, transvectionSubgroup_ne_bot W,
    (natCard_eq_pow_iff_isPGroup p).2 (isPGroup_transvectionSubgroup W.1)⟩, ?_, ?_⟩
  · refine le_iInf₂ fun U hU g hg => ?_
    refine smul_properSubspace_eq_iff.2 fun u hu => ?_
    rcases hσ.2.total hU hW with h | h
    · rwa [hg.1 u (h hu)]
    · rw [← sub_add_cancel (g u) u]
      exact U.1.add_mem (h (hg.2 u)) hu
  · refine (iInf₂_le W hW).trans fun h hh => ?_
    refine conj_smul_eq_self_iff.1 (Subgroup.eq_of_le_of_card_ge ?_ (natCard_conj_smul h _).ge)
    have hhW : ∀ w ∈ W.1, h w ∈ W.1 := smul_properSubspace_eq_iff.1 hh
    have hhW' : ∀ w ∈ W.1, h⁻¹ w ∈ W.1 := smul_properSubspace_eq_iff.1
      ((MulAction.stabilizer _ W).inv_mem hh)
    have hinv (v : V) : h (h⁻¹ v) = v := LinearEquiv.apply_symm_apply h v
    rintro _ ⟨g, hg, rfl⟩
    change (∀ w ∈ W.1, h (g (h⁻¹ w)) = w) ∧ ∀ v, h (g (h⁻¹ v)) - v ∈ W.1
    refine ⟨fun w hw => by rw [hg.1 _ (hhW' w hw), hinv], fun v => ?_⟩
    have := hhW _ (hg.2 (h⁻¹ v))
    rwa [map_sub, hinv] at this

end Prime

/-! ### The homotopy type -/

section HomotopyType

variable [Fact p.Prime] [CharP K p] [Finite K]

variable (p K V) in
/-- **The homotopy type of `S_p(GL(V))`** (D. Quillen, 1978, with the theorem of L. Solomon and
J. Tits). Let `V` be a vector space of dimension `n ≥ 2` over a field with `q` elements, where `q` is
a power of `p`. The poset `S_p(GL(V))` is homotopy equivalent to a wedge of `q ^ (n choose 2)`
spheres of dimension `n - 2`. -/
theorem nonempty_homotopyEquiv_sphereWedge_generalLinear [FiniteDimensional K V]
    (hn : 2 ≤ finrank K V) :
    Nonempty ((orderComplex (PSubgroupPoset p (V ≃ₗ[K] V))).Realization ≃ₕ
      TopCat.sphereWedge.{u} fun _ : ULift.{u} (Fin (Nat.card K ^ (finrank K V).choose 2)) =>
        finrank K V - 2) := by
  classical
  have : Finite V := Module.finite_of_finite K
  obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_generalLinear (p := p) (K := K) (V := V)
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereWedge_submodule K V hn
  exact ⟨e.toHomotopyEquiv.trans ((Nerve.realizationHomeomorph _).toHomotopyEquiv.trans φ)⟩

variable (p) in
/-- **The homotopy type of `S_p(GL_n(K))`** for a field `K : Type` with `q` elements of
characteristic `p` and `n ≥ 2`: a wedge of `q ^ (n choose 2)` spheres of dimension `n - 2`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_matrix (K : Type) [Field K] [CharP K p] [Finite K]
    {n : ℕ} (hn : 2 ≤ n) :
    Nonempty ((orderComplex (PSubgroupPoset p (GL (Fin n) K))).Realization ≃ₕ
      TopCat.sphereBouquet (Nat.card K ^ n.choose 2) (n - 2)) := by
  classical
  have hd : finrank K (Fin n → K) = n := by simp
  obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_generalLinear (p := p) (K := K) (V := Fin n → K)
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereBouquet_submodule K (Fin n → K) (hd.symm ▸ hn)
  rw [hd] at φ
  exact ⟨(Nerve.orderComplexHomeomorphOfOrderIso (pSubgroupPosetCongr p
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))))).toHomotopyEquiv.trans
        (e.toHomotopyEquiv.trans φ)⟩

end HomotopyType

end TopComb.SubgroupComplexes
