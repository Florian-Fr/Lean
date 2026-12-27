module

public import TopComb.EquivariantGoreskyMacPherson.EquivariantSplitting
public import TopComb.EquivariantGoreskyMacPherson.SubspaceArrangements

/-!
# The equivariant formula for arbitrary arrangements and coefficients prime to the group order

Let a finite group `G` act linearly on `V` and permute the subspaces of a system `A` with the
complement `M`, without a condition on the codimensions. Let `F` be an abelian group on which the
multiplication by the order of `G` is bijective, and let `q ≥ 1`. Then there is an isomorphism of
representations

`H_q(M; F) ≅ ⨁_x Ind (det (V ⧸ W x) ⊗ H̃^{codim (W x) - q - 2}(Δ(x, ⊤); F))`,

where `x` runs over representatives of the orbits of the elements `x < ⊤`, and the induction is from
the stabilizer of `x` to `G`. For a field `F` whose characteristic does not divide the order of `G`
this corresponds, for the homology of the complement, to the corollary in Section 2 of
P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*.

* `TopComb.FlatSystem.Symmetry.homologyRep`: the action on the homology of the complement.
* `TopComb.FlatSystem.Symmetry.intervalCohomologyRep`: the action of the stabilizer on the reduced
  cohomology of the interval.
* `TopComb.FlatSystem.Symmetry.exists_sum_ind_equiv_homology`: the formula.
* `TopComb.exists_sum_ind_equiv_homology_arrangementComplement`: the formula for arrangements of
  linear subspaces.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 2.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module TauCeti Representation MulAction
open TopComb.ConfigurationCohomology TopComb.PartitionRep

namespace TopComb

namespace EquivariantGM

/-- The induced module over the ring `ℤ` is an abelian group. This instance is a shortcut for the
search of instances for families of representations. -/
@[instance_reducible]
def indAddCommGroup {G H A : Type} [Group G] [Group H] (φ : G →* H) [AddCommGroup A] [Module ℤ A]
    (ρ : Representation ℤ G A) : AddCommGroup (IndV φ ρ) := inferInstance

attribute [local instance high] indAddCommGroup

/-- A representation of a group `G` on an abelian group `H` that is a product of groups `P i`, where
`G` permutes the finite index set and the factors, is the direct sum of induced representations. -/
theorem exists_sum_ind_equiv_of_pi {G I H : Type} [Group G] [MulAction G I] [Finite I]
    [AddCommGroup H] [Module ℤ H] (ρ : Representation ℤ G H) (P : I → Type)
    [∀ i, AddCommGroup (P i)] [∀ i, Module ℤ (P i)] (E : H ≃+ ∀ i, P i)
    (τ : ∀ (g : G) (i j : I), g • i = j → P i →+ P j)
    (hE : ∀ g z i j (h : g • i = j), E (ρ g z) j = τ g i j h (E z i))
    (W : I → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module ℤ (W i)]
    (σ : ∀ i, Representation ℤ (MulAction.stabilizer G i) (W i)) (e : ∀ i, W i ≃+ P i)
    (he : ∀ (i : I) (s : MulAction.stabilizer G i) (u : W i),
      τ s.1 i i s.2 (e i u) = e i (σ i s u))
    [DecidableEq (orbitRel.Quotient G I)] :
    ∃ e : (DirectSum (orbitRel.Quotient G I) fun ω =>
        IndV (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (σ (PermutedProjections.orbitRep ω))) ≃ₗ[ℤ] H,
      ∀ g z, e (Representation.directSum (fun ω : orbitRel.Quotient G I =>
        ind (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (σ (PermutedProjections.orbitRep ω))) g z) = ρ g (e z) := by
  classical
  have := Fintype.ofFinite I
  let j : ∀ i, P i →ₗ[ℤ] H := fun i =>
    linearOfAdd (E.symm.toAddMonoidHom.comp (AddMonoidHom.single P i))
  have hj : ∀ i k, E (j i k) = Pi.single i k := fun i k => E.apply_symm_apply _
  have hjg : ∀ (g : G) (i i' : I) (h : g • i = i') (k : P i),
      ρ g (j i k) = j i' (τ g i i' h k) := fun g i i' h k => by
    refine E.injective (funext fun w => ?_)
    rw [hE g (j i k) (g⁻¹ • w) w (smul_inv_smul g w), hj, hj]
    by_cases hw : g⁻¹ • w = i
    · subst hw
      obtain rfl : w = i' := by rw [← h, smul_inv_smul]
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · have hw' : w ≠ i' := fun h' => hw (by rw [h', ← h, inv_smul_smul])
      rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw', map_zero]
  have key : ∀ f i, E (DirectSum.toModule ℤ I H j f) i = f i := fun f i => by
    have h₁ : DirectSum.toModule ℤ I H j f = ∑ i, j i (f i) := by
      conv_lhs => rw [← DirectSum.sum_univ_of f, map_sum]
      exact Finset.sum_congr rfl fun x _ => DirectSum.toModule_lof ℤ x (f x)
    rw [h₁, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [hj, Pi.single_eq_same]
    · intro y _ hy
      rw [hj, Pi.single_eq_of_ne hy.symm]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hbij : Function.Bijective (DirectSum.toModule ℤ I H j) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => DFinsupp.ext fun x => ?_, fun z => ?_⟩
    · refine (key f x).symm.trans ?_
      rw [hf, map_zero]
      rfl
    · refine ⟨∑ i, DirectSum.lof ℤ I P i (E z i), E.injective (funext fun x => ?_)⟩
      refine (key _ x).trans ?_
      rw [DirectSum.sum_apply, Finset.sum_eq_single x]
      · exact DirectSum.lof_apply ℤ _ _
      · exact fun y _ hy => DirectSum.of_eq_of_ne _ _ _ hy.symm
      · exact fun h => absurd (Finset.mem_univ _) h
  have hinj : ∀ i, Function.Injective (j i) := fun i k k' hk => by
    have := congrArg E hk
    rw [hj, hj] at this
    exact Pi.single_injective i this
  have hint := isInternal_range_of_bijective_toModule (R := ℤ) j hbij
  refine exists_sum_ind_equiv_of_isInternal (ρ := ρ) hint (fun g i => ?_) σ
    (fun i => linearEquivOfAdd (e i) ≪≫ₗ LinearEquiv.ofInjective (j i) (hinj i)) fun i s u => ?_
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, (hjg g i _ rfl k).symm⟩
  · exact (hjg s.1 i i s.2 (e i u)).trans (congrArg (j i) (he i s u))

end EquivariantGM

namespace FlatSystem.Symmetry

open EquivariantGM AlexanderDuality

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : FlatSystem L V} {G : Type} [Group G]
  (σ : A.Symmetry G) (F : Type) [AddCommGroup F] (q : ℕ)

/-- **The representation of `G` on the homology of the complement**, over the ring `ℤ`. -/
def homologyRep : Representation ℤ G
    (singularHomology (ModuleCat.of ℤ F) q (TopCat.of (A.upperOpen ⊥))) where
  toFun g := σ.homologyMap (ModuleCat.of ℤ F) q g (σ.order g).map_bot
  map_one' := LinearMap.ext fun z => σ.homologyMap_one _ z
  map_mul' g g' := LinearMap.ext fun z =>
    (σ.homologyMap_homologyMap g' g (σ.order g').map_bot (σ.order g).map_bot
      (σ.order (g * g')).map_bot z).symm

attribute [local instance high] indAddCommGroup

variable {K : Set ℕ}

/-- **The representation of the stabilizer** of `x` on the reduced cohomology of the order complex
of the open interval `(x, ⊤)`: an element `s` acts as the pullback along `s⁻¹`. -/
def intervalCohomologyRep (x : σ.Flats K) (d : ℤ) :
    Representation ℤ (stabilizer G x) (augCellCohomology ℤ F (nerve (Ioo x.point ⊤)) d) where
  toFun s := orderReducedMap ℤ F (intervalMap (σ.order s⁻¹.1) (order_eq_of_mem s⁻¹)) d
  map_one' := LinearMap.ext fun u => by
    refine Eq.trans ?_ (reducedMap_id ℤ F d u)
    refine congrArg (fun f => reducedMap ℤ F f d u) ?_
    ext n t i
    change σ.order 1⁻¹ (t.obj i).1 = (t.obj i).1
    rw [inv_one, map_one]
    rfl
  map_mul' s s' := LinearMap.ext fun u => by
    refine Eq.trans ?_ (reducedMap_comp ℤ F _ _ d u).symm
    refine congrArg (fun f => reducedMap ℤ F f d u) ?_
    ext n t i
    change σ.order (s.1 * s'.1)⁻¹ (t.obj i).1 = _
    rw [mul_inv_rev]
    exact σ.order_mul_apply _ _ (t.obj i).1

/-- **The part of the homology as a representation of the stabilizer**: it is the reduced cohomology
of the interval, multiplied with the orientation character of the normal space. -/
theorem exists_localPart_stabilizer_equiv (htop : A.space ⊤ = ⊤) (x : σ.Flats (Ioi 0)) :
    ∃ e : augCellCohomology ℤ F (nerve (Ioo x.point ⊤)) (A.codim x.point - q - 2 : ℤ) ≃+
        A.localPart (ModuleCat.of ℤ F) q x.point,
      ∀ (s : stabilizer G x) u,
        σ.homologyMap (ModuleCat.of ℤ F) q s.1 (order_eq_of_mem s) (e u).1 =
          (e (characterTwist (σ.normalSign x) (σ.intervalCohomologyRep F x _) s u)).1 := by
  have hx : x.point < ⊤ := lt_top_iff_ne_top.2 fun h' => by
    have h₃ : 0 < A.codim x.point := x.codim_point
    rw [h', codim, htop, finrank_top, Nat.sub_self] at h₃
    exact absurd h₃ (lt_irrefl 0)
  obtain ⟨e, he⟩ := A.exists_localPart_equiv q F htop hx (A.codim x.point - q - 2 : ℤ)
    (by rw [A.finrank_quotient]; ring)
  refine ⟨e.symm, fun s u => ?_⟩
  let k := e.symm u
  let k' : A.localPart (ModuleCat.of ℤ F) q x.point :=
    ⟨_, σ.homologyMap_mem s.1 (order_eq_of_mem s) k⟩
  have h₁ := he (σ.order s.1) (σ.linear s.1) (σ.mem_iff s.1) (order_eq_of_mem s) k k' rfl
  have h₂ : e k = u := e.apply_symm_apply u
  rw [h₂] at h₁
  have h₃ : σ.intervalCohomologyRep F x (A.codim x.point - q - 2 : ℤ) s⁻¹ (e k') =
      (σ.normalSign x s : ℤ) • u := by
    refine Eq.trans ?_ h₁
    refine congrArg (fun f => reducedMap ℤ F f _ (e k')) ?_
    ext n t i
    change σ.order s.1⁻¹⁻¹ (t.obj i).1 = σ.order s.1 (t.obj i).1
    rw [inv_inv]
  have h₄ : e k' = characterTwist (σ.normalSign x) (σ.intervalCohomologyRep F x _) s u := by
    rw [characterTwist_apply, Units.smul_def, ← map_zsmul, ← h₃, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one]
    rfl
  rw [← h₄, e.symm_apply_apply]

/-- **The equivariant formula of Goresky and MacPherson for arbitrary arrangements.** Let a finite
group `G` act linearly on `V` and permute the subspaces of a system with the complement `M`. Let `F`
be an abelian group on which the multiplication by the order of `G` is bijective, and let `q ≥ 1`.
The representation of `G` on `H_q(M; F)` is the direct sum of the representations that are induced
from the stabilizers of the elements `x < ⊤`, one for every orbit. The representation of the
stabilizer of `x` is the reduced cohomology of the order complex of the open interval `(x, ⊤)` with
coefficients in `F` in degree `codim (W x) - q - 2`, multiplied with the sign of the determinant on
the normal space `V ⧸ W x`. -/
theorem exists_sum_ind_equiv_homology [Finite G] (htop : A.space ⊤ = ⊤)
    (hF : Function.Bijective fun a : F => Nat.card G • a) (hq : q ≠ 0)
    [DecidableEq (orbitRel.Quotient G (σ.Flats (Ioi 0)))] :
    ∃ e : (DirectSum (orbitRel.Quotient G (σ.Flats (Ioi 0))) fun ω =>
        IndV (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist (σ.normalSign (PermutedProjections.orbitRep ω))
            (σ.intervalCohomologyRep F (PermutedProjections.orbitRep ω)
              (A.codim (PermutedProjections.orbitRep ω).point - q - 2 : ℤ)))) ≃ₗ[ℤ]
        singularHomology (ModuleCat.of ℤ F) q (TopCat.of (A.upperOpen ⊥)),
      ∀ g z, e (Representation.directSum (fun ω : orbitRel.Quotient G (σ.Flats (Ioi 0)) =>
        ind (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist (σ.normalSign (PermutedProjections.orbitRep ω))
            (σ.intervalCohomologyRep F (PermutedProjections.orbitRep ω)
              (A.codim (PermutedProjections.orbitRep ω).point - q - 2 : ℤ)))) g z) =
          σ.homologyRep F q g (e z) := by
  classical
  obtain ⟨E, hE, -⟩ := σ.exists_equivariant_pi (ModuleCat.of ℤ F) q htop hF
  have htop' := A.subsingleton_localPart_top (ModuleCat.of ℤ F) hq
  choose e he using fun x : σ.Flats (Ioi 0) => σ.exists_localPart_stabilizer_equiv F q htop x
  -- the factor of the greatest element is zero
  let r : (∀ x, A.localPart (ModuleCat.of ℤ F) q x) →+
      ∀ x : σ.Flats (Ioi 0), A.localPart (ModuleCat.of ℤ F) q x.point :=
    { toFun := fun f x => f x.point
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Bijective r := by
    refine ⟨fun f f' hf => funext fun x => ?_, fun f => ?_⟩
    · rcases eq_or_ne x ⊤ with rfl | hx
      · exact Subsingleton.elim _ _
      · exact congrFun hf (⟨x, codim_pos A (lt_top_iff_ne_top.2 hx)⟩ : σ.Flats (Ioi 0))
    · exact ⟨fun x => if hx : A.codim x ∈ Ioi 0 then f ⟨x, hx⟩ else 0,
        funext fun x => dite_eq_left x.codim_point⟩
  exact exists_sum_ind_equiv_of_pi (σ.homologyRep F q)
    (fun x : σ.Flats (Ioi 0) => A.localPart (ModuleCat.of ℤ F) q x.point)
    (E.trans (AddEquiv.ofBijective r hr))
    (fun g x y h =>
      { toFun := fun k => ⟨_, σ.homologyMap_mem g (congrArg Flats.point h) k⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun k k' => Subtype.ext (map_add _ k.1 k'.1) })
    (fun g z x y h => Subtype.ext (hE g z (congrArg Flats.point h))) _
    (fun x => characterTwist (σ.normalSign x)
      (σ.intervalCohomologyRep F x (A.codim x.point - q - 2 : ℤ))) e
    fun x s u => Subtype.ext (he x s u)

end FlatSystem.Symmetry

/-! ### Arrangements of linear subspaces -/

section Arrangement

open EquivariantGM AlexanderDuality FlatSystem

attribute [local instance high] indAddCommGroup

variable {ι V : Type} [Finite ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type} [Group G] {ρ : Representation ℝ G V} {A : ι → Submodule ℝ V}
  (F : Type) [AddCommGroup F]

omit [Finite ι] in
/-- **The representation of `G` on the homology of the complement of an invariant arrangement**,
over the ring `ℤ`. -/
def complementHomologyRep (hA : IsInvariantArrangement ρ A) (q : ℕ) :
    Representation ℤ G
      (singularHomology (ModuleCat.of ℤ F) q (TopCat.of (arrangementComplement A))) where
  toFun g := (singularHomologyMap (ModuleCat.of ℤ F) q (TopCat.ofHom (complementMap hA g))).hom
  map_one' := LinearMap.ext fun z => by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj _).map_id _) z)
    refine congrArg (fun f => singularHomologyMap (ModuleCat.of ℤ F) q f z)
      (ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_)
    change ρ 1 v.1 = v.1
    rw [map_one]
    rfl
  map_mul' g g' := LinearMap.ext fun z => by
    refine Eq.trans ?_ (singularHomologyMap_comp_apply (TopCat.ofHom (complementMap hA g'))
      (TopCat.ofHom (complementMap hA g)) z).symm
    refine congrArg (fun f => singularHomologyMap (ModuleCat.of ℤ F) q f z)
      (ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_)
    change ρ (g * g') v.1 = ρ g (ρ g' v.1)
    rw [map_mul]
    rfl

variable [Fintype (intersections A)]

/-- The homology of the complement of an arrangement and of the system of the intersections. -/
theorem exists_complementHomologyRep_equiv (hA : IsInvariantArrangement ρ A) (htop : ∀ i, A i ≠ ⊤)
    (q : ℕ) :
    ∃ T : singularHomology (ModuleCat.of ℤ F) q
        (TopCat.of ((arrangementFlatSystem A).upperOpen ⊥)) ≃ₗ[ℤ]
      singularHomology (ModuleCat.of ℤ F) q (TopCat.of (arrangementComplement A)),
      ∀ g z, T ((arrangementSymmetry hA).homologyRep F q g z) =
        complementHomologyRep F hA q g (T z) := by
  let φ : (arrangementFlatSystem A).upperOpen ⊥ ≃ₜ arrangementComplement A :=
    Homeomorph.setCongr ((arrangementFlatSystem A).coe_upperOpen_bot.trans
      (complement_arrangementFlatSystem A htop))
  let f := (TopCat.isoOfHomeo (X := TopCat.of ((arrangementFlatSystem A).upperOpen ⊥))
    (Y := TopCat.of (arrangementComplement A)) φ).hom
  have hf : Function.Bijective (singularHomologyMap (ModuleCat.of ℤ F) q f).hom :=
    (ConcreteCategory.isIso_iff_bijective (singularHomologyMap (ModuleCat.of ℤ F) q f)).1
      inferInstance
  have key : ∀ (g : G) z, singularHomologyMap (ModuleCat.of ℤ F) q f
      ((arrangementSymmetry hA).homologyRep F q g z) = singularHomologyMap (ModuleCat.of ℤ F) q
        (TopCat.ofHom (complementMap hA g)) (singularHomologyMap (ModuleCat.of ℤ F) q f z) := by
    intro g z
    refine (singularHomologyMap_comp_apply _ f z).trans ?_
    refine Eq.trans ?_ (singularHomologyMap_comp_apply f _ z).symm
    exact congrArg (fun f => singularHomologyMap (ModuleCat.of ℤ F) q f z)
      (ConcreteCategory.hom_ext _ _ fun v => Subtype.ext rfl)
  exact ⟨LinearEquiv.ofBijective _ hf, key⟩

/-- **The equivariant formula of Goresky and MacPherson for arbitrary arrangements of linear
subspaces.** Let `A` be a finite family of proper linear subspaces of a finite-dimensional real
vector space `V`, let a finite group `G` act linearly on `V` and permute the members of `A`, let `F`
be an abelian group on which the multiplication by the order of `G` is bijective, and let `q ≥ 1`.
The representation of `G` on `H_q(M; F)`, where `M` is the complement of the union of the members,
is the direct sum of the representations that are induced from the stabilizers of the proper
subspaces `K` that are intersections of members, one for every orbit. The representation of the
stabilizer of `K` is the reduced cohomology of the order complex of the intersections strictly
between `K` and `V` in degree `codim K - q - 2`, multiplied with the sign of the determinant on
`V ⧸ K`. -/
theorem exists_sum_ind_equiv_homology_arrangementComplement [Finite G]
    (hA : IsInvariantArrangement ρ A) (htop : ∀ i, A i ≠ ⊤)
    (hF : Function.Bijective fun a : F => Nat.card G • a) {q : ℕ} (hq : q ≠ 0)
    [DecidableEq (orbitRel.Quotient G ((arrangementSymmetry hA).Flats (Ioi 0)))] :
    ∃ e : (DirectSum (orbitRel.Quotient G ((arrangementSymmetry hA).Flats (Ioi 0))) fun ω =>
        IndV (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist ((arrangementSymmetry hA).normalSign (PermutedProjections.orbitRep ω))
            ((arrangementSymmetry hA).intervalCohomologyRep F (PermutedProjections.orbitRep ω)
              ((arrangementFlatSystem A).codim (PermutedProjections.orbitRep ω).point
                - q - 2 : ℤ)))) ≃ₗ[ℤ]
        singularHomology (ModuleCat.of ℤ F) q (TopCat.of (arrangementComplement A)),
      ∀ g z, e (Representation.directSum
        (fun ω : orbitRel.Quotient G ((arrangementSymmetry hA).Flats (Ioi 0)) =>
          ind (stabilizer G (PermutedProjections.orbitRep ω)).subtype
            (characterTwist ((arrangementSymmetry hA).normalSign (PermutedProjections.orbitRep ω))
              ((arrangementSymmetry hA).intervalCohomologyRep F (PermutedProjections.orbitRep ω)
                ((arrangementFlatSystem A).codim (PermutedProjections.orbitRep ω).point
                  - q - 2 : ℤ)))) g z) =
          complementHomologyRep F hA q g (e z) := by
  obtain ⟨T, hT⟩ := exists_complementHomologyRep_equiv F hA htop q
  exact exists_equivariant_trans ((arrangementSymmetry hA).exists_sum_ind_equiv_homology F q
    (arrangementFlatSystem_space_top A) hF hq) T hT

end Arrangement

end TopComb
