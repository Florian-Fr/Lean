module

public import TopComb.BorelCech.CircleOrbitSpace
public import TopComb.BorelCech.CircleVanishing
public import TopComb.BorelCech.GysinOrbitMaps

/-!
# Circle actions that are free outside a closed invariant subset

Let the circle act on the compact Hausdorff space `X`, let `A ⊆ X` be closed and invariant, and let
the action be free outside `A`. The coefficients are arbitrary.

* `BorelCech.bijective_fromOrbits_circle_of_free`: `Ȟⁿ(X*, A*; M) ≅ Ȟⁿ_G(X, A; M)`.
* `BorelCech.exists_tPow_eq_zero_of_free`: every class of `Ȟ^*_G(X, A; M)` is annihilated by a power
  of `t`.
* `BorelCech.surjective_restrict_of_free`: if `Ȟⁱ⁺²⁺²ᵏ(X; M) = 0` for all `k` and the powers of `t`
  are injective on `Ȟⁱ_G(A; M)`, then the restriction `Ȟⁱ_G(X; M) → Ȟⁱ_G(A; M)` is onto.

**Proof.** The fibre of `E_N ×_G X → X*` over a free orbit is `E_N`, so the theorem of Vietoris and
Begle gives the first statement. A class of `Ȟ^*_G(X, A; M)` comes from an invariant closed
neighbourhood `N` of `A`, and on the complement of the interior of `N` the action is free, `t` comes
from the orbit space and is nilpotent there. For the last statement let `c ∈ Ȟⁱ_G(A; M)` and
`tᵏ δc = 0`. Then `tᵏ c` is the restriction of a class of `X`, which is `tᵏ e` by the Gysin sequence
of `X`, and `c` is the restriction of `e`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules
  Pointwise

universe v

namespace TopComb.BorelCech

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [CompactSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{v} R)

/-- **The fibre over a free orbit**: for a point `x` with trivial isotropy group the fibre of
`E_N ×_G X → X*` over the orbit of `x` has the cohomology of a point in the degrees `< N`. -/
theorem isBijectiveOver_toOrbitsOver_of_free {x : X} (hx : ∀ g : Circle, g • x = x → g = 1)
    (N : ℕ) : IsBijectiveOver M (toOrbitsOver Circle (stage Circle N) X).continuous ∅ N
      {orbitMk Circle X x} := by
  have : T2Space (orbitRel.Quotient Circle X) := t2Space_orbitRel_quotient
  set C : Set (orbitRel.Quotient Circle X) := {orbitMk Circle X x}
  have hC : IsClosed C := isClosed_singleton
  intro n hn
  let q := toOrbitsOver Circle (stage Circle N) X
  suffices H : ∀ D : Set C, IsClosed D → Function.Bijective (Cech.cohomologyMap .rel M n
      (q.continuous.restrictPreimage (s := C)) (punit_equivariant _)
      (subset_rfl : C.restrictPreimage q ⁻¹' D ⊆ _)).hom from
    H _ (isClosed_empty.preimage continuous_subtype_val)
  intro D hD
  let f : orbitPreimage (q ⁻¹' C) → orbitPreimage C := fun p => ⟨p.1.2, p.2⟩
  have hf : Continuous f := by fun_prop
  have hP : IsClosed (orbitMk Circle X ⁻¹' C) := hC.preimage (orbitMk Circle X).continuous
  have hP' : IsClosed (orbitMk Circle (stage Circle N × X) ⁻¹' (q ⁻¹' C)) :=
    (hC.preimage q.continuous).preimage (orbitMk Circle _).continuous
  have : CompactSpace (orbitPreimage C) := isCompact_iff_compactSpace.1 hP.isCompact
  have : CompactSpace (orbitPreimage (q ⁻¹' C)) := isCompact_iff_compactSpace.1 hP'.isCompact
  let e := orbitPreimageQuotientHomeomorph C
  let e' := orbitPreimageQuotientHomeomorph (q ⁻¹' C)
  have hfree : ∀ (g : Circle) (y : orbitPreimage C), g • y = y → g = 1 := by
    intro g y hg
    obtain ⟨h, hh⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact y.2))
    refine hx g ?_
    have h₁ : g • (y : X) = y := congrArg Subtype.val hg
    rw [← hh, ← mul_smul, mul_comm, mul_smul] at h₁
    exact smul_left_cancel h h₁
  have key := bijective_orbitQuotientMap (isThomGroup_circle R)
    (HasSliceCover.of_finitistic isFiniteDimRealLieGroup_circle hfree finitistic_of_compactSpace)
    hf (fun _ _ => rfl) M (hD.preimage e.continuous) (N := N) (fun k hk => ?_) n hn
  · refine bijective_cohomologyMap_of_homeomorph M n e'.symm e.symm q.continuous.restrictPreimage
      (EvenThom.orbitQuotientMap hf fun _ _ => rfl).continuous (fun ξ => ?_)
      (e.symm_preimage_preimage D) key
    obtain ⟨ξ, rfl⟩ := e'.surjective ξ
    rw [Homeomorph.symm_apply_apply, Homeomorph.eq_symm_apply]
    induction ξ using Quotient.inductionOn with
    | h x => rfl
  · exact bijective_cohomologyMap_of_comp M k (overHomeomorph (E := stage Circle N) C).continuous
      continuous_snd hf (fun _ => rfl) subset_rfl subset_rfl subset_rfl
      (Cech.bijective_cohomologyMap_homeomorph M k (overHomeomorph (E := stage Circle N) C) rfl)
      (bijective_cohomologyMap_stage_snd_pair Circle
        ((hD.preimage e.continuous).preimage (orbitMk Circle _).continuous) hk)

variable {A : SubMulAction Circle X} (hA : IsClosed (A : Set X))
  (hfree : ∀ (g : Circle) (x : X), x ∉ A → g • x = x → g = 1)

include hA hfree

/-- **The orbit space of an action that is free outside `A`** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition VII.1.1, p. 371): the projection induces a bijection
`Ȟⁿ(X*, A*; M) → Ȟⁿ_G(X, A; M)` for every coefficient module. -/
theorem bijective_fromOrbits_circle_of_free (n : ℕ) :
    Function.Bijective (fromOrbits Circle (A : Set X) M n).hom :=
  bijective_fromOrbits_of_fibres M hA n fun x hx =>
    isBijectiveOver_toOrbitsOver_of_free M (fun g hg => hfree g x hx hg) (n + 1)

variable {M}

omit hA hfree in
/-- **Nilpotence of** `t` **for a free action**: every class of `Ȟⁱ_G(X, A; M)` is annihilated by a
power of `t` if the circle acts freely on the compact space `X`. -/
theorem exists_tPow_eq_zero_of_forall_free (hA : IsClosed (A : Set X))
    (hfree : ∀ (g : Circle) (x : X), g • x = x → g = 1) {i : ℕ}
    (x : cohomology Circle X (A : Set X) M i) :
    ∃ k, circleTPow (A : Set X) M i (2 * k + i) x = 0 := by
  have hB : Finitistic (orbitRel.Quotient Circle X) := finitistic_of_compactSpace
  let φ := toOrbitsOver Circle (MilnorJoin Circle) X
  have h₀ : orbitSet Circle (MilnorJoin Circle) (∅ : Set X) ⊆ φ ⁻¹' ∅ := orbitSet_empty.subset
  obtain ⟨e, he⟩ : ∃ e : Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) ∅
      (Smith.fieldCoeff.{v, 0} R) 2, (Cech.cohomologyMap .rel _ 2 φ.continuous
        (punit_equivariant _) h₀).hom e = (fromPoint Circle (MilnorJoin Circle) R X 2).hom
          (circleClass R) := by
    obtain ⟨e, he⟩ := (bijective_fromOrbits_circle_of_free (Smith.fieldCoeff.{v, 0} R)
      (A := (⊥ : SubMulAction Circle X)) isClosed_empty (fun g x _ => hfree g x) 2).2
        ((fromPoint Circle (MilnorJoin Circle) R X 2).hom (circleClass R))
    refine ⟨(Cech.cohomologyMap .rel _ 2 continuous_id (punit_equivariant _)
      (empty_subset _)).hom e, ?_⟩
    exact (cohomologyMap_cohomologyMap_apply _ 2 φ.continuous continuous_id φ.continuous
      (fun _ => rfl) _ _ _ e).trans he
  have key : ∀ k (i m : ℕ) (h : 2 * k + i = m) (w : Cech.cohomology PUnit.{1}
      (orbitRel.Quotient Circle X) (orbitMk Circle X '' (A : Set X)) M i),
      circleTPow (A : Set X) M i m ((fromOrbits Circle (A : Set X) M i).hom w) =
        (fromOrbits Circle (A : Set X) M m).hom (Cech.cup (Smith.smulPairing R M)
          (subset_union_right (s := ∅)) h (Cech.cupPow e k) w) := by
    intro k
    induction k with
    | zero =>
      intro i m h w
      obtain rfl : i = m := by omega
      refine (tPow_self (H := fun n => cohomology Circle X (A : Set X) M n) _ two_pos i _).trans ?_
      exact congrArg (fromOrbits Circle (A : Set X) M i).hom (Cech.one_cup w).symm
    | succ k ih =>
      intro i m h w
      have h' : 2 * k + (2 + i) = m := by omega
      rw [circleTPow, ← tPow_t (H := fun n => cohomology Circle X (A : Set X) M n) _ two_pos
        (j := 2 + i) rfl h', act_apply, ← he]
      have h₁ := Cech.cohomologyMap_cup φ.continuous (fun _ _ => rfl) (Smith.smulPairing R M)
        (subset_union_right (s := ∅)) (orbitSet_subset_union (subset_union_right (s := ∅))) h₀
        (orbitSet_subset_preimage_toOrbitsOver Circle (MilnorJoin Circle) (A : Set X))
        (orbitSet_subset_preimage_toOrbitsOver Circle (MilnorJoin Circle) (A : Set X))
        (rfl : 2 + i = 2 + i) e w
      refine (congrArg (circleTPow (A : Set X) M (2 + i) m) h₁.symm).trans ((ih _ m h' _).trans ?_)
      refine congrArg (fromOrbits Circle (A : Set X) M m).hom ?_
      exact (Cech.cup_assoc _ _ _ _ _ _ _ _ (fun (a b : ULift.{0} R) c =>
        mul_smul a.down b.down c) rfl h rfl h' _ _ w).symm
  obtain ⟨w, rfl⟩ := (bijective_fromOrbits_circle_of_free M hA (fun g x _ => hfree g x) i).2 x
  obtain ⟨k, hk⟩ := Cech.cupPow_cup_eq_zero hB two_pos e w
  exact ⟨k, (key k i _ rfl w).trans ((congrArg _ (hk k le_rfl)).trans (map_zero _))⟩

/-- **Nilpotence of** `t` **relative to** `A`: if the action is free outside `A`, every class of
`Ȟⁱ_G(X, A; M)` is annihilated by a power of `t`. -/
theorem exists_tPow_eq_zero_of_free {i : ℕ} (v : cohomology Circle X (A : Set X) M i) :
    ∃ k, circleTPow (A : Set X) M i (2 * k + i) v = 0 := by
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  have : T2Space (orbitRel.Quotient Circle X) := t2Space_orbitRel_quotient
  have hL : IsClosed (orbitMk Circle X '' (A : Set X)) := isClosedMap_orbitMk_circle _ hA
  obtain ⟨w, rfl⟩ := (bijective_fromOrbits_circle_of_free M hA hfree i).2 v
  obtain ⟨N, hN, y, rfl⟩ := (tautSystem_union_of_subset
    (subset_rfl : orbitMk Circle X '' (A : Set X) ⊆ _)).exists_restrictMap_eq M i w
  let S' : SubMulAction Circle X := orbitPreimage (orbitMk Circle X '' (A : Set X) ∪ N)
  let K : SubMulAction Circle X := orbitPreimage (interior N)ᶜ
  have hS' : IsClosed (S' : Set X) := (hL.union hN.1).preimage (orbitMk Circle X).continuous
  have hK : IsClosed (K : Set X) :=
    isOpen_interior.isClosed_compl.preimage (orbitMk Circle X).continuous
  have hSS' : (A : Set X) ⊆ S' := fun x hx => Or.inl ⟨x, hx, rfl⟩
  have hu : (S' : Set X) ∪ K = univ := eq_univ_of_forall fun x =>
    (em (orbitMk Circle X x ∈ interior N)).imp (fun h => Or.inr (interior_subset h)) id
  have hL' : orbitSet Circle (MilnorJoin Circle) (S' : Set X) ⊆
      toOrbitsOver Circle (MilnorJoin Circle) X ⁻¹' (orbitMk Circle X '' (A : Set X) ∪ N) := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  let x : cohomology Circle X (S' : Set X) M i := (Cech.cohomologyMap .rel M i
    (toOrbitsOver Circle (MilnorJoin Circle) X).continuous (punit_equivariant _) hL').hom y
  have hx : (mapOfSubset hSS' M i).hom x = (fromOrbits Circle (A : Set X) M i).hom
      ((Cech.restrictMap M i (subset_union_left : orbitMk Circle X '' (A : Set X) ⊆
        orbitMk Circle X '' (A : Set X) ∪ N)).hom y) := by
    rw [mapOfSubset, mapOfSubsetOver_eq, Cech.restrictMap,
      ← Cech.cohomologyMap_id_eq_cohomologyMapOfSubset]
    exact cohomologyMap_apply_eq_apply continuous_id
      (toOrbitsOver Circle (MilnorJoin Circle) X).continuous
      (toOrbitsOver Circle (MilnorJoin Circle) X).continuous continuous_id (fun _ => rfl) _ _ _ _ y
    exact subset_union_left
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hKF : ∀ (g : Circle) (z : K), g • z = z → g = 1 := fun g z hz =>
    hfree g z (fun hzA => z.2 (subset_interior_iff_mem_nhdsSet.2 hN.2 ⟨z.1, hzA, rfl⟩))
      (congrArg Subtype.val hz)
  obtain ⟨k, hk⟩ := exists_tPow_eq_zero_of_forall_free (X := K) (A := traceSub S' K)
    (hS'.preimage continuous_subtype_val) hKF
    ((subspaceMapOver (MilnorJoin Circle) K (S' : Set X) M i).hom x)
  have h₀ : circleTPow (S' : Set X) M i (2 * k + i) x = 0 := by
    have h₁ := (map_circleTPow (B := (traceSub S' K : Set K))
      (fun n => (subspaceMapOver (MilnorJoin Circle) K (S' : Set X) M n).hom)
      (fun _ _ h z => subspaceMapOver_act K _ h _ z) i (2 * k + i) x).trans hk
    obtain ⟨z, hz⟩ := (exact_subspace₁ hu hK hS' M _ _).1 h₁
    have h₂ : orbitSet Circle (MilnorJoin Circle) (univ : Set X) = univ := by
      rw [orbitSet, preimage_univ, image_univ, Quotient.mk_surjective.range_eq]
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) h₂ .rel M (2 * k + i)
    rw [← hz, Subsingleton.elim z 0, map_zero]
  refine ⟨k, ?_⟩
  rw [← hx, ← map_circleTPow (fun n => (mapOfSubset hSS' M n).hom)
    (fun _ _ h z => mapOfSubsetOver_act hSS' h _ z), h₀, map_zero]

/-- **Classes of a subset that extend**: let the action on the compact space `X` be free outside
the closed invariant subset `A`, let `Ȟⁱ⁺²⁺²ᵏ(X; M) = 0` for all `k`, and let the powers of `t` be
injective on `Ȟⁱ_G(A; M)`. Then the restriction `Ȟⁱ_G(X; M) → Ȟⁱ_G(A; M)` is onto. -/
theorem surjective_restrict_of_free {i : ℕ}
    (hX : ∀ k, Subsingleton (Cech.cohomology PUnit.{1} X ∅ M (i + 2 + 2 * k)))
    (ht : ∀ k, Function.Injective (circleTPow (∅ : Set A) M i (2 * k + i))) :
    Function.Surjective (restrict (G := Circle) A M i).hom := by
  intro c
  obtain ⟨k, hk⟩ := exists_tPow_eq_zero_of_free hA hfree ((connecting hA M i).hom c)
  have h₁ : (connecting hA M (2 * k + i)).hom (act rfl (circlePow R k) c) = 0 := by
    refine (connecting_act hA rfl rfl (circlePow R k) c).trans ?_
    rw [circlePow, act_eulerPow]
    exact (congrArg _ hk).trans (smul_zero _)
  obtain ⟨w', hw'⟩ := (exact_pair₂ hA M (2 * k + i) _).1 h₁
  have hG := isGysinSequence_circle (A := (⊥ : SubMulAction Circle X)) isClosed_empty M
  have hs : ∀ k, Function.Surjective (circleTPow (∅ : Set X) M i (2 * k + i)) := by
    intro k
    induction k with
    | zero =>
      have : ∀ m, i = m → Function.Surjective (circleTPow (∅ : Set X) M i m) := by
        rintro _ rfl x
        exact ⟨x, tPow_self (H := fun n => cohomology Circle X (∅ : Set X) M n) _ two_pos i x⟩
      exact this _ (by omega)
    | succ k ih =>
      have h' : 2 + (2 * k + i) = 2 * (k + 1) + i := by omega
      intro y
      have : Subsingleton (Cech.cohomology PUnit.{1} X ∅ M (2 * (k + 1) + i)) := by
        rw [show 2 * (k + 1) + i = i + 2 + 2 * k by omega]
        exact hX k
      obtain ⟨z, rfl⟩ := (hG.exact_t_π h' y).1 (Subsingleton.elim _ _)
      obtain ⟨x, rfl⟩ := ih z
      exact ⟨x, (t_tPow (H := fun n => cohomology Circle X (∅ : Set X) M n) _ two_pos h'
        (by omega) x).symm⟩
  obtain ⟨w, rfl⟩ := hs k w'
  refine ⟨w, ht k ?_⟩
  have e₁ := (act_eulerPow (isThomGroup_circle R) rfl c).symm.trans hw'.symm
  have e₂ := map_circleTPow (A := (∅ : Set X)) (B := (∅ : Set A))
    (fun n => (restrict (G := Circle) A M n).hom)
    (fun _ _ h z => mapOver_id_act _ _ h _ z) i (2 * k + i) w
  exact (e₁.trans e₂).symm

end TopComb.BorelCech
