module

public import TopComb.BorelCech.CircleOddSpheresGeneration
public import TopComb.BorelCech.FiniteGroups
public import TopComb.Cech.CircleRootsQuotient
public import TopComb.Cech.QuotientVanishing
public import TopComb.CechBorel.ProjectiveInequality
public import Mathlib.GroupTheory.GroupAction.OfQuotient

/-!
# Points fixed by the roots of unity

* `TopComb.BorelCech.map_of_trivial`: for a trivial homomorphism `φ : G → H` and a map `f : X → Y`,
  the map `Ȟⁿ_H(Y) → Ȟⁿ_G(X)` is the composite `Ȟⁿ_H(Y) → Ȟⁿ(Y) → Ȟⁿ(X) → Ȟⁿ_G(X)`;
* `TopComb.BorelCech.injective_map_fixedSub`: the restriction
  `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ_G(F, F ∩ A; ℤ_p)` is injective if `G` has prime order `p` and
  `(X, A)` is totally nonhomologous to zero (Bredon, *Introduction to Compact Transformation
  Groups*, Theorem VII.1.5, p. 374);
* `TopComb.BorelCech.RootsFixed`: the space `X^{μ_N}`, `μ_N ⊆ S¹` the group of `N`-th roots of
  unity, with the action `z^N * x = z x` of the circle `S¹ ≅ S¹/μ_N`, and its fixed sets.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages
open scoped Pointwise

universe v

namespace TopComb.BorelCech

section Trivial

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction H Y] {R : Type v} [CommRing R]

omit [IsTopologicalGroup H] in
/-- **Trivial homomorphisms**: let `φ : G → H` be trivial, let `G` act trivially on `X` and let
`f : X → Y` be continuous. The map `Ȟⁿ_H(Y; M) → Ȟⁿ_G(X; M)` is the composite of the restriction to
the fibre, `f^*`, and the map of the projection `EG ×_G X → X`. -/
theorem map_of_trivial (φ : G →ₜ* H) (hφ : ∀ g, φ g = 1) (hG : ∀ (g : G) (x : X), g • x = x)
    (f : C(X, Y)) (hf : ∀ g x, f (g • x) = φ g • f x) (M : ModuleCat.{v} R) (n : ℕ)
    (y : cohomology H Y ∅ M n) :
    (map φ f hf (empty_subset (f ⁻¹' ∅)) M n).hom y = (fromFibre (MilnorJoin G) hG ∅ M n).hom
      ((Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
        (empty_subset (f ⁻¹' ∅))).hom ((fibreMap (G := H) ∅ M n).hom y)) := by
  have := Lashof.contractible H
  have : ContinuousConstSMul G X := ⟨fun g => continuous_id.congr fun x => (hG g x).symm⟩
  obtain ⟨e, ⟨c⟩⟩ := id_nullhomotopic (MilnorJoin H)
  have hm : ∀ (g : G) x, MilnorJoin.mapHom φ (g • x) = MilnorJoin.mapHom φ x := fun g x =>
    (MilnorJoin.mapHom_smul φ g x).trans
      ((congrArg (· • MilnorJoin.mapHom φ x) (hφ g)).trans (one_smul H _))
  have h1 : ∀ (g : G) (x : MilnorJoin H), φ.toMonoidHom g • x = x := fun g x => by
    rw [show φ.toMonoidHom g = 1 from hφ g, one_smul]
  let J : ContinuousMap.Homotopy (MilnorJoin.mapHom φ) (ContinuousMap.const (MilnorJoin G) e) :=
    { toFun := fun p => c (p.1, MilnorJoin.mapHom φ p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => c.map_zero_left _
      map_one_left := fun x => c.map_one_left _ }
  have h₂ : map φ f hf (empty_subset (f ⁻¹' ∅)) M n = mapOver φ.toMonoidHom
      (ContinuousMap.const (MilnorJoin G) e) f (fun g _ => (h1 g e).symm) hf
        (empty_subset (f ⁻¹' ∅)) M n := by
    refine mapOver_eq_of_homotopy isClosed_empty (fun g => by rw [smul_set_empty]) _ _ _ _ J
      (fun t g x => ?_) (ContinuousMap.Homotopy.refl f) (fun t g x => hf g x)
        (fun _ _ h => h.elim) _ _
    rw [h1]
    exact congrArg (fun z => c (t, z)) (hm g x)
  rw [h₂, ← fibreMapOver_eq_fibreMap e isClosed_empty]
  refine Eq.symm ((congrArg _ (cohomologyMap_cohomologyMap_apply M n f.continuous
    (fibreIncl H Y e).continuous ((fibreIncl H Y e).comp f).continuous (fun _ => rfl)
    (empty_subset _) (subset_preimage_fibreIncl e ∅) (empty_subset _) y)).trans ?_)
  refine cohomologyMap_cohomologyMap_apply M n (trivialProj (MilnorJoin G) hG).continuous
    ((fibreIncl H Y e).comp f).continuous (assocMap φ.toMonoidHom
      (ContinuousMap.const (MilnorJoin G) e) f (fun g _ => (h1 g e).symm) hf).continuous
    (fun z => ?_) (orbitSet_subset_preimage_trivialProj hG ∅) (empty_subset _) _ y
  induction z using Quotient.inductionOn with
  | h z => rfl

end Trivial

section Prime

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [Finite G] (hG : Nat.card G = p) {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] {A : Set X}

include hG in
/-- **Injectivity of the restriction to the fixed set** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.1.5, p. 374), for the join construction: let the group `G` of
prime order `p` act on the finitistic space `X` with fixed set `F`, and let `A ⊆ X` be closed and
invariant. If the restriction `Ȟ^*_G(X, A; ℤ_p) → Ȟ^*(X, A; ℤ_p)` to the fibre is onto, then
`Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ_G(F, F ∩ A; ℤ_p)` is injective for all `n`. -/
theorem injective_map_fixedSub (hX : Finitistic X) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hT : TotallyNonhomologous G A (Smith.fieldCoeff.{0, 0} (ZMod p)))
    {B : Set (CechBorel.fixedSub G X)} (hB : B = Subtype.val ⁻¹' A) (n : ℕ) :
    Function.Injective (map (.id G) (⟨Subtype.val, continuous_subtype_val⟩ :
      C(CechBorel.fixedSub G X, X)) (fun _ _ => rfl) hB.le
        (Smith.fieldCoeff.{0, 0} (ZMod p)) n).hom := by
  have hF : IsClosed (CechBorel.fixedSub G X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  have hTC : CechBorel.TotallyNonhomologous (G := G) p A := fun i b => by
    obtain ⟨y, hy⟩ := hT i b
    obtain ⟨x, rfl⟩ := (comparison hA hA' _ i).surjective y
    exact ⟨x, (fibreMap_comparison hA hA' x).symm.trans hy⟩
  have hinj := CechBorel.injective_toFixed p hG A hX hA hA' hTC n
  have hBc : IsClosed B := hB ▸ hA.preimage continuous_subtype_val
  have hBG : ∀ g : G, g • B ⊆ B := by
    rintro g _ ⟨x, hx, rfl⟩
    change g • x ∈ B
    rwa [CechBorel.fixedSub_smul]
  have key : Function.Injective (CechBorel.cohomologyInMap (X := CechBorel.fixedSub G X) (Y := X)
      (MonoidHom.id G) (f := Subtype.val) continuous_subtype_val (fun _ _ => rfl)
      (A := Set.univ) (A' := Set.univ) (Set.subset_univ _) hB.le
        (CechBorel.CoeffHom.id (CechBorel.trivialCoeff G (CechBorel.Fp.{0} p))) n).hom := by
    have hB₂ : B = Subtype.val ⁻¹' (A ∩ fixedPoints G X) :=
      hB.trans (Set.ext fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩)
    have hB' := hB.le
    clear hBc hBG
    generalize_proofs h₁ h₂ h₃
    clear hB
    subst hB₂
    have e₁ : (CechBorel.fixedIso p A n).hom = CechBorel.cohomologyInMap
        (X := CechBorel.fixedSub G X) (Y := X) (MonoidHom.id G) (f := Subtype.val)
        continuous_subtype_val (fun _ _ => rfl)
        (A := Set.univ) (A' := fixedPoints G X) (fun a _ => a.2) subset_rfl
          (CechBorel.CoeffHom.id _) n := rfl
    have e₂ : CechBorel.toFixed (G := G) p A n = CechBorel.cohomologyInMap (X := X) (Y := X)
        (MonoidHom.id G) (f := id) continuous_id (fun _ _ => rfl) (Set.subset_univ _)
        Set.inter_subset_left (CechBorel.CoeffHom.id _) n :=
          (CechBorel.cohomologyInMap_eq_restrict _ _).symm
    have e : CechBorel.cohomologyInMap (X := CechBorel.fixedSub G X) (Y := X) (MonoidHom.id G)
        (f := Subtype.val) continuous_subtype_val (fun _ _ => rfl) (A := Set.univ)
        (A' := Set.univ) (Set.subset_univ _) hB'
          (CechBorel.CoeffHom.id (CechBorel.trivialCoeff G (CechBorel.Fp.{0} p))) n =
          CechBorel.toFixed p A n ≫ (CechBorel.fixedIso p A n).hom := by
      rw [e₁, e₂]
      exact CechBorel.cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
        (f := (Subtype.val : CechBorel.fixedSub G X → X)) (f' := id) (A := Set.univ)
        (A' := fixedPoints G X) (A'' := Set.univ)
        (B' := A ∩ fixedPoints G X) (B'' := A) continuous_subtype_val (fun _ _ => rfl)
        continuous_id (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) (fun a _ => a.2)
        subset_rfl (Set.subset_univ _) Set.inter_subset_left (Set.subset_univ _) hB'
        (CechBorel.CoeffHom.id (CechBorel.trivialCoeff G (CechBorel.Fp.{0} p)))
        (CechBorel.CoeffHom.id (CechBorel.trivialCoeff G (CechBorel.Fp.{0} p))) n
    rw [e, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact ((ConcreteCategory.isIso_iff_bijective (CechBorel.fixedIso p A n).hom).1
      inferInstance).1.comp hinj
  intro x y hxy
  obtain ⟨x, rfl⟩ := (comparison hA hA' _ n).surjective x
  obtain ⟨y, rfl⟩ := (comparison hA hA' _ n).surjective y
  have hn := comparison_naturality (M := Smith.fieldCoeff.{0, 0} (ZMod p)) (n := n) hBc hBG hA hA'
    (.id G) (⟨Subtype.val, continuous_subtype_val⟩ : C(CechBorel.fixedSub G X, X))
      (fun _ _ => rfl) hB.le
  exact congrArg _ (key ((comparison hBc hBG _ n).injective ((hn x).trans (hxy.trans (hn y).symm))))

end Prime

section Roots

variable (X : Type) [TopologicalSpace X] [MulAction Circle X] (N : ℕ)

/-- **The space** `X^{μ_N}` of the points of the circle space `X` fixed by the `N`-th roots of
unity, with the action `z^N * x = z x` of the circle. -/
def RootsFixed : Type :=
  fixedPoints (Cech.circleRoots N) X

instance : TopologicalSpace (RootsFixed X N) :=
  inferInstanceAs (TopologicalSpace (fixedPoints (Cech.circleRoots N) X))

instance [T2Space X] : T2Space (RootsFixed X N) :=
  inferInstanceAs (T2Space (fixedPoints (Cech.circleRoots N) X))

instance [CompactSpace X] [T2Space X] [ContinuousSMul Circle X] : CompactSpace (RootsFixed X N) :=
  isCompact_iff_compactSpace.1 (TauCeti.isClosed_fixedPoints_of_continuousConstSMul
    (M := Cech.circleRoots N) (X := X)).isCompact

instance [NeZero N] : MulAction Circle (RootsFixed X N) :=
  @MulAction.compHom (Circle ⧸ Cech.circleRoots N) Circle (RootsFixed X N) _
    (inferInstanceAs (MulAction (Circle ⧸ Cech.circleRoots N)
      (fixedPoints (Cech.circleRoots N) X))) _
    (circleRootsQuotientEquiv (Nat.pos_of_neZero N)).symm.toMonoidHom

variable {X N}

variable (X N) in
/-- The identity from the subspace `X^{μ_N}` of `X` to `RootsFixed X N`. -/
def toRootsFixed : fixedPoints (Cech.circleRoots N) X ≃ₜ RootsFixed X N :=
  Homeomorph.refl _

/-- **`w^N * x = w x`.** -/
theorem pow_smul_rootsFixed [NeZero N] (w : Circle) (x : fixedPoints (Cech.circleRoots N) X) :
    w ^ N • toRootsFixed X N x = toRootsFixed X N (w • x) := by
  have h := circleRootsQuotientEquiv_symm_pow (Nat.pos_of_neZero N) w
  exact (congrArg (fun q : Circle ⧸ Cech.circleRoots N => (inferInstance : MulAction
    (Circle ⧸ Cech.circleRoots N) (fixedPoints (Cech.circleRoots N) X)).smul q x) h).trans rfl

instance [NeZero N] [ContinuousSMul Circle X] : ContinuousSMul Circle (RootsFixed X N) := by
  have hN := Nat.pos_of_neZero N
  have hq : IsQuotientMap fun w : Circle => w ^ N :=
    (continuous_pow N).isClosedMap.isQuotientMap (continuous_pow N)
      (surjective_powMonoidHom_circle hN)
  have hq' : IsOpenQuotientMap fun w : Circle => w ^ N := by
    refine ⟨surjective_powMonoidHom_circle hN, continuous_pow N, ?_⟩
    exact (circleRootsQuotientHomeomorph hN).isOpenMap.comp QuotientGroup.isOpenMap_coe
  refine ⟨((hq'.prodMap (.id (X := RootsFixed X N))).isQuotientMap.continuous_iff).2 ?_⟩
  have h : Continuous fun q : Circle × fixedPoints (Cech.circleRoots N) X => q.1 • q.2 :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact ((toRootsFixed X N).continuous.comp h).congr fun q => (pow_smul_rootsFixed q.1 q.2).symm

/-- The points of `X^{μ_N}` fixed by the circle are the fixed points of `X`. -/
def fixedRootsFixedHomeomorph [NeZero N] :
    fixedPoints Circle (RootsFixed X N) ≃ₜ fixedPoints Circle X :=
  subtypeSubtypeHomeomorph (X := X) (S := fixedPoints (Cech.circleRoots N) X)
      (T₁ := (fixedPoints Circle (RootsFixed X N) : Set (RootsFixed X N))) fun x =>
    ⟨fun h => ⟨fun g => h g, fun z => by
      obtain ⟨w, rfl⟩ := exists_pow_eq_circle (Nat.pos_of_neZero N) z
      exact (pow_smul_rootsFixed w ⟨x, _⟩).trans (Subtype.ext (h w))⟩,
      fun ⟨hP, hQ⟩ w => congrArg Subtype.val ((pow_smul_rootsFixed w ⟨x, hP⟩).symm.trans
        (hQ (w ^ N)))⟩

/-- The points of `X^{μ_N}` fixed by the `M`-th roots of unity are the points of `X` fixed by the
`NM`-th roots of unity. -/
def rootsFixedRootsFixedHomeomorph [NeZero N] (M : ℕ) :
    fixedPoints (Cech.circleRoots M) (RootsFixed X N) ≃ₜ fixedPoints (Cech.circleRoots (N * M)) X :=
  subtypeSubtypeHomeomorph (X := X) (S := fixedPoints (Cech.circleRoots N) X)
      (T₁ := (fixedPoints (Cech.circleRoots M) (RootsFixed X N) : Set (RootsFixed X N))) fun x =>
    ⟨fun h => ⟨fun g => h ⟨g, by
      rw [Cech.mem_circleRoots, pow_mul, Cech.mem_circleRoots.1 g.2, one_pow]⟩,
      fun ⟨z, hz⟩ => by
        obtain ⟨w, rfl⟩ := exists_pow_eq_circle (Nat.pos_of_neZero N) z
        exact (pow_smul_rootsFixed w ⟨x, _⟩).trans (Subtype.ext (h ⟨w, by
          rw [Cech.mem_circleRoots, pow_mul]; exact hz⟩))⟩,
      fun ⟨hP, hQ⟩ ⟨w, hw⟩ => congrArg Subtype.val ((pow_smul_rootsFixed w ⟨x, hP⟩).symm.trans
        (hQ ⟨w ^ N, by rw [Cech.mem_circleRoots, ← pow_mul]; exact hw⟩))⟩

end Roots

end TopComb.BorelCech
