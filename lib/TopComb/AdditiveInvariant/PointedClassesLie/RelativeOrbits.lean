module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitFiniteness
public import TopComb.BurnsideRingLie.Restriction.FixedPointEquivalence
public import TopComb.TransformationGroups.SmoothBundles.AssociatedOrbitBundle

/-!
# Fixed point sets of pointed spaces with one orbit type

Let `G` be a compact Lie group, `L` a closed subgroup with `W = NL/L`, and `Z` a pointed `G`-space
all of whose points outside the base point have orbit type `(L)`. The evaluation
`G/L × Z^L → Z`, `(gL, z) ↦ g z`, induces for every subgroup `H` of `G` a relative homeomorphism

`(((G/L)^H × Z^L)/W, ((G/L)^H × pt)/W) → (Z^H, pt)`.

Here `(G/L)^H` is a compact free `W`-ENR. Hence the integral homology groups of `Z^H` are finitely
generated if those of `Z^L` are (`PointedGSpace.finite_singH_fixedPoints_of_orbitType`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction Function unitInterval

namespace TopComb

/-! ### Relative homeomorphisms -/

/-- **Relative homeomorphisms.** Let `A ⊆ X` be a neighborhood deformation retract, given by
`u : X → ℝ` with `u = 0` on `A` and a homotopy `R` relative to `A` with `R₀ = id` and
`R₁({u < 1}) ⊆ A`. Let `f : X → Y` be a map with `f⁻¹(B) = A` which is injective outside `A` and for
which `X + B → Y` is a quotient map. If the homology groups of `X`, `A` and `B` are finitely
generated, then so are those of `Y`. -/
theorem finite_singH_of_relativeHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (u : C(X, ℝ)) (R : C(I × X, X)) (hu0 : ∀ x, 0 ≤ u x)
    (hA : ∀ x, x ∈ A ↔ u x = 0) (hR0 : ∀ x, R (0, x) = x) (hRA : ∀ t, ∀ x ∈ A, R (t, x) = x)
    (hR1 : ∀ x, u x < 1 → R (1, x) ∈ A) (f : C(X, Y))
    (hq : IsQuotientMap (Sum.elim f (Subtype.val : B → Y))) (hf : ∀ x, f x ∈ B ↔ x ∈ A)
    (hinj : ∀ x x', x ∉ A → f x = f x' → x = x')
    (hX : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of X)))
    (hAf : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of A)))
    (hBf : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of B))) (n : ℕ) :
    Module.Finite ℤ ((singH n).obj (TopCat.of Y)) := by
  let _ : MulAction (Multiplicative ℤ) X :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _ : MulAction (Multiplicative ℤ) Y :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul (Multiplicative ℤ) X := ⟨continuous_snd⟩
  have : ContinuousSMul (Multiplicative ℤ) Y := ⟨continuous_snd⟩
  let h := integralFixedPointHomology (⊥ : Subgroup (Multiplicative ℤ))
  let P : GTopPair (Multiplicative ℤ) := ⟨X, ⟨A, fun _ _ h ↦ h⟩⟩
  let Q : GTopPair (Multiplicative ℤ) := ⟨Y, ⟨B, fun _ _ h ↦ h⟩⟩
  let φ : P ⟶ Q := ⟨⟨f, fun _ _ ↦ rfl⟩, fun x hx ↦ (hf x).2 hx⟩
  have hconv : ∀ (S : Type) [TopologicalSpace S] [MulAction (Multiplicative ℤ) S]
      [ContinuousSMul (Multiplicative ℤ) S], (∀ (g : (Multiplicative ℤ)) (x : S), g • x = x) →
      (h.IsFinitelyGenerated (GTopPair.ofSpace S) ↔
        ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of S))) := by
    intro S _ _ _ hS
    refine (isFinitelyGenerated_integralFixedPointHomology_iff _ _).trans (forall_congr' fun n ↦ ?_)
    let e : fixedPoints (⊥ : Subgroup (Multiplicative ℤ)) S ≃ₜ S :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, fun g ↦ hS g x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    exact ⟨finite_singH_congr e, finite_singH_congr e.symm⟩
  have hcof : IsGCofibration (Multiplicative ℤ) (P.sub : Set P.carrier) :=
    isGCofibration_of_deformation (A := P.sub) u R (fun _ _ ↦ rfl) hu0 hA (fun _ _ _ ↦ rfl) hR0 hRA
      hR1
  have hP : h.IsFinitelyGenerated P :=
    ((hconv P.sub fun _ _ ↦ rfl).2 hAf).pair ((hconv X fun _ _ ↦ rfl).2 hX)
  have hQ : h.IsFinitelyGenerated Q := (GHomologyTheory.IsFinitelyGenerated.congr φ
    (h.bijective_map_of_isQuotientMap φ hcof hq (fun x hx ↦ (hf x).1 hx) hinj)).1 hP
  exact (hconv Y fun _ _ ↦ rfl).1 (((hconv Q.sub fun _ _ ↦ rfl).2 hBf).space hQ) n

/-! ### The fixed point set `(G/L)^H` as a space over `NL/L` -/

section Coset

variable {G : Type} [Group G] (H L : Subgroup G)

/-- The fixed point set `(G/L)^H`, with the action of `NL/L` by right translations. -/
def cosetFixed : SubMulAction (NormalizerQuotient L) (G ⧸ L) where
  carrier := {q | ∀ h ∈ H, h • q = q}
  smul_mem' w q hq h hh := by rw [smul_comm, hq h hh]

/-- The definition of the fixed cosets. -/
theorem mem_cosetFixed {q : G ⧸ L} : q ∈ cosetFixed H L ↔ ∀ h ∈ H, h • q = q := Iff.rfl

/-- The group `NL/L` acts freely on the fixed cosets. -/
theorem stabilizer_cosetFixed (q : cosetFixed H L) :
    stabilizer (NormalizerQuotient L) q = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun w hw ↦ ?_
  have h : w • (q : G ⧸ L) = (1 : NormalizerQuotient L) • (q : G ⧸ L) :=
    (congrArg Subtype.val hw).trans (one_smul _ _).symm
  exact normalizerQuotient_smul_coset_cancel h

variable [TopologicalSpace G] {L}

/-- The fixed cosets form a closed subset. -/
theorem isClosed_cosetFixed [IsTopologicalGroup G] [T2Space (G ⧸ L)] :
    IsClosed (cosetFixed H L : Set (G ⧸ L)) := by
  have h : (cosetFixed H L : Set (G ⧸ L)) = ⋂ h ∈ H, {q | h • q = q} := by
    ext q
    simp [mem_cosetFixed]
  rw [h]
  exact isClosed_biInter fun h _ ↦ isClosed_eq (continuous_const_smul h) continuous_id

/-- **`(G/L)^H` is an `NL/L`-ENR**, for a closed subgroup `L` of a compact Lie group `G`. -/
theorem isGENR_cosetFixed [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hL : IsClosed (L : Set G)) : IsGENR (NormalizerQuotient L) (cosetFixed H L) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (L : Set G) := hL
  have hNc := Subgroup.isClosed_normalizer hL
  have : CompactSpace (Subgroup.normalizer (L : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hWc : IsClosed ((L.subgroupOf (Subgroup.normalizer (L : Set G)) :
      Subgroup (Subgroup.normalizer (L : Set G))) : Set (Subgroup.normalizer (L : Set G))) :=
    hL.preimage continuous_subtype_val
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient L) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) hWc
  have hP : TopologicalGroup.IsFiniteDimRealLieGroup (G × NormalizerQuotient L) :=
    isFiniteDimRealLieGroup_prod hG hW
  let _ : MulAction (G × NormalizerQuotient L) (G ⧸ L) :=
    MulAction.prodOfSMulCommClass G (NormalizerQuotient L) (G ⧸ L)
  have : ContinuousSMul (G × NormalizerQuotient L) (G ⧸ L) :=
    ⟨(continuous_fst.comp continuous_fst).smul
      ((continuous_snd.comp continuous_fst).smul continuous_snd)⟩
  have : IsPretransitive (G × NormalizerQuotient L) (G ⧸ L) := ⟨fun x y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    refine ⟨(g, 1), ?_⟩
    change g • (1 : NormalizerQuotient L) • x = y
    rw [one_smul, hg]⟩
  have h₂ : IsGENR (G × NormalizerQuotient L) (G ⧸ L) := isGENR_of_isPretransitive hP
  have h₃ := h₂.fixedPoints (H.prod (⊥ : Subgroup (NormalizerQuotient L)))
  let M := H.prod (⊥ : Subgroup (NormalizerQuotient L))
  let φ : NormalizerQuotient L →* Subgroup.normalizer (M : Set (G × NormalizerQuotient L)) :=
    { toFun := fun p => ⟨(1, p), by
        rw [Subgroup.mem_normalizer_iff]
        rintro ⟨a, b⟩
        simp [M, Subgroup.mem_prod]⟩
      map_one' := rfl
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (one_mul 1).symm rfl) }
  have hφ : Continuous φ := (continuous_const.prodMk continuous_id).subtype_mk _
  let _ : MulAction (NormalizerQuotient L) (fixedSubMulAction M (G ⧸ L)) :=
    MulAction.compHom _ φ
  have hmem : ∀ z : G ⧸ L, (∀ p ∈ M, p • z = z) ↔ ∀ k ∈ H, k • z = z := fun z => by
    have key : ∀ k : G, ((k, 1) : G × NormalizerQuotient L) • z = k • z := fun k =>
      congrArg (k • ·) (one_smul (NormalizerQuotient L) z)
    refine ⟨fun h k hk => (key k).symm.trans (h (k, 1) ⟨hk, rfl⟩), ?_⟩
    rintro h ⟨k, w⟩ ⟨hk, hw⟩
    obtain rfl : w = 1 := hw
    exact (key k).trans (h k hk)
  let e : fixedSubMulAction M (G ⧸ L) ≃ₜ cosetFixed H L :=
    { toFun := fun z => ⟨z.1, (hmem z.1).1 z.2⟩
      invFun := fun z => ⟨z.1, (hmem z.1).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact (h₃.of_monoidHom φ hφ fun _ _ => rfl).of_homeomorph e fun w z =>
    Subtype.ext (one_smul G (w • (z.1 : G ⧸ L)))

end Coset

/-! ### Orbit spaces of `(F, pt) × C` -/

namespace BalancedOrbits

variable {W : Type} [Group W] {F C : Type} [TopologicalSpace F] [MulAction W F]
  [TopologicalSpace C] [MulAction W C]

/-- The homeomorphism `(X × Y)/W ≅ (Y × X)/W`. -/
def swapHomeomorph : BalancedOrbits W C F ≃ₜ BalancedOrbits W F C where
  toFun := Quotient.map Prod.swap (by rintro _ q ⟨w, rfl⟩; exact ⟨w, rfl⟩)
  invFun := Quotient.map Prod.swap (by rintro _ q ⟨w, rfl⟩; exact ⟨w, rfl⟩)
  left_inv x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    rfl
  right_inv x := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_swap)

variable [TopologicalSpace W] [ContinuousSMul W F] [ContinuousSMul W C]

/-- **Retraction data on `(F × C)/W`**: a neighborhood deformation retraction of the `W`-space `F`
to the `W`-subspace `A` gives one of `(F × C)/W` to `(A × C)/W`. -/
theorem exists_deformation {A : SubMulAction W F} (hA : IsGCofibration W (A : Set F)) :
    ∃ (u : C(BalancedOrbits W F C, ℝ)) (R : C(I × BalancedOrbits W F C, BalancedOrbits W F C)),
      (∀ x, 0 ≤ u x) ∧ (∀ x, x ∈ sub (F := C) A ↔ u x = 0) ∧ (∀ x, R (0, x) = x) ∧
        (∀ t, ∀ x ∈ sub (F := C) A, R (t, x) = x) ∧
          ∀ x, u x < 1 → R (1, x) ∈ sub (F := C) A := by
  obtain ⟨R, u, hRG, hu, hR0, hRA, huA, hR1⟩ := hA.exists_invariant_deformation
  have hq := isOpenQuotientMap_mk (W := W) (X := F) (F := C)
  let u' : BalancedOrbits W F C → ℝ := fun x ↦ Quotient.liftOn' x (fun p ↦ (u p.1 : ℝ)) (by
    rintro _ q ⟨w, rfl⟩
    exact congrArg Subtype.val (hu w q.1))
  let R' : I × BalancedOrbits W F C → BalancedOrbits W F C := fun p ↦
    Quotient.liftOn' p.2 (fun q ↦ mk W (R (p.1, q.1), q.2)) (by
      rintro _ q ⟨w, rfl⟩
      exact mk_eq_mk_iff.2 ⟨w, Prod.ext (hRG w p.1 q.1).symm rfl⟩)
  have hu' : Continuous u' :=
    hq.isQuotientMap.continuous_iff.2
      (continuous_subtype_val.comp (u.continuous.comp continuous_fst))
  have hR' : Continuous R' := by
    have hq' : IsQuotientMap (Prod.map (id : I → I) (mk W : F × C → _)) :=
      (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
    exact hq'.continuous_iff.2 (hq.continuous.comp ((R.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
  refine ⟨⟨u', hu'⟩, ⟨R', hR'⟩, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun t x hx ↦ ?_,
    fun x hx ↦ ?_⟩ <;> obtain ⟨p, rfl⟩ := mk_surjective x
  · exact (u p.1).2.1
  · exact (huA p.1).symm.trans Subtype.ext_iff
  · exact congrArg (fun y ↦ mk W (y, p.2)) (hR0 p.1)
  · exact congrArg (fun y ↦ mk W (y, p.2)) (hRA t p.1 hx)
  · exact hR1 1 p.1 (u p.1).2.2 (Subtype.coe_lt_coe.1 hx)

end BalancedOrbits

/-! ### Pointed spaces with one orbit type -/

namespace PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {L : Subgroup G}

open BalancedOrbits

/-- The evaluation `G/L × Z^L → Z`, `(gL, z) ↦ g z`, is a closed map for a compact group `G`. -/
theorem isClosedMap_evalPair [IsTopologicalGroup G] {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [MulAction G Z] [ContinuousSMul G Z] :
    IsClosedMap (GTopPair.evalPair L (GTopPair.ofSpace (G := G) Z)).toMap := by
  intro S hS
  have h1 : IsClosedMap fun p : G × Z ↦ p.1 • p.2 := isClosedMap_smul_of_compactSpace (G := G)
  have h2 : IsClosedMap fun p : G × fixedPoints L Z ↦ (p.1, (p.2 : Z)) :=
    (IsClosedEmbedding.id.prodMap (isClosed_fixedPoints_of_subgroup L).isClosedEmbedding_subtypeVal)
      |>.isClosedMap
  have hq : Continuous fun p : G × fixedPoints L Z ↦ (((p.1 : G ⧸ L), p.2) : OrbitProd L _) :=
    (QuotientGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd
  have h3 := h1 _ (h2 _ (hS.preimage hq))
  convert h3 using 1
  ext z
  constructor
  · rintro ⟨⟨q, x⟩, hx, rfl⟩
    induction q using QuotientGroup.induction_on with | H g =>
    exact ⟨_, ⟨(g, x), hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨g, x⟩, hx, rfl⟩, rfl⟩
    exact ⟨_, hx, rfl⟩

/-- **Fixed point sets of a pointed space with one orbit type.** Let `G` be a compact Lie group, `L`
a closed subgroup and `Z` a pointed `G`-space all of whose points outside the base point have the
type `(L)`, and let the base point of `Z^L` be a cofibration for `NL/L`. If the integral homology
groups of `Z^L` are finitely generated, then so are those of `Z^H` for every subgroup `H`. -/
theorem finite_singH_fixedPoints_of_orbitType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hL : IsClosed (L : Set G)) (Z : PointedGSpace.{0} G) [ContinuousSMul G Z] [T2Space Z]
    (hZ : ∀ z : Z, z ≠ Z.pt → orbitTypeOf G z = OrbitType.mk L)
    (hcof : IsGCofibration (NormalizerQuotient L)
      ({((fixedFunctor L).obj Z).pt} : Set ((fixedFunctor L).obj Z)))
    (hF : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of (fixedPoints L Z)))) (H : Subgroup G)
    (n : ℕ) : Module.Finite ℤ ((singH n).obj (TopCat.of (fixedPoints H Z))) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : IsClosed (L : Set G) := hL
  have hNc := Subgroup.isClosed_normalizer hL
  have : CompactSpace (Subgroup.normalizer (L : Set G)) :=
    isCompact_iff_compactSpace.1 hNc.isCompact
  have hWc : IsClosed ((L.subgroupOf (Subgroup.normalizer (L : Set G)) :
      Subgroup (Subgroup.normalizer (L : Set G))) : Set (Subgroup.normalizer (L : Set G))) :=
    hL.preimage continuous_subtype_val
  have hW : TopologicalGroup.IsFiniteDimRealLieGroup (NormalizerQuotient L) :=
    isFiniteDimRealLieGroup_quotient (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc) hWc
  -- the `NL/L`-spaces `F = Z^L` and `D = (G/L)^H`
  let F : PointedGSpace.{0} (NormalizerQuotient L) := (fixedFunctor L).obj Z
  let D := cosetFixed H L
  have : ContinuousSMul (NormalizerQuotient L) F := continuousSMul_fixed
  have hDc : IsClosed (D : Set (G ⧸ L)) := isClosed_cosetFixed H
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc.isCompact
  have hD : IsGENR (NormalizerQuotient L) D := isGENR_cosetFixed H hG hL
  have := hD.continuousSMul
  let A : SubMulAction (NormalizerQuotient L) F := ⟨{F.pt}, fun w x hx ↦ by
    obtain rfl := hx
    exact F.smul_pt w⟩
  obtain ⟨u, R, hu0, huA, hR0, hRA, hR1⟩ := exists_deformation (C := D) (A := A) hcof
  have hfin : ∀ (B : Type) [TopologicalSpace B] [MulAction (NormalizerQuotient L) B]
      [ContinuousSMul (NormalizerQuotient L) B],
      (∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of B))) → ∀ n,
        Module.Finite ℤ ((singH n).obj (TopCat.of (BalancedOrbits (NormalizerQuotient L) B D))) :=
    fun B _ _ _ hB n ↦ finite_singH_congr swapHomeomorph
      (hD.finite_singH_balancedOrbits hW (stabilizer_cosetFixed H L) B hB n)
  -- the evaluation map
  let ev : OrbitProd L (fixedPoints L Z) → Z := (GTopPair.evalPair L (GTopPair.ofSpace Z)).toMap
  have hev : Continuous ev := (GTopPair.evalPair L (GTopPair.ofSpace Z)).toMap.continuous
  have hevG : ∀ (g : G) p, ev (g • p) = g • ev p :=
    (GTopPair.evalPair L (GTopPair.ofSpace Z)).toMap.map_smul
  have hevmk : ∀ (g : G) (z : F), ev ((g : G ⧸ L), z) = g • z.1 := fun _ _ ↦ rfl
  have hevW : ∀ (w : NormalizerQuotient L) (q : G ⧸ L) (z : F), ev (w • q, w • z) = ev (q, z) := by
    intro w q z
    induction w using QuotientGroup.induction_on with | H m =>
    induction q using QuotientGroup.induction_on with | H g =>
    change (g * (m : G)⁻¹) • (m : G) • z.1 = g • z.1
    rw [smul_smul, inv_mul_cancel_right]
  have hstab : ∀ z : F, z ≠ F.pt → stabilizer G z.1 = L := fun z hz ↦
    stabilizer_eq_of_orbitTypeOf hL z.2 (hZ z.1 fun h ↦ hz (Subtype.ext h))
  let f : BalancedOrbits (NormalizerQuotient L) F D → fixedPoints H Z := fun x ↦
    Quotient.liftOn' x (fun p ↦ ⟨ev (p.2.1, p.1), fun h ↦ by
      have h1 := hevG (h : G) (p.2.1, p.1)
      refine h1.symm.trans (congrArg ev (Prod.ext ?_ rfl))
      exact p.2.2 h h.2⟩) (by
        rintro _ p ⟨w, rfl⟩
        exact Subtype.ext (hevW w p.2.1 p.1))
  have hf : Continuous f := isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    ((hev.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk _)
  let pt : fixedPoints H Z := ⟨Z.pt, fun h ↦ Z.smul_pt h⟩
  have hfpt : ∀ x, f x ∈ ({pt} : Set (fixedPoints H Z)) ↔ x ∈ BalancedOrbits.sub (F := D) A := by
    intro x
    obtain ⟨⟨z, q, hq⟩, rfl⟩ := mk_surjective x
    induction q using QuotientGroup.induction_on with | H g =>
    refine (Subtype.ext_iff (a1 := f _) (a2 := pt)).trans ?_
    change g • z.1 = Z.pt ↔ z = F.pt
    rw [smul_eq_iff_eq_inv_smul, Z.smul_pt]
    exact (Subtype.ext_iff (a1 := z) (a2 := F.pt)).symm
  refine finite_singH_of_relativeHomeomorph u R hu0 huA hR0 hRA hR1 ⟨f, hf⟩ (B := {pt}) ?_ hfpt ?_
    (hfin F hF) ?_ (fun n ↦ finite_singH_of_finite _ n) n
  · have hc : IsClosedMap (Sum.elim f (Subtype.val : ({pt} : Set (fixedPoints H Z)) → _)) := by
      refine IsClosedMap.sumElim (fun S hS ↦ ?_) isClosed_singleton.isClosedMap_subtype_val
      have hS' : IsClosed ((fun p : F × D ↦ ((p.2.1, p.1) : OrbitProd L (fixedPoints L Z))) ''
          (BalancedOrbits.mk (NormalizerQuotient L) ⁻¹' S)) := by
        have he : IsClosedEmbedding
            fun p : F × D ↦ ((p.2.1, p.1) : OrbitProd L (fixedPoints L Z)) :=
          (hDc.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).comp
            (Homeomorph.prodComm F D).isClosedEmbedding
        exact he.isClosedMap _ (hS.preimage isOpenQuotientMap_mk.continuous)
      have h1 := isClosedMap_evalPair (L := L) (Z := Z) _ hS'
      convert h1.preimage (continuous_subtype_val (p := fun z ↦ z ∈ fixedPoints H Z)) using 1
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨p, rfl⟩ := mk_surjective x
        exact ⟨_, ⟨p, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
        exact ⟨_, hp, Subtype.ext he⟩
    refine hc.isQuotientMap (hf.sumElim continuous_subtype_val) fun y ↦ ?_
    by_cases hy : y = pt
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
    obtain ⟨g, z, hz, hgz⟩ := mk_le_orbitTypeOf_iff.1
      (hZ y.1 fun h ↦ hy (Subtype.ext h)).ge
    let z' : F := ⟨z, fun l ↦ hz l l.2⟩
    have hz' : z' ≠ F.pt := by
      rintro h
      have h1 : z = Z.pt := congrArg Subtype.val h
      exact hy (Subtype.ext (hgz.symm.trans ((congrArg (g • ·) h1).trans (Z.smul_pt g))))
    refine ⟨.inl (BalancedOrbits.mk _ (z', ⟨(g : G ⧸ L), fun h hh ↦ ?_⟩)), Subtype.ext hgz⟩
    refine QuotientGroup.eq.2 (?_ : (h * g)⁻¹ * g ∈ L)
    rw [← hstab z' hz', mem_stabilizer_iff]
    change ((h * g)⁻¹ * g) • z = z
    rw [mul_smul, inv_smul_eq_iff, mul_smul, hgz]
    exact (y.2 ⟨h, hh⟩).symm
  · intro x x' hx hxx
    obtain ⟨⟨z, q, hq⟩, rfl⟩ := mk_surjective x
    obtain ⟨⟨z', q', hq'⟩, rfl⟩ := mk_surjective x'
    induction q using QuotientGroup.induction_on with | H g =>
    induction q' using QuotientGroup.induction_on with | H g' =>
    have hz : z ≠ F.pt := hx
    have he : g • z.1 = g' • z'.1 := congrArg Subtype.val hxx
    have hz' : z' ≠ F.pt := by
      rintro rfl
      refine hz (Subtype.ext ?_)
      exact (eq_inv_smul_iff.2 (he.trans (Z.smul_pt g'))).trans (Z.smul_pt _)
    have hn : (g'⁻¹ * g) • z.1 = z'.1 := by rw [mul_smul, he, inv_smul_smul]
    have hN : g'⁻¹ * g ∈ Subgroup.normalizer (L : Set G) := by
      refine Subgroup.mem_normalizer_iff.2 fun h ↦ ?_
      rw [← hstab z hz, mem_stabilizer_iff]
      rw [(hstab z hz).trans (hstab z' hz').symm, mem_stabilizer_iff, ← hn, mul_smul,
        inv_smul_smul, mul_smul (g'⁻¹ * g) h]
      exact (smul_left_cancel_iff (g'⁻¹ * g)).symm
    refine (mk_eq_mk_iff.2 ⟨((⟨g'⁻¹ * g, hN⟩ : Subgroup.normalizer (L : Set G)) :
      NormalizerQuotient L), Prod.ext (Subtype.ext hn) (Subtype.ext ?_)⟩).symm
    change ((g * (g'⁻¹ * g)⁻¹ : G) : G ⧸ L) = g'
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · intro n
    refine finite_singH_congr (subHomeomorph A) (hfin A (fun n ↦ ?_) n)
    have : Subsingleton A := inferInstanceAs (Subsingleton ({F.pt} : Set F))
    exact finite_singH_of_finite _ n

end PointedGSpace

end TopComb
