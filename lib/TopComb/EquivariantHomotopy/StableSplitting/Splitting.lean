module

public import TopComb.EquivariantHomotopy.StableSplitting.FamilyInduction
public import TopComb.EquivariantHomotopy.StableSplitting.WeylSplitting
public import Mathlib.Algebra.DirectSum.Basic

/-!
# The splitting of the equivariant stable homotopy groups

Let `G` be a finite group and let `H_j`, `j ∈ J`, be a complete set of representatives of the
conjugacy classes of subgroups of `G`, with `W_j = NH_j/H_j`. For classifying spaces `EW_j` of the
trivial families of `W_j` and a pointed Hausdorff `G`-space `X` the sum of the splitting maps

`⨁_j ω_n^{W_j}(EW_j⁺ ∧ X^{H_j}) → ω_nᴳ(X)`, `n ∈ ℤ`,

is an isomorphism (`TopComb.bijective_weylSplittingSum`). This is Theorem II(7.7) of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 154, for finite groups. It is the case of the family
of all subgroups in `TopComb.bijective_splittingSum`, for which a point is a classifying space.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint
open scoped DirectSum

namespace TopComb

universe u v w

/-- A point is a classifying space for the family of all subgroups. -/
theorem isFamilyClassifying_univ_punit (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsFamilyClassifying (G := G) (univ : Set (Subgroup G)) PUnit.{u + 1} := by
  have h : IsFamilyNumerable (univ : Set (Subgroup G)) PUnit.{u + 1} := by
    refine (isFamilyNumerable_quotient (mem_univ (⊤ : Subgroup G))).comap
      (⟨⟨fun _ ↦ ((1 : G) : G ⧸ (⊤ : Subgroup G)), continuous_const⟩, fun g _ ↦ ?_⟩ :
        EquivariantMap G PUnit.{u + 1} (G ⧸ (⊤ : Subgroup G)))
    exact QuotientGroup.eq.2 (Subgroup.mem_top _)
  exact (isFamilyClassifying_iff_contractible h).2 fun K _ ↦
    ⟨PUnit.unit, ⟨fun _ ↦ PUnit.unit, continuous_const⟩, fun _ _ _ _ ↦ rfl, fun _ ↦ rfl,
      fun _ ↦ rfl⟩

theorem isSubgroupFamily_univ (G : Type*) [Group G] :
    IsSubgroupFamily (univ : Set (Subgroup G)) :=
  ⟨fun _ _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩

namespace IsConjugacyRepresentatives

variable {G : Type u} [Group G] {J : Type*} {H : J → Subgroup G}

theorem finite [Finite G] (hH : IsConjugacyRepresentatives H) : Finite J := by
  refine Finite.of_injective H fun j j' h ↦ hH.eq_of_conj j j' 1 (h.trans ?_)
  refine ((congrArg (fun f ↦ (H j').map f) ?_).trans (Subgroup.map_id _)).symm
  ext x
  simp

variable (G) in
/-- There is a complete set of representatives of the conjugacy classes of subgroups. -/
theorem exists_representatives : ∃ (J : Type u) (H : J → Subgroup G),
    IsConjugacyRepresentatives H := by
  have hone : ∀ L : Subgroup G, L.map (MulAut.conj (1 : G)).toMonoidHom = L := fun L ↦ by
    refine (congrArg (fun f ↦ L.map f) ?_).trans (Subgroup.map_id _)
    ext x
    simp
  have hmul : ∀ (L : Subgroup G) (a c : G), (L.map (MulAut.conj a).toMonoidHom).map
      (MulAut.conj c).toMonoidHom = L.map (MulAut.conj (c * a)).toMonoidHom := fun L a c ↦ by
    rw [Subgroup.map_map]
    exact congrArg (fun f ↦ L.map f) (MonoidHom.ext fun x ↦ by simp [mul_assoc])
  let s : Setoid (Subgroup G) :=
    { r := fun L L' ↦ ∃ g : G, L = L'.map (MulAut.conj g).toMonoidHom
      iseqv :=
        { refl := fun L ↦ ⟨1, (hone L).symm⟩
          symm := by
            rintro L L' ⟨g, rfl⟩
            exact ⟨g⁻¹, by rw [hmul, inv_mul_cancel, hone]⟩
          trans := by
            rintro L L' L'' ⟨g, rfl⟩ ⟨g', rfl⟩
            exact ⟨g * g', hmul _ _ _⟩ } }
  refine ⟨Quotient s, Quotient.out, fun L ↦ ⟨Quotient.mk s L, ?_⟩, fun j j' g h ↦ ?_⟩
  · exact s.symm (Quotient.mk_out L)
  · rw [← Quotient.out_eq j, ← Quotient.out_eq j']
    exact Quotient.sound ⟨g, h⟩

end IsConjugacyRepresentatives

section Theorem

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {J : Type w}
  {H : J → Subgroup G} {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- The splitting maps `ω₀(T'; Sᵇ ∧ (EW_j⁺ ∧ X^{H_j})) → ω₀ᴳ(T; Sᵇ ∧ X)`. -/
def sphereWeylSplitting (S : SourceSystem H) (b : ℕ) (j : J) :
    StableClasses (S.fix' j) (trivialBase b (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))) →+
      StableClasses S.fix (trivialBase b hx₀) :=
  have := continuousConstSMul_weyl (H j) X
  have := HalfSmash.continuousConstSMul (fixedBase_fix (H j) hx₀) (EW j)
  have := continuousSMul_repSuspension (TrivialRep G b) hx₀
  have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient (H j)) b)
    (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))
  StableClasses.splitting (S.model j).proj
    (sphereInflated (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) hx₀ b
      (freeWeylMap (H j) (EW j) hx₀))

/-- The projection `W × pt^H → W`, for a space `W` with an action of `NH/H`. -/
def prodPointMap (K : Subgroup G) (W : Type*) [TopologicalSpace W]
    [MulAction (NormalizerQuotient K) W] : EquivariantMap (NormalizerQuotient K)
      (W × MulAction.fixedPoints K PUnit.{u + 1}) W :=
  ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ ↦ rfl⟩

/-- The inverse of `prodPointMap`. -/
def prodPointInv (K : Subgroup G) (W : Type*) [TopologicalSpace W]
    [MulAction (NormalizerQuotient K) W] : EquivariantMap (NormalizerQuotient K) W
      (W × MulAction.fixedPoints K PUnit.{u + 1}) :=
  ⟨⟨fun w ↦ (w, ⟨PUnit.unit, fun _ ↦ rfl⟩), continuous_id.prodMk continuous_const⟩, fun _ _ ↦ rfl⟩

omit [Finite G] [DiscreteTopology G] [TopologicalSpace G] [ContinuousConstSMul G X] [T2Space X] in
/-- The isomorphism `ω₀ᴳ(T; Sᵇ ∧ (pt⁺ ∧ X)) → ω₀ᴳ(T; Sᵇ ∧ X)`. -/
theorem bijective_map_proj_punit {T : Type*} [TopologicalSpace T] [MulAction G T] {t₀ : T}
    (ht₀ : ∀ g : G, g • t₀ = t₀) (b : ℕ) :
    Function.Bijective (StableClasses.mapHom (.id G t₀)
      (repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G b) (HalfSmash.proj hx₀ PUnit.{u + 1})) :
        StableClasses ht₀ (SphereHalfSmash.fix (E := PUnit.{u + 1}) (hx₀ := hx₀) (b := b)) →+
          StableClasses ht₀ (trivialBase b hx₀)) := by
  refine (StableClasses.mapAddEquiv (.id G t₀) (repSmashMap (HalfSmash.fix _ hx₀) hx₀
    (TrivialRep G b) (HalfSmash.proj hx₀ PUnit.{u + 1})) (.id G t₀) (repSmashMap hx₀
      (HalfSmash.fix _ hx₀) (TrivialRep G b) (HalfSmash.ofPoint.{u} hx₀)) (.refl _) (.refl _)
        ?_ ?_).bijective
  · rw [← repSmashMap_comp, HalfSmash.ofPoint_proj, repSmashMap_id]
    exact .refl _
  · rw [← repSmashMap_comp, HalfSmash.proj_ofPoint, repSmashMap_id]
    exact .refl _

/-- For the one-point space `E` the splitting map of the family of all subgroups is the splitting
map of `X`. -/
theorem sphereWeylSplitting_map (S : SourceSystem H) (b : ℕ) (j : J)
    (z : SplittingSummand hx₀ b EW S PUnit.{u + 1} j) :
    sphereWeylSplitting hx₀ EW S b j (StableClasses.map (.id _ (S.pt' j))
      (SphereHalfSmash.map (fixedBase_fix (H j) hx₀) b (prodPointMap (H j) (EW j))) z) =
      (StableClasses.mapHom (.id G S.pt) (repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G b)
        (HalfSmash.proj hx₀ PUnit.{u + 1})) : StableClasses S.fix SphereHalfSmash.fix →+
          StableClasses S.fix (trivialBase b hx₀))
          (familySplitting hx₀ b (EW j) (S.model j) PUnit.{u + 1} z) := by
  have := continuousConstSMul_weyl (H j) X
  have := continuousConstSMul_weyl (H j) PUnit.{u + 1}
  have := HalfSmash.continuousConstSMul (fixedBase_fix (H j) hx₀) (EW j)
  have := continuousSMul_repSuspension (TrivialRep G b) hx₀
  have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient (H j)) b)
    (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))
  have := SphereHalfSmash.continuousSMul PUnit.{u + 1} hx₀ b
  have := SphereHalfSmash.continuousConstSMul (E := EW j × MulAction.fixedPoints (H j)
    PUnit.{u + 1}) (hx₀ := fixedBase_fix (H j) hx₀) (b := b)
  refine (StableClasses.splitting_map (S.model j).proj _ _ z).trans (Eq.trans ?_
    (StableClasses.map_splitting (S.model j).proj (familyWeylMap (H j) hx₀ b (EW j)
      PUnit.{u + 1}) _ z).symm)
  exact congrArg (fun c ↦ StableClasses.splitting (S.model j).proj c z)
    (SphereHalfSmash.weylMap_ext _ _ fun _ _ _ ↦ rfl)

variable {EW}

/-- The sum of the splitting maps `ω₀(T'_j; Sᵇ ∧ (EW_j⁺ ∧ X^{H_j})) → ω₀ᴳ(T; Sᵇ ∧ X)`. -/
def sphereWeylSplittingSum [Fintype J] (S : SourceSystem H) (b : ℕ)
    (a : ∀ j, StableClasses (S.fix' j)
      (trivialBase b (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)))) :
    StableClasses S.fix (trivialBase b hx₀) :=
  ∑ j, sphereWeylSplitting hx₀ EW S b j (a j)

/-- The isomorphism of the summands that is induced by `EW_j × pt^{H_j} ≅ EW_j`. -/
def summandPoint (S : SourceSystem H) (b : ℕ) (j : J)
    (z : SplittingSummand hx₀ b EW S PUnit.{u + 1} j) :
    StableClasses (S.fix' j) (trivialBase b (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))) :=
  StableClasses.map (.id _ (S.pt' j)) (SphereHalfSmash.map (fixedBase_fix (H j) hx₀) b
    (prodPointMap (H j) (EW j))) z

omit [Finite G] [DiscreteTopology G] [ContinuousConstSMul G X] [T2Space X]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)] in
theorem bijective_summandPoint (S : SourceSystem H) (b : ℕ) (j : J) :
    Function.Bijective (summandPoint hx₀ (EW := EW) S b j) := by
  have h : (prodPointInv (H j) (EW j)).comp (prodPointMap (H j) (EW j)) = .id _ _ :=
    EquivariantMap.ext fun p ↦ Prod.ext rfl (Subtype.ext rfl)
  have h' : (prodPointMap (H j) (EW j)).comp (prodPointInv (H j) (EW j)) = .id _ _ :=
    EquivariantMap.ext fun p ↦ rfl
  have h1 : EquivariantHomotopic ((prodPointInv (H j) (EW j)).comp (prodPointMap (H j) (EW j)))
      (.id _ _) :=
    h ▸ .refl _
  have h2 : EquivariantHomotopic ((prodPointMap (H j) (EW j)).comp (prodPointInv (H j) (EW j)))
      (.id _ _) :=
    h' ▸ .refl _
  exact SphereHalfSmash.bijective_map (ht₀ := S.fix' j) (fixedBase_fix (H j) hx₀) b h1 h2

theorem sphereWeylSplittingSum_summandPoint [Fintype J] (S : SourceSystem H) (b : ℕ)
    (a : ∀ j, SplittingSummand hx₀ b EW S PUnit.{u + 1} j) :
    sphereWeylSplittingSum hx₀ S b (fun j ↦ summandPoint hx₀ S b j (a j)) =
      (StableClasses.mapHom (.id G S.pt) (repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G b)
        (HalfSmash.proj hx₀ PUnit.{u + 1})) : StableClasses S.fix SphereHalfSmash.fix →+
          StableClasses S.fix (trivialBase b hx₀)) (splittingSum hx₀ b EW S PUnit.{u + 1} a) := by
  rw [splittingSum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ sphereWeylSplitting_map hx₀ EW S b j (a j)

/-- The splitting theorem for the sources `T` and the targets `Sᵇ ∧ X`. -/
theorem bijective_sphereWeylSplittingSum [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    (S : SourceSystem H) (b : ℕ) :
    Function.Bijective (sphereWeylSplittingSum hx₀ (EW := EW) S b) := by
  have h1 := (bijective_map_proj_punit hx₀ S.fix b).comp (bijective_splittingSum hx₀ b hH hEW
    (isSubgroupFamily_univ G) S PUnit.{u + 1} (isFamilyClassifying_univ_punit G))
  have hd := Function.Bijective.piMap fun j ↦ bijective_summandPoint hx₀ (EW := EW) S b j
  refine (Function.Bijective.of_comp_iff (sphereWeylSplittingSum hx₀ (EW := EW) S b) hd).1 ?_
  exact (funext fun a ↦ sphereWeylSplittingSum_summandPoint hx₀ S b a :
    sphereWeylSplittingSum hx₀ (EW := EW) S b ∘ Pi.map (fun j ↦ summandPoint hx₀ S b j) = _) ▸ h1

/-! ### The theorem for all degrees -/

variable (EW) in
/-- The splitting maps `ω₀(T'_j; EW_j⁺ ∧ X^{H_j}) → ω₀ᴳ(T; X)`. -/
def sourceWeylSplitting (S : SourceSystem H) (j : J) :
    StableClasses (S.fix' j) (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) →+
      StableClasses S.fix hx₀ :=
  have := continuousSMul_of_discreteTopology G X
  have := continuousConstSMul_weyl (H j) X
  have := HalfSmash.continuousConstSMul (fixedBase_fix (H j) hx₀) (EW j)
  StableClasses.splitting (S.model j).proj (freeWeylMap (H j) (EW j) hx₀)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- The isomorphism `ω₀ᴳ(T; Y) → ω₀ᴳ(T; S⁰ ∧ Y)`. -/
theorem bijective_map_insertZeroSphere {T Y : Type*} [TopologicalSpace T] [MulAction G T] {t₀ : T}
    (ht₀ : ∀ g : G, g • t₀ = t₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
    (hy₀ : ∀ g : G, g • y₀ = y₀) :
    Function.Bijective (StableClasses.mapHom (.id G t₀) (insertZeroSphere hy₀) :
      StableClasses ht₀ hy₀ →+ StableClasses ht₀ (trivialBase 0 hy₀)) := by
  refine (StableClasses.mapAddEquiv (.id G t₀) (insertZeroSphere hy₀) (.id G t₀)
    (deleteZeroSphere hy₀) (.refl _) (.refl _) ?_ ?_).bijective
  · rw [deleteZeroSphere_insertZeroSphere]
    exact .refl _
  · rw [insertZeroSphere_deleteZeroSphere]
    exact .refl _

/-- The isomorphism `ω₀(T'_j; EW_j⁺ ∧ X^{H_j}) → ω₀(T'_j; S⁰ ∧ (EW_j⁺ ∧ X^{H_j}))`. -/
def summandZero (S : SourceSystem H) (j : J)
    (z : StableClasses (S.fix' j) (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))) :
    StableClasses (S.fix' j) (trivialBase 0 (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))) :=
  StableClasses.map (.id _ (S.pt' j))
    (insertZeroSphere (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))) z

omit [Finite G] [DiscreteTopology G] [ContinuousConstSMul G X] [T2Space X]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)] in
theorem bijective_summandZero (S : SourceSystem H) (j : J) :
    Function.Bijective (summandZero hx₀ (EW := EW) S j) :=
  bijective_map_insertZeroSphere (S.fix' j) _

omit [T2Space X] in
theorem sphereWeylSplitting_zero (S : SourceSystem H) (j : J)
    (z : StableClasses (S.fix' j) (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))) :
    sphereWeylSplitting hx₀ EW S 0 j (summandZero hx₀ S j z) =
      (StableClasses.mapHom (.id G S.pt) (insertZeroSphere hx₀) : StableClasses S.fix hx₀ →+
        StableClasses S.fix (trivialBase 0 hx₀)) (sourceWeylSplitting hx₀ EW S j z) := by
  have := continuousSMul_of_discreteTopology G X
  have := continuousConstSMul_weyl (H j) X
  have := HalfSmash.continuousConstSMul (fixedBase_fix (H j) hx₀) (EW j)
  have := continuousSMul_repSuspension (TrivialRep G 0) hx₀
  have := continuousSMul_repSuspension (TrivialRep (NormalizerQuotient (H j)) 0)
    (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀))
  refine (StableClasses.splitting_map (S.model j).proj _ _ z).trans (Eq.trans ?_
    (StableClasses.map_splitting (S.model j).proj (freeWeylMap (H j) (EW j) hx₀)
      (insertZeroSphere hx₀) z).symm)
  exact congrArg (fun c ↦ StableClasses.splitting (S.model j).proj c z)
    (Subtype.ext (EquivariantMap.ext fun _ ↦ rfl))

/-- The splitting theorem for the sources `T` and the target `X`. -/
theorem bijective_sum_sourceWeylSplitting [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    (S : SourceSystem H) :
    Function.Bijective fun a : ∀ j, StableClasses (S.fix' j)
      (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) ↦
        ∑ j, sourceWeylSplitting hx₀ EW S j (a j) := by
  have h1 := bijective_map_insertZeroSphere S.fix hx₀
  have hd := Function.Bijective.piMap fun j ↦ bijective_summandZero hx₀ (EW := EW) S j
  have h2 := (bijective_sphereWeylSplittingSum hx₀ hH hEW S 0).comp hd
  refine (Function.Bijective.of_comp_iff' h1 _).1 ?_
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mpr h2
  refine (map_sum (StableClasses.mapHom (.id G S.pt) (insertZeroSphere hx₀) :
    StableClasses S.fix hx₀ →+ StableClasses S.fix (trivialBase 0 hx₀)) _ _).trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ (sphereWeylSplitting_zero hx₀ S j (a j)).symm

/-- **The splitting theorem** (T. tom Dieck, *Transformation Groups*, Theorem II(7.7), p. 154), for
a finite group `G`: every element of `ω_nᴳ(X)` is `∑_j ζ_j(a_j)` for exactly one family of elements
`a_j ∈ ω_n^{W_j}(EW_j⁺ ∧ X^{H_j})`. -/
theorem bijective_sum_weylSplitting [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ) :
    Function.Bijective fun a : ∀ j, GradedStableClasses
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n ↦
          ∑ j, weylSplitting (H j) (EW j) hx₀ n (a j) :=
  match n with
  | .ofNat 0 => bijective_sum_sourceWeylSplitting hx₀ hH hEW (SourceSystem.zeroSphere H)
  | .ofNat (n + 1) =>
    bijective_sum_sourceWeylSplitting hx₀ hH hEW ((SourceSystem.zeroSphere H).sphere (n + 1))
  | .negSucc n => bijective_sphereWeylSplittingSum hx₀ hH hEW (SourceSystem.zeroSphere H) (n + 1)

variable (EW) in
/-- **The sum of the splitting maps** `ζ = ⨁ ζ_j : ⨁_j ω_n^{W_j}(EW_j⁺ ∧ X^{H_j}) → ω_nᴳ(X)`
(T. tom Dieck, *Transformation Groups*, (7.6)). -/
def weylSplittingSum [DecidableEq J] (n : ℤ) :
    (⨁ j, GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
      (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) →+
        GradedStableClasses (ZeroSphere.fix.{u} G) hx₀ n :=
  DirectSum.toAddMonoid fun j ↦ weylSplitting (H j) (EW j) hx₀ n

/-- **The splitting theorem** (T. tom Dieck, *Transformation Groups*, Theorem II(7.7), p. 154), for
a finite group `G`: the map `ζ : ⨁_j ω_n^{W_j}(EW_j⁺ ∧ X^{H_j}) → ω_nᴳ(X)` is an isomorphism. -/
theorem bijective_weylSplittingSum [DecidableEq J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ) :
    Function.Bijective (weylSplittingSum (H := H) hx₀ EW n) := by
  have := hH.finite
  have := Fintype.ofFinite J
  have h1 := (bijective_sum_weylSplitting hx₀ hH hEW n).comp
    (DirectSum.addEquivProd fun j ↦ GradedStableClasses
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n).bijective
  refine (congrArg Function.Bijective (funext fun a ↦ Eq.symm ?_)).mpr h1
  classical
  induction a using DirectSum.induction_on with
  | zero => simp
  | of j z =>
    refine Eq.trans ?_ (DirectSum.toAddMonoid_of
      (fun j ↦ weylSplitting (H j) (EW j) hx₀ n) j z).symm
    refine (Finset.sum_eq_single j (fun j' _ hj ↦ ?_) fun hj ↦ (hj (Finset.mem_univ j)).elim).trans
      ?_
    · exact (congrArg (weylSplitting (H j') (EW j') hx₀ n) (DirectSum.of_eq_of_ne (β := fun j ↦
        GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
          (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) j j' z hj)).trans (map_zero _)
    · exact congrArg (weylSplitting (H j) (EW j) hx₀ n) (DirectSum.of_eq_same (β := fun j ↦
        GradedStableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
          (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) j z)
  | add a a' h h' =>
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h h').trans (map_add _ a a').symm)
    refine Eq.trans ?_ Finset.sum_add_distrib
    exact Finset.sum_congr rfl fun j _ ↦ map_add _ _ _

end Theorem

end TopComb
