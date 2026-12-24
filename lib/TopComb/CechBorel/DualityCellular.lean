module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.RingTheory.Flat.TorsionFree
public import TopComb.CechBorel.DualityCellStep

/-!
# The Leray–Hirsch theorem over a finite CW complex

Let `(Y, Y')` be a fibre bundle pair over a finite CW complex `B` with projection `p : Y → B` and
fibre `(X, A)`, `X` paracompact Hausdorff and `A` closed, and `Λ` a principal ideal domain.

* `TopComb.Cech.IsCohomologyExtension`: a **cohomology extension of the fibre**, a `Λ`-module
  homomorphism `θ : Ȟ^*(X, A; Λ) → Ȟ^*(Y, Y'; Λ)` of degree zero whose composite with the
  restriction to `(Y_b, Y'_b)` is an isomorphism for every `b ∈ B`;
* `TopComb.Cech.bijective_absLhMap_of_cwComplex`: **the Leray–Hirsch theorem**, Bredon,
  *Introduction to Compact Transformation Groups*, Theorem VII.1.4 (p. 372). If `Ȟ^*(X, A; Λ)` is
  torsion free, then `Ȟ^*(B; Λ) ⊗ Ȟ^*(X, A; Λ) → Ȟ^*(Y, Y'; Λ)`, `β ⊗ α ↦ p^*β ∪ θ(α)`, is
  bijective;
* `TopComb.Cech.relAction`, `TopComb.Cech.absLhMap_mul_tmul`: the map is linear over
  `Ȟ^*(B; Λ)`, which acts on `Ȟ^*(Y, Y'; Λ)` through `p^*` and the cup product;
* `TopComb.Cech.bijective_crossMap_of_cwComplex`: the **Künneth formula**
  `Ȟ^*(B; Λ) ⊗ Ȟ^*(X, A; Λ) ≅ Ȟ^*(B × (X, A); Λ)` (loc. cit., p. 373).

**Proof.** The Leray–Hirsch map is bijective for the pair `(B, B)`, where both sides vanish. The
cells of `B` are removed in the order of decreasing dimension
(`TopComb.Cech.IsLerayHirsch.of_cell`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology Bundle Metric

universe u v w

namespace TopComb.Cech

section Cellular

variable {E B X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]

open RelCWComplex in
/-- A finite CW complex is compact. -/
theorem compactSpace_of_cwComplex [CWComplex (univ : Set B)] [CWComplex.Finite (univ : Set B)] :
    CompactSpace B := by
  have : ∀ n, Finite (cell (univ : Set B) n) := FiniteType.finite_cell
  have := finite_cells_of_finite (C := (univ : Set B))
  rw [← isCompact_univ_iff, ← CWComplex.union (C := (univ : Set B))]
  have h : ⋃ (n : ℕ) (j : cell (univ : Set B) n), closedCell n j =
      ⋃ c : Σ n, cell (univ : Set B) n, closedCell c.1 c.2 := by
    ext x
    simp only [mem_iUnion, Sigma.exists]
  rw [h]
  exact isCompact_iUnion fun c => isCompact_closedCell

variable [T2Space B] [ParacompactSpace X] [T2Space X] {R : Type v} [CommRing R] {p : E → B}
  {S : Set E} {A : Set X} (hb : IsFiberBundlePair p S A) (hA : IsClosed A) {H : ℕ → Type w}
  [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)] [Module.Flat R (⨁ j, H j)]
  {θ : ∀ j, H j →ₗ[R] RelCohomology R E S j}
  (hθ : ∀ b j, Function.Bijective (bundleFibreRestrict R p S b j ∘ₗ θ j))

open RelCWComplex in
include hA hθ in
/-- **The Leray–Hirsch map of a fibre bundle pair over a finite CW complex is bijective.** -/
theorem isLerayHirsch_empty_of_cwComplex [CWComplex (univ : Set B)]
    [CWComplex.Finite (univ : Set B)] : IsLerayHirsch hb.continuous θ ∅ := by
  classical
  have := compactSpace_of_cwComplex (B := B)
  have := hb.t2Space
  have := hb.paracompactSpace
  have := finite_cells_of_finite (C := (univ : Set B))
  have := Fintype.ofFinite (Σ n, cell (univ : Set B) n)
  let K : Finset (Σ n, cell (univ : Set B) n) → Set B := fun s => ⋃ c ∈ s, closedCell c.1 c.2
  have key : ∀ (m : ℕ) (s : Finset (Σ n, cell (univ : Set B) n)), sᶜ.card = m →
      (∀ c ∈ s, ∀ c' : Σ n, cell (univ : Set B) n, c'.1 < c.1 → c' ∈ s) →
        IsLerayHirsch hb.continuous θ (K s) := by
    intro m
    induction m with
    | zero =>
      intro s hs _
      rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hs
      refine isLerayHirsch_of_eq_univ _ _ (eq_univ_of_forall fun x => ?_)
      have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set B) n), closedCell n j := by
        rw [CWComplex.union]
        exact mem_univ x
      obtain ⟨n, j, hx⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨⟨n, j⟩, hs ▸ Finset.mem_univ _, hx⟩
    | succ m ih =>
      intro s hs hs'
      have hne : sᶜ.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image sᶜ (fun c => c.1) hne
      rw [Finset.mem_compl] at hc
      have hlt : ∀ c' : Σ n, cell (univ : Set B) n, c'.1 < c.1 → c' ∈ s := fun c' hc' => by
        by_contra h
        exact absurd (hmin c' (Finset.mem_compl.2 h)) (not_le.2 hc')
      have h₁ := ih (insert c s) (by
        rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hc), hs]
        omega) fun a ha c' hc' => by
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact Finset.mem_insert_of_mem (hlt c' hc')
          · exact Finset.mem_insert_of_mem (hs' a ha c' hc')
      have hKc : K (insert c s) = K s ∪ map c.1 c.2 '' closedBall 0 1 := by
        change ⋃ c' ∈ insert c s, closedCell c'.1 c'.2 = _
        rw [Finset.set_biUnion_insert, union_comm]
        rfl
      rw [hKc] at h₁
      refine h₁.of_cell hb hA hθ ?_ (continuousOn c.1 c.2) ?_ ?_ ?_
      · exact isClosed_biUnion_finset fun c' _ => isClosed_closedCell
      · obtain ⟨I, hI⟩ := CWComplex.mapsTo (C := (univ : Set B)) c.1 c.2
        intro x hx
        obtain ⟨l, hl, j, -, hx'⟩ := by simpa only [mem_iUnion, exists_prop] using hI hx
        exact mem_iUnion₂.2 ⟨⟨l, j⟩, hlt _ hl, hx'⟩
      · refine disjoint_iUnion₂_right.2 fun c' hc' => ?_
        have hle : c'.1 ≤ c.1 := by
          by_contra h
          exact hc (hs' c' hc' c (not_le.1 h))
        change Disjoint (openCell c.1 c.2) (closedCell c'.1 c'.2)
        rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_right]
        refine ⟨?_, disjoint_openCell_of_ne fun h => hc ((show c = c' from h) ▸ hc')⟩
        exact ((CWComplex.disjoint_skeletonLT_openCell (by exact_mod_cast hle)).mono_left
          (cellFrontier_subset_skeletonLT c'.1 c'.2)).symm
      · rw [← source_eq c.1 c.2]
        exact (map c.1 c.2).injOn
  have h := key _ ∅ rfl fun c hc => absurd hc (Finset.notMem_empty c)
  rwa [show K ∅ = ∅ by simp [K]] at h

end Cellular

section Action

variable {R : Type v} [CommRing R] {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  {S : Set E}

/-- **The action of `Ȟ^*(Y; R)` on `Ȟ^*(Y, Y'; R)`** by the cup product. -/
def relAction (S : Set E) :
    CohomologyRing R E →ₗ[R] (⨁ n, RelCohomology R E S n) →ₗ[R] ⨁ n, RelCohomology R E S n :=
  TensorProduct.curry (totalPairing fun i j => relCup i j)

theorem relAction_lof (i j : ℕ) (x : RelCohomology R E ∅ i) (y : RelCohomology R E S j) :
    relAction S (DirectSum.lof R ℕ (RelCohomology R E ∅) i x)
      (DirectSum.lof R ℕ (RelCohomology R E S) j y) =
        DirectSum.lof R ℕ (RelCohomology R E S) (i + j) (relCup i j x y) :=
  totalPairing_lof _ i j x y

/-- The action is associative. -/
theorem relAction_mul (x x' : CohomologyRing R E) (y : ⨁ n, RelCohomology R E S n) :
    relAction S (x * x') y = relAction S x (relAction S x' y) := by
  have hc : ∀ {m n : ℕ} (e : m = n) {i j : ℕ} (h : i + j = m) (h' : i + j = n)
      (a : RelCohomology R E ∅ i) (b : RelCohomology R E S j),
      DirectSum.lof R ℕ (RelCohomology R E S) m (cup (Smith.smulPairing R _) subset_union_right h
        a b) = DirectSum.lof R ℕ (RelCohomology R E S) n (cup (Smith.smulPairing R _)
          subset_union_right h' a b) := by
    rintro m _ rfl i j h h' a b
    rfl
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add x₁ x₂ h₁ h₂ =>
    rw [add_mul, map_add, LinearMap.add_apply, h₁, h₂, map_add, LinearMap.add_apply]
  | of i a =>
    induction x' using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, LinearMap.zero_apply, map_zero]
    | add x₁ x₂ h₁ h₂ =>
      rw [mul_add, map_add, LinearMap.add_apply, h₁, h₂, map_add, LinearMap.add_apply, map_add]
    | of j b =>
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | of l y =>
        rw [of_mul_of_eq (rfl : i + j = i + j)]
        refine (relAction_lof (i + j) l (ringCup rfl a b) y).trans (Eq.trans ?_
          (congrArg (relAction S (DirectSum.lof R ℕ (RelCohomology R E ∅) i a))
            (relAction_lof j l b y)).symm)
        refine Eq.trans ?_ (relAction_lof i (j + l) a (relCup j l b y)).symm
        refine Eq.trans ?_ (hc (add_assoc i j l) (add_assoc i j l).symm rfl a (relCup j l b y))
        exact congrArg _ (cup_assoc _ _ _ _ _ _ _ _
          (fun _ _ _ => ULift.ext (mul_assoc _ _ _)) _ _ _ _ _ _ _)

/-- The class `1` acts as the identity. -/
theorem relAction_one (y : ⨁ n, RelCohomology R E S n) :
    relAction S (1 : CohomologyRing R E) y = y := by
  have hc : ∀ {n j : ℕ} (h : 0 + j = n) (b : RelCohomology R E S j),
      DirectSum.lof R ℕ (RelCohomology R E S) (0 + j) (relCup 0 j (one PUnit.{1} E R) b) =
        DirectSum.lof R ℕ (RelCohomology R E S) n (cup (Smith.smulPairing R _)
          subset_union_right h (one PUnit.{1} E R) b) := by
    rintro _ j rfl b
    rfl
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]
  | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂]
  | of j b =>
    refine (relAction_lof 0 j (one PUnit.{1} E R) b).trans ((hc (zero_add j) b).trans ?_)
    exact congrArg _ (one_cup b)

variable {p : E → B} (hp : Continuous p) {H : ℕ → Type w} [∀ j, AddCommGroup (H j)]
  [∀ j, Module R (H j)] (θ : ∀ j, H j →ₗ[R] RelCohomology R E S j)

/-- **The Leray–Hirsch map is** `β ⊗ α ↦ p^*β ∪ θ(α)` on all elements. -/
theorem absLhMap_tmul (β : CohomologyRing R B) (α : ⨁ j, H j) :
    absLhMap hp θ (β ⊗ₜ α) = relAction S (cohomologyRingMap hp β) (DirectSum.lmap θ α) := by
  have key : absLhMap hp θ = TensorProduct.lift
      ((relAction S ∘ₗ (cohomologyRingMap hp).toLinearMap).compl₂ (DirectSum.lmap θ)) := by
    refine tensor_total_ext fun i j x h => ?_
    rw [absLhMap_lof, TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
      DirectSum.lmap_lof]
    exact ((congrArg (fun z => relAction S z (DirectSum.lof R ℕ _ j (θ j h)))
      (cohomologyRingMap_of hp i x)).trans (relAction_lof i j _ _)).symm
  rw [key]
  rfl

/-- **The Leray–Hirsch map is linear over `Ȟ^*(B; R)`**, which acts on `Ȟ^*(Y, Y'; R)` through
`p^*` and the cup product. -/
theorem absLhMap_mul_tmul (β β' : CohomologyRing R B) (α : ⨁ j, H j) :
    absLhMap hp θ ((β * β') ⊗ₜ α) =
      relAction S (cohomologyRingMap hp β) (absLhMap hp θ (β' ⊗ₜ α)) := by
  rw [absLhMap_tmul, absLhMap_tmul, map_mul, relAction_mul]

/-- The same for all elements of the tensor product. -/
theorem absLhMap_smul (β : CohomologyRing R B) (x : CohomologyRing R B ⊗[R] (⨁ j, H j)) :
    absLhMap hp θ (β • x) = relAction S (cohomologyRingMap hp β) (absLhMap hp θ x) := by
  induction x with
  | tmul β' α => exact absLhMap_mul_tmul hp θ β β' α
  | add x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy]

end Action

section Theorem

variable {R : Type v} [CommRing R] {Y B X : Type u} [TopologicalSpace Y] [TopologicalSpace B]
  [TopologicalSpace X] {p : Y → B} {Y' : Set Y} {A : Set X}

/-- **Cohomology extensions of the fibre** (Bredon, *Introduction to Compact Transformation
Groups*, p. 372) of a fibre bundle pair `(Y, Y')` over `B` with fibre `(X, A)`: a homomorphism
`θ : Ȟ^*(X, A; Λ) → Ȟ^*(Y, Y'; Λ)` of degree zero of `Λ`-modules, given by its components, such that
for every `b ∈ B` the composite with the restriction to the fibre `(Y_b, Y'_b)` over `b` is an
isomorphism `Ȟ^*(X, A; Λ) → Ȟ^*(Y_b, Y'_b; Λ)`. -/
def IsCohomologyExtension (p : Y → B)
    (θ : ∀ j, RelCohomology R X A j →ₗ[R] RelCohomology R Y Y' j) : Prop :=
  ∀ b j, Function.Bijective (bundleFibreRestrict R p Y' b j ∘ₗ θ j)

/-- **The Leray–Hirsch theorem** (Bredon, *Introduction to Compact Transformation Groups*, Theorem
VII.1.4, p. 372): let `(Y, Y')` be a fibre bundle pair over a finite CW complex `B` with projection
`p` and fibre `(X, A)`, where `X` is paracompact Hausdorff and `A` is closed, and let `θ` be a
cohomology extension of the fibre with respect to a principal ideal domain `Λ`. If
`Ȟ^*(X, A; Λ)` is torsion free, then the map
`Ȟ^*(B; Λ) ⊗ Ȟ^*(X, A; Λ) → Ȟ^*(Y, Y'; Λ)`, `β ⊗ α ↦ p^*β ∪ θ(α)`, is bijective. -/
theorem bijective_absLhMap_of_cwComplex [IsDomain R] [IsPrincipalIdealRing R] [T2Space B]
    [CWComplex (univ : Set B)] [CWComplex.Finite (univ : Set B)] [ParacompactSpace X] [T2Space X]
    (hA : IsClosed A) (hb : IsFiberBundlePair p Y' A)
    {θ : ∀ j, RelCohomology R X A j →ₗ[R] RelCohomology R Y Y' j}
    (hθ : IsCohomologyExtension p θ)
    (ht : Submodule.torsion R (⨁ j, RelCohomology R X A j) = ⊥) :
    Function.Bijective (absLhMap hb.continuous θ) := by
  have : Module.Flat R (⨁ j, RelCohomology R X A j) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 ht
  exact (isLerayHirsch_empty_iff _ _).1 (isLerayHirsch_empty_of_cwComplex hb hA hθ)

end Theorem

section Kuenneth

variable {R : Type v} [CommRing R] {B X : Type u} [TopologicalSpace B] [TopologicalSpace X]
  {A : Set X}

variable (R B A) in
/-- **The map of the projection** `pr₂^* : Ȟʲ(X, A; R) → Ȟʲ(B × (X, A); R)`. -/
def sndMap (j : ℕ) : RelCohomology R X A j →ₗ[R] RelCohomology R (B × X) (Prod.snd ⁻¹' A) j :=
  (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j (continuous_snd : Continuous (Prod.snd :
    B × X → X)) (punit_equivariant _) (Subset.refl (Prod.snd ⁻¹' A : Set (B × X)))).hom

variable (R B A) in
/-- **The cross product** `Ȟ^*(B; R) ⊗ Ȟ^*(X, A; R) → Ȟ^*(B × (X, A); R)`,
`β ⊗ α ↦ pr₁^*β ∪ pr₂^*α`. -/
def crossMap : CohomologyRing R B ⊗[R] (⨁ j, RelCohomology R X A j) →ₗ[R]
    ⨁ n, RelCohomology R (B × X) (Prod.snd ⁻¹' A) n :=
  absLhMap (continuous_fst : Continuous (Prod.fst : B × X → B)) (sndMap R B A)

/-- The classes `pr₂^*α` restrict to an isomorphism on every fibre of the product. -/
theorem bijective_fibreRestrict_sndMap (b : B) (j : ℕ) :
    Function.Bijective (fibreRestrict R B A b j ∘ₗ sndMap R B A j) := by
  have e : fibreRestrict R B A b j ∘ₗ sndMap R B A j = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    refine (cohomologyMap_cohomologyMap_apply (Smith.fieldCoeff.{v, u} R) j
      (continuous_const.prodMk continuous_id : Continuous fun x : X => (b, x))
      (continuous_snd : Continuous (Prod.snd : B × X → X)) continuous_id (fun _ => rfl)
      (Subset.refl _) (Subset.refl _) (Subset.refl A) x).trans ?_
    rw [cohomologyMap_id]
    rfl
  rw [e]
  exact Function.bijective_id

variable (B A) in
/-- The product `B × (X, A)` is a fibre bundle pair over `B`. -/
theorem isFiberBundlePair_prod :
    IsFiberBundlePair (Prod.fst : B × X → B) (Prod.snd ⁻¹' A) A := fun b =>
  ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (B × X)).toOpenPartialHomeomorph
     baseSet := univ
     open_baseSet := isOpen_univ
     source_eq := rfl
     target_eq := univ_prod_univ.symm
     proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ => Iff.rfl⟩

variable (R B) in
/-- **The Künneth formula** for a product with a finite CW complex (Bredon, *Introduction to
Compact Transformation Groups*, p. 373): if `Λ` is a principal ideal domain, `B` a finite CW
complex, `X` paracompact Hausdorff, `A ⊆ X` closed and `Ȟ^*(X, A; Λ)` torsion free, the cross
product `Ȟ^*(B; Λ) ⊗ Ȟ^*(X, A; Λ) → Ȟ^*(B × (X, A); Λ)` is bijective. -/
theorem bijective_crossMap_of_cwComplex [IsDomain R] [IsPrincipalIdealRing R] [T2Space B]
    [CWComplex (univ : Set B)] [CWComplex.Finite (univ : Set B)] [ParacompactSpace X] [T2Space X]
    (hA : IsClosed A) (ht : Submodule.torsion R (⨁ j, RelCohomology R X A j) = ⊥) :
    Function.Bijective (crossMap R B A) := by
  refine bijective_absLhMap_of_cwComplex hA (isFiberBundlePair_prod B A) (fun b j => ?_) ht
  let g : X → (Prod.fst : B × X → B) ⁻¹' {b} := fun x => ⟨(b, x), rfl⟩
  let ε : X ≃ₜ (Prod.fst : B × X → B) ⁻¹' {b} :=
    { toFun := g
      invFun := fun y => y.1.2
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Prod.ext (Eq.symm y.2) rfl)
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  have h₁ := bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{v, u} R) j ε
    (A := A) (B := Subtype.val ⁻¹' (Prod.snd ⁻¹' A)) rfl
  refine (Function.Bijective.of_comp_iff' h₁ _).1 ?_
  convert bijective_fibreRestrict_sndMap (R := R) (A := A) b j using 1
  funext x
  exact cohomologyMap_cohomologyMap_apply (Smith.fieldCoeff.{v, u} R) j ε.continuous
    (continuous_subtype_val : Continuous (Subtype.val : (Prod.fst : B × X → B) ⁻¹' {b} → B × X))
    (continuous_const.prodMk continuous_id : Continuous fun x : X => (b, x)) (fun _ => rfl)
    subset_rfl subset_rfl subset_rfl (sndMap R B A j x)

end Kuenneth

end TopComb.Cech
