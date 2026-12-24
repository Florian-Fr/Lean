module

public import TopComb.CechBorel.CayleyPlane.HopfSpaceRing
public import TopComb.CechBorel.InvolutionSquaresCone

/-!
# Steenrod squares and the product with a segment

Let `D` be the unit disk of `ℝ`, that is, the segment `[-1, 1]`, and `(X, A)` a closed pair of
paracompact Hausdorff spaces.

* `TopComb.Cech.bijective_segCross`: the cross product with the generator of `Ȟ¹(D, ∂D; ℤ₂)` is an
  isomorphism `Ȟʲ(X, A; ℤ₂) ≅ Ȟ¹⁺ʲ(D × X, D × A ∪ ∂D × X; ℤ₂)`.
* `TopComb.Cech.sq_segCross`: it commutes with the Steenrod squares, by the Cartan formula.
* `TopComb.Cech.sq_segment_ne_zero_iff`: `Sqᵏ` is nonzero on `Ȟⁿ(X, A; ℤ₂)` if and only if it is
  nonzero on `Ȟⁿ⁺¹(D × X, D × A ∪ ∂D × X; ℤ₂)`.
* `TopComb.Cech.bijective_restrictMap_of_contractible`: `Ȟⁱ(X, J) → Ȟⁱ(X)` is bijective for `i ≥ 1`
  if `J` is a closed contractible subspace.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Module TopComb.Smith

namespace TopComb.Cech

section Segment

/-- The segment `[-1, 1]`, the unit disk of `ℝ`. -/
abbrev SegDisk : Type := UnitDisk ℝ

/-- A generator of `Ȟ¹(D, ∂D; ℤ₂)` for the segment `D`. -/
theorem exists_segmentClass : ∃ e : RelCohomology (ZMod 2) SegDisk (unitDiskBoundary ℝ) 1,
    IsModuleGenerator (ZMod 2) e :=
  exists_isModuleGenerator ((unitDiskTopEquiv (fieldCoeff.{0, 0} (ZMod 2)) 1 ℝ
    (finrank_self ℝ)).trans ULift.moduleEquiv)

/-- The generator of `Ȟ¹(D, ∂D; ℤ₂)`. -/
def segmentClass : RelCohomology (ZMod 2) SegDisk (unitDiskBoundary ℝ) 1 :=
  exists_segmentClass.choose

theorem isModuleGenerator_segmentClass : IsModuleGenerator (ZMod 2) segmentClass :=
  exists_segmentClass.choose_spec

variable {X : Type} [TopologicalSpace X] {A : Set X}

variable (A) in
/-- `D × A ∪ ∂D × X` in `D × X`, for the segment `D`. -/
abbrev segPair : Set (SegDisk × X) := Prod.snd ⁻¹' A ∪ Prod.fst ⁻¹' unitDiskBoundary ℝ

variable (A) in
/-- **The cross product with the class of the segment**,
`Ȟʲ(X, A; ℤ₂) → Ȟᵐ(D × X, D × A ∪ ∂D × X; ℤ₂)`, `m = j + 1`. -/
def segCross {j m : ℕ} (h : j + 1 = m) : RelCohomology (ZMod 2) X A j →ₗ[ZMod 2]
    RelCohomology (ZMod 2) (SegDisk × X) (segPair A) m :=
  (relProd subset_rfl h).flip (relPull (ZMod 2) continuous_fst subset_rfl 1 segmentClass) ∘ₗ
    relPull (ZMod 2) (A := Prod.snd ⁻¹' A) continuous_snd subset_rfl j

theorem segCross_apply {j m : ℕ} (h : j + 1 = m) (x : RelCohomology (ZMod 2) X A j) :
    segCross A h x = relProd subset_rfl h
      (relPull (ZMod 2) (A := Prod.snd ⁻¹' A) continuous_snd subset_rfl j x)
      (relPull (ZMod 2) continuous_fst subset_rfl 1 segmentClass) := rfl

/-- **The suspension isomorphism**: the cross product with the class of the segment is bijective. -/
theorem bijective_segCross [ParacompactSpace X] [T2Space X] (hA : IsClosed A) {j m : ℕ}
    (h : j + 1 = m) : Function.Bijective (segCross A h) := by
  obtain rfl : m = 1 + j := by omega
  let E := fun i => RelCohomology (ZMod 2) SegDisk (unitDiskBoundary ℝ) i
  let H := fun i => RelCohomology (ZMod 2) X A i
  let C := fun i => RelCohomology (ZMod 2) (SegDisk × X) (segPair A) i
  have hz : ∀ i, i ≠ 1 → Subsingleton (E i) := fun i hi =>
    subsingleton_cohomology_unitDisk _ ℝ (finrank_self ℝ) hi
  have g : IsModuleGenerator (ZMod 2) (DirectSum.lof (ZMod 2) ℕ E 1 segmentClass) :=
    isModuleGenerator_lof hz isModuleGenerator_segmentClass
  let G : ZMod 2 ≃ₗ[ZMod 2] ⨁ i, E i :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod 2) _ _) g
  let L : (⨁ i, H i) ≃ₗ[ZMod 2] (⨁ i, E i) ⊗[ZMod 2] (⨁ i, H i) :=
    (TensorProduct.lid (ZMod 2) _).symm.trans (TensorProduct.congr G (LinearEquiv.refl _ _))
  let Ψ : (⨁ i, H i) →ₗ[ZMod 2] ⨁ i, C i :=
    lhMap (continuous_fst : Continuous (Prod.fst : SegDisk × X → SegDisk))
      (sndMap (ZMod 2) SegDisk A) (unitDiskBoundary ℝ) ∘ₗ L.toLinearMap
  have hΨ : Function.Bijective Ψ :=
    (isLerayHirsch_unitDisk ℝ (ZMod 2) (X := X) hA).comp L.bijective
  have hs : ∀ i, ((-1 : ZMod 2) ^ (1 * i)) = 1 := fun i => by
    rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
  have key : ∀ i (x : H i), Ψ (DirectSum.lof (ZMod 2) ℕ H i x) =
      DirectSum.lof (ZMod 2) ℕ C (1 + i) (segCross A (Nat.add_comm i 1) x) := fun i x => by
    have e1 : L (DirectSum.lof (ZMod 2) ℕ H i x) =
        DirectSum.lof (ZMod 2) ℕ E 1 segmentClass ⊗ₜ DirectSum.lof (ZMod 2) ℕ H i x := by
      change (LinearMap.toSpanSingleton (ZMod 2) _ (DirectSum.lof (ZMod 2) ℕ E 1 segmentClass) 1)
        ⊗ₜ _ = _
      rw [LinearMap.toSpanSingleton_apply, one_smul]
      rfl
    change lhMap _ _ _ (L _) = _
    rw [e1, lhMap, totalPairing_lof, lhCup_apply, hs, one_smul]
    rfl
  constructor
  · intro x y hxy
    refine DirectSum.of_injective j (hΨ.1 ?_)
    exact (key j x).trans ((congrArg _ hxy).trans (key j y).symm)
  · intro y
    obtain ⟨z, hz'⟩ := hΨ.2 (DirectSum.lof (ZMod 2) ℕ C (1 + j) y)
    have h1 : DirectSum.component (ZMod 2) ℕ C (1 + j) ∘ₗ Ψ =
        segCross A (Nat.add_comm j 1) ∘ₗ DirectSum.component (ZMod 2) ℕ H j := by
      refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
      change (Ψ (DirectSum.lof (ZMod 2) ℕ H i x)) (1 + j) =
        segCross A _ ((DirectSum.lof (ZMod 2) ℕ H i x) j)
      rw [key]
      by_cases hij : i = j
      · subst hij
        rw [DirectSum.lof_apply, DirectSum.lof_apply]
      · have a1 : (DirectSum.lof (ZMod 2) ℕ H i x) j = 0 :=
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)
        have a2 : (DirectSum.lof (ZMod 2) ℕ C (1 + i) (segCross A (Nat.add_comm i 1) x))
            (1 + j) = 0 := DirectSum.of_eq_of_ne _ _ _ (by omega)
        rw [a1, a2, map_zero]
    refine ⟨z j, ?_⟩
    have h2 := LinearMap.congr_fun h1 z
    refine h2.symm.trans ?_
    change (Ψ z) (1 + j) = y
    rw [hz', DirectSum.lof_apply]

/-- **The squares commute with the cross product with the class of the segment.** -/
theorem sq_segCross {k n m : ℕ} (h : k + n = m) (h' : k + (n + 1) = m + 1)
    (x : RelCohomology (ZMod 2) X A n) :
    (sq (segPair A) k (n + 1) (m + 1) h').hom (segCross A rfl x) =
      segCross A rfl ((sq A k n m h).hom x) := by
  subst h
  rw [segCross_apply, segCross_apply]
  refine (sq_cup subset_rfl rfl h' _ _).trans ?_
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · have e1 := cohomologyMap_sq (continuous_snd : Continuous (Prod.snd : SegDisk × X → X))
      (A := Prod.snd ⁻¹' A) (B := A) subset_rfl k n (k + n) rfl x
    have e2 : ∀ (i : ℕ) (hi : i = 0) (a : ℕ) (ha : i + 1 = a) (hc : k + n + a = k + n + 1)
        (z : RelCohomology (ZMod 2) (SegDisk × X) (Prod.snd ⁻¹' A) (k + n))
        (w : RelCohomology (ZMod 2) (SegDisk × X) (Prod.fst ⁻¹' unitDiskBoundary ℝ) 1),
        relProd (R := ZMod 2) (subset_rfl : segPair A ⊆ _) hc z ((sq _ i 1 a ha).hom w) =
          relProd (R := ZMod 2) (subset_rfl : segPair A ⊆ _) rfl z w := by
      rintro _ rfl a ha hc z w
      obtain rfl : a = 1 := by omega
      rw [sq_zero]
      rfl
    refine (e2 (k - k) (Nat.sub_self k) _ rfl _ _ _).trans ?_
    exact congrArg (fun z => relProd (R := ZMod 2) (subset_rfl : segPair A ⊆ _) rfl z
      (relPull (ZMod 2) continuous_fst subset_rfl 1 segmentClass)) e1.symm
  · intro i _
    have hi : k - (i.castSucc : ℕ) + 1 ≠ 1 := by
      have := i.2
      simp only [Fin.val_castSucc]
      omega
    have := subsingleton_cohomology_unitDisk (fieldCoeff.{0, 0} (ZMod 2)) ℝ (finrank_self ℝ) hi
    have e1 := cohomologyMap_sq (continuous_fst : Continuous (Prod.fst : SegDisk × X → SegDisk))
      (A := Prod.fst ⁻¹' unitDiskBoundary ℝ) (B := unitDiskBoundary ℝ) subset_rfl
        (k - (i.castSucc : ℕ)) 1 _ rfl segmentClass
    refine (congrArg _ (e1.symm.trans ?_)).trans (map_zero _)
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

/-- **Stability of the squares**: `Sqᵏ` is nonzero on `Ȟⁿ(X, A; ℤ₂)` if and only if it is nonzero on
`Ȟⁿ⁺¹(D × X, D × A ∪ ∂D × X; ℤ₂)`. -/
theorem sq_segment_ne_zero_iff [ParacompactSpace X] [T2Space X] (hA : IsClosed A) {k n m : ℕ}
    (h : k + n = m) (h' : k + (n + 1) = m + 1) :
    sq (segPair A) k (n + 1) (m + 1) h' ≠ 0 ↔ sq A k n m h ≠ 0 := by
  refine not_congr ⟨fun h0 => ?_, fun h0 => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => (bijective_segCross hA rfl).1 ?_)
    rw [← sq_segCross h h', h0]
    exact (map_zero _).symm
  · refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := (bijective_segCross hA rfl).2 y
    refine (sq_segCross h h' x).trans ?_
    rw [h0]
    exact map_zero _

end Segment

section Contractible

variable {X : Type} [TopologicalSpace X] [T2Space X] {J : Set X}

/-- **Cohomology relative to a contractible subspace**: `Ȟⁱ(X, J; M) → Ȟⁱ(X; M)` is bijective for
`i ≥ 1` if `J` is a closed contractible subspace of the Hausdorff space `X`. -/
theorem bijective_restrictMap_of_contractible [ParacompactSpace X] (hJ : IsClosed J)
    [ContractibleSpace J] {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) :
    Function.Bijective
      (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset J) M (n + 1)).hom := by
  have : ParacompactSpace J := hJ.isClosedEmbedding_subtypeVal.paracompactSpace
  have hs : Function.Surjective (cohomologyRestriction J M n).hom := by
    obtain ⟨y, ⟨F⟩⟩ := id_nullhomotopic J
    intro z
    have e1 := cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := n) F
      (A := ∅) (B := ∅) (fun _ _ h => h.elim) (empty_subset _) (empty_subset _)
    have e2 := e1.symm.trans (cohomologyMap_eq_id .rel M n _ _ rfl _)
    have hc : Continuous fun _ : X => y := continuous_const
    refine ⟨(cohomologyMap (G := PUnit.{1}) .rel M n hc (fun _ _ => rfl)
      (empty_subset (_ ⁻¹' (∅ : Set J)))).hom z, ?_⟩
    refine (cohomologyMap_cohomologyMap_apply M n continuous_subtype_val hc continuous_const
      (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _) z).trans ?_
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e2) z
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (exact_closedPair₃ J M n hJ y).mp hy
    obtain ⟨z, rfl⟩ := hs w
    exact (exact_closedPair₂ J M n hJ _).mpr ⟨z, rfl⟩
  · have := subsingleton_cohomology_of_contractibleSpace (X := J) M n
    exact (exact_closedPair₁ J M (n + 1) hJ z).mp (Subsingleton.elim _ _)

end Contractible

end TopComb.Cech
