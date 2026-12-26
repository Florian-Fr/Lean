module

public import DifferentialGeometry.Topology.Morse.Handle.Middle.Homology.MiddleHomology

/-!
# The exact sequence of a triple of subspaces

For subsets `T ⊆ S ⊆ Y` of a space the sequence
`H_{k+1}(S, T) → H_{k+1}(Y, T) → H_{k+1}(Y, S) → H_k(S, T) → H_k(Y, T)`
of integral singular homology is exact. The maps are `inclPair` and `tripleBoundary`. Here `T` may
be empty, so the absolute groups are included.

* `TopComb.LowestHandles.tripleBoundary_inclPair`, `inclPair_tripleBoundary`: the composites that
  vanish;
* `TopComb.LowestHandles.exists_inclPair_eq`: exactness at `H_{k+1}(Y, S)`;
* `TopComb.LowestHandles.inclPair_tripleBoundary_eq`: naturality of the boundary;
* `TopComb.LowestHandles.tripleBoundary_discClass`: the boundary of the class of a disc is the class
  of the restriction to the sphere.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits DifferentialGeometry.Topology DifferentialGeometry.Topology.Homology
  DifferentialGeometry.Topology.Morse.Handle.Middle.Homology

universe u

namespace TopComb.LowestHandles

variable {X : Type u} [TopologicalSpace X] {T S Y : Set X}

/-- The composite of two inclusions of pairs. -/
theorem inclPair_inclPair {T' Y' B A : Set X} (hB : B ⊆ S) (hA : A ⊆ T)
    (hB' : S ⊆ Y') (hA' : T ⊆ T') (k : ℕ) (x : relativeHomologyPair B A k) :
    inclPair hB' hA' k (inclPair hB hA k x) = inclPair (hB.trans hB') (hA.trans hA') k x := by
  unfold inclPair
  rw [← ModuleCat.comp_apply, ← relativeHomologyMap_comp]
  rfl

/-- The inclusion of a pair in itself induces the identity. -/
theorem inclPair_self (hB : S ⊆ S) (hA : T ⊆ T) (k : ℕ) (x : relativeHomologyPair S T k) :
    inclPair hB hA k x = x := by
  unfold inclPair
  have h : relativeHomologyMap integerCoefficients (inclOfLE (X := TopCat.of X) hB)
      (Relative.mapsTo_inclOfLE_preimage hB hA) k = 𝟙 _ :=
    relativeHomologyMap_id _ _ _ _ _
  rw [h]
  rfl

/-- The map of the subspace `S` of `Y` onto `S`. -/
abbrev subspaceMap (S Y : Set X) : TopCat.of ↥(Subtype.val ⁻¹' S : Set ↥Y) ⟶ TopCat.of ↥S :=
  TopCat.ofHom ⟨fun x => (⟨x.1.1, x.2⟩ : ↥S),
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem tripleBoundary_apply (T S Y : Set X) (k : ℕ) (z : relativeHomologyPair Y S (k + 1)) :
    tripleBoundary T S Y k z = relπ integerCoefficients (TopCat.of ↥S) (Subtype.val ⁻¹' T) k
      (singularHomologyMap integerCoefficients (subspaceMap S Y) k
        (δ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' S) k z)) := rfl

theorem singularHomologyMap_comp_apply {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (k : ℕ)
    (x : Homology.singularHomology integerCoefficients A k) :
    singularHomologyMap integerCoefficients g k (singularHomologyMap integerCoefficients f k x) =
      singularHomologyMap integerCoefficients (f ≫ g) k x := by
  rw [singularHomologyMap_comp]
  rfl

theorem relπ_inclMap (Z : TopCat.{u}) (A : Set Z) (k : ℕ)
    (x : Homology.singularHomology integerCoefficients (TopCat.of A) k) :
    relπ integerCoefficients Z A k (singularHomologyMap integerCoefficients (incl Z A) k x) = 0 :=
  congrArg (fun m => m x) ((pair Z A).homologyMap_hom_homologyπ integerCoefficients k)

theorem inclMap_δ (Z : TopCat.{u}) (A : Set Z) (k : ℕ)
    (x : relativeHomology integerCoefficients Z A (k + 1)) :
    singularHomologyMap integerCoefficients (incl Z A) k (δ integerCoefficients Z A k x) = 0 :=
  congrArg (fun m => m x) ((pair Z A).homologyδ_comp integerCoefficients (k + 1) k rfl)

/-- **Naturality of the boundary of a triple** for inclusions of triples. -/
theorem inclPair_tripleBoundary_eq {T' S' Y' : Set X} (hT : T ⊆ T') (hS : S ⊆ S') (hY : Y ⊆ Y')
    (k : ℕ) (z : relativeHomologyPair Y S (k + 1)) :
    inclPair hS hT k (tripleBoundary T S Y k z) =
      tripleBoundary T' S' Y' k (inclPair hY hS (k + 1) z) := by
  rw [tripleBoundary_apply, tripleBoundary_apply]
  have h1 := fun y => congrArg (fun m => m y) (relπ_natural integerCoefficients
    (inclOfLE (X := TopCat.of X) hS) (Relative.mapsTo_inclOfLE_preimage hS hT) k)
  have h2 := congrArg (fun m => m z) (δ_natural integerCoefficients
    (inclOfLE (X := TopCat.of X) hY) (Relative.mapsTo_inclOfLE_preimage hY hS) k)
  simp only [ModuleCat.comp_apply] at h1 h2
  unfold inclPair
  rw [h1, ← h2, singularHomologyMap_comp_apply, singularHomologyMap_comp_apply]
  rfl

/-- **The first vanishing composite**: `H_{k+1}(Y, T) → H_{k+1}(Y, S) → H_k(S, T)`. -/
theorem tripleBoundary_inclPair (hTS : T ⊆ S) (k : ℕ) (x : relativeHomologyPair Y T (k + 1)) :
    tripleBoundary T S Y k (inclPair (subset_refl Y) hTS (k + 1) x) = 0 := by
  let g : TopCat.of ↥(Subtype.val ⁻¹' T : Set ↥Y) ⟶ TopCat.of ↥(Subtype.val ⁻¹' T : Set ↥S) :=
    TopCat.ofHom ⟨fun y => ⟨⟨y.1.1, hTS y.2⟩, y.2⟩, by fun_prop⟩
  have h1 := congrArg (fun m => m x) (δ_natural integerCoefficients
    (inclOfLE (X := TopCat.of X) (subset_refl Y))
    (Relative.mapsTo_inclOfLE_preimage (subset_refl Y) hTS) k)
  simp only [ModuleCat.comp_apply] at h1
  rw [tripleBoundary_apply]
  unfold inclPair
  rw [← h1, singularHomologyMap_comp_apply]
  have e : restr (inclOfLE (X := TopCat.of X) (subset_refl Y))
      (Relative.mapsTo_inclOfLE_preimage (subset_refl Y) hTS) ≫ subspaceMap S Y =
      g ≫ incl (TopCat.of ↥S) (Subtype.val ⁻¹' T) := rfl
  rw [e, ← singularHomologyMap_comp_apply, relπ_inclMap]

/-- **The second vanishing composite**: `H_{k+1}(Y, S) → H_k(S, T) → H_k(Y, T)`. -/
theorem inclPair_tripleBoundary (hSY : S ⊆ Y) (k : ℕ) (z : relativeHomologyPair Y S (k + 1)) :
    inclPair hSY (subset_refl T) k (tripleBoundary T S Y k z) = 0 := by
  rw [tripleBoundary_apply]
  have h1 := fun y => congrArg (fun m => m y) (relπ_natural integerCoefficients
    (inclOfLE (X := TopCat.of X) hSY) (Relative.mapsTo_inclOfLE_preimage hSY (subset_refl T)) k)
  simp only [ModuleCat.comp_apply] at h1
  unfold inclPair
  rw [h1, singularHomologyMap_comp_apply]
  have e : subspaceMap S Y ≫ inclOfLE (X := TopCat.of X) hSY =
      incl (TopCat.of ↥Y) (Subtype.val ⁻¹' S) := rfl
  rw [e, inclMap_δ, map_zero]

/-- **Exactness of the sequence of a triple** at `H_{k+1}(Y, S)`. -/
theorem exists_inclPair_eq (hTS : T ⊆ S) (hSY : S ⊆ Y) (k : ℕ)
    (z : relativeHomologyPair Y S (k + 1)) (hz : tripleBoundary T S Y k z = 0) :
    ∃ y : relativeHomologyPair Y T (k + 1), inclPair (subset_refl Y) hTS (k + 1) y = z := by
  have hnat := fun y => congrArg (fun m => m y) (δ_natural integerCoefficients
    (inclOfLE (X := TopCat.of X) (subset_refl Y))
    (Relative.mapsTo_inclOfLE_preimage (subset_refl Y) hTS) k)
  simp only [ModuleCat.comp_apply] at hnat
  let g : TopCat.of ↥(Subtype.val ⁻¹' T : Set ↥S) ⟶ TopCat.of ↥(Subtype.val ⁻¹' T : Set ↥Y) :=
    TopCat.ofHom ⟨fun y => ⟨⟨y.1.1, hSY y.1.2⟩, y.2⟩, by fun_prop⟩
  let ψ : TopCat.of ↥S ⟶ TopCat.of ↥(Subtype.val ⁻¹' S : Set ↥Y) :=
    TopCat.ofHom ⟨fun x => (⟨⟨x.1, hSY x.2⟩, x.2⟩ : ↥(Subtype.val ⁻¹' S : Set ↥Y)),
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩
  rw [tripleBoundary_apply] at hz
  obtain ⟨s, hs⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (les_exact₂ integerCoefficients (TopCat.of ↥S) (Subtype.val ⁻¹' T) k) _ hz
  change singularHomologyMap integerCoefficients (incl _ _) k s = _ at hs
  -- `δ z` is the image of `g s`.
  have h1 : singularHomologyMap integerCoefficients (restr (inclOfLE (X := TopCat.of X)
      (subset_refl Y)) (Relative.mapsTo_inclOfLE_preimage (subset_refl Y) hTS)) k
      (singularHomologyMap integerCoefficients g k s) =
      δ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' S) k z := by
    have h2 := congrArg (singularHomologyMap integerCoefficients ψ k) hs
    rw [singularHomologyMap_comp_apply, singularHomologyMap_comp_apply] at h2
    have e1 : subspaceMap S Y ≫ ψ = 𝟙 _ := rfl
    rw [e1, singularHomologyMap_id] at h2
    rw [singularHomologyMap_comp_apply]
    exact h2
  have h3 : singularHomologyMap integerCoefficients (incl (TopCat.of ↥Y) (Subtype.val ⁻¹' T)) k
      (singularHomologyMap integerCoefficients g k s) = 0 := by
    have h4 := congrArg (singularHomologyMap integerCoefficients
      (incl (TopCat.of ↥Y) (Subtype.val ⁻¹' S)) k) h1
    rw [inclMap_δ, singularHomologyMap_comp_apply] at h4
    exact h4
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (les_exact₁ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' T) k) _ h3
  change δ integerCoefficients _ _ k y = _ at hy
  have h5 : δ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' S) k
      (z - inclPair (subset_refl Y) hTS (k + 1) y) = 0 := by
    rw [map_sub, inclPair, ← hnat, hy, h1, sub_self]
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (les_exact₃ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' S) k) _ h5
  change relπ integerCoefficients _ _ (k + 1) w = _ at hw
  refine ⟨y + relπ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' T) (k + 1) w, ?_⟩
  have h6 := congrArg (fun m => m w) (relπ_natural integerCoefficients
    (inclOfLE (X := TopCat.of X) (subset_refl Y))
    (Relative.mapsTo_inclOfLE_preimage (subset_refl Y) hTS) (k + 1))
  simp only [ModuleCat.comp_apply] at h6
  have e2 : inclOfLE (X := TopCat.of X) (subset_refl Y) = 𝟙 _ := rfl
  have h7 : inclPair (subset_refl Y) hTS (k + 1)
      (relπ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' T) (k + 1) w) =
      relπ integerCoefficients (TopCat.of ↥Y) (Subtype.val ⁻¹' S) (k + 1) w := by
    refine h6.trans ?_
    rw [e2, singularHomologyMap_id]
    rfl
  rw [map_add, h7, hw]
  abel

/-- **Surjectivity from vanishing**: if `H_k(Y, S) = 0`, then every class of `(Y, T)` comes from
`(S, T)`. -/
theorem exists_inclPair_of_isZero (hTS : T ⊆ S) (hSY : S ⊆ Y) {k : ℕ}
    (h : IsZero (relativeHomologyPair Y S k)) (y : relativeHomologyPair Y T k) :
    ∃ x : relativeHomologyPair S T k, inclPair hSY (subset_refl T) k x = y :=
  triple_exact_mid hTS hSY k y ((ModuleCat.subsingleton_of_isZero h).elim _ _)

/-- **The boundary of the class of a disc** is the class of its boundary sphere. -/
theorem tripleBoundary_discClass (T S Y : Set X) {m : ℕ}
    {F G : EuclideanSpace ℝ (Fin (m + 1)) → X} (hF : ContinuousOn F (Metric.closedBall 0 1))
    (hFY : MapsTo F (Metric.closedBall 0 1) Y) (hFS : MapsTo F (Metric.sphere 0 1) S)
    (hFG : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, F y = G y)
    (g : relativeHomology integerCoefficients (TopCat.of (ULift.{u} (Disk (m + 1))))
      (ULift.down ⁻¹' diskSphere (m + 1)) (m + 1)) :
    tripleBoundary T S Y m (discClass Y S F g) = sphereClass S T G (boundaryGen g) := by
  have hG : ContinuousOn G (Spheres.unitSphere m) ∧ MapsTo G (Spheres.unitSphere m) S :=
    ⟨(hF.mono Metric.sphere_subset_closedBall).congr fun y hy => (hFG y hy).symm,
      fun y hy => hFG y hy ▸ hFS hy⟩
  unfold discClass sphereClass
  rw [dite_eq_left_of_eq_true (eq_true ⟨hF, hFY, hFS⟩), dite_eq_left_of_eq_true (eq_true hG)]
  unfold tripleBoundary boundaryGen
  refine (ConcreteCategory.comp_apply _ _ g).symm.trans
    ((ConcreteCategory.congr_hom ?_ g).trans (ConcreteCategory.comp_apply _ _ g))
  simp only [Category.assoc]
  erw [← Category.assoc, ← δ_natural]
  erw [Category.assoc, ← singularHomologyMap_comp_assoc, ← singularHomologyMap_comp_assoc]
  congr 3
  ext z
  exact hFG _ z.2

end TopComb.LowestHandles
