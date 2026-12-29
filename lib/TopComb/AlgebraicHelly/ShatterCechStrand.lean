module

public import TopComb.AlgebraicHelly.ShatterCechEuclidean
public import TopComb.AlgebraicHelly.ShatterSingularBicomplex

/-! # Čech cochains on an arbitrary selected subfamily.

Using the empty open outside the selected support realizes a Čech
strand of the original family. Outside supports contribute zero
cochain spaces, while inside supports retain exactly the original
chains and maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology TopologicalSpace Convexity

namespace TopComb.AlgebraicHelly
universe u

variable (X : TopCat.{u}) (K : Type u) [Field K]
variable {ι : Type u} [LinearOrder ι]
variable (A : ι → Opens X) (T : Finset ι)

/-- Masking by the chosen set of labels. -/
def maskedCechOpen (i : ι) : Opens X := if i ∈ T then A i else ⊥

theorem familyIntersection_mask_eq_of_subset (s : Finset ι) (hs : s ⊆ T) :
    familyIntersection X (fun i => (maskedCechOpen X A T i : Set X)) s =
      familyIntersection X (fun i => (A i : Set X)) s := by
  ext z
  simp only [familyIntersection,Set.mem_iInter]
  constructor <;> intro h i hi <;> simpa [maskedCechOpen, hs hi] using h i hi

theorem familyIntersection_mask_empty_of_not_subset (s : Finset ι) (hs : ¬ s ⊆ T) :
    familyIntersection X (fun i => (maskedCechOpen X A T i : Set X)) s = ∅ := by
  obtain ⟨i,hi,hnot⟩ := Finset.not_subset.mp hs
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh := Set.mem_iInter₂.mp hz i hi
  simp [maskedCechOpen,hnot] at hh

theorem supportedSingularChains_empty (q : ℕ) :
    supportedSingularChains X K ∅ q = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  change z = 0
  ext σ
  by_contra h
  have hσ := (Finsupp.mem_supported K _).mp hz (Finsupp.mem_support_iff.mpr h)
  have hne : (Set.range σ).Nonempty := Set.range_nonempty _
  exact hne.ne_empty (Set.subset_empty_iff.mp hσ)

theorem masked_effectiveSpace_eq (s : Finset ι) (hs : s ⊆ T) (q : ℕ) :
    (openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveSpace s q =
      (openIntersectionDiagram X K A).effectiveSpace s q := by
  simp only [SubchainDiagram.effectiveSpace,openIntersectionDiagram,singularIntersectionDiagram,
    familyIntersection_mask_eq_of_subset X A T s hs]

theorem masked_effectiveSpace_bot (s : Finset ι) (hs : ¬ s ⊆ T) (q : ℕ) :
    (openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveSpace s q = ⊥ := by
  simp only [SubchainDiagram.effectiveSpace,openIntersectionDiagram,singularIntersectionDiagram,
    familyIntersection_mask_empty_of_not_subset X A T s hs, supportedSingularChains_empty, ite_self]

/-- On supports inside T the two chain spaces identify by the
identity on ambient chains. -/
def maskedChainEquiv (s : Finset ι) (hs : s ⊆ T) (q : ℕ) :
    (openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveSpace s q ≃ₗ[K]
      (openIntersectionDiagram X K A).effectiveSpace s q where
  toFun z := ⟨z.val,masked_effectiveSpace_eq X K A T s hs q ▸ z.property⟩
  invFun z := ⟨z.val,(masked_effectiveSpace_eq X K A T s hs q).symm ▸ z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem maskedChainEquiv_boundary (s : Finset ι) (hs : s ⊆ T) (q : ℕ)
    (z : (openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveSpace s (q+1)) :
    maskedChainEquiv X K A T s hs q
      ((openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveBoundary s q z) =
    (openIntersectionDiagram X K A).effectiveBoundary s q
      (maskedChainEquiv X K A T s hs (q+1) z) := rfl

theorem maskedChainEquiv_restriction {s t : Finset ι} (h : s ⊆ t) (ht : t ⊆ T)
    (hsn : s.Nonempty) (q : ℕ)
    (z : (openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveSpace t q) :
    maskedChainEquiv X K A T s (h.trans ht) q
      ((openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveRestriction h q z) =
    (openIntersectionDiagram X K A).effectiveRestriction h q
      (maskedChainEquiv X K A T t ht q z) := by
  apply Subtype.ext
  change ((openIntersectionDiagram X K (maskedCechOpen X A T)).effectiveRestriction h q z).val = _
  rw [SubchainDiagram.effectiveRestriction_nonempty _ _ _ hsn.ne_empty,
    SubchainDiagram.effectiveRestriction_nonempty _ _ _ hsn.ne_empty]
  rfl

/-- Čech cochains of the original ambient family on supports contained in T. -/
abbrev SupportedCechStrand (n : ℕ) :=
  ∀ p q : ℕ, p+q=n → ∀ s : {s : Finset ι // s.card=p+1 ∧ s ⊆ T},
    Module.Dual K ((openIntersectionDiagram X K A).effectiveSpace s.val q)

/-- Extend a strand to the cochains of the masked family. -/
def supportedCechStrandToMasked {n : ℕ} (x : SupportedCechStrand X K A T n) :
    SupportedCechCoordinates X K (maskedCechOpen X A T) n :=
  fun p q h s => if hs : s.val ⊆ T then
    (x p q h ⟨s.val,s.property,hs⟩).comp (maskedChainEquiv X K A T s.val hs q).toLinearMap else 0

/-- Recover the strand from the masked family's cochains. -/
def supportedCechStrandFromMasked {n : ℕ}
    (x : SupportedCechCoordinates X K (maskedCechOpen X A T) n) :
    SupportedCechStrand X K A T n :=
  fun p q h s => (x p q h ⟨s.val,s.property.1⟩).comp
    (maskedChainEquiv X K A T s.val s.property.2 q).symm.toLinearMap

@[simp] theorem supportedCechStrandFromMasked_toMasked {n : ℕ}
    (x : SupportedCechStrand X K A T n) :
    supportedCechStrandFromMasked X K A T (supportedCechStrandToMasked X K A T x) = x := by
  funext p q h s
  apply LinearMap.ext
  intro z
  simp [supportedCechStrandFromMasked,supportedCechStrandToMasked,s.property.2]

@[simp] theorem supportedCechStrandToMasked_fromMasked {n : ℕ}
    (x : SupportedCechCoordinates X K (maskedCechOpen X A T) n) :
    supportedCechStrandToMasked X K A T (supportedCechStrandFromMasked X K A T x) = x := by
  funext p q h s
  apply LinearMap.ext
  intro z
  by_cases hs : s.val ⊆ T
  · simp [supportedCechStrandFromMasked,supportedCechStrandToMasked,hs]
  · have hz : z = 0 := by
      apply Subtype.ext
      have he := congrArg (fun M : Submodule K (SingularChainSpace X K q) => z.val ∈ M)
        (masked_effectiveSpace_bot X K A T _ hs q)
      exact he.mp z.property
    simp [hz]

/-- The strand differential transferred from the total of the
masked family. -/
def supportedCechStrandD (W : Opens X) (hAW : ∀ i, maskedCechOpen X A T i ≤ W)
    (n : ℕ) (x : SupportedCechStrand X K A T n) :
    SupportedCechStrand X K A T (n+1) :=
  supportedCechStrandFromMasked X K A T
    (supportedCechD X K (maskedCechOpen X A T) W hAW n (supportedCechStrandToMasked X K A T x))


/-- In a mixed bidegree the strand differential is the sum of
restriction and dual boundary in the original family. -/
theorem supportedCechStrandD_succ_succ [CharP K 2] (W : Opens X)
    (hAW : ∀ i, maskedCechOpen X A T i ≤ W) (p q : ℕ)
    (x : SupportedCechStrand X K A T (p+q+1))
    (s : {s : Finset ι // s.card=p+2 ∧ s ⊆ T}) :
    supportedCechStrandD X K A T W hAW (p+q+1) x (p+1) (q+1) (by omega) s =
      (∑ i : s.val, (x p (q+1) (by omega)
        ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property.1]; omega,
        (s.val.erase_subset i.val).trans s.property.2⟩).comp
          ((openIntersectionDiagram X K A).effectiveRestriction (s.val.erase_subset i.val) (q+1))) +
      (x (p+1) q (by omega) s).comp ((openIntersectionDiagram X K A).effectiveBoundary s.val q) := by
  apply LinearMap.ext
  intro z
  unfold supportedCechStrandD supportedCechStrandFromMasked
  rw [supportedCechD_succ_succ]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearEquiv.coe_coe, supportedCechStrandToMasked, dite_eq_left s.property.2]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left ((s.val.erase_subset i.val).trans s.property.2)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [maskedChainEquiv_restriction X K A T _ s.property.2
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem i.property, s.property.1]; omega)),
      LinearEquiv.apply_symm_apply]

/-- At the first column only the dual boundary contributes. -/
theorem supportedCechStrandD_zero_succ (W : Opens X)
    (hAW : ∀ i, maskedCechOpen X A T i ≤ W) (q : ℕ)
    (x : SupportedCechStrand X K A T q)
    (s : {s : Finset ι // s.card=1 ∧ s ⊆ T}) :
    supportedCechStrandD X K A T W hAW q x 0 (q+1) (by omega) s =
      (x 0 q (by omega) s).comp ((openIntersectionDiagram X K A).effectiveBoundary s.val q) := by
  apply LinearMap.ext
  intro z
  unfold supportedCechStrandD supportedCechStrandFromMasked
  rw [supportedCechD_zero_succ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    supportedCechStrandToMasked, dite_eq_left s.property.2]
  rw [maskedChainEquiv_boundary, LinearEquiv.apply_symm_apply]

/-- At the bottom row only the face restriction contributes. -/
theorem supportedCechStrandD_succ_zero [CharP K 2] (W : Opens X)
    (hAW : ∀ i, maskedCechOpen X A T i ≤ W) (p : ℕ)
    (x : SupportedCechStrand X K A T p)
    (s : {s : Finset ι // s.card=p+2 ∧ s ⊆ T}) :
    supportedCechStrandD X K A T W hAW p x (p+1) 0 (by omega) s =
      ∑ i : s.val, (x p 0 (by omega)
        ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property.1]; omega,
        (s.val.erase_subset i.val).trans s.property.2⟩).comp
          ((openIntersectionDiagram X K A).effectiveRestriction (s.val.erase_subset i.val) 0) := by
  apply LinearMap.ext
  intro z
  unfold supportedCechStrandD supportedCechStrandFromMasked
  rw [supportedCechD_succ_zero]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_coe,
    supportedCechStrandToMasked]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left ((s.val.erase_subset i.val).trans s.property.2)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [maskedChainEquiv_restriction X K A T _ s.property.2
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem i.property, s.property.1]; omega)),
    LinearEquiv.apply_symm_apply]

/-- Cochains on any selected support of a Euclidean open family
have vanishing cohomology in positive degree at least d. -/
theorem supportedCechStrand_exact_euclidean {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A' : ι → Opens (TopCat.of E)) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (q : ℕ) (hq : d ≤ q+1)
    (x : SupportedCechStrand (TopCat.of E) K A' T (q+1))
    (hx : supportedCechStrandD (TopCat.of E) K A' T
      (cechUnion (maskedCechOpen (TopCat.of E) A' T))
      (le_cechUnion _) (q+1) x = fun _ _ _ _ => 0) :
    ∃ y : SupportedCechStrand (TopCat.of E) K A' T q,
      supportedCechStrandD (TopCat.of E) K A' T
        (cechUnion (maskedCechOpen (TopCat.of E) A' T)) (le_cechUnion _) q y = x := by
  have hx' := congrArg (supportedCechStrandToMasked (TopCat.of E) K A' T) hx
  rw [supportedCechStrandD, supportedCechStrandToMasked_fromMasked] at hx'
  have h0 : supportedCechStrandToMasked (TopCat.of E) K A' T
      (fun _ _ _ _ => 0 : SupportedCechStrand (TopCat.of E) K A' T (q+2)) = fun _ _ _ _ => 0 := by
    funext p r h s
    by_cases hs : s.val ⊆ T <;> simp [supportedCechStrandToMasked,hs]
  rw [h0] at hx'
  obtain ⟨y,hy⟩ := supportedCech_exact_euclidean K (maskedCechOpen (TopCat.of E) A' T) hd q hq _ hx'
  refine ⟨supportedCechStrandFromMasked (TopCat.of E) K A' T y, ?_⟩
  rw [supportedCechStrandD, supportedCechStrandToMasked_fromMasked,hy,
    supportedCechStrandFromMasked_toMasked]

end TopComb.AlgebraicHelly
