module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TopComb.Laplacian.Hodge
public import TopComb.PosetFibers.HomologyFiber

/-!
# The chain complex of a set of faces

Let `S` be a set of finite subsets of a linearly ordered set that is closed under taking subsets.
The augmented chain complex of `S` is graded here by the number of vertices: the term in degree `n`
is the free module on the elements of `S` with `n` elements. Its homology in degree `d + 1` is the
reduced homology `H̃_d(S; R)`. This grading makes the chain complex of a join the tensor product of
the chain complexes.

* `TopComb.PosetProducts.faceComplex R hS`: the chain complex.
* `TopComb.PosetProducts.faceComplexHomologyEquiv`: its homology in degree `d + 1` is
  `TopComb.SetChain.RedHom R S d`.
* `TopComb.PosetProducts.subsingleton_homology_zero`: the homology in degree `0` vanishes if there
  is a nonempty face.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp

universe u

namespace TopComb.PosetProducts

open SetChain

variable {α : Type u} [LinearOrder α] (R : Type u) [CommRing R] {S : Set (Finset α)}

section Chains

variable (S) in
/-- The chains on the faces of `S` with `n` elements. -/
abbrev faceChains (n : ℕ) : Submodule R (Finset α →₀ R) := Finsupp.supported R R (faces S n)

instance (n : ℕ) : Module.Free R (faceChains R S n) :=
  Module.Free.of_equiv (Finsupp.supportedEquivFinsupp (M := R) (R := R) (faces S n)).symm

/-- A face as a chain. -/
def faceChain {n : ℕ} (s : faces S n) : faceChains R S n :=
  ⟨single s.1 1, Finsupp.single_mem_supported R _ s.2⟩

/-- Linear maps on the chains are determined by their values on the faces. -/
theorem faceChains_hom_ext {n : ℕ} {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : faceChains R S n →ₗ[R] M} (h : ∀ s : faces S n, f (faceChain R s) = g (faceChain R s)) :
    f = g := by
  let e := Finsupp.supportedEquivFinsupp (M := R) (R := R) (faces S n)
  have he (s : faces S n) : e.symm (single s 1) = faceChain R s := by
    rw [LinearEquiv.symm_apply_eq]
    ext t
    change _ = single s.1 (1 : R) t.1
    simp only [single_apply, Subtype.ext_iff]
  suffices f ∘ₗ e.symm.toLinearMap = g ∘ₗ e.symm.toLinearMap by
    ext x
    simpa using LinearMap.congr_fun this (e x)
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simpa [he] using h s

/-- The boundary map on the chains of `S`. -/
def faceBoundary (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (n : ℕ) :
    faceChains R S (n + 1) →ₗ[R] faceChains R S n :=
  (bd R).restrict fun _ hc => supp_bd R hS hc

@[simp]
theorem coe_faceBoundary (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (n : ℕ) (c : faceChains R S (n + 1)) :
    (faceBoundary R hS n c : Finset α →₀ R) = bd R c := rfl

end Chains

/-- **The augmented chain complex** of a set of faces that is closed under taking subsets, graded by
the number of vertices. -/
def faceComplex (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) : ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (faceChains R S n)
  d i j := if h : j + 1 = i then
    ModuleCat.ofHom (faceBoundary R hS j ∘ₗ
      Submodule.inclusion (le_of_eq (congrArg (faceChains R S) h.symm))) else 0
  shape i j h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    obtain rfl : j + 1 = i := hij
    obtain rfl : k + 1 = j := hjk
    rw [dite_eq_left rfl, dite_eq_left rfl]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (bd_bd R x.1))

variable (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)

theorem faceComplex_d (n : ℕ) :
    (faceComplex R hS).d (n + 1) n = ModuleCat.ofHom (faceBoundary R hS n) := by
  exact dite_eq_left rfl

instance (n : ℕ) : Module.Free R ((faceComplex R hS).X n) :=
  inferInstanceAs (Module.Free R (faceChains R S n))

theorem mem_ker_faceComplex_d {n : ℕ} (x : (faceComplex R hS).X (n + 1)) :
    x ∈ LinearMap.ker ((faceComplex R hS).d (n + 1) n).hom ↔
      bd R (show faceChains R S (n + 1) from x).1 = 0 := by
  rw [faceComplex_d]
  exact LinearMap.mem_ker.trans Subtype.ext_iff

/-- The cycles of the chain complex in degree `d + 1`. -/
def faceCyclesEquiv (d : ℕ) :
    cycles R S d ≃ₗ[R] LinearMap.ker ((faceComplex R hS).d (d + 1) d).hom where
  toFun z := ⟨⟨z.1, z.2.1⟩, (mem_ker_faceComplex_d R hS _).2 z.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨z.1.1, z.1.2, (mem_ker_faceComplex_d R hS _).1 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homology class of a cycle in degree `d + 1`. -/
def faceComplexClass (d : ℕ) : cycles R S d →ₗ[R] (faceComplex R hS).homology (d + 1) :=
  (faceComplex R hS).moduleCatKerHomologyClass (by simp) ∘ₗ (faceCyclesEquiv R hS d).toLinearMap

theorem faceComplexClass_surjective (d : ℕ) : Function.Surjective (faceComplexClass R hS d) :=
  ((faceComplex R hS).moduleCatKerHomologyClass_surjective _).comp
    (faceCyclesEquiv R hS d).surjective

theorem ker_faceComplexClass (d : ℕ) :
    LinearMap.ker (homClass R S d) = LinearMap.ker (faceComplexClass R hS d) := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, homClass_eq_zero_iff]
  refine Iff.trans ?_ ((faceComplex R hS).exact_inclusion_moduleCatKerHomologyClass (n := d + 1)
    (m := d) (p := d + 2) (by simp) (by simp) (faceCyclesEquiv R hS d z)).symm
  constructor
  · rintro ⟨c, hc, hcz⟩
    refine ⟨⟨_, ⟨c, hc⟩, rfl⟩, Subtype.ext (Subtype.ext ?_)⟩
    rw [Submodule.coe_inclusion, faceComplex_d]
    exact hcz
  · rintro ⟨⟨_, c, rfl⟩, h⟩
    refine ⟨c.1, c.2, ?_⟩
    have h' := congrArg (fun x => (x.1 : faceChains R S (d + 1)).1) h
    simp only [Submodule.coe_inclusion, faceComplex_d] at h'
    exact h'

/-- **The homology of the chain complex** in degree `d + 1` is the reduced homology `H̃_d(S; R)`. -/
def faceComplexHomologyEquiv (d : ℕ) :
    RedHom R S d ≃ₗ[R] (faceComplex R hS).homology (d + 1) :=
  equivOfKerEq (Z := cycles R S d) (V := RedHom R S d)
    (V' := (faceComplex R hS).homology (d + 1)) (homClass R S d)
      (faceComplexClass R hS d) (homClass_surjective d)
    (faceComplexClass_surjective R hS d) (ker_faceComplexClass R hS d)

@[simp]
theorem faceComplexHomologyEquiv_homClass (d : ℕ) (z : cycles R S d) :
    faceComplexHomologyEquiv R hS d (homClass R S d z) = faceComplexClass R hS d z :=
  equivOfKerEq_apply (Z := cycles R S d) (V := RedHom R S d)
    (V' := (faceComplex R hS).homology (d + 1)) _ _ _ _ _ z

/-- If there is a face with one element, the augmentation is surjective, and the homology in degree
`0` vanishes. -/
theorem subsingleton_homology_zero {v : α} (hv : {v} ∈ S) :
    Subsingleton ((faceComplex R hS).homology 0) := by
  have hS0 : ∅ ∈ S := hS _ hv _ (Finset.empty_subset _)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, rfl⟩ := (faceComplex R hS).moduleCatKerHomologyClass_surjective (n := 0) (m := 0)
    (by simp) x
  refine ((faceComplex R hS).exact_inclusion_moduleCatKerHomologyClass (n := 0)
    (m := 0) (p := 1) (by simp) (by simp) z).2 ⟨⟨_, ⟨single {v} (z.1.1 ∅), ?_⟩, rfl⟩,
      Subtype.ext (Subtype.ext ?_)⟩
  · exact Finsupp.single_mem_supported R _ ⟨hv, Finset.card_singleton v⟩
  · rw [Submodule.coe_inclusion, faceComplex_d]
    change bd R (single {v} (z.1.1 ∅)) = z.1.1
    have hz : ∀ s, z.1.1 s ≠ 0 → s = ∅ := fun s hs =>
      Finset.card_eq_zero.1 ((supp_iff R).1 z.1.2 s hs).2
    have hb : bdFace R {v} = single ∅ (1 : R) := by
      simp [bdFace, sgn, pos, Finset.filter_singleton]
    rw [bd_single, hb, smul_single, smul_eq_mul, mul_one]
    ext s
    by_cases hs : s = ∅
    · subst hs
      simp
    · rw [single_apply, ite_eq_right (Ne.symm hs)]
      by_contra h
      exact hs (hz s (Ne.symm h))

end TopComb.PosetProducts
