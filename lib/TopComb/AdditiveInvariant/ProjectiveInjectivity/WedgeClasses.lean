module

public import TopComb.AdditiveInvariant.ProjectiveInjectivity.FreeClass

/-!
# Complexes with stably free homology in one degree

Let `G` be a finite group, let `𝔄_G(1)` be the class of the pointed `G`-complexes of finite type
which are free away from the base point, and let `w(r, n) ∈ K(𝔄_G(1))` be the class of the wedge of
`r` copies of `G⁺ ∧ S^{n+2}` (`wedgeClass`).

* `freeClass_eq_wedgeClass`: if the reduced homology of `X` is concentrated in degree `n`, where it
  is a free `ℤ[G]`-module of rank `r`, then `k(X) = w(r, n)`.
* `exists_freeClass_extension`: a mapping cone whose homology is the direct sum of the homology of
  two complexes with homology in one degree.
* `wedgeClass_mem`: the classes `w(r, n)` are multiples of `w(1, 0)`.
* `freeClass_mem_of_stablyFree`: if the reduced homology of `X` is concentrated in one degree and
  stably free, then `k(X)` is a multiple of `w(1, 0)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidAlgebra TauCeti Function Topology Set TopComb.PointedGSpace
  TopComb.GTopPair TopComb.GHomologyTheory

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

namespace PointedGSpace

/-- Pointed `G`-spaces of the same homotopy type have isomorphic reduced homology modules. -/
theorem HomotopyEquivalent.nonempty_reducedHomology {X Y : PointedGSpace.{0} G} [ContinuousSMul G X]
    [ContinuousSMul G Y] (h : HomotopyEquivalent X Y) (q : ℕ) :
    Nonempty (reducedHomology X q ≃ₗ[ℤ[G]] reducedHomology Y q) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨.ofBijective _ (bijective_reducedHomologyMap hf q)⟩

/-- The mapping cone of a homology equivalence is acyclic. -/
theorem subsingleton_reducedHomology_cone_of_bijective [LocallyCompactSpace G]
    {X Y : PointedGSpace.{0} G} [ContinuousSMul G X] [ContinuousSMul G Y] (f : X ⟶ Y)
    [ContinuousSMul G (cone f)]
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)))
    (h : ∀ q, Bijective (reducedHomologyMap f q)) (q : ℕ) :
    Subsingleton (reducedHomology (cone f) q) := by
  rcases q with _ | q
  · refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨y, rfl⟩ := surjective_reducedHomologyMap_coneIncl_zero f hcof z
    exact (exact_reducedHomologyMap_coneIncl f hcof 0 y).2 ((h 0).2 y)
  · exact subsingleton_reducedHomology_cone f hcof q (h _).2 (h _).1

end PointedGSpace

variable [DiscreteTopology G] {X Y : PointedGSpace.{0} G}

/-- **Extensions**: let the reduced homology of `X` be concentrated in degree `n` and projective,
and that of `Y` in degree `n + 1`. Then there is an object `C` of `𝔄_G(1)` with `k(C) = k(Y) - k(X)`
whose reduced homology is concentrated in degree `n + 1`, where it is `H̃_{n+1}(Y) × H̃_n(X)`. -/
theorem exists_freeClass_extension [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : IsFreeFiniteTypeGComplex X) (hY : IsFreeFiniteTypeGComplex Y) {n : ℕ}
    (hx : ∀ q ≠ n, Subsingleton (reducedHomology X q))
    (hy : ∀ q ≠ n + 1, Subsingleton (reducedHomology Y q))
    [Module.Projective ℤ[G] (reducedHomology X n)] :
    ∃ (C : PointedGSpace.{0} G) (hC : IsFreeFiniteTypeGComplex C) (_ : ContinuousSMul G C),
      freeClass hC = freeClass hY - freeClass hX ∧
        (∀ q ≠ n + 1, Subsingleton (reducedHomology C q)) ∧
          Nonempty (reducedHomology C (n + 1) ≃ₗ[ℤ[G]]
            reducedHomology Y (n + 1) × reducedHomology X n) := by
  obtain ⟨K, a, hK⟩ := hX.1.exists_complex
  obtain ⟨KY, b, hKY⟩ := hY.1.exists_complex
  let f := constHom X Y
  obtain ⟨C, hC, he, hk, -⟩ := exists_freeClass_cone hX hY K KY (n := max a b)
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left a b))))
    (univ_subset_iff.1 (hKY.symm.subset.trans (KY.skeletonLT_mono (by lia)))) f
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have := hC.1.continuousSMul
  have hcof := isGCofibration_ends hX.1.isGComplex
  refine ⟨C, hC, inferInstance, hk, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨e⟩ := he.nonempty_reducedHomology q
    refine @Equiv.subsingleton _ _ e.symm.toEquiv ?_
    rcases q with _ | q
    · have := hy 0 (by lia)
      exact (surjective_reducedHomologyMap_coneIncl_zero f hcof).subsingleton
    · obtain ⟨u, v, huv, -, -⟩ := exists_reducedHomology_cone_exact f hcof q
      have := hy (q + 1) hq
      have := hx q (by lia)
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      obtain ⟨y, rfl⟩ := (huv z).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, map_zero]
  · obtain ⟨e⟩ := he.nonempty_reducedHomology (n + 1)
    obtain ⟨u, v, huv, hu, hv⟩ := exists_reducedHomology_cone_exact f hcof n
    obtain ⟨l, hl⟩ := Module.projective_lifting_property v .id (hv (hy n (by lia)))
    exact ⟨e.symm ≪≫ₗ (huv.splitSurjectiveEquiv (hu (hx _ (by lia))) ⟨l, hl⟩).1⟩

variable [Finite G]

theorem isFreeFiniteTypeGComplex_freeWedge (r n : ℕ) :
    IsFreeFiniteTypeGComplex (freeWedge G (Fin r) n) := by
  obtain ⟨K, hK⟩ := exists_freeWedgeComplex G (Fin r) n
  refine isFreeFiniteTypeGComplex_of_finite K hK stabilizer_freeWedge fun q ↦ ?_
  by_cases hq : q = n + 2
  · subst hq
    exact Module.Finite.of_basis (freeWedgeBasis G (Fin r) n)
  · have := subsingleton_reducedHomology_freeWedge (G := G) (J := Fin r) hq
    infer_instance

variable (G) in
/-- **The class `w(r, n)`** of the wedge of `r` copies of `G⁺ ∧ S^{n+2}`. -/
def wedgeClass (r n : ℕ) : ConeGroup (IsFreeFiniteTypeGComplex (G := G)) :=
  freeClass (isFreeFiniteTypeGComplex_freeWedge (G := G) r n)

/-- **Complexes with free homology in one degree**: if the reduced homology of `X` is concentrated
in degree `n`, where it is free of rank `r` over `ℤ[G]`, then `k(X) = w(r, n)`. -/
theorem freeClass_eq_wedgeClass [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X) {n r : ℕ}
    (h : ∀ q ≠ n, Subsingleton (reducedHomology X q))
    (b : Module.Basis (Fin r) ℤ[G] (reducedHomology X n)) :
    freeClass hX = wedgeClass G r n := by
  let X' := coneSusp.obj (coneSusp.obj X)
  let W := freeWedge G (Fin r) n
  have hsc : SimplyConnectedSpace X' := hX.simplyConnected
  obtain ⟨e⟩ := nonempty_reducedHomology_susp_susp hX n
  have hz (q : ℕ) (hq : q ≠ n + 2) : Subsingleton (reducedHomology X' q) :=
    subsingleton_reducedHomology_susp_susp hX fun p hp ↦ h p (by lia)
  let b' : Module.Basis (Fin r) ℤ[G] (reducedHomology X' (n + 2)) := b.map e.symm
  obtain ⟨f, hf⟩ := exists_freeWedge_hom (X := X') (m := n) (J := Fin r)
    (fun k hk ↦ subsingleton_homotopyGroup_of_reducedHomology (fun q hq ↦ hz q hq.ne) k hk _) b'
  have hb : reducedHomologyMap f (n + 2) =
      ((freeWedgeBasis G (Fin r) n).equiv b' (Equiv.refl _)).toLinearMap :=
    (freeWedgeBasis G (Fin r) n).ext fun j ↦ by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, freeWedgeBasis_apply]
      exact hf j
  have hbij (q : ℕ) : Bijective (reducedHomologyMap f q) := by
    by_cases hq : q = n + 2
    · subst hq
      rw [hb]
      exact LinearEquiv.bijective _
    · have := hz q hq
      have := subsingleton_reducedHomology_freeWedge (G := G) (J := Fin r) hq
      exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩
  have hW := isFreeFiniteTypeGComplex_freeWedge (G := G) r n
  obtain ⟨K, a, hK⟩ := hW.1.exists_complex
  obtain ⟨KY, c, hKY⟩ := hX.susp.susp.1.exists_complex
  obtain ⟨C, hC, he, hk, -⟩ := exists_freeClass_cone hW hX.susp.susp K KY (n := max a c)
    (univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left a c))))
    (univ_subset_iff.1 (hKY.symm.subset.trans (KY.skeletonLT_mono (by lia)))) f
  have : ContinuousSMul G (cone f) := continuousSMul_cone f
  have := hC.1.continuousSMul
  have h0 := freeClass_eq_zero_of_acyclic hC fun q ↦ by
    obtain ⟨e⟩ := he.nonempty_reducedHomology q
    have := subsingleton_reducedHomology_cone_of_bijective f
      (isGCofibration_ends hW.1.isGComplex) hbij q
    exact e.symm.injective.subsingleton
  rw [h0, freeClass_susp_susp hX] at hk
  exact sub_eq_zero.1 hk.symm

/-- `w(r, n + 3) = -w(r, n)`. -/
theorem wedgeClass_add_three (r n : ℕ) : wedgeClass G r (n + 3) = -wedgeClass G r n := by
  have hW := isFreeFiniteTypeGComplex_freeWedge (G := G) r n
  obtain ⟨e⟩ := nonempty_reducedHomology_susp hW.1.isGComplex (n + 2)
  refine ((freeClass_eq_wedgeClass hW.susp (n := n + 3) (fun q hq ↦ ?_)
    ((freeWedgeBasis G (Fin r) n).map e.symm)).symm.trans (freeClass_susp hW))
  rcases q with _ | q
  · exact subsingleton_reducedHomology_susp_zero hW.1.isGComplex
  · obtain ⟨e⟩ := nonempty_reducedHomology_susp hW.1.isGComplex q
    have := subsingleton_reducedHomology_freeWedge (G := G) (J := Fin r) (m := n) (q := q) (by lia)
    exact e.injective.subsingleton

/-- `w(r, n + 1) = -w(r, n)`. -/
theorem wedgeClass_succ (r n : ℕ) : wedgeClass G r (n + 1) = -wedgeClass G r n :=
  (freeClass_eq_wedgeClass (isFreeFiniteTypeGComplex_freeWedge (G := G) r (n + 1)) (n := n + 3)
    (fun _ hq ↦ subsingleton_reducedHomology_freeWedge hq)
      (freeWedgeBasis G (Fin r) (n + 1))).trans (wedgeClass_add_three r n)

/-- `w(r + s, n) = w(r, n) + w(s, n)`. -/
theorem wedgeClass_add (r s n : ℕ) :
    wedgeClass G (r + s) n = wedgeClass G r n + wedgeClass G s n := by
  have b := freeWedgeBasis G (Fin s) n
  have := Module.Projective.of_basis b
  obtain ⟨C, hC, _, hk, hz, ⟨e⟩⟩ := exists_freeClass_extension
    (isFreeFiniteTypeGComplex_freeWedge (G := G) s n)
    (isFreeFiniteTypeGComplex_freeWedge (G := G) r (n + 1)) (n := n + 2)
    (fun _ hq ↦ subsingleton_reducedHomology_freeWedge hq)
    fun _ hq ↦ subsingleton_reducedHomology_freeWedge hq
  have h := freeClass_eq_wedgeClass hC hz
    ((((freeWedgeBasis G (Fin r) (n + 1)).prod b).map e.symm).reindex finSumFinEquiv)
  change freeClass hC = wedgeClass G r (n + 1) - wedgeClass G s n at hk
  rw [h, wedgeClass_add_three, wedgeClass_succ] at hk
  rw [← neg_inj, hk]
  abel

variable (G) in
/-- The subgroup of `K(𝔄_G(1))` generated by the class of `G⁺ ∧ S²`. -/
def wedgeSubgroup : AddSubgroup (ConeGroup (IsFreeFiniteTypeGComplex (G := G))) :=
  AddSubgroup.zmultiples (wedgeClass G 1 0)

/-- The classes `w(r, n)` are multiples of `w(1, 0)`. -/
theorem wedgeClass_mem (r n : ℕ) : wedgeClass G r n ∈ wedgeSubgroup G := by
  induction n with
  | zero =>
    induction r with
    | zero =>
      have h := wedgeClass_add (G := G) 0 0 0
      rw [left_eq_add.1 h]
      exact zero_mem _
    | succ r ih =>
      rw [wedgeClass_add]
      exact add_mem ih (AddSubgroup.mem_zmultiples _)
  | succ n ih =>
    rw [wedgeClass_succ]
    exact neg_mem ih

/-- **Stably free homology in one degree**: if the reduced homology of `X` is concentrated in degree
`n` and `H̃_n(X) × ℤ[G]^a ≅ ℤ[G]^b`, then `k(X)` is a multiple of the class of `G⁺ ∧ S²`. -/
theorem freeClass_mem_of_stablyFree [ContinuousSMul G X] (hX : IsFreeFiniteTypeGComplex X)
    {n a b : ℕ} (h : ∀ q ≠ n, Subsingleton (reducedHomology X q))
    (e : (reducedHomology X n × (Fin a → ℤ[G])) ≃ₗ[ℤ[G]] (Fin b → ℤ[G])) :
    freeClass hX ∈ wedgeSubgroup G := by
  have hX₃ := hX.susp.susp.susp
  have hz (q : ℕ) (hq : q ≠ n + 2 + 1) :
      Subsingleton (reducedHomology (coneSusp.obj (coneSusp.obj (coneSusp.obj X))) q) := by
    refine subsingleton_reducedHomology_susp_susp hX.susp fun p hp ↦ ?_
    rcases p with _ | p
    · exact subsingleton_reducedHomology_susp_zero hX.1.isGComplex
    · obtain ⟨e⟩ := nonempty_reducedHomology_susp hX.1.isGComplex p
      have := h p (by lia)
      exact e.injective.subsingleton
  obtain ⟨e₁⟩ := nonempty_reducedHomology_susp hX.1.isGComplex n
  obtain ⟨e₂⟩ := nonempty_reducedHomology_susp_susp hX.susp (n + 1)
  have w := freeWedgeBasis G (Fin a) n
  have := Module.Projective.of_basis w
  obtain ⟨C, hC, _, hk, hz', ⟨e₃⟩⟩ := exists_freeClass_extension
    (isFreeFiniteTypeGComplex_freeWedge (G := G) a n) hX₃ (n := n + 2)
    (fun _ hq ↦ subsingleton_reducedHomology_freeWedge hq) hz
  let e₄ := e₃ ≪≫ₗ LinearEquiv.prodCongr (e₂ ≪≫ₗ e₁) w.equivFun ≪≫ₗ e
  rw [freeClass_eq_wedgeClass hC hz' (.ofEquivFun e₄), freeClass_susp hX.susp.susp,
    freeClass_susp_susp hX] at hk
  have h₁ := wedgeClass_mem (G := G) b (n + 2 + 1)
  have h₂ := wedgeClass_mem (G := G) a n
  have h₃ : freeClass hX = -(wedgeClass G b (n + 2 + 1) + wedgeClass G a n) := by
    rw [hk]
    change _ = -(-freeClass hX - wedgeClass G a n + wedgeClass G a n)
    abel
  rw [h₃]
  exact neg_mem (add_mem h₁ h₂)

end TopComb
