module

public import TopComb.PolyhedralProducts.CardCohomology
public import TopComb.PolyhedralProducts.PosetHomology

/-!
# The homology of the face poset of the Alexander dual

Let `D` be a complex on a finite set of vertices, and let `P` be a partially ordered set isomorphic
to the poset of the faces of `D`, with either order. The nerve of `P` is the barycentric subdivision
of `D`. This file compares the reduced homology of the nerve with the reduced simplicial homology of
`D` as modules over a principal ideal domain `R`. If `D` is the Alexander dual of a complex `K` on
`n` vertices, then it follows that `H̃_{m - 1}(nerve P; R) ≅ H̃^{j - 1}(K; R)` for `m + j + 1 = n`,
also in the extreme degrees.

## Main statements

* `TopComb.PolyhedralProducts.nonempty_singularHomology_zero_poly_equiv`:
  `H₀(|D|; R) ≅ H̃₀(D; R) ⊕ R` for a complex with a vertex, over every commutative ring.
* `nonempty_augCellHomology_equiv_redHom`: the reduced homology of the nerve of the face poset.
* `nonempty_augCellHomology_dual_equiv`: the comparison with the cohomology of the Alexander dual.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.SetChain TopComb.FaceRing TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike (Face)
open scoped Simplicial

namespace TopComb.PolyhedralProducts

/-! ### Degree zero -/

section Zero

variable (R : Type) [CommRing R] {α : Type} [LinearOrder α]

/-- The boundary of a chain on the vertices is a multiple of the empty face. -/
theorem bd_eq_single_empty {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {z : Finset α →₀ R} (hz : SetChain.supp R S 1 z) : bd R z = Finsupp.single ∅ (bd R z ∅) := by
  refine Finsupp.ext fun s => ?_
  by_cases hs : s = ∅
  · rw [hs, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hs]
    by_contra h
    exact hs (Finset.card_eq_zero.mp ((supp_iff R).mp (supp_bd R hS (n := 0) hz) s h).2)

theorem bd_single_singleton (v : α) (r : R) :
    bd R (Finsupp.single {v} r) = Finsupp.single ∅ r := by
  simp [bd_single, bdFace, sgn, pos, Finset.filter_singleton]

/-- **The homology in degree zero.** For a complex with a vertex, the singular homology of the
realization in degree zero is the sum of the reduced simplicial homology and the coefficients. -/
theorem nonempty_singularHomology_zero_realization_equiv (K : AbstractSimplicialComplex α)
    (v : α) : Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of K.Realization) ≃ₗ[R] RedHom R (cxFaces K) 0 × R) := by
  have hd := cxFaces_down K
  have hv : ({v} : Finset α) ∈ faces (cxFaces K) 1 := ⟨.inr (K.singleton_mem _), by simp⟩
  let C := TauCeti.orderedSimplicialChainComplex K R
  let e₁ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of K.Realization) ≃ₗ[R] (orderedEnd R K).homology :=
    ((TauCeti.orderedSimplicialHomologyIsoSingularHomology K R 0).symm ≪≫
      ShortComplex.homologyMapIso ((C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫
        orderedEndIso R K)).toLinearEquiv
  let ε : (Finset α →₀ R) →ₗ[R] R := Finsupp.lapply ∅ ∘ₗ bd R
  let p : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) :=
    LinearMap.id - Finsupp.lsingle {v} ∘ₗ ε
  have hp : ∀ z, p z = z - Finsupp.single {v} (bd R z ∅) := fun z => rfl
  have hsupp : ∀ c, SetChain.supp R (cxFaces K) 1 (toSet K R 0 c) := fun c =>
    (range_toSet (K := K) R 0).le ⟨c, rfl⟩
  have hpc : ∀ c, p (toSet K R 0 c) ∈ cycles R (cxFaces K) 0 := fun c => by
    refine ⟨Submodule.sub_mem _ (hsupp c) (Finsupp.single_mem_supported R _ hv), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hp, map_sub, bd_single_singleton,
      ← bd_eq_single_empty R hd (hsupp c), sub_self]
  let Ψ : (AbstractSimplicialComplex.RealizationCell K 0 →₀ R) →ₗ[R]
      RedHom R (cxFaces K) 0 × R :=
    ((homClass R (cxFaces K) 0) ∘ₗ (p ∘ₗ toSet K R 0).codRestrict _ hpc).prod (ε ∘ₗ toSet K R 0)
  have hΨ : ∀ c, Ψ c = (homClass R (cxFaces K) 0 ⟨p (toSet K R 0 c), hpc c⟩,
      bd R (toSet K R 0 c) ∅) := fun _ => rfl
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨x, r⟩
    obtain ⟨z, rfl⟩ := homClass_surjective 0 x
    obtain ⟨c, hc⟩ : z.1 + Finsupp.single {v} r ∈ LinearMap.range (toSet K R 0) := by
      rw [range_toSet]
      exact Submodule.add_mem _ z.2.1 (Finsupp.single_mem_supported R _ hv)
    have h₁ : bd R (toSet K R 0 c) ∅ = r := by
      rw [hc, map_add, show bd R z.1 = 0 from z.2.2, zero_add, bd_single_singleton,
        Finsupp.single_eq_same]
    refine ⟨c, ?_⟩
    rw [hΨ]
    refine Prod.ext (congrArg (homClass R (cxFaces K) 0) (Subtype.ext ?_)) h₁
    change p (toSet K R 0 c) = z.1
    rw [hp, h₁, hc, add_sub_cancel_right]
  have hker : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) =
      LinearMap.ker Ψ := by
    have hr : ∀ y, SetChain.supp R (cxFaces K) 2 y → ∃ x, toSet K R 1 x = y := fun y hy =>
      (range_toSet (K := K) R 1).ge hy
    ext c
    rw [LinearMap.mem_ker, hΨ, Prod.mk_eq_zero, homClass_eq_zero_iff]
    constructor
    · rintro ⟨x, rfl⟩
      have h₁ : bd R (toSet K R 0 (TauCeti.OrderedSimplicialChain.boundary R 0 x)) ∅ = 0 := by
        rw [toSet_boundary, bd_bd, Finsupp.zero_apply]
      refine ⟨⟨toSet K R 1 x, (range_toSet (K := K) R 1).le ⟨x, rfl⟩, ?_⟩, h₁⟩
      change _ = p (toSet K R 0 (TauCeti.OrderedSimplicialChain.boundary R 0 x))
      rw [hp, h₁, Finsupp.single_zero, sub_zero, toSet_boundary]
    · rintro ⟨⟨y, hy, hyc⟩, h₁⟩
      obtain ⟨x, rfl⟩ := hr y hy
      refine ⟨x, toSet_injective R 0 ?_⟩
      change _ = p (toSet K R 0 c) at hyc
      rw [hp, h₁, Finsupp.single_zero, sub_zero] at hyc
      rw [toSet_boundary]
      exact hyc
  -- the homology of a complex whose second map is zero
  let S := orderedEnd R K
  have hg : ∀ x, S.g.hom x = 0 := fun _ => rfl
  let e₂ : LinearMap.ker S.g.hom ≃ₗ[R] S.X₂ :=
    LinearEquiv.ofBijective (Submodule.subtype _)
      ⟨Subtype.val_injective, fun x => ⟨⟨x, hg x⟩, rfl⟩⟩
  let e₃ : (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[R]
      (S.X₂ ⧸ LinearMap.range S.f.hom) :=
    Submodule.Quotient.equiv _ _ e₂ (by
      rw [← LinearMap.range_comp]
      rfl)
  let e₄ : (S.X₂ ⧸ LinearMap.range S.f.hom) ≃ₗ[R] RedHom R (cxFaces K) 0 × R :=
    (Submodule.quotEquivOfEq _ _ hker).trans (Ψ.quotKerEquivOfSurjective hsurj)
  exact ⟨e₁.trans (S.moduleCatHomologyIso.toLinearEquiv.trans (e₃.trans e₄))⟩

/-- **The homology in degree zero** of the polyhedron of a complex with a vertex is the sum of the
reduced simplicial homology and the coefficients. -/
theorem nonempty_singularHomology_zero_poly_equiv (D : PreAbstractSimplicialComplex α)
    (h : ∃ v, {v} ∈ D) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of (Nerve.Poly D)) ≃ₗ[R] RedHom R (augFaces D) 0 × R) := by
  classical
  obtain ⟨v, hv⟩ := h
  obtain ⟨e⟩ := nonempty_singularHomology_zero_realization_equiv R (PreCx.toCx D) ⟨v, hv⟩
  obtain ⟨f⟩ := GraphComplexes.nonempty_redHom_equiv_of_image R (S := cxFaces (PreCx.toCx D))
    (T := augFaces D) (f := Subtype.val) Subtype.val_injective (mem_augFaces_iff_exists_toCx D) 0
  exact ⟨((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
    (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo (PreCx.polyHomeomorph ⊤
      (PreAbstractSimplicialComplex.le_top D)))).toLinearEquiv.symm.trans e).trans
        (f.prodCongr (LinearEquiv.refl R R))⟩

end Zero

/-! ### The nerve of the face poset -/

section Nerve

variable (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **Cancellation.** Over a principal ideal domain, let `A × R` be free and finitely generated. If
`A × R` and `B × R` are isomorphic, then `A` and `B` are isomorphic. -/
theorem nonempty_equiv_of_prod_equiv {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [Module.Free R (A × R)] [Module.Finite R (A × R)] (e : (A × R) ≃ₗ[R] B × R) :
    Nonempty (A ≃ₗ[R] B) := by
  have : Module.Free R (B × R) := .of_equiv e
  have : Module.Finite R (B × R) := .equiv e
  have hA : Module.Finite R A := .of_surjective (LinearMap.fst R A R) LinearMap.fst_surjective
  have hB : Module.Finite R B := .of_surjective (LinearMap.fst R B R) LinearMap.fst_surjective
  have : Module.Projective R A := .of_split (LinearMap.inl R A R) (LinearMap.fst R A R)
    (LinearMap.fst_comp_inl R A R)
  have : Module.Projective R B := .of_split (LinearMap.inl R B R) (LinearMap.fst R B R)
    (LinearMap.fst_comp_inl R B R)
  have : Module.Free R A := inferInstance
  have : Module.Free R B := inferInstance
  have h := e.finrank_eq
  rw [finrank_prod, finrank_prod] at h
  exact ⟨LinearEquiv.ofFinrankEq _ _ (Nat.add_right_cancel h)⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- The reduced simplicial homology vanishes in the degrees without faces. -/
theorem subsingleton_redHom_of_faces_eq_empty {α : Type} [LinearOrder α] {S : Set (Finset α)}
    {d : ℕ} (h : faces S (d + 1) = ∅) : Subsingleton (RedHom R S d) :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨z, rfl⟩ := homClass_surjective d x
    have hz : z = 0 := Subtype.ext (Finsupp.ext fun s => by
      by_contra hs
      exact (h ▸ (supp_iff R).mp z.2.1 s hs : s ∈ (∅ : Set (Finset α))))
    rw [hz, map_zero]

variable {P : Type} [PartialOrder P] [Finite P] {α : Type} [LinearOrder α]
  {D : PreAbstractSimplicialComplex α}

/-- Let `P` be a finite partially ordered set in bijection with the faces of `D`, such that the
realization of the nerve of `P` is homeomorphic to the polyhedron of `D`. Then the reduced homology
of the nerve of `P` is the reduced simplicial homology of `D`. -/
theorem nonempty_augCellHomology_equiv_redHom (φ : SSet.toTop.obj (nerve P) ≃ₜ Nerve.Poly D)
    (e : P ≃ Face D) (d : ℕ) :
    Nonempty (augCellHomology R R (nerve P) d ≃ₗ[R] RedHom R (augFaces D) d) := by
  have : (nerve P).Finite := finite_nerve_of_isAcyclicCat P
  let ψ (n : ℕ) := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj
    (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo
      (X := SSet.toTop.obj (nerve P)) (Y := TopCat.of (Nerve.Poly D)) φ)).toLinearEquiv
  by_cases h : ∃ v, {v} ∈ D
  · obtain ⟨v, hv⟩ := h
    have : Nonempty ((nerve P) _⦋0⦌) := ⟨ComposableArrows.mk₀ (e.symm ⟨{v}, hv⟩)⟩
    match d with
    | 0 =>
      obtain ⟨f⟩ := nonempty_augCellHomology_zero_equiv R R (nerve P)
      obtain ⟨g⟩ := nonempty_singularHomology_zero_poly_equiv R D ⟨v, hv⟩
      have hf : Module.Finite R (augCellHomology R R (nerve P) 0) := finite_augCellHomology R _ 0
      have hfree : Module.Free R (augCellHomology R R (nerve P) 0 × R) := .of_equiv f
      exact nonempty_equiv_of_prod_equiv R (f.symm.trans ((ψ 0).trans g))
    | d + 1 =>
      obtain ⟨f⟩ := nonempty_augCellHomology_succ_equiv R R (nerve P) d
      obtain ⟨g⟩ := GraphComplexes.nonempty_redHom_equiv_singularHomology R D d
      exact ⟨(augCellHomologyCongr R R (nerve P) (by push_cast; rfl)).trans
        (f.trans ((ψ (d + 1)).trans g.symm))⟩
  · have hD : ∀ s, s ∉ D := fun s hs => by
      obtain ⟨v, hv⟩ := (D.isRelLowerSet_faces hs).1
      exact h ⟨v, (D.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)⟩
    have : IsEmpty ((nerve P) _⦋0⦌) := ⟨fun x => hD _ (e (x.obj 0)).2⟩
    have h₁ : Subsingleton (augCellHomology R R (nerve P) d) :=
      subsingleton_augCellHomology_of_isEmpty R R (nerve P) (by lia)
    have h₂ : Subsingleton (RedHom R (augFaces D) d) := by
      refine subsingleton_redHom_of_faces_eq_empty R (Set.eq_empty_of_forall_notMem ?_)
      rintro s ⟨rfl | hs, hc⟩
      · simp at hc
      · exact hD s hs
    exact ⟨LinearEquiv.ofBijective 0 ⟨Function.injective_of_subsingleton _,
      Function.surjective_to_subsingleton _⟩⟩

variable [Fintype α] [Nonempty α] {K : PreAbstractSimplicialComplex α}

/-- **The homology of the face poset of the Alexander dual.** Let `K` be a complex on `n` vertices
that is not the simplex, and let `P` be isomorphic to the poset of the faces of the Alexander dual,
with the reversed order. Then the reduced homology of the nerve of `P` in degree `m - 1` is the
reduced cohomology of `K` in degree `j - 1` for `m + j + 1 = n`. -/
theorem nonempty_augCellHomology_dual_equiv (hK : Finset.univ ∉ K)
    (e : P ≃o (Face K.alexanderDual)ᵒᵈ) {m j : ℕ} (hmj : m + j + 1 = Fintype.card α) :
    Nonempty (augCellHomology R R (nerve P) ((m : ℤ) - 1) ≃ₗ[R]
      CohomologyOfCard R (augFaces K) j) := by
  have : Fintype K.alexanderDual := Fintype.ofFinite _
  have hS : dualFaces (augFaces K.alexanderDual) = augFaces K := by
    rw [← dualFaces_augFaces hK]
    ext t
    rw [dualFaces, Set.mem_ofPred_eq, dualFaces, Set.mem_ofPred_eq, compl_compl, not_not]
  have hK' : Finset.univ ∉ augFaces K := by
    rintro (h | h)
    · exact Finset.univ_nonempty.ne_empty h
    · exact hK h
  have hD : Finset.univ ∉ augFaces K.alexanderDual := by
    rw [mem_alexanderDual_iff_compl hK, not_not, Finset.compl_univ]
    exact .inl rfl
  have hv : ∀ v : α, {v} ∈ K.alexanderDual ↔ Finset.univ.erase v ∉ augFaces K := fun v => by
    rw [← mem_augFaces_of_nonempty (Finset.singleton_nonempty v), mem_alexanderDual_iff_compl hK]
    have : ({v} : Finset α)ᶜ = Finset.univ.erase v := by ext; simp
    rw [this]
  let φ : SSet.toTop.obj (nerve P) ≃ₜ Nerve.Poly K.alexanderDual :=
    (posetNerveRealizationHomeomorph P).trans ((Nerve.orderComplexHomeomorphOfOrderIso e).trans
      ((Nerve.orderComplexDualHomeomorph (Face K.alexanderDual)).symm.trans
        (Nerve.orderComplexFaceHomeomorph K.alexanderDual)))
  let e' : P ≃ Face K.alexanderDual := e.toEquiv.trans OrderDual.ofDual
  cases m with
  | zero =>
    by_cases h : ∃ v, {v} ∈ K.alexanderDual
    · obtain ⟨v, h⟩ := h
      have : Nonempty ((nerve P) _⦋0⦌) := ⟨ComposableArrows.mk₀ (e'.symm ⟨{v}, h⟩)⟩
      have h₁ : Subsingleton (augCellHomology R R (nerve P) (((0 : ℕ) : ℤ) - 1)) :=
        subsingleton_augCellHomology_neg_one R R (nerve P)
      have h₂ : Subsingleton (CohomologyOfCard R (augFaces K) j) :=
        subsingleton_cohomologyOfCard_top (by omega) ((hv v).mp h)
      exact ⟨LinearEquiv.ofBijective 0 ⟨Function.injective_of_subsingleton _,
        Function.surjective_to_subsingleton _⟩⟩
    · have : IsEmpty ((nerve P) _⦋0⦌) := ⟨fun x => by
        have hs := (e' (x.obj 0)).2
        obtain ⟨v, hv⟩ := (K.alexanderDual.isRelLowerSet_faces hs).1
        exact h ⟨v, (K.alexanderDual.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)⟩⟩
      obtain ⟨f⟩ := nonempty_augCellHomology_neg_one_equiv R R (nerve P)
      obtain ⟨g⟩ := nonempty_cohomologyOfCard_top_equiv (R := R) (j := j) (by omega) hK'
        fun v => by_contra fun h' => h ⟨v, (hv v).mpr h'⟩
      exact ⟨f.trans g.symm⟩
  | succ i =>
    obtain ⟨f⟩ := nonempty_augCellHomology_equiv_redHom R φ e' i
    have g₀ : augCellHomology R R (nerve P) (((i + 1 : ℕ) : ℤ) - 1) ≃ₗ[R]
        augCellHomology R R (nerve P) i := augCellHomologyCongr R R (nerve P) (by push_cast; ring)
    suffices h : Nonempty (RedHom R (augFaces K.alexanderDual) i ≃ₗ[R]
        CohomologyOfCard R (augFaces K) j) from ⟨(g₀.trans f).trans h.some⟩
    rw [← hS]
    cases j with
    | zero => exact ⟨(cohomologyOfCardZeroEquiv (by omega) hD).symm⟩
    | succ d =>
      have g : RedCohom R (dualFaces (augFaces K.alexanderDual)) d ≃ₗ[R]
        RedHom R (augFaces K.alexanderDual) i := alexanderDualityEquiv augFaces_down (by omega)
      exact ⟨g.symm.trans (cohomologyOfCardSuccEquiv d).symm⟩

end Nerve

end TopComb.PolyhedralProducts
