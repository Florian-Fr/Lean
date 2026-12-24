module

public import TopComb.AdditiveInvariant.ProjectiveClasses.ProjectiveRealization

/-!
# Homology modules of mapping cones and of complexes with homology in the top degree

Let `G` be a group and `f : X → Y` a map of pointed `G`-spaces.

* `PointedGSpace.exists_cone_triangle`: the distinguished triangle `S(Y) → S(C(f)) → S(X)[1]` of the
  reduced singular chains in the derived category of `ℤ[G]`-modules.
* `PointedGSpace.exists_reducedHomology_cone_exact`: the resulting exact sequence of
  `ℤ[G]`-modules `H̃_{q+1}(Y) → H̃_{q+1}(C(f)) → H̃_q(X)`.
* `PointedGSpace.nonempty_reducedHomology_susp`: `H̃_{q+1}(ΣX) ≅ H̃_q(X)` as `ℤ[G]`-modules.
* `PointedGSpace.projective_reducedHomology`: if `X` is a free pointed `G`-complex of dimension at
  most `n` and `H̃_q(X) = 0` for `q < n`, then `H̃_n(X)` is a projective `ℤ[G]`-module; the groups
  in the degrees above `n` vanish (`PointedGSpace.subsingleton_reducedHomology_of_dim`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory MonoidAlgebra TauCeti
  TauCeti.DerivedDeRham Function Topology Set TopComb.PointedGSpace TopComb.GTopPair
  TopComb.GHomologyTheory

universe w u

namespace TopComb

/-! ### Cycles in bounded exact complexes of projective modules -/

/-- In a complex of projective modules which is bounded above and exact in the degrees above `a`,
the cycles in the degrees `≥ a` are projective. -/
theorem projective_cycles_of_exactAt {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℤ)
    {a b : ℤ} [K.IsStrictlyLE b] (hP : ∀ i, Module.Projective R (K.X i))
    (h : ∀ i, a < i → K.ExactAt i) (n : ℕ) (i : ℤ) (hi : a ≤ i) (hn : b < i + n) :
    Module.Projective R (K.cycles i) := by
  induction n generalizing i with
  | zero =>
    have hz : IsZero (K.cycles i) :=
      (K.isZero_of_isStrictlyLE b i (by simpa using hn)).of_mono (K.iCycles i)
    have := ModuleCat.subsingleton_of_isZero hz
    have := Module.Free.of_subsingleton R (K.cycles i)
    exact Module.Projective.of_free
  | succ n ih =>
    have h₁ : Module.Projective R (K.cycles (i + 1)) :=
      ih (i + 1) (by lia) (by push_cast at hn; lia)
    have hq : IsZero (K.homology (i + 1)) := (h (i + 1) (by lia)).isZero_homology
    have : Epi (K.toCycles i (i + 1)) := Preadditive.epi_of_isZero_cokernel' _
      (K.homologyIsCokernel i (i + 1) (by simp)) hq
    have : Projective (K.cycles (i + 1)) := inferInstance
    let t : K.cycles (i + 1) ⟶ K.X i := Projective.factorThru (𝟙 _) (K.toCycles i (i + 1))
    have ht : t ≫ K.toCycles i (i + 1) = 𝟙 _ := Projective.factorThru_comp _ _
    have ht' : t ≫ K.d i (i + 1) = K.iCycles (i + 1) := by
      rw [← K.toCycles_i, ← Category.assoc, ht, Category.id_comp]
    let r : K.X i ⟶ K.cycles i := K.liftCycles (𝟙 _ - K.toCycles i (i + 1) ≫ t) (i + 1) (by simp)
      (by rw [Preadditive.sub_comp, Category.assoc, ht', Category.id_comp, K.toCycles_i, sub_self])
    have h0 : K.iCycles i ≫ K.toCycles i (i + 1) = 0 := by
      rw [← cancel_mono (K.iCycles (i + 1)), Category.assoc, K.toCycles_i, K.iCycles_d, zero_comp]
    have hr : K.iCycles i ≫ r = 𝟙 _ := by
      rw [← cancel_mono (K.iCycles i), Category.assoc, K.liftCycles_i, Preadditive.comp_sub,
        reassoc_of% h0]
      simp
    exact Module.Projective.of_split (K.iCycles i).hom r.hom (by
      rw [← ModuleCat.hom_comp, hr, ModuleCat.hom_id])

/-- In a bounded complex of projective modules with homology only in the lowest degree, this
homology module is projective. -/
theorem projective_homology_of_exactAt {R : Type u} [Ring R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) {a b : ℤ} [K.IsStrictlyLE b] [K.IsStrictlyGE a]
    (hP : ∀ i, Module.Projective R (K.X i)) (h : ∀ i, a < i → K.ExactAt i) :
    Module.Projective R (K.homology a) := by
  have hc := projective_cycles_of_exactAt (b := b) K hP h (b - a + 1).toNat a le_rfl (by lia)
  have : IsIso (K.homologyπ a) := K.isIso_homologyπ (a - 1) a (by simp)
    ((K.isZero_of_isStrictlyGE a (a - 1)).eq_of_src _ _)
  exact Module.Projective.of_equiv (asIso (K.homologyπ a)).toLinearEquiv

namespace PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### The triangle of a mapping cone -/

section Cone

variable {X Y : PointedGSpace.{0} G} [ContinuousSMul G X] [ContinuousSMul G Y]
  [LocallyCompactSpace G]

/-- **The triangle of a mapping cone**: `S(Y) → S(C(f)) → S(X)[1]` in the derived category of
`ℤ[G]`-modules, for the reduced singular chains. -/
theorem exists_cone_triangle [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[G])] (f : X ⟶ Y)
    [ContinuousSMul G (cone f)]
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X))) :
    ∃ T ∈ distTriang (DerivedCategory (ModuleCat.{0} ℤ[G])), Nonempty (T.obj₁ ≅ chains Y) ∧
      Nonempty (T.obj₂ ≅ chains (cone f)) ∧ Nonempty (T.obj₃ ≅ (chains X)⟦(1 : ℤ)⟧) := by
  have : ContinuousSMul G (cone (𝟙 X)) := continuousSMul_cone _
  have hpc := isClosed_pt_of_isGCofibration hcof
  have hz : IsZero (chains (cone (𝟙 X))) := by
    obtain ⟨e⟩ := nonempty_chains_iso (homotopyEquivalent_cone_id X)
    exact isZero_chains_point.of_iso e.symm
  obtain ⟨eX⟩ := nonempty_chains_iso_coneBase hpc (𝟙 X)
  obtain ⟨eY⟩ := nonempty_chains_iso_coneBase hpc f
  obtain ⟨T₁, hT₁, a₁, ⟨a₂⟩, a₃⟩ := exists_triangle _ _ (ptSub_le_coneBase (𝟙 X))
  obtain ⟨T, hT, b₁, ⟨b₂⟩, b₃⟩ := exists_triangle _ _ (ptSub_le_coneBase f)
  obtain ⟨e⟩ := GTopPair.nonempty_chains_iso (conePairMap f) (bijective_map_conePairMap f hcof)
  have hi : IsIso T₁.mor₃ := (T₁.isZero₂_iff_isIso₃ hT₁).1 (hz.of_iso a₂)
  exact ⟨T, hT, ⟨eqToIso b₁ ≪≫ eY.symm⟩, ⟨b₂⟩, ⟨eqToIso b₃ ≪≫ e.symm ≪≫ eqToIso a₃.symm ≪≫
    asIso T₁.mor₃ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso (eqToIso a₁ ≪≫ eX.symm)⟩⟩

/-- **The exact sequence of `ℤ[G]`-modules of a mapping cone**:
`H̃_{q+1}(Y) → H̃_{q+1}(C(f)) → H̃_q(X)` is exact; the first map is injective if `H̃_{q+1}(X) = 0`,
and the second map is surjective if `H̃_q(Y) = 0`. -/
theorem exists_reducedHomology_cone_exact (f : X ⟶ Y) [ContinuousSMul G (cone f)]
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X))) (q : ℕ) :
    ∃ (a : reducedHomology Y (q + 1) →ₗ[ℤ[G]] reducedHomology (cone f) (q + 1))
      (b : reducedHomology (cone f) (q + 1) →ₗ[ℤ[G]] reducedHomology X q),
      Exact a b ∧ (Subsingleton (reducedHomology X (q + 1)) → Injective a) ∧
        (Subsingleton (reducedHomology Y q) → Surjective b) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_cone_triangle f hcof
  let F := DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ[G]) 0
  let i : ℤ := -((q + 1 : ℕ) : ℤ)
  let c₁ (p : ℕ) : (F.shift (-(p : ℤ))).obj T.obj₁ ≅ reducedHomology Y p :=
    (F.shift _).mapIso e₁ ≪≫ homologyChainsIso Y p
  let c₂ : (F.shift i).obj T.obj₂ ≅ reducedHomology (cone f) (q + 1) :=
    (F.shift _).mapIso e₂ ≪≫ homologyChainsIso (cone f) (q + 1)
  let c₃ (p : ℕ) (j : ℤ) (hj : 1 + j = -(p : ℤ)) : (F.shift j).obj T.obj₃ ≅ reducedHomology X p :=
    (F.shift _).mapIso e₃ ≪≫ (F.shiftIso 1 j (-(p : ℤ)) hj).app _ ≪≫ homologyChainsIso X p
  have hi : 1 + i = -(q : ℤ) := by simp [i]
  have h₁ := F.homologySequence_exact₁ T hT (i - 1) i (by lia)
  have h₂ := F.homologySequence_exact₂ T hT i
  have h₃ := F.homologySequence_exact₃ T hT i (-(q : ℤ)) (by lia)
  let k := c₃ q i hi
  let a := (c₁ (q + 1)).inv ≫ (F.shift i).map T.mor₁ ≫ c₂.hom
  let b := c₂.inv ≫ (F.shift i).map T.mor₂ ≫ k.hom
  refine ⟨a.hom, b.hom, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hab : a ≫ b = 0 := by
      simp only [a, b, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc ((F.shift i).map T.mor₁), F.homologySequence_comp T hT i, zero_comp,
        comp_zero]
    refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ShortComplex.mk a b hab)).1 ?_
    exact ShortComplex.exact_of_iso (ShortComplex.isoMk (c₁ (q + 1)) c₂ k
      ((c₁ (q + 1)).hom_inv_id_assoc _) (c₂.hom_inv_id_assoc _)) h₂
  · have hz : IsZero ((F.shift (i - 1)).obj T.obj₃) :=
      (ModuleCat.isZero_of_subsingleton _).of_iso (c₃ (q + 1) (i - 1) (by simp [i]))
    have hm : Mono ((F.shift i).map T.mor₁) := h₁.mono_g (hz.eq_of_src _ _)
    have : Mono a := mono_comp' inferInstance (mono_comp' hm inferInstance)
    exact (ModuleCat.mono_iff_injective a).1 this
  · have hz : IsZero ((F.shift (-(q : ℤ))).obj T.obj₁) :=
      (ModuleCat.isZero_of_subsingleton _).of_iso (c₁ q)
    have hm : Epi ((F.shift i).map T.mor₂) := h₃.epi_f (hz.eq_of_tgt _ _)
    have : Epi b := epi_comp' inferInstance (epi_comp' hm inferInstance)
    exact (ModuleCat.epi_iff_surjective b).1 this

end Cone

/-! ### Suspensions -/

section Susp

variable {X : PointedGSpace.{0} G} [ContinuousSMul G X]

instance (q : ℕ) : Subsingleton (reducedHomology (point.{0} G) q) :=
  have : Subsingleton (((integralFixedPointHomology (⊥ : Subgroup G)).h q).obj
      (⟨point.{0} G, ptSub (point.{0} G)⟩ : GTopPair G)) :=
    (integralFixedPointHomology ⊥).subsingleton_of_sub_eq_top _
      (fun x ↦ Subsingleton.elim (α := point.{0} G) x _) q
  (theoryEquiv (⟨point.{0} G, ptSub (point.{0} G)⟩ : GTopPair G) q).injective.subsingleton

variable [LocallyCompactSpace G]

instance continuousSMul_coneSusp : ContinuousSMul G (coneSusp.obj X) := continuousSMul_cone _

omit [LocallyCompactSpace G] in
/-- The ends of the cylinder over a pointed `G`-complex are a `G`-cofibration. -/
theorem isGCofibration_ends (h : isGComplex G X) :
    IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)) :=
  have : ContinuousSMul G (ConeCylinder X) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  (coneCylinderComplex h.some).isGCofibration

/-- **The homology of the suspension**: `H̃_{q+1}(ΣX) ≅ H̃_q(X)` as modules over the group ring. -/
theorem nonempty_reducedHomology_susp (h : isGComplex G X) (q : ℕ) :
    Nonempty (reducedHomology (coneSusp.obj X) (q + 1) ≃ₗ[ℤ[G]] reducedHomology X q) := by
  have : ContinuousSMul G (cone (constHom X (point G))) := continuousSMul_cone _
  obtain ⟨a, b, hab, -, hb⟩ := exists_reducedHomology_cone_exact
    (constHom X (point G)) (isGCofibration_ends h) q
  refine ⟨LinearEquiv.ofBijective b ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    hb inferInstance⟩⟩
  obtain ⟨y, rfl⟩ := (hab x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

theorem subsingleton_reducedHomology_susp_zero (h : isGComplex G X) :
    Subsingleton (reducedHomology (coneSusp.obj X) 0) :=
  have : ContinuousSMul G (cone (constHom X (point G))) := continuousSMul_cone _
  (surjective_reducedHomologyMap_coneIncl_zero (constHom X (point G))
    (isGCofibration_ends h)).subsingleton

end Susp

/-! ### Free complexes with homology in the top degree -/

section Top

variable [DiscreteTopology G] {X : PointedGSpace.{0} G} [ContinuousSMul G X]

/-- The reduced singular chains of a free pointed `G`-complex of dimension at most `N` are
quasi-isomorphic to a complex of projective modules in the degrees from `0` to `N`. -/
theorem exists_projective_complex [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[G])]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) {N : ℕ} (hN : K.skeletonLT (N + 1) = univ)
    (hfree : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥) :
    ∃ C : CochainComplex (ModuleCat.{0} ℤ[G]) ℤ, C.IsStrictlyGE (-(N : ℤ)) ∧ C.IsStrictlyLE 0 ∧
      (∀ i, Module.Projective ℤ[G] (C.X i)) ∧ Nonempty (Q.obj C ≅ chains X) := by
  have : T2Space X := t2Space_of_complex K
  let := K.toRelCWComplex
  have hf : ∀ x ∈ (univ : Set X), x ∉ ({X.pt} : Set X) → MulAction.stabilizer G x = ⊥ :=
    fun x _ hx ↦ hfree x hx
  have h0 : ((RelCWComplex.skeletonLT (univ : Set X) 0 : _) : Set X) = {X.pt} := by
    rw [← Nat.cast_zero, K.coe_skeletonLT_toRelCWComplex, K.skeletonLT_zero]
  let ψ : TauCeti.complexBasePair (univ : Set X) ≅
      GTopPair.spacePair (⟨X, ptSub X⟩ : GTopPair G) :=
    { hom := TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.1, h0.subset x.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl
      inv := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk _⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.1, h0.superset x.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  have hψ (g : G) : K.pairAction.toHom g ≫ ψ.hom =
      ψ.hom ≫ (GTopPair.spaceAction (⟨X, ptSub X⟩ : GTopPair G)).toHom g := by
    refine TopPair.hom_ext_of_ofSubset _ _ ?_
    refine (congrArg (· ≫ TopPair.Hom.fst ψ.hom) (complexBasePairMap_fst _ _ _)).trans ?_
    ext x
    rfl
  have e : K.pairAction.derivedChains ≅ chains X := @asIso _ _ _ _ _
    (PairAction.isIso_derivedMap_of_iso ψ hψ)
  have hq : QuasiIso ((groupRingComplex G).map (K.cellularSingularRep hf)) :=
    (quasiIso_groupRingComplex_map_iff _).2 (K.quasiIso_cellularSingularRep hf)
  have e' : Q.obj ((groupRingComplex G).obj (K.cellularChains ℤ)) ≅ K.pairAction.derivedChains :=
    @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).2 hq)
  refine ⟨_, ?_, ?_, projective_groupRingComplex_X (K.cellularChains ℤ) fun n ↦
    Projective.of_iso (K.cellularChainsIsoFree ℤ n (K.isotropy_eq_bot_of_free hf n)) inferInstance,
    ⟨e' ≪≫ e⟩⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    refine isZero_groupRingComplex_X _ i fun n hn ↦ ?_
    have := K.isEmpty_cell_of_skeletonLT_eq hN (n := n) (by lia)
    exact K.isZero_cellularChains_X_of_isEmpty ℤ n
  · rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ isZero_groupRingComplex_X _ i fun n hn ↦ by lia

/-- The reduced homology of a free pointed `G`-complex vanishes in the degrees above its
dimension. -/
theorem subsingleton_reducedHomology_of_dim (K : RelGCWComplex G (univ : Set X) {X.pt}) {N : ℕ}
    (hN : K.skeletonLT (N + 1) = univ)
    (hfree : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥) {q : ℕ} (hq : N < q) :
    Subsingleton (reducedHomology X q) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  obtain ⟨C, hGE, -, -, ⟨e⟩⟩ := exists_projective_complex K hN hfree
  have hz : C.ExactAt (-(q : ℤ)) := ShortComplex.exact_of_isZero_X₂ _
    (C.isZero_of_isStrictlyGE (-(N : ℤ)) (-(q : ℤ)) (by lia))
  exact ModuleCat.subsingleton_of_isZero (hz.isZero_homology.of_iso ((homologyChainsIso X q).symm ≪≫
    (DerivedCategory.homologyFunctor _ _).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ (-(q : ℤ))).app C))

/-- **Homology in the top degree is projective**: if `X` is a free pointed `G`-complex of dimension
at most `N` and `H̃_q(X) = 0` for `q < N`, then `H̃_N(X)` is a projective `ℤ[G]`-module. -/
theorem projective_reducedHomology (K : RelGCWComplex G (univ : Set X) {X.pt}) {N : ℕ}
    (hN : K.skeletonLT (N + 1) = univ)
    (hfree : ∀ x : X, x ≠ X.pt → MulAction.stabilizer G x = ⊥)
    (h : ∀ q < N, Subsingleton (reducedHomology X q)) :
    Module.Projective ℤ[G] (reducedHomology X N) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℤ[G])
  obtain ⟨C, hGE, hLE, hP, ⟨e⟩⟩ := exists_projective_complex K hN hfree
  let c (q : ℕ) : C.homology (-(q : ℤ)) ≅ reducedHomology X q :=
    ((DerivedCategory.homologyFunctorFactors _ (-(q : ℤ))).app C).symm ≪≫
      (DerivedCategory.homologyFunctor _ _).mapIso e ≪≫ homologyChainsIso X q
  have hC := projective_homology_of_exactAt (a := -(N : ℤ)) (b := 0) C hP fun i hi ↦ by
    by_cases h0 : i ≤ 0
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = -(q : ℤ) := ⟨(-i).toNat, by lia⟩
      have := h q (by lia)
      exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
        ((ModuleCat.isZero_of_subsingleton _).of_iso (c q))
    · exact ShortComplex.exact_of_isZero_X₂ _ (C.isZero_of_isStrictlyLE 0 i (by lia))
  exact Module.Projective.of_equiv (c N).toLinearEquiv

end Top

end PointedGSpace

end TopComb
