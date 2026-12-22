module

public import TopComb.TransformationGroups.CollaringBoundary
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.StructureBundle
public import TopComb.TransformationGroups.OrbitTypeSets
public import TopComb.Manifold.WithBoundary

/-!
# The equivariant collaring theorem

Theorem V.1.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 229: a compact Lie group acting locally smoothly on a manifold `M` with boundary `B`
admits an equivariant collar `B × I → M`. The orbit space `B/G` is locally collared in `M/G`
preserving the orbit structure (`TopComb.Collaring.exists_local_collar_orbitSpace`), hence
collared by the collaring theorem; the covering homotopy theorem II.7.1
(`TopComb.exists_homeomorph_levelZero_prod`) lifts the collar to `M`.

The book's paracompact manifolds are taken metrizable: `M/G` has to be hereditarily paracompact
for II.7.1, and metrizability of `M` passes to `M/G`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function MulAction TopologicalSpace

namespace TopComb

namespace Collaring

/-- **The equivariant collaring theorem** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.1.5, p. 229). Let the compact Lie group `G` act locally smoothly on the
metrizable manifold `M` with boundary `B`. Then there is an equivariant embedding
`h : B × I → M` onto a neighbourhood of `B` with `h(b, 0) = b`, where `G` acts trivially on
`I`. -/
theorem exists_equivariant_collar {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type*} [TopologicalSpace M]
    [MetrizableSpace M] [MulAction G M] [ContinuousSMul G M] {k : ℕ}
    (hM : IsManifoldWithBoundaryOfDim M k)
    (hls : IsLocallySmoothWithBoundary G M (manifoldBoundary M k)) :
    ∃ h : manifoldBoundary M k × unitInterval → M, IsEmbedding h ∧
      range h ∈ 𝓝ˢ (manifoldBoundary M k) ∧ (∀ b, h (b, 0) = b) ∧
      ∀ (g : G) (b b' : manifoldBoundary M k) (t : unitInterval), (b' : M) = g • (b : M) →
        h (b', t) = g • h (b, t) := by
  classical
  have := hG.isTopologicalGroup
  set B := manifoldBoundary M k
  have hBc : IsClosed B := isClosed_manifoldBoundary hM
  have hBinv : ∀ (g : G), ∀ y ∈ B, g • y ∈ B := fun g y hy => by
    have h1 : (Homeomorph.smul g⁻¹ : M ≃ₜ M) ⁻¹' B = B :=
      preimage_manifoldBoundary_of_homeomorph _
    rw [← h1]
    change g⁻¹ • g • y ∈ B
    rwa [inv_smul_smul]
  set π : M → orbitRel.Quotient G M := Quotient.mk (orbitRel G M)
  have hπ : ∀ (g : G) (y : M), π (g • y) = π y := fun g y => Quotient.sound ⟨g, rfl⟩
  have hπex : ∀ y y' : M, π y = π y' → ∃ g : G, g • y' = y := fun y y' h =>
    mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h))
  set Bs : Set (orbitRel.Quotient G M) := π '' B
  have : T2Space (orbitRel.Quotient G M) := t2Space_orbitRel_quotient
  have : MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have : ParacompactSpace (orbitRel.Quotient G M) :=
    HereditarilyParacompact.of_metrizableSpace.paracompactSpace
  have hBsc : IsClosed Bs := by
    have h1 : Bsᶜ = π '' Bᶜ := by
      ext z
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective z
      constructor
      · intro hz
        exact ⟨y, fun hy => hz ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨y', hy', hyy'⟩ ⟨b, hb, hby⟩
        obtain ⟨g, hg⟩ := hπex b y' (hby.trans hyy'.symm)
        refine hy' ?_
        rw [show y' = g⁻¹ • b by rw [← hg, inv_smul_smul]]
        exact hBinv _ _ hb
    rw [← isOpen_compl_iff, h1]
    exact isOpenMap_quotient_mk'_mul _ hBc.isOpen_compl
  -- the collar of `B/G` in `M/G`
  obtain ⟨C, hC, hCs⟩ := exists_isCollarOn_univ hBsc (orbitStructure G) (by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨S, hS⟩ := hls.2 x hx
    exact exists_local_collar_orbitSpace hBinv hx hS)
  have hCe : IsOpenEmbedding C := hC.isCollar_univ.isOpenEmbedding
  have hC0 : ∀ b : Bs, C (b, zeroJ) = b := fun b => hC.apply_zero b trivial
  -- the closed part `Z = C(B/G × [0, 1/2])` of the collar, `Λ : B/G × I ≅ Z`
  set half : unitInterval → Ico (0 : ℝ) 1 := fun t =>
    ⟨(t : ℝ) / 2, div_nonneg t.2.1 zero_le_two, by linarith [t.2.2]⟩
  have hhalf : IsEmbedding half := by
    refine (Continuous.isClosedEmbedding ?_ fun t t' htt' => ?_).isEmbedding
    · exact ((continuous_subtype_val.div_const 2).subtype_mk _)
    · have : (t : ℝ) / 2 = (t' : ℝ) / 2 := congrArg Subtype.val htt'
      exact Subtype.ext (by linarith)
  set Λ : Bs × unitInterval → orbitRel.Quotient G M := fun p => C (p.1, half p.2)
  have hΛ : IsEmbedding Λ := hCe.isEmbedding.comp (IsEmbedding.id.prodMap hhalf)
  have hhalf0 : half 0 = zeroJ := Subtype.ext (by simp [half, coe_zeroJ])
  have hΛ0 : ∀ b : Bs, Λ (b, 0) = b := fun b => by
    change C (b, half 0) = b
    rw [hhalf0, hC0]
  set Z := range Λ
  set E := hΛ.toHomeomorph
  have hE : ∀ a, (E a : orbitRel.Quotient G M) = Λ a := fun a => rfl
  -- the invariant part `W = π⁻¹(Z)` of `M` and `W/G ≅ B/G × I`
  set W : SubMulAction G M :=
    { carrier := π ⁻¹' Z
      smul_mem' := fun g y hy => by
        change π (g • y) ∈ Z
        rw [hπ]
        exact hy }
  set p : W → Bs × unitInterval := fun w => E.symm ⟨π w, w.2⟩
  have hpE : ∀ w : W, Λ (p w) = π w := fun w => by
    rw [← hE, Homeomorph.apply_symm_apply]
  have hq : IsOpenQuotientMap (fun w : W => (⟨π w, w.2⟩ : Z)) :=
    MulAction.isOpenQuotientMap_quotientMk.restrictPreimage Z
  have hp : IsQuotientMap p := E.symm.isQuotientMap.comp hq.isQuotientMap
  have hpinv : ∀ (g : G) (w : W), p (g • w) = p w := fun g w => by
    change E.symm ⟨π (g • (w : M)), _⟩ = E.symm ⟨π w, _⟩
    congr 2
    exact hπ g w
  have hpfib : ∀ w w' : W, p w = p w' → ∃ g : G, g • w = w' := fun w w' hww' => by
    have h1 : π w = π w' := by rw [← hpE, ← hpE, hww']
    obtain ⟨g, hg⟩ := hπex w' w h1.symm
    exact ⟨g, Subtype.ext hg⟩
  set e := orbitHomeomorphOfIsQuotientMap hp hpinv hpfib
  have he : ∀ w : W, e (Quotient.mk _ w) = p w := fun w => rfl
  have hY : HereditarilyParacompact Bs := HereditarilyParacompact.of_metrizableSpace
  -- orbit types are constant along the lines `{b} × I`
  have hstabW : ∀ w : W, orbitTypeOf G w = orbitStructure G (((p w).1 : Bs) :
      orbitRel.Quotient G M) := fun w => by
    have h1 : orbitTypeOf G w = orbitTypeOf G (w : M) := by
      rw [orbitTypeOf, orbitTypeOf]
      congr 1
      ext g
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← SubMulAction.val_smul]
      exact Subtype.ext_iff
    rw [h1, ← orbitStructure_mk]
    change orbitStructure G (π w) = _
    rw [← hpE]
    exact hCs ((p w).1, half (p w).2) ⟨trivial, trivial⟩
  obtain ⟨φ, hφG, -, hφ0⟩ := exists_homeomorph_levelZero_prod hG hY e fun w w' hww' => by
    rw [hstabW, hstabW]
    exact congrArg (fun b : Bs => orbitStructure G (b : orbitRel.Quotient G M)) hww'
  -- the boundary as the level zero part
  have hBW : ∀ b : B, (b : M) ∈ W := fun b => ⟨(⟨π b, b, b.2, rfl⟩, 0), hΛ0 _⟩
  have hpB : ∀ b : B, p ⟨b, hBW b⟩ = (⟨π b, b, b.2, rfl⟩, 0) := fun b => by
    change E.symm _ = _
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hΛ0 ⟨π b, b, b.2, rfl⟩).symm
  have hBL : ∀ b : B, (⟨b, hBW b⟩ : W) ∈ levelZero e := fun b => by
    rw [mem_levelZero, he, hpB]
    rfl
  set ι : B → levelZero e := fun b => ⟨⟨b, hBW b⟩, hBL b⟩
  have hι : IsEmbedding ι := by
    rw [← IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)]
    exact IsEmbedding.subtypeVal
  refine ⟨fun bt => ((φ.symm (ι bt.1, bt.2) : W) : M),
    IsEmbedding.subtypeVal.comp (φ.symm.isEmbedding.comp (hι.prodMap IsEmbedding.id)),
    ?_, fun b => ?_, fun g b b' t hbb' => ?_⟩
  · -- the image contains the open set `π⁻¹(C(B/G × [0, 1/2)))`
    set O : Set M := π ⁻¹' (C '' ((univ : Set Bs) ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2}))
    have hO : IsOpen O := (hCe.isOpenMap _ (isOpen_univ.prod
      (isOpen_lt continuous_subtype_val continuous_const))).preimage continuous_quot_mk
    refine mem_of_superset (hO.mem_nhdsSet.2 fun b hb => ?_) fun y hy => ?_
    · refine ⟨(⟨π b, b, hb, rfl⟩, zeroJ), ⟨trivial, ?_⟩, hC0 _⟩
      change ((zeroJ : Ico (0 : ℝ) 1) : ℝ) < 1 / 2
      rw [coe_zeroJ]
      norm_num
    · obtain ⟨⟨b, t⟩, ⟨-, ht⟩, hbt⟩ := hy
      have ht' : (t : ℝ) < 1 / 2 := ht
      have hyW : y ∈ W := by
        refine ⟨(b, ⟨2 * t, by linarith [t.2.1], by linarith⟩), ?_⟩
        change C (b, half _) = π y
        rw [← hbt]
        congr 2
        exact Subtype.ext (by simp [half])
      set w : W := ⟨y, hyW⟩
      set l := (φ w).1
      have hlB : (l : M) ∈ B := by
        have h1 : ((e (Quotient.mk _ (l : W))).2 : ℝ) = 0 := l.2
        rw [he] at h1
        have h2 : π (l : W) = (p l).1 := by
          rw [← hpE, show (p l) = ((p l).1, 0) from Prod.ext rfl (Subtype.ext h1), hΛ0]
        obtain ⟨b₀, hb₀, hb₀l⟩ := ((p l).1 : Bs).2
        obtain ⟨g, hg⟩ := hπex _ _ (h2.trans hb₀l.symm)
        rw [← hg]
        exact hBinv g b₀ hb₀
      have hιl : ι ⟨l, hlB⟩ = l := rfl
      refine ⟨(⟨l, hlB⟩, (φ w).2), ?_⟩
      change ((φ.symm (ι ⟨l, hlB⟩, (φ w).2) : W) : M) = y
      rw [hιl, show (l, (φ w).2) = φ w from rfl, φ.symm_apply_apply]
  · change ((φ.symm (ι b, 0) : W) : M) = b
    rw [show φ.symm (ι b, 0) = (ι b : W) by rw [Homeomorph.symm_apply_eq, hφ0]]
  · have hι' : ι b' = g • ι b := Subtype.ext (Subtype.ext hbb')
    change ((φ.symm (ι b', t) : W) : M) = g • ((φ.symm (ι b, t) : W) : M)
    rw [hι', ← SubMulAction.val_smul]
    congr 1
    rw [Homeomorph.symm_apply_eq, hφG, Homeomorph.apply_symm_apply]

end Collaring

end TopComb
