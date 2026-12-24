module

public import TopComb.TransformationGroups.KnotSpaceFlat
public import TopComb.TransformationGroups.CollaringBoundary

/-!
# Transfer of slices and boundary slices of spaces of Gram matrices

* `TopComb.exists_isLinearSlice_transfer`: let `T` be open in `X` and in `X'`, and let `S`, `S'` be
  families of Gram matrices over `X`, `X'` whose restrictions to `T` have homotopic angles. Linear
  slices of `W(S')` at the points over `t ∈ T` give linear slices of `W(S)` at the points over `t`.
* `TopComb.isLinearBoundarySlice_of_prod`: an equivariant open embedding `f : Y × [0, ∞) → M`, `G`
  acting on `Y`, carries the product of a linear slice of `Y` with `[0, ∞)` to a linear boundary
  slice of `M`.
* `TopComb.diskFamily`: the family `y ↦ (1, y)` over the unit disk `D² ⊆ ℂ`. The space `W(S)` is the
  unit sphere of `ℝⁿ × ℝⁿ` (`TopComb.diskFamilyHomeomorph`), and has linear slices at all points
  (`TopComb.isLocallySmooth_diskFamily`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, pp. 285–286.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Metric Module

open scoped Manifold ContDiff Pointwise

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- **Transfer of linear slices.** Let `j : T → X` and `j' : T → X'` be open embeddings, and let the
angles of `S ∘ j` and `S' ∘ j'` be homotopic, or homotopic up to inversion. If `W(S')` has linear
slices at the points over `j'(t)`, then `W(S)` has linear slices at the points over `j(t)`. -/
theorem exists_isLinearSlice_transfer {n : ℕ} (hn : 2 ≤ n) {X X' T : Type} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace X'] [T2Space X'] [TopologicalSpace T] [MetrizableSpace T]
    {S : C(X, gramCone)} {S' : C(X', gramCone)} {j : C(T, X)} (hj : IsOpenEmbedding j)
    {j' : C(T, X')} (hj' : IsOpenEmbedding j') {B A : Set T} (hB : IsClosed B) (hA : IsClosed A)
    (hAB : A ⊆ B) (h : IsGramFamily B A (S.comp j)) (h' : IsGramFamily B A (S'.comp j'))
    (hh : (gramAngle h).Homotopic (gramAngle h') ∨ (gramAngle h).Homotopic (gramAngle h')⁻¹)
    {t : T} (hs : ∀ q : GramSpace hn S', Pullback.fst _ q = j' t →
      ∃ F : Set (GramSpace hn S'), IsLinearSlice (orthogonalGroup (Fin n) ℝ) q F)
    (p : GramSpace hn S) (hp : Pullback.fst _ p = j t) :
    ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  obtain ⟨θ, hθ⟩ := gramSpaceOver_equivalent_of_homotopic hn hB hA hAB h' h hh
  let f := GramSpace.baseMap hn S j
  let f' := GramSpace.baseMap hn S' j'
  have hf : IsOpenEmbedding f := GramSpace.isOpenEmbedding_baseMap hn S hj
  have hf' : IsOpenEmbedding f' := GramSpace.isOpenEmbedding_baseMap hn S' hj'
  let q : GramSpace hn (S.comp j) := GramSpace.mk t (Pullback.snd _ p) (by
    rw [GramSpace.pairGram_snd, hp]
    rfl)
  have hq : f q = p := Pullback.ext hp.symm rfl
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn S') := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn (S.comp j)) := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn (S'.comp j')) := inferInstanceAs (T2Space (Subtype _))
  have h₀ : Pullback.fst _ (θ.symm q) = t := by
    have := hθ (θ.symm q)
    rw [θ.apply_symm_apply] at this
    exact this.symm
  obtain ⟨F, hF⟩ := hs (f' (θ.symm q)) (congrArg j' h₀)
  obtain ⟨F', hF'F, hF'⟩ := hF.exists_subset_nhds (hf'.isOpen_range.mem_nhds (mem_range_self _))
  have h₁ := hF'.comap hf'.isEmbedding (fun g y => rfl) fun z hz => (hF'F hz).2
  have h₂ := h₁.map θ.toHomeomorph.isOpenEmbedding fun g y => θ.map_smul g y
  have h₃ := h₂.map hf fun g y => rfl
  have h₄ : f (θ (θ.symm q)) = p := by rw [θ.apply_symm_apply, hq]
  exact ⟨_, h₄ ▸ h₃⟩

/-! ### Boundary slices of products -/

/-- **Boundary slices from products.** Let `f : Y × [0, ∞) → M` be an open embedding with
`f(g y, t) = g f(y, t)`, and let `f(y, t) ∈ B` exactly when `t = 0`. If `F` is a linear slice of `Y`
at `y`, then `f(F × [0, ∞))` is a linear boundary slice of `M` at `f(y, 0)`. -/
theorem isLinearBoundarySlice_of_prod {G Y M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Y] [T1Space Y] [MulAction G Y]
    [ContinuousSMul G Y] [TopologicalSpace M] [T1Space M] [MulAction G M] [ContinuousSMul G M]
    {f : Y × Ici (0 : ℝ) → M} (hf : IsOpenEmbedding f)
    (hfe : ∀ (g : G) y t, f (g • y, t) = g • f (y, t)) {B : Set M}
    (hB : ∀ p, f p ∈ B ↔ (p.2 : ℝ) = 0) {y : Y} {F : Set Y} (hF : IsLinearSlice G y F) :
    IsLinearBoundarySlice G B (f (y, ⟨0, le_rfl⟩)) (f '' (F ×ˢ univ)) := by
  obtain ⟨hF, m, ρ, e, hρ, he⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := (isSlice_iff hF.mem).mp hF
  have hst (t : Ici (0 : ℝ)) : stabilizer G (f (y, t)) = stabilizer G y := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hfe, hf.injective.eq_iff, Prod.ext_iff]
    exact and_iff_left rfl
  have hsat : (univ : Set G) • (f '' (F ×ˢ univ)) = f '' (((univ : Set G) • F) ×ˢ univ) := by
    ext w
    simp only [mem_univ_smul_iff, mem_image]
    constructor
    · rintro ⟨g, z, hz, hzw⟩
      refine ⟨(g • z.1, z.2), ⟨mem_univ_smul_iff.2 ⟨g, by rw [inv_smul_smul]; exact hz.1⟩, trivial⟩,
        ?_⟩
      rw [hfe, hzw, smul_inv_smul]
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩
      obtain ⟨g, hg⟩ := mem_univ_smul_iff.1 hz
      exact ⟨g, (g⁻¹ • z.1, z.2), ⟨hg, trivial⟩, hfe _ _ _⟩
  refine ⟨(isSlice_iff (mem_image_of_mem f (mem_prod.2 ⟨hF.mem, mem_univ _⟩))).mpr
    ⟨fun w hw hcl => ?_, ?_, fun k hk w hw => ?_, fun g w hw hgw => ?_⟩, m,
    ρ.comp (Subgroup.inclusion (hst _).le), ?_⟩
  · rw [hsat] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨z, ⟨h1 _ hz.1 ?_, trivial⟩, rfl⟩
    have h₅ : z ∈ closure (F ×ˢ (univ : Set (Ici (0 : ℝ)))) := by
      rw [hf.isEmbedding.closure_eq_preimage_closure_image]
      exact hcl
    rw [closure_prod_eq] at h₅
    exact h₅.1
  · rw [hsat]
    exact hf.isOpenMap _ (h2.prod isOpen_univ)
  · obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨(k • z.1, z.2), ⟨h3 k ((hst _) ▸ hk) _ hz.1, trivial⟩, hfe _ _ _⟩
  · obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨z', hz', hz'eq⟩ := hgw
    rw [← hfe] at hz'eq
    rw [hf.injective hz'eq] at hz'
    exact (hst _) ▸ h4 g z.1 hz.1 hz'.1
  · have hβ : IsEmbedding fun p : F × Ici (0 : ℝ) => f (p.1, p.2) :=
      hf.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap .id)
    have hr : range (fun p : F × Ici (0 : ℝ) => f (p.1, p.2)) = f '' (F ×ˢ univ) := by
      ext w
      exact ⟨fun ⟨p, hp⟩ => ⟨(p.1, p.2), ⟨p.1.2, trivial⟩, hp⟩,
        fun ⟨p, hp, h⟩ => ⟨(⟨p.1, hp.1⟩, p.2), h⟩⟩
    let E : F × Ici (0 : ℝ) ≃ₜ (f '' (F ×ˢ univ) : Set M) :=
      hβ.toHomeomorph.trans (Homeomorph.setCongr hr)
    refine ⟨E.symm.trans (e.prodCongr (Homeomorph.refl _)),
      hρ.comp (continuous_subtype_val.subtype_mk _), fun k v t => ?_, fun p => hB _⟩
    change f (e.symm (orthogonalOp ρ (Subgroup.inclusion (hst _).le k) v), t) =
      (k : G) • f (e.symm v, t)
    rw [← hfe, he]
    rfl

/-! ### The linear sphere over the disk -/

section Sphere

variable {n : ℕ}

/-- The Euclidean space `ℝⁿ × ℝⁿ`. -/
abbrev FrameE (n : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

theorem norm_frameE_sq (x : FrameE n) : ‖x‖ ^ 2 = (pairGram (WithLp.ofLp x)).1 :=
  WithLp.prod_norm_sq_eq_of_L2 x

/-- **The linear sphere** `S^{2n-1} ⊆ ℝⁿ × ℝⁿ` with the diagonal action of `O(n)`. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (sphere (0 : FrameE n) 1) where
  smul g x := ⟨WithLp.toLp 2 (g • WithLp.ofLp x.1), mem_sphere_zero_iff_norm.2 (by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_frameE_sq, WithLp.ofLp_toLp, pairGram_smul, ← norm_frameE_sq,
      mem_sphere_zero_iff_norm.1 x.2, one_pow])⟩
  one_smul x := Subtype.ext (congrArg (WithLp.toLp 2) (one_smul _ (WithLp.ofLp x.1)))
  mul_smul g h x := Subtype.ext (congrArg (WithLp.toLp 2) (mul_smul g h (WithLp.ofLp x.1)))

/-- **The linear sphere is locally smooth.** -/
theorem isLocallySmooth_frameSphere (hn : 2 ≤ n) :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (sphere (0 : FrameE n) 1) := by
  obtain ⟨-, d, cs, hL⟩ := isFiniteDimRealLieGroup_orthogonalGroup n
  let _ := cs
  have : LieGroup (𝓡 d) ∞ (orthogonalGroup (Fin n) ℝ) := hL
  have : Fact (finrank ℝ (FrameE n) = (2 * n - 1) + 1) := ⟨by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin]
    omega⟩
  have h₁ : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      fun p : orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) => p.1 • p.2 :=
    ((contMDiff_orthogonalOp (𝓡 d) (MonoidHom.id _) continuous_id).comp contMDiff_fst).clm_apply
      contMDiff_snd
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))
  have h₂ : ContMDiff (𝓡 (2 * n - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      fun x : sphere (0 : FrameE n) 1 => (L x).1 :=
    ((contDiff_fst.comp L.contDiff).contMDiff).comp contMDiff_coe_sphere
  have h₃ : ContMDiff (𝓡 (2 * n - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      fun x : sphere (0 : FrameE n) 1 => (L x).2 :=
    ((contDiff_snd.comp L.contDiff).contMDiff).comp contMDiff_coe_sphere
  have h₄ : ContMDiff ((𝓡 d).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, FrameE n) ∞
      fun p : orthogonalGroup (Fin n) ℝ × sphere (0 : FrameE n) 1 =>
        L.symm (p.1 • (L p.2).1, p.1 • (L p.2).2) :=
    L.symm.contDiff.contMDiff.comp
      ((h₁.comp (contMDiff_fst.prodMk (h₂.comp contMDiff_snd))).prodMk_space
        (h₁.comp (contMDiff_fst.prodMk (h₃.comp contMDiff_snd))))
  have : ContMDiffSMul (𝓡 d) (𝓡 (2 * n - 1)) ∞ (orthogonalGroup (Fin n) ℝ)
      (sphere (0 : FrameE n) 1) :=
    ⟨h₄.codRestrict_sphere fun p => (p.1 • p.2).2⟩
  exact isLocallySmooth_of_contMDiffSMul (𝓡 d) (𝓡 (2 * n - 1)) _ _

/-- **The family `y ↦ (1, y)`** over the unit disk. -/
def diskFamily : C(closedBall (0 : ℂ) 1, gramCone) :=
  ⟨fun y => ⟨(1, y), mem_closedBall_zero_iff.1 y.2⟩, by fun_prop⟩

/-- **The space of `y ↦ (1, y)` is the linear sphere** `S^{2n-1}`. -/
def diskFamilyHomeomorph (hn : 2 ≤ n) :
    GramSpace hn diskFamily ≃ₜ sphere (0 : FrameE n) 1 where
  toFun p := ⟨WithLp.toLp 2 (Pullback.snd _ p), mem_sphere_zero_iff_norm.2 (by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_frameE_sq, WithLp.ofLp_toLp, GramSpace.pairGram_snd]
    rfl)⟩
  invFun x :=
    have h : (pairGram (WithLp.ofLp x.1)).1 = 1 := by
      rw [← norm_frameE_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    GramSpace.mk ⟨(pairGram (WithLp.ofLp x.1)).2, mem_closedBall_zero_iff.2
      ((pairGram_mem _).trans h.le)⟩ (WithLp.ofLp x.1) (Prod.ext h rfl)
  left_inv p := Pullback.ext (Subtype.ext (congrArg Prod.snd (GramSpace.pairGram_snd p))) rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := GramSpace.continuous_mk (by
      have := continuous_pairGram (n := n)
      fun_prop) (by fun_prop) _

/-- **The space of `y ↦ (1, y)` over the disk is locally smooth.** -/
theorem isLocallySmooth_diskFamily (hn : 2 ≤ n) :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn diskFamily) := by
  have : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (sphere (0 : FrameE n) 1) :=
    ⟨by
      refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 _ _).comp ?_) _
      exact continuous_smul.comp (continuous_fst.prodMk
        ((WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_subtype_val.comp continuous_snd)))⟩
  exact (isLocallySmooth_congr (diskFamilyHomeomorph hn) fun g p => rfl).2
    (isLocallySmooth_frameSphere hn)

end Sphere

end TopComb
