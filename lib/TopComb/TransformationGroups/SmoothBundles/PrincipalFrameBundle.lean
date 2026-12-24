/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SmoothBundles.OrthonormalFrames
public import TopComb.TransformationGroups.BundleExercises.ActingSubgroups
public import TopComb.TransformationGroups.VectorBundleSum.NumerableInnerProduct

/-!
# The principal bundle of a numerable hermitian vector bundle

Let `Γ` be a compact Lie group and `E → X` a numerable complex `Γ`-vector bundle of dimension `n`
with an invariant inner product. The space of orthonormal frames of `E` is a numerable
`(Γ, U(n))`-bundle over `X` (`OrthonormalFrame.isTwistedBundle`, `OrthonormalFrame.isNumerable`), in
the sense of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.8.

* `OrthonormalFrame.mapOn`: a map of vector bundles over a `Γ`-map `f`, defined over a `Γ`-subspace
  and bijective on the fibres, induces an equivariant map of the spaces of frames;
* `OrthonormalFrame.isFamilyNumerable_coset`: the frames of a bundle over `Γ/H` form one orbit of
  `U(n) × Γ`, whose isotropy group is the graph of a homomorphism.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix CategoryTheory
open scoped Manifold ContDiff

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe u u' v v' t

/-- The total space of a vector bundle over a Hausdorff space is a Hausdorff space. -/
theorem TopVectorBundle.t2Space_total {X : Type u} [TopologicalSpace X] [T2Space X]
    (E : TopVectorBundle.{u, v, 0} ℂ X) : T2Space E.Total := by
  refine ⟨fun e e' he => ?_⟩
  by_cases hp : e.proj = e'.proj
  · obtain ⟨n, φ, hφ⟩ := E.exists_localFrame e.proj
    have hU := φ.isOpen_base.preimage E.continuous_proj
    have hne : φ.coord e.proj e.2 ≠ φ.coord e'.proj e'.2 := by
      obtain ⟨x, a⟩ := e
      obtain ⟨x', a'⟩ := e'
      obtain rfl : x = x' := hp
      intro h
      refine he (congrArg (TotalSpace.mk x) ?_)
      rw [← φ.frame_coord x hφ a, ← φ.frame_coord x hφ a']
      exact congrArg (φ.frame x) h
    obtain ⟨V, V', hV, hV', h1, h2, h3⟩ := t2_separation hne
    refine ⟨_, _, φ.continuousOn_coord.isOpen_inter_preimage hU hV,
      φ.continuousOn_coord.isOpen_inter_preimage hU hV', ⟨hφ, h1⟩, ⟨?_, h2⟩, ?_⟩
    · change e'.proj ∈ φ.base
      rwa [← hp]
    · exact (h3.preimage _).mono inter_subset_right inter_subset_right
  · obtain ⟨V, V', hV, hV', h1, h2, h3⟩ := t2_separation hp
    exact ⟨_, _, hV.preimage E.continuous_proj, hV'.preimage E.continuous_proj, h1, h2,
      h3.preimage _⟩

namespace OrthonormalFrame

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {X : Type u} [TopologicalSpace X]
  [MulAction Γ X] [ContinuousSMul Γ X] {E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X}
  {m : E.InvariantInnerProduct} {n : ℕ}

instance [T2Space X] : T2Space (OrthonormalFrame m n) :=
  have := E.t2Space_total
  (isEmbedding_point (m := m) (n := n)).t2Space

/-! ### Maps of frames induced by maps of bundles -/

section Map

variable {X' : Type u'} [TopologicalSpace X'] [MulAction Γ X'] [ContinuousSMul Γ X']
  {E' : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ X'} (m' : E'.InvariantInnerProduct)
  {S : SubMulAction Γ X} {f : EquivariantMap Γ S X'}
  (T : ∀ x : S, E.Fiber x ≃ₗ[ℂ] E'.Fiber (f x))

/-- The map of the total spaces, over the `Γ`-subspace `S`, given by linear isomorphisms of the
fibres. -/
def totalOn (e : {e : E.Total // e.proj ∈ S}) : E'.Total :=
  ⟨f ⟨e.1.proj, e.2⟩, T ⟨e.1.proj, e.2⟩ e.1.2⟩

/-- The map of the frames over `S` given by linear isomorphisms `E_x ≅ E'_{f x}`: a frame is mapped
to the polar frame of its image. -/
def mapOn (q : {q : OrthonormalFrame m n // q.base ∈ S}) : OrthonormalFrame m' n :=
  polar m' (f ⟨q.1.base, q.2⟩) (fun i => T ⟨q.1.base, q.2⟩ (q.1.vec i))
    (q.1.linearIndependent.map' (T ⟨q.1.base, q.2⟩).toLinearMap (T ⟨q.1.base, q.2⟩).ker)

@[simp]
theorem base_mapOn (q : {q : OrthonormalFrame m n // q.base ∈ S}) :
    (mapOn m' T q).base = f ⟨q.1.base, q.2⟩ :=
  rfl

theorem continuous_mapOn (hT : Continuous (totalOn T)) :
    Continuous (mapOn (m := m) (n := n) m' T) := by
  refine continuous_polar (f.continuous.comp ((continuous_base.comp
    continuous_subtype_val).subtype_mk _)) _ fun i => ?_
  exact hT.comp (((continuous_point i).comp continuous_subtype_val).subtype_mk fun q => q.2)

theorem mapOn_unitary_smul (u : unitaryGroup (Fin n) ℂ)
    (q : {q : OrthonormalFrame m n // q.base ∈ S}) :
    mapOn m' T ⟨u • q.1, q.2⟩ = u • mapOn m' T q := by
  rw [mapOn, mapOn, ← polar_frameComb]
  refine polar_congr _ _ rfl fun i => congrArg (TotalSpace.mk _) ?_
  exact map_frameComb (T ⟨q.1.base, q.2⟩).toLinearMap _ q.1.vec i

theorem mapOn_smul (hT : ∀ (γ : Γ) (e : {e : E.Total // e.proj ∈ S})
      (h : (γ • e.1).proj ∈ S), totalOn T ⟨γ • e.1, h⟩ = γ • totalOn T e) (γ : Γ)
    (q : {q : OrthonormalFrame m n // q.base ∈ S}) :
    mapOn m' T ⟨γ • q.1, S.smul_mem γ q.2⟩ = γ • mapOn m' T q := by
  rw [mapOn, mapOn, ← polar_translate]
  refine polar_congr _ _ (f.map_smul γ ⟨q.1.base, q.2⟩) fun i => ?_
  rw [← smul_mk_translate]
  have h1 : (γ • q.1.point i).proj ∈ S := by
    rw [← point_smul]
    exact S.smul_mem γ q.2
  refine Eq.trans ?_ (hT γ ⟨q.1.point i, q.2⟩ h1)
  have h2 : (⟨(γ • q.1).point i, S.smul_mem γ q.2⟩ : {e : E.Total // e.proj ∈ S}) =
      ⟨γ • q.1.point i, h1⟩ := Subtype.ext (point_smul γ q.1 i)
  exact congrArg (totalOn T) h2

end Map

/-! ### The frame bundle is a numerable principal bundle -/

/-- The compatibility of the actions of `Γ` and `U(n)`, for the trivial homomorphism
`Γ → Aut U(n)`. -/
theorem smul_twist' (γ : Γ) (u : unitaryGroup (Fin n) ℂ) (q : OrthonormalFrame m n) :
    γ • (u • q) = (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) γ u • (γ • q) :=
  smul_unitary_smul γ u q

theorem nonempty_fiber (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) (x : X) :
    ∃ q : OrthonormalFrame m n, q.base = x := by
  let b := Module.finBasisOfFinrankEq ℂ (E.Fiber x) (hE x)
  exact ⟨polar m x b b.linearIndependent, rfl⟩

/-- The projection of the frame bundle is an open quotient map. -/
theorem isOpenQuotientMap_base (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    IsOpenQuotientMap (base : OrthonormalFrame m n → X) := by
  refine ⟨fun x => nonempty_fiber hE x, continuous_base, fun W hW => ?_⟩
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨N, φ, hφ⟩ := E.exists_localFrame q.base
  let b (x : φ.base) (i : Fin n) : E.Fiber x := φ.frame x (φ.coord q.base (q.vec i))
  have hb (x : φ.base) : LinearIndependent ℂ (b x) :=
    (q.linearIndependent.map' (φ.equivAt hφ).toLinearMap (φ.equivAt hφ).ker).map'
      (φ.equivAt x.2).symm.toLinearMap (φ.equivAt x.2).symm.ker
  let σ : φ.base → OrthonormalFrame m n := fun x => polar m x (b x) (hb x)
  have hσ : Continuous σ := by
    refine continuous_polar continuous_subtype_val hb fun i => ?_
    exact φ.continuousOn_frame.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x => ⟨x.2, mem_univ _⟩
  have h1 : σ ⟨q.base, hφ⟩ = q := by
    refine Eq.trans ?_ (polar_vec q)
    exact polar_congr _ _ rfl fun i => congrArg (TotalSpace.mk q.base) (φ.frame_coord _ hφ _)
  have h2 : Subtype.val '' (σ ⁻¹' W) ∈ 𝓝 q.base :=
    (φ.isOpen_base.isOpenMap_subtype_val _ (hW.preimage hσ)).mem_nhds
      ⟨⟨q.base, hφ⟩, by rwa [mem_preimage, h1], rfl⟩
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨σ x, hx, rfl⟩

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- The frames of an `n`-dimensional bundle over a homogeneous space `Γ/H` are a numerable space
for the family of the graph subgroups. -/
theorem isFamilyNumerable_coset (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {H : Subgroup Γ}
    (hH : IsClosed (H : Set Γ)) {E₀ : EquivariantVectorBundle.{t, v, 0, t} ℂ Γ (Γ ⧸ H)}
    (m₀ : E₀.InvariantInnerProduct) (hE₀ : ∀ x, Module.finrank ℂ (E₀.Fiber x) = n) :
    letI := semidirectAction (smul_twist' (m := m₀) (n := n))
    IsFamilyNumerable (graphFamily (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)))
      (OrthonormalFrame m₀ n) := by
  let := semidirectAction (smul_twist' (m := m₀) (n := n))
  have : ContinuousSMul (unitaryGroup (Fin n) ℂ ⋊[(1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))] Γ)
      (OrthonormalFrame m₀ n) := continuousSMul_semidirectAction _
  have hα := continuous_trivialTwist Γ (unitaryGroup (Fin n) ℂ)
  have := isTopologicalGroup hα
  have : CompactSpace (unitaryGroup (Fin n) ℂ ⋊[(1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))] Γ) :=
    compactSpace
  have : T2Space (Γ ⧸ H) := inferInstance
  obtain ⟨q₀, -⟩ := nonempty_fiber (m := m₀) hE₀ ((1 : Γ) : Γ ⧸ H)
  have horb (q : OrthonormalFrame m₀ n) :
      q ∈ orbit (unitaryGroup (Fin n) ℂ ⋊[(1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))] Γ) q₀ := by
    obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Γ q₀.base q.base
    obtain ⟨u, hu⟩ := exists_unitary_smul_eq hE₀ (q := γ • q₀) (q' := q) hγ
    exact ⟨⟨u, γ⟩, hu⟩
  have hs : stabilizer (unitaryGroup (Fin n) ℂ ⋊[(1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))] Γ) q₀ ∈
      graphFamily (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) := by
    refine (mem_graphFamily_iff hΓ hα).2 ⟨?_, fun u hu => ?_⟩
    · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    · exact eq_one_of_unitary_smul_eq ((semidirectAction_inl _ u q₀).symm.trans hu)
  let e := quotientStabilizerHomeomorphOrbit
    (G := unitaryGroup (Fin n) ℂ ⋊[(1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))] Γ) q₀
  have he (a : unitaryGroup (Fin n) ℂ ⋊[(1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))] Γ) x :
      ((e (a • x) : orbit _ q₀) : OrthonormalFrame m₀ n) = a • (e x : OrthonormalFrame m₀ n) := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    exact mul_smul a b q₀
  refine (isFamilyNumerable_quotient hs).comap
    ⟨⟨fun q => e.symm ⟨q, horb q⟩, e.symm.continuous.comp (continuous_id.subtype_mk _)⟩,
      fun a q => ?_⟩
  refine e.symm_apply_eq.2 (Subtype.ext ?_)
  refine Eq.trans ?_ (he a _).symm
  exact congrArg (a • ·) (congrArg Subtype.val (e.apply_symm_apply ⟨q, horb q⟩)).symm

omit [IsTopologicalGroup Γ] in
/-- For a closed subgroup `H` of a compact Lie group `Γ` the map `Γ → Γ/H` has a local section. -/
theorem _root_.TopComb.hasLocalSection_of_isFiniteDimRealLieGroup
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (H : Subgroup Γ)
    (hH : IsClosed (H : Set Γ)) : TwistedProduct.HasLocalSection H := by
  obtain ⟨_, d, cs, hL⟩ := hΓ
  let _ := cs
  have : LieGroup (𝓡 d) ∞ Γ := hL
  exact hasLocalSection_of_lieGroup (𝓡 d) hH

/-- The bundles over a homogeneous space have an invariant inner product. -/
theorem exists_invariantInnerProduct_coset (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {H : Subgroup Γ} (hH : IsClosed (H : Set Γ))
    (E₀ : EquivariantVectorBundle.{t, v, 0, t} ℂ Γ (Γ ⧸ H)) :
    Nonempty E₀.InvariantInnerProduct := by
  have : T2Space Γ := hΓ.1
  have h : E₀.IsNumerable := by
    let s : PartitionOfUnity PUnit.{t + 1} (Γ ⧸ H) :=
      { toFun := fun _ => 1
        locallyFinite' := locallyFinite_of_finite _
        nonneg' := fun _ _ => zero_le_one
        sum_eq_one' := fun _ _ => finsum_unique _
        sum_le_one' := fun _ => (finsum_unique _).le }
    exact ⟨PUnit, fun _ => ⊤, s, fun _ => isOpen_univ, fun _ => subset_univ _, fun _ _ _ => rfl,
      fun _ => ⟨H, hH, inferInstance, E₀, subspaceInclusion ⊤, ⟨Iso.refl _⟩⟩⟩
  exact h.exists_invariantInnerProduct (hasLocalSection_of_isFiniteDimRealLieGroup hΓ)

/-- The frames of a numerable `n`-dimensional bundle are a numerable space for the family of the
graph subgroups. -/
theorem isFamilyNumerable (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hn : E.IsNumerable)
    (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    letI := semidirectAction (smul_twist' (m := m) (n := n))
    IsFamilyNumerable (graphFamily (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)))
      (OrthonormalFrame m n) := by
  let := semidirectAction (smul_twist' (m := m) (n := n))
  obtain ⟨J, U, s, hU, hs, hinv, ht⟩ := hn
  have hw (j : J) (a : unitaryGroup (Fin n) ℂ ⋊[(1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))] Γ)
      (q : OrthonormalFrame m n) : s j (a • q).base = s j q.base := hinv j a.right q.base
  refine IsFamilyNumerable.of_posSet
    (fun j => (s j).comp ⟨base, continuous_base⟩) (fun j q => s.nonneg j q.base)
    (fun q => hasSum_partitionOfUnity s q.base) hw fun j => ?_
  have hmem (q : posSet ((s j).comp ⟨base, continuous_base (m := m) (n := n)⟩) (hw j)) :
      q.1.base ∈ U j := hs j (ne_of_gt q.2)
  obtain ⟨H, hH, hc, E₀, f, ⟨i⟩⟩ := ht j
  rcases isEmpty_or_nonempty
    (posSet ((s j).comp ⟨base, continuous_base (m := m) (n := n)⟩) (hw j)) with hemp | ⟨⟨z⟩⟩
  · exact IsFamilyNumerable.of_posSet (J := PEmpty.{1}) (fun j => j.elim) (fun j => j.elim)
      (fun x => isEmptyElim x) (fun j => j.elim) fun j => j.elim
  obtain ⟨m₀⟩ := exists_invariantInnerProduct_coset hΓ hH E₀
  -- the isomorphisms of the fibres
  have hT (x : U j) : ∃ L : E.Fiber x ≃ₗ[ℂ] E₀.Fiber (f x), ∀ v : E.Fiber x,
      E₀.inducedTo f (total i.hom (E.toRestrict ⟨x, v⟩ x.2)) = ⟨f x, L v⟩ := by
    obtain ⟨L₁, h₁⟩ := E.exists_toRestrict_fiber x.2
    obtain ⟨L₂, h₂⟩ := linearEquivAt_iso i x
    obtain ⟨L₃, h₃⟩ := E₀.linearEquivAt_inducedTo f x
    refine ⟨(L₁.trans L₂).trans L₃, fun v => ?_⟩
    rw [h₁]
    exact (congrArg (E₀.inducedTo f) (h₂ (L₁ v))).trans (h₃ _)
  choose T hT using hT
  have hT' (e : {e : E.Total // e.proj ∈ U j}) :
      totalOn T e = E₀.inducedTo f (total i.hom (E.toRestrict e.1 e.2)) :=
    (hT ⟨e.1.proj, e.2⟩ e.1.2).symm
  have hTc : Continuous (totalOn T) := by
    refine Continuous.congr ?_ fun e => (hT' e).symm
    exact (E₀.continuous_inducedTo f).comp ((continuous_total i.hom).comp
      (E.continuous_toRestrict (U j)))
  have hTs (γ : Γ) (e : {e : E.Total // e.proj ∈ U j}) (h : (γ • e.1).proj ∈ U j) :
      totalOn T ⟨γ • e.1, h⟩ = γ • totalOn T e := by
    rw [hT', hT', E.toRestrict_smul γ e.1 e.2 h, total_smul, inducedTo_smul]
  -- the dimension of `E₀`
  have hE₀ (x : Γ ⧸ H) : Module.finrank ℂ (E₀.Fiber x) = n := by
    obtain ⟨γ, rfl⟩ := MulAction.exists_smul_eq Γ (f ⟨z.1.base, hmem z⟩) x
    rw [← (translate E₀ γ (f ⟨z.1.base, hmem z⟩)).finrank_eq, ← (T ⟨z.1.base, hmem z⟩).finrank_eq,
      hE]
  let := semidirectAction (smul_twist' (m := m₀) (n := n))
  refine (isFamilyNumerable_coset hΓ hH m₀ hE₀).comap ⟨⟨fun q => mapOn m₀ T ⟨q.1, hmem q⟩, ?_⟩,
    fun a q => ?_⟩
  · exact (continuous_mapOn m₀ T hTc).comp (continuous_subtype_val.subtype_mk _)
  · change mapOn m₀ T ⟨a.left • (a.right • q.1), _⟩ = a.left • (a.right • mapOn m₀ T ⟨q.1, hmem q⟩)
    rw [← mapOn_smul m₀ T hTs]
    exact mapOn_unitary_smul m₀ T a.left ⟨a.right • q.1, _⟩

/-- **The frame bundle** of an `n`-dimensional numerable complex `Γ`-vector bundle is a
`(Γ, U(n))`-bundle. -/
theorem isTwistedBundle (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hn : E.IsNumerable)
    (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ))
      (base : OrthonormalFrame m n → X) :=
  isTwistedBundle_of_isFamilyNumerable smul_twist' (continuous_trivialTwist _ _)
    (isOpenQuotientMap_base hE) (fun _ _ => rfl) (fun _ _ h => exists_unitary_smul_eq hE h)
    (fun _ _ => rfl) (isFamilyNumerable hΓ hn hE)

/-- The frame bundle of a numerable vector bundle is numerable. -/
theorem isNumerable (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hn : E.IsNumerable)
    (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    (isTwistedBundle (m := m) hΓ hn hE).IsNumerable :=
  (isTwistedBundle hΓ hn hE).isNumerable_iff_isFamilyNumerable.2 (isFamilyNumerable hΓ hn hE)

end OrthonormalFrame

end TopComb
