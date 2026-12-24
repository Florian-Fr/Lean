module

public import TopComb.TransformationGroups.VectorBundleSum.Idempotent
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Inner products on vector bundles and orthogonal complements

Let `𝕜` be `ℝ` or `ℂ`. An inner product on a vector bundle `E` over `X` is a family of inner
products on the fibres which is continuous as a function on the total space of `E ⊕ E`
(`TopVectorBundle.InnerProduct`). On a `G`-vector bundle one asks in addition that
`⟨g v, g w⟩ = ⟨v, w⟩` for `g ∈ G` and `v, w ∈ E_x`
(`EquivariantVectorBundle.InvariantInnerProduct`; T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, Exercise I.(9.10.2)).

* `TopVectorBundle.InnerProduct.exists_orthogonalProjection`: the orthogonal projections onto the
  image of a fibrewise injective bundle map `E' → E` form a continuous endomorphism of `E`.
* `EquivariantVectorBundle.InvariantInnerProduct.orthogonalComplement`: the orthogonal complement
  of `E'` in `E`, a `G`-vector bundle with `E' ⊕ E'^⊥ ≅ E`
  (`EquivariantVectorBundle.InvariantInnerProduct.complementIso`).
* `EquivariantVectorBundle.InvariantInnerProduct.exists_section`: short exact sequences
  `0 → E' → E → E'' → 0` of `G`-vector bundles split if `E` has an invariant inner product.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function

namespace TopComb

universe u v w t

open LinearBundle

namespace TopVectorBundle

variable {𝕜 : Type w} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- **An inner product on a vector bundle** `E` over `X`: inner products on the fibres `E_x`, linear
in the second variable, which define a continuous function `(v, w) ↦ ⟨v, w⟩_x` on the total space
of `E ⊕ E`. -/
structure InnerProduct (E : TopVectorBundle.{u, v, w} 𝕜 X) where
  /-- The inner products on the fibres. -/
  core : ∀ x, InnerProductSpace.Core 𝕜 (E.Fiber x)
  continuous_core : Continuous fun e : (E.whitneySum E).Total =>
    (core e.proj).inner (show E.Fiber e.proj × E.Fiber e.proj from e.2).1
      (show E.Fiber e.proj × E.Fiber e.proj from e.2).2

namespace InnerProduct

variable {E : TopVectorBundle.{u, v, w} 𝕜 X} (m : E.InnerProduct)

/-- The inner product of two vectors in the same fibre. -/
def inner {x : X} (v w : E.Fiber x) : 𝕜 :=
  (m.core x).inner v w

theorem conj_symm {x : X} (v w : E.Fiber x) : (starRingEnd 𝕜) (m.inner w v) = m.inner v w :=
  (m.core x).conj_inner_symm v w

theorem inner_add_left {x : X} (v v' w : E.Fiber x) :
    m.inner (v + v') w = m.inner v w + m.inner v' w :=
  (m.core x).add_left v v' w

theorem inner_smul_left {x : X} (a : 𝕜) (v w : E.Fiber x) :
    m.inner (a • v) w = (starRingEnd 𝕜) a * m.inner v w :=
  (m.core x).smul_left v w a

theorem inner_add_right {x : X} (v w w' : E.Fiber x) :
    m.inner v (w + w') = m.inner v w + m.inner v w' := by
  rw [← conj_symm, inner_add_left, map_add, conj_symm, conj_symm]

theorem inner_smul_right {x : X} (a : 𝕜) (v w : E.Fiber x) :
    m.inner v (a • w) = a * m.inner v w := by
  rw [← conj_symm, inner_smul_left, map_mul, RCLike.conj_conj, conj_symm]

/-- The inner product with a fixed vector, as a linear form. -/
def innerForm {x : X} (v : E.Fiber x) : E.Fiber x →ₗ[𝕜] 𝕜 where
  toFun := m.inner v
  map_add' := m.inner_add_right v
  map_smul' a w := m.inner_smul_right a v w

@[simp]
theorem innerForm_apply {x : X} (v w : E.Fiber x) : m.innerForm v w = m.inner v w :=
  rfl

theorem inner_sub_right {x : X} (v w w' : E.Fiber x) :
    m.inner v (w - w') = m.inner v w - m.inner v w' :=
  map_sub (m.innerForm v) w w'

theorem inner_zero_right {x : X} (v : E.Fiber x) : m.inner v 0 = 0 :=
  map_zero (m.innerForm v)

theorem eq_zero_of_inner_self {x : X} {v : E.Fiber x} (h : m.inner v v = 0) : v = 0 :=
  (m.core x).definite v h

theorem inner_eq_zero_comm {x : X} {v w : E.Fiber x} : m.inner v w = 0 ↔ m.inner w v = 0 := by
  rw [← conj_symm, map_eq_zero]

/-- Inner products of continuous families of vectors are continuous. -/
theorem continuousOn_inner {Z : Type*} [TopologicalSpace Z] {S : Set Z} {r : Z → X}
    (hr : ContinuousOn r S) {f g : ∀ z, E.Fiber (r z)}
    (hf : ContinuousOn (fun z => (⟨r z, f z⟩ : E.Total)) S)
    (hg : ContinuousOn (fun z => (⟨r z, g z⟩ : E.Total)) S) :
    ContinuousOn (fun z => m.inner (f z) (g z)) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hr hf hg ⊢
  exact m.continuous_core.comp (continuous_whitneySum_mk (E := E) (F := E) (Z := S)
    (r := S.domRestrict r) hr (f := fun z => f z) (g := fun z => g z) hf hg)

variable {E' : TopVectorBundle.{u, v, w} 𝕜 X} (i : Hom E' E)

/-- The inner products of a vector with the images of a tuple of vectors of `E'_x`. -/
def gramForm {n : ℕ} {x : X} (b : Fin n → E'.Fiber x) : E.Fiber x →ₗ[𝕜] (Fin n → 𝕜) :=
  LinearMap.pi fun k => m.innerForm (i.app x (b k))

theorem inner_eq_zero_of_gramForm {n : ℕ} {x : X} (b : Module.Basis (Fin n) 𝕜 (E'.Fiber x))
    {v : E.Fiber x} (h : m.gramForm i b v = 0) (u : E'.Fiber x) : m.inner (i.app x u) v = 0 := by
  have h1 : m.innerForm v ∘ₗ i.app x = 0 := b.ext fun k =>
    m.inner_eq_zero_comm.1 (congrFun h k)
  exact m.inner_eq_zero_comm.1 (LinearMap.congr_fun h1 u)

theorem injective_gramForm_comp (hi : ∀ x, Injective (i.app x)) {n : ℕ} {x : X}
    (b : Module.Basis (Fin n) 𝕜 (E'.Fiber x)) : Injective (m.gramForm i b ∘ₗ i.app x) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h := m.eq_zero_of_inner_self (m.inner_eq_zero_of_gramForm i b hu u)
  exact hi x (h.trans (map_zero _).symm)

/-- On each fibre there is a linear map `Q : E_x → E'_x` such that `v - i (Q v)` is orthogonal to
the image of `E'_x`. -/
theorem exists_fiber_projection (hi : ∀ x, Injective (i.app x)) (x : X) :
    ∃ Q : E.Fiber x →ₗ[𝕜] E'.Fiber x, ∀ v u, m.inner (i.app x u) (v - i.app x (Q v)) = 0 := by
  let b := Module.finBasis 𝕜 (E'.Fiber x)
  let N : E'.Fiber x ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 (E'.Fiber x)) → 𝕜) :=
    .ofInjectiveOfFinrankEq (m.gramForm i b ∘ₗ i.app x) (m.injective_gramForm_comp i hi b)
      (Module.finrank_fin_fun 𝕜).symm
  refine ⟨N.symm.toLinearMap ∘ₗ m.gramForm i b, fun v => m.inner_eq_zero_of_gramForm i b ?_⟩
  rw [map_sub, sub_eq_zero]
  exact (N.apply_symm_apply (m.gramForm i b v)).symm

/-- **Orthogonal projections**: for a bundle map `i : E' → E` which is injective on the fibres, the
orthogonal projections of the fibres `E_x` onto the subspaces `i(E'_x)` form a continuous
endomorphism of `E`. -/
theorem exists_orthogonalProjection (hi : ∀ x, Injective (i.app x)) :
    ∃ p : Hom E E, (∀ x v, p.app x v ∈ LinearMap.range (i.app x)) ∧
      ∀ x u v, m.inner (i.app x u) (v - p.app x v) = 0 := by
  choose Q hQ using m.exists_fiber_projection i hi
  refine ⟨⟨fun x => i.app x ∘ₗ Q x, continuous_iff_continuousAt.2 fun e₀ => ?_⟩,
    fun x v => ⟨Q x v, rfl⟩, fun x u v => hQ x v u⟩
  obtain ⟨n, ψ, hψ⟩ := E'.exists_localFrame e₀.proj
  let b : ∀ x, Fin n → E'.Fiber x := fun x k => ψ.frame x (Pi.single k 1)
  have hbc : ∀ k, ContinuousOn (fun x => (⟨x, b x k⟩ : E'.Total)) ψ.base := fun k =>
    ψ.continuousOn_frame.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨hx, mem_univ _⟩
  -- the Gram matrices of the frame, and their inverses
  let N : X → (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) := fun x =>
    m.gramForm i (b x) ∘ₗ i.app x ∘ₗ ψ.frame x
  have hNinj : ∀ x ∈ ψ.base, Injective (N x) := fun x hx => by
    let b' : Module.Basis (Fin n) 𝕜 (E'.Fiber x) :=
      (Pi.basisFun 𝕜 (Fin n)).map (ψ.equivAt hx).symm
    have hb' : ⇑b' = b x := by
      ext1 k
      simp [b', b]
    have h1 := m.injective_gramForm_comp i hi b'
    rw [hb'] at h1
    exact h1.comp (ψ.equivAt hx).symm.injective
  have hN' : ∀ x, ∃ B : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜), x ∈ ψ.base →
      (∀ w, N x (B w) = w) ∧ ∀ w, B (N x w) = w := fun x => by
    by_cases hx : x ∈ ψ.base
    · let L := LinearEquiv.ofInjectiveEndo (N x) (hNinj x hx)
      exact ⟨L.symm, fun _ => ⟨L.apply_symm_apply, L.symm_apply_apply⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose B hB using hN'
  have hNc : ∀ w, ContinuousOn (fun x => N x w) ψ.base := fun w => by
    have h1 : ContinuousOn (fun x => (⟨x, ψ.frame x w⟩ : E'.Total)) ψ.base :=
      ψ.continuousOn_frame.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨hx, mem_univ _⟩
    exact continuousOn_pi.2 fun k => m.continuousOn_inner (r := id)
      (f := fun x => i.app x (b x k)) (g := fun x => i.app x (ψ.frame x w)) continuousOn_id
      (i.continuous.comp_continuousOn (hbc k)) (i.continuous.comp_continuousOn h1)
  have hBc := continuousOn_linear_inverse N B hNc (fun x hx => (hB x hx).1) fun x hx => (hB x hx).2
  have hform : ∀ x ∈ ψ.base, ∀ v, Q x v = ψ.frame x (B x (m.gramForm i (b x) v)) := by
    intro x hx v
    have h1 : N x (ψ.coord x (Q x v)) = m.gramForm i (b x) v := by
      change m.gramForm i (b x) (i.app x (ψ.frame x (ψ.coord x (Q x v)))) = _
      rw [ψ.frame_coord x hx, eq_comm, ← sub_eq_zero, ← map_sub]
      exact funext fun k => hQ x v (b x k)
    rw [← h1, (hB x hx).2, ψ.frame_coord x hx]
  have hG : ContinuousOn (fun e : E.Total => m.gramForm i (b e.proj) e.2)
      (π Unit E.Fiber ⁻¹' ψ.base) := by
    refine continuousOn_pi.2 fun k => ?_
    exact m.continuousOn_inner (r := fun e : E.Total => e.proj)
      (f := fun e => i.app e.proj (b e.proj k)) (g := fun e => e.2)
      E.continuous_proj.continuousOn (i.continuous.comp_continuousOn
        ((hbc k).comp E.continuous_proj.continuousOn fun e he => he)) continuousOn_id
  have hmain : ContinuousOn (fun e : E.Total => (⟨e.proj, i.app e.proj (Q e.proj e.2)⟩ : E.Total))
      (π Unit E.Fiber ⁻¹' ψ.base) := by
    refine ContinuousOn.congr (f := fun e : E.Total => i.total ⟨e.proj,
      ψ.frame e.proj (B e.proj (m.gramForm i (b e.proj) e.2))⟩) ?_ fun e he => ?_
    · refine i.continuous.comp_continuousOn (ψ.continuousOn_frame.comp
        (E.continuous_proj.continuousOn.prodMk ?_) fun e he => ⟨he, mem_univ _⟩)
      exact hBc.comp (E.continuous_proj.continuousOn.prodMk hG) fun e he => ⟨he, mem_univ _⟩
    · exact congrArg (fun v => i.total ⟨e.proj, v⟩) (hform e.proj he e.2)
  exact hmain.continuousAt ((ψ.isOpen_base.preimage E.continuous_proj).mem_nhds hψ)

end InnerProduct

end TopVectorBundle

/-! ### Invariant inner products -/

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **An invariant inner product** on a `G`-vector bundle `E` over `X`: a continuous inner product
on the fibres such that `⟨g v, g w⟩_{gx} = ⟨v, w⟩_x` for `g ∈ G` and `v, w ∈ E_x`; here `(v, w)` is
a point of `E ⊕ E` (tom Dieck, *Transformation Groups*, Exercise I.(9.10.2)). -/
structure InvariantInnerProduct (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) extends
    TopVectorBundle.InnerProduct E.toTopVectorBundle where
  inner_smul : ∀ (g : G) (e : (E.whitneySum E).Total),
    toInnerProduct.inner (show E.Fiber (g • e).proj × E.Fiber (g • e).proj from (g • e).2).1
        (show E.Fiber (g • e).proj × E.Fiber (g • e).proj from (g • e).2).2 =
      toInnerProduct.inner (show E.Fiber e.proj × E.Fiber e.proj from e.2).1
        (show E.Fiber e.proj × E.Fiber e.proj from e.2).2

namespace InvariantInnerProduct

variable {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (m : E.InvariantInnerProduct)

/-- The invariance, in terms of the linear maps of the fibres. -/
theorem inner_of_smul_eq {g : G} {x : X} {v w : E.Fiber x} {v' w' : E.Fiber (g • x)}
    (hv : g • (⟨x, v⟩ : E.Total) = ⟨g • x, v'⟩) (hw : g • (⟨x, w⟩ : E.Total) = ⟨g • x, w'⟩) :
    m.inner v' w' = m.inner v w := by
  have h1 : (g • ⟨x, (v, w)⟩ : (E.whitneySum E).Total) = ⟨g • x, (v', w')⟩ :=
    sum_ext rfl ((E.sumFst_smul E g _).trans hv) ((E.sumSnd_smul E g _).trans hw)
  have h2 := m.inner_smul g ⟨x, (v, w)⟩
  rw [h1] at h2
  exact h2

variable {E' E'' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} (i : E' ⟶ E)
  (hi : ∀ x, Injective (fiberMap i x))

/-- **The orthogonal projection** of `E` onto the image of the fibrewise injective morphism
`i : E' → E`. -/
def orthogonalProjection : E ⟶ E where
  toHom := (m.exists_orthogonalProjection (Hom.toHom i) hi).choose
  total_smul g e := by
    obtain ⟨h1, h2⟩ := (m.exists_orthogonalProjection (Hom.toHom i) hi).choose_spec
    generalize (m.exists_orthogonalProjection (Hom.toHom i) hi).choose = p at h1 h2
    obtain ⟨x, v⟩ := e
    obtain ⟨L, hL⟩ := E.linearEquivAt_smul g x
    obtain ⟨L', hL'⟩ := E'.linearEquivAt_smul g x
    have hi' : ∀ u, fiberMap i (g • x) (L' u) = L (fiberMap i x u) := fun u =>
      TotalSpace.mk_injective (F := Unit) (g • x)
        ((congrArg (total i) (hL' u)).symm.trans ((total_smul i g _).trans (hL _)))
    refine (congrArg p.total (hL v)).trans (Eq.trans ?_ (hL _).symm)
    refine congrArg (TotalSpace.mk (g • x)) ?_
    obtain ⟨a, ha⟩ := h1 (g • x) (L v)
    obtain ⟨b, hb⟩ := h1 x v
    have hb' : fiberMap i (g • x) (L' b) = L (p.app x v) := (hi' b).trans (congrArg L hb)
    -- the difference of both sides lies in the image and is orthogonal to it
    have h3 : ∀ u, m.inner (fiberMap i (g • x) u) (p.app (g • x) (L v) - L (p.app x v)) = 0 := by
      intro u
      obtain ⟨u, rfl⟩ := L'.surjective u
      have h4 : m.inner (fiberMap i (g • x) (L' u)) (L v - L (p.app x v)) = 0 := by
        rw [hi', ← map_sub, m.inner_of_smul_eq (hL _) (hL _)]
        exact h2 x u v
      have h5 : p.app (g • x) (L v) - L (p.app x v) =
          (L v - L (p.app x v)) - (L v - p.app (g • x) (L v)) := by abel
      have h6 : m.inner (fiberMap i (g • x) (L' u)) (L v - p.app (g • x) (L v)) = 0 :=
        h2 (g • x) (L' u) (L v)
      rw [h5, m.inner_sub_right, h4, h6, sub_zero]
    have h6 := h3 (a - L' b)
    rw [map_sub, hb', show fiberMap i (g • x) a = p.app (g • x) (L v) from ha] at h6
    exact sub_eq_zero.1 (m.eq_zero_of_inner_self h6)

theorem orthogonalProjection_mem (x : X) (v : E.Fiber x) :
    fiberMap (m.orthogonalProjection i hi) x v ∈ LinearMap.range (fiberMap i x) :=
  (m.exists_orthogonalProjection (Hom.toHom i) hi).choose_spec.1 x v

theorem inner_sub_orthogonalProjection (x : X) (u : E'.Fiber x) (v : E.Fiber x) :
    m.inner (fiberMap i x u) (v - fiberMap (m.orthogonalProjection i hi) x v) = 0 :=
  (m.exists_orthogonalProjection (Hom.toHom i) hi).choose_spec.2 x u v

/-- The orthogonal projection of `v` is the only vector `i u` such that `v - i u` is orthogonal to
the image of `E'`. -/
theorem orthogonalProjection_eq {x : X} {v : E.Fiber x} {u : E'.Fiber x}
    (h : ∀ u', m.inner (fiberMap i x u') (v - fiberMap i x u) = 0) :
    fiberMap (m.orthogonalProjection i hi) x v = fiberMap i x u := by
  obtain ⟨a, ha⟩ := m.orthogonalProjection_mem i hi x v
  rw [← ha]
  refine sub_eq_zero.1 (m.eq_zero_of_inner_self ?_)
  have h1 := m.inner_sub_orthogonalProjection i hi x (a - u) v
  rw [← ha] at h1
  rw [← map_sub]
  have h2 : fiberMap i x (a - u) = (v - fiberMap i x u) - (v - fiberMap i x a) := by
    rw [map_sub]
    abel
  refine (congrArg (m.inner _) h2).trans ?_
  rw [m.inner_sub_right, h, h1, sub_zero]

theorem orthogonalProjection_apply_image (x : X) (u : E'.Fiber x) :
    fiberMap (m.orthogonalProjection i hi) x (fiberMap i x u) = fiberMap i x u :=
  m.orthogonalProjection_eq i hi fun u' => by rw [sub_self, m.inner_zero_right]

theorem orthogonalProjection_idempotent :
    m.orthogonalProjection i hi ≫ m.orthogonalProjection i hi = m.orthogonalProjection i hi :=
  hom_ext_fiberMap fun x v => by
    rw [fiberMap_comp]
    obtain ⟨a, ha⟩ := m.orthogonalProjection_mem i hi x v
    rw [← ha, orthogonalProjection_apply_image]

/-- **The orthogonal complement** of the image of a fibrewise injective morphism `i : E' → E`, a
`G`-subbundle of `E` (tom Dieck, *Transformation Groups*, Exercise I.(9.10.2)). -/
def orthogonalComplement : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  rangeBundle (subHom (𝟙 E) (m.orthogonalProjection i hi))
    (subHom_idempotent _ (m.orthogonalProjection_idempotent i hi))

/-- The inclusion of the orthogonal complement. -/
def complementIncl : m.orthogonalComplement i hi ⟶ E :=
  rangeBundleIncl _ _

theorem isEmbedding_complementIncl : IsEmbedding (total (m.complementIncl i hi)) :=
  isEmbedding_rangeBundleIncl _ _

theorem injective_fiberMap_complementIncl (x : X) :
    Injective (fiberMap (m.complementIncl i hi) x) :=
  injective_fiberMap_rangeBundleIncl _ _ x

/-- The fibre of the orthogonal complement over `x` is the orthogonal complement of the image of
`E'_x` in `E_x`. -/
theorem mem_range_complementIncl {x : X} {v : E.Fiber x} :
    v ∈ LinearMap.range (fiberMap (m.complementIncl i hi) x) ↔
      ∀ u, m.inner (fiberMap i x u) v = 0 := by
  have h0 : LinearMap.range (fiberMap (m.complementIncl i hi) x) =
      LinearMap.range (fiberMap (subHom (𝟙 E) (m.orthogonalProjection i hi)) x) :=
    range_fiberMap_rangeBundleIncl _ _ x
  rw [h0]
  constructor
  · rintro ⟨v, rfl⟩ u
    rw [fiberMap_subHom]
    exact m.inner_sub_orthogonalProjection i hi x u v
  · refine fun h => ⟨v, ?_⟩
    rw [fiberMap_subHom, fiberMap_id, m.orthogonalProjection_eq i hi (u := 0), map_zero, sub_zero]
    simpa using h

/-- **Orthogonal complements are complements**: `E' ⊕ E'^⊥ ≅ E`, by `(u, v) ↦ i u + v`. -/
def complementIso : E'.whitneySum (m.orthogonalComplement i hi) ≅ E :=
  whitneySumIso i (m.complementIncl i hi) fun x => by
    have hperp : ∀ (b : (m.orthogonalComplement i hi).Fiber x) u,
        m.inner (fiberMap i x u) (fiberMap (m.complementIncl i hi) x b) = 0 := fun b =>
      (m.mem_range_complementIncl i hi).1 (LinearMap.mem_range_self _ b)
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h0 : fiberMap i x a + fiberMap (m.complementIncl i hi) x b =
        fiberMap i x a' + fiberMap (m.complementIncl i hi) x b' := h
      have h1 : fiberMap i x (a - a') = fiberMap (m.complementIncl i hi) x (b' - b) := by
        rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, h0, add_comm]
      have h2 : a - a' = 0 := hi x (by
        rw [map_zero]
        exact m.eq_zero_of_inner_self ((congrArg (m.inner _) h1).trans (hperp _ _)))
      obtain rfl : a = a' := sub_eq_zero.1 h2
      exact Prod.ext rfl (m.injective_fiberMap_complementIncl i hi x (add_left_cancel h0))
    · intro v
      obtain ⟨a, ha⟩ := m.orthogonalProjection_mem i hi x v
      obtain ⟨b, hb⟩ := (m.mem_range_complementIncl i hi).2 fun u =>
        m.inner_sub_orthogonalProjection i hi x u v
      refine ⟨(a, b), ?_⟩
      change fiberMap i x a + fiberMap (m.complementIncl i hi) x b = v
      rw [ha, hb, add_sub_cancel]

theorem fiberMap_complementIso (x : X) (p : E'.Fiber x × (m.orthogonalComplement i hi).Fiber x) :
    fiberMap (m.complementIso i hi).hom x p =
      fiberMap i x p.1 + fiberMap (m.complementIncl i hi) x p.2 :=
  fiberMap_whitneySumDesc i (m.complementIncl i hi) x p

include m hi in
/-- **Short exact sequences split** (tom Dieck, *Transformation Groups*, Exercise I.(9.10.2)). Let
`0 → E' → E → E'' → 0` be a sequence of `G`-vector bundles which is exact on each fibre, and let `E`
have an invariant inner product. Then `q : E → E''` has a section `s`, and `E' ⊕ E'' ≅ E` by
`(u, v) ↦ i u + s v`. -/
theorem exists_section (q : E ⟶ E'') (hq : ∀ x, Surjective (fiberMap q x))
    (hiq : ∀ x, LinearMap.range (fiberMap i x) = LinearMap.ker (fiberMap q x)) :
    ∃ (s : E'' ⟶ E) (φ : E'.whitneySum E'' ≅ E), s ≫ q = 𝟙 E'' ∧
      ∀ x (p : E'.Fiber x × E''.Fiber x),
        fiberMap φ.hom x p = fiberMap i x p.1 + fiberMap s x p.2 := by
  have hqi : ∀ x u, fiberMap q x (fiberMap i x u) = 0 := fun x u =>
    LinearMap.mem_ker.1 (hiq x ▸ LinearMap.mem_range_self _ u)
  have hbij : ∀ x, Bijective (fiberMap (m.complementIncl i hi ≫ q) x) := by
    intro x
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
      rw [fiberMap_comp] at hb
      obtain ⟨u, hu⟩ : fiberMap (m.complementIncl i hi) x b ∈ LinearMap.range (fiberMap i x) :=
        hiq x ▸ LinearMap.mem_ker.2 hb
      have h1 := (m.mem_range_complementIncl i hi).1 (LinearMap.mem_range_self _ b) u
      rw [hu] at h1
      exact m.injective_fiberMap_complementIncl i hi x
        ((m.eq_zero_of_inner_self h1).trans (map_zero _).symm)
    · intro c
      obtain ⟨v, rfl⟩ := hq x c
      obtain ⟨⟨a, b⟩, hab⟩ :=
        (bijective_fiberMap_iff.2 (linearEquivAt_iso (m.complementIso i hi) x)).2 v
      refine ⟨b, ?_⟩
      rw [← hab]
      refine Eq.trans ?_ (congrArg (fiberMap q x) (m.fiberMap_complementIso i hi x (a, b))).symm
      rw [map_add, hqi, zero_add, fiberMap_comp]
  let e := isoOfBijective (m.complementIncl i hi ≫ q) hbij
  have hs : (e.inv ≫ m.complementIncl i hi) ≫ q = 𝟙 E'' := by
    rw [Category.assoc]
    exact e.inv_hom_id
  have hsq : ∀ x v, fiberMap q x (fiberMap (e.inv ≫ m.complementIncl i hi) x v) = v := fun x v => by
    rw [← fiberMap_comp, hs, fiberMap_id]
  refine ⟨e.inv ≫ m.complementIncl i hi, whitneySumIso i (e.inv ≫ m.complementIncl i hi)
    fun x => ⟨?_, fun v => ?_⟩, hs, fun x p => fiberMap_whitneySumDesc _ _ x p⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h0 : fiberMap i x a + fiberMap (e.inv ≫ m.complementIncl i hi) x b =
      fiberMap i x a' + fiberMap (e.inv ≫ m.complementIncl i hi) x b' := h
    have h1 := congrArg (fiberMap q x) h0
    rw [map_add, map_add, hqi, hqi, zero_add, zero_add, hsq, hsq] at h1
    subst h1
    exact Prod.ext (hi x (add_right_cancel h0)) rfl
  · obtain ⟨u, hu⟩ : v - fiberMap (e.inv ≫ m.complementIncl i hi) x (fiberMap q x v) ∈
        LinearMap.range (fiberMap i x) := by
      rw [hiq, LinearMap.mem_ker, map_sub, hsq, sub_self]
    refine ⟨(u, fiberMap q x v), ?_⟩
    change fiberMap i x u + _ = v
    rw [hu, sub_add_cancel]

end InvariantInnerProduct

end EquivariantVectorBundle

end TopComb
