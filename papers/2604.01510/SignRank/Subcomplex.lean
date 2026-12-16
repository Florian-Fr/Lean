module

public import SignRank.GHD
public import SignRank.Background

@[expose] public section

/-!
# The subcomplex `VR^t(Q_n, k)`: Lemma 22

Section 4.2 of arXiv:2604.01510, the proof of Lemma 22 as printed:

* `vrT n k t`: `VR^t(Q_n, k)`, the faces of `VR(Q_n, k)` whose vertices lie in a `t`-dimensional
  face of the cube; a subcomplex (`vrT_le`) invariant under the complement
  (`image_compl_mem_vrT`), which acts freely on its realization (`vrTAction`, `vrTAction_ne`).
* Step 1: the cover `cover n k t` of `VR^t(Q_n, k)` by the full subcomplexes `U(F)` of
  `VR(Q_n, k)` on the vertices of the `t`-faces `F`. A nonempty intersection of members is the full
  subcomplex on the vertices of a face of dimension at most `t` (`meetFace`, `biInf_cover`), hence
  `(t - 1)`-connected for `t = tOf k` by the argument of Claim 23 (`connGE_biInf_cover`).
* Step 2: the nerve of the cover is `(t - 1)`-connected (`connGE_nerve_cover`). It is the nerve of
  the cover of `kT n t` (the complex on `{0, 1}ⁿ` whose faces are the sets of vertices of `t`-faces)
  by the full simplices on the vertex sets of the `t`-faces (`nerve_cover_eq`), a good cover, so by
  the nerve lemma (Lemma 13) it is homotopy equivalent to `kT n t`. In place of the paper's cover
  of the skeleton `(H_n)^{(t)}` by its `t`-faces, `kT n t` is compared directly with the
  `t`-skeleton of the cube `[-1, 1]ⁿ` (`kTHomotopyEquiv`): one way by the affine map on simplices,
  the other by the equivariant carrier extension over the skeleton with the simplices on the
  vertices of the faces as carriers, with straight-line homotopies in the simplices and in the
  faces. The skeleton is `(t - 1)`-connected by Lemma 18.
* Step 3: Björner's connectivity nerve lemma (Lemma 14) gives `connGE_vrT`: `VR^t(Q_n, k)` is
  `(t - 1)`-connected.
* `lemma_22` (Lemma 22): for `k < n/2` there is a `(t - 1)`-connected free `ℤ₂`-complex, with
  `t - 1 ≥ 2k − 2 − 4√(2k log 2k) = (1 − o_k(1))·2k`, with an equivariant embedding into
  `VR(Q_n, k)`; `lemma_22_vrT` names it: `VR^t(Q_n, k)` with `t = tOf k`.
-/

noncomputable section
open Finset Real

namespace SignRank
open TopComb TopComb.Polytope TopComb.Polytope.CubeFace TopComb.HammingVR
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

variable {n k t : ℕ}

/-! ### The complement on complexes of words -/

section Compl

variable {K : AbstractSimplicialComplex (Fin n → Bool)}

/-- The complement `x ↦ x̄` as a simplicial map of a complex on `{0, 1}ⁿ` closed under it. -/
def complMap (K : AbstractSimplicialComplex (Fin n → Bool))
    (hK : ∀ s ∈ K, s.image (HammingVR.compl n) ∈ K) :
    SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex where
  toFun := HammingVR.compl n
  map_face' _ hs := hK _ hs

/-- The involution of the realization induced by the complement. -/
def complAction (K : AbstractSimplicialComplex (Fin n → Bool))
    (hK : ∀ s ∈ K, s.image (HammingVR.compl n) ∈ K) : C(K.Realization, K.Realization) :=
  (complMap K hK).realizationMap

theorem complAction_apply (hK : ∀ s ∈ K, s.image (HammingVR.compl n) ∈ K) (y : K.Realization)
    (v : Fin n → Bool) : (complAction K hK y).1 v = y.1 (HammingVR.compl n v) := by
  change ((complMap K hK).realizationMap y).1 v = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  have hv : v = HammingVR.compl n (HammingVR.compl n v) := funext fun j => by simp
  conv_lhs => rw [hv]
  exact Finsupp.mapDomain_apply_of_injective (HammingVR.compl n).injective y.1 _

theorem complAction_involutive (hK : ∀ s ∈ K, s.image (HammingVR.compl n) ∈ K) :
    Function.Involutive (complAction K hK) := fun y => Subtype.ext <| Finsupp.ext fun v => by
  rw [complAction_apply, complAction_apply]
  congr 1
  funext j
  simp

theorem support_complAction (hK : ∀ s ∈ K, s.image (HammingVR.compl n) ∈ K)
    (y : K.Realization) :
    (complAction K hK y).1.support = y.1.support.image (HammingVR.compl n) := by
  change ((complMap K hK).realizationMap y).1.support = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  change (Finsupp.mapDomain (HammingVR.compl n) y.1).support = _
  rw [Finsupp.mapDomain_support_of_injective (HammingVR.compl n).injective]

end Compl

private theorem realization_sum {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V}
    (y : K.Realization) : ∑ v, y.1 v = 1 := by
  classical
  obtain ⟨σ, -, hy⟩ := AbstractSimplicialComplex.mem_realization_iff.1 y.2
  rw [Finset.coe_image] at hy
  have h := (AbstractSimplicialComplex.mem_standardSimplex_iff.1 hy).2.1
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

/-! ### The complex `VR^t(Q_n, k)` -/

/-- `VR^t(Q_n, k)` of the proof of Lemma 22: the faces of `VR(Q_n, k)` whose vertices lie in a
`t`-dimensional face of the cube. -/
def vrT (n k t : ℕ) (ht : t ≤ n) : AbstractSimplicialComplex (Fin n → Bool) where
  faces := {s | s ∈ vr n k ∧ ∃ F : CubeFace n, F.dim = t ∧ s ⊆ vertices F}
  isRelLowerSet_faces := by
    rintro s ⟨hs, F, hF, hsF⟩
    exact ⟨((vr n k).isRelLowerSet_faces hs).1, fun u hu hune =>
      ⟨((vr n k).isRelLowerSet_faces hs).2 hu hune, F, hF, hu.trans hsF⟩⟩
  singleton_mem x := by
    obtain ⟨F, hF, hd⟩ := exists_le_dim_eq (pointFace x) (by rw [dim_pointFace]; omega) ht
    exact ⟨(vr n k).singleton_mem x, F, hd,
      Finset.singleton_subset_iff.2 (vertices_mono hF (mem_vertices_pointFace x))⟩

theorem mem_vrT {ht : t ≤ n} {s : Finset (Fin n → Bool)} :
    s ∈ vrT n k t ht ↔ s ∈ vr n k ∧ ∃ F : CubeFace n, F.dim = t ∧ s ⊆ vertices F :=
  Iff.rfl

/-- `VR^t(Q_n, k)` is a subcomplex of `VR(Q_n, k)`. -/
theorem vrT_le (ht : t ≤ n) : vrT n k t ht ≤ vr n k := fun _ hs => hs.1

/-- `VR^t(Q_n, k)` is invariant under the complement. -/
theorem image_compl_mem_vrT {ht : t ≤ n} {s : Finset (Fin n → Bool)} (hs : s ∈ vrT n k t ht) :
    s.image (HammingVR.compl n) ∈ vrT n k t ht := by
  obtain ⟨hs, F, hF, hsF⟩ := hs
  refine ⟨mem_vr.2 ⟨(mem_vr.1 hs).1.image _, fun a ha b hb => ?_⟩, -F, by rw [dim_neg, hF],
    fun y hy => ?_⟩
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [hammingDist_compl]
    exact (mem_vr.1 hs).2 a' ha' b' hb'
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact compl_mem_vertices_neg (hsF hx)

/-- For `k < n` the complement moves every face of `VR(Q_n, k)`: a face never contains a word and
its complement, which are at distance `n`. -/
theorem image_compl_ne_of_mem_vr (hk : k < n) {s : Finset (Fin n → Bool)} (hs : s ∈ vr n k) :
    s.image (HammingVR.compl n) ≠ s := by
  intro h
  obtain ⟨x, hx⟩ := (mem_vr.1 hs).1
  have hx' : HammingVR.compl n x ∈ s := h ▸ Finset.mem_image_of_mem _ hx
  have hd := (mem_vr.1 hs).2 x hx _ hx'
  rw [hammingDist_self_compl] at hd
  omega

/-- The involution of `|VR^t(Q_n, k)|` induced by the complement. -/
def vrTAction (n k t : ℕ) (ht : t ≤ n) :
    C((vrT n k t ht).Realization, (vrT n k t ht).Realization) :=
  complAction (vrT n k t ht) fun _ hs => image_compl_mem_vrT hs

theorem vrTAction_involutive (ht : t ≤ n) : Function.Involutive (vrTAction n k t ht) :=
  complAction_involutive _

/-- For `k < n` the involution of `|VR^t(Q_n, k)|` is free: a face never contains a word and its
complement, which are at distance `n`. -/
theorem vrTAction_ne (hk : k < n) (ht : t ≤ n) (y : (vrT n k t ht).Realization) :
    vrTAction n k t ht y ≠ y := by
  intro hy
  obtain ⟨x, hx⟩ := (mem_vr.1 (AbstractSimplicialComplex.support_mem _ y).1).1
  have hx' : HammingVR.compl n x ∈ y.1.support := by
    rw [Finsupp.mem_support_iff] at hx ⊢
    have := complAction_apply (K := vrT n k t ht) (fun _ hs => image_compl_mem_vrT hs) y x
    change (vrTAction n k t ht y).1 x = _ at this
    rw [hy] at this
    rw [← this]
    exact hx
  have hd := (mem_vr.1 (AbstractSimplicialComplex.support_mem _ y).1).2 x hx _ hx'
  rw [hammingDist_self_compl] at hd
  omega

/-- The inclusion `|VR^t(Q_n, k)| → |VR(Q_n, k)|`. -/
def vrTIncl (n k t : ℕ) (ht : t ≤ n) : C((vrT n k t ht).Realization, (vr n k).Realization) :=
  ⟨AbstractSimplicialComplex.realizationMap (vrT_le ht),
    AbstractSimplicialComplex.continuous_realizationMap _⟩

/-- The inclusion is a closed embedding. -/
theorem isClosedEmbedding_vrTIncl (ht : t ≤ n) : Topology.IsClosedEmbedding (vrTIncl n k t ht) := by
  have : CompactSpace (vrT n k t ht).Realization :=
    (compactSpace_realization_iff_finite _).2 inferInstance
  exact (vrTIncl n k t ht).continuous.isClosedEmbedding
    (AbstractSimplicialComplex.realizationMap_injective _)

/-- The inclusion is equivariant. -/
theorem vrTIncl_action (hk : k < n) (ht : t ≤ n) (y : (vrT n k t ht).Realization) :
    vrTIncl n k t ht (vrTAction n k t ht y) = vrAction hk (vrTIncl n k t ht y) := by
  apply Subtype.ext
  refine Finsupp.ext fun v => ?_
  have h₁ : ((vrTIncl n k t ht (vrTAction n k t ht y)).1 : _ →₀ ℝ) =
      (vrTAction n k t ht y).1 := AbstractSimplicialComplex.realizationMap_val _ _
  have h₂ : ((vrTIncl n k t ht y).1 : _ →₀ ℝ) = y.1 :=
    AbstractSimplicialComplex.realizationMap_val _ _
  rw [h₁, vrAction_apply, h₂]
  exact complAction_apply _ y v

/-! ### The complex `K_t` of the vertex sets of `t`-faces -/

/-- The complex on `{0, 1}ⁿ` whose faces are the nonempty sets of vertices of a `t`-face of the
cube. -/
def kT (n t : ℕ) (ht : t ≤ n) : AbstractSimplicialComplex (Fin n → Bool) where
  faces := {s | s.Nonempty ∧ ∃ F : CubeFace n, F.dim = t ∧ s ⊆ vertices F}
  isRelLowerSet_faces := by
    rintro s ⟨hne, F, hF, hsF⟩
    exact ⟨hne, fun u hu hune => ⟨hune, F, hF, hu.trans hsF⟩⟩
  singleton_mem x := by
    obtain ⟨F, hF, hd⟩ := exists_le_dim_eq (pointFace x) (by rw [dim_pointFace]; omega) ht
    exact ⟨Finset.singleton_nonempty x, F, hd,
      Finset.singleton_subset_iff.2 (vertices_mono hF (mem_vertices_pointFace x))⟩

theorem image_compl_mem_kT {ht : t ≤ n} {s : Finset (Fin n → Bool)} (hs : s ∈ kT n t ht) :
    s.image (HammingVR.compl n) ∈ kT n t ht := by
  obtain ⟨hne, F, hF, hsF⟩ := hs
  refine ⟨hne.image _, -F, by rw [dim_neg, hF], fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact compl_mem_vertices_neg (hsF hx)

/-- The full simplex on the vertices of a face of dimension at most `t` lies in `K_t`. -/
theorem simplex_vertices_le_kT (ht : t ≤ n) {F : CubeFace n} (hF : F.dim ≤ t) :
    PreAbstractSimplicialComplex.simplex (vertices F) ≤
      (kT n t ht).toPreAbstractSimplicialComplex := by
  obtain ⟨G, hFG, hG⟩ := exists_le_dim_eq F hF ht
  intro s hs
  obtain ⟨hne, hsub⟩ := mem_simplex.1 hs
  exact ⟨hne, G, hG, hsub.trans (vertices_mono hFG)⟩

/-- The point `∑ y(v) · toCube v` of the cube, for `y` in a realization on `{0, 1}ⁿ`, lies in the
face `F` if the support of `y` consists of vertices of `F`. -/
theorem sum_smul_toCube_mem {K : AbstractSimplicialComplex (Fin n → Bool)} (y : K.Realization)
    {F : CubeFace n} (hF : y.1.support ⊆ vertices F) :
    ∑ v, y.1 v • toCube v ∈ F.toSet := by
  classical
  have hsum : ∀ g : (Fin n → Bool) → (Fin n → ℝ), ∑ v ∈ y.1.support, y.1 v • g v =
      ∑ v, y.1 v • g v := fun g =>
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
      rw [Finsupp.notMem_support_iff.1 hv, zero_smul]
  rw [← hsum]
  refine (convex_toSet F).sum_mem (fun v _ => AbstractSimplicialComplex.Realization.nonneg _ y v)
    ?_ fun v hv => toCube_mem_toSet_iff.2 (hF hv)
  rw [Finset.sum_subset (Finset.subset_univ _) fun v _ hv => Finsupp.notMem_support_iff.1 hv,
    realization_sum]

theorem sum_smul_toCube_mem_skeleton (ht : t ≤ n) (y : (kT n t ht).Realization) :
    ∑ v, y.1 v • toCube v ∈ skeleton (cube n) t := by
  obtain ⟨_, F, hF, hsub⟩ := AbstractSimplicialComplex.support_mem _ y
  exact toSet_subset_skeleton_cube hF.le (sum_smul_toCube_mem y hsub)

/-- The map `|K_t| → (H_n)^{(t)}`, affine on simplices, sending a word `x` to the vertex
`toCube x` of the cube `[-1, 1]ⁿ`. -/
def kTToSkel (ht : t ≤ n) : C((kT n t ht).Realization, skeleton (cube n) t) where
  toFun y := ⟨∑ v, y.1 v • toCube v, sum_smul_toCube_mem_skeleton ht y⟩
  continuous_toFun := (continuous_finsetSum _ fun v _ => ((continuous_apply v).comp
    (continuous_realization_coe _)).smul continuous_const).subtype_mk _

/-- A map `(H_n)^{(t)} → |K_t|` sending each face `F` of the cube into the simplex on the vertices
of `F`, from the equivariant carrier extension. -/
theorem exists_skelToKT (ht : t < n) : ∃ f : C(skeleton (cube n) t, (kT n t ht.le).Realization),
    ∀ (F : CubeFace n) (x : skeleton (cube n) t), x.1 ∈ F.toSet →
      (f x).1.support ⊆ vertices F := by
  classical
  have hK : ∀ s ∈ kT n t ht.le, s.image (HammingVR.compl n) ∈ kT n t ht.le :=
    fun _ hs => image_compl_mem_kT hs
  obtain ⟨f, -, hf⟩ := exists_equivariant_map_cubeSkeleton (complAction _ hK).continuous
    (complAction_involutive hK) ht
    (fun F => poly (kT n t ht.le) (PreAbstractSimplicialComplex.simplex (vertices F)))
    (fun F G hFG => poly_mono _ fun s hs =>
      mem_simplex.2 ⟨(mem_simplex.1 hs).1, (mem_simplex.1 hs).2.trans (vertices_mono hFG)⟩)
    (fun F => by
      rintro _ ⟨y, hy, rfl⟩
      change (complAction _ hK y).1.support ∈ PreAbstractSimplicialComplex.simplex (vertices (-F))
      rw [support_complAction]
      obtain ⟨hne, hsub⟩ := mem_simplex.1 hy
      refine mem_simplex.2 ⟨hne.image _, fun z hz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact compl_mem_vertices_neg (hsub hx))
    (fun F hF m _ => isConnBelow_poly_of_isCone _ (simplex_vertices_le_kT ht.le hF)
      (isCone_simplex (baseVertex_mem F)) m)
  exact ⟨f, fun F x hx => (mem_simplex.1 (hf F x hx)).2⟩

/-- **`K_t` is homotopy equivalent to the `t`-skeleton of the cube** `[-1, 1]ⁿ`, for `t < n`. -/
def kTHomotopyEquiv (ht : t < n) : (kT n t ht.le).Realization ≃ₕ skeleton (cube n) t where
  toFun := kTToSkel ht.le
  invFun := (exists_skelToKT ht).choose
  left_inv := by
    refine Nerve.homotopic_of_forall_support_subset _ _ fun σ => ?_
    obtain ⟨-, F, hF, hsub⟩ := σ.2
    refine ⟨vertices F, ⟨⟨_, baseVertex_mem F⟩, F, hF, subset_rfl⟩, fun x => ?_⟩
    have hx : (faceInclusion _ σ x).1.support ⊆ vertices F := by
      rw [faceInclusion_val]
      exact (StandardSimplex.support_subset x).trans hsub
    refine ⟨(exists_skelToKT ht).choose_spec F _ ?_, hx⟩
    exact sum_smul_toCube_mem _ hx
  right_inv := by
    refine ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • ((kTToSkel ht.le
        ((exists_skelToKT ht).choose p.2)) : Fin n → ℝ) + (p.1 : ℝ) • (p.2 : Fin n → ℝ), ?_⟩
              continuous_toFun := ?_
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · obtain ⟨F, hF, hxF⟩ := mem_skeleton_cube_iff_exists.1 p.2.2
      refine toSet_subset_skeleton_cube hF ((convex_toSet F) ?_ hxF
        (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _))
      exact sum_smul_toCube_mem _ ((exists_skelToKT ht).choose_spec F _ hxF)
    · refine Continuous.subtype_mk (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp
        ((kTToSkel ht.le).continuous.comp ((exists_skelToKT ht).choose.continuous.comp
          continuous_snd)))).add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))) _
    · apply Subtype.ext
      simp
    · apply Subtype.ext
      simp

/-- `K_t` is `(t - 1)`-connected (Lemma 18). -/
theorem connGE_kT (ht : t < n) : ConnGE (kT n t ht.le).Realization ((t : ℤ) - 1) :=
  (connGE_congr (kTHomotopyEquiv ht)).2 (lemma_18_cube n t)

/-! ### Step 1: the cover and its intersections -/

/-- The `t`-dimensional faces of the cube, the index set of the cover. -/
abbrev TFace (n t : ℕ) : Type := {F : CubeFace n // F.dim = t}

/-- The member `U(F) = VR(Q_n, k)|_F` of the cover of `VR^t(Q_n, k)`: the full subcomplex of
`VR(Q_n, k)` on the vertices of the `t`-face `F`. -/
def cover (n k t : ℕ) (F : TFace n t) : PreAbstractSimplicialComplex (Fin n → Bool) :=
  CliqueConn.cliqueCx (graph n k) ↑(vertices F.1)

theorem singleton_mem_cover (F : TFace n t) {x : Fin n → Bool} (hx : x ∈ vertices F.1) :
    {x} ∈ cover n k t F :=
  ⟨Finset.singleton_nonempty x, by simpa using hx, by
    rw [Finset.coe_singleton]
    exact SimpleGraph.isClique_singleton x⟩

theorem cover_nonempty (F : TFace n t) : (cover n k t F).faces.Nonempty :=
  ⟨_, singleton_mem_cover F (baseVertex_mem F.1)⟩

theorem cover_le (ht : t ≤ n) (F : TFace n t) :
    cover n k t F ≤ (vrT n k t ht).toPreAbstractSimplicialComplex := by
  intro s hs
  obtain ⟨hne, hsub, hc⟩ := hs
  exact ⟨mem_vr.2 ⟨hne, isClique_graph_iff.1 hc⟩, F.1, F.2, fun x hx => hsub hx⟩

/-- The `U(F)` cover `VR^t(Q_n, k)`. -/
theorem exists_mem_cover {ht : t ≤ n} {s : Finset (Fin n → Bool)} (hs : s ∈ vrT n k t ht) :
    ∃ F, s ∈ cover n k t F := by
  obtain ⟨hs, F, hF, hsF⟩ := hs
  exact ⟨⟨F, hF⟩, (mem_vr.1 hs).1, fun x hx => hsF hx,
    isClique_graph_iff.2 (mem_vr.1 hs).2⟩

/-- A face of the nerve of the cover has a common vertex. -/
theorem exists_common_vertex {τ : Finset (TFace n t)}
    (hτ : τ ∈ nerve (fun F => (cover n k t F).faces) cover_nonempty) :
    ∃ x, ∀ F ∈ τ, x ∈ vertices F.1 := by
  obtain ⟨hne, σ, hσ⟩ := AbstractSimplicialComplex.mem_nerve_iff.1 hτ
  obtain ⟨F₀, hF₀⟩ := hne
  have hσ' : ∀ F ∈ τ, σ ∈ cover n k t F := fun F hF => Set.mem_iInter₂.1 hσ F hF
  obtain ⟨x, hx⟩ := (hσ' F₀ hF₀).1
  exact ⟨x, fun F hF => (hσ' F hF).2.1 hx⟩

/-- **`U(F₀) ∩ ⋯ ∩ U(F_s) = VR(Q_n, k)|_{F'}`** with `F' = F₀ ∩ ⋯ ∩ F_s`, a face of dimension
at most `t`, if the faces have a common vertex `x`. -/
theorem biInf_cover {τ : Finset (TFace n t)} (hτ : τ.Nonempty) {x : Fin n → Bool}
    (hx : ∀ F ∈ τ, x ∈ vertices F.1) :
    (⨅ F ∈ τ, cover n k t F) =
      CliqueConn.cliqueCx (graph n k) ↑(vertices (meetFace τ (fun F => F.1) x)) := by
  refine SetLike.ext fun s => ?_
  rw [Nerve.mem_iInf_finset, CliqueConn.mem_cliqueCx]
  obtain ⟨F₀, hF₀⟩ := hτ
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun y hy => (mem_vertices_meetFace hx).2 fun F hF => (h F hF).2.1 hy,
      (h F₀ hF₀).2.2⟩
  · rintro ⟨hne, hsub, hc⟩
    exact ⟨hne, fun F hF => ⟨hne, fun y hy => (mem_vertices_meetFace hx).1 (hsub hy) F hF, hc⟩⟩

/-- The carriers of the faces of dimension at most `t = tOf k` are `(t - 1)`-connected: this is
the argument of Claim 23 (`sub_one_le_ceil`) for the face. -/
theorem connGE_carrier_tOf_sub_one (hk : k < n) {G : CubeFace n} (hG : G.dim ≤ tOf k) :
    ConnGE (HammingVR.carrier hk G) ((tOf k : ℤ) - 1) := by
  rcases le_or_gt G.dim k with h | h
  · exact HammingVR.connGE_carrier_of_dim_le hk h _
  · have hk0 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      have := tOf_le 0
      omega
    have ht0 : tOf k ≠ 0 := by omega
    exact (HammingVR.connGE_carrier hk h).mono
      (sub_one_le_ceil (by omega) (tOf_spec ht0) h hG)

/-- **Step 1** of the proof of Lemma 22: every nonempty intersection of members of the cover is
`(t - 1)`-connected, `t = tOf k`. -/
theorem connGE_biInf_cover (h : 2 * k < n) {τ : Finset (TFace n (tOf k))}
    (hτ : τ ∈ nerve (fun F => (cover n k (tOf k) F).faces) cover_nonempty) :
    ConnGE (Nerve.Poly (⨅ F ∈ τ, cover n k (tOf k) F)) ((tOf k : ℤ) - 1) := by
  have hk := lt_of_two_mul_lt h
  obtain ⟨x, hx⟩ := exists_common_vertex hτ
  have hne := (AbstractSimplicialComplex.mem_nerve_iff.1 hτ).1
  obtain ⟨F₀, hF₀⟩ := hne
  rw [biInf_cover ⟨F₀, hF₀⟩ hx]
  have hG : (meetFace τ (fun F => F.1) x).dim ≤ tOf k :=
    (dim_meetFace_le x hF₀).trans F₀.2.le
  exact (connGE_carrier_tOf_sub_one hk hG).of_homeomorph
    (Nerve.polyHomeomorph _ (cliqueCx_le_complex hk _))

/-! ### Step 2: the nerve of the cover -/

/-- The cover of `K_t` by the full simplices on the vertices of the `t`-faces. -/
def simplexCover (n t : ℕ) (F : TFace n t) : PreAbstractSimplicialComplex (Fin n → Bool) :=
  PreAbstractSimplicialComplex.simplex (vertices F.1)

theorem simplexCover_nonempty (F : TFace n t) : (simplexCover n t F).faces.Nonempty :=
  ⟨{baseVertex F.1}, mem_simplex.2 ⟨Finset.singleton_nonempty _,
    Finset.singleton_subset_iff.2 (baseVertex_mem F.1)⟩⟩

/-- The nerve of the cover of `VR^t(Q_n, k)` by the `U(F)` is the nerve of the cover of `K_t` by
the simplices on the vertex sets of the `t`-faces: both have a face for every set of `t`-faces
with a common vertex. -/
theorem nerve_cover_eq :
    nerve (fun F => (cover n k t F).faces) cover_nonempty =
      nerve (fun F => (simplexCover n t F).faces) simplexCover_nonempty := by
  refine SetLike.ext fun τ => ?_
  rw [AbstractSimplicialComplex.mem_nerve_iff, AbstractSimplicialComplex.mem_nerve_iff]
  refine and_congr_right fun _ => ⟨fun ⟨σ, hσ⟩ => ⟨σ, Set.mem_iInter₂.2 fun F hF => ?_⟩,
    fun ⟨σ, hσ⟩ => ?_⟩
  · obtain ⟨hne, hsub, -⟩ := Set.mem_iInter₂.1 hσ F hF
    exact mem_simplex.2 ⟨hne, fun y hy => hsub hy⟩
  · have hσ' : ∀ F ∈ τ, σ ∈ simplexCover n t F := fun F hF => Set.mem_iInter₂.1 hσ F hF
    by_cases hτ : τ.Nonempty
    · obtain ⟨F₀, hF₀⟩ := hτ
      obtain ⟨x, hx⟩ := (mem_simplex.1 (hσ' F₀ hF₀)).1
      exact ⟨{x}, Set.mem_iInter₂.2 fun F hF =>
        singleton_mem_cover F ((mem_simplex.1 (hσ' F hF)).2 hx)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hτ
      subst hτ
      exact ⟨{baseVertex (pointFace (fun _ => true))}, by simp⟩

/-- **Step 2** of the proof of Lemma 22: the nerve of the cover is `(t - 1)`-connected. By the
nerve lemma (Lemma 13) it is homotopy equivalent to `K_t`, which is homotopy equivalent to the
`t`-skeleton of the cube (Lemma 18). -/
theorem connGE_nerve_cover (ht : t < n) :
    ConnGE (nerve (fun F => (cover n k t F).faces) cover_nonempty).Realization ((t : ℤ) - 1) := by
  classical
  rw [nerve_cover_eq]
  obtain ⟨e⟩ := lemma_13 (K := kT n t ht.le) (U := simplexCover n t) (Set.toFinite _)
    (fun F => simplex_vertices_le_kT ht.le F.2.le)
    (fun σ hσ => by
      obtain ⟨hne, F, hF, hsub⟩ := hσ
      exact ⟨⟨F, hF⟩, mem_simplex.2 ⟨hne, hsub⟩⟩)
    simplexCover_nonempty
    (fun τ hτ => by
      obtain ⟨hne, σ, hσ⟩ := AbstractSimplicialComplex.mem_nerve_iff.1 hτ
      obtain ⟨F₀, hF₀⟩ := hne
      have hσ' : ∀ F ∈ τ, σ ∈ simplexCover n t F := fun F hF => Set.mem_iInter₂.1 hσ F hF
      obtain ⟨x, hx⟩ := (mem_simplex.1 (hσ' F₀ hF₀)).1
      have hxF : ∀ F ∈ τ, x ∈ vertices F.1 := fun F hF => (mem_simplex.1 (hσ' F hF)).2 hx
      refine Nerve.contractibleSpace_poly_top_of_isCone (v := x) ⟨?_, fun s hs => ?_⟩
      · exact Nerve.mem_iInf_finset.2 ⟨Finset.singleton_nonempty x, fun F hF =>
          mem_simplex.2 ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.2 (hxF F hF)⟩⟩
      · obtain ⟨-, hs'⟩ := Nerve.mem_iInf_finset.1 hs
        exact Nerve.mem_iInf_finset.2 ⟨Finset.insert_nonempty x s, fun F hF =>
          mem_simplex.2 ⟨Finset.insert_nonempty x s,
            Finset.insert_subset (hxF F hF) (mem_simplex.1 (hs' F hF)).2⟩⟩)
  exact (connGE_congr e).1 (connGE_kT ht)

/-! ### Step 3 and Lemma 22 -/

theorem tOf_lt (h : 2 * k < n) : tOf k < n := lt_of_le_of_lt (tOf_le k) h

/-- **Step 3** of the proof of Lemma 22: by Björner's connectivity nerve lemma (Lemma 14),
`VR^t(Q_n, k)` is `(t - 1)`-connected, `t = tOf k`. -/
theorem connGE_vrT (h : 2 * k < n) :
    ConnGE (vrT n k (tOf k) (tOf_lt h).le).Realization ((tOf k : ℤ) - 1) :=
  lemma_14 (Set.toFinite _) (cover_le _) (fun _ hs => exists_mem_cover hs) cover_nonempty
    (connGE_nerve_cover (tOf_lt h)) fun τ hτ => (connGE_biInf_cover h hτ).mono (by
      have := Finset.card_pos.2 (AbstractSimplicialComplex.mem_nerve_iff.1 hτ).1
      omega)

/-- **Lemma 22** of arXiv:2604.01510 for `VR^t(Q_n, k)`: for `k < n/2` and `t = tOf k`, the
subcomplex `VR^t(Q_n, k)` of `VR(Q_n, k)` is `(t - 1)`-connected, with
`t - 1 ≥ 2k − 2 − 4√(2k log 2k) = (1 − o_k(1))·2k`; the complement is a free involution of it
(`vrTAction_involutive`, `vrTAction_ne`) and its inclusion into `VR(Q_n, k)` is an equivariant
closed embedding (`isClosedEmbedding_vrTIncl`, `vrTIncl_action`). -/
theorem lemma_22_vrT (h : 2 * k < n) :
    ConnGE (vrT n k (tOf k) (tOf_lt h).le).Realization ((tOf k : ℤ) - 1) ∧
      (2 * k : ℝ) - 2 - 4 * √(2 * k * log (2 * k)) ≤ (((tOf k : ℤ) - 1 : ℤ) : ℝ) := by
  refine ⟨connGE_vrT h, ?_⟩
  have := le_tOf k
  push_cast
  linarith

/-- **Lemma 22** of arXiv:2604.01510: let `k < n/2`. Then there exists a
`(1 − o_k(1))·2k`-connected `ℤ₂`-complex that admits a `ℤ₂`-equivariant embedding into
`VR(Q_n, k)`. Here the complex is a subcomplex `L` of `VR(Q_n, k)` whose faces are closed under
the complement `x ↦ x̄`, which moves every face, so the complement is a free simplicial
involution of `L` (as in Section 2) and the inclusion is simplicial and equivariant. The
involution `τ` of `|L|` and the map `e : |L| → |VR(Q_n, k)|` are the maps of realizations induced
by the complement and by the inclusion; `τ` is free, `e` is a closed embedding commuting with the
involutions, and `L` is `r`-connected with `r ≥ 2k − 2 − 4√(2k log 2k)`. -/
theorem lemma_22 (h : 2 * k < n) :
    ∃ (L : AbstractSimplicialComplex (Fin n → Bool)) (τ : C(L.Realization, L.Realization))
      (e : C(L.Realization, (vr n k).Realization)) (r : ℤ),
      L ≤ vr n k ∧ (∀ s ∈ L, s.image (HammingVR.compl n) ∈ L ∧
        s.image (HammingVR.compl n) ≠ s) ∧
      (∀ y v, (τ y).1 v = y.1 (HammingVR.compl n v)) ∧ (∀ y, (e y).1 = y.1) ∧
      Function.Involutive τ ∧ (∀ y, τ y ≠ y) ∧ Topology.IsClosedEmbedding e ∧
        (∀ y, e (τ y) = vrAction (lt_of_two_mul_lt h) (e y)) ∧ ConnGE L.Realization r ∧
        (2 * k : ℝ) - 2 - 4 * √(2 * k * log (2 * k)) ≤ r :=
  ⟨vrT n k (tOf k) (tOf_lt h).le, vrTAction n k (tOf k) (tOf_lt h).le,
    vrTIncl n k (tOf k) (tOf_lt h).le, (tOf k : ℤ) - 1, vrT_le _,
    fun _ hs => ⟨image_compl_mem_vrT hs,
      image_compl_ne_of_mem_vr (lt_of_two_mul_lt h) (vrT_le _ hs)⟩,
    fun y v => complAction_apply _ y v,
    fun y => AbstractSimplicialComplex.realizationMap_val _ y, vrTAction_involutive _,
    vrTAction_ne (lt_of_two_mul_lt h) _, isClosedEmbedding_vrTIncl _,
    vrTIncl_action (lt_of_two_mul_lt h) _, (lemma_22_vrT h).1, (lemma_22_vrT h).2⟩

end SignRank
