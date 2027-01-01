module

public import TopComb.CrossIndexG.Basic
public import TopComb.CrossIndexG.SimplicialIndex

/-!
# The cross-index, the simplicial index and the topological index

Comparison inequalities of V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the
lens of the cross-index*, arXiv:2605.12909, Section 2.1, for an arbitrary group `G`:

* `sind_orderComplex_le_xind`: **inequality (2.1)**, `sind Δ P ≤ xind P`;
* `gIndex_orderComplex_le_xind`: **inequality (2.3)**, `ind Δ P ≤ xind P` (with (2.2),
  `gIndex_le_sind`);
* `xind_face_le_sind`: **inequality (2.4)**, `xind F(K) ≤ sind K`, through the `G`-map
  `F(E_n G) → Q_n G` that sends a face to its vertex in the highest join factor;
* `gIndex_le_xind_face`: `ind K ≤ xind F(K)`, since `Δ F(K)` is the barycentric subdivision of `K`;
* `xind_le_zero_of_gIndex_orderComplex_le_zero`: `ind Δ P ≤ 0` gives `xind P ≤ 0` (a `G`-map to
  the discrete space `E_0 G` is constant along the edges of `Δ P`); with (2.3), `ind Δ P = 0`
  exactly when `xind P = 0` (`gIndex_orderComplex_le_zero_iff`).

Also the identification of `Δ Q_n G` with `E_n G` (`Qn.orderComplexHomeomorph`, a `G`-homeomorphism
of realizations), used in the paper as `Δ Q_n G ≅_G E_n G`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike

namespace TopComb.CrossIndexG

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant faceMulActionPre covariantClass_face

/-! ### Inequality (2.1) -/

section OrderComplex

variable {G : Type} [Group G] {P : Type*} [Preorder P] [MulAction G P]

/-- A `G`-map `P → Q_n G` gives an equivariant simplicial map `Δ P → E_n G`. -/
theorem mapsToE_orderComplex_of_gMap {n : ℕ} (f : GMap G P (Qn G n)) :
    MapsToE G (orderComplex P) n := by
  refine ⟨fun p => ⟨(f p).val, (f p).sign⟩, fun g p => ?_, fun σ hσ v hv w hw hvw => ?_⟩
  · show (⟨(f (g • p)).val, (f (g • p)).sign⟩ : Σ _ : Fin (n + 1), G) =
      g • ⟨(f p).val, (f p).sign⟩
    rw [f.map_smul]
    rfl
  · have hvw' : (f v).val = (f w).val := hvw
    show (⟨(f v).val, (f v).sign⟩ : Σ _ : Fin (n + 1), G) = ⟨(f w).val, (f w).sign⟩
    rcases le_or_le_of_mem_orderComplex hσ hv hw with h | h
    · rw [Qn.eq_of_le_of_val_eq (f.monotone h) hvw']
    · rw [Qn.eq_of_le_of_val_eq (f.monotone h) hvw'.symm]

/-- **Inequality (2.1)** of arXiv:2605.12909: `sind Δ P ≤ xind P`. -/
theorem sind_orderComplex_le_xind : sind G (orderComplex P) ≤ xind G P := by
  refine le_of_forall_natCast_le (fun h => sind_eq_bot_iff.mpr (xind_eq_bot_iff.mp h))
    fun n hn => ?_
  obtain ⟨f⟩ := nonempty_map_of_xind_le hn
  exact sind_le_natCast_iff.mpr (mapsToE_orderComplex_of_gMap f)

/-- **Inequality (2.3)** of arXiv:2605.12909: `ind Δ P ≤ xind P`. -/
theorem gIndex_orderComplex_le_xind {P : Type*} [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] :
    GIndex.gIndex G (orderComplex P).Realization ≤ xind G P :=
  (gIndex_le_sind (K := orderComplex P)).trans sind_orderComplex_le_xind

end OrderComplex

/-! ### Inequality (2.4) -/

section Face

variable {G : Type} {V : Type*} {K : AbstractSimplicialComplex V}

/-- The highest join factor of the image of a face under a map to `E_n G`. -/
def topLevel {n : ℕ} (f : V → Σ _ : Fin (n + 1), G) (σ : Face K.toPreAbstractSimplicialComplex) :
    Fin (n + 1) :=
  σ.1.sup' (K.isRelLowerSet_faces σ.2).1 fun v => (f v).1

theorem exists_eq_topLevel {n : ℕ} (f : V → Σ _ : Fin (n + 1), G)
    (σ : Face K.toPreAbstractSimplicialComplex) : ∃ v ∈ σ.1, (f v).1 = topLevel f σ :=
  (Finset.exists_mem_eq_sup' _ _).imp fun _ h => ⟨h.1, h.2.symm⟩

/-- A vertex of a face whose image lies in the highest join factor. -/
def topVertex {n : ℕ} (f : V → Σ _ : Fin (n + 1), G) (σ : Face K.toPreAbstractSimplicialComplex) :
    V :=
  (exists_eq_topLevel f σ).choose

theorem topVertex_mem {n : ℕ} (f : V → Σ _ : Fin (n + 1), G)
    (σ : Face K.toPreAbstractSimplicialComplex) : topVertex f σ ∈ σ.1 :=
  (exists_eq_topLevel f σ).choose_spec.1

theorem topVertex_fst {n : ℕ} (f : V → Σ _ : Fin (n + 1), G)
    (σ : Face K.toPreAbstractSimplicialComplex) : (f (topVertex f σ)).1 = topLevel f σ :=
  (exists_eq_topLevel f σ).choose_spec.2

theorem le_topLevel {n : ℕ} (f : V → Σ _ : Fin (n + 1), G)
    (σ : Face K.toPreAbstractSimplicialComplex) {v : V} (hv : v ∈ σ.1) : (f v).1 ≤ topLevel f σ :=
  Finset.le_sup' (fun v => (f v).1) hv

/-- Under `MapsToE`, every vertex of a face in the highest factor has the image of `topVertex`. -/
theorem eq_topVertex {n : ℕ} {f : V → Σ _ : Fin (n + 1), G}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, ∀ w ∈ σ, (f v).1 = (f w).1 → f v = f w)
    {σ τ : Face K.toPreAbstractSimplicialComplex} (hστ : σ ≤ τ) {v : V} (hv : v ∈ τ.1)
    (hv' : (f v).1 = topLevel f τ) (hl : topLevel f σ = topLevel f τ) :
    f (topVertex f σ) = f v :=
  hf τ.1 τ.2 _ (hστ (topVertex_mem f σ)) v hv (by rw [topVertex_fst, hv', hl])

variable [Group G] [MulAction G V] [K.IsSimplicialAction G]

/-- The `G`-map `F(K) → Q_n G` induced by an equivariant simplicial map `K → E_n G`: a face goes
to the vertex of its image in the highest join factor. -/
def faceGMap {n : ℕ} (f : V → Σ _ : Fin (n + 1), G) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v)
    (hface : ∀ σ ∈ K, ∀ v ∈ σ, ∀ w ∈ σ, (f v).1 = (f w).1 → f v = f w) :
    GMap G (Face K.toPreAbstractSimplicialComplex) (Qn G n) := by
  have hlev (g : G) (σ : Face K.toPreAbstractSimplicialComplex) :
      topLevel f (g • σ) = topLevel f σ := by
    unfold topLevel
    change (σ.1.map ⟨(g • ·), MulAction.injective g⟩).sup' _ _ = _
    rw [Finset.sup'_map]
    congr 1
    funext v
    change (f (g • v)).1 = (f v).1
    rw [hf]
    rfl
  refine GMap.ofSignVal (fun σ => (f (topVertex f σ)).2) (topLevel f) (fun g σ => ?_) hlev
    fun σ τ hστ => ?_
  · obtain ⟨v, hv, hveq⟩ := Finset.mem_map.mp (topVertex_mem f (g • σ))
    rw [Function.Embedding.coeFn_mk] at hveq
    have hfst : (f v).1 = topLevel f σ := by
      have := topVertex_fst f (g • σ)
      rw [← hveq, hf, hlev] at this
      exact this
    have h1 : f (topVertex f σ) = f v := eq_topVertex hface le_rfl hv hfst rfl
    show (f (topVertex f (g • σ))).2 = g * (f (topVertex f σ)).2
    rw [← hveq, hf, h1]
    rfl
  · rcases (Finset.sup'_mono (fun v => (f v).1) hστ (K.isRelLowerSet_faces σ.2).1).lt_or_eq with
      hlt | heq
    · exact .inr hlt
    · left
      have heq' : topLevel f σ = topLevel f τ := heq
      exact ⟨by rw [eq_topVertex hface hστ (topVertex_mem f τ) (topVertex_fst f τ) heq'], heq'⟩

/-- **Inequality (2.4)** of arXiv:2605.12909: `xind F(K) ≤ sind K` for the face poset `F(K)`. -/
theorem xind_face_le_sind : xind G (Face K.toPreAbstractSimplicialComplex) ≤ sind G K := by
  refine le_of_forall_natCast_le (fun h => ?_) fun n hn => ?_
  · have : IsEmpty V := sind_eq_bot_iff.mp h
    exact xind_eq_bot_iff.mpr ⟨fun σ => isEmptyElim ((K.isRelLowerSet_faces σ.2).1.choose)⟩
  · obtain ⟨f, hf, hface⟩ := sind_le_natCast_iff.mp hn
    exact xind_le_of_map (faceGMap f hf hface)

variable (K) in
/-- `ind K ≤ xind F(K)`: `ind ‖K‖ ≤ ind ‖Δ F(K)‖ ≤ xind F(K)` (the barycentric subdivision and
(2.3)). -/
theorem gIndex_le_xind_face :
    GIndex.gIndex G K.Realization ≤ xind G (Face K.toPreAbstractSimplicialComplex) :=
  (gIndex_le_gIndex_orderComplex_face K).trans gIndex_orderComplex_le_xind

end Face

/-! ### `Δ Q_n G` and `E_n G` -/

namespace Qn

variable {G : Type} {n : ℕ}

/-- The vertex bijection `Q_n G → G^{*(n+1)}`, `(g, i) ↦ ⟨i, g⟩`. -/
def toSigma (q : Qn G n) : Σ _ : Fin (n + 1), G := ⟨q.val, q.sign⟩

/-- The vertex bijection `G^{*(n+1)} → Q_n G`, `⟨i, g⟩ ↦ (g, i)`. -/
def ofSigma (v : Σ _ : Fin (n + 1), G) : Qn G n := ⟨v.2, v.1⟩

@[simp] theorem ofSigma_toSigma (q : Qn G n) : ofSigma (toSigma q) = q := rfl

@[simp] theorem toSigma_ofSigma (v : Σ _ : Fin (n + 1), G) : toSigma (ofSigma v) = v := rfl

/-- The chains of `Q_n G` are the sets with pairwise distinct values. -/
theorem mem_orderComplex_iff {σ : Finset (Qn G n)} :
    σ ∈ orderComplex (Qn G n) ↔ σ.Nonempty ∧ Set.InjOn Qn.val (σ : Set (Qn G n)) := by
  rw [mem_orderComplex_iff']
  refine and_congr_right fun _ => ⟨fun h p hp q hq hpq => ?_, fun h p hp q hq => ?_⟩
  · rcases h p hp q hq with h' | h'
    · exact Qn.eq_of_le_of_val_eq h' hpq
    · exact (Qn.eq_of_le_of_val_eq h' hpq.symm).symm
  · rcases lt_trichotomy p.val q.val with hlt | heq | hgt
    · exact .inl (.inr hlt)
    · exact .inl (.inl (h hp hq heq))
    · exact .inr (.inr hgt)

variable [Group G]

theorem toSigma_smul (g : G) (q : Qn G n) : toSigma (g • q) = g • toSigma q := rfl

theorem ofSigma_smul (g : G) (v : Σ _ : Fin (n + 1), G) : ofSigma (g • v) = g • ofSigma v := rfl

variable [DecidableEq G]

/-- `Δ Q_n G → E_n G`, `(g, i) ↦ ⟨i, g⟩`, simplicial. -/
def toE : PreAbstractSimplicialComplex.SimplicialMap
    (orderComplex (Qn G n)).toPreAbstractSimplicialComplex
    (GIndex.E G n).toPreAbstractSimplicialComplex where
  toFun := toSigma
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.mem_indexedJoin_iff]
    refine ⟨hσ.1.image _, fun a ha b hb hab => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    rw [hσ.2 hp hq hab]

/-- `E_n G → Δ Q_n G`, `⟨i, g⟩ ↦ (g, i)`, simplicial. -/
def ofE : PreAbstractSimplicialComplex.SimplicialMap
    (GIndex.E G n).toPreAbstractSimplicialComplex
    (orderComplex (Qn G n)).toPreAbstractSimplicialComplex where
  toFun := ofSigma
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.mem_indexedJoin_iff] at hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
    refine ⟨hσ.1.image _, fun a ha b hb hab => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    rw [hσ.2 hp hq hab]

/-- **`Δ Q_n G ≅ E_n G`**: the realizations are homeomorphic, equivariantly
(`orderComplexHomeomorph_smul`). -/
def orderComplexHomeomorph : (orderComplex (Qn G n)).Realization ≃ₜ GIndex.EG G n where
  toFun := toE.realizationMap
  invFun := ofE.realizationMap
  left_inv x := by
    have h : ofE.comp toE = PreAbstractSimplicialComplex.SimplicialMap.id
        (orderComplex (Qn G n)).toPreAbstractSimplicialComplex :=
      DFunLike.coe_injective (by rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
        PreAbstractSimplicialComplex.SimplicialMap.coe_id]; rfl)
    have := congrArg (fun φ => φ.realizationMap x) h
    simpa using this
  right_inv x := by
    have h : toE.comp ofE = PreAbstractSimplicialComplex.SimplicialMap.id
        (GIndex.E G n).toPreAbstractSimplicialComplex :=
      DFunLike.coe_injective (by rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
        PreAbstractSimplicialComplex.SimplicialMap.coe_id]; rfl)
    have := congrArg (fun φ => φ.realizationMap x) h
    simpa using this
  continuous_toFun := toE.realizationMap.continuous
  continuous_invFun := ofE.realizationMap.continuous

theorem orderComplexHomeomorph_smul (g : G) (x : (orderComplex (Qn G n)).Realization) :
    orderComplexHomeomorph (g • x) = g • orderComplexHomeomorph x :=
  SimplicialJoin.realizationMap_smul (G := G) _ _ toE (fun g q => toSigma_smul g q) g x

/-- `‖Δ Q_n G‖` is `(n - 1)`-connected, as `E_n G` is. -/
theorem isConnBelow_orderComplex :
    TopologicalSpace.IsConnBelow n (orderComplex (Qn G n)).Realization :=
  (TopologicalSpace.IsConnBelow.homeomorph_iff orderComplexHomeomorph n).2
    (GIndex.isConnBelow_E G n)

end Qn

/-! ### Index zero -/

section IndexZero

variable {G : Type} [Group G]

omit [Group G] in
/-- `E_0 G` is the complex of the points of `G`, without edges. -/
theorem E_zero_eq_bot : GIndex.E G 0 = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro σ hσ'
  have hσ : σ ∈ GIndex.E G 0 := hσ'
  show σ ∈ (⊥ : AbstractSimplicialComplex _)
  rw [TauCeti.mem_indexedJoin_iff] at hσ
  obtain ⟨v, hv⟩ := hσ.1
  refine TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨v, ?_⟩
  ext w
  simp only [Finset.mem_singleton]
  exact ⟨fun hw => hσ.2 hw hv (Fin.ext (by have := w.1.isLt; have := v.1.isLt; omega)),
    fun hw => hw ▸ hv⟩

instance : DiscreteTopology (GIndex.EG G 0) := by
  unfold GIndex.EG
  rw [E_zero_eq_bot]
  infer_instance

omit [Group G] in
/-- Every point of `E_0 G` is a vertex. -/
theorem exists_vertex_eq (x : GIndex.EG G 0) : ∃ v, (GIndex.E G 0).vertex v = x := by
  have h : ∀ x : (GIndex.E G 0).Realization, ∃ v, (GIndex.E G 0).vertex v = x := by
    rw [E_zero_eq_bot]
    exact vertex_bot_surjective
  exact h x

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- A continuous map from `‖K‖` to a discrete space agrees on the two ends of an edge. -/
theorem map_vertex_eq_of_pair_mem [DecidableEq V] {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y]
    {φ : K.Realization → Y} (hφ : Continuous φ) {v w : V} (h : ({v, w} : Finset V) ∈ K) :
    φ (K.vertex v) = φ (K.vertex w) := by
  let σ : Face K := ⟨{v, w}, h⟩
  have hmem (u : V) (hu : u ∈ ({v, w} : Finset V)) : Finsupp.single u (1 : ℝ) ∈
      convexHull ℝ ((({v, w} : Finset V).image fun x => Finsupp.single x (1 : ℝ)) :
        Set (V →₀ ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
  let a : StandardSimplex σ.1 := ⟨Finsupp.single v 1, by convert hmem v (by simp)⟩
  let b : StandardSimplex σ.1 := ⟨Finsupp.single w 1, by convert hmem w (by simp)⟩
  have hγ : Continuous (StandardSimplex.lineMap a b) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro u
    simp only [Function.comp_def, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hc := (hφ.comp ((continuous_faceInclusion K σ).comp hγ)).isConst_of_preconnectedSpace 0 1
  simp only [Function.comp_apply, StandardSimplex.lineMap_zero,
    StandardSimplex.lineMap_one] at hc
  convert hc using 2 <;> exact Subtype.ext (by simp [a, b])

variable {P : Type*} [PartialOrder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]

/-- `ind Δ P ≤ 0` gives `xind P ≤ 0`: a `G`-map `‖Δ P‖ → E_0 G` is constant along the edges, so
its values at the vertices give an equivariant sign constant on comparable pairs. -/
theorem xind_le_zero_of_gIndex_orderComplex_le_zero
    (h : GIndex.gIndex G (orderComplex P).Realization ≤ 0) : xind G P ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [xind_eq_bot]
    exact bot_le
  have : Nonempty (orderComplex P).Realization := ⟨(orderComplex P).vertex hP.some⟩
  obtain ⟨m, hm, ⟨φ⟩⟩ := GIndex.exists_map_of_gIndex_le h
  obtain rfl : m = 0 := Nat.le_zero.mp hm
  let lab : P → G := fun p => (exists_vertex_eq (φ ((orderComplex P).vertex p))).choose.2
  have hlab (p : P) : φ ((orderComplex P).vertex p) = (GIndex.E G 0).vertex ⟨0, lab p⟩ := by
    have hv := (exists_vertex_eq (φ ((orderComplex P).vertex p))).choose_spec
    refine hv.symm.trans (congrArg (GIndex.E G 0).vertex (Sigma.ext (Fin.ext ?_) HEq.rfl))
    have := (exists_vertex_eq (φ ((orderComplex P).vertex p))).choose.1.isLt
    simp only [Fin.val_zero]
    omega
  refine xind_le_zero_iff.mpr ⟨lab, fun g p => ?_, fun p q hpq => ?_⟩
  · have hx : (orderComplex P).vertex (g • p) = g • (orderComplex P).vertex p := by
      apply Subtype.ext
      rw [realizationMulAction_smul_val, vertex_val, vertex_val, Finsupp.mapDomain_single]
    have h1 : φ ((orderComplex P).vertex (g • p)) = g • φ ((orderComplex P).vertex p) := by
      rw [hx]
      exact φ.map_smul' g _
    rw [hlab, hlab] at h1
    have h2 : g • (GIndex.E G 0).vertex (⟨0, lab p⟩ : Σ _ : Fin 1, G) =
        (GIndex.E G 0).vertex ⟨0, g * lab p⟩ := by
      apply Subtype.ext
      rw [realizationMulAction_smul_val, vertex_val, vertex_val, Finsupp.mapDomain_single]
      rfl
    rw [h2] at h1
    have := (GIndex.E G 0).vertex_injective h1
    exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
  · have hedge : ({p, q} : Finset P) ∈ orderComplex P :=
      (pair_mem_orderComplex_iff p q).mpr (.inl hpq)
    have := map_vertex_eq_of_pair_mem (orderComplex P) φ.continuous hedge
    rw [hlab, hlab] at this
    have := (GIndex.E G 0).vertex_injective this
    exact eq_of_heq (Sigma.mk.inj_iff.mp this).2

/-- `ind Δ P ≤ 0` exactly when `xind P ≤ 0`. -/
theorem gIndex_orderComplex_le_zero_iff :
    GIndex.gIndex G (orderComplex P).Realization ≤ 0 ↔ xind G P ≤ 0 :=
  ⟨xind_le_zero_of_gIndex_orderComplex_le_zero, fun h => gIndex_orderComplex_le_xind.trans h⟩

end IndexZero

end TopComb.CrossIndexG
