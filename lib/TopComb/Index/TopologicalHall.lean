module

public import TopComb.Index.LabelingComplex
public import TopComb.Index.CarrierExtension
public import TopComb.Index.Conn
public import TopComb.Index.Crosspolytope
public import TopComb.Nerve.MappingCylinder
public import TopComb.Connectivity.Join
public import TopComb.Nerve.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

@[expose] public section

/-!
# The topological Hall theorem

Let `K` be a simplicial complex on a finite set `V` with a labeling `f : V → [n]` such that for
every nonempty `A ⊆ [n]` the subcomplex `K[f⁻¹(A)]` induced on the vertices with labels in `A` is
`(|A| − 2)`-connected. Then:

* `TopologicalHall.exists_equivariant_map_of_hallCondition` (**Lemma 4.9 of arXiv:2509.07247**):
  there is a map `S^{n−1} → |Λ(K, f)|` that is equivariant for the exchange `(v, +1) ↔ (v, −1)`.
* `TopologicalHall.exists_image_eq_univ` (**the topological Hall theorem**, Aharoni–Haxell,
  Meshulam; Theorem 4.4 of arXiv:2509.07247): some face of `K` carries all `n` labels.

The map of Lemma 4.9 is built on the boundary of the crosspolytope `∂◇_n` (`crossCx n`, the
complex on `[n] × {±1}` of the sets without a pair `(i, +1)`, `(i, −1)`), face by face
(`CarrierExtension.exists_equivariant`), with the face `Ã` sent into the points of `|Λ(K, f)|`
whose vertices `(v, ±1)` have `(f v, ±1) ∈ Ã`. That subcomplex of `Λ(K, f)` is the join of
`K[f⁻¹(A₊)]` and `K[f⁻¹(A₋)]`, for the labels `A₊` and `A₋` of `Ã` with sign `+1` and `−1`; it
is `(|Ã| − 2)`-connected by the connectivity of joins (`isConnBelow_poly_join`). The radial map
`Sⁿ⁻¹ → |∂◇_n|`, `y ↦ (max(±zᵢ, 0))` with `z = y / ‖y‖₁` (`crossNormalize`), is odd. The
topological Hall theorem is Lemma 4.9 followed by Corollary 4.6(iii)
(`LabelingComplex.exists_image_eq_univ_of_map`). Induced subcomplexes are `Nerve.fullSub`.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex TopologicalSpace TopComb.Examples
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TopComb.TopologicalHall

open LabelingComplex Nerve

/-! ### The boundary of the crosspolytope -/

/-- The boundary of the crosspolytope `∂◇_n` as a simplicial complex on `[n] × {±1}` (here
`Fin n ⊕ Fin n`): the nonempty sets that contain no pair `(i, +1)`, `(i, −1)`. The encoding on
`Fin n ⊕ Fin n` matches the signed vertices of `Λ(K, f)`; the same complex is
`Nerve.crossBoundary` (on `Fin n × Bool`, `Nerve/Models.lean`), and its geometric realization is
`CrosspolytopeBoundary` (`Tverberg/Constraints/Crosspolytope.lean`). -/
def crossCx (n : ℕ) : AbstractSimplicialComplex (Fin n ⊕ Fin n) where
  faces := {s | s.Nonempty ∧ Disjoint s.toLeft s.toRight}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hd⟩
    exact ⟨hs, fun t hts ht => ⟨ht, hd.mono (Finset.toLeft_subset_toLeft hts)
      (Finset.toRight_subset_toRight hts)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    rcases v with v | v
    · rw [Finset.disjoint_left]; intro i hi hi'; simp at hi'
    · rw [Finset.disjoint_left]; intro i hi; simp at hi

@[simp] theorem mem_crossCx {n : ℕ} {s : Finset (Fin n ⊕ Fin n)} :
    s ∈ crossCx n ↔ s.Nonempty ∧ Disjoint s.toLeft s.toRight :=
  Iff.rfl

/-- The swap of signs as a simplicial map of a complex on `α ⊕ α` closed under it. -/
def swapMap {α : Type*} [DecidableEq α] (L : AbstractSimplicialComplex (α ⊕ α))
    (hL : ∀ s ∈ L, s.image Sum.swap ∈ L) :
    SimplicialMap L.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
  ⟨Sum.swap, fun _ hs => hL _ hs⟩

theorem swapMap_val {α : Type*} [DecidableEq α] {L : AbstractSimplicialComplex (α ⊕ α)}
    {hL : ∀ s ∈ L, s.image Sum.swap ∈ L} (p : L.Realization) (l : α ⊕ α) :
    ((swapMap L hL).realizationMap p).1 l = p.1 l.swap := by
  rw [SimplicialMap.realizationMap_val]
  conv_lhs => rw [← Sum.swap_swap l]
  exact Finsupp.mapDomain_apply_of_injective Sum.swap_leftInverse.injective _ _

theorem swapMap_swapMap {α : Type*} [DecidableEq α] {L : AbstractSimplicialComplex (α ⊕ α)}
    {hL : ∀ s ∈ L, s.image Sum.swap ∈ L} (p : L.Realization) :
    (swapMap L hL).realizationMap ((swapMap L hL).realizationMap p) = p :=
  Subtype.ext (Finsupp.ext fun l => by rw [swapMap_val, swapMap_val, Sum.swap_swap])

theorem image_swap_mem_crossCx {n : ℕ} {s : Finset (Fin n ⊕ Fin n)} (hs : s ∈ crossCx n) :
    s.image Sum.swap ∈ crossCx n := by
  obtain ⟨hne, hd⟩ := hs
  refine ⟨hne.image _, ?_⟩
  rw [Finset.toLeft_image_swap, Finset.toRight_image_swap]
  exact hd.symm

/-- The antipodal involution of `|∂◇_n|`. -/
def crossInvolution (n : ℕ) : CarrierExtension.Involution (crossCx n) where
  ν := Sum.swap
  ν_ν := Sum.swap_swap
  N := (swapMap (crossCx n) fun _ hs => image_swap_mem_crossCx hs).realizationMap
  N_N := swapMap_swapMap
  support_N p := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap _ p
  map_face _ hs := image_swap_mem_crossCx hs
  free s hs h := by
    obtain ⟨⟨l, hl⟩, hd⟩ := hs
    have hl' : l.swap ∈ s := h ▸ Finset.mem_image_of_mem _ hl
    rcases l with i | i
    · exact Finset.disjoint_left.1 hd (Finset.mem_toLeft.2 hl) (Finset.mem_toRight.2 hl')
    · exact Finset.disjoint_left.1 hd (Finset.mem_toLeft.2 hl') (Finset.mem_toRight.2 hl)

/-! ### The radial map from the sphere -/

/-- The coordinate vector of a point of the sphere. -/
def sphereVec {d : ℕ} (y : Sphere d) : Fin (d + 1) → ℝ := fun i => y.1 i

theorem sphereVec_ne_zero {d : ℕ} (y : Sphere d) : sphereVec y ≠ 0 := by
  intro h
  have h0 : y.1 = 0 := by ext i; exact congrFun h i
  have := y.2
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
  exact zero_ne_one this

theorem sphereVec_neg {d : ℕ} (y : Sphere d) : sphereVec (-y) = -sphereVec y :=
  funext fun _ => PiLp.neg_apply _ _ _

theorem continuous_sphereVec {d : ℕ} : Continuous (sphereVec (d := d)) :=
  continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The barycentric coordinates `max(±zᵢ, 0)` of the radial projection `z = y / ‖y‖₁`
(`crossNormalize`) of `y` to the boundary of the crosspolytope. -/
def crossCoord {d : ℕ} (y : Sphere d) : Fin (d + 1) ⊕ Fin (d + 1) → ℝ :=
  Sum.elim (fun i => max (crossNormalize (sphereVec y) i) 0)
    (fun i => max (-crossNormalize (sphereVec y) i) 0)

theorem crossCoord_nonneg {d : ℕ} (y : Sphere d) (l : Fin (d + 1) ⊕ Fin (d + 1)) :
    0 ≤ crossCoord y l := by
  rcases l with i | i <;> exact le_max_right _ _

theorem sum_crossCoord {d : ℕ} (y : Sphere d) : ∑ l, crossCoord y l = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [crossCoord, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  have h : ∀ a : ℝ, max a 0 + max (-a) 0 = |a| := fun a => by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
  simp only [h]
  exact sum_abs_crossNormalize (sphereVec_ne_zero y)

theorem crossCoord_neg {d : ℕ} (y : Sphere d) (l : Fin (d + 1) ⊕ Fin (d + 1)) :
    crossCoord (-y) l = crossCoord y l.swap := by
  rcases l with i | i <;> simp [crossCoord, sphereVec_neg, crossNormalize_neg]

/-- The point of `|∂◇_{d+1}|` with barycentric coordinates `crossCoord y`. -/
def crossPoint {d : ℕ} (y : Sphere d) : (crossCx (d + 1)).Realization := by
  refine ⟨Finsupp.equivFunOnFinite.symm (crossCoord y), ?_⟩
  set x : Fin (d + 1) ⊕ Fin (d + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm (crossCoord y)
  have hx : ∀ l, x l = crossCoord y l := fun l => rfl
  have hsum : x.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [hx]
    exact sum_crossCoord y
  refine mem_realization_iff.2 ⟨x.support, ⟨?_, ?_⟩, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [Finsupp.sum, h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  · rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_toLeft, Finsupp.mem_support_iff, hx] at hi
    rw [Finset.mem_toRight, Finsupp.mem_support_iff, hx] at hi'
    simp only [crossCoord, Sum.elim_inl, Sum.elim_inr, ne_eq] at hi hi'
    have h1 : 0 < crossNormalize (sphereVec y) i := by
      by_contra h; push Not at h; exact hi (max_eq_right h)
    have h2 : 0 < -crossNormalize (sphereVec y) i := by
      by_contra h; push Not at h; exact hi' (max_eq_right h)
    linarith
  · convert mem_standardSimplex_iff.2 ⟨fun l => crossCoord_nonneg y l, hsum, subset_rfl⟩ using 2
    ext z
    simp

theorem crossPoint_val {d : ℕ} (y : Sphere d) (l : Fin (d + 1) ⊕ Fin (d + 1)) :
    (crossPoint y).1 l = crossCoord y l :=
  rfl

theorem continuous_crossPoint {d : ℕ} : Continuous (crossPoint (d := d)) := by
  have hemb := (crossCx (d + 1)).isClosedEmbedding_realization_coe (Set.toFinite _)
  refine hemb.continuous_iff.2 (continuous_pi fun l => ?_)
  have hz : Continuous fun y : Sphere d => crossNormalize (sphereVec y) :=
    continuousOn_crossNormalize.comp_continuous continuous_sphereVec sphereVec_ne_zero
  have hc : ∀ i, Continuous fun y : Sphere d => crossNormalize (sphereVec y) i := fun i =>
    (continuous_apply i).comp hz
  change Continuous fun y : Sphere d => crossCoord y l
  rcases l with i | i
  · exact (hc i).max continuous_const
  · exact (hc i).neg.max continuous_const

theorem crossPoint_neg {d : ℕ} (y : Sphere d) :
    crossPoint (-y) = (crossInvolution (d + 1)).N (crossPoint y) := by
  refine Subtype.ext (Finsupp.ext fun l => ?_)
  change (crossPoint (-y)).1 l = ((swapMap _ _).realizationMap (crossPoint y)).1 l
  rw [swapMap_val, crossPoint_val, crossPoint_val, crossCoord_neg]

/-! ### Lemma 4.9 -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The points of `|Λ(K, f)|` whose vertices `(v, ±1)` have `(f v, ±1)` in `s`. -/
def carrier {m : ℕ} (K : AbstractSimplicialComplex V) (f : V → Fin m)
    (s : Finset (Fin m ⊕ Fin m)) : Set (labelingComplex K f).Realization :=
  {q | ∀ l ∈ q.1.support, Sum.map f f l ∈ s}

omit [Fintype V] [DecidableEq V] in
/-- The carrier of `s` is the polyhedron of the join of the subcomplexes induced on the labels of
`s` with sign `+1` and with sign `−1`. -/
theorem carrier_eq_poly {m : ℕ} (K : AbstractSimplicialComplex V) (f : V → Fin m)
    (s : Finset (Fin m ⊕ Fin m)) :
    carrier K f s = poly (labelingComplex K f)
      ((fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' s.toLeft)).join
        (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' s.toRight))) := by
  ext q
  obtain ⟨hne, hl, hr, -⟩ := mem_labelingComplex.1 (support_mem _ q)
  simp only [carrier, mem_ofPred_eq, mem_poly, PreAbstractSimplicialComplex.mem_join_iff,
    mem_fullSub]
  constructor
  · intro h
    refine ⟨hne, ?_, ?_⟩
    · refine hl.imp_right fun hK => ⟨hK, fun v hv => ?_⟩
      have := h _ (Finset.mem_toLeft.1 hv)
      simpa using this
    · refine hr.imp_right fun hK => ⟨hK, fun v hv => ?_⟩
      have := h _ (Finset.mem_toRight.1 hv)
      simpa using this
  · rintro ⟨-, hL, hR⟩ l hl'
    rcases l with v | v
    · have hv : v ∈ q.1.support.toLeft := Finset.mem_toLeft.2 hl'
      rcases hL with hL | ⟨-, hL⟩
      · exact absurd hv (by rw [hL]; exact Finset.notMem_empty v)
      · simpa using hL hv
    · have hv : v ∈ q.1.support.toRight := Finset.mem_toRight.2 hl'
      rcases hR with hR | ⟨-, hR⟩
      · exact absurd hv (by rw [hR]; exact Finset.notMem_empty v)
      · simpa using hR hv

omit [Fintype V] [DecidableEq V] in
theorem join_fullSub_le {m : ℕ} (K : AbstractSimplicialComplex V) (f : V → Fin m)
    {s : Finset (Fin m ⊕ Fin m)} (hs : Disjoint s.toLeft s.toRight) :
    (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' s.toLeft)).join
      (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' s.toRight)) ≤
      (labelingComplex K f).toPreAbstractSimplicialComplex := by
  intro t ht
  obtain ⟨hne, hL, hR⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 ht
  refine ⟨hne, hL.imp_right fun h => h.1, hR.imp_right fun h => h.1, ?_⟩
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨w, hw, hfw⟩ := Finset.mem_image.1 hi'
  have h1 : f v ∈ s.toLeft := by
    rcases hL with hL | ⟨-, hL⟩
    · exact absurd hv (by rw [hL]; exact Finset.notMem_empty v)
    · exact hL hv
  have h2 : f w ∈ s.toRight := by
    rcases hR with hR | ⟨-, hR⟩
    · exact absurd hw (by rw [hR]; exact Finset.notMem_empty w)
    · exact hR hw
  exact Finset.disjoint_left.1 hs h1 (hfw ▸ h2)

/-- The polyhedron of `P ∗ ∅` is that of `P`. -/
def joinBotHomeomorph (P : PreAbstractSimplicialComplex V) :
    Nerve.Poly P ≃ₜ Nerve.Poly (P.join (⊥ : PreAbstractSimplicialComplex V)) :=
  (Nerve.relabelHomeomorph P Function.Embedding.inl).trans
    (Nerve.congrHomeomorph (by rw [PreAbstractSimplicialComplex.join_bot]; rfl))

/-- The polyhedron of `∅ ∗ P` is that of `P`. -/
def botJoinHomeomorph (P : PreAbstractSimplicialComplex V) :
    Nerve.Poly P ≃ₜ Nerve.Poly ((⊥ : PreAbstractSimplicialComplex V).join P) :=
  (Nerve.relabelHomeomorph P Function.Embedding.inr).trans
    (Nerve.congrHomeomorph (by rw [PreAbstractSimplicialComplex.bot_join]; rfl))

/-- The hypothesis of the topological Hall theorem: for every nonempty set `A` of labels, the
subcomplex induced on `f⁻¹(A)` is `(|A| − 2)`-connected. -/
def HallCondition {m : ℕ} (K : AbstractSimplicialComplex V) (f : V → Fin m) : Prop :=
  ∀ A : Finset (Fin m), A.Nonempty →
    IsConnBelow (A.card - 1) (Nerve.Poly (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' A)))

/-- Under the Hall condition, the carrier of a face of `∂◇_m` with `k` vertices is
`(k − 2)`-connected. -/
theorem isConnBelow_carrier {m : ℕ} {K : AbstractSimplicialComplex V} {f : V → Fin m}
    (hK : HallCondition K f) {s : Finset (Fin m ⊕ Fin m)} (hs : s ∈ crossCx m) :
    IsConnBelow (s.card - 1) (carrier K f s) := by
  obtain ⟨hne, hd⟩ := hs
  set P := (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' s.toLeft)).join
    (fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' s.toRight)) with hP
  rw [carrier_eq_poly]
  refine (IsConnBelow.homeomorph_iff (Nerve.polyHomeomorph P (join_fullSub_le K f hd)) _).1 ?_
  have hcard := Finset.card_toLeft_add_card_toRight (u := s)
  rcases s.toLeft.eq_empty_or_nonempty with hL | hL
  · have hR : s.toRight.Nonempty := by
      rcases s.toRight.eq_empty_or_nonempty with hR | hR
      · rw [hL, hR, Finset.card_empty] at hcard
        exact absurd hcard.symm hne.card_pos.ne'
      · exact hR
    rw [hP, hL, Finset.coe_empty, Set.preimage_empty, fullSub_empty]
    rw [hL, Finset.card_empty, zero_add] at hcard
    rw [← hcard]
    exact (IsConnBelow.homeomorph_iff (botJoinHomeomorph _) _).1 (hK _ hR)
  rcases s.toRight.eq_empty_or_nonempty with hR | hR
  · rw [hP, hR, Finset.coe_empty, Set.preimage_empty, fullSub_empty]
    rw [hR, Finset.card_empty, add_zero] at hcard
    rw [← hcard]
    exact (IsConnBelow.homeomorph_iff (joinBotHomeomorph _) _).1 (hK _ hL)
  have hJ := isConnBelow_poly_join (⊤ : AbstractSimplicialComplex V)
    (⊤ : AbstractSimplicialComplex V)
    (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _) (hK _ hL)
    (hK _ hR)
  have hle : P ≤ ((⊤ : AbstractSimplicialComplex V).join
      (⊤ : AbstractSimplicialComplex V)).toPreAbstractSimplicialComplex := by
    rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.join_mono (PreAbstractSimplicialComplex.le_top _)
      (PreAbstractSimplicialComplex.le_top _)
  have hk : s.toLeft.card - 1 + (s.toRight.card - 1) + 1 = s.card - 1 := by
    have := hL.card_pos
    have := hR.card_pos
    omega
  rw [hk] at hJ
  exact (IsConnBelow.homeomorph_iff (Nerve.polyHomeomorph P hle) _).2 hJ

/-- **Lemma 4.9 of arXiv:2509.07247.** Let `f : V → [d + 1]` label the vertices of `K` such that
for every nonempty `A ⊆ [d + 1]` the subcomplex induced on `f⁻¹(A)` is `(|A| − 2)`-connected.
Then there is a map `g : Sᵈ → |Λ(K, f)|` that is equivariant for the exchange
`(v, +1) ↔ (v, −1)`, in barycentric coordinates. -/
theorem exists_equivariant_map_of_hallCondition {d : ℕ} (K : AbstractSimplicialComplex V)
    (f : V → Fin (d + 1)) (hK : HallCondition K f) :
    ∃ g : C(Sphere d, (labelingComplex K f).Realization),
      ∀ y l, (g (-y)).1 l = (g y).1 l.swap := by
  classical
  let τ := (swapMap (labelingComplex K f) fun _ hs => image_swap_mem_labelingComplex hs)
  obtain ⟨h, -, hequiv⟩ := CarrierExtension.exists_equivariant (crossInvolution (d + 1))
    (C := carrier K f) (fun s t hst q hq l hl => hst (hq l hl))
    (fun s hs hcard => by
      have := isConnBelow_carrier hK hs
      rw [hcard] at this
      obtain ⟨⟨q, hq⟩⟩ := this.1
      exact ⟨q, hq⟩)
    (fun s hs n hcard g => by
      have := isConnBelow_carrier hK hs
      rw [hcard] at this
      exact ConnectedCover.null ((isConnBelow_iff_connectedBelow (by omega)).1 this)
        (Nat.lt_succ_self n) g)
    τ.realizationMap swapMap_swapMap
    (fun s q hq l hl => by
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
      change Sum.map f f (Sum.swap l') ∈ s.image Sum.swap
      rw [show Sum.map f f (Sum.swap l') = Sum.swap (Sum.map f f l') by rcases l' <;> rfl]
      exact Finset.mem_image_of_mem _ (hq l' hl'))
  refine ⟨h.comp ⟨crossPoint, continuous_crossPoint⟩, fun y l => ?_⟩
  change (h (crossPoint (-y))).1 l = (h (crossPoint y)).1 l.swap
  rw [crossPoint_neg, hequiv]
  exact swapMap_val _ l

/-- **The topological Hall theorem** (Aharoni–Haxell, Meshulam; Theorem 4.4 of
arXiv:2509.07247). Let `f : V → [d]` label the vertices of `K` (here `d = e + 1`) such that for
every nonempty `A ⊆ [d]` the subcomplex induced on `f⁻¹(A)` is `(|A| − 2)`-connected. Then some
face `σ` of `K` has `f(σ) = [d]`. -/
theorem exists_image_eq_univ {e : ℕ} (K : AbstractSimplicialComplex V) (f : V → Fin (e + 1))
    (hK : HallCondition K f) : ∃ σ ∈ K, σ.image f = Finset.univ := by
  obtain ⟨g, hg⟩ := exists_equivariant_map_of_hallCondition K f hK
  exact exists_image_eq_univ_of_map K f g hg

end TopComb.TopologicalHall
