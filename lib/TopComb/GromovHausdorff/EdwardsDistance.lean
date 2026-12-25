module

public import TopComb.GromovHausdorff.SpaceTopology

/-!
# The distance of compact metric spaces by maps in both directions

For metric spaces `X`, `Y` let `edwardsDist X Y` be the infimum of the numbers `ε > 0` for which
there are maps `f : X → Y` and `g : Y → X`, not necessarily continuous, that change all distances by
at most `ε`. It is not required that the images are dense.

* `TopComb.edwardsDist_le_iff`: for compact spaces the infimum is attained.
* `TopComb.EdwardsSpace`: the isometry classes of nonempty compact metric spaces, with this
  distance; it is a metric space.
* `TopComb.EdwardsSpace.dist_le_two_mul`: the distance is at most twice the Gromov–Hausdorff
  distance.
* `TopComb.EdwardsSpace.contractibleSpace`, `separableSpace`, `dense_finite`, `dense_graphs`,
  `exists_isometry_ray`, `exists_isEmbedding_cube`, `not_totallyBounded_of_mem_nhds`: the space is
  contractible and separable, finite spaces are dense, connected graphs are dense in the set of
  connected spaces, a ray embeds isometrically and the Hilbert cube topologically, and no
  neighborhood of a point is totally bounded.

This is the first distance of D. A. Edwards, *The structure of superspace*, Studies in Topology,
Academic Press (1975), 121–133, as described by A. A. Tuzhilin, *Who invented the Gromov–Hausdorff
distance?*, arXiv:1612.00728, Section 5.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology GromovHausdorff

namespace TopComb

universe u v w

section Maps

/-- There is a map from `X` to `Y` that changes all distances by at most `ε`. -/
def HasMapWithin (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] (ε : ℝ) : Prop :=
  ∃ f : X → Y, ∀ x x', |dist (f x) (f x') - dist x x'| ≤ ε

/-- The infimum of the numbers `ε > 0` for which there are maps `X → Y` and `Y → X` that change all
distances by at most `ε`. -/
def edwardsDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ :=
  sInf {ε | 0 < ε ∧ HasMapWithin X Y ε ∧ HasMapWithin Y X ε}

variable {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem HasMapWithin.mono {ε δ : ℝ} (h : HasMapWithin X Y ε) (hεδ : ε ≤ δ) :
    HasMapWithin X Y δ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x x' ↦ (hf x x').trans hεδ⟩

theorem HasMapWithin.trans {ε δ : ℝ} (h : HasMapWithin X Y ε) (h' : HasMapWithin Y Z δ) :
    HasMapWithin X Z (ε + δ) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨g ∘ f, fun x x' ↦ ?_⟩
  have h1 := abs_sub_le (dist (g (f x)) (g (f x'))) (dist (f x) (f x')) (dist x x')
  exact h1.trans (by linarith [hf x x', hg (f x) (f x')])

theorem Isometry.hasMapWithin {f : X → Y} (hf : Isometry f) : HasMapWithin X Y 0 :=
  ⟨f, fun x x' ↦ by simp [hf.dist_eq]⟩

/-- A map to a compact space that changes distances by at most `ε` exists if there are such maps for
all larger numbers. -/
theorem hasMapWithin_of_forall_lt [CompactSpace Y] {ε : ℝ}
    (h : ∀ δ, ε < δ → HasMapWithin X Y δ) : HasMapWithin X Y ε := by
  have h' (n : ℕ) : HasMapWithin X Y (ε + 1 / ((n : ℝ) + 1)) :=
    h _ (lt_add_of_pos_right _ (by positivity))
  choose f hf using h'
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim (x : X) : ∃ y, Tendsto (fun n ↦ f n x) U (𝓝 y) := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun n ↦ f n x) (by simp)
    exact ⟨y, hy⟩
  choose g hg using hlim
  refine ⟨g, fun x x' ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ |dist (f n x) (f n x') - dist x x'|) U
      (𝓝 |dist (g x) (g x') - dist x x'|) := (((hg x).dist (hg x')).sub_const _).abs
  have h2 : Tendsto (fun n : ℕ ↦ ε + 1 / ((n : ℝ) + 1)) U (𝓝 (ε + 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ε).mono_left hU
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦ hf n x x'

private theorem isometry_of_abs_le_zero {f : X → Y}
    (hf : ∀ x x', |dist (f x) (f x') - dist x x'| ≤ 0) : Isometry f :=
  Isometry.of_dist_eq fun x x' ↦ sub_eq_zero.1 (abs_nonpos_iff.1 (hf x x'))

private theorem hasMapWithin_of_diam_le [CompactSpace X] [Nonempty Y] {C : ℝ}
    (hC : diam (univ : Set X) ≤ C) : HasMapWithin X Y C :=
  ⟨fun _ ↦ Classical.arbitrary Y, fun x x' ↦ by
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    exact (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans hC⟩

/-- Compact spaces with `HasMapWithin X Y 0` and `HasMapWithin Y X 0` are isometric. -/
theorem nonempty_isometryEquiv_of_hasMapWithin [CompactSpace X] (h : HasMapWithin X Y 0)
    (h' : HasMapWithin Y X 0) : Nonempty (X ≃ᵢ Y) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  have hf := isometry_of_abs_le_zero hf
  have hg := isometry_of_abs_le_zero hg
  -- An isometric map of a compact space to itself is surjective.
  have hsurj (k : X → X) (hk : Isometry k) : Function.Surjective k := by
    intro x
    by_contra hx
    have hx' : x ∉ range k := hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (isCompact_range hk.continuous).isClosed.isOpen_compl x hx'
    obtain ⟨M, hM⟩ := GHSpace.exists_card_le_of_forall_le_dist X hδ
    have hit (m : ℕ) : Isometry k^[m] := by
      induction m with
      | zero => exact isometry_id
      | succ m ih => exact ih.comp hk
    have hlt (m n : ℕ) (hmn : m < n) : δ ≤ dist (k^[m] x) (k^[n] x) := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hmn
      rw [add_assoc, Function.iterate_add_apply, (hit m).dist_eq,
        Function.iterate_succ_apply']
      by_contra! h
      exact hball (mem_ball'.2 h) (mem_range_self _)
    have := hM (M + 1) (fun i ↦ k^[i] x) fun i j hij ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact hlt _ _ h
      · rw [dist_comm]
        exact hlt _ _ h
    omega
  have hgs : Function.Surjective g := (hsurj _ (hg.comp hf)).of_comp
  have hgf : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj _ (hg.comp hf) (g y)
    exact ⟨x, hg.injective hx⟩
  exact ⟨IsometryEquiv.mk' f (Function.surjInv hgf) (Function.surjInv_eq hgf) hf⟩

theorem edwardsDist_nonneg : 0 ≤ edwardsDist X Y := Real.sInf_nonneg fun _ h ↦ h.1.le

theorem edwardsDist_comm : edwardsDist X Y = edwardsDist Y X := by
  unfold edwardsDist
  congr 1
  ext ε
  exact and_congr_right fun _ ↦ and_comm

theorem edwardsDist_le {ε : ℝ} (hε : 0 ≤ ε) (h : HasMapWithin X Y ε) (h' : HasMapWithin Y X ε) :
    edwardsDist X Y ≤ ε :=
  le_of_forall_pos_le_add fun δ hδ ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩
    ⟨by linarith, h.mono (by linarith), h'.mono (by linarith)⟩

variable [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]

variable (X Y) in
/-- For compact spaces the infimum in the definition of the distance is attained. -/
theorem hasMapWithin_edwardsDist : HasMapWithin X Y (edwardsDist X Y) := by
  refine hasMapWithin_of_forall_lt fun δ hδ ↦ ?_
  have hne : {ε | 0 < ε ∧ HasMapWithin X Y ε ∧ HasMapWithin Y X ε}.Nonempty := by
    have h1 : 0 ≤ diam (univ : Set X) := diam_nonneg
    have h2 : 0 ≤ diam (univ : Set Y) := diam_nonneg
    exact ⟨diam (univ : Set X) + diam (univ : Set Y) + 1, by linarith,
      hasMapWithin_of_diam_le (by linarith), hasMapWithin_of_diam_le (by linarith)⟩
  obtain ⟨ε, hε, hlt⟩ := exists_lt_of_csInf_lt hne hδ
  exact hε.2.1.mono hlt.le

/-- The distance of compact spaces is at most `ε` if and only if there are maps in both directions
that change distances by at most `ε`. -/
theorem edwardsDist_le_iff {ε : ℝ} (hε : 0 ≤ ε) :
    edwardsDist X Y ≤ ε ↔ HasMapWithin X Y ε ∧ HasMapWithin Y X ε := by
  refine ⟨fun h ↦ ⟨(hasMapWithin_edwardsDist X Y).mono h, ?_⟩, fun h ↦ edwardsDist_le hε h.1 h.2⟩
  exact (hasMapWithin_edwardsDist Y X).mono (edwardsDist_comm.trans_le h)

theorem edwardsDist_triangle [CompactSpace Z] [Nonempty Z] :
    edwardsDist X Z ≤ edwardsDist X Y + edwardsDist Y Z := by
  refine edwardsDist_le (add_nonneg edwardsDist_nonneg edwardsDist_nonneg)
    ((hasMapWithin_edwardsDist X Y).trans (hasMapWithin_edwardsDist Y Z)) ?_
  rw [add_comm, edwardsDist_comm (X := X), edwardsDist_comm (X := Y)]
  exact (hasMapWithin_edwardsDist Z Y).trans (hasMapWithin_edwardsDist Y X)

theorem edwardsDist_eq_zero_iff : edwardsDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ le_antisymm
    (edwardsDist_le le_rfl (Isometry.hasMapWithin e.isometry)
    (Isometry.hasMapWithin e.symm.isometry)) edwardsDist_nonneg⟩
  obtain ⟨h1, h2⟩ := (edwardsDist_le_iff le_rfl).1 h.le
  exact nonempty_isometryEquiv_of_hasMapWithin h1 h2

/-- The distance is at most twice the Gromov–Hausdorff distance. -/
theorem edwardsDist_le_two_mul_dist :
    edwardsDist X Y ≤ 2 * dist (toGHSpace X) (toGHSpace Y) := by
  obtain ⟨R, h1, h2, h3⟩ := GHSpace.exists_correspondence X Y
  choose f hf using h1
  choose g hg using h2
  exact edwardsDist_le (by positivity)
    ⟨f, fun x x' ↦ by rw [abs_sub_comm]; exact h3 _ (hf x) _ (hf x')⟩
    ⟨g, fun y y' ↦ h3 _ (hg y) _ (hg y')⟩

/-- The diameters of two compact spaces differ by at most their distance. -/
theorem diam_sub_diam_le_edwardsDist :
    diam (univ : Set X) - diam (univ : Set Y) ≤ edwardsDist X Y := by
  obtain ⟨f, hf⟩ := hasMapWithin_edwardsDist X Y
  rw [sub_le_iff_le_add]
  refine diam_le_of_forall_dist_le (add_nonneg edwardsDist_nonneg diam_nonneg) fun x _ x' _ ↦ ?_
  have h1 := (abs_le.1 (hf x x')).1
  have h2 := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ (f x)) (mem_univ (f x'))
  linarith

omit [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] in
/-- A family of pairs of points with nearly equal distances, whose first points exhaust `X`, gives a
map from `X` to `Y`. -/
theorem HasMapWithin.of_surjective {I : Type*} {a : I → X} (ha : Function.Surjective a) (b : I → Y)
    {ε : ℝ} (h : ∀ i j, |dist (b i) (b j) - dist (a i) (a j)| ≤ ε) : HasMapWithin X Y ε :=
  ⟨fun x ↦ b (Function.surjInv ha x), fun x x' ↦ by
    simpa only [Function.surjInv_eq ha] using h (Function.surjInv ha x) (Function.surjInv ha x')⟩

end Maps

/-- The isometry classes of nonempty compact metric spaces, with the distance by maps in both
directions. -/
def EdwardsSpace : Type := GHSpace

namespace EdwardsSpace

/-- The isometry classes are the points of the Gromov–Hausdorff space. -/
def ofGHSpace : GHSpace ≃ EdwardsSpace := Equiv.refl _

/-- A representative of an isometry class. -/
abbrev Rep (p : EdwardsSpace) : Type := (ofGHSpace.symm p).Rep

instance : Dist EdwardsSpace := ⟨fun p q ↦ edwardsDist p.Rep q.Rep⟩

theorem dist_def (p q : EdwardsSpace) : dist p q = edwardsDist p.Rep q.Rep := rfl

/-- The distance is a metric on the set of isometry classes of compact metric spaces. -/
instance : MetricSpace EdwardsSpace where
  dist_self _ := edwardsDist_eq_zero_iff.2 ⟨IsometryEquiv.refl _⟩
  dist_comm _ _ := edwardsDist_comm
  dist_triangle _ _ _ := edwardsDist_triangle
  eq_of_dist_eq_zero {p q} h := by
    have h' := toGHSpace_eq_toGHSpace_iff_isometryEquiv.2 (edwardsDist_eq_zero_iff.1 h)
    rw [GHSpace.toGHSpace_rep, GHSpace.toGHSpace_rep] at h'
    exact ofGHSpace.symm.injective h'

/-- The class of a nonempty compact metric space. -/
def mk (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] : EdwardsSpace :=
  ofGHSpace (toGHSpace X)

theorem dist_mk_mk (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] : dist (mk X) (mk Y) = edwardsDist X Y := by
  have hX := edwardsDist_eq_zero_iff.2 (GHSpace.nonempty_isometryEquiv_rep (X := X))
  have hY := edwardsDist_eq_zero_iff.2 (GHSpace.nonempty_isometryEquiv_rep (X := Y))
  have h1 := edwardsDist_triangle (X := (mk X).Rep) (Y := X) (Z := (mk Y).Rep)
  have h2 := edwardsDist_triangle (X := X) (Y := Y) (Z := (mk Y).Rep)
  have h3 := edwardsDist_triangle (X := X) (Y := (mk X).Rep) (Z := Y)
  have h4 := edwardsDist_triangle (X := (mk X).Rep) (Y := (mk Y).Rep) (Z := Y)
  have hX' : edwardsDist X (mk X).Rep = 0 := edwardsDist_comm.trans hX
  have hY' : edwardsDist Y (mk Y).Rep = 0 := edwardsDist_comm.trans hY
  have hX : edwardsDist (mk X).Rep X = 0 := hX
  have hY : edwardsDist (mk Y).Rep Y = 0 := hY
  rw [dist_def]
  linarith

theorem mk_rep (p : EdwardsSpace) : mk p.Rep = p := GHSpace.toGHSpace_rep _

/-- The distance is at most twice the Gromov–Hausdorff distance. -/
theorem dist_le_two_mul (p q : GHSpace) : dist (ofGHSpace p) (ofGHSpace q) ≤ 2 * dist p q := by
  have h := edwardsDist_le_two_mul_dist (X := p.Rep) (Y := q.Rep)
  rwa [GHSpace.toGHSpace_rep, GHSpace.toGHSpace_rep] at h

/-- The identity from the Gromov–Hausdorff space is continuous. -/
theorem continuous_ofGHSpace : Continuous ofGHSpace :=
  (LipschitzWith.of_dist_le_mul (K := 2) dist_le_two_mul).continuous

/-- The space is separable. -/
instance separableSpace : TopologicalSpace.SeparableSpace EdwardsSpace :=
  ofGHSpace.surjective.denseRange.separableSpace continuous_ofGHSpace

/-- The finite metric spaces are dense. -/
theorem dense_finite : Dense {p : EdwardsSpace | Finite p.Rep} := by
  have h := ofGHSpace.surjective.denseRange.dense_image continuous_ofGHSpace GHSpace.dense_finite
  refine h.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hp

/-- Connected finite graphs with straight edges are dense in the set of connected spaces. -/
theorem dense_graphs : {p : EdwardsSpace | ConnectedSpace p.Rep} ⊆
    closure {p : EdwardsSpace | GHSpace.IsSegmentGraph p.Rep} := fun p hp ↦ by
  have h : ofGHSpace.symm p ∈ closure {p : GHSpace | GHSpace.IsSegmentGraph p.Rep} := by
    rw [GHSpace.closure_graphs]
    exact hp
  refine closure_mono ?_ (image_closure_subset_closure_image continuous_ofGHSpace ⟨_, h, rfl⟩)
  rintro _ ⟨q, hq, rfl⟩
  exact hq

/-- Multiplication of the metric by `t`. -/
def scale (t : ℝ) (p : EdwardsSpace) : EdwardsSpace := mk (GHSpace.scaleSet p.Rep t)

theorem scale_eq (t : ℝ) (p : EdwardsSpace) :
    scale t p = ofGHSpace (GHSpace.scale t (ofGHSpace.symm p)) := rfl

theorem hasMapWithin_scale {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {ε : ℝ} (h : HasMapWithin X Y ε) (t : ℝ) :
    HasMapWithin (GHSpace.scaleSet X t) (GHSpace.scaleSet Y t) (|t| * ε) := by
  obtain ⟨f, hf⟩ := h
  refine .of_surjective (GHSpace.scalePoint_surjective t) (fun x ↦ GHSpace.scalePoint t (f x))
    fun x x' ↦ ?_
  rw [GHSpace.dist_scalePoint, GHSpace.dist_scalePoint, ← mul_sub, abs_mul, abs_abs]
  exact mul_le_mul_of_nonneg_left (hf x x') (abs_nonneg t)

theorem dist_scale_scale_le (t : ℝ) (p q : EdwardsSpace) :
    dist (scale t p) (scale t q) ≤ |t| * dist p q := by
  rw [scale, scale, dist_mk_mk]
  refine edwardsDist_le (mul_nonneg (abs_nonneg t) dist_nonneg)
    (hasMapWithin_scale (hasMapWithin_edwardsDist _ _) t) (hasMapWithin_scale ?_ t)
  rw [dist_comm]
  exact hasMapWithin_edwardsDist _ _

/-- The space is contractible. -/
theorem contractibleSpace : ContractibleSpace EdwardsSpace :=
  GHSpace.contractibleSpace_of_scaling scale (mk PUnit.{1})
    (fun p ↦ congrArg ofGHSpace (GHSpace.scale_zero _))
    (fun p ↦ congrArg ofGHSpace (GHSpace.scale_one _))
    (fun t ht p q ↦ (dist_scale_scale_le t p q).trans (by
      rw [abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left dist_nonneg ht.2))
    (fun p ↦ diam (univ : Set p.Rep)) fun s t p ↦ by
      have h1 := dist_le_two_mul (GHSpace.scale s (ofGHSpace.symm p))
        (GHSpace.scale t (ofGHSpace.symm p))
      have h2 := GHSpace.dist_scale_left_le s t (ofGHSpace.symm p)
      rw [← scale_eq, ← scale_eq] at h1
      linarith

/-- The ray `[0, ∞)` embeds isometrically: the class of the space `{0, t}` depends isometrically on
`t ≥ 0`. In particular, the space is unbounded. -/
theorem exists_isometry_ray : ∃ r : NNReal → EdwardsSpace, Isometry r := by
  refine ⟨fun t ↦ mk (GHSpace.twoPoint t), Isometry.of_dist_eq fun s t ↦ ?_⟩
  have hdiam (t : NNReal) : diam (univ : Set (GHSpace.twoPoint t)) = t := by
    have h0 : (0 : ℝ) ≤ t := t.2
    refine le_antisymm (diam_le_of_forall_dist_le h0 ?_) ?_
    · rintro ⟨x, rfl | rfl⟩ - ⟨y, rfl | rfl⟩ - <;>
        simp [Subtype.dist_eq, Real.dist_eq]
    · have h := dist_le_diam_of_mem (s := (univ : Set (GHSpace.twoPoint t)))
        isCompact_univ.isBounded (mem_univ ⟨0, .inl rfl⟩) (mem_univ ⟨(t : ℝ), .inr rfl⟩)
      simpa [Subtype.dist_eq, Real.dist_eq] using h
  let a (t : ℝ) (i : Bool) : GHSpace.twoPoint t := if i then ⟨t, .inr rfl⟩ else ⟨0, .inl rfl⟩
  have ha (t : ℝ) : Function.Surjective (a t) := by
    rintro ⟨x, rfl | rfl⟩
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hd (t : NNReal) (i j : Bool) : dist (a t i) (a t j) = if i = j then 0 else (t : ℝ) := by
    cases i <;> cases j <;> simp [a, Subtype.dist_eq, Real.dist_eq]
  have hle (s t : NNReal) : HasMapWithin (GHSpace.twoPoint s) (GHSpace.twoPoint t)
      |(s : ℝ) - t| := by
    refine .of_surjective (ha s) (a t) fun i j ↦ ?_
    rw [hd, hd]
    split_ifs
    · simp
    · rw [abs_sub_comm]
  rw [dist_mk_mk, NNReal.dist_eq]
  refine le_antisymm (edwardsDist_le (abs_nonneg _) (hle s t)
    (by rw [abs_sub_comm]; exact hle t s)) ?_
  have h1 := diam_sub_diam_le_edwardsDist (X := GHSpace.twoPoint s) (Y := GHSpace.twoPoint t)
  have h2 := diam_sub_diam_le_edwardsDist (X := GHSpace.twoPoint t) (Y := GHSpace.twoPoint s)
  rw [hdiam, hdiam] at h1 h2
  rw [edwardsDist_comm] at h2
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

/-- The Hilbert cube embeds topologically. In particular, the space is infinite-dimensional. -/
theorem exists_isEmbedding_cube : ∃ f : (ℕ → unitInterval) → EdwardsSpace, IsEmbedding f := by
  obtain ⟨f, hf⟩ := GHSpace.exists_isEmbedding_cube
  exact ⟨ofGHSpace ∘ f, ((continuous_ofGHSpace.comp hf.continuous).isClosedEmbedding
    (ofGHSpace.injective.comp hf.injective)).isEmbedding⟩

/-- No neighborhood of a point is totally bounded. -/
theorem not_totallyBounded_of_mem_nhds {p : EdwardsSpace} {U : Set EdwardsSpace} (hU : U ∈ 𝓝 p) :
    ¬ TotallyBounded U := by
  intro hb
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  -- Work with a simplex of edge length `r / 2`.
  have hr' : 0 < r / 2 := half_pos hr
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.1 hb (r / 2 / 2) (by positivity)
  obtain ⟨n, hn⟩ := GHSpace.exists_forall_exists_dist_lt
    (T := ofGHSpace.symm '' T) (hT.image _) hr'
  let P := p.Rep × GHSpace.simplexVertices (r / 2) n
  have hP : mk P ∈ U := hrU (mem_ball.2 (by
    have h := GHSpace.dist_prod_simplexVertices_le p.Rep hr'.le n
    have h' := edwardsDist_le_two_mul_dist (X := P) (Y := p.Rep)
    rw [← dist_mk_mk, mk_rep] at h'
    linarith))
  obtain ⟨q, hq, hPq⟩ : ∃ q ∈ T, dist (mk P) q < r / 2 / 2 := by simpa using hcover hP
  rw [← mk_rep q, dist_mk_mk] at hPq
  obtain ⟨f, hf⟩ := hasMapWithin_edwardsDist P q.Rep
  let x₀ : p.Rep := Classical.arbitrary _
  obtain ⟨i, j, hij, h⟩ := hn _ ⟨q, hq, rfl⟩ fun i ↦ f (x₀, ⟨_, i, rfl⟩)
  have h4 := (abs_le.1 (hf (x₀, ⟨_, i, rfl⟩) (x₀, ⟨_, j, rfl⟩))).1
  rw [Prod.dist_eq, Subtype.dist_eq, dist_self, GHSpace.dist_single_single hr'.le hij,
    max_eq_right hr'.le] at h4
  linarith

/-- The space is not locally compact. -/
theorem not_locallyCompactSpace : ¬ LocallyCompactSpace EdwardsSpace := fun _ ↦ by
  obtain ⟨K, hK, hK'⟩ := exists_compact_mem_nhds (mk PUnit.{1})
  exact not_totallyBounded_of_mem_nhds hK' hK.totallyBounded

end EdwardsSpace

end TopComb
