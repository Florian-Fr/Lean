module

public import TopComb.EquivariantHomotopy.Suspension.Iterated
public import TopComb.EquivariantHomotopy.StableTheory.DoubleCylinder
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pushing maps of disks into a product off the big cells

Let `Z` be a pointed space of the form `S^d ∧ Y`, where the base point of `Y` is a deformation
retract of a neighbourhood. A map of a disk to `Z` can be deformed, by stretching the sphere from a
point `a` near its centre, such that afterwards only a small neighbourhood of the preimage of `a` is
not mapped to the base point. If finitely many maps to spaces of this kind are given, then for
dimensional reasons the points `a` can be chosen such that these neighbourhoods are disjoint. In
this way maps of `Dⁿ` into a finite product `∏ Z_j` are deformed into the subspace of the points
with at most one coordinate different from the base point.

* `TopComb.HasDiskPushing d z₀`: the property of a pointed space which is used;
* `TopComb.IsRelSmash.hasDiskPushing`: the spaces `S^d ∧ Y` have it;
* `TopComb.exists_avoiding_points`: the choice of the points `a`;
* `TopComb.hasDiskLifting_of_embedding`: the homotopy lifting property of embeddings `f : W → Z`
  such that maps of disks to `Z` can be deformed into the image.

This is the argument for the connectivity on p. 147 of T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval Module TauCeti

namespace TopComb

/-! ### Deformations into the image of an embedding -/

/-- The radial map of the disk which takes the points of norm at least `1/2` to the boundary. -/
def squeezeDisk (n : ℕ) (x : CubeDisk n) : Fin n → ℝ := (max (1 / 2) ‖(x : Fin n → ℝ)‖)⁻¹ • x.1

theorem norm_squeezeDisk_le {n : ℕ} (x : CubeDisk n) : ‖squeezeDisk n x‖ ≤ 1 := by
  have h : 0 < max (1 / 2) ‖(x : Fin n → ℝ)‖ := lt_max_of_lt_left (by norm_num)
  rw [squeezeDisk, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact le_max_right _ _

theorem norm_squeezeDisk {n : ℕ} {x : CubeDisk n} (hx : 1 / 2 ≤ ‖(x : Fin n → ℝ)‖) :
    ‖squeezeDisk n x‖ = 1 := by
  have h : 0 < ‖(x : Fin n → ℝ)‖ := lt_of_lt_of_le (by norm_num) hx
  rw [squeezeDisk, max_eq_right hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

theorem continuous_squeezeDisk (n : ℕ) : Continuous (squeezeDisk n) :=
  ((continuous_const.max (continuous_norm.comp continuous_subtype_val)).inv₀ fun x ↦
    (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul continuous_subtype_val

/-- Let `f : W → Z` be an embedding. If each map of `Dⁿ` to `Z` can be deformed into the image of
`f` by a homotopy which takes the points over the image to the image, then `f` has the disk lifting
property in dimension `n`. -/
theorem hasDiskLifting_of_embedding {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {f : C(W, Z)} (hf : IsEmbedding f) {n : ℕ} (h : ∀ b : C(CubeDisk n, Z),
      ∃ F : C(I × CubeDisk n, Z), (∀ x, F (0, x) = b x) ∧
        (∀ t x, b x ∈ range f → F (t, x) ∈ range f) ∧ ∀ x, F (1, x) ∈ range f) :
    HasDiskLifting f n := by
  refine .of_homotopicRel (IsDiskPair.cubeDisk n) fun a b hab ↦ ?_
  have hmem : ∀ (t : I) (x : CubeDisk n),
      (1 - (t : ℝ)) • x.1 + (t : ℝ) • squeezeDisk n x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 :=
    fun t x ↦ (convex_closedBall (0 : Fin n → ℝ) 1) x.2
      (mem_closedBall_zero_iff.2 (norm_squeezeDisk_le x)) (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel _ _)
  let s : C(I × CubeDisk n, CubeDisk n) := ⟨fun p ↦ ⟨_, hmem p.1 p.2⟩, by
    have h1 := (continuous_squeezeDisk n).comp (continuous_snd (X := I))
    exact Continuous.subtype_mk (by fun_prop) _⟩
  have hs0 : ∀ x, s (0, x) = x := fun x ↦ Subtype.ext (by simp [s])
  have hs1 : ∀ x, (s (1, x)).1 = squeezeDisk n x := fun x ↦ by simp [s]
  have hsB : ∀ t, ∀ x ∈ CubeDisk.boundary n, s (t, x) = x := fun t x hx ↦ by
    have hx' : ‖(x : Fin n → ℝ)‖ = 1 := hx
    refine Subtype.ext ?_
    change (1 - (t : ℝ)) • x.1 + (t : ℝ) • squeezeDisk n x = x.1
    rw [squeezeDisk, hx', max_eq_right (by norm_num), inv_one, one_smul, ← add_smul,
      sub_add_cancel, one_smul]
  -- after the squeezing the outer part of the disk is mapped to the image of `f`
  let b' : C(CubeDisk n, Z) := b.comp (s.comp ⟨fun x ↦ (1, x), by fun_prop⟩)
  have hb' : ∀ x : CubeDisk n, 1 / 2 ≤ ‖(x : Fin n → ℝ)‖ → b' x ∈ range f := fun x hx ↦ by
    have h1 : s (1, x) ∈ CubeDisk.boundary n := by
      change ‖(s (1, x)).1‖ = 1
      rw [hs1, norm_squeezeDisk hx]
    exact ⟨a ⟨_, h1⟩, (hab ⟨_, h1⟩).symm⟩
  obtain ⟨F, hF0, hFf, hF1⟩ := h b'
  let τ : C(CubeDisk n, I) := ⟨fun x ↦ projIcc 0 1 zero_le_one (2 - 2 * ‖(x : Fin n → ℝ)‖),
    continuous_projIcc.comp (by fun_prop)⟩
  have hτB : ∀ x ∈ CubeDisk.boundary n, τ x = 0 := fun x hx ↦ by
    have hx' : ‖(x : Fin n → ℝ)‖ = 1 := hx
    change projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖(x : Fin n → ℝ)‖) = 0
    exact projIcc_of_le_left zero_le_one (by rw [hx']; norm_num)
  have hend : ∀ x, F (τ x, x) ∈ range f := fun x ↦ by
    rcases le_total (1 / 2) ‖(x : Fin n → ℝ)‖ with hx | hx
    · exact hFf _ _ (hb' x hx)
    · have h1 : τ x = 1 := by
        change projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖(x : Fin n → ℝ)‖) = 1
        exact projIcc_of_right_le zero_le_one (by linarith)
      rw [h1]
      exact hF1 x
  choose a' ha' using hend
  have ha'c : Continuous a' := hf.continuous_iff.2 (by
    rw [show f ∘ a' = fun x ↦ F (τ x, x) from funext ha']
    fun_prop)
  have hbB : ∀ x ∈ CubeDisk.boundary n, b' x = b x := fun x hx ↦ congrArg b (hsB 1 x hx)
  refine ⟨⟨a', ha'c⟩, fun x ↦ hf.injective ?_, ContinuousMap.HomotopicRel.trans (g := b')
    ⟨{ toFun := fun p ↦ b (s p)
       continuous_toFun := by fun_prop
       map_zero_left := fun x ↦ congrArg b (hs0 x)
       map_one_left := fun x ↦ rfl
       prop' := fun t x hx ↦ congrArg b (hsB t x hx) }⟩
    ⟨{ toFun := fun p ↦ F (p.1 * τ p.2, p.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun x ↦ (congrArg (fun t ↦ F (t, x)) (zero_mul _)).trans (hF0 x)
       map_one_left := fun x ↦ (congrArg (fun t ↦ F (t, x)) (one_mul _)).trans (ha' x).symm
       prop' := fun t x hx ↦ ?_ }⟩⟩
  · refine (ha' x).trans ?_
    rw [hτB x x.2, hF0, hbB x x.2, hab]
  · change F (t * τ x, x) = b' x
    rw [hτB x hx, mul_zero, hF0]

/-! ### General position -/

/-- A differentiable map to a space of larger dimension stays away from the points of a dense open
set of parameters. -/
theorem isOpen_dense_avoiding {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : E → F}
    (hg : Differentiable ℝ g) (hEF : finrank ℝ E < finrank ℝ F) {L : V →ₗ[ℝ] F}
    (hL : Function.Surjective L) {K : Set E} (hK : IsCompact K) :
    IsOpen {a : V | L a ∉ g '' K} ∧ Dense {a : V | L a ∉ g '' K} ∧
      ∀ a, L a ∉ g '' K → ∃ η > 0, ∀ x ∈ K, η ≤ dist (g x) (L a) := by
  have h1 : IsOpen (g '' K)ᶜ := (hK.image hg.continuous).isClosed.isOpen_compl
  refine ⟨h1.preimage L.continuous_of_finiteDimensional, ?_, fun a ha ↦ ?_⟩
  · exact ((hg.dense_compl_range_of_finrank_lt_finrank hEF).mono
      (compl_subset_compl.2 (image_subset_range g K))).preimage
        (L.isOpenMap_of_finiteDimensional hL)
  · obtain ⟨η, hη, h2⟩ := Metric.isOpen_iff.1 h1 (L a) ha
    exact ⟨η, hη, fun x hx ↦ not_lt.1 fun h3 ↦ h2 h3 ⟨x, hx, rfl⟩⟩

/-- **The choice of the points.** Let `w_j : E → ℝ^{d_j}`, `j ∈ J`, be finitely many differentiable
maps and `K ⊆ E` compact. If `dim E < d_i + d_j` for `i ≠ j` and `dim E < d_j` for `j ∉ S`, then
there are points `a_j` such that no `x ∈ K` has two coordinates `w_i(x)`, `w_j(x)` near `a_i` and
`a_j`, and no `w_j(x)` is near `a_j` for `j ∉ S`. The points can be found in each open set. -/
theorem exists_avoiding_points {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] {d : J → ℕ} {w : ∀ j, E → Fin (d j) → ℝ}
    (hw : ∀ j, Differentiable ℝ (w j)) {K : Set E} (hK : IsCompact K) {S : Set J}
    (hS : ∀ i j, i ≠ j → finrank ℝ E < d i + d j) (hS' : ∀ j ∉ S, finrank ℝ E < d j)
    {O : Set (∀ j, Fin (d j) → ℝ)} (hO : IsOpen O) (hO' : O.Nonempty) :
    ∃ a ∈ O, ∃ η > 0, (∀ i j, i ≠ j → ∀ x ∈ K, η ≤ dist (w i x) (a i) ∨ η ≤ dist (w j x) (a j)) ∧
      ∀ j ∉ S, ∀ x ∈ K, η ≤ dist (w j x) (a j) := by
  classical
  let V := ∀ j, Fin (d j) → ℝ
  have h1 : ∀ p : {p : J × J // p.1 ≠ p.2}, _ := fun p ↦ isOpen_dense_avoiding (V := V)
    ((hw p.1.1).prodMk (hw p.1.2)) (by simpa using hS _ _ p.2)
    (L := (LinearMap.proj p.1.1).prod (LinearMap.proj p.1.2)) (fun v ↦
      ⟨Function.update (Function.update 0 p.1.1 v.1) p.1.2 v.2, Prod.ext
        ((Function.update_of_ne p.2 _ _).trans (Function.update_self _ _ _))
        (Function.update_self _ _ _)⟩) hK
  have h2 : ∀ j : {j : J // j ∉ S}, _ := fun j ↦ isOpen_dense_avoiding (V := V) (hw j.1)
    (by simpa using hS' _ j.2) (L := LinearMap.proj j.1) (Function.surjective_eval j.1) hK
  have h3 := dense_iInter_of_isOpen (fun p ↦ (h1 p).1) fun p ↦ (h1 p).2.1
  have h4 := dense_iInter_of_isOpen (fun j ↦ (h2 j).1) fun j ↦ (h2 j).2.1
  have h5 := h3.inter_of_isOpen_left h4 (isOpen_iInter_of_finite fun p ↦ (h1 p).1)
  obtain ⟨a, haO, ha, ha'⟩ := h5.inter_open_nonempty O hO hO'
  choose η hη hη' using fun p ↦ (h1 p).2.2 a (mem_iInter.1 ha p)
  choose ζ hζ hζ' using fun j ↦ (h2 j).2.2 a (mem_iInter.1 ha' j)
  obtain ⟨ε, ⟨h6, h7⟩, hε⟩ := ((Filter.eventually_all.2 fun p ↦ Ioc_mem_nhdsGT (hη p)).and
    (Filter.eventually_all.2 fun j ↦ Ioc_mem_nhdsGT (hζ j)) |>.and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨a, haO, ε, hε, fun i j hij x hx ↦ ?_, fun j hj x hx ↦ (h7 ⟨j, hj⟩).2.trans (hζ' _ x hx)⟩
  exact le_max_iff.1 ((h6 ⟨(i, j), hij⟩).2.trans (hη' ⟨(i, j), hij⟩ x hx))

/-! ### Stretching a cube from a point -/

/-- The cut-off function of the stretching. -/
def stretchBound (p : ℝ) : ℝ := max 0 (8 * p - 2)

/-- The coordinate `p` moved away from `a`, in the direction `q - a`, with speed at most
`stretchBound`; then the interval is stretched from its centre. -/
def stretchCoord (s a : ℝ) (t p : I) (q : ℝ) : I :=
  let p' := projIcc (0 : ℝ) 1 zero_le_one
    (p + t * max (-stretchBound (1 - p)) (min (s * (q - a)) (stretchBound p)))
  projIcc (0 : ℝ) 1 zero_le_one (p' + t * (p' - 1 / 2))

theorem stretchCoord_time_zero (s a : ℝ) (p : I) (q : ℝ) : stretchCoord s a 0 p q = p := by
  simp [stretchCoord]

/-- Points near the lower end stay there. -/
theorem stretchCoord_of_le {s a : ℝ} {t p : I} {q : ℝ} (hp : (p : ℝ) ≤ 1 / 4) :
    ∃ p' : I, (p' : ℝ) ≤ p ∧ stretchCoord s a t p q =
      projIcc (0 : ℝ) 1 zero_le_one (p' + t * (p' - 1 / 2)) := by
  refine ⟨_, ?_, rfl⟩
  have h1 : stretchBound p = 0 := max_eq_left (by linarith)
  have h2 : 0 ≤ stretchBound (1 - p) := le_max_left _ _
  have h3 : max (-stretchBound (1 - p)) (min (s * (q - a)) (stretchBound p)) ≤ 0 :=
    max_le (by linarith) (by rw [h1]; exact min_le_right _ _)
  rw [coe_projIcc]
  refine max_le p.2.1 ((min_le_right _ _).trans ?_)
  have := mul_nonpos_of_nonneg_of_nonpos t.2.1 h3
  linarith

/-- Points near the upper end stay there. -/
theorem stretchCoord_of_ge {s a : ℝ} {t p : I} {q : ℝ} (hp : 3 / 4 ≤ (p : ℝ)) :
    ∃ p' : I, (p : ℝ) ≤ p' ∧ stretchCoord s a t p q =
      projIcc (0 : ℝ) 1 zero_le_one (p' + t * (p' - 1 / 2)) := by
  refine ⟨_, ?_, rfl⟩
  have h1 : stretchBound (1 - p) = 0 := max_eq_left (by linarith)
  have h3 : 0 ≤ max (-stretchBound (1 - p)) (min (s * (q - a)) (stretchBound p)) :=
    le_max_of_le_left (by rw [h1, neg_zero])
  rw [coe_projIcc]
  have := mul_nonneg t.2.1 h3
  exact le_max_of_le_right (le_min p.2.2 (by linarith))

theorem stretchCoord_zero (s a : ℝ) (t : I) (q : ℝ) : stretchCoord s a t 0 q = 0 := by
  obtain ⟨p', h, h'⟩ := stretchCoord_of_le (s := s) (a := a) (t := t) (p := 0) (q := q) (by simp)
  rw [h']
  have h0 : (p' : ℝ) = 0 := le_antisymm h p'.2.1
  exact projIcc_of_le_left zero_le_one (by rw [h0]; linarith [t.2.1])

theorem stretchCoord_one (s a : ℝ) (t : I) (q : ℝ) : stretchCoord s a t 1 q = 1 := by
  obtain ⟨p', h, h'⟩ := stretchCoord_of_ge (s := s) (a := a) (t := t) (p := 1) (q := q)
    (by norm_num)
  rw [h']
  have h1 : (p' : ℝ) = 1 := le_antisymm p'.2.2 h
  exact projIcc_of_right_le zero_le_one (by rw [h1]; linarith [t.2.1])

/-- At the end of the stretching the points outside of `[1/4, 3/4]` are at an end point. -/
theorem stretchCoord_time_one_of_notMem {s a : ℝ} {p : I} {q : ℝ}
    (hp : ¬ (1 / 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 3 / 4)) :
    stretchCoord s a 1 p q = 0 ∨ stretchCoord s a 1 p q = 1 := by
  rcases not_and_or.1 hp with hp | hp
  · obtain ⟨p', h, h'⟩ := stretchCoord_of_le (s := s) (a := a) (t := 1) (q := q) (not_le.1 hp).le
    exact .inl (h'.trans (projIcc_of_le_left zero_le_one (by push_cast; linarith [not_le.1 hp])))
  · obtain ⟨p', h, h'⟩ := stretchCoord_of_ge (s := s) (a := a) (t := 1) (q := q) (not_le.1 hp).le
    exact .inr (h'.trans (projIcc_of_right_le zero_le_one (by push_cast; linarith [not_le.1 hp])))

/-- At the end of the stretching a point `p` is at an end point if `q` is near `p` but not near
`a`. -/
theorem stretchCoord_time_one_of_far {s a : ℝ} {p : I} {q : ℝ} (ha : a ∈ Ioo (7 / 16 : ℝ) (9 / 16))
    (hq : |q - p| ≤ 1 / 16) (hs : 1 ≤ s * |q - a|) :
    stretchCoord s a 1 p q = 0 ∨ stretchCoord s a 1 p q = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  rcases le_total 0 (q - a) with h | h
  · rw [abs_of_nonneg h] at hs
    have h3 : 1 ≤ stretchBound p := le_max_of_le_right (by linarith [ha.1])
    have h4 : 1 ≤ max (-stretchBound (1 - p)) (min (s * (q - a)) (stretchBound p)) :=
      le_max_of_le_right (le_min hs h3)
    refine .inr ?_
    have h5 : projIcc (0 : ℝ) 1 zero_le_one (p + ((1 : I) : ℝ) *
        max (-stretchBound (1 - p)) (min (s * (q - a)) (stretchBound p))) = 1 :=
      projIcc_of_right_le zero_le_one (by push_cast; linarith [p.2.1])
    rw [stretchCoord, h5]
    exact projIcc_of_right_le zero_le_one (by push_cast; norm_num)
  · rw [abs_of_nonpos h] at hs
    have h3 : 1 ≤ stretchBound (1 - p) := le_max_of_le_right (by linarith [ha.2])
    have h4 : max (-stretchBound (1 - p)) (min (s * (q - a)) (stretchBound p)) ≤ -1 :=
      max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    refine .inl ?_
    have h5 : projIcc (0 : ℝ) 1 zero_le_one (p + ((1 : I) : ℝ) *
        max (-stretchBound (1 - p)) (min (s * (q - a)) (stretchBound p))) = 0 :=
      projIcc_of_le_left zero_le_one (by push_cast; linarith [p.2.2])
    rw [stretchCoord, h5]
    exact projIcc_of_le_left zero_le_one (by push_cast; norm_num)

theorem continuous_stretchCoord (s a : ℝ) :
    Continuous fun x : (I × I) × ℝ ↦ stretchCoord s a x.1.1 x.1.2 x.2 := by
  have h1 : Continuous stretchBound := by unfold stretchBound; fun_prop
  have h2 : Continuous fun x : (I × I) × ℝ ↦ projIcc (0 : ℝ) 1 zero_le_one
      (x.1.2 + x.1.1 * max (-stretchBound (1 - x.1.2))
        (min (s * (x.2 - a)) (stretchBound x.1.2))) := by
    refine continuous_projIcc.comp ?_
    fun_prop
  unfold stretchCoord
  exact continuous_projIcc.comp (by fun_prop)

/-! ### Spaces of the form `S^d ∧ Y` -/

/-- The pointed space `(Z, z₀)` **admits pushing off cells of dimension** `d`: for each map
`f : Dⁿ → Z` there is a coordinate map `u : ℝⁿ → ℝ^d` with the following property. If `q` is close
to `u` and `a` is a point near the centre of the cube, then `f` is homotopic, relative to the
preimage of the base point, to a map which takes all points `x` with `|q(x) - a| ≥ η` to the base
point. -/
def HasDiskPushing (d : ℕ) {Z : Type*} [TopologicalSpace Z] (z₀ : Z) : Prop :=
  ∀ (n : ℕ) (f : C(CubeDisk n, Z)), ∃ u : C(Fin n → ℝ, Fin d → ℝ),
    ∀ q : C(Fin n → ℝ, Fin d → ℝ), (∀ x k, |q x k - u x k| ≤ 1 / 16) →
      ∀ a : Fin d → ℝ, (∀ k, a k ∈ Ioo (7 / 16 : ℝ) (9 / 16)) → ∀ η > 0,
        ∃ F : C(I × CubeDisk n, Z), (∀ x, F (0, x) = f x) ∧ (∀ t x, f x = z₀ → F (t, x) = z₀) ∧
          ∀ x : CubeDisk n, η ≤ dist (q x) a → F (1, x) = z₀

/-- **The spaces** `S^d ∧ Y`, for `Y` with a base point which is a deformation retract of a
neighbourhood, admit pushing off cells of dimension `d`. -/
theorem IsRelSmash.hasDiskPushing {d : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y₀ : Y} {z₀ : Z} {μ : C((Fin d → I) × Y, Z)}
    (h : IsRelSmash (Cube.boundary (Fin d)) y₀ μ z₀) (r : C(I × Y, Y)) (w : C(Y, I))
    (hr0 : ∀ y, r (0, y) = y) (hry : ∀ t, r (t, y₀) = y₀) (hw0 : w y₀ = 0)
    (hw : ∀ y, w y ≠ 1 → r (1, y) = y₀) : HasDiskPushing d z₀ := by
  intro n f
  -- the closed set of the points with central first coordinate and second coordinate far from `y₀`
  let M : Set ((Fin d → I) × Y) :=
    {p | (∀ k, 1 / 4 ≤ (p.1 k : ℝ) ∧ (p.1 k : ℝ) ≤ 3 / 4) ∧ w p.2 = 1}
  have hM : IsClosed M := by
    refine IsClosed.inter (s₁ := {p : (Fin d → I) × Y |
      ∀ k, 1 / 4 ≤ (p.1 k : ℝ) ∧ (p.1 k : ℝ) ≤ 3 / 4}) ?_ (isClosed_singleton.preimage
        (f := fun p : (Fin d → I) × Y ↦ w p.2) (by fun_prop))
    simp only [ofPred_forall]
    have hk : ∀ k, Continuous fun p : (Fin d → I) × Y ↦ (p.1 k : ℝ) := fun k ↦ by fun_prop
    exact isClosed_iInter fun k ↦ (isClosed_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).preimage (hk k)
  have hMne : ∀ p ∈ M, ¬ (p.1 ∈ Cube.boundary (Fin d) ∨ p.2 = y₀) := by
    rintro p ⟨h1, h2⟩ (⟨k, h3 | h3⟩ | h3)
    · have h4 := (h1 k).1
      rw [h3] at h4
      norm_num at h4
    · have h4 := (h1 k).2
      rw [h3] at h4
      norm_num at h4
    · rw [h3, hw0] at h2
      exact zero_ne_one h2
  have hμM : IsClosedEmbedding fun p : M ↦ μ p := by
    refine .of_continuous_injective_isClosedMap (by fun_prop) (fun p q hpq ↦ ?_) fun F hF ↦ ?_
    · exact Subtype.ext ((h.eq_of_map_eq _ _ hpq).resolve_right fun h1 ↦ hMne _ p.2 h1.1)
    · rw [← h.isQuotientMap.isClosed_preimage]
      convert hM.isClosedEmbedding_subtypeVal.isClosedMap F hF using 1
      ext q
      constructor
      · rintro ⟨p, hp, hpq⟩
        rcases h.eq_of_map_eq _ _ hpq with h1 | h1
        · exact ⟨p, hp, h1⟩
        · exact absurd h1.1 (hMne _ p.2)
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
  -- the first coordinate on the preimage of this set, and its extension
  let K : Set (CubeDisk n) := f ⁻¹' range fun p : M ↦ μ p
  have hK : IsClosed K := hμM.isClosed_range.preimage f.continuous
  let u₀ : C(K, Fin d → ℝ) := ⟨fun x k ↦
    ((hμM.isEmbedding.toHomeomorph.symm ⟨f x, x.2⟩).1.1 k : ℝ), by
      have h1 : Continuous fun x : K ↦ (⟨f x, x.2⟩ : range fun p : M ↦ μ p) := by fun_prop
      have h2 := hμM.isEmbedding.toHomeomorph.symm.continuous.comp h1
      exact continuous_pi fun k ↦ continuous_subtype_val.comp ((continuous_apply k).comp
        (continuous_fst.comp (continuous_subtype_val.comp h2)))⟩
  have he : IsClosedEmbedding fun x : K ↦ (x.1.1 : Fin n → ℝ) :=
    (Metric.isClosed_closedBall (x := (0 : Fin n → ℝ)) (ε := 1)).isClosedEmbedding_subtypeVal.comp
      hK.isClosedEmbedding_subtypeVal
  obtain ⟨u, hu⟩ := ContinuousMap.exists_extension he u₀
  have hu' : ∀ (x : CubeDisk n) p, f x = μ p → p ∈ M → ∀ k, u x k = (p.1 k : ℝ) := by
    intro x p hx hp k
    have hxK : x ∈ K := ⟨⟨p, hp⟩, hx.symm⟩
    have h1 : hμM.isEmbedding.toHomeomorph.symm ⟨f x, hxK⟩ = ⟨p, hp⟩ :=
      (Homeomorph.symm_apply_eq _).2 (Subtype.ext hx)
    refine (congrArg (fun g : C(K, Fin d → ℝ) ↦ g ⟨x, hxK⟩ k) hu).trans ?_
    exact congrArg (fun m : M ↦ (m.1.1 k : ℝ)) h1
  refine ⟨u, fun q hq a ha η hη ↦ ?_⟩
  -- the deformation of `Z` which depends on the parameter `q`
  let s : ℝ := η⁻¹
  let ψ : C(((Fin d → I) × Y) × (I × (Fin d → ℝ)), (Fin d → I) × Y) :=
    ⟨fun x ↦ (fun k ↦ stretchCoord s (a k) x.2.1 (x.1.1 k) (x.2.2 k), r (x.2.1, x.1.2)), by
      refine (continuous_pi fun k ↦ (continuous_stretchCoord s (a k)).comp
        (f := fun x : ((Fin d → I) × Y) × (I × (Fin d → ℝ)) ↦ ((x.2.1, x.1.1 k), x.2.2 k))
          (by fun_prop)).prodMk (by fun_prop)⟩
  have hψ : ∀ p, (p.1 ∈ Cube.boundary (Fin d) ∨ p.2 = y₀) → ∀ c, μ (ψ (p, c)) = z₀ := by
    rintro p hp c
    refine h.map_eq _ (hp.imp ?_ fun h1 ↦ ?_)
    · rintro ⟨k, h1 | h1⟩
      · exact ⟨k, .inl ((congrArg (stretchCoord s (a k) c.1 · (c.2 k)) h1).trans
          (stretchCoord_zero _ _ _ _))⟩
      · exact ⟨k, .inr ((congrArg (stretchCoord s (a k) c.1 · (c.2 k)) h1).trans
          (stretchCoord_one _ _ _ _))⟩
    · exact (congrArg (fun y ↦ r (c.1, y)) h1).trans (hry c.1)
  have hq' : IsQuotientMap (μ.prodMap (ContinuousMap.id (I × (Fin d → ℝ)))) :=
    h.isQuotientMap.prodMap_id_of_locallyCompact
  have hfib : Function.FactorsThrough (μ.comp ψ)
      (μ.prodMap (ContinuousMap.id (I × (Fin d → ℝ)))) := by
    rintro ⟨p, c⟩ ⟨p', c'⟩ h1
    obtain rfl : c = c' := congrArg Prod.snd h1
    rcases h.eq_of_map_eq p p' (congrArg Prod.fst h1) with rfl | ⟨h2, h3⟩
    · rfl
    · exact (hψ p h2 c).trans (hψ p' h3 c).symm
  let Φ : C(Z × (I × (Fin d → ℝ)), Z) := hq'.lift (μ.comp ψ) hfib
  have hΦ₀ : Φ.comp (μ.prodMap (ContinuousMap.id (I × (Fin d → ℝ)))) = μ.comp ψ :=
    hq'.lift_comp _ _
  have hΦ : ∀ p c, Φ (μ p, c) = μ (ψ (p, c)) := fun p c ↦ DFunLike.congr_fun hΦ₀ (p, c)
  have hc : Continuous fun x : I × CubeDisk n ↦ Φ (f x.2, (x.1, q x.2)) := by fun_prop
  refine ⟨⟨_, hc⟩, fun x ↦ ?_, fun t x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨p, hp⟩ := h.isQuotientMap.surjective (f x)
    change Φ (f x, (0, q x)) = f x
    rw [← hp, hΦ]
    exact congrArg μ (Prod.ext (funext fun k ↦ stretchCoord_time_zero _ _ _ _) (hr0 p.2))
  · obtain ⟨p, hp⟩ := h.isQuotientMap.surjective (f x)
    change Φ (f x, (t, q x)) = z₀
    rw [← hp, hΦ]
    exact hψ p ((h.map_eq_iff p).1 (hp.trans hx)) _
  · obtain ⟨p, hp⟩ := h.isQuotientMap.surjective (f x)
    change Φ (f x, (1, q x)) = z₀
    rw [← hp, hΦ]
    by_cases hwp : w p.2 = 1
    swap
    · exact h.map_eq _ (.inr (hw _ hwp))
    by_cases hbox : ∀ k, 1 / 4 ≤ (p.1 k : ℝ) ∧ (p.1 k : ℝ) ≤ 3 / 4
    swap
    · push Not at hbox
      obtain ⟨k, hk⟩ := hbox
      exact h.map_eq _ (.inl ⟨k, stretchCoord_time_one_of_notMem fun h1 ↦
        absurd h1.2 (not_le.2 (hk h1.1))⟩)
    obtain ⟨k, hk⟩ : ∃ k, η ≤ |q x k - a k| := by
      by_contra hk
      push Not at hk
      exact absurd ((dist_pi_lt_iff hη).2 hk) (not_lt.2 hx)
    refine h.map_eq _ (.inl ⟨k, stretchCoord_time_one_of_far (ha k) ?_ ?_⟩)
    · rw [← hu' x p hp.symm ⟨hbox, hwp⟩ k]
      exact hq x k
    · exact (inv_mul_cancel₀ hη.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hη.le))

end TopComb
