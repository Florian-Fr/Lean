module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import NormedGH.Inclusions
public import NormedGH.Intersection
public import NormedGH.Weak
public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import TopComb.GromovHausdorff.Hausdorff
public import TopComb.Manifold.FundamentalClassModTwo
public import TopComb.Manifold.OpenSubset

/-!
# Theorems 6.1 and 1.1: the strong estimate

Theorem 6.1 of arXiv:2607.18447: if a finite-dimensional normed space `V` with `dim V ≥ 1`
satisfies the intersection property, then `d_H(X, V) ≤ 2 J(V) d_GH(X, V)` for every `X ⊆ V`;
Theorem 1.1, its case `V = ℝⁿ` with the sup-norm.

The proof is the paper's, carried out on the one-point compactification `OnePoint V`, a sphere
of dimension `n = dim V`, with homology coefficients `ℤ/2`. Given a correspondence between `X` and
`V` of distortion `< r`, maps `h : V → X` and `g : X → V` inside it, `ε > 0`,
`a = J(V)(r + ε)` and a point `y` with `|yx| ≥ a` for all `x ∈ X`, consider the three covers
* `N₁`: the balls `B(v; ε/2)`, `v ∈ V`, and `U₁ ∪ {∞}`,
* `N₂`: the balls `B(x; a)`, `x ∈ X`, and `U₂ ∪ {∞}`,
* `N₃`: the balls `B(v; b)`, `v ∈ V`, and `U₃ ∪ {∞}`, with `b = 2a + 2r + ε`,

where `Uₖ = {z | |z cₖ| > Tₖ}` for the centers `c₁ = y`, `c₂ = h(y)`, `c₃ = g(h(y))` and
thresholds `T₃ = t + 1 + |y h(y)|`, `T₂ = T₃ + r + b`, `T₁ = T₂ + r + a`, with `t` from the
intersection property for `ρ = b`. These covers are good: intersections of balls are convex,
intersections of balls with `Uₖ` are contractible by the intersection property, and `Uₖ ∪ {∞}`
is homeomorphic to a ball by the inversion `z ↦ cₖ + (z - cₖ)/|z cₖ|²`. The vertex maps `h` and
`g`, extended by `Uₖ ∪ {∞} ↦ Uₖ₊₁ ∪ {∞}`, are simplicial maps `N₁ → N₂ → N₃`; the first uses
Lemma 5.3 (`VR(X; r + ε) ⊆ Č(X; a)`), and their composite is contiguous to the inclusion
`N₁ ⊆ N₃`. By the homological nerve theorem the inclusion induces an isomorphism on
`Hₙ(OnePoint V) ≠ 0`, while `N₂` has the homology of an open proper subset of `OnePoint V`
(it misses `y`), whose `Hₙ` vanishes. This contradiction shows that the balls `B(x; a)` cover `V`.

## Main results

* `NormedGH.theorem_6_1`, `NormedGH.theorem_6_1_general`: Theorem 6.1, as printed and without
  the hypothesis `d_H(X, V) < ∞`.
* `NormedGH.theorem_1_1`, `NormedGH.theorem_1_1_general`: Theorem 1.1, likewise.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology OnePoint

namespace NormedGH

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The complement of a closed ball, with `∞` -/

/-- The inversion `u ↦ u / ‖u‖²` of `V`, with `0 ↦ 0`. -/
def normInv (u : V) : V := (‖u‖⁻¹ ^ 2) • u

omit [FiniteDimensional ℝ V] in
lemma norm_normInv (u : V) : ‖normInv u‖ = ‖u‖⁻¹ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [normInv]
  · have : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [normInv, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
    field_simp

omit [FiniteDimensional ℝ V] in
lemma normInv_normInv (u : V) : normInv (normInv u) = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [normInv]
  · have : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [normInv, norm_normInv, normInv, smul_smul]
    convert one_smul ℝ u using 2
    field_simp

omit [FiniteDimensional ℝ V] in
lemma continuousAt_normInv {u : V} (hu : u ≠ 0) : ContinuousAt normInv u :=
  (((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hu)).pow 2).smul continuousAt_id

omit [FiniteDimensional ℝ V] in
lemma continuousAt_normInv_sub {c v : V} (hv : v - c ≠ 0) :
    ContinuousAt (fun x : V ↦ normInv (x - c)) v :=
  ContinuousAt.comp (g := normInv) (f := fun x : V ↦ x - c) (continuousAt_normInv hv)
    (continuousAt_id.sub continuousAt_const)

/-- The set `{z | ‖z - c‖ > T} ∪ {∞}` of `OnePoint V`. -/
def outerSet (c : V) (T : ℝ) : Set (OnePoint V) := insert ∞ ((↑) '' {z | T < ‖z - c‖})

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma mem_outerSet_coe {c z : V} {T : ℝ} : (z : OnePoint V) ∈ outerSet c T ↔ T < ‖z - c‖ := by
  simp [outerSet]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma infty_mem_outerSet (c : V) (T : ℝ) : (∞ : OnePoint V) ∈ outerSet c T :=
  mem_insert _ _

lemma isOpen_outerSet (c : V) (T : ℝ) : IsOpen (outerSet c T) := by
  rw [isOpen_iff_of_mem (infty_mem_outerSet c T)]
  have : ((↑) ⁻¹' outerSet c T : Set V)ᶜ = closedBall c T := by
    ext z
    simp [mem_outerSet_coe, dist_eq_norm]
  rw [this]
  exact ⟨isClosed_closedBall, isCompact_closedBall c T⟩

/-- For `T > 0`, `{z | ‖z - c‖ > T} ∪ {∞}` is homeomorphic to the ball `B(c; 1/T)`, by the
inversion `z ↦ c + (z - c)/‖z - c‖²`, `∞ ↦ c`; in particular it is contractible. -/
theorem contractibleSpace_outerSet (c : V) {T : ℝ} (hT : 0 < T) :
    ContractibleSpace (outerSet c T) := by
  classical
  let f : OnePoint V → V := fun x ↦ x.elim c fun v ↦ c + normInv (v - c)
  let g : V → OnePoint V := fun w ↦ if w = c then ∞ else ↑(c + normInv (w - c))
  have hfS : ∀ x ∈ outerSet c T, f x ∈ ball c T⁻¹ := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => simpa [f] using hT
    | coe v =>
      rw [mem_outerSet_coe] at hx
      simp only [f, elim_some, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_normInv]
      exact inv_strictAnti₀ hT hx
  have hgB : ∀ w ∈ ball c T⁻¹, g w ∈ outerSet c T := by
    intro w hw
    by_cases hwc : w = c
    · simp [g, hwc, infty_mem_outerSet]
    · simp only [g, hwc, ↓reduceIte, mem_outerSet_coe, add_sub_cancel_left, norm_normInv]
      have h0 : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
      rw [mem_ball, dist_eq_norm] at hw
      exact lt_inv_of_lt_inv₀ h0 hw
  have hgf : ∀ x ∈ outerSet c T, g (f x) = x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => simp [f, g]
    | coe v =>
      rw [mem_outerSet_coe] at hx
      have hv : v - c ≠ 0 := norm_pos_iff.mp (hT.trans hx)
      have hne : c + normInv (v - c) ≠ c := fun h ↦ by
        have := congrArg norm (add_eq_left.mp h)
        rw [norm_normInv, norm_zero] at this
        exact inv_ne_zero (norm_ne_zero_iff.mpr hv) this
      simp [f, g, hne, normInv_normInv]
  have hfg : ∀ w, f (g w) = w := by
    intro w
    by_cases hwc : w = c
    · simp [f, g, hwc]
    · simp [f, g, hwc, normInv_normInv]
  have hfc : ContinuousOn f (outerSet c T) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    induction x using OnePoint.rec with
    | infty =>
      rw [continuousAt_infty']
      have h1 : Tendsto (fun v : V ↦ ‖v - c‖) (coclosedCompact V) atTop := by
        rw [coclosedCompact_eq_cocompact]
        refine tendsto_atTop_mono (fun v ↦ ?_)
          (tendsto_atTop_add_const_right _ (-‖c‖) tendsto_norm_cocompact_atTop)
        linarith [norm_sub_norm_le v c]
      have h2 : Tendsto (fun v : V ↦ normInv (v - c)) (coclosedCompact V) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have := tendsto_inv_atTop_zero.comp h1
        simpa [norm_normInv, Function.comp_def] using this
      show Tendsto (fun v : V ↦ c + normInv (v - c)) (coclosedCompact V) (𝓝 c)
      have := tendsto_const_nhds (x := c) |>.add h2
      rwa [add_zero] at this
    | coe v =>
      rw [mem_outerSet_coe] at hx
      have hv : v - c ≠ 0 := norm_pos_iff.mp (hT.trans hx)
      rw [continuousAt_coe]
      show ContinuousAt (fun x : V ↦ c + normInv (x - c)) v
      exact continuousAt_const.add (continuousAt_normInv_sub hv)
  have hgc : ContinuousOn g (ball c T⁻¹) := by
    intro w _
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hwc : w = c
    · have hgw : g w = ∞ := by simp [g, hwc]
      show Tendsto g (𝓝 w) (𝓝 (g w))
      rw [hgw]
      refine le_nhds_infty.mpr fun K _ hKk ↦ ?_
      obtain ⟨M, hM0, hKM⟩ := hKk.isBounded.subset_closedBall_lt 0 c
      refine mem_map.mpr ?_
      filter_upwards [ball_mem_nhds w (inv_pos.mpr hM0)] with z hz
      simp only [mem_preimage, mem_union, mem_image, mem_compl_iff, mem_singleton_iff]
      by_cases hzc : z = c
      · simp [g, hzc]
      · refine Or.inl ⟨c + normInv (z - c), fun hK ↦ ?_, by simp [g, hzc]⟩
        have h1 := hKM hK
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_normInv] at h1
        rw [mem_ball, dist_eq_norm, hwc] at hz
        have h0 : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
        exact absurd (lt_inv_of_lt_inv₀ h0 hz) (not_lt.mpr h1)
    · have hev : g =ᶠ[𝓝 w] fun z ↦ ((c + normInv (z - c) : V) : OnePoint V) := by
        filter_upwards [isOpen_ne.mem_nhds hwc] with z hz
        simp [g, hz]
      refine ContinuousAt.congr ?_ hev.symm
      have hin : ContinuousAt (fun x : V ↦ c + normInv (x - c)) w :=
        continuousAt_const.add (continuousAt_normInv_sub (sub_ne_zero.mpr hwc))
      exact continuous_coe.continuousAt.comp hin
  let e : outerSet c T ≃ₜ ball c T⁻¹ :=
    { toFun := fun x ↦ ⟨f x, hfS x x.2⟩
      invFun := fun w ↦ ⟨g w, hgB w w.2⟩
      left_inv := fun x ↦ Subtype.ext (hgf x x.2)
      right_inv := fun w ↦ Subtype.ext (hfg w)
      continuous_toFun := hfc.domRestrict.subtype_mk _
      continuous_invFun := hgc.domRestrict.subtype_mk _ }
  have : ContractibleSpace (ball c T⁻¹) :=
    (convex_ball c T⁻¹).contractibleSpace (nonempty_ball.mpr (inv_pos.mpr hT))
  exact e.contractibleSpace

/-! ### Covers of `OnePoint V` by balls and the complement of a closed ball -/

section Cover

variable {ι : Type} (p : ι → V) (r : ℝ) (c : V) (T : ℝ)

/-- The family of open sets of `OnePoint V` indexed by `ι ⊕ Unit`: the balls `B(pᵢ; r)` and the
set `{z | ‖z - c‖ > T} ∪ {∞}`. -/
def ballCover : ι ⊕ Unit → Set (OnePoint V) :=
  Sum.elim (fun i ↦ (↑) '' ball (p i) r) fun _ ↦ outerSet c T

lemma isOpen_ballCover : ∀ j, IsOpen (ballCover p r c T j)
  | .inl _ => isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  | .inr _ => isOpen_outerSet c T

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
variable {r} in
lemma ballCover_nonempty (hr : 0 < r) : ∀ j, (ballCover p r c T j).Nonempty
  | .inl i => ⟨p i, p i, mem_ball_self hr, rfl⟩
  | .inr _ => ⟨∞, infty_mem_outerSet c T⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma mem_iInter_ballCover (s : Finset (ι ⊕ Unit)) (x : OnePoint V) :
    x ∈ ⋂ j ∈ s, ballCover p r c T j ↔
      (∀ i ∈ s.toLeft, x ∈ ((↑) '' ball (p i) r : Set (OnePoint V))) ∧
        (Sum.inr () ∈ s → x ∈ outerSet c T) := by
  simp only [mem_iInter₂, Finset.mem_toLeft]
  constructor
  · exact fun h ↦ ⟨fun i hi ↦ h _ hi, fun hs ↦ h _ hs⟩
  · rintro ⟨h₁, h₂⟩ (i | ⟨⟩) hj
    · exact h₁ i hj
    · exact h₂ hj

end Cover

/-- **The covers are good.** Given the intersection property and `ρ > 0`, there is `t > 0` such
that for `T > t` and `r ≤ ρ` every nonempty finite intersection of members of
`ballCover p r c T` is contractible: an intersection of balls is convex, an intersection of balls
with `{z | ‖z - c‖ > T}` is a translate of a set as in the intersection property, and
`{z | ‖z - c‖ > T} ∪ {∞}` is contractible by `contractibleSpace_outerSet`. -/
theorem exists_ballCover_good (hV : IntersectionProperty V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t > 0, ∀ T > t, ∀ {ι : Type} (p : ι → V) {r : ℝ}, r ≤ ρ → ∀ (c : V)
      (s : Finset (ι ⊕ Unit)), s.Nonempty → (⋂ j ∈ s, ballCover p r c T j).Nonempty →
        ContractibleSpace ↥(⋂ j ∈ s, ballCover p r c T j) := by
  classical
  obtain ⟨t, ht, hIP⟩ := hV.iInter hρ
  refine ⟨t, ht, fun T hT ι p r hr c s hs hne ↦ ?_⟩
  have hT0 : 0 < T := ht.trans hT
  have emb : Topology.IsEmbedding ((↑) : V → OnePoint V) := isOpenEmbedding_coe.isEmbedding
  set L := s.toLeft
  by_cases hinr : Sum.inr () ∈ s
  · by_cases hL : L.Nonempty
    · -- A translate of a set as in the intersection property.
      set A := (⋂ i ∈ L, ball (p i - c) r) \ closedBall (0 : V) T
      have hset : ⋂ j ∈ s, ballCover p r c T j =
          (↑) '' (Homeomorph.addRight c '' A) := by
        ext x
        rw [mem_iInter_ballCover]
        induction x using OnePoint.rec with
        | infty =>
          obtain ⟨i, hi⟩ := hL
          refine iff_of_false (fun h ↦ ?_) (fun ⟨_, _, h⟩ ↦ OnePoint.coe_ne_infty _ h)
          obtain ⟨_, _, h'⟩ := h.1 i hi
          exact OnePoint.coe_ne_infty _ h'
        | coe z =>
          have hzc : (Homeomorph.addRight c).symm z = z - c :=
            (Homeomorph.addRight c).symm_apply_eq.mpr (by simp)
          rw [coe_injective.mem_set_image, Homeomorph.image_eq_preimage_symm, mem_preimage, hzc]
          simp only [coe_injective.mem_set_image, mem_outerSet_coe, A, Set.mem_sdiff,
            mem_iInter₂, mem_ball, mem_closedBall, dist_zero_right, not_le, dist_sub_right]
          exact ⟨fun h ↦ ⟨h.1, h.2 hinr⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩
      rcases hIP T hT L (fun i ↦ p i - c) (fun _ ↦ r) hL (fun _ _ ↦ hr) with h | h
      · exfalso
        rw [hset] at hne
        have hA : A = ∅ := h
        simp [hA] at hne
      · have : ContractibleSpace A := h
        exact ((Homeomorph.setCongr hset).trans
          ((emb.homeomorphImage _).symm.trans (Homeomorph.image _ A).symm)).contractibleSpace
    · -- The set `{z | ‖z - c‖ > T} ∪ {∞}` alone.
      have hL' : s.toLeft = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      have hset : ⋂ j ∈ s, ballCover p r c T j = outerSet c T := by
        ext x
        rw [mem_iInter_ballCover, hL']
        simp [hinr]
      have := contractibleSpace_outerSet c hT0
      exact (Homeomorph.setCongr hset).contractibleSpace
  · -- An intersection of balls.
    set B := ⋂ i ∈ L, ball (p i) r
    have hset : ⋂ j ∈ s, ballCover p r c T j = (↑) '' B := by
      ext x
      rw [mem_iInter_ballCover]
      induction x using OnePoint.rec with
      | infty =>
        refine iff_of_false (fun h ↦ ?_) (fun ⟨_, _, h⟩ ↦ OnePoint.coe_ne_infty _ h)
        obtain ⟨j, hj⟩ := hs
        rcases j with i | ⟨⟩
        · obtain ⟨_, _, h'⟩ := h.1 i (Finset.mem_toLeft.mpr hj)
          exact OnePoint.coe_ne_infty _ h'
        · exact hinr hj
      | coe z =>
        rw [coe_injective.mem_set_image]
        simp only [coe_injective.mem_set_image, B, mem_iInter₂, hinr, false_imp_iff, and_true]
        exact Iff.rfl
    rw [hset] at hne
    obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
    have : ContractibleSpace B :=
      (convex_iInter₂ fun _ _ ↦ convex_ball _ _).contractibleSpace ⟨z, hz⟩
    exact ((Homeomorph.setCongr hset).trans (emb.homeomorphImage B).symm).contractibleSpace

/-! ### Homology of `OnePoint V` and of its open proper subsets -/

open CategoryTheory Limits AlgebraicTopology Module

/-- Singular homology in degree `k` with coefficients `ℤ/2`. -/
noncomputable abbrev homologyZ2 (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} (ZMod 2) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- `OnePoint V` is homeomorphic to the unit sphere of `ℝⁿ⁺¹`, `n = dim V`. -/
def onePointHomeomorphSphere :
    OnePoint V ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ V + 1))) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

instance factFinrankEuclideanSpace (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

lemma connectedSpace_sphere_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast Nat.lt_add_of_pos_left hn

/-- `Hₙ(OnePoint V; ℤ/2) ≠ 0` for `n = dim V ≥ 1`: `OnePoint V` is a sphere. -/
theorem not_isZero_homologyZ2_onePoint (hn : 1 ≤ finrank ℝ V) :
    ¬ IsZero ((homologyZ2 (finrank ℝ V)).obj (TopCat.of (OnePoint V))) := by
  have := connectedSpace_sphere_of_one_le hn
  intro h
  exact TopComb.not_isZero_singularHomology_zmod_two (EuclideanSpace ℝ (Fin (finrank ℝ V)))
    (M := sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ V + 1))) 1) finrank_euclideanSpace_fin
    (h.of_iso ((homologyZ2 _).mapIso (TopCat.isoOfHomeo onePointHomeomorphSphere)).symm)

/-- `Hₙ(W; ℤ/2) = 0` for an open proper subset `W` of `OnePoint V`, `n = dim V ≥ 1`
(arXiv:2309.16648, Lemma 2.5, in the library as
`TopComb.isZero_singularHomology_opens_of_ne_univ`). -/
theorem isZero_homologyZ2_of_isOpen_ne_univ (hn : 1 ≤ finrank ℝ V) {W : Set (OnePoint V)}
    (hW : IsOpen W) (hWne : W ≠ univ) :
    IsZero ((homologyZ2 (finrank ℝ V)).obj (TopCat.of W)) := by
  have := connectedSpace_sphere_of_one_le hn
  set e := (onePointHomeomorphSphere : OnePoint V ≃ₜ _)
  let U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ V + 1))) 1) :=
    ⟨e '' W, e.isOpenMap W hW⟩
  have hU : (U : Set _) ≠ univ := fun h ↦ hWne (by
    rw [← e.preimage_image W]
    exact (congrArg (e ⁻¹' ·) h).trans (preimage_univ))
  have h0 := TopComb.isZero_singularHomology_opens_of_ne_univ
    (E := EuclideanSpace ℝ (Fin (finrank ℝ V))) (ModuleCat.of (ZMod 2) (ZMod 2))
    finrank_euclideanSpace_fin U hU le_rfl
  exact h0.of_iso ((homologyZ2 _).mapIso (TopCat.isoOfHomeo (e.image W)))

/-! ### The nerves and the core of Theorem 6.1 -/

open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)

/-- **The core of Theorem 6.1 of arXiv:2607.18447.** Let `V` satisfy the intersection property,
`dim V ≥ 1`, and let `C` be a correspondence between `X ⊆ V` and `V` of distortion `< r`. Then
for every `ε > 0` the open balls of radius `J(V)(r + ε)` around the points of `X` cover `V`. -/
theorem exists_dist_lt_of_edistortion_lt (hn : 1 ≤ finrank ℝ V) (hI : IntersectionProperty V)
    (X : Set V) {C : Set (X × V)} (hC : IsCorrespondence C) {r ε : ℝ}
    (hr : edistortion C < ENNReal.ofReal r) (hε : 0 < ε) (y : V) :
    ∃ x ∈ X, dist y x < jungConst V * (r + ε) := by
  classical
  by_contra hcon
  push Not at hcon
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hdist : ∀ {x₁ x₂ : X} {v₁ v₂ : V}, (x₁, v₁) ∈ C → (x₂, v₂) ∈ C →
      |dist (x₁ : V) x₂ - dist v₁ v₂| < r := fun {x₁ x₂ v₁ v₂} hp hq ↦
    (ENNReal.ofReal_lt_ofReal_iff hr0).mp (calc
      ENNReal.ofReal |dist (x₁ : V) x₂ - dist v₁ v₂|
        = edist (dist x₁ x₂) (dist v₁ v₂) := by rw [edist_dist, Real.dist_eq]; rfl
      _ ≤ edistortion C := edist_dist_le_edistortion hp hq
      _ < ENNReal.ofReal r := hr)
  -- The maps `h : V → X` and `g : X → V` inside the correspondence.
  let h : V → X := fun v ↦ (hC.exists_left v).choose
  let g : X → V := fun x ↦ (hC.exists_right x).choose
  have hh : ∀ v, (h v, v) ∈ C := fun v ↦ (hC.exists_left v).choose_spec
  have hg : ∀ x, (x, g x) ∈ C := fun x ↦ (hC.exists_right x).choose_spec
  have hhh : ∀ v v', |dist (h v : V) (h v') - dist v v'| < r := fun v v' ↦ hdist (hh v) (hh v')
  have hgg : ∀ x x' : X, |dist (x : V) x' - dist (g x) (g x')| < r :=
    fun x x' ↦ hdist (hg x) (hg x')
  have hhg : ∀ v v', |dist (h v : V) (h v') - dist v (g (h v'))| < r :=
    fun v v' ↦ hdist (hh v) (hg (h v'))
  -- The radii, centers and thresholds.
  set J := jungConst V with hJdef
  have hJ : 0 < J := jungConst_pos
  set a := J * (r + ε) with ha
  have ha0 : 0 < a := by positivity
  set b := 2 * a + 2 * r + ε with hb
  obtain ⟨t, ht, hgood⟩ := exists_ballCover_good hI (ρ := b) (by positivity)
  set T₃ := t + 1 + ‖y - (h y : V)‖ with hT₃def
  set T₂ := T₃ + r + b with hT₂def
  set T₁ := T₂ + r + a with hT₁def
  have hT₃ : t < T₃ := by have := norm_nonneg (y - (h y : V)); linarith
  -- The three covers of `OnePoint V`.
  let F₁ := ballCover (id : V → V) (ε / 2) y T₁
  let F₂ := ballCover (Subtype.val : X → V) a (h y : V) T₂
  let F₃ := ballCover (id : V → V) b (g (h y)) T₃
  have hF₁ : ∀ j, (F₁ j).Nonempty := ballCover_nonempty _ _ _ (half_pos hε)
  have hF₂ : ∀ j, (F₂ j).Nonempty := ballCover_nonempty _ _ _ ha0
  have hF₃ : ∀ j, (F₃ j).Nonempty := ballCover_nonempty _ _ _ (by positivity)
  have hG₁ := hgood T₁ (by linarith) (id : V → V) (r := ε / 2) (by linarith) y
  have hG₂ := hgood T₂ (by linarith) (Subtype.val : X → V) (r := a) (by linarith) (h y : V)
  have hG₃ := hgood T₃ hT₃ (id : V → V) (r := b) le_rfl (g (h y))
  have hyy₃ : dist y (g (h y)) < r := by
    have := hhg y y
    rw [dist_self, zero_sub, abs_neg, abs_lt] at this
    linarith [this.1, this.2, dist_nonneg (x := y) (y := g (h y))]
  have hout₁₃ : ∀ z : V, T₁ < ‖z - y‖ → T₃ < ‖z - g (h y)‖ := fun z hz ↦ by
    have h1 := dist_triangle z (g (h y)) y
    rw [← dist_eq_norm] at hz ⊢
    rw [dist_comm (g (h y)) y] at h1
    linarith
  -- `N₁ ⊆ N₃`.
  have hU₁₃ : ∀ j, F₁ j ⊆ F₃ j
    | .inl v => image_mono (ball_subset_ball (by linarith))
    | .inr _ => fun x hx ↦ by
      induction x using OnePoint.rec with
      | infty => exact infty_mem_outerSet _ _
      | coe z => exact mem_outerSet_coe.mpr (hout₁₃ z (mem_outerSet_coe.mp hx))
  -- The simplicial map `h̄ : N₁ → N₂`.
  have hφ : ∀ ⦃σ : Finset (V ⊕ Unit)⦄, σ ∈ nerve F₁ hF₁ →
      σ.image (Sum.map h id) ∈ nerve F₂ hF₂ := by
    rintro σ ⟨hσ, ζ, hζ⟩
    rw [mem_iInter₂] at hζ
    refine ⟨hσ.image _, ?_⟩
    by_cases hl : ∃ v, Sum.inl v ∈ σ
    · obtain ⟨v₀, hv₀⟩ := hl
      obtain ⟨z, -, rfl⟩ : ζ ∈ ((↑) '' ball v₀ (ε / 2) : Set (OnePoint V)) := hζ _ hv₀
      have hzσ : ∀ v, Sum.inl v ∈ σ → dist z v < ε / 2 := fun v hv ↦ by
        obtain ⟨z', hz', hzz'⟩ : (z : OnePoint V) ∈ ((↑) '' ball v (ε / 2) : Set (OnePoint V)) :=
          hζ _ hv
        rw [coe_eq_coe.mp hzz'] at hz'
        exact mem_ball.mp hz'
      -- `τ = h({z} ∪ σ)` is a face of `VR(X; r + ε)`, hence of `Č(X; a)` by Lemma 5.3.
      set τ : Finset X := (insert z σ.toLeft).image h
      have hτz : ∀ u ∈ insert z σ.toLeft, dist u z < ε / 2 := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa using half_pos hε
        · rw [dist_comm]; exact hzσ u (Finset.mem_toLeft.mp hu)
      have hτ : τ ∈ (vietorisRipsComplex X (r + ε) (by positivity)).faces := by
        refine ⟨(Finset.insert_nonempty _ _).image _, fun x hx x' hx' ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hx'
        have h1 := (abs_lt.mp (hhh u u')).2
        have h2 := dist_triangle_right u u' z
        have : dist (h u) (h u') = dist (h u : V) (h u') := rfl
        linarith [hτz u hu, hτz u' hu']
      obtain ⟨-, w, hw⟩ := (lemma_5_3 X (s := r + ε) (r := 1) (by positivity) one_pos).1 hτ
      have hwz : dist w (h z : V) < a :=
        hw _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      refine ⟨(w : OnePoint V), mem_iInter₂.mpr fun j hj ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rcases i with v | ⟨⟩
      · refine ⟨w, mem_ball.mpr ?_, rfl⟩
        exact hw _ (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_toLeft.mpr hi)))
      · have hz : T₁ < ‖z - y‖ := mem_outerSet_coe.mp (hζ _ hi)
        refine mem_outerSet_coe.mpr ?_
        have h1 := (abs_lt.mp (hhh z y)).1
        have h2 := dist_triangle (h z : V) w (h y : V)
        rw [← dist_eq_norm] at hz ⊢
        rw [dist_comm] at hwz
        linarith
    · push Not at hl
      refine ⟨∞, mem_iInter₂.mpr fun j hj ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rcases i with v | ⟨⟩
      · exact absurd hi (hl v)
      · exact infty_mem_outerSet _ _
  let hBar : SimplicialMap (nerve F₁ hF₁).toPreAbstractSimplicialComplex
      (nerve F₂ hF₂).toPreAbstractSimplicialComplex := ⟨Sum.map h id, hφ⟩
  -- The simplicial map `ḡ : N₂ → N₃`.
  have hψ : ∀ ⦃σ : Finset (X ⊕ Unit)⦄, σ ∈ nerve F₂ hF₂ →
      σ.image (Sum.map g id) ∈ nerve F₃ hF₃ := by
    rintro σ ⟨hσ, ζ, hζ⟩
    rw [mem_iInter₂] at hζ
    refine ⟨hσ.image _, ?_⟩
    by_cases hl : ∃ x, Sum.inl x ∈ σ
    · obtain ⟨x₀, hx₀⟩ := hl
      obtain ⟨z, hz₀, rfl⟩ : ζ ∈ (OnePoint.some '' ball (x₀ : V) a) := hζ _ hx₀
      refine ⟨(g x₀ : OnePoint V), mem_iInter₂.mpr fun j hj ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rcases i with x | ⟨⟩
      · obtain ⟨z', hz', hzz'⟩ : (z : OnePoint V) ∈ (OnePoint.some '' ball (x : V) a) :=
          hζ _ hi
        rw [coe_eq_coe.mp hzz'] at hz'
        refine ⟨g x₀, mem_ball.mpr ?_, rfl⟩
        have h1 := (abs_lt.mp (hgg x₀ x)).1
        have h2 := dist_triangle_left (x₀ : V) x z
        rw [mem_ball] at hz₀ hz'
        show dist (g x₀) (g x) < b
        linarith
      · have hz : T₂ < ‖z - h y‖ := mem_outerSet_coe.mp (hζ _ hi)
        refine mem_outerSet_coe.mpr ?_
        have h1 := (abs_lt.mp (hgg x₀ (h y))).2
        have h2 := dist_triangle z (x₀ : V) (h y : V)
        rw [mem_ball] at hz₀
        rw [← dist_eq_norm] at hz ⊢
        linarith
    · push Not at hl
      refine ⟨∞, mem_iInter₂.mpr fun j hj ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rcases i with x | ⟨⟩
      · exact absurd hi (hl x)
      · exact infty_mem_outerSet _ _
  let gBar : SimplicialMap (nerve F₂ hF₂).toPreAbstractSimplicialComplex
      (nerve F₃ hF₃).toPreAbstractSimplicialComplex := ⟨Sum.map g id, hψ⟩
  -- `ḡ ∘ h̄` is contiguous to the inclusion `N₁ ⊆ N₃`.
  have hcomp : ∀ i, (gBar.comp hBar) i = Sum.map (fun v ↦ g (h v)) id i := fun i ↦ by
    rcases i with v | ⟨⟩ <;> simp [gBar, hBar]
  have hincl : ∀ i, nerveInclusion hF₁ hF₃ hU₁₃ i = i := nerveInclusion_apply hF₁ hF₃ hU₁₃
  have hcont : AreContiguous (gBar.comp hBar) (nerveInclusion hF₁ hF₃ hU₁₃) := by
    rintro σ ⟨hσ, ζ, hζ⟩
    rw [mem_iInter₂] at hζ
    refine ⟨(hσ.image _).mono Finset.subset_union_left, ?_⟩
    by_cases hl : ∃ v, Sum.inl v ∈ σ
    · obtain ⟨v₀, hv₀⟩ := hl
      obtain ⟨z, -, rfl⟩ : ζ ∈ ((↑) '' ball v₀ (ε / 2) : Set (OnePoint V)) := hζ _ hv₀
      have hzσ : ∀ v, Sum.inl v ∈ σ → dist z v < ε / 2 := fun v hv ↦ by
        obtain ⟨z', hz', hzz'⟩ : (z : OnePoint V) ∈ ((↑) '' ball v (ε / 2) : Set (OnePoint V)) :=
          hζ _ hv
        rw [coe_eq_coe.mp hzz'] at hz'
        exact mem_ball.mp hz'
      refine ⟨(z : OnePoint V), mem_iInter₂.mpr fun j hj ↦ ?_⟩
      rcases Finset.mem_union.mp hj with hj | hj <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        <;> simp only [hcomp, hincl]
      · rcases i with v | ⟨⟩
        · refine ⟨z, mem_ball.mpr ?_, rfl⟩
          show dist z (g (h v)) < b
          have h1 := (abs_lt.mp (hhg z v)).1
          have h2 := (abs_lt.mp (hhh z v)).2
          linarith [hzσ v hi]
        · exact mem_outerSet_coe.mpr (hout₁₃ z (mem_outerSet_coe.mp (hζ _ hi)))
      · rcases i with v | ⟨⟩
        · refine ⟨z, mem_ball.mpr ?_, rfl⟩
          show dist z v < b
          linarith [hzσ v hi]
        · exact mem_outerSet_coe.mpr (hout₁₃ z (mem_outerSet_coe.mp (hζ _ hi)))
    · push Not at hl
      refine ⟨∞, mem_iInter₂.mpr fun j hj ↦ ?_⟩
      rcases Finset.mem_union.mp hj with hj | hj <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        <;> simp only [hcomp, hincl] <;> rcases i with v | ⟨⟩
      · exact absurd hi (hl v)
      · exact infty_mem_outerSet _ _
      · exact absurd hi (hl v)
      · exact infty_mem_outerSet _ _
  -- The unions: `N₁` and `N₃` cover `OnePoint V`, `N₂` misses `y`.
  have hopen₁ := isOpen_ballCover (id : V → V) (ε / 2) y T₁
  have hopen₂ := isOpen_ballCover (Subtype.val : X → V) a (h y : V) T₂
  have hopen₃ := isOpen_ballCover (id : V → V) b (g (h y)) T₃
  have hcov₁ : (⋃ j, F₁ j) = univ := eq_univ_of_forall fun x ↦ by
    induction x using OnePoint.rec with
    | infty => exact mem_iUnion.mpr ⟨.inr (), infty_mem_outerSet _ _⟩
    | coe v => exact mem_iUnion.mpr ⟨.inl v, v, mem_ball_self (half_pos hε), rfl⟩
  have hcov₃ : (⋃ j, F₃ j) = univ := eq_univ_of_forall fun x ↦ by
    induction x using OnePoint.rec with
    | infty => exact mem_iUnion.mpr ⟨.inr (), infty_mem_outerSet _ _⟩
    | coe v => exact mem_iUnion.mpr ⟨.inl v, v, mem_ball_self (by positivity), rfl⟩
  have hcov₂ : (⋃ j, F₂ j) ≠ univ := fun hu ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hu ▸ mem_univ (y : OnePoint V))
    rcases j with x | ⟨⟩
    · obtain ⟨z, hz, hzy⟩ : (y : OnePoint V) ∈ (OnePoint.some '' ball (x : V) a) := hj
      rw [coe_eq_coe.mp hzy, mem_ball] at hz
      exact absurd (hcon x x.2) (not_le.mpr hz)
    · have h1 : T₂ < ‖y - h y‖ := mem_outerSet_coe.mp hj
      have : 0 < b := by positivity
      linarith
  -- Homology in degree `n = dim V`.
  have heq := singularHomologyMap_realizationMap_eq_of_areContiguous (ModuleCat.{0} (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) (finrank ℝ V) hcont
  have hM : IsZero ((homologyZ2 (finrank ℝ V)).obj (TopCat.of (Realization (nerve F₂ hF₂)))) :=
    isZero_singularHomology_nerve_of_isZero_union F₂ hopen₂ hF₂ hG₂ (ZMod 2) _
      (isZero_homologyZ2_of_isOpen_ne_univ hn (isOpen_iUnion hopen₂) hcov₂)
  have hzero : (homologyZ2 (finrank ℝ V)).map (TopCat.ofHom (gBar.comp hBar).realizationMap) =
      0 := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, TopCat.ofHom_comp,
      Functor.map_comp, hM.eq_of_tgt ((homologyZ2 _).map (TopCat.ofHom hBar.realizationMap)) 0,
      zero_comp]
  have hiso : IsIso ((homologyZ2 (finrank ℝ V)).map
      (TopCat.ofHom (nerveInclusion hF₁ hF₃ hU₁₃).realizationMap)) := by
    have nat := nerveHomologyIsoUnion_hom_naturality F₁ hopen₁ hF₁ hG₁ F₃ hopen₃ hF₃ hG₃ hU₁₃
      (ZMod 2) (finrank ℝ V)
    have e1 : TopCat.ofHom (nerveInclusion hF₁ hF₃ hU₁₃).realizationMap =
        TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap (nerve_mono hF₁ hF₃ hU₁₃),
          continuous_realizationMap _⟩ :=
      congrArg TopCat.ofHom (ContinuousMap.ext fun x ↦
        congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion _) x)
    have e2 : (TopCat.ofHom ⟨Set.inclusion (Set.iUnion_mono hU₁₃),
        continuous_inclusion (Set.iUnion_mono hU₁₃)⟩ :
          TopCat.of ↥(⋃ i, F₁ i) ⟶ TopCat.of ↥(⋃ i, F₃ i)) =
        (TopCat.isoOfHomeo (Homeomorph.setCongr (hcov₁.trans hcov₃.symm))).hom := by
      ext x
      rfl
    rw [e1]
    rw [e2] at nat
    have : IsIso ((homologyZ2 (finrank ℝ V)).map (TopCat.ofHom
        ⟨AbstractSimplicialComplex.realizationMap (nerve_mono hF₁ hF₃ hU₁₃),
          continuous_realizationMap _⟩) ≫
        (nerveHomologyIsoUnion F₃ hopen₃ hF₃ hG₃ (ZMod 2) (finrank ℝ V)).hom) := by
      rw [nat]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (nerveHomologyIsoUnion F₃ hopen₃ hF₃ hG₃ (ZMod 2) _).hom
  have hnz : ¬ IsZero ((homologyZ2 (finrank ℝ V)).obj
      (TopCat.of (Realization (nerve F₁ hF₁)))) := by
    intro h0
    have h' := h0.of_iso (nerveHomologyIsoUnion F₁ hopen₁ hF₁ hG₁ (ZMod 2) _).symm
    exact not_isZero_homologyZ2_onePoint hn (h'.of_iso ((homologyZ2 _).mapIso
      (TopCat.isoOfHomeo ((Homeomorph.setCongr hcov₁).trans (Homeomorph.Set.univ _)))).symm)
  have h0 : (homologyZ2 (finrank ℝ V)).map
      (TopCat.ofHom (nerveInclusion hF₁ hF₃ hU₁₃).realizationMap) = 0 :=
    heq.symm.trans hzero
  rw [h0] at hiso
  exact hnz ((isIsoZero_iff_source_target_isZero _ _).mp hiso).1

/-! ### Theorems 6.1 and 1.1 -/

/-- **Theorem 6.1 of arXiv:2607.18447**, without the hypothesis `d_H(X, V) < ∞`. If a
finite-dimensional normed space `V` with `dim V ≥ 1` satisfies the intersection property, then
`d_H(X, V) ≤ 2 J(V) d_GH(X, V)` for every `X ⊆ V`, that is, `d_GH(X, V) ≥ d_H(X, V)/(2 J(V))`.
Both distances take values in `[0, ∞]`. -/
theorem theorem_6_1_general (hV : 1 ≤ finrank ℝ V) (hI : IntersectionProperty V) (X : Set V) :
    hausdorffEDist X univ ≤ 2 * ENNReal.ofReal (jungConst V) * correspondenceEGHDist X V := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hJ : 0 < jungConst V := jungConst_pos
  set D := correspondenceEGHDist X V with hDdef
  by_cases hD : D = ⊤
  · rw [hD, ENNReal.mul_top (by simp [hJ])]
    exact le_top
  -- For `2 D < r` and `ε > 0`, the balls of radius `J(V)(r + ε)` around `X` cover `V`.
  have key : ∀ r ε : ℝ, 2 * D < ENNReal.ofReal r → 0 < ε →
      hausdorffEDist X univ ≤ ENNReal.ofReal (jungConst V * (r + ε)) := by
    intro r ε hr hε
    have hinf : (⨅ (C : Set (X × V)) (_ : IsCorrespondence C), edistortion C) <
        ENNReal.ofReal r := by
      rwa [hDdef, correspondenceEGHDist_def, mul_comm,
        ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hr
    rw [iInf_lt_iff] at hinf
    obtain ⟨C, hC'⟩ := hinf
    rw [iInf_lt_iff] at hC'
    obtain ⟨hC, hdist⟩ := hC'
    refine hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, mem_univ x, by simp⟩) fun v _ ↦ ?_
    obtain ⟨x, hx, hvx⟩ := exists_dist_lt_of_edistortion_lt hV hI X hC hdist hε v
    exact ⟨x, hx, (edist_lt_ofReal.mpr hvx).le⟩
  set d := D.toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hD' : D = ENNReal.ofReal d := (ENNReal.ofReal_toReal hD).symm
  have hb : 2 * ENNReal.ofReal (jungConst V) * D = ENNReal.ofReal (2 * jungConst V * d) := by
    rw [hD', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hb]
  refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ ↦ ?_
  set δ := (ε' : ℝ) / (2 * jungConst V)
  have hδ : 0 < δ := by positivity
  have h := key (2 * d + δ) δ (by
    rw [hD', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith) hδ
  have hval : jungConst V * (2 * d + δ + δ) = 2 * jungConst V * d + ε' := by
    simp only [δ]
    field_simp
    ring
  have hadd := ENNReal.ofReal_add (p := 2 * jungConst V * d) (q := ε') (by positivity) ε'.2
  rw [ENNReal.ofReal_coe_nnreal] at hadd
  rwa [hval, hadd] at h

/-- **Theorem 6.1 of arXiv:2607.18447.** Let `V` be a finite-dimensional normed space with
`dim V ≥ 1` satisfying the intersection property, and `X ⊆ V` with `d_H(X, V) < ∞`. Then
`d_GH(X, V) ≥ d_H(X, V)/(2 J(V))`, stated as `d_H(X, V) ≤ 2 J(V) d_GH(X, V)`. -/
theorem theorem_6_1 (hV : 1 ≤ finrank ℝ V) (hI : IntersectionProperty V) (X : Set V)
    (_h : hausdorffEDist X univ ≠ ⊤) :
    hausdorffEDist X univ ≤ 2 * ENNReal.ofReal (jungConst V) * correspondenceEGHDist X V :=
  theorem_6_1_general hV hI X

/-- **Theorem 1.1 of arXiv:2607.18447**, without the hypothesis `d_H(X, V) < ∞`: for every subset
`X` of `ℝⁿ` with the sup-norm, `d_GH(X, ℝⁿ) = d_H(X, ℝⁿ)` in `[0, ∞]`. -/
theorem theorem_1_1_general {n : ℕ} (X : Set (Fin n → ℝ)) :
    correspondenceEGHDist X (Fin n → ℝ) = hausdorffEDist X univ := by
  refine le_antisymm (correspondenceEGHDist_le_hausdorffEDist_univ X) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `ℝ⁰` is a point.
    rcases X.eq_empty_or_nonempty with rfl | hX
    · have : IsEmpty (∅ : Set (Fin 0 → ℝ)) := Set.isEmpty_coe_sort.mpr rfl
      rw [correspondenceEGHDist_eq_top_of_isEmpty]
      exact le_top
    · have : X = univ := hX.eq_univ
      rw [this, hausdorffEDist_self]
      exact bot_le
  · have h := theorem_6_1_general (V := Fin n → ℝ)
      (by rw [Module.finrank_fin_fun]; exact hn) (lemma_4_2 n) X
    rwa [jungConst_pi hn, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul] at h

/-- **Theorem 1.1 of arXiv:2607.18447.** For `ℝⁿ` with the sup-norm and `X ⊆ ℝⁿ` with
`d_H(X, ℝⁿ) < ∞`, `d_GH(X, ℝⁿ) = d_H(X, ℝⁿ)`. -/
theorem theorem_1_1 {n : ℕ} (X : Set (Fin n → ℝ)) (_h : hausdorffEDist X univ ≠ ⊤) :
    correspondenceEGHDist X (Fin n → ℝ) = hausdorffEDist X univ :=
  theorem_1_1_general X

end NormedGH
