module

public import TopComb.Rips.BallIntersection
public import TopComb.Rips.SphereConn
public import TopComb.Rips.CoverIndex
public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Index.Relations
public import TopComb.Index.Use

@[expose] public section

/-!
# Connectivity of the open Vietoris–Rips complexes of spheres

H. Adams, J. Bush, Ž. Virk, *The connectivity of Vietoris–Rips complexes of spheres*,
arXiv:2407.15818. The complex `VR(Sⁿ; r)` has the finite nonempty sets of points of the sphere
with diameter less than `r` in the geodesic metric (`TopComb.Rips.GeoSphere n`) as its simplices.
The covering radius `TopComb.Rips.coveringRadius d k` is the least `r ≥ 0` such that `k` closed
balls of radius `r` cover, and `TopComb.Rips.closedCovering d r` is the least number of closed
balls of radius `r` that cover, for a distance function `d`; on the projective space `ℝPⁿ` the
distance `TopComb.Rips.pdist` is the quotient metric, of diameter `π / 2`.

* `TopComb.Rips.exists_cover_iff_coveringRadius_le`: the infimum in the definition of the covering
  radius of `Sⁿ` is attained (Lemma 3.1), and `TopComb.Rips.exists_projective_cover_iff` for `ℝPⁿ`.
* `TopComb.Rips.le_conn_vietorisRips_geoSphere`, `TopComb.Rips.conn_vietorisRips_geoSphere_lt`:
  Claims 4.1 and 4.2 of the paper, the two bounds for the connectivity.
* `TopComb.Rips.coveringRadius_le_of_conn_eq`: **Theorem 1.1**: if `conn VR(Sⁿ; π - δ) = k - 1`
  then `cov_{Sⁿ}(2k + 2) ≤ δ < 2 cov_{ℝPⁿ}(k)`.
* `TopComb.Rips.conn_vietorisRips_geoSphere_bounds`: **Corollary 1.2**, the bounds
  `½ C_{Sⁿ}(δ) - 2 ≤ conn VR(Sⁿ; π - δ) ≤ C_{ℝPⁿ}(δ/2) - 2` in terms of covering numbers.
* `TopComb.Rips.exists_infinite_pairwise_not_homotopyEquiv`: **Corollary 1.3**: the homotopy type
  of `VR(Sⁿ; r)` changes infinitely many times as `r` varies over `(π - ε, π)`.
-/

noncomputable section

open Set Topology TopologicalSpace AbstractSimplicialComplex Metric
open scoped ContinuousMap

namespace TopComb.Rips

open Examples

section CoveringRadius

variable {X : Type*}

/-- `k` closed balls of radius `r` cover, for a distance function `d`. -/
def IsClosedCover (d : X → X → ℝ) (r : ℝ) {k : ℕ} (f : Fin k → X) : Prop :=
  ∀ x, ∃ i, d x (f i) ≤ r

/-- The covering radius: the infimum of the `r ≥ 0` such that `k` closed balls of radius `r`
cover. -/
def coveringRadius (d : X → X → ℝ) (k : ℕ) : ℝ :=
  sInf {r | 0 ≤ r ∧ ∃ f : Fin k → X, IsClosedCover d r f}

/-- The covering number: the least number of closed balls of radius `r` that cover. -/
def closedCovering (d : X → X → ℝ) (r : ℝ) : ℕ :=
  sInf {k | ∃ f : Fin k → X, IsClosedCover d r f}

/-- The radii for which `k` closed balls cover form a closed set, for centers in a compact
space. -/
private theorem isClosed_radii {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (d : Z → Y → ℝ) (hd : ∀ z, Continuous (d z)) (k : ℕ) :
    IsClosed {r : ℝ | ∃ f : Fin k → Y, ∀ z, ∃ i, d z (f i) ≤ r} := by
  have hC : IsClosed {p : (Fin k → Y) × ℝ | ∀ z, ∃ i, d z (p.1 i) ≤ p.2} := by
    simp only [ofPred_forall, ofPred_exists]
    exact isClosed_iInter fun z => isClosed_iUnion_of_finite fun i =>
      isClosed_le ((hd z).comp ((continuous_apply i).comp continuous_fst)) continuous_snd
  convert isClosedMap_snd_of_compactSpace _ hC using 1
  ext r
  simp

private theorem exists_cover_iff_aux {d : X → X → ℝ} {k : ℕ} {R r : ℝ} (hr : 0 ≤ r)
    (hcl : IsClosed {r : ℝ | ∃ f : Fin k → X, IsClosedCover d r f}) (hR : 0 ≤ R)
    (hne : ∃ f : Fin k → X, IsClosedCover d R f) :
    (∃ f : Fin k → X, IsClosedCover d r f) ↔ coveringRadius d k ≤ r := by
  have hbdd : BddBelow {r | 0 ≤ r ∧ ∃ f : Fin k → X, IsClosedCover d r f} := ⟨0, fun _ h => h.1⟩
  refine ⟨fun h => csInf_le hbdd ⟨hr, h⟩, fun h => ?_⟩
  obtain ⟨-, f, hf⟩ := (isClosed_Ici.inter hcl).csInf_mem ⟨R, hR, hne⟩ hbdd
  exact ⟨f, fun x => (hf x).imp fun i hi => hi.trans h⟩

theorem closedCovering_le {d : X → X → ℝ} {r : ℝ} {k : ℕ} {f : Fin k → X}
    (h : IsClosedCover d r f) : closedCovering d r ≤ k :=
  Nat.sInf_le ⟨f, h⟩

end CoveringRadius

variable {n : ℕ}

private theorem dist_cover_pi (k : ℕ) (hk : k ≠ 0) :
    ∃ f : Fin k → GeoSphere n, IsClosedCover dist Real.pi f :=
  ⟨fun _ => Classical.arbitrary _, fun _ => ⟨⟨0, Nat.pos_of_ne_zero hk⟩, GeoSphere.dist_le_pi _ _⟩⟩

/-- `k ≥ 1` closed balls of radius `r` in `Sⁿ` with the geodesic metric cover `Sⁿ` if and only if
`cov_{Sⁿ}(k) ≤ r`: the infimum in the definition of the covering radius is attained. -/
theorem exists_cover_iff_coveringRadius_le {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (∃ f : Fin k → GeoSphere n, IsClosedCover dist r f) ↔
      coveringRadius (X := GeoSphere n) dist k ≤ r :=
  exists_cover_iff_aux hr (isClosed_radii (dist : GeoSphere n → GeoSphere n → ℝ)
    (fun _ => by fun_prop) k) Real.pi_pos.le (dist_cover_pi k hk)

private theorem projective_cover_iff {k : ℕ} {r : ℝ} :
    (∃ f : Fin k → RP n, IsClosedCover pdist r f) ↔
      ∃ f : Fin k → S n, ∀ x : RP n, ∃ i, pdist x (projection n (f i)) ≤ r := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => rep (f i), fun x => by simpa only [rep_proj] using hf x⟩
  · rintro ⟨f, hf⟩
    exact ⟨fun i => projection n (f i), hf⟩

/-- `k ≥ 1` closed balls of radius `r` in `ℝPⁿ` cover `ℝPⁿ` if and only if `cov_{ℝPⁿ}(k) ≤ r`. -/
theorem exists_projective_cover_iff {k : ℕ} (hk : k ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (∃ f : Fin k → RP n, IsClosedCover pdist r f) ↔
      coveringRadius (X := RP n) pdist k ≤ r := by
  refine exists_cover_iff_aux hr ?_ Real.pi_pos.le ?_
  · simp only [projective_cover_iff]
    refine isClosed_radii (fun (x : RP n) (y : S n) => pdist x (projection n y)) (fun x => ?_) k
    have : (fun y : S n => pdist x (projection n y)) =
        fun y => min (θ (rep x) y) (θ (rep x) (-y)) := by
      funext y
      conv_lhs => rw [← rep_proj x, pdist_proj]
      rfl
    rw [this]
    exact (cont _).min ((cont _).comp continuous_neg)
  · obtain ⟨x⟩ := sphere_nonempty n
    exact ⟨fun _ => projection n x, fun p => ⟨⟨0, Nat.pos_of_ne_zero hk⟩,
      (min_le_left _ _).trans (InnerProductGeometry.angle_le_pi _ _)⟩⟩

/-- Finitely many closed balls of radius `δ > 0` cover `Sⁿ`. -/
private theorem exists_dist_cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, ∃ f : Fin k → GeoSphere n, IsClosedCover dist δ f := by
  obtain ⟨T, hT⟩ := finite_net n hδ
  refine ⟨T.card, fun i => GeoSphere.ofSphere (T.equivFin.symm i).1, fun x => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hT x.toSphere
  refine ⟨T.equivFin ⟨y, hy⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [dist_comm]
  exact hyx.le

private theorem exists_pdist_cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, ∃ f : Fin k → RP n, IsClosedCover pdist δ f := by
  obtain ⟨T, hT, -⟩ := covering_attained n hδ
  refine ⟨T.card, fun i => (T.equivFin.symm i).1, fun x => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hT x
  refine ⟨T.equivFin ⟨y, hy⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hyx.le

/-! ### The lower bound -/

/-- If no `m` closed balls of radius `δ` cover `Sⁿ`, any `m` open balls of radius `π - δ` have a
common point. -/
theorem exists_mem_ball_of_not_cover {m : ℕ} {δ : ℝ}
    (h : ¬ ∃ f : Fin m → GeoSphere n, IsClosedCover dist δ f) (f : Fin m → GeoSphere n) :
    ∃ z, ∀ i, z ∈ ball (f i) (Real.pi - δ) := by
  have hf : ¬ IsClosedCover dist δ f := fun hf => h ⟨f, hf⟩
  unfold IsClosedCover at hf
  push Not at hf
  obtain ⟨z, hz⟩ := hf
  refine ⟨-z, fun i => ?_⟩
  rw [mem_ball, GeoSphere.dist_neg_left]
  linarith [hz i]

/-- **The lower bound** (arXiv:2407.15818, Claim 4.1): if `0 < δ < cov_{Sⁿ}(2k + 2)` then
`conn VR(Sⁿ; π - δ) ≥ k`. The scale `π - δ` is positive. -/
theorem le_conn_vietorisRips_geoSphere {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h : δ < coveringRadius (X := GeoSphere n) dist (2 * k + 2)) :
    ((k : ℤ) : WithTop ℤ) ≤
      conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization :=
  le_conn_iff.mpr (connGE_vietorisRips_of_balls _ (exists_mem_ball_of_not_cover fun hc =>
    not_le.2 h ((exists_cover_iff_coveringRadius_le (by omega) hδ.le).1 hc)))

/-! ### The upper bound -/

/-- The graph of points at geodesic distance less than `r`, with the antipodal involution. -/
def openGraph (n : ℕ) {r : ℝ} (hr : r ≤ Real.pi) : FlagComplex.Data (GeoSphere n) where
  R i j := dist i j < r
  s := Equiv.neg _
  ss := neg_neg
  symm i j h := by rwa [dist_comm]
  swap i j := by
    change dist (-i) j < r ↔ dist i (-j) < r
    rw [GeoSphere.dist_neg_left, GeoSphere.dist_neg_right]
  noPair i := by
    change ¬ dist i (-i) < r
    rw [GeoSphere.dist_self_neg]
    exact hr.not_gt

theorem openGraph_refl {r : ℝ} (hr : r ≤ Real.pi) (h : 0 < r) :
    FlagComplex.Refl (openGraph n hr) := fun i => by
  change dist i i < r
  rwa [dist_self]

/-- The flag complex of `openGraph` is the Vietoris–Rips complex. -/
theorem complex_openGraph {r : ℝ} (hr : r ≤ Real.pi) (h : 0 < r) :
    FlagComplex.complex (openGraph n hr) (openGraph_refl hr h) =
      vietorisRipsComplex (GeoSphere n) r h := rfl

/-- **An odd map to a sphere from a cover of projective space**: if `m + 1` closed balls of radius
`δ / 2` cover `ℝPⁿ`, `0 < δ < π`, the antipodal action on `VR(Sⁿ; π - δ)` has index at most `m`. -/
theorem indexLE_openGraph {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) {g : Fin (m + 1) → RP n}
    (hg : IsClosedCover pdist (δ / 2) g) :
    IndexLE (FlagComplex.action (openGraph_refl (n := n) (r := Real.pi - δ) (by linarith)
      (by linarith))) m := by
  classical
  choose ν hν using hg
  let q := fun x : S n => ν (projection n x)
  let y := fun x : S n => rep (g (q x))
  have hq (x : S n) : q (-x) = q x := congrArg ν ((projectiveDoubleCover n).deck x)
  have hy (x : S n) : y (-x) = y x := by simp only [y, hq]
  have near (x : S n) : θ x (y x) ≤ δ / 2 ∨ θ x (-(y x)) ≤ δ / 2 := by
    have hh := hν (projection n x)
    rw [← rep_proj (g _), pdist_proj] at hh
    exact min_le_iff.mp hh
  let f : S n → Signed.Label (Fin (m + 1)) := fun x =>
    if θ x (y x) ≤ δ / 2 then .inl (q x) else .inr (q x)
  -- the center with the label of `x` is at distance at most `δ / 2` from `x`
  let c : Signed.Label (Fin (m + 1)) → S n := Sum.elim (fun i => rep (g i)) fun i => -rep (g i)
  have hc (x : S n) : θ x (c (f x)) ≤ δ / 2 := by
    unfold f
    split_ifs with hh
    · exact hh
    · exact (near x).resolve_left hh
  have hcf (l) : c (Signed.flip _ l) = -c l := by
    rcases l with i | i
    · rfl
    · exact (neg_neg _).symm
  refine FlagComplex.indexLE_of_signed_labels _ (Equiv.refl _) (fun x => f x.toSphere)
    (fun a b hab hop => ?_) fun x => ?_
  · have ha := hc a.toSphere
    rw [hop, hcf, neg_right] at ha
    have hb := hc b.toSphere
    have hab' : θ a.toSphere b.toSphere < Real.pi - δ := hab
    linarith [triangle a.toSphere b.toSphere (c (f b.toSphere))]
  · change f (-x.toSphere) = _
    set x := x.toSphere
    have hn : θ (-x) (y (-x)) ≤ δ / 2 ↔ ¬ θ x (y x) ≤ δ / 2 := by
      rw [hy, neg_left]
      constructor
      · intro hh h'
        linarith
      · intro h'
        simpa only [neg_right] using (near x).resolve_left h'
    unfold f
    by_cases h' : θ x (y x) ≤ δ / 2 <;> simp [hn, h', hq]

/-- If `k` closed balls of radius `δ / 2` cover `ℝPⁿ`, `0 < δ < π`, then `VR(Sⁿ; π - δ)` is not
`(k - 1)`-connected. -/
theorem not_connGE_of_projective_cover {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    {g : Fin k → RP n} (hg : IsClosedCover pdist (δ / 2) g) :
    ¬ ConnGE (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization
      ((k : ℤ) - 1) := by
  intro hc
  rw [← complex_openGraph (by linarith)] at hc
  obtain _ | m := k
  · obtain ⟨x⟩ := sphere_nonempty n
    exact (hg (projection n x)).choose.elim0
  have hi := indexLE_openGraph hδ hδπ hg
  let _ := Z2.ofInvolution _ (FlagComplex.action_involutive (openGraph_refl (n := n)
    (r := Real.pi - δ) (by linarith) (by linarith)))
  have := Z2.continuousConstSMul_ofInvolution (FlagComplex.action_involutive (openGraph_refl
    (n := n) (r := Real.pi - δ) (by linarith) (by linarith))) (FlagComplex.continuous_action _)
  have h1 := (ConnGE.coindexGE (d := m + 1) hc).le_coind
  have h2 := Z2.ind_le_iff.mpr
    ((Z2.indexLE_ofInvolution_iff (FlagComplex.action_involutive _)).mpr hi)
  have h3 := (h1.trans Z2.coind_le_ind).trans h2
  have h4 : m + 1 ≤ m := by exact_mod_cast h3
  omega

/-- **The upper bound** (arXiv:2407.15818, Claim 4.2): if `2 cov_{ℝPⁿ}(k) ≤ δ < π`, `k ≥ 1`, then
`conn VR(Sⁿ; π - δ) < k - 1`. -/
theorem conn_vietorisRips_geoSphere_lt {k : ℕ} (hk : k ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi) (h : 2 * coveringRadius (X := RP n) pdist k ≤ δ) :
    conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization <
      (((k : ℤ) - 1 : ℤ) : WithTop ℤ) := by
  obtain ⟨g, hg⟩ := (exists_projective_cover_iff (n := n) hk (half_pos hδ).le).2 (by linarith)
  exact conn_lt_iff.mpr (not_connGE_of_projective_cover hδ hδπ hg)

/-! ### Theorem 1.1 and its corollaries -/

/-- **Theorem 1.1 of arXiv:2407.15818.** For `0 < δ < π` and `k ≥ 1`: if
`conn VR(Sⁿ; π - δ) = k - 1` then `cov_{Sⁿ}(2k + 2) ≤ δ < 2 cov_{ℝPⁿ}(k)`. -/
theorem coveringRadius_le_of_conn_eq {k : ℕ} (hk : k ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h : conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization =
      (((k : ℤ) - 1 : ℤ) : WithTop ℤ)) :
    coveringRadius (X := GeoSphere n) dist (2 * k + 2) ≤ δ ∧
      δ < 2 * coveringRadius (X := RP n) pdist k := by
  constructor
  · by_contra hc
    have h1 := le_conn_vietorisRips_geoSphere hδ hδπ (not_le.1 hc)
    rw [h, WithTop.coe_le_coe] at h1
    omega
  · by_contra hc
    have h1 := conn_vietorisRips_geoSphere_lt hk hδ hδπ (not_lt.1 hc)
    rw [h] at h1
    exact lt_irrefl _ h1

/-- **Corollary 1.2 of arXiv:2407.15818.** For `0 < δ < π` the connectivity of `VR(Sⁿ; π - δ)` is
an integer `c` with `½ C_{Sⁿ}(δ) - 2 ≤ c ≤ C_{ℝPⁿ}(δ/2) - 2`, where `C` denotes the least number of
closed balls of the given radius that cover. -/
theorem conn_vietorisRips_geoSphere_bounds {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ c : ℤ, conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization = c ∧
      (closedCovering (X := GeoSphere n) dist δ : ℝ) / 2 - 2 ≤ c ∧
      c ≤ (closedCovering (X := RP n) pdist (δ / 2) : ℤ) - 2 := by
  obtain ⟨g, hg⟩ : ∃ f : Fin (closedCovering (X := RP n) pdist (δ / 2)) → RP n,
      IsClosedCover pdist (δ / 2) f :=
    Nat.sInf_mem (s := {k | ∃ f : Fin k → RP n, IsClosedCover pdist (δ / 2) f})
      (exists_pdist_cover (half_pos hδ))
  have hup := not_connGE_of_projective_cover hδ hδπ hg
  have hne : Nonempty (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization :=
    ⟨AbstractSimplicialComplex.vertex _ (Classical.arbitrary _)⟩
  have hlow : (((-1 : ℤ)) : WithTop ℤ) ≤
      conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization :=
    le_conn_iff.mpr (by simpa using connGE_sub_one_iff.mpr ((isConnBelow_zero _).2 hne))
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (conn_lt_iff.mpr hup).ne_top
  refine ⟨c, hc.symm, ?_, ?_⟩
  · rw [← hc, WithTop.coe_le_coe] at hlow
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c + 1)
    -- otherwise `2k + 2` closed balls do not cover
    have hcov : ∃ f : Fin (2 * k + 2) → GeoSphere n, IsClosedCover dist δ f := by
      by_contra hcov
      have h1 := le_conn_iff.mpr (connGE_vietorisRips_of_balls (by linarith)
        (exists_mem_ball_of_not_cover hcov))
      rw [← hc, WithTop.coe_le_coe] at h1
      omega
    obtain ⟨f, hf⟩ := hcov
    have h2 : (closedCovering (X := GeoSphere n) dist δ : ℝ) ≤ 2 * k + 2 := by
      exact_mod_cast closedCovering_le hf
    have h3 : (c : ℝ) = k - 1 := by
      have : c = (k : ℤ) - 1 := by omega
      rw [this]
      push_cast
      ring
    rw [h3]
    linarith
  · have h1 := conn_lt_iff.mpr hup
    rw [← hc, WithTop.coe_lt_coe] at h1
    omega

private theorem conn_eq_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : conn X = conn Y := by
  refine WithTop.eq_of_forall_coe_le_iff fun k => ?_
  rw [le_conn_iff, le_conn_iff, connGE_congr e]

/-- For `n ≥ 1` and `0 < δ < π` there is `0 < δ' < δ` such that `VR(Sⁿ; π - δ')` has larger
connectivity than `VR(Sⁿ; π - δ)`. -/
theorem exists_conn_lt_conn_vietorisRips (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ δ' : ℝ, ∃ h : δ' < δ, 0 < δ' ∧
      conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith)).Realization <
        conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ') (by linarith)).Realization := by
  obtain ⟨k, g, hg⟩ := exists_pdist_cover (n := n) (half_pos hδ)
  obtain ⟨δ₁, hδ₁, hcov⟩ := exists_pos_not_cover hn (2 * k + 2)
  have hlt : min δ₁ (δ / 2) < δ := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨min δ₁ (δ / 2), hlt, lt_min hδ₁ (half_pos hδ), ?_⟩
  refine (conn_lt_iff.mpr (not_connGE_of_projective_cover hδ hδπ hg)).trans_le (le_trans ?_
    (le_conn_iff.mpr (connGE_vietorisRips_of_balls (k := k) (by linarith)
      (exists_mem_ball_of_not_cover ?_))))
  · exact WithTop.coe_le_coe.mpr (by omega)
  · rintro ⟨f, hf⟩
    obtain ⟨z, hz⟩ := hcov fun i => (f i).toSphere
    obtain ⟨i, hi⟩ := hf (GeoSphere.ofSphere z)
    exact absurd (hi.trans (min_le_left _ _)) (not_le.2 (hz i))

/-- **Corollary 1.3 of arXiv:2407.15818.** For `n ≥ 1` and `ε > 0` there are infinitely many scales
in the interval `(π - ε, π)` such that the complexes `VR(Sⁿ; r)` at these scales are pairwise not
homotopy equivalent; so the homotopy type changes infinitely many times on `(π - ε, π)`. -/
theorem exists_infinite_pairwise_not_homotopyEquiv (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Set (Ioo (0 : ℝ) Real.pi), s.Infinite ∧ (∀ r ∈ s, Real.pi - ε < r) ∧
      s.Pairwise fun r r' => IsEmpty ((vietorisRipsComplex (GeoSphere n) r r.2.1).Realization ≃ₕ
        (vietorisRipsComplex (GeoSphere n) r' r'.2.1).Realization) := by
  -- the scales `π - δ` for a decreasing sequence of `δ` with increasing connectivity
  let T := {δ : ℝ // 0 < δ ∧ δ < Real.pi ∧ δ < ε}
  let C : T → WithTop ℤ := fun δ =>
    conn (vietorisRipsComplex (GeoSphere n) (Real.pi - δ) (by linarith [δ.2.2.1])).Realization
  have hstep (δ : T) : ∃ δ' : T, C δ < C δ' := by
    obtain ⟨δ', h, h0, hlt⟩ := exists_conn_lt_conn_vietorisRips hn δ.2.1 δ.2.2.1
    exact ⟨⟨δ', h0, h.trans δ.2.2.1, h.trans δ.2.2.2⟩, hlt⟩
  have : Nonempty T := ⟨⟨min Real.pi ε / 2, by positivity,
    by linarith [min_le_left Real.pi ε, Real.pi_pos], by linarith [min_le_right Real.pi ε]⟩⟩
  choose next hnext using hstep
  let a : ℕ → T := fun j => next^[j] (Classical.arbitrary T)
  have ha : StrictMono (C ∘ a) := strictMono_nat_of_lt_succ fun j => by
    simp only [Function.comp, a, Function.iterate_succ_apply']
    exact hnext _
  let R : T → Ioo (0 : ℝ) Real.pi := fun δ =>
    ⟨Real.pi - δ, by linarith [δ.2.2.1], by linarith [δ.2.1]⟩
  have hR : Function.Injective R := fun x y h => Subtype.ext (by
    have := congrArg Subtype.val h
    simp only [R] at this
    linarith)
  refine ⟨range (R ∘ a), infinite_range_of_injective (hR.comp ha.injective.of_comp), ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    change Real.pi - ε < Real.pi - (a j : ℝ)
    linarith [(a j).2.2.2]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    refine ⟨fun e => hij ?_⟩
    have hCe : C (a i) = C (a j) := conn_eq_of_homotopyEquiv e
    exact congrArg (R ∘ a) (ha.injective hCe)

end TopComb.Rips
