module

public import TopComb.Rips.CircleSample
public import TopComb.MetricThickening.Complex
public import TopComb.Discontinuity.AngularSphere
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import Mathlib.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Singular.CompactSupport
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

/-!
# Ordinary Rips complexes at one third of the circumference

For a finite union of distinct equilateral triangle orbits on the circle, the
ordinary closed Rips complex at the critical scale is a cyclic graph power clique
complex. With `m` orbits its realization is a wedge of `m - 1` two-spheres.
-/

public section

noncomputable section

open AbstractSimplicialComplex Real Set
open scoped ContinuousMap

namespace MetricReconstruction

open TopComb TopComb.Discontinuity

/-- One third of the circumference in the angular metric on the unit circle. -/
@[expose] def circleRipsCriticalScale : ℝ := 2 * π / 3

theorem circleRipsCriticalScale_eq : circleRipsCriticalScale = 2 * π / 3 := rfl

theorem circleRipsCriticalScale_pos : 0 < circleRipsCriticalScale := by
  unfold circleRipsCriticalScale
  positivity

/-- Three critical scales make one full turn. -/
theorem three_mul_circleRipsCriticalScale : 3 * circleRipsCriticalScale = 2 * π := by
  unfold circleRipsCriticalScale
  ring

/-- The circle point with angular coordinate `t` in the geodesic metric. -/
def angularCirclePoint (t : ℝ) : AngSphere (EuclideanSpace ℝ (Fin 2)) :=
  AngSphere.ofSphere (Rips.circlePoint t)

/-- The angle of point `i`, where `i / m` counts thirds of the circle and
`a (i % m)` is the offset within that third. -/
@[expose]
def circleOrbitAngle {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (i : ℕ) : ℝ :=
  circleRipsCriticalScale * (i / m : ℕ) + a ⟨i % m, Nat.mod_lt _ hm⟩

private theorem circleOrbitAngle_add_mul {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (i k : ℕ) :
    circleOrbitAngle hm a (i + k * m) =
      circleOrbitAngle hm a i + k * circleRipsCriticalScale := by
  have hv : (⟨(i + k * m) % m, Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨i % m, Nat.mod_lt _ hm⟩ := Fin.ext (Nat.add_mul_mod_self_right _ _ _)
  unfold circleOrbitAngle
  rw [Nat.add_mul_div_right _ _ hm, hv, Nat.cast_add]
  ring

private theorem strictMono_circleOrbitAngle {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale) :
    StrictMono (circleOrbitAngle hm a) := by
  intro i j hij
  have hi := Nat.mod_add_div i m
  have hj := Nat.mod_add_div j m
  have hd : i / m ≤ j / m := Nat.div_le_div_right hij.le
  rcases hd.eq_or_lt with heq | hlt
  · have hmod : i % m < j % m := by
      rw [heq] at hi
      omega
    have hv := ha (show (⟨i % m, Nat.mod_lt _ hm⟩ : Fin m) < ⟨j % m, Nat.mod_lt _ hm⟩
      from hmod)
    unfold circleOrbitAngle
    rw [heq]
    exact add_lt_add_right hv _
  · have hcast : ((i / m : ℕ) : ℝ) + 1 ≤ (j / m : ℕ) := by exact_mod_cast hlt
    have hrow := mul_le_mul_of_nonneg_left hcast circleRipsCriticalScale_pos.le
    have hi' := (hrange ⟨i % m, Nat.mod_lt _ hm⟩).2
    have hj' := (hrange ⟨j % m, Nat.mod_lt _ hm⟩).1
    unfold circleOrbitAngle
    nlinarith only [hrow, hi', hj']

theorem angularCirclePoint_dist_eq_of_le {s t : ℝ} (hst : s ≤ t)
    (h : t - s ≤ 2 * π) :
    dist (angularCirclePoint s) (angularCirclePoint t) =
      if t - s ≤ π then t - s else 2 * π - (t - s) := by
  change Rips.θ (Rips.circlePoint s) (Rips.circlePoint t) = _
  split_ifs with hπ
  · exact Rips.angle_circlePoint hst hπ
  · rw [Rips.angle_circlePoint_eq_arccos, show s - t = (2 * π - (t - s)) - 2 * π by ring,
      cos_sub_two_pi, arccos_cos (by linarith) (by linarith)]

/-- One point in a sample consisting of `m` rotated equilateral triangles. -/
@[expose]
def circleOrbitPoint {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (i : Fin (3 * m)) :
    AngSphere (EuclideanSpace ℝ (Fin 2)) :=
  angularCirclePoint (circleOrbitAngle hm a i.val)

/-- A sample point at a specified offset and a specified third of the circle. -/
theorem angularCirclePoint_add_mul_mem_circleOrbitSample {m : ℕ} (hm : 0 < m)
    (a : Fin m → ℝ) (i : Fin m) (k : Fin 3) :
    angularCirclePoint (a i + k.val * circleRipsCriticalScale) ∈
      range (circleOrbitPoint hm a) := by
  let j : Fin (3 * m) := ⟨i.val + k.val * m, by
    calc i.val + k.val * m < m + k.val * m := Nat.add_lt_add_right i.isLt _
      _ = (k.val + 1) * m := by ring
      _ ≤ 3 * m := Nat.mul_le_mul_right m k.isLt⟩
  refine ⟨j, ?_⟩
  have hmod : (⟨(i.val + k.val * m) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
    Fin.ext (by
      change (i.val + k.val * m) % m = i.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt])
  change angularCirclePoint
    (circleRipsCriticalScale * ((i.val + k.val * m) / m : ℕ) +
      a ⟨(i.val + k.val * m) % m, Nat.mod_lt _ hm⟩) = _
  rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add, hmod, mul_comm, add_comm]

/-- Sector and offset formula for a vertex of a finite union of triangle orbits. -/
theorem circleOrbitPoint_eq {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (i : Fin (3 * m)) :
    circleOrbitPoint hm a i =
      angularCirclePoint (circleRipsCriticalScale * (i.val / m : ℕ) +
        a ⟨i.val % m, Nat.mod_lt _ hm⟩) :=
  rfl

private theorem circleOrbitAngle_sub_lt {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    (i j : Fin (3 * m)) :
    circleOrbitAngle hm a j.val - circleOrbitAngle hm a i.val < 2 * π := by
  have hs := strictMono_circleOrbitAngle hm ha hrange
  have h₀ := hs.monotone (Nat.zero_le i.val)
  have hj := hs j.isLt
  have hshift : circleOrbitAngle hm a (3 * m) = circleOrbitAngle hm a 0 +
      3 * circleRipsCriticalScale := by
    simpa only [zero_add, Nat.cast_ofNat] using circleOrbitAngle_add_mul hm a 0 3
  rw [hshift] at hj
  unfold circleRipsCriticalScale at hj
  linarith

private theorem circleOrbitPoint_injective {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale) :
    Function.Injective (circleOrbitPoint hm a) := by
  have step {i j : Fin (3 * m)} (hij : i < j) : circleOrbitPoint hm a i ≠
      circleOrbitPoint hm a j := by
    intro hab
    have hz := dist_eq_zero.mpr hab
    have hs := strictMono_circleOrbitAngle hm ha hrange (show i.val < j.val from hij)
    have hj := circleOrbitAngle_sub_lt hm ha hrange i j
    rw [circleOrbitPoint, circleOrbitPoint, angularCirclePoint_dist_eq_of_le hs.le hj.le] at hz
    split_ifs at hz <;> linarith
  intro i j he
  rcases lt_trichotomy i j with h | rfl | h
  · exact (step h he).elim
  · rfl
  · exact (step h he.symm).elim

private theorem dist_circleOrbitPoint_le_iff_of_le {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    {i j : Fin (3 * m)} (hij : i ≤ j) :
    dist (circleOrbitPoint hm a i) (circleOrbitPoint hm a j) ≤ circleRipsCriticalScale ↔
      j.val ≤ i.val + m ∨ i.val + 2 * m ≤ j.val := by
  let f := circleOrbitAngle hm a
  have hs : StrictMono f := strictMono_circleOrbitAngle hm ha hrange
  have h₁ : f (i.val + m) = f i.val + circleRipsCriticalScale := by
    simpa only [f, one_mul, Nat.one_mul, Nat.cast_one] using circleOrbitAngle_add_mul hm a i.val 1
  have h₂ : f (i.val + 2 * m) = f i.val + 2 * circleRipsCriticalScale :=
    circleOrbitAngle_add_mul hm a i.val 2
  rw [circleOrbitPoint, circleOrbitPoint,
    angularCirclePoint_dist_eq_of_le (hs.monotone hij) (circleOrbitAngle_sub_lt hm ha hrange i j).le]
  change (if f j.val - f i.val ≤ π then f j.val - f i.val else
      2 * π - (f j.val - f i.val)) ≤ circleRipsCriticalScale ↔ _
  rw [← hs.le_iff_le (a := j.val) (b := i.val + m),
    ← hs.le_iff_le (a := i.val + 2 * m) (b := j.val), h₁, h₂]
  unfold circleRipsCriticalScale
  split_ifs with h
  · constructor
    · intro hd
      exact Or.inl (by linarith)
    · rintro (hd | hd) <;> linarith [pi_pos]
  · constructor
    · intro hd
      exact Or.inr (by linarith)
    · rintro (hd | hd) <;> linarith [pi_pos]

theorem dist_circleOrbitPoint_le_iff {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale)
    (i j : Fin (3 * m)) :
    dist (circleOrbitPoint hm a i) (circleOrbitPoint hm a j) ≤ circleRipsCriticalScale ↔
      (j - i).val ≤ m ∨ (i - j).val ≤ m := by
  have step (s t : Fin (3 * m)) (h : s ≤ t) :
      dist (circleOrbitPoint hm a s) (circleOrbitPoint hm a t) ≤ circleRipsCriticalScale ↔
        (t - s).val ≤ m ∨ (s - t).val ≤ m := by
    rw [dist_circleOrbitPoint_le_iff_of_le hm ha hrange h, Nerve.Circular.val_sub_eq,
      Nerve.Circular.val_sub_eq]
    have hv : s.val ≤ t.val := h
    split_ifs <;> omega
  rcases le_total i j with h | h
  · exact step i j h
  · rw [dist_comm, or_comm]
    exact step j i h

/-- At the scale of Example C.3, the ordinary Rips complex of any sample formed by
`m` distinct equilateral triangle orbits has the homotopy type of a wedge of
`m - 1` two-spheres. -/
theorem ordinaryRips_circleOrbitSample_homotopyEquiv {m : ℕ} (hm : 0 < m)
    {a : Fin m → ℝ} (ha : StrictMono a) (hrange : ∀ i, a i ∈ Ico 0 circleRipsCriticalScale) :
    Nonempty (Realization (vietorisRipsLeComplex (range (circleOrbitPoint hm a))
      circleRipsCriticalScale_pos.le) ≃ₕ TopCat.sphereBouquet (m - 1) 2) := by
  classical
  let : NeZero (3 * m) := ⟨by omega⟩
  let e := Equiv.ofInjective (circleOrbitPoint hm a) (circleOrbitPoint_injective hm ha hrange)
  let K := vietorisRipsLeComplex (range (circleOrbitPoint hm a)) circleRipsCriticalScale_pos.le
  have hK : K.toPreAbstractSimplicialComplex =
      (Nerve.Circular.cliquePre (3 * m) m).map e := by
    refine SetLike.ext fun τ => ?_
    rw [Nerve.mem_map_equiv, Nerve.Circular.mem_cliqueComplex, Finset.image_nonempty]
    change (τ.Nonempty ∧ ∀ x ∈ τ, ∀ y ∈ τ, dist x y ≤ circleRipsCriticalScale) ↔ _
    refine and_congr_right fun _ => ?_
    simp only [Finset.forall_mem_image]
    refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
    have hd := dist_circleOrbitPoint_le_iff hm ha hrange (e.symm x) (e.symm y)
    simpa only [← Subtype.dist_eq, ← show ∀ i, (e i).val = circleOrbitPoint hm a i from
      fun _ => rfl, Equiv.apply_symm_apply] using hd
  obtain ⟨b⟩ := Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_even
    (n := 3 * m) (k := m) (by omega) 1 (by omega)
  have hcard : 3 * m - 2 * m - 1 = m - 1 := by omega
  rw [hcard] at b
  exact ⟨(Nerve.realizationHomeomorph K).toHomotopyEquiv.trans
    ((Nerve.congrHomeomorph hK).toHomotopyEquiv.trans
      ((Nerve.relabelHomeomorph _ e.toEmbedding).symm.toHomotopyEquiv.trans
        ((Nerve.realizationHomeomorph _).symm.toHomotopyEquiv.trans b)))⟩

theorem exists_circleOrbitPhase (x : AngSphere (EuclideanSpace ℝ (Fin 2))) :
    ∃ a ∈ Ico 0 circleRipsCriticalScale, ∃ k : Fin 3,
      angularCirclePoint (a + k.val * circleRipsCriticalScale) = x := by
  obtain ⟨w, hw⟩ := Rips.circlePoint_surjective x.toSphere
  have hπ : 0 < 2 * π := by positivity
  let v := toIcoMod hπ 0 w
  obtain ⟨hv, z, hz⟩ := (toIcoMod_eq_iff hπ).mp (rfl : toIcoMod hπ 0 w = v)
  have per : Function.Periodic Rips.circlePoint (2 * π) :=
    (show Function.Antiperiodic Rips.circlePoint π from Rips.circlePoint_add_pi).periodic_two_mul
  have hpoint : angularCirclePoint v = x := by
    rw [hz, per.zsmul z v] at hw
    exact congrArg AngSphere.ofSphere hw
  have h0 : 0 ≤ v := hv.1
  have htop : v < 0 + 2 * π := hv.2
  by_cases h₀ : v < circleRipsCriticalScale
  · exact ⟨v, ⟨h0, h₀⟩, 0, by simpa using hpoint⟩
  by_cases h₁ : v < 2 * circleRipsCriticalScale
  · refine ⟨v - circleRipsCriticalScale, ⟨by linarith, by linarith⟩, 1, ?_⟩
    simpa using hpoint
  · refine ⟨v - 2 * circleRipsCriticalScale, ⟨by linarith, ?_⟩, 2, ?_⟩
    · unfold circleRipsCriticalScale
      linarith
    · norm_num
      simpa using hpoint

/-- Every finite set of points of the circle is contained in a finite union of distinct
equilateral triangle orbits whose least phase is zero. -/
theorem exists_circleOrbitSample_superset_phaseZero
    (V : Finset (AngSphere (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (m : ℕ) (hm : 0 < m) (a : Fin m → ℝ),
      StrictMono a ∧ (∀ i, a i ∈ Ico 0 circleRipsCriticalScale) ∧
        a ⟨0, hm⟩ = 0 ∧ (V : Set _) ⊆ range (circleOrbitPoint hm a) := by
  classical
  choose phase hp k hk using exists_circleOrbitPhase
  let A := insert 0 (V.image phase)
  let m := A.card
  have hm : 0 < m := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let e := A.orderIsoOfFin (rfl : A.card = m)
  let a := A.orderEmbOfFin (rfl : A.card = m)
  have harange (i : Fin m) : a i ∈ Ico 0 circleRipsCriticalScale := by
    rcases Finset.mem_insert.mp (e i).2 with h | h
    · change (e i).val = 0 at h
      change (e i).val ∈ Ico 0 circleRipsCriticalScale
      rw [h]
      exact ⟨le_rfl, circleRipsCriticalScale_pos⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
      change (e i).val ∈ Ico 0 circleRipsCriticalScale
      rw [← hx]
      exact hp x
  have ha0 : a ⟨0, hm⟩ = 0 := by
    let j := e.symm ⟨0, Finset.mem_insert_self _ _⟩
    have hj : a j = 0 := congrArg Subtype.val (e.apply_symm_apply _)
    have hz : a ⟨0, hm⟩ ≤ a j := a.monotone (Fin.le_def.mpr (Nat.zero_le _))
    exact le_antisymm (hz.trans_eq hj) (harange _).1
  refine ⟨m, hm, a, a.strictMono, harange, ha0, ?_⟩
  · intro x hx
    let i := e.symm ⟨phase x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)⟩
    have hi : a i = phase x := congrArg Subtype.val (e.apply_symm_apply _)
    let j : Fin (3 * m) := ⟨i.val + (k x).val * m, by
      have h := (k x).isLt
      calc i.val + (k x).val * m < m + (k x).val * m :=
            Nat.add_lt_add_right i.isLt _
        _ = ((k x).val + 1) * m := by ring
        _ ≤ 3 * m := Nat.mul_le_mul_right m h⟩
    refine ⟨j, ?_⟩
    have ha : circleOrbitAngle hm a i.val = phase x := by
      have hv : (⟨i.val % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      unfold circleOrbitAngle
      rw [Nat.div_eq_of_lt i.isLt, hv, hi]
      simp
    change angularCirclePoint (circleOrbitAngle hm a (i.val + (k x).val * m)) = x
    rw [circleOrbitAngle_add_mul, ha]
    exact hk x

/-- Every finite set of points of the circle is contained in a finite union of distinct
equilateral triangle orbits. -/
theorem exists_circleOrbitSample_superset
    (V : Finset (AngSphere (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (m : ℕ) (hm : 0 < m) (a : Fin m → ℝ),
      StrictMono a ∧ (∀ i, a i ∈ Ico 0 circleRipsCriticalScale) ∧
        (V : Set _) ⊆ range (circleOrbitPoint hm a) := by
  obtain ⟨m, hm, a, ha, hrange, -, hV⟩ := exists_circleOrbitSample_superset_phaseZero V
  exact ⟨m, hm, a, ha, hrange, hV⟩

/-- The ordinary closed Vietoris–Rips complex of the geodesic unit circle at the critical
scale of Example C.3. -/
def criticalCircleRipsComplex :
    AbstractSimplicialComplex (AngSphere (EuclideanSpace ℝ (Fin 2))) :=
  vietorisRipsLeComplex _ circleRipsCriticalScale_pos.le

/-- A nonempty set of circle vertices lies in the critical Rips complex exactly when its
pairwise distances are at most one third of the circumference. -/
theorem mem_criticalCircleRipsComplex {s : Finset (AngSphere (EuclideanSpace ℝ (Fin 2)))} :
    s ∈ criticalCircleRipsComplex.toPreAbstractSimplicialComplex ↔
      s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ circleRipsCriticalScale :=
  Iff.rfl

theorem criticalCircleRipsComplex_restrict
    (W : Set (AngSphere (EuclideanSpace ℝ (Fin 2)))) :
    criticalCircleRipsComplex.restrict W =
      vietorisRipsLeComplex W circleRipsCriticalScale_pos.le := by
  classical
  apply AbstractSimplicialComplex.ext
  apply Set.ext
  intro σ
  change σ ∈ criticalCircleRipsComplex.restrict W ↔ σ ∈ vietorisRipsLeComplex W _
  rw [AbstractSimplicialComplex.mem_restrict_iff]
  change ((σ.image Subtype.val).Nonempty ∧
    ∀ x ∈ σ.image Subtype.val, ∀ y ∈ σ.image Subtype.val, dist x y ≤ circleRipsCriticalScale) ↔
      (σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ circleRipsCriticalScale)
  simp only [Finset.image_nonempty, Finset.forall_mem_image, Subtype.dist_eq]

private theorem exists_bouquet_superset {S : Set (Realization criticalCircleRipsComplex)}
    (hS : IsCompact S) : ∃ (U : Set (Realization criticalCircleRipsComplex)) (m : ℕ),
      Nonempty (U ≃ₕ TopCat.sphereBouquet m 2) ∧ S ⊆ U := by
  obtain ⟨V, hV⟩ := exists_finset_support_subset_of_isCompact hS
  obtain ⟨m, hm, a, ha, hrange, hsub⟩ := exists_circleOrbitSample_superset V
  let W := range (circleOrbitPoint hm a)
  let U := {x : Realization criticalCircleRipsComplex | (x.val.support : Set _) ⊆ W}
  refine ⟨U, m - 1, ?_, fun x hx => ?_⟩
  · have h := ordinaryRips_circleOrbitSample_homotopyEquiv hm ha hrange
    rw [← criticalCircleRipsComplex_restrict W] at h
    obtain ⟨e⟩ := h
    let f := (criticalCircleRipsComplex.restrictRealizationHomeomorph W).symm.toHomotopyEquiv
    exact ⟨f.trans e⟩
  · intro y hy
    exact hsub (hV x hx hy)

private theorem exists_simplyConnected_superset {S : Set (Realization criticalCircleRipsComplex)}
    (hS : IsCompact S) : ∃ U : Set (Realization criticalCircleRipsComplex),
      SimplyConnectedSpace U ∧ S ⊆ U := by
  obtain ⟨U, m, ⟨e⟩, h⟩ := exists_bouquet_superset hS
  let : SimplyConnectedSpace (TopCat.sphereBouquet m 2) :=
    TopCat.simplyConnectedSpace_sphereBouquet m (d := 2) (by decide)
  exact ⟨U, e.simplyConnectedSpace, h⟩

/-- The ordinary circle Rips realization in Example C.3 is simply connected at the
critical scale, since every compact subset lies in a finite simply connected realization. -/
theorem simplyConnectedSpace_criticalCircleRips :
    SimplyConnectedSpace (Realization criticalCircleRipsComplex) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · refine ⟨⟨criticalCircleRipsComplex.vertex (angularCirclePoint 0)⟩, fun x y => ?_⟩
    obtain ⟨U, hU, hsub⟩ := exists_simplyConnected_superset
      (S := {x, y}) ((isCompact_singleton (x := y)).insert x)
    let p := PathConnectedSpace.somePath
      (⟨x, hsub (by simp)⟩ : U) (⟨y, hsub (by simp)⟩ : U)
    exact ⟨p.map continuous_subtype_val⟩
  · intro x γ
    obtain ⟨U, hU, hsub⟩ := exists_simplyConnected_superset (isCompact_range γ.continuous)
    let x' : U := ⟨x, hsub ⟨0, γ.source⟩⟩
    let γ' : Path x' x' :=
      { toFun := fun t => ⟨γ t, hsub (mem_range_self t)⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    let i : C(U, Realization criticalCircleRipsComplex) := ⟨Subtype.val, continuous_subtype_val⟩
    have h := (SimplyConnectedSpace.paths_homotopic γ' (Path.refl x')).map i
    exact h

open AlgebraicTopology CategoryTheory Limits TauCeti in
/-- The ordinary critical circle Rips complex of Example C.3 has no positive integral
homology outside degree two. -/
theorem isZero_criticalCircleRipsHomology (j : ℕ) (hj : 0 < j) (h₂ : j ≠ 2) :
    IsZero (((singularChains ℤ).obj
      (TopCat.of (Realization criticalCircleRipsComplex))).homology j) := by
  let X := Realization criticalCircleRipsComplex
  let R := ModuleCat.of.{0} ℤ ℤ
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj R
  change IsZero (F.obj (TopCat.of X))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  suffices h : ∀ x : F.obj (TopCat.of X), x = 0 by
    exact ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  obtain ⟨S, hS, y, hy⟩ := exists_isCompact_singularHomologyMap_subtypeVal_eq R j x
  obtain ⟨U, m, ⟨e⟩, hSU⟩ := exists_bouquet_superset hS
  have hzero : IsZero (F.obj (TopCat.of U)) := by
    refine IsZero.of_iso ?_ (e.singularHomologyIso R j)
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hb : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj
        (TopCat.sphereBouquet m 2)) := by
      rw [TopCat.sphereBouquet_def]
      exact TopCat.isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := ℤ)
        (fun _ => h₂.symm)
    exact hb.of_iso ((reducedSingularHomologySuccIso R k).app (TopCat.sphereBouquet m 2)).symm
  let i := TopCat.ofHom (ContinuousMap.inclusion hSU)
  let p := TopCat.ofHom (ContinuousMap.subtypeVal U)
  have hip : i ≫ p = TopCat.ofHom (ContinuousMap.subtypeVal S) := rfl
  change F.map (TopCat.ofHom (ContinuousMap.subtypeVal S)) y = x at hy
  rw [← hy, ← hip, F.map_comp, ModuleCat.comp_apply]
  have : Subsingleton (F.obj (TopCat.of U)) := ModuleCat.isZero_iff_subsingleton.mp hzero
  rw [Subsingleton.elim (F.map i y) 0, map_zero]

end MetricReconstruction
