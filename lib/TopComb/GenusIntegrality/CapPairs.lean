module

public import TopComb.BaseBordism.NullHomotopies
public import TopComb.CliffordClasses.SphereBundles
public import TopComb.FramedManifolds.ProductPowers

/-!
# The sphere bundle of a sum with a line, relative to a section

Let `ν` be a real vector bundle over `B` and `W = S(ν ⊕ ℝ)`, with the points `(b, v, s)`. We compare
the pairs `(W, {s = -1})`, `(W, {s ≠ 1})` and the pairs of the total space of `ν`.

* `TopComb.ProjectionBundle.Cap.chart`: the map `v ↦ (2 v, 1 - |v|²)/(1 + |v|²)` of the total space,
  and `Cap.collapse`: a map of the total space that is the section `s = -1` for `|v| ≥ 1`;
* `Cap.injective_toAbs_southSet`: `Hⁿ(W, {s = -1}) → Hⁿ(W)` is injective;
* `Cap.exists_toAbs_eq`: a class of `W` that vanishes on the section comes from a class of
  `(W, {s ≠ 1})`;
* `Cap.pairPull_collapse`: the pullbacks of such a class along the chart and along the collapse
  agree relative to `|v| > 1`.
-/

@[expose] public section

noncomputable section

open Topology Set CategoryTheory TauCeti
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped unitInterval

namespace TopComb.ProjectionBundle.Cap

variable {B V : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ν : ProjectionBundle B V}

omit [InnerProductSpace ℝ V] in
theorem len_pos {v : V} {s : ℝ} (h : 0 < s ^ 2 + ‖v‖ ^ 2) : 0 < len v s :=
  Real.sqrt_pos.2 (by rwa [add_comm])

/-- The value of a lift depends only on the values of the data. -/
theorem lift_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {g : C(X, B)}
    {g' : C(Y, B)} {v : C(X, V)} {v' : C(Y, V)} {p : C(X, ℝ)} {p' : C(Y, ℝ)}
    (hv : ∀ x, ν.pr (g x) (v x) = v x) (hp : ∀ x, 0 < p x ^ 2 + ‖v x‖ ^ 2)
    (hv' : ∀ x, ν.pr (g' x) (v' x) = v' x) (hp' : ∀ x, 0 < p' x ^ 2 + ‖v' x‖ ^ 2) {x : X} {y : Y}
    (h₁ : g x = g' y) (h₂ : v x = v' y) (h₃ : p x = p' y) :
    lift g v p hv hp x = lift g' v' p' hv' hp' y :=
  Cap.ext h₁ (by rw [fst_lift, fst_lift, h₂, h₃]) (by rw [ht_lift, ht_lift, h₂, h₃])

/-! ### Homotopies of lifts -/

section Homotopy

variable {X : Type} [TopologicalSpace X] {g : C(X, B)} {v v' : C(X, V)} {p p' : C(X, ℝ)}
  (hv : ∀ x, ν.pr (g x) (v x) = v x) (hp : ∀ x, 0 < p x ^ 2 + ‖v x‖ ^ 2)
  (hv' : ∀ x, ν.pr (g x) (v' x) = v' x) (hp' : ∀ x, 0 < p' x ^ 2 + ‖v' x‖ ^ 2)

/-- The linear homotopy of two maps into the sphere bundle, if the segments do not meet zero. -/
def liftHomotopy (h : ∀ t : I, ∀ x, 0 < ((1 - (t : ℝ)) * p x + t * p' x) ^ 2 +
    ‖(1 - (t : ℝ)) • v x + (t : ℝ) • v' x‖ ^ 2) :
    (lift g v p hv hp).Homotopy (lift g v' p' hv' hp') where
  toContinuousMap := lift ⟨fun z : I × X ↦ g z.2, by fun_prop⟩
    ⟨fun z ↦ (1 - (z.1 : ℝ)) • v z.2 + (z.1 : ℝ) • v' z.2, by fun_prop⟩
    ⟨fun z ↦ (1 - (z.1 : ℝ)) * p z.2 + z.1 * p' z.2, by fun_prop⟩
    (fun z ↦ by
      change ν.pr (g z.2) ((1 - (z.1 : ℝ)) • v z.2 + (z.1 : ℝ) • v' z.2) = _
      rw [map_add, map_smul, map_smul, hv, hv']
      rfl) fun z ↦ h z.1 z.2
  map_zero_left x := lift_congr _ _ _ _ rfl
    (show (1 - ((0 : I) : ℝ)) • v x + ((0 : I) : ℝ) • v' x = v x by simp)
    (show (1 - ((0 : I) : ℝ)) * p x + ((0 : I) : ℝ) * p' x = p x by simp)
  map_one_left x := lift_congr _ _ _ _ rfl
    (show (1 - ((1 : I) : ℝ)) • v x + ((1 : I) : ℝ) • v' x = v' x by simp)
    (show (1 - ((1 : I) : ℝ)) * p x + ((1 : I) : ℝ) * p' x = p' x by simp)

end Homotopy

variable (ν) in
/-- The points of the section `s = -1`. -/
def southSet : Set ν.Cap := {z | z.ht = -1}

variable (ν) in
/-- The complement of the section `s = 1`. -/
def northCompl : Set ν.Cap := {z | z.ht ≠ 1}

theorem southSet_subset : southSet ν ⊆ northCompl ν := fun z hz h ↦ by
  rw [show z.ht = -1 from hz] at h
  norm_num at h

theorem mapsTo_id_southSet : MapsTo (ContinuousMap.id ν.Cap) (southSet ν) (northCompl ν) :=
  fun _ hz ↦ southSet_subset hz

theorem fst_eq_zero {z : ν.Cap} (hz : z.ht ^ 2 = 1) : z.fst = 0 := by
  have h := z.norm_sq
  rw [hz] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

theorem south_mem (b : B) : south ν b ∈ southSet ν := ht_south b

theorem south_pt {z : ν.Cap} (hz : z ∈ southSet ν) : south ν z.pt = z := by
  have hz' : z.ht = -1 := hz
  exact Cap.ext rfl ((fst_south _).trans (fst_eq_zero (by rw [hz']; norm_num)).symm)
    ((ht_south _).trans hz'.symm)

theorem ht_eq_neg_one {z : ν.Cap} (hz : z ∈ northCompl ν) (h : z.fst = 0) : z.ht = -1 := by
  have h₁ := z.norm_sq
  rw [h, norm_zero, zero_pow two_ne_zero, zero_add] at h₁
  exact (mul_self_eq_one_iff.1 ((sq _).symm.trans h₁)).resolve_left hz

/-! ### The cohomology of the pairs -/

section Cohomology

variable {k : Type} [CommRing k] {n : ℕ}

/-- The section is a retract, so the classes relative to the section are classes of the sphere
bundle. -/
theorem injective_toAbs_southSet {k : Type} [Field k] {i : ℕ} (hi : i + 1 = n) :
    Function.Injective (toAbs (k := k) (southSet ν) n) := by
  refine injective_toAbs_of_surjective _ hi fun x ↦ ?_
  let e : C(B, southSet ν) := ⟨fun b ↦ ⟨south ν b, south_mem b⟩, by fun_prop⟩
  refine ⟨absPull (e.comp (toBase ν)) i x, ?_⟩
  rw [absPull_absPull, show (e.comp (toBase ν)).comp (.subtypeVal _) = .id _ from
    ContinuousMap.ext fun z ↦ Subtype.ext (south_pt z.2), absPull_id]

/-- The complement of the section `s = 1` is deformed into the section `s = -1`. -/
def northHomotopy : (ContinuousMap.subtypeVal (northCompl ν)).Homotopy
    ((south ν).comp ((toBase ν).comp (.subtypeVal (northCompl ν)))) :=
  let ι : C(northCompl ν, ν.Cap) := .subtypeVal _
  let v : C(northCompl ν, V) := ⟨fun z ↦ z.1.fst, by fun_prop⟩
  let p : C(northCompl ν, ℝ) := ⟨fun z ↦ z.1.ht, by fun_prop⟩
  have hv (z) : ν.pr ((toBase ν).comp ι z) (v z) = v z := z.1.pr_fst
  have hp (z) : 0 < p z ^ 2 + ‖v z‖ ^ 2 := by
    change 0 < z.1.ht ^ 2 + ‖z.1.fst‖ ^ 2
    rw [add_comm, z.1.norm_sq]
    exact one_pos
  (liftHomotopy (g := (toBase ν).comp ι) (v := v) (p := p) (v' := 0) (p' := .const _ (-1)) hv hp
    (fun _ ↦ map_zero _) (fun _ ↦ by simp) (fun t z ↦ by
      change 0 < ((1 - (t : ℝ)) * z.1.ht + t * -1) ^ 2 +
        ‖(1 - (t : ℝ)) • z.1.fst + (t : ℝ) • (0 : V)‖ ^ 2
      rw [smul_zero, add_zero, norm_smul, mul_pow]
      rcases eq_or_ne z.1.fst 0 with h | h
      · rw [ht_eq_neg_one z.2 h, h, ← add_mul, sub_add_cancel]
        norm_num
      · rcases eq_or_ne (t : ℝ) 1 with ht | ht
        · rw [ht]
          norm_num
        · have h₁ : 0 < ‖(1 - (t : ℝ))‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ht.symm)) 2
          have h₂ : 0 < ‖z.1.fst‖ ^ 2 := pow_pos (norm_pos_iff.2 h) 2
          positivity)).cast
    (lift_eq _ _ _ _ _ ι (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl)
    (lift_eq _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ (fst_south _).symm) fun _ ↦ (ht_south _).symm)

theorem northHomotopy_mem (t : I) (z : northCompl ν) : northHomotopy (t, z) ∈ northCompl ν := by
  intro h
  have h₁ := fst_eq_zero (z := northHomotopy (t, z)) (by rw [h, one_pow])
  let w : V := (1 - (t : ℝ)) • z.1.fst + (t : ℝ) • (0 : V)
  let q : ℝ := (1 - (t : ℝ)) * z.1.ht + t * -1
  change (len w q)⁻¹ • w = 0 at h₁
  change (len w q)⁻¹ * q = 1 at h
  have hq : q = -1 := by
    rcases smul_eq_zero.1 h₁ with h₂ | h₂
    · rw [h₂, zero_mul] at h
      exact (zero_ne_one h).elim
    · rw [show w = (1 - (t : ℝ)) • z.1.fst by simp [w]] at h₂
      rcases smul_eq_zero.1 h₂ with h₃ | h₃
      · change (1 - (t : ℝ)) * z.1.ht + t * -1 = -1
        rw [h₃, ← sub_eq_zero.1 h₃]
        ring
      · change (1 - (t : ℝ)) * z.1.ht + t * -1 = -1
        rw [ht_eq_neg_one z.2 h₃]
        ring
  rw [hq] at h
  have hl : 0 ≤ (len w (-1))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  linarith

/-- The classes relative to `s ≠ 1` are classes of the sphere bundle. -/
theorem injective_toAbs_northCompl {k : Type} [Field k] {i : ℕ} (hi : i + 1 = n) :
    Function.Injective (toAbs (k := k) (northCompl ν) n) := by
  refine injective_toAbs_of_surjective _ hi fun x ↦ ?_
  let e : C(B, northCompl ν) := ⟨fun b ↦ ⟨south ν b, southSet_subset (south_mem b)⟩, by fun_prop⟩
  let G : (ContinuousMap.id (northCompl ν)).Homotopy
      ((e.comp (toBase ν)).comp (.subtypeVal _)) :=
    { toFun := fun q ↦ ⟨northHomotopy q, northHomotopy_mem q.1 q.2⟩
      continuous_toFun := northHomotopy.continuous.subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (northHomotopy.map_zero_left z)
      map_one_left := fun z ↦ Subtype.ext (northHomotopy.map_one_left z) }
  refine ⟨absPull (e.comp (toBase ν)) i x, ?_⟩
  rw [absPull_absPull, ← LinearMap.congr_fun (absPull_eq_of_homotopy G i) x, absPull_id]

/-- A class that vanishes on the section `s = -1` is a class relative to `s ≠ 1`. -/
theorem exists_toAbs_eq (u : AbsH k ν.Cap n) (hu : absPull (south ν) n u = 0) :
    ∃ Φ : PairH k ν.Cap (northCompl ν) n, toAbs _ n Φ = u := by
  refine (absPull_val_eq_zero_iff _ n u).1 ?_
  refine (LinearMap.congr_fun (absPull_eq_of_homotopy northHomotopy n) u).trans ?_
  rw [← absPull_absPull, hu, map_zero]

end Cohomology

/-! ### Maps of the total space -/

/-- The base point as a continuous map on the total space. -/
def totBase (ν : ProjectionBundle B V) : C(Tot ν.pr, B) := ⟨Tot.pt, Tot.continuous_pt⟩

theorem chart_pos (z : Tot ν.pr) :
    0 < (1 - ‖z.vec‖ ^ 2) ^ 2 + ‖(2 : ℝ) • z.vec‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ‖z.vec‖, sq_nonneg (‖z.vec‖ ^ 2)]

/-- **The chart** `v ↦ (2 v, 1 - |v|²)/(1 + |v|²)` of the sphere bundle around `s = 1`. -/
def chart (ν : ProjectionBundle B V) : C(Tot ν.pr, ν.Cap) :=
  lift (totBase ν) ⟨fun z ↦ (2 : ℝ) • z.vec, by fun_prop⟩ ⟨fun z ↦ 1 - ‖z.vec‖ ^ 2, by fun_prop⟩
    (fun z ↦ by
      change ν.pr z.pt ((2 : ℝ) • z.vec) = _
      rw [map_smul, z.apply_vec]
      rfl) chart_pos

theorem collapse_pos (z : Tot ν.pr) :
    0 < (1 - 2 * min ‖z.vec‖ 1) ^ 2 + ‖max (1 - ‖z.vec‖) 0 • z.vec‖ ^ 2 := by
  rcases le_or_gt 1 ‖z.vec‖ with h | h
  · rw [min_eq_right h]
    norm_num
    positivity
  · rcases eq_or_ne z.vec 0 with h₀ | h₀
    · rw [h₀]
      norm_num
    · have h₁ : max (1 - ‖z.vec‖) 0 ≠ 0 := by
        rw [max_eq_left (by linarith)]
        linarith
      have := pow_pos (norm_pos_iff.2 (smul_ne_zero h₁ h₀)) 2
      positivity

/-- **The collapse** of the total space: the section `s = -1` for `|v| ≥ 1`. -/
def collapse (ν : ProjectionBundle B V) : C(Tot ν.pr, ν.Cap) :=
  lift (totBase ν) ⟨fun z ↦ max (1 - ‖z.vec‖) 0 • z.vec, by fun_prop⟩
    ⟨fun z ↦ 1 - 2 * min ‖z.vec‖ 1, by fun_prop⟩
    (fun z ↦ by
      change ν.pr z.pt (max (1 - ‖z.vec‖) 0 • z.vec) = _
      rw [map_smul, z.apply_vec]
      rfl) collapse_pos

theorem collapse_eq_south {z : Tot ν.pr} (hz : 1 ≤ ‖z.vec‖) :
    collapse ν z = south ν z.pt := by
  have h₁ : max (1 - ‖z.vec‖) 0 • z.vec = 0 := by
    rw [max_eq_right (by linarith), zero_smul]
  have h₂ : 1 - 2 * min ‖z.vec‖ 1 = -1 := by
    rw [min_eq_right hz]
    norm_num
  have h₃ : len (0 : V) (-1) = 1 := len_eq_one (by rw [norm_zero]; norm_num)
  rw [collapse]
  refine Cap.ext ?_ ?_ ?_
  · rw [pt_lift, pt_south, totBase, ContinuousMap.coe_mk]
  · rw [fst_lift, ContinuousMap.coe_mk, h₁, smul_zero, fst_south]
  · rw [ht_lift, ContinuousMap.coe_mk, ContinuousMap.coe_mk, h₁, h₂, h₃, ht_south, inv_one,
      one_mul]

theorem mapsTo_collapse : MapsTo (collapse ν) {z | 1 < ‖z.vec‖} (southSet ν) := fun z hz ↦ by
  rw [collapse_eq_south (le_of_lt hz)]
  exact south_mem _

/-- The point `s = 1` is the value at the zero vectors only. -/
theorem lift_mem_northCompl {X : Type} [TopologicalSpace X] {g : C(X, B)} {v : C(X, V)}
    {p : C(X, ℝ)} (hv : ∀ x, ν.pr (g x) (v x) = v x) (hp : ∀ x, 0 < p x ^ 2 + ‖v x‖ ^ 2) {x : X}
    (h : v x ≠ 0 ∨ p x < 0) : lift g v p hv hp x ∈ northCompl ν := fun h₁ ↦ by
  have h₂ := len_pos (hp x)
  rcases h with h | h
  · have h₃ := fst_eq_zero (z := lift g v p hv hp x) (by rw [h₁, one_pow])
    rw [fst_lift] at h₃
    exact smul_ne_zero (inv_ne_zero h₂.ne') h h₃
  · rw [ht_lift] at h₁
    have := mul_neg_of_pos_of_neg (inv_pos.2 h₂) h
    linarith

theorem liftHomotopy_mem_northCompl {X : Type} [TopologicalSpace X] {g : C(X, B)} {v v' : C(X, V)}
    {p p' : C(X, ℝ)} (hv : ∀ x, ν.pr (g x) (v x) = v x) (hp : ∀ x, 0 < p x ^ 2 + ‖v x‖ ^ 2)
    (hv' : ∀ x, ν.pr (g x) (v' x) = v' x) (hp' : ∀ x, 0 < p' x ^ 2 + ‖v' x‖ ^ 2)
    (h : ∀ t : I, ∀ x, 0 < ((1 - (t : ℝ)) * p x + t * p' x) ^ 2 +
      ‖(1 - (t : ℝ)) • v x + (t : ℝ) • v' x‖ ^ 2) {t : I} {x : X}
    (h₁ : (1 - (t : ℝ)) * p x + t * p' x < 0) :
    liftHomotopy hv hp hv' hp' h (t, x) ∈ northCompl ν := by
  have h₂ := len_pos (h t x)
  intro h₃
  change (len ((1 - (t : ℝ)) • v x + (t : ℝ) • v' x) ((1 - (t : ℝ)) * p x + t * p' x))⁻¹ *
    ((1 - (t : ℝ)) * p x + t * p' x) = 1 at h₃
  have := mul_neg_of_pos_of_neg (inv_pos.2 h₂) h₁
  linarith

theorem mapsTo_chart : MapsTo (chart ν) {z | z.vec ≠ 0} (northCompl ν) := fun _ hz ↦
  lift_mem_northCompl _ _ (.inl (smul_ne_zero two_ne_zero hz))

theorem norm_gt_subset : {z : Tot ν.pr | 1 < ‖z.vec‖} ⊆ {z | z.vec ≠ 0} := fun z hz h ↦ by
  rw [mem_ofPred_eq, h, norm_zero] at hz
  exact not_lt.2 zero_le_one hz

theorem mapsTo_id_norm_gt :
    MapsTo (ContinuousMap.id (Tot ν.pr)) {z | 1 < ‖z.vec‖} {z | z.vec ≠ 0} :=
  fun _ hz ↦ norm_gt_subset hz

/-- **The collapse and the chart** give the same classes relative to the vectors of length greater
than one. -/
theorem pairPull_collapse {k : Type} [CommRing k] {n : ℕ} (Φ : PairH k ν.Cap (northCompl ν) n) :
    pairPull (collapse ν) (mapsTo_collapse.mono_right southSet_subset) n Φ =
      pairPull (chart ν) (mapsTo_chart.mono_left norm_gt_subset) n Φ := by
  refine LinearMap.congr_fun (pairPull_eq_of_homotopy _ _ (liftHomotopy _ _ _ _ fun t z ↦ ?_)
    (fun t z hz ↦ ?_) n) Φ
  · change 0 < ((1 - (t : ℝ)) * (1 - 2 * min ‖z.vec‖ 1) + t * (1 - ‖z.vec‖ ^ 2)) ^ 2 +
      ‖(1 - (t : ℝ)) • (max (1 - ‖z.vec‖) 0 • z.vec) + (t : ℝ) • ((2 : ℝ) • z.vec)‖ ^ 2
    have h₀ := t.2.1
    have h₁ := t.2.2
    rw [smul_smul, smul_smul, ← add_smul]
    rcases eq_or_ne z.vec 0 with h | h
    · rw [h]
      norm_num
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · have := collapse_pos z
      simpa [ht] using this
    · have h₂ : 0 < (1 - (t : ℝ)) * max (1 - ‖z.vec‖) 0 + t * 2 := by
        have : 0 ≤ (1 - (t : ℝ)) * max (1 - ‖z.vec‖) 0 :=
          mul_nonneg (by linarith) (le_max_right _ _)
        have : 0 < (t : ℝ) := lt_of_le_of_ne h₀ ht.symm
        linarith
      have := pow_pos (norm_pos_iff.2 (smul_ne_zero h₂.ne' h)) 2
      positivity
  · refine liftHomotopy_mem_northCompl _ _ _ _ _ ?_
    change (1 - (t : ℝ)) * (1 - 2 * min ‖z.vec‖ 1) + t * (1 - ‖z.vec‖ ^ 2) < 0
    have h₀ := t.2.1
    have h₁ := t.2.2
    have hz' : 1 < ‖z.vec‖ := hz
    rw [min_eq_right hz'.le]
    have h₂ : 1 - ‖z.vec‖ ^ 2 < 0 := by nlinarith
    rcases eq_or_ne (t : ℝ) 1 with ht | ht
    · rw [ht]
      linarith
    · have h₃ : (t : ℝ) < 1 := lt_of_le_of_ne h₁ ht
      nlinarith

end TopComb.ProjectionBundle.Cap
