module

public import ColorfulBU.Basic
public import TopComb.Index.Crosspolytope

@[expose] public section

/-!
# Simplex maps and the Radon–KKM alternative

The coordinates of the deleted join give the alternative in Theorem 4.3 of arXiv:2309.14539.
A zero gives a Radon partition, and a nonzero diagonal value gives a point in every cover set.
The topological Radon theorem is stated with source dimension `d + 1` and target dimension `d`.
-/

noncomputable section

open Set Metric TopComb TopComb.Examples
open scoped BigOperators

namespace ColorfulBU

/-- The standard `d`-simplex, with its subspace topology. -/
abbrev SimplexPoint (d : ℕ) := ↥(TopComb.Simplex d)

instance simplexPointCompactSpace (d : ℕ) : CompactSpace (SimplexPoint d) :=
  isCompact_iff_compactSpace.mp (isCompact_Simplex d)

/-- The face of the standard simplex supported on a set of vertices. -/
def simplexFace {d : ℕ} (J : Finset (Fin (d + 1))) : Set (SimplexPoint d) :=
  {x | ∀ i, i ∉ J → x.val i = 0}

/-- A Radon partition consists of complementary faces with meeting images. -/
def HasRadonPartition {d : ℕ} {Y : Type*} (f : SimplexPoint d → Y) : Prop :=
  ∃ J : Finset (Fin (d + 1)),
    ∃ x ∈ simplexFace J, ∃ y ∈ simplexFace Jᶜ, f x = f y

/-- Equal images of points with disjoint supports give a Radon partition. -/
theorem hasRadonPartition_of_disjoint {d : ℕ} {Y : Type*}
    (f : SimplexPoint d → Y) (x y : SimplexPoint d)
    (hdisj : Disjoint (supp x.val) (supp y.val)) (hxy : f x = f y) :
    HasRadonPartition f := by
  classical
  refine ⟨supp x.val, x, ?_, y, ?_, hxy⟩
  · intro i hi
    exact not_not.mp (fun h => hi (mem_supp.mpr h))
  · intro i hi
    have hxi : i ∈ supp x.val := by simpa using hi
    by_contra hyi
    exact Finset.disjoint_left.mp hdisj hxi (mem_supp.mpr hyi)

/-- The coordinate extension of a simplex map; values outside the simplex are zero. -/
def simplexExtension {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := by
  classical
  exact if hx : x ∈ TopComb.Simplex d then (f ⟨x, hx⟩).val else 0

@[simp] theorem simplexExtension_apply {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    (x : SimplexPoint d) : simplexExtension f x.val = (f x).val := by
  simp only [simplexExtension, dite_eq_left x.property]

theorem continuousOn_simplexExtension {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d)) :
    ContinuousOn (simplexExtension f) (TopComb.Simplex d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_subtype_val.comp f.continuous using 1
  ext x i
  exact congrFun (simplexExtension_apply f x) i

theorem simplexExtension_nonneg {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    {x : Fin (d + 1) → ℝ} (hx : x ∈ TopComb.Simplex d) (i : Fin (d + 1)) :
    0 ≤ simplexExtension f x i := by
  simpa [simplexExtension, hx] using (f ⟨x, hx⟩).property.1 i

theorem simplexExtension_sum {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    {x : Fin (d + 1) → ℝ} (hx : x ∈ TopComb.Simplex d) :
    ∑ i, simplexExtension f x i = 1 := by
  simpa [simplexExtension, hx] using (f ⟨x, hx⟩).property.2

theorem simplexHalfJoin_nonneg {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    (z : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    0 ≤ simplexHalfJoin (simplexExtension f) z i := by
  by_cases hz : 0 < posMass z
  · simp only [simplexHalfJoin, ite_eq_left hz, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hz.le (simplexExtension_nonneg f (inv_posMass_smul_mem_Simplex hz) i)
  · simp [simplexHalfJoin, hz]

theorem sum_simplexHalfJoin {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    (z : Fin (d + 1) → ℝ) :
    ∑ i, simplexHalfJoin (simplexExtension f) z i = posMass z := by
  by_cases hz : 0 < posMass z
  · simp only [simplexHalfJoin, ite_eq_left hz, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      simplexExtension_sum f (inv_posMass_smul_mem_Simplex hz), mul_one]
  · have he : posMass z = 0 := le_antisymm (le_of_not_gt hz) (posMass_nonneg z)
    simp [simplexHalfJoin, he]

/-- The odd map of the deleted join into the coordinate space of the simplex. -/
def simplexJoinSphereMap {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d)) :
    C(Sphere d, Fin (d + 1) → ℝ) :=
  ⟨fun x => (simplexJoinMap (simplexExtension f) (fun i => x.val i)).1,
    (continuous_simplexJoinMap (continuousOn_simplexExtension f)).fst.comp (by fun_prop)⟩

theorem simplexJoinSphereMap_odd {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    (x : Sphere d) : simplexJoinSphereMap f (-x) = -simplexJoinSphereMap f x := by
  exact congrArg Prod.fst (simplexJoinMap_neg (simplexExtension f) (fun i => x.val i))

theorem sum_simplexJoinMap {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    (z : Fin (d + 1) → ℝ) :
    ∑ i, (simplexJoinMap (simplexExtension f) z).1 i =
      (simplexJoinMap (simplexExtension f) z).2 := by
  simp only [simplexJoinMap, Pi.sub_apply, Finset.sum_sub_distrib, sum_simplexHalfJoin]

/-- A zero of the deleted-join map gives the Radon branch of the alternative. -/
theorem hasRadonPartition_of_join_zero {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    {z : Fin (d + 1) → ℝ} (hz : z ≠ 0)
    (hzero : (simplexJoinMap (simplexExtension f) z).1 = 0) : HasRadonPartition f := by
  have hsecond : (simplexJoinMap (simplexExtension f) z).2 = 0 := by
    rw [← sum_simplexJoinMap f z, hzero]
    simp
  have hpair : simplexJoinMap (simplexExtension f) z = 0 := Prod.ext hzero hsecond
  obtain ⟨_, _, w, ⟨u, hu, huw⟩, ⟨v, hv, hvw⟩⟩ := simplexJoinMap_eq_zero hz hpair
  let x : SimplexPoint d := ⟨u, hu.1⟩
  let y : SimplexPoint d := ⟨v, hv.1⟩
  apply hasRadonPartition_of_disjoint f x y
  · exact (disjoint_posSupp_negSupp z).mono hu.2 hv.2
  · apply Subtype.ext
    have he : simplexExtension f u = simplexExtension f v := huw.trans hvw.symm
    simpa [x, y, simplexExtension, hu.1, hv.1] using he

/-- A positive point of the join map lies over a point where every simplex coordinate
is positive. -/
theorem exists_pos_of_join_pos {d : ℕ} (f : C(SimplexPoint d, SimplexPoint d))
    {z : Fin (d + 1) → ℝ}
    (hz : ∀ i, 0 < (simplexJoinMap (simplexExtension f) z).1 i) :
    ∃ x : SimplexPoint d, ∀ i, 0 < (f x).val i := by
  have hp : 0 < posMass z := by
    by_contra hn
    have h := hz 0
    have hnonneg := simplexHalfJoin_nonneg f (-z) 0
    have hzero : simplexHalfJoin (simplexExtension f) z 0 = 0 := by
      simp [simplexHalfJoin, hn]
    change 0 < simplexHalfJoin (simplexExtension f) z 0 -
      simplexHalfJoin (simplexExtension f) (-z) 0 at h
    rw [hzero, zero_sub] at h
    exact (not_lt_of_ge hnonneg) (neg_pos.mp h)
  let x : SimplexPoint d := ⟨(posMass z)⁻¹ • posCoords z, inv_posMass_smul_mem_Simplex hp⟩
  refine ⟨x, fun i => ?_⟩
  have h := hz i
  have hn := simplexHalfJoin_nonneg f (-z) i
  have he : (simplexJoinMap (simplexExtension f) z).1 i =
      posMass z * (f x).val i - simplexHalfJoin (simplexExtension f) (-z) i := by
    change simplexHalfJoin (simplexExtension f) z i - _ = _
    rw [simplexHalfJoin, ite_eq_left hp]
    change posMass z * simplexExtension f x.val i - _ = _
    rw [simplexExtension_apply]
  rw [he] at h
  have hmul : 0 < posMass z * (f x).val i := by linarith
  exact (mul_pos_iff_of_pos_left hp).mp hmul

/-- Theorem 4.3 of arXiv:2309.14539: a subordinate partition of unity has a Radon partition,
or the members of the open cover have a common point. -/
theorem theorem_4_3 {d : ℕ} (A : Fin (d + 1) → Set (SimplexPoint d))
    (_hA : ∀ i, IsOpen (A i)) (_hcov : ∀ x, ∃ i, x ∈ A i)
    (f : C(SimplexPoint d, SimplexPoint d))
    (hsub : ∀ x i, 0 < (f x).val i → x ∈ A i) :
    HasRadonPartition f ∨ ∃ x, ∀ i, x ∈ A i := by
  obtain ⟨x, hx⟩ := theorem_2_1_c (simplexJoinSphereMap f) (simplexJoinSphereMap_odd f)
  let r := simplexJoinSphereMap f x 0
  by_cases hr : r = 0
  · left
    apply hasRadonPartition_of_join_zero f (sphere_coords_ne_zero x)
    ext i
    exact (hx i 0).trans hr
  · right
    have hpositive : ∃ y : Sphere d, ∀ i, 0 < simplexJoinSphereMap f y i := by
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · refine ⟨-x, fun i => ?_⟩
        rw [simplexJoinSphereMap_odd]
        change 0 < -simplexJoinSphereMap f x i
        rw [hx i 0]
        exact neg_pos.mpr hneg
      · refine ⟨x, fun i => ?_⟩
        rw [hx i 0]
        exact hpos
    obtain ⟨y, hy⟩ := hpositive
    obtain ⟨u, hu⟩ := exists_pos_of_join_pos f hy
    exact ⟨u, fun i => hsub u i (hu i)⟩

/-- Theorem 4.1 of arXiv:2309.14539 (Bajmóczy–Bárány): a continuous map from a simplex
to a space of one lower dimension has a Radon partition. -/
theorem theorem_4_1 {d : ℕ} (f : C(SimplexPoint (d + 1), Fin d → ℝ)) :
    HasRadonPartition f := by
  let b : C(Sphere d, SimplexPoint (d + 1)) :=
    ⟨fun x => ⟨boundaryCoords x, boundaryCoords_simplex x⟩,
      (continuous_boundaryCoords d).subtype_mk _⟩
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq le_rfl (f.continuous.comp b.continuous)
  exact hasRadonPartition_of_disjoint f (b x) (b (-x)) (boundarySphereMap_disjoint d x) hx

end ColorfulBU
