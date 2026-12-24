module

public import TopComb.CechBorel.CayleyPlane.DiskProducts
public import TopComb.CechBorel.FixedPointExercises.CollapsedProducts
public import TopComb.KTheory.HopfInvariant.HopfSpace

/-!
# The characteristic map of the mapping cone of the Hopf construction

Let `B : V × V → V` be a map as in the Hopf construction and `X` the mapping cone of its Hopf
construction (`TopComb.KTheory.HopfSpace`), with the points `[a : b : r]`, `r ≥ 0`, and the sphere
`S = S(V ⊕ ℝ) ⊆ X` (`TopComb.KTheory.HopfSpace.base`). Let `D` be the unit disk of `V`.

* `TopComb.KTheory.HopfSpace.diskChart`: the map `D × D → X`,
  `(a, b) ↦ [a : b : 1 - max(|a|, |b|)]`. It takes exactly the points of `D × ∂D ∪ ∂D × D` to `S`
  (`TopComb.KTheory.HopfSpace.diskChart_mem_base_iff`), and is a bijection of the complements of
  these subspaces.
* `TopComb.KTheory.HopfSpace.halfSphere`: the hemispheres of `S`. The subspace `D × ∂D` is mapped to
  one of them and `∂D × D` to the other one (`TopComb.KTheory.HopfSpace.diskChart_upper`,
  `TopComb.KTheory.HopfSpace.diskChart_lower`).
* `TopComb.KTheory.BiradialMap.diskLeft`, `TopComb.KTheory.BiradialMap.diskRight`: the maps
  `b ↦ B(s, b)` and `a ↦ B(a, s)` of `D` for a unit vector `s`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Metric Module TopComb.Cech
open scoped OnePoint

namespace TopComb.KTheory

section Chart

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : BiradialMap V)

/-- The map `b ↦ B(s, b)` of the unit disk of `V`, for a unit vector `s`. -/
def BiradialMap.diskLeft {s : V} (hs : ‖s‖ = 1) (b : UnitDisk V) : UnitDisk V :=
  ⟨B.toFun (s, b), mem_closedBall_zero_iff.2 (by
    rw [B.norm_map', hs, one_mul]
    exact norm_le_one_of_unitDisk b)⟩

/-- The map `a ↦ B(a, s)` of the unit disk of `V`, for a unit vector `s`. -/
def BiradialMap.diskRight {s : V} (hs : ‖s‖ = 1) (a : UnitDisk V) : UnitDisk V :=
  ⟨B.toFun (a, s), mem_closedBall_zero_iff.2 (by
    rw [B.norm_map', hs, mul_one]
    exact norm_le_one_of_unitDisk a)⟩

variable {s : V} (hs : ‖s‖ = 1)

theorem BiradialMap.continuous_diskLeft : Continuous (B.diskLeft hs) :=
  (B.continuous_toFun.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

theorem BiradialMap.continuous_diskRight : Continuous (B.diskRight hs) :=
  (B.continuous_toFun.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

theorem BiradialMap.diskLeft_boundary :
    unitDiskBoundary V ⊆ B.diskLeft hs ⁻¹' unitDiskBoundary V := fun b hb => by
  change ‖(b : V)‖ = 1 at hb
  change ‖B.toFun (s, b)‖ = 1
  rw [B.norm_map', hs, hb, one_mul]

theorem BiradialMap.diskRight_boundary :
    unitDiskBoundary V ⊆ B.diskRight hs ⁻¹' unitDiskBoundary V := fun b hb => by
  change ‖(b : V)‖ = 1 at hb
  change ‖B.toFun (b, s)‖ = 1
  rw [B.norm_map', hs, hb, one_mul]

namespace HopfSpace

/-- The sphere `S(V ⊕ ℝ) ⊆ X` of the points over infinity. -/
def base : Set (HopfSpace B) := {x | x.1.1 = ∞}

/-- The hemisphere `{(v, t) ∈ S(V ⊕ ℝ) | ε t ≥ 0}` of `X`, for a sign `ε`. -/
def halfSphere (ε : ℝ) : Set (HopfSpace B) := {x | x.1.1 = ∞ ∧ 0 ≤ ε * x.1.2.snd}

variable {B} in
theorem norm_sq_of_mem_base {x : HopfSpace B} (hx : x ∈ base B) :
    ‖x.1.2.fst‖ ^ 2 + x.1.2.snd ^ 2 = 1 := by
  obtain ⟨p, ⟨a, b, h⟩ | h⟩ := x
  · refine absurd ((congrArg Prod.fst h).symm.trans hx) ?_
    rw [homPoint_one]
    exact OnePoint.coe_ne_infty _
  · have h2 : ‖p.2‖ ^ 2 = 1 := by rw [h.2, one_pow]
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at h2
    exact h2

theorem halfSphere_union : halfSphere B 1 ∪ halfSphere B (-1) = base B := by
  ext x
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total 0 x.1.2.snd with h' | h'
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩

theorem halfSphere_subset (ε : ℝ) : halfSphere B ε ⊆ base B := fun _ h => h.1

omit [NormedSpace ℝ V] in
theorem diskChart_pos (p : UnitDisk V × UnitDisk V) :
    0 < ‖(p.1 : V)‖ ^ 2 + ‖(p.2 : V)‖ ^ 2 + (1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖) ^ 2 := by
  rcases eq_or_ne (max ‖(p.1 : V)‖ ‖(p.2 : V)‖) 1 with h | h
  · have h1 : ‖(p.1 : V)‖ = 1 ∨ ‖(p.2 : V)‖ = 1 := by
      rcases max_choice ‖(p.1 : V)‖ ‖(p.2 : V)‖ with h' | h'
      exacts [Or.inl (h'.symm.trans h), Or.inr (h'.symm.trans h)]
    rcases h1 with h1 | h1 <;> rw [h1] <;> positivity
  · have := sub_ne_zero.2 h.symm
    positivity

omit [NormedSpace ℝ V] in
theorem diskChart_nonneg (p : UnitDisk V × UnitDisk V) :
    0 ≤ 1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖ :=
  sub_nonneg.2 (max_le (norm_le_one_of_unitDisk p.1) (norm_le_one_of_unitDisk p.2))

/-- **The characteristic map of the cell**: `D × D → X`, `(a, b) ↦ [a : b : 1 - max(|a|, |b|)]`. -/
def diskChart (p : UnitDisk V × UnitDisk V) : HopfSpace B :=
  point B p.1 p.2 (1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖) (diskChart_pos p) (diskChart_nonneg p)

theorem homPoint_eq_infty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E}
    {r : ℝ} : homPoint c r = ∞ ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ homPoint_zero c⟩
  by_contra hr
  rw [homPoint_of_ne c hr] at h
  exact OnePoint.coe_ne_infty _ h

theorem diskChart_mem_base_iff (p : UnitDisk V × UnitDisk V) : diskChart B p ∈ base B ↔
    p ∈ (Prod.snd ⁻¹' unitDiskBoundary V ∪ Prod.fst ⁻¹' unitDiskBoundary V :
      Set (UnitDisk V × UnitDisk V)) := by
  change homPoint _ _ = ∞ ↔ ‖(p.2 : V)‖ = 1 ∨ ‖(p.1 : V)‖ = 1
  have h1 := norm_le_one_of_unitDisk p.1
  have h2 := norm_le_one_of_unitDisk p.2
  rw [homPoint_eq_infty_iff, sub_eq_zero]
  constructor
  · intro h
    rcases max_choice ‖(p.1 : V)‖ ‖(p.2 : V)‖ with h' | h'
    exacts [Or.inr (h'.symm.trans h.symm), Or.inl (h'.symm.trans h.symm)]
  · rintro (h | h)
    · rw [h, max_eq_right h1]
    · rw [h, max_eq_left h2]

theorem snd_diskChart (p : UnitDisk V × UnitDisk V) : (diskChart B p).1.2.snd =
    (‖(p.1 : V)‖ ^ 2 + ‖(p.2 : V)‖ ^ 2 + (1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖) ^ 2)⁻¹ *
      (‖(p.2 : V)‖ ^ 2 - ‖(p.1 : V)‖ ^ 2) := rfl

/-- The chart takes `D × ∂D` to the upper hemisphere. -/
theorem diskChart_upper : (Prod.snd ⁻¹' unitDiskBoundary V : Set (UnitDisk V × UnitDisk V)) ⊆
    diskChart B ⁻¹' halfSphere B 1 := fun p hp => by
  refine ⟨(diskChart_mem_base_iff B p).2 (Or.inl hp), ?_⟩
  change ‖(p.2 : V)‖ = 1 at hp
  have h1 := norm_le_one_of_unitDisk p.1
  have h2 := norm_nonneg (p.1 : V)
  rw [one_mul, snd_diskChart, hp]
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (by nlinarith)

/-- The chart takes `∂D × D` to the lower hemisphere. -/
theorem diskChart_lower : (Prod.fst ⁻¹' unitDiskBoundary V : Set (UnitDisk V × UnitDisk V)) ⊆
    diskChart B ⁻¹' halfSphere B (-1) := fun p hp => by
  refine ⟨(diskChart_mem_base_iff B p).2 (Or.inr hp), ?_⟩
  change ‖(p.1 : V)‖ = 1 at hp
  have h1 := norm_le_one_of_unitDisk p.2
  have h2 := norm_nonneg (p.2 : V)
  rw [snd_diskChart, hp, neg_one_mul, ← mul_neg]
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (by nlinarith)

variable [FiniteDimensional ℝ V]

theorem continuous_diskChart : Continuous (diskChart B) :=
  continuous_point B (by fun_prop) (by fun_prop) (by fun_prop) _ _

theorem isClosed_base : IsClosed (base B) := by
  have : ProperSpace (Double V) := FiniteDimensional.proper ℝ _
  exact isClosed_singleton.preimage continuous_fst'

theorem isClosed_halfSphere (ε : ℝ) : IsClosed (halfSphere B ε) := by
  have h := continuous_snd' (B := B)
  have h1 : Continuous fun x : HopfSpace B => ε * x.1.2.snd := by fun_prop
  exact (isClosed_base B).inter (isClosed_le continuous_const h1)

omit [FiniteDimensional ℝ V] in
theorem proj_diskChart (p : UnitDisk V × UnitDisk V) : proj B (diskChart B p) =
    homPoint (pair (p.1 : V) (p.2 : V)) (1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖) := rfl

omit [FiniteDimensional ℝ V] in
theorem surjective_proj_diskChart [Nontrivial V] :
    Function.Surjective fun p => proj B (diskChart B p) := fun z => by
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨s, hs⟩ := exists_norm_eq V zero_le_one
    exact ⟨(⟨s, mem_closedBall_zero_iff.2 hs.le⟩, ⟨s, mem_closedBall_zero_iff.2 hs.le⟩),
      (diskChart_mem_base_iff B _).2 (Or.inl hs)⟩
  | coe c =>
    let m := max ‖c.fst‖ ‖c.snd‖
    have hm : 0 ≤ m := le_max_of_le_left (norm_nonneg _)
    let t := (1 + m)⁻¹
    have ht : 0 < t := by positivity
    have h1 : t * m = 1 - t := by
      have : t * (1 + m) = 1 := inv_mul_cancel₀ (by positivity)
      linarith
    have hn : ∀ v : V, ‖t • v‖ = t * ‖v‖ := fun v => by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hv : ∀ v : V, ‖v‖ ≤ m → t • v ∈ closedBall (0 : V) 1 := fun v h => by
      rw [mem_closedBall_zero_iff, hn]
      nlinarith
    refine ⟨(⟨t • c.fst, hv _ (le_max_left _ _)⟩, ⟨t • c.snd, hv _ (le_max_right _ _)⟩), ?_⟩
    change homPoint (pair (t • c.fst) (t • c.snd)) (1 - max ‖t • c.fst‖ ‖t • c.snd‖) = _
    rw [hn, hn, ← mul_max_of_nonneg _ _ ht.le, h1, sub_sub_cancel]
    have h2 := homPoint_smul c 1 ht.ne'
    rwa [mul_one, homPoint_one] at h2

omit [FiniteDimensional ℝ V] in
theorem injOn_proj_diskChart : InjOn (fun p => proj B (diskChart B p))
    (Prod.snd ⁻¹' unitDiskBoundary V ∪ Prod.fst ⁻¹' unitDiskBoundary V :
      Set (UnitDisk V × UnitDisk V))ᶜ := by
  intro p hp q hq h
  have key : ∀ p : UnitDisk V × UnitDisk V, p ∉ (Prod.snd ⁻¹' unitDiskBoundary V ∪
      Prod.fst ⁻¹' unitDiskBoundary V : Set (UnitDisk V × UnitDisk V)) →
      0 < 1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖ := fun p hp =>
    (diskChart_nonneg p).lt_of_ne fun h => hp ((diskChart_mem_base_iff B p).1
      (homPoint_eq_infty_iff.2 h.symm))
  have h1 := key p hp
  have h2 := key q hq
  change homPoint _ _ = homPoint _ _ at h
  rw [homPoint_of_ne _ h1.ne', homPoint_of_ne _ h2.ne'] at h
  obtain ⟨h3, h4⟩ := Prod.mk.inj (WithLp.toLp_injective 2 (OnePoint.coe_injective h))
  change (1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖)⁻¹ • (p.1 : V) =
    (1 - max ‖(q.1 : V)‖ ‖(q.2 : V)‖)⁻¹ • (q.1 : V) at h3
  change (1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖)⁻¹ • (p.2 : V) =
    (1 - max ‖(q.1 : V)‖ ‖(q.2 : V)‖)⁻¹ • (q.2 : V) at h4
  have h5 := congrArg norm h3
  have h6 := congrArg norm h4
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le),
    Real.norm_of_nonneg (inv_nonneg.2 h2.le)] at h5 h6
  have h7 : (1 - max ‖(p.1 : V)‖ ‖(p.2 : V)‖)⁻¹ * max ‖(p.1 : V)‖ ‖(p.2 : V)‖ =
      (1 - max ‖(q.1 : V)‖ ‖(q.2 : V)‖)⁻¹ * max ‖(q.1 : V)‖ ‖(q.2 : V)‖ := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 h1.le), mul_max_of_nonneg _ _ (inv_nonneg.2 h2.le),
      h5, h6]
  generalize max ‖(p.1 : V)‖ ‖(p.2 : V)‖ = m at *
  generalize max ‖(q.1 : V)‖ ‖(q.2 : V)‖ = m' at *
  have h8 : m = m' := by
    field_simp at h7
    linarith
  subst h8
  have h9 := (inv_pos.2 h1).ne'
  exact Prod.ext (Subtype.ext (smul_right_injective V h9 h3))
    (Subtype.ext (smul_right_injective V h9 h4))

end HopfSpace

end Chart

end TopComb.KTheory
