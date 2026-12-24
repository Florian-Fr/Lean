module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Algebra.Monoid

/-!
# An open subset of euclidean space of the homotopy type of a finite simplicial complex

Let `K` be a simplicial complex on a finite set `ι` of vertices. The set `TopComb.openModel K` of
the points `x ∈ ℝ^ι` whose largest coordinates belong to the vertices of a face of `K` is open in
`ℝ^ι`, and the polyhedron of `K`, in barycentric coordinates, is a subset of it. This inclusion is a
homotopy equivalence (`TopComb.nonempty_homotopyEquiv_openModel`). The homotopy inverse is given
by an explicit formula: let `ψ(x)` be the largest of the numbers `min_{v ∈ s} x_v`, `s` a nonempty
set of vertices which is not a face. The vertices `v` with `x_v > ψ(x)` form a face, and `x` is
carried to the point with barycentric coordinates proportional to `max (x_v - ψ(x)) 0`.

All statements are given for the subsets of those `x` for which `x_v = x_w` whenever `R v w`, for a
relation `R` on `ι`. For a group which acts on `ι` and preserves `K` this describes the fixed
points.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval ContinuousMap

namespace TopComb

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The set of the places at which the function `x` takes its largest value. -/
def argmaxSet (x : ι → ℝ) : Finset ι := {v | ∀ w, x w ≤ x v}

theorem mem_argmaxSet {x : ι → ℝ} {v : ι} : v ∈ argmaxSet x ↔ ∀ w, x w ≤ x v := by
  simp [argmaxSet]

theorem argmaxSet_nonempty [Nonempty ι] (x : ι → ℝ) : (argmaxSet x).Nonempty := by
  obtain ⟨v, hv⟩ := Finite.exists_max x
  exact ⟨v, mem_argmaxSet.2 hv⟩

/-- Composition with a function which is strictly smaller below the maximum does not change the
places of the maximum. -/
theorem argmaxSet_comp {x : ι → ℝ} {φ : ℝ → ℝ} (h : ∀ v ∈ argmaxSet x, ∀ a < x v, φ a < φ (x v)) :
    argmaxSet (φ ∘ x) = argmaxSet x := by
  ext w
  have : Nonempty ι := ⟨w⟩
  obtain ⟨v, hv⟩ := argmaxSet_nonempty x
  have hv' := mem_argmaxSet.1 hv
  constructor
  · intro hw
    rw [mem_argmaxSet] at hw ⊢
    have h1 : x w = x v := by
      by_contra hne
      exact absurd (hw v) (not_le.2 (h v hv _ (lt_of_le_of_ne (hv' w) hne)))
    rwa [h1]
  · intro hw
    refine mem_argmaxSet.2 fun u => ?_
    rcases (mem_argmaxSet.1 hw u).eq_or_lt with h1 | h1
    · exact (congrArg φ h1).le
    · exact (h w hw _ h1).le

open Classical in
/-- The set of the places at which `x` is larger than `a`. -/
def superlevel (x : ι → ℝ) (a : ℝ) : Finset ι := {v | a < x v}

theorem mem_superlevel {x : ι → ℝ} {a : ℝ} {v : ι} : v ∈ superlevel x a ↔ a < x v := by
  simp [superlevel]

variable (K : PreAbstractSimplicialComplex ι) (R : ι → ι → Prop)

/-- **The open model of a simplicial complex**: the points `x ∈ ℝ^ι` whose largest coordinates
belong to a face of `K`, with `x_v = x_w` whenever `R v w`. -/
def openModelRel : Set (ι → ℝ) := {x | argmaxSet x ∈ K ∧ ∀ v w, R v w → x v = x w}

/-- **The polyhedron of a simplicial complex in barycentric coordinates**: the points `x ∈ ℝ^ι` with
`x_v ≥ 0` and `∑ x_v = 1` for which the `v` with `x_v > 0` form a face of `K`, with `x_v = x_w`
whenever `R v w`. -/
def polyhedronRel : Set (ι → ℝ) :=
  {x | ((∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ superlevel x 0 ∈ K) ∧ ∀ v w, R v w → x v = x w}

/-- The open model `{x ∈ ℝ^ι | the largest coordinates of x belong to a face of K}`. -/
def openModel : Set (ι → ℝ) := {x | argmaxSet x ∈ K}

theorem isOpen_openModel : IsOpen (openModel K) := by
  refine isOpen_iff_mem_nhds.2 fun x (hx : argmaxSet x ∈ K) => ?_
  have hx0 := (K.isRelLowerSet_faces hx).1
  obtain ⟨v, hv⟩ := hx0
  have h1 : ∀ᶠ y in 𝓝 x, ∀ w, x w < x v → y w < y v := by
    refine Filter.eventually_all.2 fun w => ?_
    by_cases hw : x w < x v
    · filter_upwards [(continuous_apply w).continuousAt.eventually_lt
        (continuous_apply v).continuousAt hw] with y hy _ using hy
    · exact .of_forall fun y h => (hw h).elim
  filter_upwards [h1] with y hy
  have : Nonempty ι := ⟨v⟩
  refine (K.isRelLowerSet_faces hx).2 (fun w hw => ?_) (argmaxSet_nonempty y)
  rw [mem_argmaxSet] at hw hv ⊢
  have h2 : x v ≤ x w := not_lt.1 fun h => absurd (hw v) (not_le.2 (hy w h))
  exact fun u => (hv u).trans h2

variable {K R}

section Threshold

variable [Nonempty ι]

variable (K) in
open Classical in
/-- The numbers whose maximum is the threshold: `min_{v ∈ s} x_v` for a nonempty set `s` which is
not a face, and `min_v x_v - 1` otherwise. -/
def thresholdTerm (s : Finset ι) (x : ι → ℝ) : ℝ :=
  if h : s.Nonempty ∧ s ∉ K then s.inf' h.1 x else Finset.univ.inf' Finset.univ_nonempty x - 1

variable (K) in
/-- The threshold `ψ(x)`. -/
def threshold (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : Finset ι => thresholdTerm K s x

theorem continuous_threshold : Continuous (threshold K) := by
  refine Continuous.finset_sup'_apply _ fun s _ => ?_
  by_cases h : s.Nonempty ∧ s ∉ K
  · rw [show thresholdTerm K s = fun x => s.inf' h.1 x from funext fun x => dite_eq_left h]
    exact Continuous.finset_inf'_apply _ fun v _ => continuous_apply v
  · rw [show thresholdTerm K s = fun x => Finset.univ.inf' Finset.univ_nonempty x - 1 from
      funext fun x => dite_eq_right h]
    exact (Continuous.finset_inf'_apply _ fun v _ => continuous_apply v).sub continuous_const

/-- The threshold is smaller than the largest coordinate. -/
theorem threshold_lt {x : ι → ℝ} (hx : argmaxSet x ∈ K) {v : ι} (hv : v ∈ argmaxSet x) :
    threshold K x < x v := by
  refine (Finset.sup'_lt_iff _).2 fun s _ => ?_
  by_cases h : s.Nonempty ∧ s ∉ K
  · rw [thresholdTerm, dite_eq_left h, Finset.inf'_lt_iff]
    by_contra! hs
    refine h.2 ((K.isRelLowerSet_faces hx).2 (fun w hw => mem_argmaxSet.2 fun u => ?_) h.1)
    exact (mem_argmaxSet.1 hv u).trans (hs w hw)
  · rw [thresholdTerm, dite_eq_right h]
    have := Finset.inf'_le x (Finset.mem_univ v)
    linarith

/-- The places at which `x` is larger than the threshold form a face. -/
theorem superlevel_threshold_mem {x : ι → ℝ} (hx : argmaxSet x ∈ K) :
    superlevel x (threshold K x) ∈ K := by
  obtain ⟨v, hv⟩ := argmaxSet_nonempty x
  have hne : (superlevel x (threshold K x)).Nonempty := ⟨v, mem_superlevel.2 (threshold_lt hx hv)⟩
  by_contra h
  have h1 : threshold K x < thresholdTerm K (superlevel x (threshold K x)) x := by
    rw [thresholdTerm, dite_eq_left ⟨hne, h⟩, Finset.lt_inf'_iff]
    exact fun w hw => mem_superlevel.1 hw
  exact absurd h1 (not_lt.2 (Finset.le_sup' (fun s => thresholdTerm K s x) (Finset.mem_univ _)))

variable (K) in
/-- The sum of the numbers `max (x_v - ψ(x)) 0`. -/
def excess (x : ι → ℝ) : ℝ := ∑ v, max (x v - threshold K x) 0

theorem excess_pos {x : ι → ℝ} (hx : argmaxSet x ∈ K) : 0 < excess K x := by
  obtain ⟨v, hv⟩ := argmaxSet_nonempty x
  exact Finset.sum_pos' (fun _ _ => le_max_right _ _)
    ⟨v, Finset.mem_univ v, lt_max_of_lt_left (sub_pos.2 (threshold_lt hx hv))⟩

variable (K) in
/-- The function which gives the coordinates of the retraction. -/
def retractCoord (x : ι → ℝ) (a : ℝ) : ℝ := max (a - threshold K x) 0 / excess K x

theorem retractCoord_nonneg {x : ι → ℝ} (hx : argmaxSet x ∈ K) (a : ℝ) :
    0 ≤ retractCoord K x a := div_nonneg (le_max_right _ _) (excess_pos hx).le

theorem retractCoord_pos_iff {x : ι → ℝ} (hx : argmaxSet x ∈ K) {a : ℝ} :
    0 < retractCoord K x a ↔ threshold K x < a := by
  rw [retractCoord, div_pos_iff_of_pos_right (excess_pos hx), lt_max_iff, sub_pos,
    or_iff_left (lt_irrefl _)]

theorem sum_retractCoord {x : ι → ℝ} (hx : argmaxSet x ∈ K) :
    ∑ v, retractCoord K x (x v) = 1 := by
  simp only [retractCoord, ← Finset.sum_div]
  exact div_self (excess_pos hx).ne'

theorem retractCoord_lt {x : ι → ℝ} (hx : argmaxSet x ∈ K) {v : ι} (hv : v ∈ argmaxSet x) {a : ℝ}
    (ha : a < x v) : retractCoord K x a < retractCoord K x (x v) := by
  refine div_lt_div_of_pos_right ?_ (excess_pos hx)
  have h := sub_pos.2 (threshold_lt hx hv)
  rw [max_eq_left h.le]
  exact max_lt (by linarith) h

theorem continuousOn_retractCoord :
    Continuous fun x : openModelRel K R => fun v => retractCoord K x (x.1 v) := by
  have h1 := continuous_threshold (K := K)
  have h2 : Continuous (excess K) :=
    continuous_finsetSum _ fun v _ => ((continuous_apply v).sub h1).max continuous_const
  refine continuous_pi fun v => Continuous.div ?_ (h2.comp continuous_subtype_val) fun x =>
    (excess_pos x.2.1).ne'
  exact (((continuous_apply v).comp continuous_subtype_val).sub
    (h1.comp continuous_subtype_val)).max continuous_const

theorem polyhedronRel_subset : polyhedronRel K R ⊆ openModelRel K R := by
  rintro x ⟨⟨h0, h1, hK⟩, hR⟩
  refine ⟨(K.isRelLowerSet_faces hK).2 (fun v hv => mem_superlevel.2 ?_) (argmaxSet_nonempty x), hR⟩
  by_contra hv0
  have h2 : ∑ v, x v ≤ 0 := Finset.sum_nonpos fun w _ =>
    (mem_argmaxSet.1 hv w).trans (not_lt.1 hv0)
  linarith

theorem retract_mem {x : ι → ℝ} (hx : x ∈ openModelRel K R) :
    (fun v => retractCoord K x (x v)) ∈ polyhedronRel K R := by
  refine ⟨⟨fun v => retractCoord_nonneg hx.1 _, sum_retractCoord hx.1, ?_⟩, fun v w h => ?_⟩
  · convert superlevel_threshold_mem hx.1 using 1
    ext v
    simp only [mem_superlevel, retractCoord_pos_iff hx.1]
  · simp only [hx.2 v w h]

theorem line_mem_openModelRel {x : ι → ℝ} (hx : x ∈ openModelRel K R) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (fun v => (1 - t) * retractCoord K x (x v) + t * x v) ∈ openModelRel K R := by
  refine ⟨?_, fun v w h => by simp only [hx.2 v w h]⟩
  have h2 := argmaxSet_comp (x := x) (φ := fun a => (1 - t) * retractCoord K x a + t * a)
    fun v hv a ha => ?_
  · rw [show (fun v => (1 - t) * retractCoord K x (x v) + t * x v) =
      (fun a => (1 - t) * retractCoord K x a + t * a) ∘ x from rfl, h2]
    exact hx.1
  · have h3 := retractCoord_lt hx.1 hv ha
    rcases h0.eq_or_lt with rfl | h0
    · simpa using h3
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h3.le (by linarith))
        (mul_lt_mul_of_pos_left ha h0)

theorem line_mem_polyhedronRel {x : ι → ℝ} (hx : x ∈ polyhedronRel K R) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (fun v => (1 - t) * retractCoord K x (x v) + t * x v) ∈ polyhedronRel K R := by
  have hx' := polyhedronRel_subset hx
  have h2 : 0 ≤ 1 - t := by linarith
  have hr := retractCoord_nonneg hx'.1
  have hsum : ∑ v, ((1 - t) * retractCoord K x (x v) + t * x v) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_retractCoord hx'.1,
      hx.1.2.1]
    ring
  refine ⟨⟨fun v => add_nonneg (mul_nonneg h2 (hr _)) (mul_nonneg h0 (hx.1.1 v)), hsum, ?_⟩,
    fun v w h => by simp only [hx.2 v w h]⟩
  have hsub (v : ι) (hv : v ∈ superlevel
      (fun v => (1 - t) * retractCoord K x (x v) + t * x v) 0) : threshold K x < x v ∨ 0 < x v := by
    rw [mem_superlevel] at hv
    by_contra! h
    have h3 : retractCoord K x (x v) ≤ 0 :=
      not_lt.1 fun h' => absurd ((retractCoord_pos_iff hx'.1).1 h') (not_lt.2 h.1)
    have := mul_nonpos_of_nonneg_of_nonpos h2 h3
    have := mul_nonpos_of_nonneg_of_nonpos h0 h.2
    linarith
  have hne : (superlevel (fun v => (1 - t) * retractCoord K x (x v) + t * x v) 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h3 := Finset.sum_nonpos (s := Finset.univ) fun v _ => not_lt.1 fun hv =>
      Finset.notMem_empty v (h ▸ mem_superlevel.2 hv)
    linarith
  by_cases h : threshold K x < 0
  · refine (K.isRelLowerSet_faces (superlevel_threshold_mem hx'.1)).2 (fun v hv => ?_) hne
    exact mem_superlevel.2 ((hsub v hv).elim id h.trans)
  · refine (K.isRelLowerSet_faces hx.1.2.2).2 (fun v hv => ?_) hne
    exact mem_superlevel.2 ((hsub v hv).elim (not_lt.1 h).trans_lt id)

/-- The homotopy equivalence between the open model and the polyhedron, for a nonempty set of
vertices. -/
def openModelRelEquiv : openModelRel K R ≃ₕ polyhedronRel K R where
  toFun := ⟨fun x => ⟨_, retract_mem x.2⟩, continuousOn_retractCoord.subtype_mk _⟩
  invFun := ⟨fun x => ⟨x, polyhedronRel_subset x.2⟩, by fun_prop⟩
  left_inv := by
    have h := continuousOn_retractCoord (K := K) (R := R)
    have hc : Continuous fun q : I × openModelRel K R => fun v =>
        (1 - (q.1 : ℝ)) * retractCoord K q.2 (q.2.1 v) + q.1 * q.2.1 v :=
      continuous_pi fun v => ((continuous_const.sub (by fun_prop)).mul
        ((continuous_apply v).comp (h.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply v).comp
            (continuous_subtype_val.comp continuous_snd)))
    exact ⟨⟨⟨fun q => ⟨_, line_mem_openModelRel q.2.2 q.1.2.1 q.1.2.2⟩, hc.subtype_mk _⟩,
      fun x => Subtype.ext (funext fun v => by simp), fun x => Subtype.ext (funext fun v => by
        simp)⟩⟩
  right_inv := by
    have h : Continuous fun x : polyhedronRel K R => fun v => retractCoord K x (x.1 v) :=
      (continuousOn_retractCoord (K := K) (R := R)).comp
        (continuous_subtype_val.subtype_mk fun x => polyhedronRel_subset x.2)
    have hc : Continuous fun q : I × polyhedronRel K R => fun v =>
        (1 - (q.1 : ℝ)) * retractCoord K q.2 (q.2.1 v) + q.1 * q.2.1 v :=
      continuous_pi fun v => ((continuous_const.sub (by fun_prop)).mul
        ((continuous_apply v).comp (h.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply v).comp
            (continuous_subtype_val.comp continuous_snd)))
    exact ⟨⟨⟨fun q => ⟨_, line_mem_polyhedronRel q.2.2 q.1.2.1 q.1.2.2⟩, hc.subtype_mk _⟩,
      fun x => Subtype.ext (funext fun v => by simp), fun x => Subtype.ext (funext fun v => by
        simp)⟩⟩

end Threshold

variable (K R)

/-- **The open model is homotopy equivalent to the polyhedron**, also for the subsets of the points
with `x_v = x_w` whenever `R v w`. -/
theorem nonempty_openModelRel_homotopyEquiv :
    Nonempty (openModelRel K R ≃ₕ polyhedronRel K R) := by
  rcases isEmpty_or_nonempty ι with h | h
  · have h1 (s : Finset ι) (hs : s ∈ K) : False :=
      h.elim (K.isRelLowerSet_faces hs).1.choose
    have : IsEmpty (openModelRel K R) := ⟨fun x => h1 _ x.2.1⟩
    have : IsEmpty (polyhedronRel K R) := ⟨fun x => h1 _ x.2.1.2.2⟩
    exact ⟨(Homeomorph.empty).toHomotopyEquiv⟩
  · exact ⟨openModelRelEquiv⟩

/-- The polyhedron in barycentric coordinates is the realization. -/
def realizationHomeomorphPolyhedron (K : AbstractSimplicialComplex ι) :
    K.Realization ≃ₜ polyhedronRel K.toPreAbstractSimplicialComplex fun _ _ => False :=
  (K.realizationHomeomorphRange (Set.toFinite _)).trans (Homeomorph.setCongr (by
    ext x
    rw [AbstractSimplicialComplex.mem_range_realization_coe_iff]
    refine Iff.trans ?_ (and_iff_left fun _ _ h => h.elim).symm
    refine and_congr_right fun h0 => and_congr_right fun _ => ?_
    have h : (Finsupp.equivFunOnFinite.symm x).support = superlevel x 0 := by
      ext v
      rw [Finsupp.mem_support_iff, mem_superlevel, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact ⟨fun h => lt_of_le_of_ne (h0 v) h.symm, fun h => h.ne'⟩
    rw [h]
    rfl))

/-- **An open subset of euclidean space of the homotopy type of a given finite simplicial complex**:
the open set `openModel K` is homotopy equivalent to the realization of `K`. -/
theorem nonempty_homotopyEquiv_openModel (K : AbstractSimplicialComplex ι) :
    Nonempty (openModel K.toPreAbstractSimplicialComplex ≃ₕ K.Realization) := by
  obtain ⟨e⟩ := nonempty_openModelRel_homotopyEquiv K.toPreAbstractSimplicialComplex
    fun _ _ => False
  have h : openModel K.toPreAbstractSimplicialComplex =
      openModelRel K.toPreAbstractSimplicialComplex fun _ _ => False := by
    ext x
    exact (and_iff_left fun _ _ h => h.elim).symm
  exact ⟨((Homeomorph.setCongr h).toHomotopyEquiv.trans e).trans
    (realizationHomeomorphPolyhedron K).symm.toHomotopyEquiv⟩

end TopComb
