module

public import TopComb.GraphDistortion.Wrap

/-!
# Finite core edge coordinates

The core has one closed parameter interval per edge. On the core, the i-th coordinate
reads off the parameter on the open edge i and is zero elsewhere. On hanging trees
it can be extended by projection to their attachment points. Shortcuts between edge
endpoints do not violate the metric inequality because the ends of each coordinate
are identified. No restrictions are placed on the lengths of the attached edges.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

/-- Edge coordinates for a core in a metric space. The endpoints may coincide. -/
structure Core (X E : Type*) [MetricSpace X] where
  /-- The circular parameter associated to each core edge. -/
  w : E → Winding X
  /-- The closed arclength parametrizations of the core edges. -/
  run : E → ℝ → X
  edge : ∀ i, ∀ s ∈ Icc 0 (w i).len, ∀ t ∈ Icc 0 (w i).len, dist (run i s) (run i t) ≤ dist s t
  own : ∀ i, ∀ s ∈ Icc 0 (w i).len, (w i).atPt (run i s) = if s = (w i).len then 0 else s
  other : ∀ i j, j ≠ i → ∀ s ∈ Icc 0 (w i).len, (w j).atPt (run i s) = 0

variable {X E : Type*} [MetricSpace X] {U : Set X} {A : Charge X} {r L : ℝ}

namespace Core

variable (G : Core X E)

/-- The geometric core. -/
def base : Set X := ⋃ i, G.run i '' Icc 0 (G.w i).len

/-- A connected finite graph represented by a core with pendant trees. -/
def Spans : Prop := Grown G.base univ

/-- The minimum core edge length, infinite if there are no edges. -/
noncomputable def shortest : ℝ≥0∞ := ⨅ i, ENNReal.ofReal (G.w i).len

/-- Interior non-cut points away from attachments. -/
def regular : Set X :=
  {x | x ∈ noncut X ∧ ∃ i t, t ∈ Ioo 0 (G.w i).len ∧ x = G.run i t ∧
    ∀ y, (G.w i).atPt y = t → y = x}

/-- Leaf vertices. A non-cut point on a cycle lies in the closure of the regular
points, while a leaf has an entire adjacent interval of cut points. -/
def leaves : Set X := noncut X \ closure G.regular

theorem read {i : E} {s : ℝ} (hs : s ∈ Ioo 0 (G.w i).len) :
    (G.w i).atPt (G.run i s) = s := by
  rw [G.own i s ⟨hs.1.le,hs.2.le⟩,ite_eq_right hs.2.ne]

variable [Fintype E]

/-- Mod-two combination of the edge charges. -/
noncomputable def form (v : E → ZMod 2) : Charge X :=
  fun x y => ∑ i, v i * (G.w i).wrap x y

theorem form_cocycle (v : E → ZMod 2) (hr : ∀ i, r ≤ (G.w i).len/3) :
    Cocycle U r (G.form v) := by
  intro x hx y hy z hz a b c
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add,(G.w i).cocycle (hr i) x hx y hy z hz a b c]

theorem unit (i : E) : ∃ v, G.form v = (G.w i).wrap := by
  classical
  exact ⟨fun j => if j = i then 1 else 0,by ext x y; simp [form]⟩

theorem on_edge (v : E → ZMod 2) {i : E} {s t : ℝ}
    (hs : s ∈ Icc 0 (G.w i).len) (ht : t ∈ Icc 0 (G.w i).len)
    (hd : dist s t < (G.w i).len/2) :
    G.form v (G.run i s) (G.run i t) =
      (if s = (G.w i).len then v i else 0) - (if t = (G.w i).len then v i else 0) := by
  classical
  unfold form
  rw [Finset.sum_eq_single i]
  · rw [Winding.wrap,G.own i s hs,G.own i t ht]
    rw [Real.dist_eq,abs_lt] at hd
    have hp := (G.w i).pos
    by_cases he : s = (G.w i).len
    · subst s
      by_cases hf : t = (G.w i).len
      · simp [hf,not_lt.mpr (by positivity : (0:ℝ) ≤ (G.w i).len/2)]
      · simp [hf,abs_of_nonneg ht.1,show (G.w i).len/2 < t by linarith]
    · by_cases hf : t = (G.w i).len
      · subst t
        simp [he,abs_of_nonneg hs.1,show (G.w i).len/2 < s by linarith,ZMod.neg_eq_self_mod_two]
      · simp [he,hf,not_lt.mpr (abs_lt.mpr hd).le]
  · intro j _ hj
    have h := (G.w j).pos
    simp [Winding.wrap,G.other i j hj s hs,G.other i j hj t ht,
      not_lt.mpr (by positivity : (0:ℝ) ≤ (G.w j).len/2)]
  · simp

/-- Every local charge on an arbitrary subspace comes from the finite family
of edge charges, up to a local coboundary. -/
theorem represent (hg : G.Spans) (hr : 0 < r) (ha : Cocycle U r A)
    (hw : ∀ i, r ≤ (G.w i).len/3) :
    ∃ v, ExactOn U (A - G.form v) := by
  classical
  choose b hb hh using fun i => primitive ha hr (G.run i) (G.edge i)
  let v := fun i => b i (G.w i).len
  let d := fun x => ∑ i, b i ((G.w i).atPt x)
  have eq (i) (s) (hs : s ∈ Icc 0 (G.w i).len) :
      d (G.run i s) = b i s - (if s = (G.w i).len then v i else 0) := by
    unfold d
    rw [Finset.sum_eq_single i]
    · rw [G.own i s hs]
      split
      · subst s; simp [hb,v]
      · simp
    · intro j _ hj; rw [G.other i j hj s hs,hb]
    · simp
  suffices h : ExactOn (G.base ∩ U) (A - G.form v) by
    refine ⟨v,?_⟩
    simpa using Grown.extend hg (ha.sub (G.form_cocycle v hw)) hr h
  refine ⟨d,fun x hx => ?_⟩
  let P := fun y => y ∈ U → (A - G.form v) x y = d x - d y
  have he : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ G.run i '' Icc 0 (G.w i).len → P y := by
    refine eventually_all.mpr fun i =>
      along_edge (edge_continuous (G.edge i)) fun s hs hse => ?_
    refine Metric.eventually_nhds_iff.mpr ⟨r/4,by positivity,fun t ht ht' hu => ?_⟩
    rw [dist_comm] at ht
    rw [← hse,Pi.sub_apply,Pi.sub_apply,G.on_edge v hs ht' (by linarith [hw i]),
      hh i s hs (by rw [hse]; exact hx.2) t ht' hu ht.le,eq i s hs,eq i t ht']
    abel
  filter_upwards [he] with y hy hy'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy'.1
  exact hy i hi hy'.2

end Core

end TopComb.GraphDistortion
