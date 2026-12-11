module

public import TopComb.Index.FlagComplex
public import PaperLib.Topology.MetricSpace.Correspondence

@[expose] public section

/-! # Unrestricted Vietoris–Rips complexes and induced maps -/

noncomputable section
namespace GHSpheres

open scoped ENNReal
open PreAbstractSimplicialComplex AbstractSimplicialComplex
attribute [local instance] Classical.decEq

/-- The complex of nonempty finite cliques for a reflexive relation. This model
also permits a simplex containing a vertex and its antipode. -/
def relationComplex {V : Type*} (R : V → V → Prop) (refl : ∀ v, R v v) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, R i j}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ hs hne => ⟨hne, fun i hi j hj => h.2 i (hs hi) j (hs hj)⟩⟩
  singleton_mem i := by simpa using refl i

/-- An edge-preserving vertex map acts simplicially, without any continuity
assumption on the original function. -/
def relationMap {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}
    (hr : ∀ v, R v v) (hs : ∀ w, S w w) (f : V → W) (hf : ∀ x y, R x y → S (f x) (f y)) :
    SimplicialMap (relationComplex R hr).toPreAbstractSimplicialComplex
      (relationComplex S hs).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    intro σ hσ
    refine ⟨hσ.1.image _, ?_⟩
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact hf _ _ (hσ.2 i hi j hj)

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {r s : ℝ}

/-- The weak Vietoris–Rips complex at any nonnegative radius. Its simplices
are precisely the nonempty finite subsets of diameter at most r. -/
def ripsComplex (X : Type*) [PseudoMetricSpace X] {r : ℝ} (hr : 0 ≤ r) : AbstractSimplicialComplex X :=
  relationComplex (fun x y => dist x y ≤ r) (fun x => (dist_self x).le.trans hr)

/-- The simplicial map between two Vietoris–Rips complexes obtained by a one-scale bound. -/
def ripsMap (hr : 0 ≤ r) (hs : 0 ≤ s) (f : X → Y)
    (respect : ∀ x y, dist x y ≤ r → dist (f x) (f y) ≤ s) :
    SimplicialMap (ripsComplex X hr).toPreAbstractSimplicialComplex
      (ripsComplex Y hs).toPreAbstractSimplicialComplex :=
  relationMap _ _ f respect

/-- The action on the weak realization induced by a vertex isometry. -/
def ripsAction (hr : 0 ≤ r) (τ : X → X) (hτ : Isometry τ) :
    C((ripsComplex X hr).Realization, (ripsComplex X hr).Realization) :=
  (ripsMap hr hr τ (fun x y h => (hτ.dist_eq x y).le.trans h)).realizationMap

/-- Equivariance of the induced map, on all barycentric coordinates. -/
theorem ripsMap_equivariant (hr : 0 ≤ r) (hs : 0 ≤ s) (f : X → Y)
    (respect : ∀ x y, dist x y ≤ r → dist (f x) (f y) ≤ s)
    {τ : X → X} {σ : Y → Y} (hτ : Isometry τ) (hσ : Isometry σ) (odd : ∀ x, f (τ x) = σ (f x))
    (z : (ripsComplex X hr).Realization) :
    (ripsMap hr hs f respect).realizationMap (ripsAction hr τ hτ z) =
      ripsAction hs σ hσ ((ripsMap hr hs f respect).realizationMap z) := by
  apply Subtype.ext
  simp only [ripsAction, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
  congr 1
  funext i
  exact odd i

/-- A simplicial map interchanging the ends of an edge fixes its barycentric midpoint. -/
theorem has_fixed_point_of_swapped_edge {V : Type*} (K : AbstractSimplicialComplex V)
    (m : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex) (i j : V)
    (face : {i,j} ∈ K) (hi : m i = j) (hj : m j = i) : ∃ x, m.realizationMap x = x := by
  let F : Finset V := {i,j}
  let e (v : V) := Finsupp.single v (1 : ℝ)
  let A : Set (V →₀ ℝ) := ↑(F.image e)
  have vertex {v : V} (hv : v ∈ F) : e v ∈ convexHull ℝ A :=
    subset_convexHull ℝ A (Finset.mem_image_of_mem _ hv)
  let p := (1/2 : ℝ) • e i + (1/2 : ℝ) • e j
  have hp : p ∈ convexHull ℝ A :=
    convex_convexHull ℝ A (vertex (by simp [F] : i ∈ F)) (vertex (by simp [F] : j ∈ F))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  let x := faceInclusion K ⟨F,face⟩ ⟨p,hp⟩
  have hx : x.val = p := faceInclusion_val _ _ _
  refine ⟨x, Subtype.ext ?_⟩
  rw [m.realizationMap_val x, hx]
  simp only [p, e, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hi, hj,
    add_comm]

/-- An edge from a point to its involutive isometric image gives a fixed point on the weak realization. -/
theorem ripsAction_has_fixed_point_of_edge (hr : 0 ≤ r) {τ : X → X} (hτ : Isometry τ)
    (hττ : Function.Involutive τ) (x : X) (h : dist x (τ x) ≤ r) : ∃ p, ripsAction hr τ hτ p = p := by
  apply has_fixed_point_of_swapped_edge (ripsComplex X hr) _ x (τ x) _ rfl (hττ x)
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (dist_self _).le.trans hr
  · exact h
  · exact (dist_comm _ _).le.trans h
  · exact (dist_self _).le.trans hr

/-- Lemma 3.5. A bound D on the distortion adds D to the radius of the target complex. -/
def lemma35 {D : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (f : X → Y)
    (hd : Metric.mapEDistortion f ≤ ENNReal.ofReal D) :
    SimplicialMap (ripsComplex X hr).toPreAbstractSimplicialComplex
      (ripsComplex Y (add_nonneg hr hD)).toPreAbstractSimplicialComplex := by
  apply ripsMap hr (add_nonneg hr hD) f
  intro x y h
  have bound := Metric.mapEDistortion_le_iff.mp hd x y
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hD, Real.dist_eq] at bound
  linarith [(abs_le.mp bound).1]

/-- The induced map of Lemma 3.5 respects given involutions whenever the vertex map does. -/
theorem lemma35_odd {D : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (f : X → Y)
    (hd : Metric.mapEDistortion f ≤ ENNReal.ofReal D)
    {τ : X → X} {σ : Y → Y} (hτ : Isometry τ) (hσ : Isometry σ) (odd : ∀ x, f (τ x) = σ (f x))
    (z : (ripsComplex X hr).Realization) :
    (lemma35 hr hD f hd).realizationMap (ripsAction hr τ hτ z) =
      ripsAction (add_nonneg hr hD) σ hσ ((lemma35 hr hD f hd).realizationMap z) :=
  ripsMap_equivariant hr (add_nonneg hr hD) f _ hτ hσ odd z

/-- The Vietoris–Rips complex at an extended radius, with every finite set a simplex at infinity. -/
def extendedRips (X : Type*) [PseudoMetricSpace X] (r : ℝ≥0∞) : AbstractSimplicialComplex X :=
  relationComplex (fun x y => edist x y ≤ r) (by simp)

/-- Lemma 3.5 with the exact distortion as shift, including infinite distortion. -/
def lemma35_extended (r : ℝ≥0∞) (f : X → Y) :
    SimplicialMap (extendedRips X r).toPreAbstractSimplicialComplex
      (extendedRips Y (r + Metric.mapEDistortion f)).toPreAbstractSimplicialComplex := by
  apply relationMap _ _ f
  intro x y hxy
  have absBound := Metric.edist_dist_le_mapEDistortion f x y
  rw [edist_dist, Real.dist_eq] at absBound
  have upper : dist (f x) (f y) ≤ dist x y + |dist x y - dist (f x) (f y)| := by
    linarith [neg_le_abs (dist x y - dist (f x) (f y))]
  calc
    edist (f x) (f y) = ENNReal.ofReal (dist (f x) (f y)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (dist x y + |dist x y - dist (f x) (f y)|) := ENNReal.ofReal_le_ofReal upper
    _ = edist x y + ENNReal.ofReal |dist x y - dist (f x) (f y)| := by
      rw [edist_dist, ENNReal.ofReal_add dist_nonneg (abs_nonneg _)]
    _ ≤ r + Metric.mapEDistortion f := add_le_add hxy absBound

/-- The isometric vertex action on an extended-radius weak realization. -/
def extendedRipsAction (r : ℝ≥0∞) {τ : X → X} (hτ : Isometry τ) :
    C((extendedRips X r).Realization, (extendedRips X r).Realization) :=
  (relationMap (R := fun x y => edist x y ≤ r) (S := fun x y => edist x y ≤ r)
    (by simp) (by simp) τ (fun x y h => (hτ.edist_eq x y).le.trans h)).realizationMap

theorem extendedRipsAction_val (r : ℝ≥0∞) {τ : X → X} (hτ : Isometry τ) (x : (extendedRips X r).Realization) :
    (extendedRipsAction r hτ x).1 = Finsupp.mapDomain τ x.val :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (K := extendedRips X r) (L := extendedRips X r)
    (relationMap _ _ τ (fun x y h => (hτ.edist_eq x y).le.trans h)) x

/-- Equivariance at the exact shift, including when the target complex is the whole simplex. -/
theorem lemma35_extended_odd (r : ℝ≥0∞) (f : X → Y) {τ : X → X} {σ : Y → Y}
    (hτ : Isometry τ) (hσ : Isometry σ) (odd : ∀ x, f (τ x) = σ (f x))
    (z : (extendedRips X r).Realization) :
    (lemma35_extended r f).realizationMap (extendedRipsAction r hτ z) =
      extendedRipsAction (r + Metric.mapEDistortion f) hσ ((lemma35_extended r f).realizationMap z) := by
  apply Subtype.ext
  simp only [extendedRipsAction_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext i
  exact odd i

end GHSpheres
