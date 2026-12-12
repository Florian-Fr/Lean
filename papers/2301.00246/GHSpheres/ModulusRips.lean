module

public import GHSpheres.Rips
public import GHSpheres.RipsSelector
public import GHSpheres.AllScales
public import GHSpheres.ChordModulus

@[expose] public section

/-! # The two directions relating local oscillation to Vietoris–Rips maps -/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped ENNReal
attribute [local instance] Classical.decEq

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Lemma 7.4. The original function is the vertex map. Its simplicial extension is
equivariant whenever the function commutes with the specified isometries, including at
an infinite target scale. -/
theorem lemma74 [CompactSpace X] (f : X → Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℝ) (ha : 0 < a)
      (F : SimplicialMap (ripsComplex X ha.le).toPreAbstractSimplicialComplex
        (extendedRips Y (modDisc f + ENNReal.ofReal ε)).toPreAbstractSimplicialComplex),
      (∀ x, F x = f x) ∧ ∀ (τ : X → X) (ι : Y → Y) (ht : Isometry τ) (hi : Isometry ι),
        (∀ x, f (τ x) = ι (f x)) → ∀ z,
          F.realizationMap (ripsAction ha.le τ ht z) = extendedRipsAction _ hi (F.realizationMap z) := by
  obtain ⟨a,ha,near⟩ := exists_scale_lt_modDisc_add f hε
  let F : SimplicialMap (ripsComplex X ha.le).toPreAbstractSimplicialComplex
      (extendedRips Y (modDisc f + ENNReal.ofReal ε)).toPreAbstractSimplicialComplex :=
    relationMap _ _ f (fun x y (h : dist x y ≤ a) => (near x y h).le)
  refine ⟨a,ha,F,fun _ => rfl,?_⟩
  intro τ ι ht hi odd z
  apply Subtype.ext
  rw [extendedRipsAction_val]
  simp only [ripsAction, SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
  exact congrArg (fun g : X → Y => Finsupp.mapDomain g z.val) (funext odd)

/-- The two comparable radii in Lemma 7.7: the Rips relation is reflexive and excludes
every antipodal pair. -/
private def separatedRipsGraph {r : ℝ} (ι : Y → Y) (hi : Isometry ι)
    (hinv : Function.Involutive ι) (sep : ∀ y, r < dist y (ι y)) : FlagComplex.Data Y where
  R x y := dist x y ≤ r
  s := ⟨ι,ι,hinv,hinv⟩
  ss := hinv
  symm x y h := by rwa [dist_comm]
  swap x y := by
    change (dist (ι x) y ≤ r) ↔ (dist x (ι y) ≤ r)
    rw [← hi.dist_eq x (ι y), hinv y]
  noPair y := (sep y).not_ge

/-- Lemma 7.7, with the intended separation `r < d(y, -y)`. Choosing maximal barycentric
coordinates gives an odd function whose modulus is bounded by the Rips scale. -/
theorem lemma77 {A : Type*} [TopologicalSpace A] {τ : A → A} {r : ℝ} (hr : 0 ≤ r)
    (ι : Y → Y) (hi : Isometry ι) (hinv : Function.Involutive ι)
    (sep : ∀ y, r < dist y (ι y))
    (u : C(A, (ripsComplex Y hr).Realization)) (hu : ∀ x, u (τ x) = ripsAction hr ι hi (u x)) :
    ∃ f : A → Y, (∀ x, f (τ x) = ι (f x)) ∧ modDisc f ≤ ENNReal.ofReal r := by
  let G := separatedRipsGraph ι hi hinv sep
  have refl : FlagComplex.Refl G := fun y => (dist_self y).le.trans hr
  exact lemma77_flag G refl id (fun _ => rfl) (fun x y h => by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal h) u hu

/-- The separation `d(y, -y) < r`, the reverse of the hypothesis of `lemma77`, permits a fixed
edge midpoint. With the trivial involution on a point, the constant map to this midpoint is
equivariant. No odd function from that point into the sphere exists. -/
theorem lemma77_counterexample (n : ℕ) :
    (∀ y : GeoSphere n, dist y (-y) < Real.pi + 1) ∧
    (∃ u : C(Unit, (ripsComplex (GeoSphere n) (r := Real.pi+1) (by positivity)).Realization),
      ∀ x, u x = ripsAction (by positivity) Neg.neg GeoSphere.isometry_neg (u x)) ∧
    ¬ ∃ f : Unit → GeoSphere n, ∀ x, f x = -f x := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (GeoSphere n))
  have hr : 0 ≤ Real.pi + 1 := by positivity
  obtain ⟨p,hp⟩ := ripsAction_has_fixed_point_of_edge hr GeoSphere.isometry_neg neg_neg y
    (by rw [GeoSphere.dist_self_neg]; linarith)
  refine ⟨fun y => by rw [GeoSphere.dist_self_neg]; linarith, ⟨ContinuousMap.const Unit p,fun _ => hp.symm⟩,?_⟩
  rintro ⟨f,hf⟩
  have h := GeoSphere.dist_self_neg (f ())
  rw [← hf (), dist_self] at h
  exact Real.pi_pos.ne h

private theorem source_rips_coindex (k : ℕ) {a : ℝ} (ha : 0 < a) :
    CoindexGE (ripsAction ha.le (fun x : GeoSphere k => -x) GeoSphere.isometry_neg) k := by
  by_cases small : a < Real.pi
  · have h : cnk k k < a := by rw [cnk_eq_zero_of_le le_rfl]; exact ha
    exact coindex_of_cnk_lt h small
  · let : Nonempty (Rips.S k) := sphere_nonempty k
    exact angular_coindex_of_pi_le (Rips.whole k) ha.le (le_of_not_gt small) k

/-- Remark 7.5. For an arbitrary metric target with an isometric action, the infimum
of admissible Rips coindex scales bounds the modulus of any equivariant function. -/
theorem remark75 {k : ℕ} {ι : Y → Y} (hi : Isometry ι)
    (f : GeoSphere k → Y) (hf : ∀ x, f (-x) = ι (f x)) :
    (⨅ (r : ℝ) (hr : 0 ≤ r) (_ : CoindexGE (ripsAction hr ι hi) k), ENNReal.ofReal r) ≤
      modDisc f := by
  by_contra! small
  obtain ⟨b,lo,high⟩ := exists_between small
  have fin : b ≠ ⊤ := (high.trans_le le_top).ne
  obtain ⟨a,ha,near⟩ := exists_scale_of_modDisc_lt f lo
  have respect (x y : GeoSphere k) (h : dist x y ≤ a) : dist (f x) (f y) ≤ b.toReal := by
    have H := ENNReal.toReal_mono fin (near x y h).le
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at H
  obtain ⟨g,hg⟩ := source_rips_coindex k ha
  let M := ripsMap ha.le ENNReal.toReal_nonneg f respect
  have hc : CoindexGE (ripsAction (r := b.toReal) ENNReal.toReal_nonneg ι hi) k := by
    refine ⟨M.realizationMap.comp g, fun x => ?_⟩
    change M.realizationMap (g (-x)) = _
    rw [hg]
    exact ripsMap_equivariant ha.le ENNReal.toReal_nonneg f respect GeoSphere.isometry_neg hi hf (g x)
  apply high.not_ge
  exact iInf_le_of_le b.toReal (iInf_le_of_le ENNReal.toReal_nonneg
    (iInf_le_of_le hc (ENNReal.ofReal_toReal fin).le))

/-- Remark 4.2. The same infimum of Rips scales bounds the distortion of each
equivariant function to the metric target. -/
theorem remark42 {k : ℕ} {ι : Y → Y} (hi : Isometry ι)
    (f : GeoSphere k → Y) (hf : ∀ x, f (-x) = ι (f x)) :
    (⨅ (r : ℝ) (hr : 0 ≤ r) (_ : CoindexGE (ripsAction hr ι hi) k), ENNReal.ofReal r) ≤
      Metric.mapEDistortion f :=
  (remark75 hi f hf).trans (modDisc_le_mapEDistortion f)

end GHSpheres
