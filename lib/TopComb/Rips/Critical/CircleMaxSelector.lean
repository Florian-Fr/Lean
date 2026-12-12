module

public import TopComb.Rips.Critical.ModulusBounds
public import TopComb.Rips.Critical.Helmet
import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-! # Modulus of an equivariant choice of a maximizing point -/

noncomputable section
namespace TopComb.Rips

open Set Filter Topology Metric
open scoped ENNReal

/-- A selection from a closed relation into a compact metric space has modulus at most
the uniform bound on its fiber diameters. -/
theorem modDisc_le_of_closedGraph {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    [CompactSpace Y] (G : Set (X × Y)) (hG : IsClosed G) (f : X → Y) (mem : ∀ x, (x,f x) ∈ G)
    {r : ℝ≥0∞} (diam : ∀ x y z, (x,y) ∈ G → (x,z) ∈ G → edist y z ≤ r) :
    modDisc f ≤ r := by
  apply le_of_forall_gt
  intro b hb
  obtain ⟨t,hrt,htb⟩ := exists_between hb
  apply lt_of_le_of_lt _ htb
  apply modDisc_le_of_local
  let B : Set ((X × X) × (Y × Y)) :=
    {q | (q.1.1,q.2.1) ∈ G ∧ (q.1.2,q.2.2) ∈ G ∧ t ≤ edist q.2.1 q.2.2}
  have hB : IsClosed B := by
    change IsClosed ((fun q : (X × X) × (Y × Y) => (q.1.1, q.2.1)) ⁻¹' G ∩
      ((fun q : (X × X) × (Y × Y) => (q.1.2, q.2.2)) ⁻¹' G ∩ {q | t ≤ edist q.2.1 q.2.2}))
    exact (hG.preimage (continuous_fst.fst.prodMk continuous_snd.fst)).inter
      ((hG.preimage (continuous_fst.snd.prodMk continuous_snd.snd)).inter
        (isClosed_le continuous_const (continuous_snd.fst.edist continuous_snd.snd)))
  have hproj := isClosedMap_fst_of_compactSpace B hB
  intro x
  have outside : (x,x) ∉ Prod.fst '' B := by
    rintro ⟨⟨p,y,z⟩, ⟨hy,hz,hbig⟩, rfl⟩
    exact hrt.not_ge (hbig.trans (diam x y z hy hz))
  obtain ⟨U,hU,V,hV,prod⟩ := mem_nhds_prod_iff.mp (hproj.isOpen_compl.mem_nhds outside)
  refine ⟨U ∩ V,inter_mem hU hV,ediam_image_le_iff.mpr ?_⟩
  intro a ha b hb
  apply le_of_not_ge
  intro hbig
  exact prod ⟨ha.1,hb.2⟩ ⟨⟨(a,b),f a,f b⟩, ⟨mem a,mem b,hbig⟩,rfl⟩

/-- For a jointly continuous antipodal family, choose maxima equivariantly.
A bound on distances between simultaneous maximizers bounds the modulus of this choice. -/
theorem exists_odd_argmax_modDisc_le {k n : ℕ} {r : ℝ} (F : GeoSphere k → GeoSphere n → ℝ)
    (hF : Continuous (fun p : GeoSphere k × GeoSphere n => F p.1 p.2))
    (odd : ∀ x y, F (-x) (-y) = F x y)
    (diam : ∀ x y z, (∀ w, F x w ≤ F x y) → (∀ w, F x w ≤ F x z) → dist y z ≤ r) :
    ∃ f : GeoSphere k → GeoSphere n, (∀ x, f (-x) = -f x) ∧ modDisc f ≤ ENNReal.ofReal r := by
  classical
  let G : Set (GeoSphere k × GeoSphere n) := {p | ∀ w, F p.1 w ≤ F p.1 p.2}
  have hG : IsClosed G := by
    rw [show G = ⋂ w, {p : GeoSphere k × GeoSphere n | F p.1 w ≤ F p.1 p.2} by ext p; simp [G]]
    exact isClosed_iInter fun w => isClosed_le (hF.comp (continuous_fst.prodMk (continuous_const (y := w)))) hF
  have hmax (x : GeoSphere k) : ∃ y, ∀ w, F x w ≤ F x y := by
    obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set (GeoSphere n)).Nonempty)
      (hF.comp (continuous_const.prodMk continuous_id) : Continuous (F x)).continuousOn
    exact ⟨y, fun w => hy (mem_univ w)⟩
  choose sel hsel using hmax
  have free (x : GeoSphere k) : -x ≠ x := by
    intro e
    have h := GeoSphere.dist_self_neg x
    rw [e, dist_self] at h
    exact Real.pi_pos.ne h
  let f := oddify Neg.neg Neg.neg sel
  refine ⟨f, oddify_equivariant neg_neg neg_neg free sel, modDisc_le_of_closedGraph G hG f ?_ ?_⟩
  · intro x w
    by_cases hx : x ∈ fundamentalDomain Neg.neg
    · simpa only [f,oddify,helmetOn_of_mem hx] using hsel x w
    · rw [show f x = -sel (-x) from helmetOn_of_notMem hx]
      calc F x w = F (-x) (-w) := (odd x w).symm
           _ ≤ F (-x) (sel (-x)) := hsel (-x) (-w)
           _ = F x (-sel (-x)) := by simpa only [neg_neg] using odd x (-sel (-x))
  · intro x y z hy hz
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (diam x y z hy hz)

/-- A diameter bound for argmax fibers gives an upper bound on the critical Rips scale. -/
theorem cnk_le_of_argmax {k n : ℕ} {r : ℝ} (hr : 0 ≤ r) (F : GeoSphere k → GeoSphere n → ℝ)
    (hF : Continuous (fun p : GeoSphere k × GeoSphere n => F p.1 p.2))
    (odd : ∀ x y, F (-x) (-y) = F x y)
    (diam : ∀ x y z, (∀ w, F x w ≤ F x y) → (∀ w, F x w ≤ F x z) → dist y z ≤ r) :
    cnk n k ≤ r := by
  obtain ⟨f,odd,upper⟩ := exists_odd_argmax_modDisc_le F hF odd diam
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp ((cnk_le_modDisc f odd).trans upper)

end TopComb.Rips
