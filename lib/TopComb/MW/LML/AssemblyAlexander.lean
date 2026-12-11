module

public import TopComb.MW.LML.AssemblyData
public import TopComb.Unknot.GaugeChart
public import TopComb.Unknot.BallLocal
public import TauCeti.Topology.PL.Cone

@[expose] public section

/-!
# A PL Alexander concordance fixing the zero section

Shrink a boundary-fixing disk automorphism to a point inside the product column.
On the inner cone the formula is TauCeti's homogeneous cone map, and off the cone
it is the identity. This gives a level-preserving PL concordance, including at time
zero, for the boundary-fixed part of the block automorphism over a point.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

/-- The column giving a concordance of disk automorphisms over a point. -/
def diskColumn (n : ℕ) : Set (V n × ℝ) := Cube n ×ˢ Icc 0 1

variable {n : ℕ}

private def insideCone (n : ℕ) : Set (V n × ℝ) := diskColumn n ∩ {p | ‖p.1‖ ≤ p.2}
private def outsideCone (n : ℕ) : Set (V n × ℝ) := diskColumn n ∩ {p | p.2 ≤ ‖p.1‖}

private theorem column_poly : IsCompactPolyhedron (diskColumn n) :=
  isCompactPolyhedron_prod (isCell_closedBall_zero 1).isCompactPolyhedron (isCompactPolyhedron_Icc _ _)

private theorem cones_poly : IsCompactPolyhedron (insideCone n) ∧ IsCompactPolyhedron (outsideCone n) := by
  let d : V n × ℝ → ℝ := fun p => ‖p.1‖ + -p.2
  have hd : TauCeti.IsPLOn d (diskColumn n) := isPLOn_add
    ((isPLOn_norm univ).comp (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (V n) ℝ).toContinuousAffineMap _) (mapsTo_univ _ _))
    (isPLOn_neg (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (V n) ℝ).toContinuousAffineMap _))
  have h (p : V n × ℝ) (hp : p ∈ diskColumn n) : d p ∈ Icc (-1) 1 := by
    change -1 ≤ ‖p.1‖ + -p.2 ∧ ‖p.1‖ + -p.2 ≤ 1
    constructor <;> linarith [norm_nonneg p.1, hp.2.1, hp.2.2, mem_closedBall_zero_iff.1 hp.1]
  have h₁ : insideCone n = diskColumn n ∩ d ⁻¹' Icc (-1) 0 := by
    ext p
    exact ⟨fun ⟨hp, he⟩ => ⟨hp, (h p hp).1, (add_neg_nonpos_iff.2 he)⟩,
      fun ⟨hp, _, he⟩ => ⟨hp, add_neg_nonpos_iff.1 he⟩⟩
  have h₂ : outsideCone n = diskColumn n ∩ d ⁻¹' Icc 0 1 := by
    ext p
    exact ⟨fun ⟨hp, he⟩ => ⟨hp, (sub_nonneg.2 he : 0 ≤ ‖p.1‖ - p.2), (h p hp).2⟩,
      fun ⟨hp, he, _⟩ => ⟨hp, sub_nonneg.1 he⟩⟩
  rw [h₁,h₂]
  exact ⟨column_poly.inter_preimage hd (isCompactPolyhedron_Icc _ _),
    column_poly.inter_preimage hd (isCompactPolyhedron_Icc _ _)⟩

private theorem inside_ray {p : V n × ℝ} (hp : p ∈ insideCone n) :
    ∃ x ∈ Cube n, p = (p.2 • x,p.2) := by
  rcases eq_or_lt_of_le hp.1.2.1 with ht | ht
  · have hle : ‖p.1‖ ≤ p.2 := hp.2
    have hx := norm_eq_zero.1 (le_antisymm (hle.trans ht.ge) (norm_nonneg _))
    exact ⟨0, mem_closedBall_self zero_le_one, Prod.ext (hx.trans (smul_zero _).symm) rfl⟩
  · refine ⟨p.2⁻¹ • p.1, mem_closedBall_zero_iff.2 ?_, Prod.ext ?_ rfl⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht, mul_one]
      exact hp.2
    · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem scale_norm_le {x : V n} (hx : x ∈ Cube n) {t : ℝ} (ht : 0 ≤ t) : ‖t • x‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (mem_closedBall_zero_iff.1 hx)

/-- Alexander's formula, with the identity outside the cone. -/
def shrinkingMap (f : V n → V n) (p : V n × ℝ) : V n × ℝ :=
  if ‖p.1‖ ≤ p.2 then coneMap ℝ f p else p

private theorem shrinking_ray (f : V n → V n) {x : V n} (hx : x ∈ Cube n) {t : ℝ} (ht : 0 ≤ t) :
    shrinkingMap f (t • x,t) = (t • f x,t) := by
  simp only [shrinkingMap, scale_norm_le hx ht, ite_true, coneMap_smul]

private theorem fixed_cone_boundary {f : V n → V n} (hfix : EqOn f id (CubeBd n))
    {p : V n × ℝ} (hp : p ∈ diskColumn n) (he : ‖p.1‖ = p.2) : coneMap ℝ f p = p := by
  by_cases h : p.2 = 0
  · have hx := norm_eq_zero.1 (he.trans h)
    have hz : p = 0 := Prod.ext hx h
    rw [hz, coneMap_zero]
  · obtain ⟨x, hx, hp'⟩ := inside_ray (p := p) ⟨hp, he.le⟩
    have ht : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm h)
    have hn : ‖p.1‖ = p.2 * ‖x‖ := by
      have he' := congrArg Prod.fst hp'
      rw [he', norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hbd := hfix (mem_sphere_zero_iff_norm.2 (by nlinarith) : x ∈ CubeBd n)
    exact (congrArg (coneMap ℝ f) hp').trans ((coneMap_smul ..).trans (by
      change (p.2 • f x, p.2) = p
      rw [show f x = x from hbd]
      exact hp'.symm))

private theorem shrinking_pl {f : V n → V n} (hf : TauCeti.IsPLOn f (Cube n)) (hfix : EqOn f id (CubeBd n)) :
    TauCeti.IsPLOn (shrinkingMap f) (diskColumn n) := by
  have hun : insideCone n ∪ outsideCone n = diskColumn n := by
    ext p
    exact ⟨fun h => h.elim And.left And.left, fun hp => (le_total ‖p.1‖ p.2).imp
      (fun h => ⟨hp,h⟩) (fun h => ⟨hp,h⟩)⟩
  rw [← hun]
  apply TopComb.isPLOn_union cones_poly.1 cones_poly.2
  · refine ((hf.coneMap (isCompact_closedBall _ _)).mono ?_).congr fun p hp => ?_
    · intro p hp
      obtain ⟨x,hx,he⟩ := inside_ray hp
      rcases eq_or_lt_of_le hp.1.2.1 with ht | ht
      · have hp0 : p = 0 := he.trans (by simp [← ht])
        exact hp0 ▸ zero_mem_cone (𝕜 := ℝ) (Cube n)
      · exact he ▸ (smul_mem_cone_iff (s := Cube n) x ht).2 hx
    · exact ite_eq_left hp.2
  · apply (isPLOn_id _).congr
    intro p hp
    by_cases h : ‖p.1‖ ≤ p.2
    · exact (ite_eq_left h : shrinkingMap f p = _).trans (fixed_cone_boundary hfix hp.1 (le_antisymm h hp.2))
    · exact ite_eq_right h

private theorem shrinking_maps {f : V n → V n} (hm : MapsTo f (Cube n) (Cube n)) :
    MapsTo (shrinkingMap f) (diskColumn n) (diskColumn n) := by
  intro p hp
  by_cases h : ‖p.1‖ ≤ p.2
  · obtain ⟨x,hx,he⟩ := inside_ray ⟨hp,h⟩
    rw [he, shrinking_ray f hx hp.2.1]
    exact ⟨mem_closedBall_zero_iff.2 ((scale_norm_le (hm hx) hp.2.1).trans hp.2.2), hp.2⟩
  · simpa only [shrinkingMap, h, ite_false] using hp

private theorem shrinking_inv {f g : V n → V n} (hm : MapsTo f (Cube n) (Cube n))
    (hi : LeftInvOn g f (Cube n)) : LeftInvOn (shrinkingMap g) (shrinkingMap f) (diskColumn n) := by
  intro p hp
  by_cases h : ‖p.1‖ ≤ p.2
  · obtain ⟨x,hx,he⟩ := inside_ray ⟨hp,h⟩
    calc
      _ = shrinkingMap g (shrinkingMap f (p.2 • x,p.2)) := congrArg (shrinkingMap g ∘ shrinkingMap f) he
      _ = _ := by rw [shrinking_ray f hx hp.2.1, shrinking_ray g (hm hx) hp.2.1, hi hx]; exact he.symm
  · simp only [shrinkingMap, h, ite_false]

/-- Every PL disk automorphism fixed on the boundary is PL concordant to the identity.
All levels are preserved. If the original map fixes the center, the whole center segment
is fixed throughout the concordance. -/
theorem exists_alexander_concordance (e : PLEquiv (Cube n) (Cube n))
    (hbd : ∀ x (hx : x ∈ CubeBd n),
      (e.toHomeomorph ⟨x,sphere_subset_closedBall hx⟩ : V n) = x) :
    ∃ H : PLEquiv (diskColumn n) (diskColumn n),
      (∀ p : diskColumn n, (H.toHomeomorph p).val.2 = p.val.2) ∧
      (∀ x : Cube n, (H.toHomeomorph ⟨(x,0), x.2, left_mem_Icc.2 zero_le_one⟩ : V n × ℝ)  = ((x : V n),0)) ∧
      (∀ x : Cube n, (H.toHomeomorph ⟨(x,1), x.2, right_mem_Icc.2 zero_le_one⟩ : V n × ℝ) =
        ((e.toHomeomorph x : V n),1)) ∧
      (∀ p : diskColumn n, p.val.1 ∈ CubeBd n → (H.toHomeomorph p : V n × ℝ) = p) ∧
      ((e.toHomeomorph ⟨0,mem_closedBall_self zero_le_one⟩ : V n) = 0 →
        ∀ p : diskColumn n, p.val.1 = 0 → (H.toHomeomorph p : V n × ℝ) = p) := by
  obtain ⟨f,g,hf,hg,hm,hm',hl,hr,he,_⟩ := UKCollar.exists_maps' e
  have hfix : EqOn f id (CubeBd n) := fun x hx => (he x (sphere_subset_closedBall hx)).trans (hbd x hx)
  have hfix' : EqOn g id (CubeBd n) := by
    intro x hx
    exact (congrArg g (hfix hx).symm).trans (hl _ (sphere_subset_closedBall hx))
  let H := PLEquiv.ofInverse (shrinkingMap f) (shrinkingMap g)
    (shrinking_pl hf hfix) (shrinking_pl hg hfix') (shrinking_maps hm) (shrinking_maps hm')
    (shrinking_inv hm (fun _ hx => hl _ hx)) (shrinking_inv hm' (fun _ hx => hr _ hx))
  refine ⟨H, fun p => ?_, fun x => ?_, fun x => ?_, fun p hp => ?_, fun h0 p hp => ?_⟩
  · change (shrinkingMap f p).2 = p.val.2
    unfold shrinkingMap
    split_ifs
    · exact coneMap_snd (𝕜 := ℝ) f p
    · rfl
  · change shrinkingMap f ((x : V n),0) = _
    by_cases hx : (x : V n) = 0
    · rw [hx, shrinkingMap, ite_eq_left (by simp)]
      exact coneMap_zero ..
    · exact ite_eq_right (not_le_of_gt (norm_pos_iff.2 hx))
  · change shrinkingMap f ((x : V n),1) = _
    rw [shrinkingMap, ite_eq_left (mem_closedBall_zero_iff.1 x.2), coneMap_one, he _ x.2]
  · change shrinkingMap f p = p
    have hn := mem_sphere_zero_iff_norm.1 hp
    by_cases h : ‖p.val.1‖ ≤ p.val.2
    · exact (ite_eq_left h : shrinkingMap f p = _).trans
        (fixed_cone_boundary hfix p.2 (le_antisymm h (p.2.2.2.trans hn.ge)))
    · exact ite_eq_right h
  · have h0' : f 0 = 0 := (he 0 (mem_closedBall_self zero_le_one)).trans h0
    have h := shrinking_ray f (mem_closedBall_self (x := (0 : V n)) zero_le_one) p.2.2.1
    change shrinkingMap f p = p
    change shrinkingMap f (p.val.2 • 0, p.val.2) = (p.val.2 • f 0,p.val.2) at h
    rw [h0', smul_zero] at h
    have heq : p.val = (0, p.val.2) := Prod.ext hp rfl
    exact (congrArg (shrinkingMap f) heq).trans (h.trans heq.symm)

end TopComb.MW.LinearFrame.LML
