module

public import MetricReconstruction.OrdinaryRipsC3
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.Singular.Contractible

public section

/-!
# Two-orbit simplicial retractions of the critical circle Rips complex

The circle is divided into three half-open sectors. Within each sector, a threshold in the
angular offset specifies one of two target vertices. Increasing the offset can only move
the target vertex forward. This preserves the adjacency condition across sector boundaries.
-/

noncomputable section

open Real Set
open TopComb TopComb.Discontinuity
open scoped Classical

namespace MetricReconstruction

/-- The point at offset `b` in sector `k` of the geodesic unit circle. -/
def circlePhasePoint (k : Fin 3) (b : Ico 0 circleRipsCriticalScale) :
    AngSphere (EuclideanSpace ℝ (Fin 2)) :=
  angularCirclePoint ((b : ℝ) + k.val * circleRipsCriticalScale)

private abbrev Phase := Fin 3 × Ico 0 circleRipsCriticalScale

private def phaseAngle (p : Phase) : ℝ :=
  (p.2 : ℝ) + p.1.val * circleRipsCriticalScale

private theorem phaseAngle_nonneg (p : Phase) : 0 ≤ phaseAngle p :=
  add_nonneg p.2.2.1 (mul_nonneg (Nat.cast_nonneg _) circleRipsCriticalScale_pos.le)

private theorem phaseAngle_lt_period (p : Phase) : phaseAngle p < 2 * π := by
  have hk : (p.1.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ p.1.isLt
  have hm := mul_le_mul_of_nonneg_right hk circleRipsCriticalScale_pos.le
  have hp := p.2.2.2
  dsimp only [phaseAngle]
  linarith [three_mul_circleRipsCriticalScale]

private theorem phaseAngle_lt_of_sector_lt {p q : Phase} (h : p.1 < q.1) :
    phaseAngle p < phaseAngle q := by
  have hk : (p.1.val : ℝ) + 1 ≤ q.1.val := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_right hk circleRipsCriticalScale_pos.le
  have hp := p.2.2.2
  have hq := q.2.2.1
  dsimp only [phaseAngle]
  linarith

private theorem angularCirclePoint_inj_on_period :
    InjOn angularCirclePoint (Ico (0 : ℝ) (2 * π)) := by
  have step {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) (2 * π)) (ht : t ∈ Ico (0 : ℝ) (2 * π))
      (h : s ≤ t) (he : angularCirclePoint s = angularCirclePoint t) : s = t := by
    have hd : t - s < 2 * π := by linarith [hs.1, ht.2]
    have hz := dist_eq_zero.mpr he
    rw [angularCirclePoint_dist_eq_of_le h hd.le] at hz
    split_ifs at hz <;> linarith
  intro s hs t ht he
  rcases le_total s t with h | h
  · exact step hs ht h he
  · exact (step ht hs h he.symm).symm

private def circlePhaseEquiv : Phase ≃ AngSphere (EuclideanSpace ℝ (Fin 2)) :=
  Equiv.ofBijective (fun p : Phase => circlePhasePoint p.1 p.2) (by
    constructor
    · intro p q he
      have ha : phaseAngle p = phaseAngle q := angularCirclePoint_inj_on_period
        ⟨phaseAngle_nonneg _, phaseAngle_lt_period _⟩
        ⟨phaseAngle_nonneg _, phaseAngle_lt_period _⟩ he
      have hk : p.1 = q.1 := by
        rcases lt_trichotomy p.1 q.1 with h | h | h
        · exact ((phaseAngle_lt_of_sector_lt h).ne ha).elim
        · exact h
        · exact ((phaseAngle_lt_of_sector_lt h).ne ha.symm).elim
      refine Prod.ext hk (Subtype.ext ?_)
      dsimp only [phaseAngle] at ha
      rwa [hk, add_right_cancel_iff] at ha
    · intro x
      obtain ⟨b, hb, k, hk⟩ := exists_circleOrbitPhase x
      exact ⟨(k, ⟨b, hb⟩), hk⟩)

private def phaseMark (a b : ℝ) : ℕ := if b < a then 0 else 1

private theorem phaseMark_le_one (a b : ℝ) : phaseMark a b ≤ 1 := by
  unfold phaseMark
  split <;> omega

private theorem monotone_phaseMark (a : ℝ) : Monotone (phaseMark a) := by
  intro p q hpq
  by_cases h : p < a
  · simp [phaseMark, h]
  · simp [phaseMark, h, not_lt.mpr ((not_lt.mp h).trans hpq)]

private def phasePairIndex (a : ℝ) (p : Phase) : Fin 6 :=
  ⟨2 * p.1.val + phaseMark a p.2, by
    have hp := p.1.isLt
    have hm := phaseMark_le_one a p.2
    omega⟩

private theorem dist_phasePoint_le_iff {p q : Phase} (h : phaseAngle p ≤ phaseAngle q) :
    dist (circlePhasePoint p.1 p.2) (circlePhasePoint q.1 q.2) ≤ circleRipsCriticalScale ↔
      phaseAngle q - phaseAngle p ≤ circleRipsCriticalScale ∨
        2 * circleRipsCriticalScale ≤ phaseAngle q - phaseAngle p := by
  have hd : phaseAngle q - phaseAngle p ≤ 2 * π := by
    linarith [phaseAngle_lt_period q, phaseAngle_nonneg p]
  change dist (angularCirclePoint (phaseAngle p)) (angularCirclePoint (phaseAngle q)) ≤ _ ↔ _
  rw [angularCirclePoint_dist_eq_of_le h hd]
  split_ifs with hπ
  · constructor
    · exact Or.inl
    · rintro (h | h) <;> linarith [pi_pos, three_mul_circleRipsCriticalScale]
  · constructor
    · intro hp
      right
      linarith [three_mul_circleRipsCriticalScale]
    · rintro (h | h) <;> linarith [pi_pos, three_mul_circleRipsCriticalScale]

private theorem phasePairIndex_le {a : ℝ} {p q : Phase} (h : p.1 ≤ q.1)
    (hd : dist (circlePhasePoint p.1 p.2) (circlePhasePoint q.1 q.2) ≤
      circleRipsCriticalScale) :
    (phasePairIndex a q - phasePairIndex a p).val ≤ 2 ∨
      (phasePairIndex a p - phasePairIndex a q).val ≤ 2 := by
  have hp := p.1.isLt
  have hq := q.1.isLt
  have hmrk₀ := phaseMark_le_one a p.2
  have hmrk₁ := phaseMark_le_one a q.2
  have hp₀ := p.2.2.1
  have hp₁ := p.2.2.2
  have hq₀ := q.2.2.1
  have hq₁ := q.2.2.2
  have hl := circleRipsCriticalScale_pos
  change p.1.val ≤ q.1.val at h
  rw [Nerve.Circular.val_sub_eq, Nerve.Circular.val_sub_eq]
  change (if 2 * p.1.val + phaseMark a p.2 ≤ 2 * q.1.val + phaseMark a q.2 then
    2 * q.1.val + phaseMark a q.2 - (2 * p.1.val + phaseMark a p.2) else
    6 + (2 * q.1.val + phaseMark a q.2) - (2 * p.1.val + phaseMark a p.2)) ≤ 2 ∨
    (if 2 * q.1.val + phaseMark a q.2 ≤ 2 * p.1.val + phaseMark a p.2 then
    2 * p.1.val + phaseMark a p.2 - (2 * q.1.val + phaseMark a q.2) else
    6 + (2 * p.1.val + phaseMark a p.2) - (2 * q.1.val + phaseMark a q.2)) ≤ 2
  by_cases he : p.1.val = q.1.val
  · split_ifs <;> omega
  have hlt : p.1 < q.1 := show p.1.val < q.1.val from lt_of_le_of_ne h he
  have hd' := (dist_phasePoint_le_iff (phaseAngle_lt_of_sector_lt hlt).le).mp hd
  by_cases hstep : q.1.val = p.1.val + 1
  · have hcast : (q.1.val : ℝ) = (p.1.val : ℝ) + 1 := by exact_mod_cast hstep
    have hdelta : phaseAngle q - phaseAngle p =
        circleRipsCriticalScale + (q.2 : ℝ) - p.2 := by
      unfold phaseAngle
      rw [hcast]
      ring
    rw [hdelta] at hd'
    have hphase : (q.2 : ℝ) ≤ p.2 := by rcases hd' with he | he <;> linarith
    have hmark := monotone_phaseMark a hphase
    split_ifs <;> omega
  · have hstep' : q.1.val = p.1.val + 2 := by omega
    have hcast : (q.1.val : ℝ) = (p.1.val : ℝ) + 2 := by exact_mod_cast hstep'
    have hdelta : phaseAngle q - phaseAngle p =
        2 * circleRipsCriticalScale + (q.2 : ℝ) - p.2 := by
      unfold phaseAngle
      rw [hcast]
      ring
    rw [hdelta] at hd'
    have hphase : (p.2 : ℝ) ≤ q.2 := by rcases hd' with he | he <;> linarith
    have hmark := monotone_phaseMark a hphase
    split_ifs <;> omega

/-- Round each sector's offsets to one of its two target vertices, using threshold `a`. -/
def criticalCirclePairRetraction (a : ℝ) :
    PreAbstractSimplicialComplex.SimplicialMap criticalCircleRipsComplex.toPreAbstractSimplicialComplex
      (Nerve.Circular.cliquePre 6 2) where
  toFun x := phasePairIndex a (circlePhaseEquiv.symm x)
  map_face' s hs := by
    rw [Nerve.Circular.mem_cliqueComplex]
    rw [mem_criticalCircleRipsComplex] at hs
    refine ⟨hs.1.image _, ?_⟩
    rintro i hi j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    let p := circlePhaseEquiv.symm x
    let q := circlePhaseEquiv.symm y
    have hpx : circlePhasePoint p.1 p.2 = x := circlePhaseEquiv.apply_symm_apply x
    have hqy : circlePhasePoint q.1 q.2 = y := circlePhaseEquiv.apply_symm_apply y
    have hd : dist (circlePhasePoint p.1 p.2) (circlePhasePoint q.1 q.2) ≤
        circleRipsCriticalScale := by rw [hpx, hqy]; exact hs.2 x hx y hy
    rcases le_total p.1 q.1 with h | h
    · exact phasePairIndex_le h hd
    · exact (phasePairIndex_le h (by rwa [dist_comm])).symm

/-- Evaluation of the rounding map on a circle point with prescribed sector and offset. -/
theorem criticalCirclePairRetraction_apply_phase (a : ℝ) (k : Fin 3)
    (b : Ico 0 circleRipsCriticalScale) :
    (criticalCirclePairRetraction a (circlePhasePoint k b)).val =
      2 * k.val + (if (b : ℝ) < a then 0 else 1) := by
  change (phasePairIndex a (circlePhaseEquiv.symm (circlePhaseEquiv (k, b)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl


private def circlePairOffsets (b : Ioo 0 circleRipsCriticalScale) (i : Fin 2) : ℝ :=
  if i.val = 0 then 0 else b

private theorem strictMono_circlePairOffsets (b : Ioo 0 circleRipsCriticalScale) :
    StrictMono (circlePairOffsets b) := by
  intro i j h
  have hi : i.val = 0 := by omega
  have hj : j.val ≠ 0 := by omega
  simp only [circlePairOffsets, hi, hj, ite_true, ite_false]
  exact b.2.1

private theorem circlePairOffsets_mem (b : Ioo 0 circleRipsCriticalScale) (i : Fin 2) :
    circlePairOffsets b i ∈ Ico 0 circleRipsCriticalScale := by
  unfold circlePairOffsets
  split
  · exact ⟨le_rfl, circleRipsCriticalScale_pos⟩
  · exact ⟨b.2.1.le, b.2.2⟩

/-- Include the two interleaved equilateral triangle orbits with offsets zero and `b`.
Their ordinary critical Rips complex is the second power of the six-cycle. -/
def circlePairInclusion (b : Ioo 0 circleRipsCriticalScale) :
    PreAbstractSimplicialComplex.SimplicialMap (Nerve.Circular.cliquePre 6 2)
      criticalCircleRipsComplex.toPreAbstractSimplicialComplex where
  toFun i := circleOrbitPoint (m := 2) (by decide) (circlePairOffsets b) i
  map_face' s hs := by
    rw [mem_criticalCircleRipsComplex]
    obtain ⟨hne, h⟩ := Nerve.Circular.mem_cliqueComplex.mp hs
    refine ⟨hne.image _, ?_⟩
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact (dist_circleOrbitPoint_le_iff (m := 2) (by decide) (strictMono_circlePairOffsets b)
      (circlePairOffsets_mem b) i j).mpr (h i hi j hj)

/-- The sector of a vertex of the interleaved pair of triangle orbits. -/
def circlePairSector (i : Fin 6) : Fin 3 :=
  ⟨i.val / 2, by have hi := i.isLt; omega⟩

/-- The angular offset of a vertex of the interleaved pair of triangle orbits. -/
def circlePairPhase (b : Ioo 0 circleRipsCriticalScale) (i : Fin 6) :
    Ico 0 circleRipsCriticalScale :=
  ⟨circlePairOffsets b ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, circlePairOffsets_mem b _⟩

/-- Evaluation of a vertex of the two-orbit sample in sector and offset coordinates. -/
theorem circlePairInclusion_apply (b : Ioo 0 circleRipsCriticalScale) (i : Fin 6) :
    circlePairInclusion b i = circlePhasePoint (circlePairSector i) (circlePairPhase b i) := by
  change circleOrbitPoint (m := 2) (by decide) (circlePairOffsets b) i = _
  rw [circleOrbitPoint_eq]
  unfold circlePhasePoint circlePairSector circlePairPhase
  dsimp only
  congr 1
  ring

/-- The angular coordinate of the included vertex in either of the two triangle orbits. -/
theorem circlePairInclusion_apply_phase (b : Ioo 0 circleRipsCriticalScale) (i : Fin 6) :
    circlePairInclusion b i =
      angularCirclePoint ((if i.val % 2 = 0 then 0 else (b : ℝ)) +
        (i.val / 2 : ℕ) * circleRipsCriticalScale) := by
  rw [circlePairInclusion_apply]
  rfl

/-- Rounding with a positive threshold at most `b` fixes each vertex of the two-orbit sample. -/
theorem criticalCirclePairRetraction_circlePairInclusion_of_le (a : ℝ) (ha : 0 < a)
    (b : Ioo 0 circleRipsCriticalScale) (hab : a ≤ (b : ℝ)) (i : Fin 6) :
    criticalCirclePairRetraction a (circlePairInclusion b i) = i := by
  apply Fin.ext
  rw [circlePairInclusion_apply, criticalCirclePairRetraction_apply_phase]
  change 2 * (i.val / 2) + (if (if i.val % 2 = 0 then (0 : ℝ) else b) < a then 0 else 1) =
    i.val
  by_cases hi : i.val % 2 = 0
  · rw [ite_eq_left hi, ite_eq_left ha]
    omega
  · rw [ite_eq_right hi, ite_eq_right (not_lt_of_ge hab)]
    omega

/-- A sample with offset below the threshold is rounded onto the even vertices. -/
theorem criticalCirclePairRetraction_circlePairInclusion_val_of_lt (a : ℝ)
    (b : Ioo 0 circleRipsCriticalScale) (hba : (b : ℝ) < a) (i : Fin 6) :
    (criticalCirclePairRetraction a (circlePairInclusion b i)).val = 2 * (i.val / 2) := by
  rw [circlePairInclusion_apply, criticalCirclePairRetraction_apply_phase]
  change 2 * (i.val / 2) + (if (if i.val % 2 = 0 then (0 : ℝ) else b) < a then 0 else 1) = _
  by_cases hi : i.val % 2 = 0
  · rw [ite_eq_left hi, ite_eq_left (b.2.1.trans hba), add_zero]
  · rw [ite_eq_right hi, ite_eq_left hba, add_zero]

/-- The composite inclusion and rounding map lands in the even triangle if the offset
of the sample is below the rounding threshold. -/
theorem criticalCirclePairRetraction_circlePairInclusion_even_of_lt (a : ℝ)
    (b : Ioo 0 circleRipsCriticalScale) (hba : (b : ℝ) < a) (i : Fin 6) :
    (criticalCirclePairRetraction a (circlePairInclusion b i)).val % 2 = 0 := by
  rw [criticalCirclePairRetraction_circlePairInclusion_val_of_lt a b hba i]
  omega


private abbrev EvenSimplex : AbstractSimplicialComplex (Fin 3) := ⊤

private def evenSimplexInclusion :
    PreAbstractSimplicialComplex.SimplicialMap EvenSimplex.toPreAbstractSimplicialComplex
      (Nerve.Circular.cliquePre 6 2) where
  toFun i := ⟨2 * i.val, by have := i.isLt; omega⟩
  map_face' s hs := by
    change s.Nonempty at hs
    rw [Nerve.Circular.mem_cliqueComplex]
    refine ⟨hs.image _, ?_⟩
    rintro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    fin_cases i <;> fin_cases j <;> decide

private def evenSimplexProjection :
    PreAbstractSimplicialComplex.SimplicialMap (Nerve.Circular.cliquePre 6 2)
      EvenSimplex.toPreAbstractSimplicialComplex where
  toFun := circlePairSector
  map_face' s hs := by
    change (s.image circlePairSector).Nonempty
    exact (Nerve.Circular.mem_cliqueComplex.mp hs).1.image _

private theorem circlePairRetraction_factor_even (a : ℝ) (b : Ioo 0 circleRipsCriticalScale)
    (hba : (b : ℝ) < a) :
    (criticalCirclePairRetraction a).comp (circlePairInclusion b) =
      evenSimplexInclusion.comp evenSimplexProjection := by
  apply DFunLike.ext
  intro i
  rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
  apply Fin.ext
  exact criticalCirclePairRetraction_circlePairInclusion_val_of_lt a b hba i

open AbstractSimplicialComplex AlgebraicTopology CategoryTheory Limits TauCeti in
/-- The two-orbit inclusion followed by rounding induces zero on second homology when
the sample offset is below the threshold. Its image factors through the even simplex. -/
theorem criticalCirclePairRetraction_homologyMap_comp_eq_zero (a : ℝ)
    (b : Ioo 0 circleRipsCriticalScale) (hba : (b : ℝ) < a) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ((criticalCirclePairRetraction a).comp (circlePairInclusion b)).realizationMap)
        = 0 := by
  let : ContractibleSpace (Realization EvenSimplex) :=
    contractibleSpace_realization_of_isCone (v := (0 : Fin 3))
      ⟨Finset.singleton_nonempty _, fun _ _ => Finset.insert_nonempty _ _⟩
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  have hz : IsZero (F.obj (TopCat.of (Realization EvenSimplex))) :=
    isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of (Realization EvenSimplex)) (by decide)
  rw [circlePairRetraction_factor_even a b hba,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, TopCat.ofHom_comp]
  change F.map (_ ≫ _) = 0
  rw [F.map_comp, hz.eq_of_tgt (F.map (TopCat.ofHom evenSimplexProjection.realizationMap)) 0,
    zero_comp]

end MetricReconstruction
