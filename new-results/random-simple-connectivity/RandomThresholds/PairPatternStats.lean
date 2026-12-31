import RandomThresholds.ActualPairPatterns

open Finset Set Function
open scoped BigOperators
noncomputable section

namespace RandomThresholds.PairPatternStats
open ActualPairPatterns PatternMoments WitnessForest WitnessTransport LeadingForest
  ActualLeadingPairs ActualWitnessPaths WitnessCounting CanonicalWitnessTypes

variable {K : Type*} (typ : K → DiskType) {k : ℕ} (q q' : Fin k → K)

/-- The concrete class counts and number of distinct quotient tests
    are the exact integer statistics used in asymptotic overlap powers. -/
def stats (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    OverlapAsymptotics.Pattern :=
  ⟨Fintype.card (Quotient (s .state)),Fintype.card (Quotient (s .a)),
    Fintype.card (Quotient (s .b)),Fintype.card (Quotient (s .d)),
    classTestCount _ Unit (slotTests typ q q' T) s⟩

theorem field_univ : (Finset.univ : Finset Field) = {.state,.a,.b,.d} := rfl

theorem stats_mass (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q')) :
    (stats typ q q' T s).mass = ∑ i : Field, Fintype.card (Quotient (s i))*fieldWeight i := by
  unfold stats OverlapAsymptotics.Pattern.mass
  rw [field_univ]
  simp [fieldWeight]
  omega

theorem stats_weight (T : ∀ h, Template (typ h)) (s : Patterns (PairSlots typ q q'))
    (N A B D : ℕ) (p : ℝ) :
    patternWeight (PairSlots typ q q') (PoolType N A B D) Unit (slotTests typ q q' T) s p =
      (stats typ q q' T s).expected N A B D 1 p := by
  unfold patternWeight OverlapAsymptotics.Pattern.expected stats
  rw [OverlapAsymptotics.Pattern.labels_card,field_univ]
  simp [PoolType]
  left; ring

variable (T : ∀ h, BalancedTemplate (typ h)) {N A B D : ℕ}
    (f : Labellings typ q N A B D 1) (g : Labellings typ q' N A B D 1)

def pairRun : List (LeadingForest.Step poolWeight (poolStates N A B D)) :=
  actualRun typ T q f ++ actualRun typ T q' g

/-- Every free slot is used by its respective witness in either one
    or both paths. The fixed root is included separately. The union
    of the actual labelled witness vertices is precisely the range of
    the combined raw label map. -/
theorem pairRun_labels :
    runLabels {fixedRoot N A B D} (pairRun typ q q' T f g) =
      Set.range (poolEquiv N A B D ∘ labelMap _ _ Unit (pairRaw typ q q' f g)) := by
  rw [runLabels_members]
  ext x
  constructor
  · rintro (rfl|⟨a,ha,hx⟩)
    · exact ⟨Sum.inl (),rfl⟩
    · rw [pairRun,List.mem_append] at ha
      rcases ha with ha|ha
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        change x ∈ (actualBlock typ T q f i).vertices at hx
        rw [actualBlock_vertices_range] at hx
        obtain ⟨z,rfl⟩ := hx
        exact ⟨leftBlockSlot typ q q' i z,leftBlockSlot_label typ q q' f g i z⟩
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        change x ∈ (actualBlock typ T q' g i).vertices at hx
        rw [actualBlock_vertices_range] at hx
        obtain ⟨z,rfl⟩ := hx
        exact ⟨rightBlockSlot typ q q' i z,rightBlockSlot_label typ q q' f g i z⟩
  · rintro ⟨z,rfl⟩
    cases z with
    | inl u => left; rfl
    | inr z =>
      right
      have hl (i : Fin k) (z : Role (typ (q i))) :
          poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g)
            (leftBlockSlot typ q q' i z)) ∈
          {x | ∃ a ∈ pairRun typ q q' T f g, x ∈ a.block.vertices} := by
        rw [leftBlockSlot_label]
        refine ⟨actualStep typ T q f i,List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)),?_⟩
        change blockMap typ q f i z ∈ (actualBlock typ T q f i).vertices
        rw [actualBlock_vertices_range]
        exact ⟨z,rfl⟩
      have hr (i : Fin k) (z : Role (typ (q' i))) :
          poolEquiv N A B D (labelMap _ _ Unit (pairRaw typ q q' f g)
            (rightBlockSlot typ q q' i z)) ∈
          {x | ∃ a ∈ pairRun typ q q' T f g, x ∈ a.block.vertices} := by
        rw [rightBlockSlot_label]
        refine ⟨actualStep typ T q' g i,List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)),?_⟩
        change blockMap typ q' g i z ∈ (actualBlock typ T q' g i).vertices
        rw [actualBlock_vertices_range]
        exact ⟨z,rfl⟩
      obtain ⟨i,z⟩ := z
      cases i with
      | state =>
        rcases z with z|z
        · exact hl z (Sum.inl 1)
        · exact hr z (Sum.inl 1)
      | a =>
        rcases z with ⟨i,j⟩|⟨i,j⟩
        · exact hl i (Sum.inr (Sum.inl j))
        · exact hr i (Sum.inr (Sum.inl j))
      | b =>
        rcases z with ⟨i,j⟩|⟨i,j⟩
        · exact hl i (Sum.inr (Sum.inr (Sum.inl j)))
        · exact hr i (Sum.inr (Sum.inr (Sum.inl j)))
      | d =>
        rcases z with ⟨i,j⟩|⟨i,j⟩
        · exact hl i (Sum.inr (Sum.inr (Sum.inr j)))
        · exact hr i (Sum.inr (Sum.inr (Sum.inr j)))

/-- The test union of the actual leading-run encoding and of the
    original random path pair are literally identical edge sets. -/
theorem pairRun_tests :
    runTests ∅ (pairRun typ q q' T f g) =
      ↑(candidateTests typ (fun h => (T h).toTemplate) q f ∪
        candidateTests typ (fun h => (T h).toTemplate) q' g) := by
  rw [runTests_members,empty_union,Finset.coe_union]
  ext e
  constructor
  · rintro ⟨a,ha,he⟩
    rw [pairRun,List.mem_append] at ha
    rcases ha with ha|ha
    · left
      have hh : e ∈ runTests ∅ (actualRun typ T q f) := by
        rw [runTests_members]
        exact Or.inr ⟨a,ha,he⟩
      rw [actualRun_tests] at hh
      exact hh
    · right
      have hh : e ∈ runTests ∅ (actualRun typ T q' g) := by
        rw [runTests_members]
        exact Or.inr ⟨a,ha,he⟩
      rw [actualRun_tests] at hh
      exact hh
  · rintro (he|he)
    · rw [← actualRun_tests typ T q f,runTests_members,empty_union] at he
      obtain ⟨a,ha,he⟩ := he
      exact ⟨a,List.mem_append.mpr (Or.inl ha),he⟩
    · rw [← actualRun_tests typ T q' g,runTests_members,empty_union] at he
      obtain ⟨a,ha,he⟩ := he
      exact ⟨a,List.mem_append.mpr (Or.inr ha),he⟩


theorem classes_surjective (s : Patterns (PairSlots typ q q')) :
    Function.Surjective (classMap (PairSlots typ q q') Unit s) := by
  rintro (u|⟨i,x⟩)
  · exact ⟨Sum.inl u,rfl⟩
  · induction x using Quotient.inductionOn
    exact ⟨Sum.inr ⟨i,_⟩,rfl⟩

/-- The actual signed integer exponent of an arbitrary test tuple is
    exactly its fixed equality-pattern mass minus its distinct tests. -/
theorem pairRun_exponent (s : Patterns (PairSlots typ q q'))
    (hs : kernel _ _ (pairRaw typ q q' f g) = s) :
    exponent poolWeight {fixedRoot N A B D}
      (runLabels {fixedRoot N A B D} (pairRun typ q q' T f g))
      (runTests ∅ (pairRun typ q q' T f g)) =
      ((stats typ q q' (fun h => (T h).toTemplate) s).mass : ℤ) -
        ((stats typ q q' (fun h => (T h).toTemplate) s).e : ℤ) := by
  classical
  let E := classEmbedding (PairSlots typ q q') (PoolType N A B D) Unit s (pairRaw typ q q' f g) hs
  let F : (Σ i, Quotient (s i)) ↪ Pool N A B D :=
    (Function.Embedding.inr.trans E).trans (poolEquiv N A B D).toEmbedding
  have hR : runLabels {fixedRoot N A B D} (pairRun typ q q' T f g) =
      Set.range ((poolEquiv N A B D) ∘ E) := by
    rw [pairRun_labels]
    have he : labelMap _ _ Unit (pairRaw typ q q' f g) = E ∘ classMap _ Unit s :=
      funext (labelMap_factor _ _ Unit s (pairRaw typ q q' f g) hs)
    rw [he,← Function.comp_assoc,Set.range_comp, (classes_surjective typ q q' s).range_eq,
      Set.image_univ]
  have hr : ((poolEquiv N A B D : Labels (PoolType N A B D) Unit → Pool N A B D) ∘ E)
      (Sum.inl ()) = fixedRoot N A B D := rfl
  have hfree : (runLabels {fixedRoot N A B D} (pairRun typ q q' T f g) \ {fixedRoot N A B D}) =
      F '' Set.univ := by
    rw [hR,Set.image_univ]
    ext x
    constructor
    · rintro ⟨⟨u,rfl⟩,h⟩
      cases u with
      | inl u => exact False.elim (h (by cases u; exact hr))
      | inr u => exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨⟨Sum.inr u,rfl⟩,?_⟩
      intro hh
      have h' : ((poolEquiv N A B D : Labels (PoolType N A B D) Unit → Pool N A B D) ∘ E)
          (Sum.inr u) = ((poolEquiv N A B D : Labels (PoolType N A B D) Unit → Pool N A B D) ∘ E)
          (Sum.inl ()) := hh.trans hr.symm
      exact Sum.inr_ne_inl (E.injective ((poolEquiv N A B D).injective h'))
  have hwt (x : Σ i, Quotient (s i)) : poolWeight (F x) = fieldWeight x.1 := by
    obtain ⟨i,x⟩ := x
    cases i <;> rfl
  have hmass : vertexMass poolWeight
      (runLabels {fixedRoot N A B D} (pairRun typ q q' T f g) \ {fixedRoot N A B D}) =
      (stats typ q q' (fun h => (T h).toTemplate) s).mass := by
    rw [hfree,image_mass F (fun x => fieldWeight x.1) poolWeight hwt,stats_mass]
    unfold vertexMass
    simp only [Set.Finite.toFinset_univ]
    calc
      _ = ∑ i : Field, ∑ _x : Quotient (s i), fieldWeight i :=
        Fintype.sum_sigma' (fun i (_x : Quotient (s i)) => fieldWeight i)
      _ = _ := by simp
  have htest : (runTests ∅ (pairRun typ q q' T f g)).ncard =
      (stats typ q q' (fun h => (T h).toTemplate) s).e := by
    rw [pairRun_tests,Set.ncard_coe_finset,slotTests_card]
    exact labelTestCount_eq _ _ Unit _ s _ hs
  unfold exponent
  rw [hmass,htest]


section AbstractPatterns

variable (s : Patterns (PairSlots typ q q'))

/-- Every admissible pattern is actually realized in sufficiently large
    exposed pools. The chosen pool sizes are the numbers of classes,
    with one extra fixed-root state. Thus the geometric no-positive-
    exponent statement applies to every admissible abstract pattern. -/
theorem realize_pattern (hs : admissible typ q q' s) :
    ∃ N A B D : ℕ, ∃ f : Labellings typ q N A B D 1,
      ∃ g : Labellings typ q' N A B D 1,
        kernel _ _ (pairRaw typ q q' f g) = s := by
  let N := Fintype.card (Quotient (s .state)) + 1
  let A := Fintype.card (Quotient (s .a))
  let B := Fintype.card (Quotient (s .b))
  let D := Fintype.card (Quotient (s .d))
  let e (i : Field) : Quotient (s i) ↪ PoolType N A B D i := by
    cases i
    · change Quotient (s .state) ↪ Fin (N-1)
      rw [show N-1 = Fintype.card (Quotient (s .state)) by simp [N]]
      exact (Fintype.equivFin _).toEmbedding
    · exact (Fintype.equivFin _).toEmbedding
    · exact (Fintype.equivFin _).toEmbedding
    · exact (Fintype.equivFin _).toEmbedding
  let r := (patternFiberEquiv (PairSlots typ q q') (PoolType N A B D) s).symm e
  have hr : admissible typ q q' (kernel _ _ r.val) := by rw [r.property]; exact hs
  let z := (pairRawEquiv typ q q' N A B D).symm ⟨r.val,hr⟩
  have hz : pairRaw typ q q' z.1 z.2 = r.val :=
    congrArg Subtype.val ((pairRawEquiv typ q q' N A B D).apply_symm_apply ⟨r.val,hr⟩)
  exact ⟨N,A,B,D,z.1,z.2,by rw [hz]; exact r.property⟩

/-- A genuine two-path overlap can never have positive weight exponent.
    The claim is uniform over the finite abstract pattern set. -/
theorem stats_no_positive (hs : admissible typ q q' s) :
    (stats typ q q' (fun h => (T h).toTemplate) s).mass ≤
      (stats typ q q' (fun h => (T h).toTemplate) s).e := by
  obtain ⟨N,A,B,D,f,g,hr⟩ := realize_pattern typ q q' s hs
  have he := pairRun_exponent typ q q' T f g s hr
  have hle := run_nonincreasing {fixedRoot N A B D} {fixedRoot N A B D} ∅
    Subset.rfl (fun _ h => h.elim) (pairRun typ q q' T f g)
    (actualPair_admissible typ T q q' f g)
  rw [he] at hle
  have hz : exponent poolWeight ({fixedRoot N A B D} : Set (Pool N A B D))
      {fixedRoot N A B D} ∅ = 0 := by simp [exponent,vertexMass]
  rw [hz] at hle
  omega

/-- If a pattern has zero exponent, its arbitrary realization satisfies
    the fully verified structural classification. -/
theorem realized_leading_pair (hs : admissible typ q q' s)
    (he : (stats typ q q' (fun h => (T h).toTemplate) s).mass =
      (stats typ q q' (fun h => (T h).toTemplate) s).e) :
    ∃ N A B D : ℕ, ∃ f : Labellings typ q N A B D 1, ∃ g : Labellings typ q' N A B D 1,
      kernel _ _ (pairRaw typ q q' f g) = s ∧
      ∃ t ≤ k,
        (∀ i j : Fin (k+1),
          actualState typ q f i = actualState typ q' g j ↔ i.val=j.val ∧ i.val≤t) ∧
        (∀ i j : Fin k,
          ((actualBlock typ T q f i).vertices = (actualBlock typ T q' g j).vertices ∧
           (actualBlock typ T q f i).graph = (actualBlock typ T q' g j).graph) ↔ i.val=j.val ∧ i.val<t) ∧
        (∀ i j : Fin k, ¬(i.val=j.val ∧ i.val<t) →
          Disjoint (actualBlock typ T q f i).interior (actualBlock typ T q' g j).interior) := by
  obtain ⟨N,A,B,D,f,g,hr⟩ := realize_pattern typ q q' s hs
  have hz := pairRun_exponent typ q q' T f g s hr
  rw [he,sub_self] at hz
  exact ⟨N,A,B,D,f,g,hr,actual_leading_pair typ T q q' f g hz⟩


end AbstractPatterns

section Limits

open Filter Topology MeasureTheory ProbabilityTheory unitInterval
variable [Fintype K]

/-- Exact finite limiting expression: every proper-overlap admissible
    pattern vanishes, and only zero-deficit patterns contribute. -/
def leadingPairLimit (T : ∀ h, BalancedTemplate (typ h)) (k : ℕ) (y : ℝ) : ℝ := by
  classical
  exact ∑ q : Fin k → K, ∑ q' : Fin k → K, ∑ s : Patterns (PairSlots typ q q'),
    let P := stats typ q q' (fun h => (T h).toTemplate) s
    if admissible typ q q' s ∧ P.mass = P.e then y^(P.s+P.a+P.b+P.d) else 0

theorem actual_second_moment_tendsto_leading (T : ∀ h, BalancedTemplate (typ h))
    (k : ℕ) (N A B D : ℕ → ℕ) (p : ℕ → unitInterval) (y : ℝ)
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop) (hD : Tendsto D atTop atTop)
    (hp : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0))
    (hNp : Tendsto (fun n => (N n : ℝ)*(p n : ℝ)) atTop (𝓝 y))
    (hAp : Tendsto (fun n => (A n : ℝ)*(p n : ℝ)^2) atTop (𝓝 y))
    (hBp : Tendsto (fun n => (B n : ℝ)*(p n : ℝ)^2) atTop (𝓝 y))
    (hDp : Tendsto (fun n => (D n : ℝ)*(p n : ℝ)^3) atTop (𝓝 y)) :
    Tendsto (fun n => ∫ ω, UpperPathMoments.pathCount
      (pathTests typ (fun h => (T h).toTemplate) (k:=k) (N:=N n) (A:=A n) (B:=B n) (D:=D n)) ω ^ 2
      ∂(setBernoulli Set.univ (p n))) atTop (𝓝 (leadingPairLimit typ T k y)) := by
  classical
  simp_rw [actual_second_moment]
  unfold leadingPairLimit
  apply tendsto_finsetSum
  intro q _
  apply tendsto_finsetSum
  intro q' _
  apply tendsto_finsetSum
  intro s _
  let P := stats typ q q' (fun h => (T h).toTemplate) s
  simp_rw [stats_weight]
  change Tendsto (fun n => if admissible typ q q' s then
      P.expected (N n) (A n) (B n) (D n) 1 (p n : ℝ) else 0) atTop
    (𝓝 (if admissible typ q q' s ∧ P.mass=P.e then y^(P.s+P.a+P.b+P.d) else 0))
  by_cases h : admissible typ q q' s
  · have hle := stats_no_positive typ q q' T s h
    simp_rw [ite_eq_left h]
    by_cases he : P.mass=P.e
    · rw [ite_eq_left (show admissible typ q q' s ∧ P.mass=P.e from ⟨h,he⟩)]
      have hh := OverlapAsymptotics.Pattern.expected_tendsto N A B D (fun n => (p n : ℝ))
        y 1 hN hA hB hD hp hNp hAp hBp hDp P hle
      simpa [he] using hh
    · rw [ite_eq_right (show ¬(admissible typ q q' s ∧ P.mass=P.e) from fun h' => he h'.2)]
      exact OverlapAsymptotics.Pattern.expected_tendsto_zero N A B D (fun n => (p n : ℝ))
        y 1 hN hA hB hD hp hNp hAp hBp hDp P (lt_of_le_of_ne hle he)
  · simp_rw [ite_eq_right h,ite_eq_right (show ¬(admissible typ q q' s ∧ P.mass=P.e) from fun h' => h h'.1)]
    exact tendsto_const_nhds

end Limits

end RandomThresholds.PairPatternStats
