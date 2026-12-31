import RandomThresholds.LowerCertificateAssembly
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex TopComb.RandomGraph

/-- The actual terminal quotient conditions; certificate mass and exceptional
labels are governed by the same genuinely adaptive partition. -/
def LowerTerminal {n : ℕ} (E : Finset (Finset (Fin n)) → Prop) (L : ℕ)
    (eps : ℝ) (P : MergePartition (Fin n)) : Prop :=
  PartitionCertified E P ∧ PartitionSmall L P ∧ PartitionTerminal E P ∧
    ((partitionExceptionalLabels P).card : ℝ) ≤ eps

/-- Actual small minimum support in some certified merger partition,
with all root vertices singleton. -/
def actualRootEvent {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (E : Finset (Finset (Fin n)) → Prop) (L M m : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ P : MergePartition (Fin n), PartitionCertified E P ∧ PartitionSmall L P ∧
      Disjoint S (partitionExceptionalLabels P) ∧
    ∃ C : (originalTriComplex K).ActualCycle m, (∀ i,C.vertices i ∈ S) ∧
      ∃ hc : Function.Injective (P.classLabel ∘ C.vertices), actualRootCertificate K C P hc M

/-- The precise deterministic coarse compression input to the lower
threshold proof. It concerns only actual projected root loops. -/
def actualRootCompression {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (E : Finset (Finset (Fin n)) → Prop) (L M m : ℕ) (eps : ℝ) : Prop :=
  ∀ P, LowerTerminal E L eps P →
    ∀ C : (originalTriComplex K).ActualCycle m,
      ∀ hc : Function.Injective (P.classLabel ∘ C.vertices),
        WordClass.mk (C.project P.classLabel hc).walk =
          WordClass.id (C.project P.classLabel hc).base → actualRootSmallFill K C P hc M

theorem root_survival_to_pi1 {n m L M : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (E : Finset (Finset (Fin n)) → Prop) (eps : ℝ)
    (P : MergePartition (Fin n)) (hP : LowerTerminal E L eps P)
    (hc : actualRootCompression K E L M m eps)
    (S : Finset (Fin n)) (hD : Disjoint S (partitionExceptionalLabels P))
    (C : (originalTriComplex K).ActualCycle m) (hC : ∀ i, C.vertices i ∈ S)
    (hno : ¬ actualRootEvent K E L M m S) :
    Nontrivial (FundamentalGroup K.Realization (AbstractSimplicialComplex.vertex K C.base)) := by
  let hi := root_class_injective K P C S hC hD
  apply actual_root_nontrivial_of_no_certificate K C P hi M (hc P hP C hi)
  intro hcert
  exact hno ⟨P,hP.1,hP.2.1,hD,C,hC,hi,hcert⟩

def lmActualRootEvent (E : ∀ n, Set (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop)
    (L M : ℕ → ℕ) (n : ℕ) (S : Finset (Fin n)) : Set (Set (Finset (Fin n))) :=
  {Y | S ∈ triangleRoots n ∧ S ∉ Y ∧
    actualRootEvent (TopComb.LinialMeshulam.lmSimplicial 2 Y) (E n Y) (L n) (M n) 3 S}

/-- Final LM lower threshold implication in the actual random simplicial
complex, with the identical three geometric/probabilistic obligations. -/
theorem lm_lower_from_actual_certificates {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (E : ∀ n, Set (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop) (L M : ℕ → ℕ)
    (hpartition : Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ P, LowerTerminal (E n Y) (L n) ((n:ℝ)/1000) P}) atTop (𝓝 1))
    (hcompression : Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | actualRootCompression (TopComb.LinialMeshulam.lmSimplicial 2 Y)
        (E n Y) (L n) (M n) 3 ((n:ℝ)/1000)}) atTop (𝓝 1))
    (hroot : Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n : ℝ)^3/192 ≤ (realizedRoots (triangleRoots n) (lmActualRootEvent E L M n) Y).card})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real (LMNontrivialPi1 n)) atTop (𝓝 1) := by
  let μ := fun n => lmLaw n (scaledParam 2 c n)
  let A (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∃ P, LowerTerminal (E n Y) (L n) ((n:ℝ)/1000) P}
  let B (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | actualRootCompression
    (TopComb.LinialMeshulam.lmSimplicial 2 Y) (E n Y) (L n) (M n) 3 ((n:ℝ)/1000)}
  let D (n : ℕ) : Set (Set (Finset (Fin n))) := {Y | ∀ U : Finset (Fin n), (U.card:ℝ) ≤ (n:ℝ)/1000 →
    ∃ t ∈ triangleRoots n, t ∉ Y ∧ Disjoint t U ∧ Y ∉ lmActualRootEvent E L M n t}
  have hD : Tendsto (fun n => (μ n).real (D n)) atTop (𝓝 1) :=
    lm_survivor_of_root_population hc hc1 (lmActualRootEvent E L M) hroot
  have hzero (J : ∀ n, Set (Set (Finset (Fin n))))
      (hJ : Tendsto (fun n => (μ n).real (J n)) atTop (𝓝 1)) :
      Tendsto (fun n => (μ n).real (J n)ᶜ) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hJ
    simp only [sub_self] at ht
    refine ht.congr ?_
    intro n
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hbad := negligible_union μ (fun n => (A n)ᶜ ∪ (B n)ᶜ) (fun n => (D n)ᶜ)
    (negligible_union μ _ _ (hzero A hpartition) (hzero B hcompression)) (hzero D hD)
  apply lm_lower_of_bad c _ hbad
  filter_upwards [] with n
  intro Y hy
  by_contra hn
  have ha : Y ∈ A n := by
    by_contra h
    exact hn (Set.mem_union_left _ (Set.mem_union_left _ h))
  have hb : Y ∈ B n := by
    by_contra h
    exact hn (Set.mem_union_left _ (Set.mem_union_right _ h))
  have hd : Y ∈ D n := by
    by_contra h
    exact hn (Set.mem_union_right _ h)
  obtain ⟨P,hP⟩ := ha
  obtain ⟨S,hS,hAbsent,hDis,hNo⟩ := hd (partitionExceptionalLabels P) hP.2.2.2
  obtain ⟨C,hC⟩ := lm_root_actual_cycle Y hS
  let K := TopComb.LinialMeshulam.lmSimplicial 2 Y
  exact hy ⟨AbstractSimplicialComplex.vertex K C.base,
    root_survival_to_pi1 K (E n Y) _ P hP hb S hDis C hC
      (fun h => hNo ⟨hS,hAbsent,h⟩)⟩

end RandomThresholds
