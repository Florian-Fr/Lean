import RandomThresholds.FlagQuotient
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex TopComb.RandomGraph

theorem flag_root_squareData {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hS : S ∈ squareCopies G) :
    ∃ C : FlagSquareData G.cliqueComplex, ∀ i,C.vertices i ∈ S := by
  obtain ⟨C,hC⟩ := flag_root_actual_cycle G hS
  refine ⟨⟨C.vertices,C.vertices_inj,?_⟩,hC⟩
  intro i
  obtain ⟨he,_⟩ := original_step_of_dart G.cliqueComplex (C.darts i)
  change G.cliqueComplex.IsEdge ((actualFlagTriComplex G).start (C.darts i)) ((actualFlagTriComplex G).finish (C.darts i)) at he
  rw [C.starts i,C.finishes i] at he
  exact he

def flagActualRootEvent (E : ∀ n, SimpleGraph (Fin n) → Finset (Finset (Fin n)) → Prop)
    (L M : ℕ → ℕ) (n : ℕ) (S : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | S ∈ squareCopies G ∧
    ∃ P : MergePartition (Fin n), PartitionCertified (E n G) P ∧ PartitionSmall (L n) P ∧
      Disjoint S (partitionExceptionalLabels P) ∧
      ∃ C : FlagSquareData G.cliqueComplex, (∀ i,C.vertices i ∈ S) ∧
        ∃ hi : Function.Injective (P.classLabel ∘ C.vertices),
          ((C.project _ P.classLabel hi).cycle _).SmallCertificate
            (originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)) (M n)}

/-- The sharp flag argument compresses only actual root loops in the
simplex-image quotient, not the stronger faithful digon quotient. -/
def flagActualRootCompression {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Finset (Finset (Fin n)) → Prop) (L M : ℕ) (eps : ℝ) : Prop :=
  ∀ P, LowerTerminal E L eps P →
    ∀ C : FlagSquareData G.cliqueComplex,
      ∀ hi : Function.Injective (P.classLabel ∘ C.vertices),
        WordClass.mk ((C.project _ P.classLabel hi).cycle _).walk =
          WordClass.id ((C.project _ P.classLabel hi).cycle _).base →
        ((C.project _ P.classLabel hi).cycle _).SmallFill
          (originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)) M

/-- Final sharp flag lower probability-to-topology assembly, in the exact
model and simplex-image quotient used in the manuscript. -/
theorem flag_lower_from_actual_certificates {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : ∀ n, SimpleGraph (Fin n) → Finset (Finset (Fin n)) → Prop) (L M : ℕ → ℕ)
    (hpartition : WHP (scaledParam 3 c) (fun n G =>
      ∃ P, LowerTerminal (E n G) (L n) ((n:ℝ)/10000000) P))
    (hcompression : WHP (scaledParam 3 c) (fun n G =>
      flagActualRootCompression G (E n G) (L n) (M n) ((n:ℝ)/10000000)))
    (hroot : Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (flagActualRootEvent E L M n) G).card})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real (FlagNontrivialPi1 n)) atTop (𝓝 1) := by
  let μ := fun n => flagGraphLaw n (scaledParam 3 c n)
  let A (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∃ P, LowerTerminal (E n G) (L n) ((n:ℝ)/10000000) P}
  let B (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | flagActualRootCompression G
    (E n G) (L n) (M n) ((n:ℝ)/10000000)}
  let D (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ∀ U : Finset (Fin n), (U.card:ℝ) ≤ (n:ℝ)/10000000 →
    ∃ S ∈ squareCopies G, Disjoint S U ∧ G ∉ flagActualRootEvent E L M n S}
  have hD : Tendsto (fun n => (μ n).real (D n)) atTop (𝓝 1) :=
    flag_survivor_of_root_population hc hc1 (flagActualRootEvent E L M) hroot
  have hzero (J : ∀ n, Set (SimpleGraph (Fin n)))
      (hJ : Tendsto (fun n => (μ n).real (J n)) atTop (𝓝 1)) :
      Tendsto (fun n => (μ n).real (J n)ᶜ) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hJ
    simp only [sub_self] at ht
    refine ht.congr ?_
    intro n
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hbad := negligible_union μ (fun n => (A n)ᶜ ∪ (B n)ᶜ) (fun n => (D n)ᶜ)
    (negligible_union μ _ _ (hzero A hpartition) (hzero B hcompression)) (hzero D hD)
  apply flag_lower_of_bad c _ hbad
  filter_upwards [] with n
  intro G hy
  by_contra hn
  have ha : G ∈ A n := by
    by_contra h
    exact hn (Set.mem_union_left _ (Set.mem_union_left _ h))
  have hb : G ∈ B n := by
    by_contra h
    exact hn (Set.mem_union_left _ (Set.mem_union_right _ h))
  have hd : G ∈ D n := by
    by_contra h
    exact hn (Set.mem_union_right _ h)
  obtain ⟨P,hP⟩ := ha
  obtain ⟨S,hS,hDis,hNo⟩ := hd (partitionExceptionalLabels P) hP.2.2.2
  obtain ⟨C,hC⟩ := flag_root_squareData G hS
  have hi : Function.Injective (P.classLabel ∘ C.vertices) :=
    root_class_injective G.cliqueComplex P (C.cycle _) S hC hDis
  refine hy ⟨AbstractSimplicialComplex.vertex G.cliqueComplex (C.vertices 0),?_⟩
  apply flag_square_project_nontrivial G.cliqueComplex P.classLabel C hi
  intro hnull
  have hfill := hb P hP C hi hnull
  have hcert := TriComplex.ActualCycle.smallCertificate_of_null_smallFill _ _ hnull hfill
  exact hNo ⟨hS,P,hP.1,hP.2.1,hDis,C,hC,hi,hcert⟩

end RandomThresholds
