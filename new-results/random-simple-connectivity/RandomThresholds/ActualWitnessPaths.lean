import RandomThresholds.PrefixLabellings

open Function Finset MeasureTheory ProbabilityTheory unitInterval Topology
open scoped BigOperators
noncomputable section

namespace RandomThresholds.ActualWitnessPaths
open WitnessCounting

/-- Rooted witness vertices: two state endpoints plus the three
    exposed-neighborhood interior types. -/
abbrev Role (D : DiskType) :=
  Fin 2 ⊕ (Fin D.a ⊕ (Fin D.b ⊕ Fin D.d))

/-- Actual graph labels. State labels are separated from the interior
    pools, and the one fixed root is separated from the remaining states. -/
abbrev Pool (N A B D : ℕ) :=
  (Unit ⊕ Fin (N-1)) ⊕ (Fin A ⊕ (Fin B ⊕ Fin D))

/-- A template contains the distinct unexposed unordered edge tests.
    Every test has an interior endpoint (the initial state-state edges
    are reserved for independent sprinkling). -/
structure Template (D : DiskType) where
  edges : Finset (Sym2 (Role D))
  edge_card : edges.card = D.edges
  interior_endpoint : ∀ e ∈ edges, ∃ x ∈ e, ∃ i, x = Sum.inr i

variable {K : Type*} (typ : K → DiskType)

def SlotsA {k : ℕ} (q : Fin k → K) := Σ i, Fin (typ (q i)).a
def SlotsB {k : ℕ} (q : Fin k → K) := Σ i, Fin (typ (q i)).b
def SlotsD {k : ℕ} (q : Fin k → K) := Σ i, Fin (typ (q i)).d

noncomputable instance {k : ℕ} (q : Fin k → K) : Fintype (SlotsA typ q) := by
  unfold SlotsA
  infer_instance
noncomputable instance {k : ℕ} (q : Fin k → K) : Fintype (SlotsB typ q) := by
  unfold SlotsB
  infer_instance
noncomputable instance {k : ℕ} (q : Fin k → K) : Fintype (SlotsD typ q) := by
  unfold SlotsD
  infer_instance

def slotEquivA {k : ℕ} (q : Fin k → K) : SlotsA typ q ≃ Fin (countA typ q) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [SlotsA,countA,Fintype.card_sigma])
def slotEquivB {k : ℕ} (q : Fin k → K) : SlotsB typ q ≃ Fin (countB typ q) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [SlotsB,countB,Fintype.card_sigma])
def slotEquivD {k : ℕ} (q : Fin k → K) : SlotsD typ q ≃ Fin (countD typ q) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [SlotsD,countD,Fintype.card_sigma])

/-- The fixed root occupies state index zero; all further states have
    distinct assigned labels from the unrooted pool. -/
def stateMap {k N : ℕ} (f : Fin k ↪ Fin (N-1)) : Fin (k+1) ↪ (Unit ⊕ Fin (N-1)) :=
  ⟨Fin.cases (Sum.inl ()) (fun i => Sum.inr (f i)),by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp⟩

def stateSlot {k N : ℕ} (f : Fin k ↪ Fin (N-1)) (i : Fin k) : Fin 2 ↪ (Unit ⊕ Fin (N-1)) :=
  ⟨fun j => stateMap f ⟨i.val+j.val,by omega⟩,by
    intro u v h
    apply Fin.ext
    have hh := congrArg (fun x : Fin (k+1) => x.val) ((stateMap f).injective h)
    change i.val+u.val=i.val+v.val at hh
    omega⟩

/-- Actual injective labelling of a block within a path candidate. Each
    interior slot is mapped via the sum-of-role bijection and the jointly
    injective pool labels. -/
def blockMap {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    Role (typ (q i)) ↪ Pool N A B D := by
  let a : Fin (typ (q i)).a ↪ Fin A :=
    ⟨fun j => f.2.1 (slotEquivA typ q ⟨i,j⟩), by
      intro u v h
      have hh := (slotEquivA typ q).injective (f.2.1.injective h)
      cases hh
      rfl⟩
  let b : Fin (typ (q i)).b ↪ Fin B :=
    ⟨fun j => f.2.2.1 (slotEquivB typ q ⟨i,j⟩), by
      intro u v h
      have hh := (slotEquivB typ q).injective (f.2.2.1.injective h)
      cases hh
      rfl⟩
  let d : Fin (typ (q i)).d ↪ Fin D :=
    ⟨fun j => f.2.2.2 (slotEquivD typ q ⟨i,j⟩), by
      intro u v h
      have hh := (slotEquivD typ q).injective (f.2.2.2.injective h)
      cases hh
      rfl⟩
  exact (stateSlot f.1 i).sumMap (a.sumMap (b.sumMap d))

/-- Distinct blocks of the same injectively labelled path have
    disjoint interiors, even though consecutive blocks share states. -/
theorem blockMap_interior_disjoint {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) {i j : Fin k} (hij : i≠j)
    (x : Fin (typ (q i)).a ⊕ (Fin (typ (q i)).b ⊕ Fin (typ (q i)).d))
    (y : Role (typ (q j))) :
    blockMap typ q f i (Sum.inr x) ≠ blockMap typ q f j y := by
  intro h
  cases y with
  | inl y => simp [blockMap,Function.Embedding.sumMap] at h
  | inr y =>
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hh : f.2.1 (slotEquivA typ q ⟨i,x⟩) = f.2.1 (slotEquivA typ q ⟨j,y⟩) := by
          change Sum.inr (Sum.inl (f.2.1 (slotEquivA typ q ⟨i,x⟩))) =
            (Sum.inr (Sum.inl (f.2.1 (slotEquivA typ q ⟨j,y⟩))) : Pool N A B D) at h
          exact Sum.inl.inj (Sum.inr.inj h)
        exact hij (congrArg Sigma.fst ((slotEquivA typ q).injective (f.2.1.injective hh)))
      | inr y => simp [blockMap,Function.Embedding.sumMap] at h
    | inr x =>
      cases y with
      | inl y => simp [blockMap,Function.Embedding.sumMap] at h
      | inr y =>
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            have hh : f.2.2.1 (slotEquivB typ q ⟨i,x⟩) = f.2.2.1 (slotEquivB typ q ⟨j,y⟩) := by
              change Sum.inr (Sum.inr (Sum.inl (f.2.2.1 (slotEquivB typ q ⟨i,x⟩)))) =
                (Sum.inr (Sum.inr (Sum.inl (f.2.2.1 (slotEquivB typ q ⟨j,y⟩)))) : Pool N A B D) at h
              exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
            exact hij (congrArg Sigma.fst ((slotEquivB typ q).injective (f.2.2.1.injective hh)))
          | inr y => simp [blockMap,Function.Embedding.sumMap] at h
        | inr x =>
          cases y with
          | inl y => simp [blockMap,Function.Embedding.sumMap] at h
          | inr y =>
            have hh : f.2.2.2 (slotEquivD typ q ⟨i,x⟩) = f.2.2.2 (slotEquivD typ q ⟨j,y⟩) := by
              change Sum.inr (Sum.inr (Sum.inr (f.2.2.2 (slotEquivD typ q ⟨i,x⟩)))) =
                (Sum.inr (Sum.inr (Sum.inr (f.2.2.2 (slotEquivD typ q ⟨j,y⟩)))) : Pool N A B D) at h
              exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
            exact hij (congrArg Sigma.fst ((slotEquivD typ q).injective (f.2.2.2.injective hh)))

variable (T : ∀ h, Template (typ h))

def blockTests {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) : Finset (Sym2 (Pool N A B D)) :=
  (T (q i)).edges.image (Sym2.map (blockMap typ q f i))

theorem blockTests_card {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) (i : Fin k) :
    (blockTests typ T q f i).card = (typ (q i)).edges := by
  rw [blockTests,card_image_of_injective _ (Sym2.map.injective (blockMap typ q f i).injective)]
  exact (T (q i)).edge_card

theorem blockTests_disjoint {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) :
    Pairwise (Function.onFun Disjoint fun i => blockTests typ T q f i) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hei hej
  obtain ⟨ei,hei,hi⟩ := mem_image.mp hei
  obtain ⟨ej,hej,hj⟩ := mem_image.mp hej
  obtain ⟨x,hx,z,rfl⟩ := (T (q i)).interior_endpoint ei hei
  have hh : blockMap typ q f i (Sum.inr z) ∈ Sym2.map (blockMap typ q f j) ej := by
    rw [hj,← hi]
    exact Sym2.mem_map.mpr ⟨_,hx,rfl⟩
  obtain ⟨y,_,hy⟩ := Sym2.mem_map.mp hh
  exact blockMap_interior_disjoint typ q f hij z y hy.symm

def candidateTests {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) : Finset (Sym2 (Pool N A B D)) :=
  (univ : Finset (Fin k)).biUnion (blockTests typ T q f)

theorem candidateTests_card {k N A B D : ℕ} (q : Fin k → K)
    (f : Labellings typ q N A B D 1) :
    (candidateTests typ T q f).card = tests typ q := by
  unfold candidateTests tests
  rw [Finset.card_biUnion (fun i _ j _ h => blockTests_disjoint typ T q f h)]
  exact sum_congr rfl fun i _ => blockTests_card typ T q f i

section Moment

variable [Fintype K]

abbrev Candidates (k N A B D : ℕ) :=
  Σ q : Fin k → K, Labellings typ q N A B D 1

def pathTests {k N A B D : ℕ} (f : Candidates typ k N A B D) :
    Finset (Sym2 (Pool N A B D)) :=
  candidateTests typ T f.1 f.2


/-- Exact first moment of actual labelled witness paths under the
    independent Bernoulli edge law, not an asymptotic surrogate. -/
theorem actual_path_first_moment (k N A B D : ℕ) (p : unitInterval) :
    (∫ ω, UpperPathMoments.pathCount (pathTests typ T (k:=k) (N:=N) (A:=A) (B:=B) (D:=D)) ω
      ∂(setBernoulli Set.univ p)) =
      ∑ q : Fin k → K, leadingWeight typ q N A B D 1 p := by
  classical
  unfold UpperPathMoments.pathCount
  rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun q _ => UpperPathMoments.testEvent_measurable _)]
  have h (f : Candidates typ k N A B D) :
      (setBernoulli Set.univ p).real (testEvent (pathTests typ T f)) = (p : ℝ)^tests typ f.1 := by
    rw [real_testEvent Set.univ p (pathTests typ T f) (Set.subset_univ _)]
    rw [pathTests,candidateTests_card]
  simp_rw [h]
  calc
    _ = ∑ q : Fin k → K, ∑ _f : Labellings typ q N A B D 1, (p : ℝ)^tests typ q :=
      Fintype.sum_sigma' (fun q (_ : Labellings typ q N A B D 1) => (p : ℝ)^tests typ q)
    _ = _ := by
      apply sum_congr rfl
      intro q _
      simp [leadingWeight, nsmul_eq_mul]


/-- The limiting first moment for the actual root path count. -/
theorem actual_path_first_moment_tendsto (k : ℕ)
    (N A B D : ℕ → ℕ) (p : ℕ → unitInterval) (y : ℝ)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (hA : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hB : Filter.Tendsto B Filter.atTop Filter.atTop)
    (hD : Filter.Tendsto D Filter.atTop Filter.atTop)
    (hp : Filter.Tendsto (fun n => (p n : ℝ)) Filter.atTop (𝓝 0))
    (hNp : Filter.Tendsto (fun n => (N n : ℝ)*(p n : ℝ)) Filter.atTop (𝓝 y))
    (hAp : Filter.Tendsto (fun n => (A n : ℝ)*(p n : ℝ)^2) Filter.atTop (𝓝 y))
    (hBp : Filter.Tendsto (fun n => (B n : ℝ)*(p n : ℝ)^2) Filter.atTop (𝓝 y))
    (hDp : Filter.Tendsto (fun n => (D n : ℝ)*(p n : ℝ)^3) Filter.atTop (𝓝 y)) :
    Filter.Tendsto (fun n => ∫ ω, UpperPathMoments.pathCount
      (pathTests typ T (k:=k) (N:=N n) (A:=A n) (B:=B n) (D:=D n)) ω
      ∂(setBernoulli Set.univ (p n))) Filter.atTop (𝓝 (lambda typ y^k)) := by
  simp_rw [actual_path_first_moment]
  exact total_leading_weight_tendsto typ k N A B D (fun n => (p n : ℝ)) y 1
    hN hA hB hD hp hNp hAp hBp hDp

end Moment

end RandomThresholds.ActualWitnessPaths
