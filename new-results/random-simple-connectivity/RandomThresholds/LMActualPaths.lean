import RandomThresholds.LMWitnessCounting
import RandomThresholds.ActualWitnessPaths
import RandomThresholds.LMWitnessBlockMap
open Function Finset MeasureTheory ProbabilityTheory unitInterval Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMActualPaths
open LMWitnessCounting LMWitnessForest

abbrev Role (d : ℕ) := Bool ⊕ (Fin 2 ⊕ Fin d)
abbrev Pool (N A : ℕ) := Bool ⊕ ((Unit ⊕ Fin (N-1)) ⊕ Fin A)

def roleStates (d : ℕ) : Set (Role d) := Set.range (fun j : Fin 2 => Sum.inr (Sum.inl j))
def roleInterior (d : ℕ) : Set (Role d) := Set.range (fun j : Fin d => Sum.inr (Sum.inr j))
def poolStates (N A : ℕ) : Set (Pool N A) :=
  Set.range (fun j : Unit ⊕ Fin (N-1) => Sum.inr (Sum.inl j))

def rolePole (d : ℕ) (b : Bool) : Role d := Sum.inl b
def poolPole (N A : ℕ) (b : Bool) : Pool N A := Sum.inl b

structure Template (d : ℕ) where
  block : Block (roleStates d) (rolePole d false) (rolePole d true)
  roots_eq : block.roots=roleStates d
  interior_eq : block.interior=roleInterior d
  tests : Finset (Finset (Role d))
  tests_eq : block.tests=↑tests

variable {K : Type*} (size : K → ℕ)

def Slots {k : ℕ} (q : Fin k → K) := Σ i,Fin (size (q i))

instance {k : ℕ} (q : Fin k → K) : Fintype (Slots size q) := by
  unfold Slots; infer_instance

def slotEquiv {k : ℕ} (q : Fin k → K) : Slots size q ≃ Fin (interiorCount size q) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [Slots,interiorCount,Fintype.card_sigma])

def stateMap {k N : ℕ} (f : Fin k ↪ Fin (N-1)) : Fin (k+1) ↪ (Unit ⊕ Fin (N-1)) :=
  ActualWitnessPaths.stateMap f

def stateSlot {k N : ℕ} (f : Fin k ↪ Fin (N-1)) (i : Fin k) : Fin 2 ↪ (Unit ⊕ Fin (N-1)) :=
  ActualWitnessPaths.stateSlot f i

def blockMap {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    Role (size (q i)) ↪ Pool N A := by
  let a : Fin (size (q i)) ↪ Fin A :=
    ⟨fun j => f.2 (slotEquiv size q ⟨i,j⟩),by
      intro u v h
      have H := (slotEquiv size q).injective (f.2.injective h)
      cases H
      rfl⟩
  exact (Function.Embedding.refl Bool).sumMap ((stateSlot f.1 i).sumMap a)

theorem blockMap_pole {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) (b : Bool) :
    blockMap size q f i (rolePole _ b)=poolPole N A b := rfl

theorem blockMap_state {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) (j : Fin 2) :
    blockMap size q f i (Sum.inr (Sum.inl j))=Sum.inr (Sum.inl (stateSlot f.1 i j)) := rfl

theorem blockMap_interior {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k)
    (j : Fin (size (q i))) :
    blockMap size q f i (Sum.inr (Sum.inr j))=Sum.inr (Sum.inr (f.2 (slotEquiv size q ⟨i,j⟩))) := rfl

theorem blockMap_state_iff {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k)
    (v : Role (size (q i))) :
    blockMap size q f i v∈poolStates N A ↔ v∈roleStates _ := by
  rcases v with v|v
  · simp [blockMap,poolStates,roleStates,Function.Embedding.sumMap]
  · rcases v with v|v
    · simp [blockMap,poolStates,roleStates,Function.Embedding.sumMap]
    · simp [blockMap,poolStates,roleStates,Function.Embedding.sumMap]

theorem blockMap_interior_disjoint {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1)
    {i j : Fin k} (hij : i≠j) (a : Fin (size (q i))) (b : Fin (size (q j))) :
    blockMap size q f i (Sum.inr (Sum.inr a))≠blockMap size q f j (Sum.inr (Sum.inr b)) := by
  rw [blockMap_interior,blockMap_interior]
  intro h
  have hh := (slotEquiv size q).injective (f.2.injective (Sum.inr.inj (Sum.inr.inj h)))
  exact hij (congrArg Sigma.fst hh)

variable (T : ∀ h, Template (size h))

def blockTests {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    Finset (Finset (Pool N A)) :=
  (T (q i)).tests.image (fun t => t.map (blockMap size q f i))

theorem test_card_template {d : ℕ} (t : Template d) : t.tests.card=2*(1+d) := by
  have H : t.block.tests.ncard=t.tests.card := by rw [t.tests_eq,Set.ncard_coe_finset]
  have hV : (t.block.roots∪t.block.interior).ncard=2+d := by
    rw [t.roots_eq,t.interior_eq,Set.ncard_union_eq]
    · have h1 : (roleStates d).ncard=2 := by
        unfold roleStates
        rw [Set.ncard_range_of_injective]
        · simp
        · intro a b h; exact Sum.inl.inj (Sum.inr.inj h)
      have h2 : (roleInterior d).ncard=d := by
        unfold roleInterior
        rw [Set.ncard_range_of_injective]
        · simp
        · intro a b h; exact Sum.inr.inj (Sum.inr.inj h)
      rw [h1,h2]
    · apply Set.disjoint_left.mpr
      intro v hv hi
      obtain ⟨a,rfl⟩ := hv
      obtain ⟨b,hb⟩ := hi
      simp at hb
  rw [←H,t.block.balanced,hV]
  omega

theorem blockTests_card {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    (blockTests size T q f i).card=2*(1+size (q i)) := by
  rw [blockTests,card_image_of_injective _ (map_injective _)]
  exact test_card_template (T (q i))

/-- The actual labelled path block, including all original triangle tests. -/
def mappedBlock {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    Block (poolStates N A) (poolPole N A false) (poolPole N A true) :=
  (T (q i)).block.map (blockMap size q f i) (poolStates N A)
    (by
      rintro v ⟨u,hu,rfl⟩
      exact (blockMap_state_iff size q f i u).mpr ((T (q i)).roots_eq ▸ hu))
    (by
      apply Set.disjoint_left.mpr
      rintro v ⟨u,hu,rfl⟩ hv
      have hr := (blockMap_state_iff size q f i u).mp hv
      exact Set.disjoint_left.mp (T (q i)).block.interior_type hu hr)

theorem mappedBlock_roots {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    (mappedBlock size T q f i).roots=Set.range
      (fun a : Fin 2 => Sum.inr (Sum.inl (stateSlot f.1 i a))) := by
  change (blockMap size q f i) '' (T (q i)).block.roots=_
  rw [(T (q i)).roots_eq]
  unfold roleStates
  rw [←Set.range_comp]
  rfl

theorem mappedBlock_interior {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    (mappedBlock size T q f i).interior=Set.range
      (fun a : Fin (size (q i)) => Sum.inr (Sum.inr (f.2 (slotEquiv size q ⟨i,a⟩)))) := by
  change (blockMap size q f i) '' (T (q i)).block.interior=_
  rw [(T (q i)).interior_eq]
  unfold roleInterior
  rw [←Set.range_comp]
  rfl

theorem mappedBlock_tests {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) (i : Fin k) :
    (mappedBlock size T q f i).tests=(↑(blockTests size T q f i):Set (Finset (Pool N A))) := by
  change (fun t => t.map (blockMap size q f i)) '' (T (q i)).block.tests=_
  rw [(T (q i)).tests_eq,blockTests,Finset.coe_image]

theorem mappedBlock_interiors_disjoint {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) :
    Pairwise (Function.onFun Disjoint fun i => (mappedBlock size T q f i).interior) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change z∈(mappedBlock size T q f i).interior at hz
  change z∈(mappedBlock size T q f j).interior at hz'
  rw [mappedBlock_interior] at hz hz'
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := hz'
  have H := Sum.inr.inj (Sum.inr.inj (ha.trans hb.symm))
  have H' := (slotEquiv size q).injective (f.2.injective H)
  exact hij (congrArg Sigma.fst H')

theorem mappedBlock_roots_injective {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) :
    Function.Injective (fun i => (mappedBlock size T q f i).roots) := by
  intro i j h
  change (mappedBlock size T q f i).roots=(mappedBlock size T q f j).roots at h
  rw [mappedBlock_roots,mappedBlock_roots] at h
  have hi : Sum.inr (Sum.inl (stateSlot f.1 i 0))∈Set.range
      (fun a : Fin 2 => (Sum.inr (Sum.inl (stateSlot f.1 j a)):Pool N A)) :=
    h ▸ ⟨0,rfl⟩
  have hj : Sum.inr (Sum.inl (stateSlot f.1 j 0))∈Set.range
      (fun a : Fin 2 => (Sum.inr (Sum.inl (stateSlot f.1 i a)):Pool N A)) :=
    h.symm ▸ ⟨0,rfl⟩
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  have hu' : stateMap f.1 ⟨j.val+u.val,by omega⟩=stateMap f.1 ⟨i.val+0,by omega⟩ :=
    Sum.inl.inj (Sum.inr.inj hu)
  have hv' : stateMap f.1 ⟨i.val+v.val,by omega⟩=stateMap f.1 ⟨j.val+0,by omega⟩ :=
    Sum.inl.inj (Sum.inr.inj hv)
  have h1 := congrArg Fin.val ((stateMap f.1).injective hu')
  have h2 := congrArg Fin.val ((stateMap f.1).injective hv')
  change j.val+u.val=i.val+0 at h1
  change i.val+v.val=j.val+0 at h2
  exact Fin.ext (by omega)

theorem blockTests_disjoint {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) :
    Pairwise (Function.onFun Disjoint fun i => blockTests size T q f i) := by
  have H := LMWitnessForest.disjoint_tests (mappedBlock size T q f)
    (mappedBlock_interiors_disjoint size T q f) (mappedBlock_roots_injective size T q f)
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro t ht hj
  have ht' : t∈(mappedBlock size T q f i).tests := by rw [mappedBlock_tests]; exact ht
  have hj' : t∈(mappedBlock size T q f j).tests := by rw [mappedBlock_tests]; exact hj
  exact Set.disjoint_left.mp (H hij) ht' hj'

def candidateTests {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) :
    Finset (Finset (Pool N A)) :=
  (univ : Finset (Fin k)).biUnion (blockTests size T q f)

theorem candidateTests_card {k N A : ℕ} (q : Fin k → K) (f : Labellings size q N A 1) :
    (candidateTests size T q f).card=testCount size q := by
  unfold candidateTests testCount interiorCount
  rw [card_biUnion (fun i _ j _ h => blockTests_disjoint size T q f h)]
  rw [sum_congr rfl (fun i _ => blockTests_card size T q f i),←mul_sum,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

section Moment
variable [Fintype K]
abbrev Candidates (k N A : ℕ) := Σ q : Fin k → K,Labellings size q N A 1

def pathTests {k N A : ℕ} (f : Candidates size k N A) : Finset (Finset (Pool N A)) :=
  candidateTests size T f.1 f.2

theorem actual_path_first_moment (k N A : ℕ) (p : unitInterval) :
    (∫ ω, UpperPathMoments.pathCount (pathTests size T (k:=k) (N:=N) (A:=A)) ω
      ∂(setBernoulli Set.univ p)) =
      ∑ q : Fin k → K,leadingWeight size q N A 1 p := by
  classical
  unfold UpperPathMoments.pathCount
  rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun q _ => UpperPathMoments.testEvent_measurable _)]
  have h (f : Candidates size k N A) :
      (setBernoulli Set.univ p).real (testEvent (pathTests size T f))=(p:ℝ)^testCount size f.1 := by
    rw [real_testEvent Set.univ p (pathTests size T f) (Set.subset_univ _),pathTests,candidateTests_card]
  simp_rw [h]
  calc
    _ = ∑ q : Fin k → K, ∑ _f : Labellings size q N A 1,(p:ℝ)^testCount size q :=
      Fintype.sum_sigma' (fun q (_ : Labellings size q N A 1) => (p:ℝ)^testCount size q)
    _ = _ := by
      apply sum_congr rfl
      intro q _
      simp [leadingWeight,nsmul_eq_mul]

theorem actual_path_first_moment_tendsto (k : ℕ)
    (N A : ℕ → ℕ) (p : ℕ → unitInterval) (s y : ℝ)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (hA : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hp : Filter.Tendsto (fun n => (p n:ℝ)) Filter.atTop (𝓝 0))
    (hNp : Filter.Tendsto (fun n => (N n:ℝ)*(p n:ℝ)^2) Filter.atTop (𝓝 s))
    (hAp : Filter.Tendsto (fun n => (A n:ℝ)*(p n:ℝ)^2) Filter.atTop (𝓝 y)) :
    Filter.Tendsto (fun n => ∫ ω,UpperPathMoments.pathCount
      (pathTests size T (k:=k) (N:=N n) (A:=A n)) ω ∂(setBernoulli Set.univ (p n)))
      Filter.atTop (𝓝 (lambda size s y^k)) := by
  simp_rw [actual_path_first_moment]
  exact total_leading_limit size k N A (fun n => (p n:ℝ)) s y 1 hN hA hp hNp hAp
end Moment
end RandomThresholds.LMActualPaths
