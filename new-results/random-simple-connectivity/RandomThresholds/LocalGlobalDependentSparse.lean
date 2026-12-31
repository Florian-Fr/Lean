import RandomThresholds.LocalGlobalCrudeSparseProbability
import RandomThresholds.CandidateSystems

/-! Crude chart sparsity needs no delicate atlas encoding. Enumerate
ordered genuine candidate-class tuples; after checking their
disjointness and internal tests, enumerate all m distinct crossing
tests on their actual union. These dependent top choices are charged
only once. Invalid tuples are discarded before probability products
are taken. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds
variable {V ι κ Ω : Type*} [DecidableEq V] [DecidableEq ι]

def sparseTupleLabels {q : ℕ} (C : κ→TestedCandidate V ι) (x : Fin q→κ) : Finset V :=
  univ.biUnion (fun i => (C (x i)).labels)

def sparseTupleValid {q : ℕ} (D : Finset ι) (support : ι→Finset V)
    (C : κ→TestedCandidate V ι) (v0 : ℕ) (x : Fin q→κ) : Prop :=
  (∀ i, (C (x i)).labels.card≤v0) ∧
  (∀ i, (C (x i)).Internal support) ∧
  (Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C (x i)).labels) ∧
  (∀ i, (C (x i)).tests⊆D)

open Classical in
def sparseValidTuples {q : ℕ} (D : Finset ι) (support : ι→Finset V)
    (F : Finset κ) (C : κ→TestedCandidate V ι) (v0 : ℕ) : Finset (Fin q→κ) :=
  (Fintype.piFinset (fun _ => F)).filter (sparseTupleValid D support C v0)

open Classical in
def sparseCrossingUniverse {q : ℕ} (D : Finset ι) (support : ι→Finset V)
    (C : κ→TestedCandidate V ι) (x : Fin q→κ) : Finset ι :=
  D.filter (fun t => support t⊆sparseTupleLabels C x ∧ ∀ i, ¬support t⊆(C (x i)).labels)

def sparseTupleEvent {q : ℕ} (D : Finset ι) (support : ι→Finset V)
    (F : Finset κ) (C : κ→TestedCandidate V ι) (v0 m : ℕ) (A : Finset ι→Set Ω) :=
  ⋃ x∈sparseValidTuples (q:=q) D support F C v0,
    ⋃ top∈(sparseCrossingUniverse D support C x).powersetCard m,
      A (mergeCandidate (fun i => C (x i)) top).tests

theorem sparseTupleLabels_card {q : ℕ} (C : κ→TestedCandidate V ι)
    (x : Fin q→κ) (v0 : ℕ) (h : ∀ i, (C (x i)).labels.card≤v0) :
    (sparseTupleLabels C x).card≤q*v0 := by
  unfold sparseTupleLabels
  calc
    _ ≤ ∑ i : Fin q, (C (x i)).labels.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin q, v0 := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem sparseCrossingUniverse_card {q : ℕ} (D : Finset ι) (support : ι→Finset V)
    (C : κ→TestedCandidate V ι) (x : Fin q→κ) (k Vcap : ℕ)
    (hcard : (sparseTupleLabels C x).card≤Vcap)
    (hinj : Set.InjOn support (↑D : Set ι)) (hk : ∀ t∈D,(support t).card=k) :
    (sparseCrossingUniverse D support C x).card≤Vcap^k := by
  classical
  let U := sparseCrossingUniverse D support C x
  have hsub : U.image support⊆(sparseTupleLabels C x).powersetCard k := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
    have h := mem_filter.mp ht
    exact mem_powersetCard.mpr ⟨h.2.1,hk t h.1⟩
  calc
    _ = (U.image support).card := (Finset.card_image_of_injOn (fun a ha b hb he =>
      hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 he)).symm
    _ ≤ ((sparseTupleLabels C x).powersetCard k).card := card_le_card hsub
    _ ≤ Vcap^k := by rw [card_powersetCard]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hcard _)

/-- The actual finite dependent tuple event has a bound using only
the total child weight and the size of its original role universe.
The probability space may be the direct graph law or a Bernoulli
set of original tests. -/
theorem sparseTupleEvent_bound {q : ℕ} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : unitInterval) (D : Finset ι) (support : ι→Finset V)
    (F : Finset κ) (C : κ→TestedCandidate V ι) (v0 k Vcap m : ℕ)
    (A : Finset ι→Set Ω)
    (hμ : ∀ T : Finset ι, T⊆D → μ.real (A T)=(p:ℝ)^T.card)
    (hV : q*v0≤Vcap) (hk0 : 0<k)
    (hinj : Set.InjOn support (↑D : Set ι)) (hk : ∀ t∈D,(support t).card=k) :
    μ.real (sparseTupleEvent (q:=q) D support F C v0 m A)≤
      (Vcap:ℝ)^(k*m)*(p:ℝ)^m*(∑ y∈F,(p:ℝ)^(C y).tests.card)^q := by
  classical
  let U := sparseValidTuples (q:=q) D support F C v0
  let weight (x : Fin q→κ) := ∏ i,(p:ℝ)^(C (x i)).tests.card
  have hsupp (t : ι) (ht : t∈D) : (support t).Nonempty :=
    Finset.card_pos.mp (by rw [hk t ht]; exact hk0)
  have hpoint (x : Fin q→κ) (hx : x∈U) :
      μ.real (⋃ top∈(sparseCrossingUniverse D support C x).powersetCard m,
        A (mergeCandidate (fun i => C (x i)) top).tests)≤
        (Vcap:ℝ)^(k*m)*(p:ℝ)^m*weight x := by
    have hv := (mem_filter.mp hx).2
    let W := sparseCrossingUniverse D support C x
    have hcap : W.card≤Vcap^k := sparseCrossingUniverse_card D support C x k Vcap
      ((sparseTupleLabels_card C x v0 hv.1).trans hV) hinj hk
    have htopcount := crude_test_system_card W Vcap k m hcap
    have htop (top : Finset ι) (ht : top∈W.powersetCard m) :
        μ.real (A (mergeCandidate (fun i => C (x i)) top).tests)=(p:ℝ)^m*weight x := by
      have hsub := (mem_powersetCard.mp ht).1
      have hD : top⊆D := hsub.trans (filter_subset _ _)
      have hcross : ∀ t∈top, ∀ i, ¬support t⊆(C (x i)).labels :=
        fun t ht i => (mem_filter.mp (hsub ht)).2.2 i
      have hU : (mergeCandidate (fun i => C (x i)) top).tests⊆D := by
        intro t ht
        rcases mem_union.mp ht with ht | ht
        · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
          exact hv.2.2.2 i hi
        · exact hD ht
      have hprob := mergeCandidate_probability support (↑D : Set ι) hsupp p
        (fun i => C (x i)) top hv.2.1 hv.2.2.1 hcross
          (fun i => hv.2.2.2 i) hD
      rw [real_testEvent (↑D : Set ι) p _ hU, (mem_powersetCard.mp ht).2] at hprob
      exact (hμ _ hU).trans hprob
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ = ∑ _top∈W.powersetCard m, (p:ℝ)^m*weight x := sum_congr rfl htop
      _ = ((W.powersetCard m).card:ℝ)*((p:ℝ)^m*weight x) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast htopcount)
          (mul_nonneg (pow_nonneg p.2.1 _) (Finset.prod_nonneg fun _ _ => pow_nonneg p.2.1 _))
  have hsum : ∑ x∈U, weight x ≤ (∑ y∈F,(p:ℝ)^(C y).tests.card)^q := by
    calc
      _ ≤ ∑ x∈Fintype.piFinset (fun _ : Fin q => F), weight x :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => by
          dsimp [weight]
          exact Finset.prod_nonneg fun _ _ => pow_nonneg p.2.1 _)
      _ = ∏ i : Fin q, ∑ y∈F,(p:ℝ)^(C y).tests.card :=
        (Finset.prod_univ_sum (fun _ : Fin q => F) (fun _ y => (p:ℝ)^(C y).tests.card)).symm
      _ = _ := by simp
  unfold sparseTupleEvent
  calc
    _ ≤ ∑ x∈U, μ.real (⋃ top∈(sparseCrossingUniverse D support C x).powersetCard m,
          A (mergeCandidate (fun i => C (x i)) top).tests) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x∈U, (Vcap:ℝ)^(k*m)*(p:ℝ)^m*weight x := sum_le_sum hpoint
    _ = (Vcap:ℝ)^(k*m)*(p:ℝ)^m*(∑ x∈U,weight x) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) (pow_nonneg p.2.1 _))

/-- Membership of an actual valid tuple and a distinct crossing test
family in the dependent event. This is the precise coverage connector
for an adaptive terminal partition and a sparse-chart violation. -/
theorem sparseTupleEvent_mem {q : ℕ} (D : Finset ι) (support : ι→Finset V)
    (F : Finset κ) (C : κ→TestedCandidate V ι) (v0 m : ℕ) (A : Finset ι→Set Ω)
    (x : Fin q→κ) (hx : ∀ i, x i∈F) (hv : sparseTupleValid D support C v0 x)
    (top : Finset ι) (ht : top⊆sparseCrossingUniverse D support C x) (hm : top.card=m)
    {ω : Ω} (hω : ω∈A (mergeCandidate (fun i => C (x i)) top).tests) :
    ω∈sparseTupleEvent (q:=q) D support F C v0 m A := by
  classical
  have hx' : x∈sparseValidTuples D support F C v0 :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx,hv⟩
  exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx',
    Set.mem_iUnion.mpr ⟨top,Set.mem_iUnion.mpr ⟨mem_powersetCard.mpr ⟨ht,hm⟩,hω⟩⟩⟩⟩

/-- Uniform sparse-tuple exclusion after summing the actual class
weights, not counting arbitrary unions of original labels. -/
theorem sparseTupleEvents_vanish {ι κ Ω : ℕ→Type*}
    [∀ n, DecidableEq (ι n)] [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (D : ∀ n, Finset (ι n))
    (support : ∀ n, ι n→Finset (Fin n)) (F : ∀ n, Finset (κ n))
    (C : ∀ n, κ n→TestedCandidate (Fin n) (ι n))
    (A : ∀ n, Finset (ι n)→Set (Ω n))
    (a t k : ℕ) (ha : 0<a) (ht : a<t) (hk0 : 0<k)
    (c C0 : ℝ) (hc : 0≤c) (hc1 : c≤1) (hC0 : 0≤C0)
    (hμ : ∀ᶠ n in atTop, ∀ T⊆D n,
      (μ n).real (A n T)=(scaledParam a c n:ℝ)^T.card)
    (hinj : ∀ᶠ n in atTop, Set.InjOn (support n) (↑(D n) : Set (ι n)))
    (hcard : ∀ᶠ n in atTop, ∀ v∈D n,(support n v).card=k)
    (hmass : ∀ᶠ n in atTop, (∑ y∈F n,(scaledParam a c n:ℝ)^(C n y).tests.card)≤2*(n:ℝ)) :
    Tendsto (fun n : ℕ => (μ n).real
      (⋃ q∈range (LocalGlobal.localChartCutoff n),
        sparseTupleEvent (q:=q+1) (D n) (support n) (F n) (C n)
          ⌈C0*Real.log (n:ℝ)⌉₊ (t*(q+1)) (A n))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (crudeSparseSum_tends_zero a t k ha ht c C0 hc hC0 LocalGlobal.localChartCutoff)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hμ,hinj,hcard,hmass,eventually_ge_atTop 1] with n hμn hinjn hcardn hmassn hn
  unfold crudeSparseSum
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_)
  intro q hq
  have hV : (q+1)*⌈C0*Real.log (n:ℝ)⌉₊ ≤ crudeRoleCap C0 n := by
    unfold crudeRoleCap
    exact Nat.mul_le_mul_right _ (mem_range.mp hq)
  have hb := sparseTupleEvent_bound (q:=q+1) (μ n) (scaledParam a c n) (D n)
    (support n) (F n) (C n) _ k (crudeRoleCap C0 n) (t*(q+1)) (A n)
    hμn hV hk0 hinjn hcardn
  refine hb.trans ?_
  rw [← crudeSparseBase_pow_eq_actual ha hn hc hc1]
  have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
    pow_nonneg (scaledParam a c n).property.1 _) hmassn (q+1)
  calc
    _ ≤ (crudeRoleCap C0 n:ℝ)^(k*(t*(q+1)))*(scaledParam a c n:ℝ)^(t*(q+1))*
          (2*(n:ℝ))^(q+1) := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (pow_nonneg (scaledParam a c n).property.1 _))
    _ = _ := by ring

/-- Enumerate the actual disjoint blocks and choose one actual
internal certificate for each. Any enough realized crossing tests
on these original labels gives an event witness. -/
theorem sparseTupleEvent_of_crossing {q m : ℕ}
    (D : Finset ι) (support : ι→Finset V) (F : Finset κ) (C : κ→TestedCandidate V ι)
    (v0 : ℕ) (B : Finset (Finset V)) (hBq : B.card=q)
    (hdisj : (↑B : Set (Finset V)).PairwiseDisjoint id)
    (hsmall : ∀ b∈B,b.card≤v0) (A : Finset ι→Set Ω)
    {ω : Ω}
    (hcover : ∀ b∈B, ∃ y∈F, (C y).labels=b ∧ (C y).Internal support ∧
      (C y).tests⊆D ∧ ω∈A (C y).tests)
    (top : Finset ι) (ht : top⊆D) (hm : m≤top.card)
    (hcross : ∀ t∈top, support t⊆mergeUnion B ∧ ∀ b∈B, ¬support t⊆b)
    (htop : ω∈A top)
    (hA : ∀ S T : Finset ι, S⊆T → ω∈A T → ω∈A S)
    (hUnion : ∀ S T : Finset ι, ω∈A S → ω∈A T → ω∈A (S∪T)) :
    ω∈sparseTupleEvent (q:=q) D support F C v0 m A := by
  classical
  -- Avoid a hidden ordering factor: only choose an enumeration to
  -- produce a witness in the already counted ordered tuple event.
  let e : Fin q ≃ B := Fintype.equivOfCardEq (by simp [hBq])
  choose x hx hxl hxi hxD hxA using (fun i : Fin q => hcover (e i).1 (e i).2)
  have hvalid : sparseTupleValid D support C v0 x := by
    refine ⟨fun i => (hxl i).symm ▸ hsmall (e i).1 (e i).2,hxi,?_,hxD⟩
    intro i _ j _ hij
    change Disjoint (C (x i)).labels (C (x j)).labels
    rw [hxl i,hxl j]
    exact hdisj (e i).2 (e j).2 (fun he => hij (e.injective (Subtype.ext he)))
  have hlabels : sparseTupleLabels C x=mergeUnion B := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨(e i).1,(e i).2,by simpa only [id_eq,← hxl i] using hi⟩
    · intro hv
      obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
      obtain ⟨i,hi⟩ := e.surjective ⟨b,hb⟩
      exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [hxl i,hi]; exact hv⟩
  obtain ⟨top',ht',hm'⟩ := Finset.exists_subset_card_eq hm
  have htop' : top'⊆sparseCrossingUniverse D support C x := by
    intro t ht''
    have ht0 := ht' ht''
    exact mem_filter.mpr ⟨ht ht0,hlabels.symm ▸ (hcross t ht0).1,
      fun i => by rw [hxl i]; exact (hcross t ht0).2 _ (e i).2⟩
  have hAll : ∀ I : Finset (Fin q), ω∈A (top'∪I.biUnion (fun i => (C (x i)).tests)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simpa using hA top' top ht' htop
    | insert i I hi ih =>
      rw [Finset.biUnion_insert,union_left_comm]
      rw [union_comm]
      exact hUnion _ _ ih (hxA i)
  have htot := hAll univ
  exact sparseTupleEvent_mem D support F C v0 m A x hx hvalid top' htop' hm'
    (by simpa [mergeCandidate,union_comm] using htot)

#print axioms sparseTupleEvents_vanish
#print axioms sparseTupleEvent_of_crossing
#print axioms sparseCrossingUniverse_card
#print axioms sparseTupleEvent_bound
#print axioms sparseTupleEvent_mem
end RandomThresholds
