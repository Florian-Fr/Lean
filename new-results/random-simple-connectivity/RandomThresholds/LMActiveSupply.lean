import RandomThresholds.LMRootActiveLimit
import RandomThresholds.LMFiniteCatalogue
import RandomThresholds.RootClassBridge
open Finset Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Classical
noncomputable section
namespace RandomThresholds.LMActiveSupply
open LMActualPaths LMWitnessCounting LMRootRelabel UpperPathMoments LMColumnSupply LMSprinkleGraph
open RootRelabel (rootStateEquiv rootStateEquiv_root)
def candidateStateMap {K : Type*} (size : K → ℕ) {k m A : ℕ}
    (r : Fin (m+1)) (f : Candidates size k (m+1) A) : Fin (k+1) ↪ Fin (m+1) :=
  (stateMap f.2.1).trans (rootStateEquiv r).toEmbedding

@[simp] theorem candidateStateMap_zero {K : Type*} (size : K → ℕ) {k m A : ℕ}
    (r : Fin (m+1)) (f : Candidates size k (m+1) A) :
    candidateStateMap size r f 0 = r := by
  change rootStateEquiv r (Sum.inl ()) = r
  simp

/-- Every required block test is present in the full rooted path event. -/
theorem rootTests_block_present {K : Type*} [Fintype K] (size : K → ℕ)
    (T : ∀ h, Template (size h)) {k m A : ℕ} (r : Fin (m+1))
    (f : Candidates size k (m+1) A) (ω : Set (Finset (FullPool m A)))
    (h : ∀ e ∈ rootTests size T r f, e ∈ ω)
    (j : Fin k) (e : Finset (Pool (m+1) A)) (he : e ∈ blockTests size T f.1 f.2 j) :
    Finset.image (rootPoolEquiv r) e ∈ ω := by
  apply h
  unfold rootTests pathTests candidateTests
  exact mem_image.mpr ⟨e,mem_biUnion.mpr ⟨j,mem_univ _,he⟩,rfl⟩

/-- A positive actual path count gives a large fiber of the state-class
map whenever each actual block witness identifies its two endpoint classes.
The implication is quantified per block, not assumed for entire paths. -/
theorem rootCount_positive_large_class {K : Type*} [Fintype K] (size : K → ℕ)
    (T : ∀ h, Template (size h)) {k m A : ℕ}
    (r : Fin (m+1)) (ω : Set (Finset (FullPool m A)))
    {X : Type*} (cls : Fin (m+1) → X)
    (hSound : ∀ (f : Candidates size k (m+1) A) (j : Fin k),
      (∀ e ∈ blockTests size T f.1 f.2 j, Finset.image (rootPoolEquiv r) e ∈ ω) →
      cls (candidateStateMap size r f j.castSucc) = cls (candidateStateMap size r f j.succ))
    (hpos : 0 < rootCount size T (k:=k) r ω) :
    k+1 ≤ (univ.filter (fun x => cls x = cls r)).card := by
  obtain ⟨f,hf⟩ := positive_pathCount_exists (rootTests size T (k:=k) r) ω hpos
  have hstep (j : Fin k) : cls (candidateStateMap size r f j.castSucc) =
      cls (candidateStateMap size r f j.succ) :=
    hSound f j (fun e he => rootTests_block_present size T r f ω hf j e he)
  have hall : ∀ j : Fin (k+1), cls (candidateStateMap size r f j) = cls r := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => exact (hstep j).symm.trans ih
  have hsubset : univ.image (candidateStateMap size r f) ⊆ univ.filter (fun x => cls x = cls r) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,hall j⟩
  have h := card_le_card hsubset
  rw [card_image_of_injective _ (candidateStateMap size r f).injective,card_univ,Fintype.card_fin] at h
  exact h

/-- Exact mass of active roots is covered by the large class blocks. -/
theorem rootCount_active_mass {K : Type*} [Fintype K] (size : K → ℕ)
    (T : ∀ h, Template (size h)) {k m A : ℕ}
    (ω : Set (Finset (FullPool m A))) {X : Type*} (cls : Fin (m+1) → X)
    (hSound : ∀ (r : Fin (m+1)) (f : Candidates size k (m+1) A) (j : Fin k),
      (∀ e ∈ blockTests size T f.1 f.2 j, Finset.image (rootPoolEquiv r) e ∈ ω) →
      cls (candidateStateMap size r f j.castSucc) = cls (candidateStateMap size r f j.succ)) :
    (univ.filter (fun r => 0 < rootCount size T (k:=k) r ω)).card ≤
      (mergeUnion (largeReachableBlocks (sameClassGraph cls) univ (k+1))).card := by
  apply card_le_card
  apply active_roots_in_large_blocks
  intro r hr
  exact rootCount_positive_large_class size T r ω cls (hSound r) (mem_filter.mp hr).2



open PlanarEnumeration LMFiniteCatalogue
noncomputable local instance (d : ℕ) : Fintype (LMType d) := Fintype.ofFinite _

def validTriangles (n : ℕ) : Set (Finset (Fin n)) := {t | t.card=3}

def stateLabels {m A n : ℕ} (e : FullPool m A ↪ Fin n) : Fin (m+1)↪Fin n :=
  ⟨fun z => e (Sum.inr (Sum.inl z)),fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))⟩

def pullTests {m A n : ℕ} (e : FullPool m A ↪ Fin n) (Ω : Set (Finset (Fin n))) :
    Set (Finset (FullPool m A)) := (fun t => t.map e) ⁻¹' Ω

theorem actual_block_sound {m A n L k : ℕ} (e : FullPool m A↪Fin n)
    (r x : Fin n) (hr : e (Sum.inl false)=r) (hx : e (Sum.inl true)=x)
    (Ω : Set (Finset (Fin n))) (z : Fin (m+1))
    (f : Candidates (size (L:=L)) k (m+1) A) (j : Fin k)
    (h : ∀ t∈blockTests size template f.1 f.2 j,
      t.image (rootPoolEquiv z)∈pullTests e Ω) :
    twoEdge (Ω∩validTriangles n) r (stateLabels e (candidateStateMap size z f j.castSucc)) x =
      twoEdge (Ω∩validTriangles n) r (stateLabels e (candidateStateMap size z f j.succ)) x := by
  let a := (blockMap size f.1 f.2 j).trans (rootPoolEquiv z).toEmbedding |>.trans e
  let Y := Ω∩validTriangles n
  have hY : ∀ t∈(template (f.1 j)).tests,t.map a∈Y := by
    intro t ht
    have h1 : t.map (blockMap size f.1 f.2 j)∈blockTests size template f.1 f.2 j :=
      mem_image.mpr ⟨t,ht,rfl⟩
    have htΩ := h _ h1
    change ((t.map (blockMap size f.1 f.2 j)).image (rootPoolEquiv z)).map e∈Ω at htΩ
    have hcard : t.card=3 :=
      (template (f.1 j)).block.test_card t (by rw [(template (f.1 j)).tests_eq]; exact ht)
    refine ⟨?_,by simpa [validTriangles] using hcard⟩
    simpa [a,Finset.map_map,Finset.map_eq_image,Finset.image_image,Function.comp_assoc] using htΩ
  have H := lmActualTemplate_sound (f.1 j).2 Y.toFinset a
    (fun t ht => Set.mem_toFinset.mpr (hY t ht))
  have h0 : a (rolePole _ false)=r := hr
  have h1 : a (rolePole _ true)=x := hx
  have h2 : a (Sum.inr (Sum.inl 0))=stateLabels e (candidateStateMap size z f j.castSucc) := by
    rfl
  have h3 : a (Sum.inr (Sum.inl 1))=stateLabels e (candidateStateMap size z f j.succ) := by
    rfl
  change twoEdge (↑Y.toFinset) (a (rolePole (size (f.1 j)) false)) (a (Sum.inr (Sum.inl 0))) (a (rolePole (size (f.1 j)) true)) = twoEdge (↑Y.toFinset) (a (rolePole (size (f.1 j)) false)) (a (Sum.inr (Sum.inl 1))) (a (rolePole (size (f.1 j)) true)) at H
  rw [h0,h1,h2,h3] at H
  have hYeq : (↑Y.toFinset : Set (Finset (Fin n))) = Y := by ext t; exact Set.mem_toFinset
  rw [hYeq] at H
  exact H

theorem blockSupply_of_active {m A n L k M : ℕ} (e : FullPool m A↪Fin n)
    (r x : Fin n) (hr : e (Sum.inl false)=r) (hx : e (Sum.inl true)=x)
    (Ω : Set (Finset (Fin n)))
    (hm : M≤(univ.filter (fun z : Fin (m+1) =>
      0<rootCount (size (L:=L)) template (k:=k) z (pullTests e Ω))).card) :
    blockSupply (Ω∩validTriangles n) r x M k := by
  let Y := Ω∩validTriangles n
  let cls (z : Fin (m+1)) := twoEdge Y r (stateLabels e z) x
  let G := sameClassGraph cls
  let F := largeReachableBlocks G univ (k+1)
  have hm' := rootCount_active_mass (size (L:=L)) template (k:=k) (pullTests e Ω) cls
    (fun z f j h => actual_block_sound e r x hr hx Ω z f j h)
  refine ⟨m+1,stateLabels e,G,F,?_,?_,?_,largeReachableBlocks_disjoint _ _ _,hm.trans hm',?_,?_⟩
  · intro z h
    have he := e.injective (hr.trans h)
    cases he
  · intro z h
    have he := e.injective (hx.trans h)
    cases he
  · intro z w h
    exact h.2
  · intro B hB
    have h := (mem_filter.mp hB).2
    omega
  · intro B hB z hz w hw
    exact largeReachableBlocks_conn _ _ _ B hB z hz w hw


theorem exists_pool_embedding {m A n : ℕ} (hcard : m+A+3≤n)
    (r x : Fin n) (hrx : x≠r) : ∃ e : FullPool m A↪Fin n,
      e (Sum.inl false)=r ∧ e (Sum.inl true)=x := by
  have h : Fintype.card (FullPool m A)≤Fintype.card (Fin n) := by
    simp [FullPool]
    omega
  let e : FullPool m A ↪ Fin n := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa using h))
  let e1 := e.trans (Equiv.swap (e (Sum.inl false)) r).toEmbedding
  have h1 : e1 (Sum.inl false)=r := by simp [e1]
  have h2 : e1 (Sum.inl true)≠r := by
    intro he
    have hbad := e1.injective (he.trans h1.symm)
    cases hbad
  let e2 := e1.trans (Equiv.swap (e1 (Sum.inl true)) x).toEmbedding
  refine ⟨e2,?_,?_⟩
  · simp [e2,h1,Equiv.swap_apply_of_ne_of_ne h2.symm hrx.symm]
  · simp [e2]

theorem active_failure_transfer {m A n L k M : ℕ} (e : FullPool m A↪Fin n)
    (r x : Fin n) (hr : e (Sum.inl false)=r) (hx : e (Sum.inl true)=x)
    (p : unitInterval) :
    (lmLaw n p).real {Y | ¬blockSupply Y r x M k} ≤
      (setBernoulli Set.univ p).real {ω : Set (Finset (FullPool m A)) |
        (univ.filter (fun z : Fin (m+1) => 0<rootCount (size (L:=L)) template (k:=k) z ω)).card < M} := by
  let μ := setBernoulli (Set.univ : Set (Finset (Fin n))) p
  let E := {Y : Set (Finset (Fin n)) | ¬blockSupply Y r x M k}
  let B := {ω : Set (Finset (FullPool m A)) |
      (univ.filter (fun z : Fin (m+1) => 0<rootCount (size (L:=L)) template (k:=k) z ω)).card < M}
  have hμ : μ.map (fun Ω => Ω∩validTriangles n)=lmLaw n p := by
    unfold μ
    rw [map_inter_setBernoulli,Set.univ_inter]
    rfl
  have hν : μ.map (pullTests e)=setBernoulli Set.univ p := by
    unfold μ pullTests
    rw [map_preimage_setBernoulli_of_injective (Finset.map_injective e),Set.preimage_univ]
  change (lmLaw n p).real E ≤ (setBernoulli Set.univ p).real B
  rw [←hμ,←hν]
  simp only [measureReal_def]
  unfold pullTests
  rw [Measure.map_apply (measurable_inter_const _) (.of_discrete),
    Measure.map_apply (measurable_preimage_set _) (.of_discrete)]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono
  intro Ω hΩ
  by_contra hbad
  have hgood : M≤(univ.filter (fun z : Fin (m+1) =>
      0<rootCount (size (L:=L)) template (k:=k) z (pullTests e Ω))).card :=
    Nat.le_of_not_gt hbad
  exact hΩ (blockSupply_of_active e r x hr hx Ω hgood)

end RandomThresholds.LMActiveSupply
