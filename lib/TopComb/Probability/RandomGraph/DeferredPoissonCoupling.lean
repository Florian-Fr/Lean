module

public import TopComb.Probability.RandomGraph.DeferredAdaptiveCoupling

@[expose] public section

/-!
# Poisson domination of conditional count quantiles

Ordered finite observations retain the complete batch outcome. Only their count
is compared with Poisson offspring, using the very same independent address
uniform that samples the full observation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval Classical ENNReal NNReal

namespace TopComb.RandomGraph

section CountComparison

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Stochastic domination of the count of an ordered observation gives
pointwise domination by a common inverse CDF. The observation itself can
encode an arbitrary complete history update; only its count must be
monotone in the ordering. -/
theorem count_quantile_le_of_tail_bound (E : Set Ω) (hE : μ.real E ≠ 0)
    {m N : ℕ} (obs : Ω → Fin (m + 1)) (cnt : Fin (m + 1) → ℕ)
    (hcnt : Monotone cnt) (hN : ∀ j, cnt j ≤ N) (H : FiniteCountCDF N)
    (htail : ∀ k ≤ N,
      μ.real (E ∩ {x | k ≤ cnt (obs x)}) ≤ (1 - (H.cdf k : ℝ)) * μ.real E)
    (u : I) : cnt ((conditionalCountCDF μ E obs).quantile u) ≤ (H.quantile u).val := by
  let F := conditionalCountCDF μ E obs
  by_cases hu : u = 1
  · subst u
    simp only [FiniteCountCDF.quantile_one,Fin.val_last]
    exact hN _
  · let i := F.quantile u
    let j := H.quantile u
    by_contra! hbad
    change j.val < cnt i at hbad
    let k := j.val + 1
    have hk : k ≤ N := (Nat.succ_le_of_lt hbad).trans (hN _)
    have hH : u < H.cdf k := (H.quantile_lt_iff u hu k).mp (by
      change j.val < j.val + 1
      omega)
    have hinner : E ∩ {x | cnt (obs x) < k} ⊆ E ∩ {x | (obs x).val < i.val} := by
      rintro x ⟨hx,hc⟩
      refine ⟨hx,?_⟩
      change (obs x).val < i.val
      by_contra! h
      have hh : cnt i ≤ cnt (obs x) := hcnt (show i ≤ obs x from h)
      change cnt (obs x) < j.val + 1 at hc
      omega
    have hm := measureReal_mono (μ := μ) hinner (measure_ne_top _ _)
    let L := E ∩ {x | cnt (obs x) < k}
    let U := E ∩ {x | k ≤ cnt (obs x)}
    have hd : Disjoint L U := Set.disjoint_left.2 fun x hx hy =>
      (not_le_of_gt (show cnt (obs x) < k from hx.2)) (show k ≤ cnt (obs x) from hy.2)
    have he : L ∪ U = E := by
      ext x
      change (x ∈ E ∧ cnt (obs x) < k) ∨ (x ∈ E ∧ k ≤ cnt (obs x)) ↔ x ∈ E
      constructor
      · rintro (h | h); exact h.1; exact h.1
      · intro h
        rcases lt_or_ge (cnt (obs x)) k with hlt | hle
        · exact Or.inl ⟨h,hlt⟩
        · exact Or.inr ⟨h,hle⟩
    have hsum := measureReal_union (μ := μ) hd (Set.to_countable U).measurableSet
    rw [he] at hsum
    have hle : (H.cdf k : ℝ) * μ.real E ≤ μ.real L := by
      have htail' := htail k hk
      change μ.real U ≤ _ at htail'
      nlinarith
    have hCDF : H.cdf k ≤ F.cdf i.val := by
      have hpos : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hE)
      change (H.cdf k : ℝ) ≤ (F.cdf i.val : ℝ)
      change (H.cdf k : ℝ) ≤ ((conditionalCountCDF μ E obs).cdf i.val : ℝ)
      simp only [conditionalCountCDF,dite_eq_right hE,Subtype.coe_mk]
      exact (le_div_iff₀ hpos).mpr (hle.trans hm)
    have hF : F.cdf i.val ≤ u := le_of_not_gt (fun h =>
      (Nat.lt_irrefl i.val) ((F.quantile_lt_iff u hu i.val).mpr h))
    exact (not_lt_of_ge (hCDF.trans hF)) hH

end CountComparison

/-- The capped Poisson count, on precisely the finite range required for
dominating a bounded batch. -/
def cappedPoissonOutcome (N : ℕ) (m : ℕ) : Fin (N + 1) :=
  ⟨min m N, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- CDF of the actual capped Poisson distribution. -/
def poissonCountCDF (a : ℝ≥0) (N : ℕ) : FiniteCountCDF N :=
  conditionalCountCDF (poissonMeasure a) univ (cappedPoissonOutcome N)

/-- Below the cap, the CDF of a capped Poisson is the original CDF. -/
theorem poissonCountCDF_eq (a : ℝ≥0) {N k : ℕ} (hk : k ≤ N) :
    ((poissonCountCDF a N).cdf k : ℝ) = (poissonMeasure a).real {m : ℕ | m < k} := by
  have h1 : (poissonMeasure a).real univ = 1 := by simp [measureReal_def]
  simp only [poissonCountCDF,conditionalCountCDF,h1,one_ne_zero,Set.univ_inter,div_one]
  simp only [dite_false,Subtype.coe_mk]
  congr 1
  ext m
  change min m N < k ↔ m < k
  omega

/-- The complementary CDF is the actual Poisson tail. -/
theorem one_sub_poissonCountCDF (a : ℝ≥0) {N k : ℕ} (hk : k ≤ N) :
    1 - ((poissonCountCDF a N).cdf k : ℝ) = (poissonMeasure a).real {m : ℕ | k ≤ m} := by
  rw [poissonCountCDF_eq a hk]
  let L := {m : ℕ | m < k}
  let U := {m : ℕ | k ≤ m}
  have hd : Disjoint L U := Set.disjoint_left.2 fun m hm hm' =>
    (not_le_of_gt (show m < k from hm)) (show k ≤ m from hm')
  have hw : L ∪ U = univ := by
    ext m
    change (m < k ∨ k ≤ m) ↔ True
    exact iff_of_true (lt_or_ge _ _) trivial
  have he := measureReal_union (μ := poissonMeasure a) hd (Set.to_countable U).measurableSet
  rw [hw] at he
  have h1 : (poissonMeasure a).real univ = 1 := by simp [measureReal_def]
  rw [h1] at he
  exact (sub_eq_iff_eq_add).mpr (by linarith)

/-- Using a common address uniform, domination by the actual Poisson tail
gives a pathwise comparison with a capped Poisson outcome. -/
theorem count_quantile_le_poisson_of_tail {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : Set Ω) (hE : μ.real E ≠ 0) {m N : ℕ}
    (obs : Ω → Fin (m + 1)) (cnt : Fin (m + 1) → ℕ)
    (hcnt : Monotone cnt) (hN : ∀ j, cnt j ≤ N) (a : ℝ≥0)
    (htail : ∀ k ≤ N, μ.real (E ∩ {x | k ≤ cnt (obs x)}) ≤
      (poissonMeasure a).real {m : ℕ | k ≤ m} * μ.real E)
    (u : I) :
    cnt ((conditionalCountCDF μ E obs).quantile u) ≤ ((poissonCountCDF a N).quantile u).val := by
  apply count_quantile_le_of_tail_bound μ E hE obs cnt hcnt hN (poissonCountCDF a N) _ u
  intro k hk
  rw [one_sub_poissonCountCDF a hk]
  exact htail k hk

/-- The one-coordinate probability is exactly the capped Poisson mass. -/
theorem poisson_quantile_cell_law (a : ℝ≥0) (N : ℕ) (j : Fin (N + 1)) :
    (volume : Measure I).real ((poissonCountCDF a N).cell j) =
      (poissonMeasure a).real {m : ℕ | cappedPoissonOutcome N m = j} := by
  have h := real_volume_conditional_cell_mul (poissonMeasure a)
    univ (cappedPoissonOutcome N) j
  have h1 : (poissonMeasure a).real univ = 1 := by simp [measureReal_def]
  simpa only [poissonCountCDF,h1,mul_one,Set.univ_inter] using h

/-- The joint point masses of the upper counts at independent addresses
are those of iid capped Poisson random variables. -/
theorem poisson_address_joint_law {A : Type*} [Fintype A] (a : ℝ≥0) (N : ℕ)
    (z : A → Fin (N + 1)) :
    (AdaptiveCountTree.addressMeasure (A := A)).real
      {u | (fun j => (poissonCountCDF a N).quantile (u j)) = z} =
        ∏ j, (poissonMeasure a).real {m : ℕ | cappedPoissonOutcome N m = z j} := by
  have hset : {u : A → I | (fun j => (poissonCountCDF a N).quantile (u j)) = z} =
      Set.univ.pi (fun j => (poissonCountCDF a N).cell (z j)) := by
    ext u
    simp only [mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies,funext_iff,
      FiniteCountCDF.quantile_eq_iff_mem_cell]
  rw [hset,AdaptiveCountTree.addressMeasure_real_rectangle _ (fun j =>
    (poissonCountCDF a N).measurableSet_cell (z j))]
  simp_rw [poisson_quantile_cell_law]

/-- Sum over the fibers of a finite-valued map, restricted to a fixed event.
No independence is needed for this identity. -/
theorem real_finite_fiber_sum {X B : Type*} [MeasurableSpace X] [Fintype B]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → B) (E : Set X) (U : Set B)
    (hm : ∀ b, MeasurableSet {x | x ∈ E ∧ f x = b}) :
    μ.real {x | x ∈ E ∧ f x ∈ U} =
      ∑ b ∈ U.toFinite.toFinset, μ.real {x | x ∈ E ∧ f x = b} := by
  let V := U.toFinite.toFinset
  let s : B → Set X := fun b => {x | x ∈ E ∧ f x = b}
  have he : {x | x ∈ E ∧ f x ∈ U} = ⋃ b ∈ V, s b := by
    ext x
    simp [V,s]
  rw [he]
  apply measureReal_biUnion_finset
  · intro b hb c hc hbc
    exact Set.disjoint_left.mpr fun x hx hy => hbc (hx.2.symm.trans hy.2)
  · exact fun b _ => hm b
  · exact fun b _ => measure_ne_top _ _

/-- Actual independent Poisson counts on the finite address set. -/
def poissonAddressMeasure {A : Type*} [Fintype A] (a : ℝ≥0) : Measure (A → ℕ) :=
  Measure.pi fun _ => poissonMeasure a

instance {A : Type*} [Fintype A] (a : ℝ≥0) :
    IsProbabilityMeasure (poissonAddressMeasure (A := A) a) := by
  unfold poissonAddressMeasure
  infer_instance

/-- The capped independent Poisson array and the common-uniform quantile
array have identical joint point masses, hence identical laws. -/
theorem capped_poisson_address_joint_law {A : Type*} [Fintype A] (a : ℝ≥0) (N : ℕ)
    (z : A → Fin (N + 1)) :
    (AdaptiveCountTree.addressMeasure (A := A)).real
      {u | (fun j => (poissonCountCDF a N).quantile (u j)) = z} =
        (poissonAddressMeasure a).real
          {w : A → ℕ | (fun j => cappedPoissonOutcome N (w j)) = z} := by
  rw [poisson_address_joint_law]
  have he : {w : A → ℕ | (fun j => cappedPoissonOutcome N (w j)) = z} =
      Set.univ.pi (fun j => {m | cappedPoissonOutcome N m = z j}) := by
    ext w
    simp only [mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies,funext_iff]
  rw [he,measureReal_def,poissonAddressMeasure,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

/-- Law of an arbitrary event in the finite capped array, under the actual
uniform coupling or under independent Poisson counts. -/
theorem capped_poisson_address_event_law {A : Type*} [Fintype A] (a : ℝ≥0) (N : ℕ)
    (U : Set (A → Fin (N + 1))) :
    (AdaptiveCountTree.addressMeasure (A := A)).real
      {u | (fun j => (poissonCountCDF a N).quantile (u j)) ∈ U} =
        (poissonAddressMeasure a).real
          {w : A → ℕ | (fun j => cappedPoissonOutcome N (w j)) ∈ U} := by
  have hm (z : A → Fin (N + 1)) :
      MeasurableSet {u : A → I | u ∈ Set.univ ∧
        (fun j => (poissonCountCDF a N).quantile (u j)) = z} := by
    have he : {u : A → I | u ∈ Set.univ ∧
        (fun j => (poissonCountCDF a N).quantile (u j)) = z} =
          Set.univ.pi (fun j => (poissonCountCDF a N).cell (z j)) := by
      ext u
      simp only [mem_ofPred_eq,Set.mem_univ,true_and,Set.mem_pi,true_implies,funext_iff,
        FiniteCountCDF.quantile_eq_iff_mem_cell]
    rw [he]
    exact MeasurableSet.univ_pi fun j => (poissonCountCDF a N).measurableSet_cell (z j)
  have hp (z : A → Fin (N + 1)) :
      MeasurableSet {w : A → ℕ | w ∈ Set.univ ∧
        (fun j => cappedPoissonOutcome N (w j)) = z} := (Set.to_countable _).measurableSet
  have hL := real_finite_fiber_sum (AdaptiveCountTree.addressMeasure (A := A))
    (fun u j => (poissonCountCDF a N).quantile (u j)) univ U hm
  have hR := real_finite_fiber_sum (poissonAddressMeasure (A := A) a)
    (fun w j => cappedPoissonOutcome N (w j)) univ U hp
  simp only [Set.mem_univ,true_and] at hL hR
  rw [hL,hR]
  exact Finset.sum_congr rfl fun z _ => capped_poisson_address_joint_law a N z

namespace AdaptiveCountTree

variable {Ω A α : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- All actual conditional offspring tails in the finite tree have the stated
Poisson bound. The observations may encode full outcomes, not just their counts. -/
def PoissonBounded (a : ℝ≥0) (N : ℕ) : Set Ω → AdaptiveCountTree Ω A α → Prop
  | _,.pure _ => True
  | E,.ask _ _ obs cnt next =>
    Monotone cnt ∧ (∀ j, cnt j ≤ N) ∧
      (∀ k ≤ N, μ.real (E ∩ {x | k ≤ cnt (obs x)}) ≤
        (poissonMeasure a).real {m : ℕ | k ≤ m} * μ.real E) ∧
      ∀ j, PoissonBounded a N (E ∩ {x | obs x = j}) (next j)

/-- Every visited node along a path has count at most the prescribed count
at its own address. -/
def PathDominated (upper : A → ℕ) : (P : AdaptiveCountTree Ω A α) → P.Path → Prop
  | .pure _,_ => True
  | .ask a _ _ cnt next,t => cnt t.1 ≤ upper a ∧ PathDominated upper (next t.1) t.2

/-- On a positive-mass path the successive conditional quantiles are all
dominated simultaneously by the Poisson counts at the corresponding addresses. -/
theorem sampledPath_dominated_of_positive_path (a : ℝ≥0) (N : ℕ) (u : A → I)
    (E : Set Ω) (P : AdaptiveCountTree Ω A α) (hP : PoissonBounded μ a N E P)
    (hpos : 0 < μ.real (E ∩ P.actualEvent (sampledPath μ u E P))) :
    PathDominated (fun i => ((poissonCountCDF a N).quantile (u i)).val)
      P (sampledPath μ u E P) := by
  induction P generalizing E with
  | pure _ => trivial
  | ask addr m obs cnt next ih =>
    obtain ⟨hmono,hN,htail,hnext⟩ := hP
    let j := (conditionalCountCDF μ E obs).quantile (u addr)
    let E' := E ∩ {x | obs x = j}
    have hE : μ.real E ≠ 0 :=
      ne_of_gt (hpos.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _)))
    change cnt j ≤ ((poissonCountCDF a N).quantile (u addr)).val ∧
      PathDominated _ (next j) (sampledPath μ u E' (next j))
    refine ⟨count_quantile_le_poisson_of_tail μ E hE obs cnt hmono hN a htail (u addr),?_⟩
    apply ih j E' (hnext j)
    have h : E' ∩ (next j).actualEvent (sampledPath μ u E' (next j)) =
        E ∩ (.ask addr m obs cnt next : AdaptiveCountTree Ω A α).actualEvent
          (sampledPath μ u E (.ask addr m obs cnt next)) := by
      change (E ∩ {x | obs x = j}) ∩ (next j).actualEvent (sampledPath μ u E' (next j)) =
        E ∩ ({x | obs x = j} ∩ (next j).actualEvent (sampledPath μ u E' (next j)))
      exact Set.inter_assoc _ _ _
    rwa [h]

variable [Fintype A] [DecidableEq A]

/-- No impossible actual leaf is produced with positive probability by the
address-indexed simulation. -/
theorem ae_sampledPath_positive (E : Set Ω) (hE : μ.real E ≠ 0)
    (P : AdaptiveCountTree Ω A α) (S : Finset A) (hS : P.FreshAddresses S) :
    ∀ᵐ u ∂(addressMeasure (A := A)),
      0 < μ.real (E ∩ P.actualEvent (sampledPath μ u E P)) := by
  let : Fintype P.Path := pathFintype P
  have hnull (t : P.Path) (ht : μ.real (E ∩ P.actualEvent t) = 0) :
      ∀ᵐ u ∂(addressMeasure (A := A)), sampledPath μ u E P ≠ t := by
    obtain ⟨_,_,_,_,hlaw⟩ := sampledEvent_rectangle_and_law μ E P S hS t
    rw [ht] at hlaw
    have hz := (mul_eq_zero.mp hlaw).resolve_right hE
    rw [ae_iff]
    simp only [not_ne_iff]
    have he : {u | sampledPath μ u E P = t} = sampledEvent μ E P t := by
      ext u
      exact (mem_sampledEvent_iff μ E P t u).symm
    rw [he]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  have hall : ∀ᵐ u ∂(addressMeasure (A := A)), ∀ t : P.Path,
      μ.real (E ∩ P.actualEvent t) = 0 → sampledPath μ u E P ≠ t := by
    apply ae_all_iff.mpr
    intro t
    by_cases ht : μ.real (E ∩ P.actualEvent t) = 0
    · filter_upwards [hnull t ht] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall (fun _ hh => False.elim (ht hh))
  filter_upwards [hall] with u hu
  exact lt_of_le_of_ne measureReal_nonneg (Ne.symm (fun he =>
    hu (sampledPath μ u E P) he rfl))

/-- The actual iid-address coupling simultaneously dominates all observations
of the adaptive tree by its independent capped Poisson counts, almost surely. -/
theorem ae_sampledPath_dominated (a : ℝ≥0) (N : ℕ) (E : Set Ω)
    (hE : μ.real E ≠ 0) (P : AdaptiveCountTree Ω A α) (S : Finset A)
    (hS : P.FreshAddresses S) (hP : PoissonBounded μ a N E P) :
    ∀ᵐ u ∂(addressMeasure (A := A)),
      PathDominated (fun i => ((poissonCountCDF a N).quantile (u i)).val)
        P (sampledPath μ u E P) := by
  filter_upwards [ae_sampledPath_positive μ E hE P S hS] with u hu
  exact sampledPath_dominated_of_positive_path μ a N u E P hP hu

/-- Exact law of an arbitrary set of adaptive leaves in the address array. -/
theorem sampledPath_event_law (E : Set Ω) (P : AdaptiveCountTree Ω A α)
    (S : Finset A) (hS : P.FreshAddresses S) (W : Set P.Path) :
    (addressMeasure (A := A)).real {u | sampledPath μ u E P ∈ W} * μ.real E =
      μ.real {x | x ∈ E ∧ P.actualPath x ∈ W} := by
  let : Fintype P.Path := pathFintype P
  have hm (t : P.Path) :
      MeasurableSet {u : A → I | u ∈ Set.univ ∧ sampledPath μ u E P = t} := by
    obtain ⟨s,hs,_,he,_⟩ := sampledEvent_rectangle_and_law μ E P S hS t
    have h : {u | u ∈ Set.univ ∧ sampledPath μ u E P = t} = sampledEvent μ E P t := by
      ext u
      simpa using (mem_sampledEvent_iff μ E P t u).symm
    rw [h,he]
    exact MeasurableSet.univ_pi hs
  have hL := real_finite_fiber_sum (addressMeasure (A := A))
    (fun u => sampledPath μ u E P) univ W hm
  have hR := real_finite_fiber_sum μ (fun x => P.actualPath x) E W
    (fun t => (Set.to_countable _).measurableSet)
  simp only [Set.mem_univ,true_and] at hL
  rw [hL,hR,Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => sampledPath_law μ E P S hS t

/-- Transport any monotone count event to the genuine uncapped iid Poisson
address array. This is the adaptive exploration domination inequality;
the event implying the monotone count condition can encode arbitrary
additional information in the graph's observations. -/
theorem real_event_le_poisson_address (a : ℝ≥0) (N : ℕ) (E : Set Ω)
    (hE : μ.real E ≠ 0) (P : AdaptiveCountTree Ω A α) (S : Finset A)
    (hS : P.FreshAddresses S) (hP : PoissonBounded μ a N E P)
    (W : Set P.Path) (U : Set (A → ℕ))
    (hW : ∀ t ∈ W, ∀ w : A → ℕ, PathDominated w P t → w ∈ U)
    (hU : ∀ x y : A → ℕ, x ≤ y → x ∈ U → y ∈ U) :
    μ.real {x | x ∈ E ∧ P.actualPath x ∈ W} ≤
      μ.real E * (poissonAddressMeasure a).real U := by
  let Q : Set (A → Fin (N+1)) := {z | (fun i => (z i).val) ∈ U}
  let s : Set (A → I) := {u | sampledPath μ u E P ∈ W}
  let t : Set (A → I) := {u | (fun i => (poissonCountCDF a N).quantile (u i)) ∈ Q}
  have hSubset : s ≤ᵐ[(addressMeasure (A := A))] t := by
    filter_upwards [ae_sampledPath_dominated μ a N E hE P S hS hP] with u hu hs
    change (fun i => ((poissonCountCDF a N).quantile (u i)).val) ∈ U
    exact hW _ hs _ hu
  have hle : (addressMeasure (A := A)).real s ≤ (addressMeasure (A := A)).real t :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSubset)
  have ht : (addressMeasure (A := A)).real t ≤ (poissonAddressMeasure a).real U := by
    rw [show (addressMeasure (A := A)).real t =
      (poissonAddressMeasure a).real {w | (fun i => cappedPoissonOutcome N (w i)) ∈ Q}
      from capped_poisson_address_event_law a N Q]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    exact hU (fun i => min (w i) N) w (fun i => min_le_left _ _) hw
  rw [← sampledPath_event_law μ E P S hS W]
  calc
    _ = (addressMeasure (A := A)).real s * μ.real E := rfl
    _ ≤ (addressMeasure (A := A)).real t * μ.real E :=
      mul_le_mul_of_nonneg_right hle measureReal_nonneg
    _ ≤ (poissonAddressMeasure a).real U * μ.real E :=
      mul_le_mul_of_nonneg_right ht measureReal_nonneg
    _ = _ := mul_comm _ _

end AdaptiveCountTree

end TopComb.RandomGraph
