module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

/-!
# Finite adaptive quantiles

An actual conditional mass distribution is sampled with independent uniforms.
The outcome at a node may encode the entire state of a batch, ordered by its
offspring count. A fresh address is used for each node along a path.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval Classical ENNReal

namespace TopComb.RandomGraph

/-- A cumulative distribution of an outcome in `Fin (m+1)`; the argument
counts how many initial outcomes are included. -/
structure FiniteCountCDF (m : ℕ) where
  /-- The value `cdf k` is the probability that the count is less than `k`. -/
  cdf : ℕ → I
  mono : Monotone cdf
  zero : cdf 0 = 0
  last : cdf (m + 1) = 1

namespace FiniteCountCDF

variable {m : ℕ} (F : FiniteCountCDF m)

theorem exists_cut (u : I) (hu : u ≠ 1) : ∃ j : ℕ, u < F.cdf (j + 1) :=
  ⟨m, by rw [F.last]; exact lt_of_le_of_ne (le_top : u ≤ 1) hu⟩

/-- Inverse CDF, using half-open intervals. At the endpoint 1 take the
last outcome (the endpoint has measure zero). -/
def quantile (u : I) : Fin (m + 1) :=
  if hu : u = 1 then Fin.last m else
    ⟨Nat.find (F.exists_cut u hu), Nat.lt_succ_of_le
      (Nat.find_min' (F.exists_cut u hu) (by rw [F.last]; exact lt_of_le_of_ne le_top hu))⟩

@[simp]
theorem quantile_one : F.quantile 1 = Fin.last m := by simp [quantile]

/-- The inverse CDF has the expected lower-tail test away from the null
endpoint. -/
theorem quantile_lt_iff (u : I) (hu : u ≠ 1) (j : ℕ) :
    (F.quantile u).val < j ↔ u < F.cdf j := by
  rw [quantile, dite_eq_right hu]
  cases j with
  | zero => simp [F.zero]
  | succ j =>
    constructor
    · intro hj
      change Nat.find (F.exists_cut u hu) < j + 1 at hj
      have h := Nat.find_spec (F.exists_cut u hu)
      exact h.trans_le (F.mono (by omega))
    · intro hj
      exact Nat.lt_succ_of_le (Nat.find_min' (F.exists_cut u hu) hj)

/-- The interval on which a particular outcome is returned. -/
def cell (i : Fin (m + 1)) : Set I :=
  if i.val = m then Icc (F.cdf i.val) 1
  else Ico (F.cdf i.val) (F.cdf (i.val + 1))

theorem measurableSet_cell (i : Fin (m + 1)) : MeasurableSet (F.cell i) := by
  unfold cell
  split
  · exact measurableSet_Icc
  · exact measurableSet_Ico

theorem quantile_eq_iff_mem_cell (u : I) (i : Fin (m + 1)) :
    F.quantile u = i ↔ u ∈ F.cell i := by
  by_cases hu : u = 1
  · subst u
    rw [quantile_one]
    by_cases hi : i.val = m
    · have he : i = Fin.last m := Fin.ext hi
      subst i
      simp [cell]
      exact (F.cdf m).2.2
    · have hn : Fin.last m ≠ i := fun he => hi (congrArg Fin.val he).symm
      simp [cell,hi,hn]
      exact fun _ => (F.cdf (i.val+1)).2.2
  · have h₁ : (F.quantile u).val < i.val ↔ u < F.cdf i.val := F.quantile_lt_iff u hu _
    have h₂ : (F.quantile u).val < i.val + 1 ↔ u < F.cdf (i.val + 1) :=
      F.quantile_lt_iff u hu _
    have he : F.quantile u = i ↔ F.cdf i.val ≤ u ∧ u < F.cdf (i.val + 1) := by
      rw [← not_lt, ← h₁, ← h₂]
      constructor
      · rintro rfl
        omega
      · intro h
        apply Fin.ext
        omega
    rw [he,cell]
    split
    · rename_i hi
      rw [hi,F.last]
      exact and_congr_right fun _ => ⟨fun h => h.le,fun _ => lt_of_le_of_ne le_top hu⟩
    · rfl

/-- The probability of a quantile outcome is the CDF jump. -/
theorem real_volume_cell (i : Fin (m + 1)) :
    (volume : Measure I).real (F.cell i) = (F.cdf (i.val + 1) : ℝ) - (F.cdf i.val : ℝ) := by
  unfold cell
  rw [measureReal_def]
  split
  · rename_i hi
    rw [unitInterval.volume_Icc, hi, F.last, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (F.cdf m).2.2
  · rw [unitInterval.volume_Ico, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (F.mono (Nat.le_succ i.val))

/-- Coordinatewise CDF comparison gives pointwise inverse-CDF domination. -/
theorem quantile_le_of_cdf_le (H : FiniteCountCDF m) (h : ∀ j, H.cdf j ≤ F.cdf j)
    (u : I) : F.quantile u ≤ H.quantile u := by
  by_cases hu : u = 1
  · simp [hu]
  · change (F.quantile u).val ≤ (H.quantile u).val
    have hH : u < H.cdf ((H.quantile u).val + 1) :=
      (H.quantile_lt_iff u hu _).mp (by omega)
    have hF := hH.trans_le (h ((H.quantile u).val + 1))
    exact Nat.lt_succ_iff.mp ((F.quantile_lt_iff u hu _).mpr hF)

end FiniteCountCDF

section Conditional

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- The actual conditional CDF of an observation. Null histories are assigned
the deterministic outcome 0; this has no effect on the path law. -/
def conditionalCountCDF (E : Set Ω) {m : ℕ} (obs : Ω → Fin (m + 1)) :
    FiniteCountCDF m where
  cdf j := if hz : μ.real E = 0 then if j = 0 then 0 else 1 else
    ⟨μ.real (E ∩ {x | (obs x).val < j}) / μ.real E,
      div_nonneg measureReal_nonneg measureReal_nonneg,
      (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr
        (measureReal_mono inter_subset_left (measure_ne_top _ _))⟩
  mono := by
    intro a b hab
    by_cases hz : μ.real E = 0
    · simp only [hz,dite_eq_left]
      by_cases ha : a = 0
      · simp [ha]
      · have hb : b ≠ 0 := by omega
        simp [ha,hb]
    · simp only [dite_eq_right hz,Subtype.mk_le_mk]
      exact div_le_div_of_nonneg_right (measureReal_mono
        (fun _ h => ⟨h.1,lt_of_lt_of_le h.2 hab⟩) (measure_ne_top _ _)) measureReal_nonneg
  zero := by
    ext
    by_cases hz : μ.real E = 0
    · simp [hz]
    · simp [hz]
  last := by
    ext
    by_cases hz : μ.real E = 0
    · simp [hz]
    · have he : E ∩ {x | (obs x).val < m + 1} = E := by
        ext x
        exact ⟨fun h => h.1,fun h => ⟨h,(obs x).isLt⟩⟩
      simp only [dite_eq_right hz,Subtype.coe_mk]
      rw [he,div_self hz]
      rfl

/-- The mass of a conditional quantile cell times the history mass is
exactly the mass of the corresponding child history. -/
theorem real_volume_conditional_cell_mul (E : Set Ω) {m : ℕ} (obs : Ω → Fin (m + 1))
    (i : Fin (m + 1)) :
    (volume : Measure I).real ((conditionalCountCDF μ E obs).cell i) * μ.real E =
      μ.real (E ∩ {x | obs x = i}) := by
  by_cases hz : μ.real E = 0
  · have h := measureReal_mono (μ := μ)
      (inter_subset_left : E ∩ {x | obs x = i} ⊆ E) (measure_ne_top _ _)
    rw [hz] at h
    rw [hz,mul_zero]
    exact le_antisymm measureReal_nonneg h
  · rw [FiniteCountCDF.real_volume_cell]
    simp only [conditionalCountCDF,dite_eq_right hz]
    rw [sub_mul,div_mul_cancel₀ _ hz,div_mul_cancel₀ _ hz]
    let S := E ∩ {x | (obs x).val < i.val + 1}
    let T := E ∩ {x | (obs x).val < i.val}
    let U := E ∩ {x | obs x = i}
    have hdisj : Disjoint T U := Set.disjoint_left.2 fun x hx hx' => by
      have he := congrArg Fin.val hx'.2
      have ht : (obs x).val < i.val := hx.2
      omega
    have hsu : T ∪ U = S := by
      ext x
      change (x ∈ E ∧ (obs x).val < i.val) ∨ (x ∈ E ∧ obs x = i) ↔
        x ∈ E ∧ (obs x).val < i.val + 1
      rw [Fin.ext_iff]
      constructor
      · rintro (⟨hx,hl⟩ | ⟨hx,he⟩)
        · exact ⟨hx,by omega⟩
        · exact ⟨hx,by omega⟩
      · rintro ⟨hx,hl⟩
        by_cases h : (obs x).val < i.val
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr ⟨hx,by omega⟩
    have ha := measureReal_union (μ := μ) hdisj
      (Set.to_countable U).measurableSet
    rw [hsu] at ha
    change μ.real S - μ.real T = μ.real U
    linarith

end Conditional

/-! ## Actual finite adaptive observations -/

/-- A finite adaptive query tree. Each observation is an ordered finite outcome
(which may encode the full batch of graph answers), and `count` is the offspring
count of that outcome. An address is the random coordinate to be used at this
node. The same address may occur in mutually exclusive branches. -/
inductive AdaptiveCountTree (Ω A α : Type*)
  | pure (result : α)
  | ask (address : A) (m : ℕ) (observe : Ω → Fin (m + 1))
      (count : Fin (m + 1) → ℕ) (next : Fin (m + 1) → AdaptiveCountTree Ω A α)

namespace AdaptiveCountTree

variable {Ω A α : Type*}

/-- A leaf path is precisely the finite sequence of observations along that
branch (the indices depend on previous observations). -/
def Path : AdaptiveCountTree Ω A α → Type
  | .pure _ => PUnit
  | .ask _ _ _ _ next => Σ j, (next j).Path

/-- A tree of adaptive questions with finite answers has finitely many paths. -/
@[instance_reducible] noncomputable def pathFintype (P : AdaptiveCountTree Ω A α) : Fintype P.Path := by
  induction P with
  | pure _ =>
    change Fintype PUnit
    infer_instance
  | ask a m obs count next ih =>
    change Fintype (Σ j, (next j).Path)
    letI : ∀ j, Fintype (next j).Path := ih
    infer_instance

/-- The actual deterministic graph (or other sample) path. -/
def actualPath (x : Ω) : (P : AdaptiveCountTree Ω A α) → P.Path
  | .pure _ => PUnit.unit
  | .ask _ _ obs _ next => ⟨obs x, actualPath x (next (obs x))⟩

/-- The output associated with a leaf path. -/
def pathResult : (P : AdaptiveCountTree Ω A α) → P.Path → α
  | .pure x,_ => x
  | .ask _ _ _ _ next,t => pathResult (next t.1) t.2

/-- The event of simultaneously satisfying the observations along a path. -/
def actualEvent : (P : AdaptiveCountTree Ω A α) → P.Path → Set Ω
  | .pure _,_ => univ
  | .ask _ _ obs _ next,t => {x | obs x = t.1} ∩ actualEvent (next t.1) t.2

theorem mem_actualEvent_iff (P : AdaptiveCountTree Ω A α) (t : P.Path) (x : Ω) :
    x ∈ P.actualEvent t ↔ P.actualPath x = t := by
  induction P with
  | pure _ =>
    change True ↔ (PUnit.unit : PUnit) = t
    exact iff_of_true trivial (Subsingleton.elim (α := PUnit) _ _)
  | ask a m obs count next ih =>
    obtain ⟨j,t⟩ := t
    change (obs x = j ∧ x ∈ (next j).actualEvent t) ↔
      (⟨obs x,(next (obs x)).actualPath x⟩ : Σ j, (next j).Path) = ⟨j,t⟩
    by_cases h : obs x = j
    · subst j
      simp only [true_and,Sigma.mk.injEq,heq_eq_eq]
      exact ih _ _
    · exact iff_of_false (fun hh => h hh.1) (fun hh => h (congrArg Sigma.fst hh))

/-- At most one use of any address on a path. Addresses available in one
branch are not consumed by other, mutually exclusive branches. -/
def FreshAddresses [DecidableEq A] (S : Finset A) : AdaptiveCountTree Ω A α → Prop
  | .pure _ => True
  | .ask a _ _ _ next => a ∈ S ∧ ∀ j, FreshAddresses (S.erase a) (next j)

section Sampling

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Simulate the actual path by using its true conditional CDF at each node.
Each address is read in the same array of independent uniforms. -/
def sampledPath (u : A → I) : (E : Set Ω) → (P : AdaptiveCountTree Ω A α) → P.Path
  | _,.pure _ => PUnit.unit
  | E,.ask a _ obs _ next =>
    let j := (conditionalCountCDF μ E obs).quantile (u a)
    ⟨j,sampledPath u (E ∩ {x | obs x = j}) (next j)⟩

/-- The recursive cylinder corresponding to a sampled path. -/
def sampledEvent : (E : Set Ω) → (P : AdaptiveCountTree Ω A α) → P.Path → Set (A → I)
  | _,.pure _,_ => univ
  | E,.ask a _ obs _ next,t =>
    {u | u a ∈ (conditionalCountCDF μ E obs).cell t.1} ∩
      sampledEvent (E ∩ {x | obs x = t.1}) (next t.1) t.2

omit [Countable Ω] [MeasurableSingletonClass Ω] in
theorem mem_sampledEvent_iff (E : Set Ω) (P : AdaptiveCountTree Ω A α) (t : P.Path)
    (u : A → I) : u ∈ sampledEvent μ E P t ↔ sampledPath μ u E P = t := by
  induction P generalizing E with
  | pure _ =>
    change True ↔ (PUnit.unit : PUnit) = t
    exact iff_of_true trivial (Subsingleton.elim (α := PUnit) _ _)
  | ask a m obs count next ih =>
    obtain ⟨j,t⟩ := t
    let k := (conditionalCountCDF μ E obs).quantile (u a)
    change (u a ∈ (conditionalCountCDF μ E obs).cell j ∧
      u ∈ sampledEvent μ (E ∩ {x | obs x = j}) (next j) t) ↔
      (⟨k,sampledPath μ u (E ∩ {x | obs x = k}) (next k)⟩ : Σ j, (next j).Path) = ⟨j,t⟩
    rw [← FiniteCountCDF.quantile_eq_iff_mem_cell]
    change (k = j ∧ _) ↔ _
    by_cases h : k = j
    · subst j
      simp only [true_and,Sigma.mk.injEq,heq_eq_eq]
      exact ih _ _ _
    · exact iff_of_false (fun hh => h hh.1) (fun hh => h (congrArg Sigma.fst hh))

end Sampling

section Product

variable [Fintype A] [DecidableEq A]

/-- A finite iid array of uniforms on the unit interval. -/
def addressMeasure : Measure (A → I) := Measure.pi fun _ => volume

instance : IsProbabilityMeasure (addressMeasure (A := A)) := by
  unfold addressMeasure
  infer_instance

omit [DecidableEq A] in
/-- Rectangle probabilities in the actual iid address array. -/
theorem addressMeasure_real_rectangle (s : A → Set I) (_hs : ∀ a, MeasurableSet (s a)) :
    (addressMeasure (A := A)).real (Set.univ.pi s) =
      ∏ a, (volume : Measure I).real (s a) := by
  rw [measureReal_def,addressMeasure,Measure.pi_pi _ _,ENNReal.toReal_prod]
  rfl

/-- Putting a new coordinate constraint into a rectangle with no constraint
at that address gives an actual product of probabilities. -/
theorem addressMeasure_insert_rectangle (s : A → Set I) (hs : ∀ a, MeasurableSet (s a))
    (a : A) (ha : s a = univ) (C : Set I) (hC : MeasurableSet C) :
    (addressMeasure (A := A)).real (Set.univ.pi (Function.update s a C)) =
      (volume : Measure I).real C * (addressMeasure (A := A)).real (Set.univ.pi s) := by
  rw [addressMeasure_real_rectangle s hs,
    addressMeasure_real_rectangle _ (fun x => by
      by_cases hx : x = a
      · subst x
        simpa using hC
      · simpa [Function.update_of_ne hx] using hs x)]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset A)
    (fun x => (volume : Measure I).real (Function.update s a C x)) (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ : Finset A)
      (fun x => (volume : Measure I).real (s x)) (Finset.mem_univ a)]
  simp only [Function.update_self,ha,measureReal_def,measure_univ,ENNReal.toReal_one,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- The sampled event of any actual leaf path is a product rectangle, and
its mass is precisely the conditional mass of that leaf. This proves the
joint distribution of the adaptive observations, not just their marginals. -/
theorem sampledEvent_rectangle_and_law (E : Set Ω) (P : AdaptiveCountTree Ω A α)
    (S : Finset A) (hS : P.FreshAddresses S) (t : P.Path) :
    ∃ s : A → Set I, (∀ a, MeasurableSet (s a)) ∧ (∀ a ∉ S, s a = univ) ∧
      sampledEvent μ E P t = Set.univ.pi s ∧
      (addressMeasure (A := A)).real (sampledEvent μ E P t) * μ.real E =
        μ.real (E ∩ P.actualEvent t) := by
  induction P generalizing E S with
  | pure x =>
    refine ⟨fun _ => univ,fun _ => MeasurableSet.univ,fun _ _ => rfl,?_,?_⟩
    · simp [sampledEvent]
    · simp [sampledEvent,actualEvent,measureReal_def]
  | ask a m obs count next ih =>
    obtain ⟨j,t⟩ := t
    obtain ⟨ha,hnext⟩ := hS
    let C := (conditionalCountCDF μ E obs).cell j
    let E' := E ∩ {x | obs x = j}
    obtain ⟨s,hs,hout,hrect,hlaw⟩ := ih j E' (S.erase a) (hnext j) t
    have hsa : s a = Set.univ := hout a (by simp)
    refine ⟨Function.update s a C,fun b => ?_,fun b hb => ?_,?_,?_⟩
    · by_cases he : b = a
      · subst b
        simpa [C] using (conditionalCountCDF μ E obs).measurableSet_cell j
      · simpa [Function.update_of_ne he] using hs b
    · have he : b ≠ a := fun he => hb (he ▸ ha)
      rw [Function.update_of_ne he]
      exact hout b (fun h => hb (Finset.mem_of_mem_erase h))
    · change {u | u a ∈ C} ∩ sampledEvent μ E' (next j) t = Set.univ.pi _
      rw [hrect]
      ext u
      simp only [mem_inter_iff,mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies]
      constructor
      · rintro ⟨hu,huall⟩ b
        by_cases he : b = a
        · subst b
          simpa using hu
        · simpa [Function.update_of_ne he] using huall b
      · intro h
        refine ⟨by simpa using h a,fun b => ?_⟩
        by_cases he : b = a
        · subst b
          simp [hsa]
        · simpa [Function.update_of_ne he] using h b
    · have hrect' : sampledEvent μ E (.ask a m obs count next) ⟨j,t⟩ =
          Set.univ.pi (Function.update s a C) := by
        change {u | u a ∈ C} ∩ sampledEvent μ E' (next j) t = Set.univ.pi _
        rw [hrect]
        ext u
        simp only [mem_inter_iff,mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies]
        constructor
        · rintro ⟨hu,huall⟩ b
          by_cases he : b = a
          · subst b
            simpa using hu
          · simpa [Function.update_of_ne he] using huall b
        · intro h
          refine ⟨by simpa using h a,fun b => ?_⟩
          by_cases he : b = a
          · subst b
            simp [hsa]
          · simpa [Function.update_of_ne he] using h b
      rw [hrect',addressMeasure_insert_rectangle s hs a hsa C
        ((conditionalCountCDF μ E obs).measurableSet_cell j),← hrect]
      rw [mul_comm ((volume : Measure I).real C),mul_assoc,
        real_volume_conditional_cell_mul]
      change addressMeasure.real (sampledEvent μ E' (next j) t) * μ.real E' =
        μ.real (E ∩ ({x | obs x = j} ∩ (next j).actualEvent t))
      rw [hlaw]
      simp [E',Set.inter_assoc]

/-- Exact law of a fixed leaf under the iid-address simulation. -/
theorem sampledPath_law (E : Set Ω) (P : AdaptiveCountTree Ω A α)
    (S : Finset A) (hS : P.FreshAddresses S) (t : P.Path) :
    (addressMeasure (A := A)).real {u | sampledPath μ u E P = t} * μ.real E =
      μ.real {x | x ∈ E ∧ P.actualPath x = t} := by
  obtain ⟨_,_,_,_,h⟩ := sampledEvent_rectangle_and_law μ E P S hS t
  have he : sampledEvent μ E P t = {u | sampledPath μ u E P = t} := by
    ext u
    exact mem_sampledEvent_iff μ E P t u
  have he' : E ∩ P.actualEvent t = {x | x ∈ E ∧ P.actualPath x = t} := by
    ext x
    simp [mem_actualEvent_iff]
  rwa [he,he'] at h

end Product

end AdaptiveCountTree

end TopComb.RandomGraph
