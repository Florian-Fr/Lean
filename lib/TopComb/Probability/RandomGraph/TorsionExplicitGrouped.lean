module

public import TopComb.Probability.RandomGraph.TorsionPentagonProbability
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Isolated pentagons in five groups of vertices

The vertex set `Fin (200 m)` contains five disjoint groups of `m` vertices. A choice of one vertex
in each group gives a pentagon of triangles (`groupedPentagonVertex`), so there are `m^5` placed
pentagons, indexed by `GroupedPentagonIndex m`. Two placed pentagons share a triangle only if they
agree in the group of its first vertex (`card_grouped_common_present`).

* `grouped_finite_second_moment`: a weighted second moment bound for finitely many events on a
  finite sample space, without independence of the events;
* `grouped_second_moment_le`: the sum of the joint probabilities that two placed pentagons are both
  isolated is at most `(m p)^5 (1 + m p)^5`;
* `grouped_positive_prob`: for `p = 1 / (2 m) = 100 / (200 m)`, if each event `G a` implies that the
  pentagon `a` is isolated and has at least the fraction `κ` of its probability of isolation, then
  some `G a` holds with probability at least `(κ 2^{-1005})²`;
* `grouped_not_tendsto_zero`: a positive lower bound along the subsequence `200 m` excludes
  convergence to zero.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators Classical

namespace TopComb.RandomGraph

/-- Placements of the pentagon: one vertex in each of the five groups of `m` vertices. -/
abbrev GroupedPentagonIndex (m : ℕ) := Fin 5 → Fin m
/-- The `i`-th vertex of the placed pentagon `a`: vertex `a i` of the `i`-th group. -/
def groupedPentagonVertex {m : ℕ} (a : GroupedPentagonIndex m) (i : Fin 5) :
    Fin (200 * m) :=
  ⟨i.val * m + (a i).val, by
    have ha := (a i).isLt
    have hi := i.isLt
    nlinarith⟩

/-- Two vertices of placed pentagons agree only in the same group and for the same choice. -/
theorem groupedPentagonVertex_eq {m : ℕ} {a b : GroupedPentagonIndex m} {i j : Fin 5}
    (h : groupedPentagonVertex a i = groupedPentagonVertex b j) :
    i = j ∧ a i = b j := by
  have hm : 0 < m := Nat.zero_lt_of_lt (a i).isLt
  have hv := congrArg Fin.val h
  change i.val*m + (a i).val = j.val*m + (b j).val at hv
  have hdiv (k : Fin 5) (x : Fin m) : (k.val*m+x.val)/m = k.val := by
    rw [Nat.mul_comm k.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hij : i = j := Fin.ext (by
    have hh := congrArg (fun n : ℕ => n/m) hv
    simpa only [hdiv] using hh)
  subst j
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- The vertices of a placed pentagon are distinct. -/
theorem groupedPentagonVertex_injective {m : ℕ} (a : GroupedPentagonIndex m) :
    Function.Injective (groupedPentagonVertex a) :=
  fun _ _ h => (groupedPentagonVertex_eq h).1

/-- The five triangles of the placed pentagon `a`, as coordinates of the random complex. -/
def groupedPentagonPresent {m : ℕ} (a : GroupedPentagonIndex m) :
    Finset (PossibleDFace (Fin (200*m)) 2) :=
  pentagonPresentDFaces ∅ (groupedPentagonVertex a) 2
    (groupedPentagonVertex_injective a) (by simp) (by simp)

/-- The triangles other than the five of `a` that contain one of its five interior edges. -/
def groupedPentagonForbidden {m : ℕ} (a : GroupedPentagonIndex m) :
    Finset (PossibleDFace (Fin (200*m)) 2) :=
  pentagonForbiddenDFaces ∅ (groupedPentagonVertex a) 2 (by simp)

/-- A placed pentagon has five triangles. -/
theorem card_groupedPentagonPresent {m : ℕ} (a : GroupedPentagonIndex m) :
    (groupedPentagonPresent a).card = 5 := by
  unfold groupedPentagonPresent pentagonPresentDFaces
  rw [card_liftDFaces, card_pentagonPresent _ _ (groupedPentagonVertex_injective a) (by simp)]

/-- The probability that the placed pentagon `a` is isolated. -/
theorem groupedPentagon_isolation_prob {m : ℕ} (a : GroupedPentagonIndex m) (p : ℝ) :
    prescribedPatternProb p (groupedPentagonPresent a) (groupedPentagonForbidden a) =
      p^5 * (1-p)^(5*(200*m-2-2)) := by
  unfold groupedPentagonPresent groupedPentagonForbidden
  rw [pentagonIsolationProb_eq]
  simp

/-- The `i`-th triangle of the placed pentagon `a`. -/
def groupedFacet {m : ℕ} (a : GroupedPentagonIndex m) (i : Fin 5) :
    PossibleDFace (Fin (200*m)) 2 :=
  ⟨pentagonFacet ∅ (groupedPentagonVertex a) i, by
    rw [card_pentagonFacet (groupedPentagonVertex_injective a) (by simp)]
    simp⟩

/-- The triangles of a placed pentagon are the triangles `groupedFacet a i`. -/
theorem mem_groupedPentagonPresent {m : ℕ} (a : GroupedPentagonIndex m)
    (U : PossibleDFace (Fin (200*m)) 2) :
    U ∈ groupedPentagonPresent a ↔ ∃ i, groupedFacet a i = U := by
  unfold groupedPentagonPresent pentagonPresentDFaces
  rw [mem_liftDFaces, mem_pentagonPresent]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- Two placed pentagons have at most as many common triangles as common coordinates. -/
theorem card_grouped_common_present {m : ℕ} (a b : GroupedPentagonIndex m) :
    (groupedPentagonPresent a ∩ groupedPentagonPresent b).card ≤
      (univ.filter fun i => a i = b i).card := by
  classical
  calc
    _ ≤ ((univ.filter fun i => a i = b i).image (groupedFacet a)).card := by
      apply card_le_card
      intro U hU
      obtain ⟨ha,hb⟩ := mem_inter.mp hU
      obtain ⟨i,hi⟩ := (mem_groupedPentagonPresent a U).mp ha
      obtain ⟨j,hj⟩ := (mem_groupedPentagonPresent b U).mp hb
      have he : pentagonFacet ∅ (groupedPentagonVertex a) i =
        pentagonFacet ∅ (groupedPentagonVertex b) j :=
        congrArg Subtype.val (hi.trans hj.symm)
      have hm : groupedPentagonVertex a i ∈
          pentagonFacet ∅ (groupedPentagonVertex b) j := by
        rw [← he]
        simp [pentagonFacet,pentagonJoin,pentagonTriple]
      simp only [pentagonFacet,pentagonJoin,empty_union,mem_image] at hm
      obtain ⟨l, _,hl⟩ := hm
      obtain ⟨hil,hab⟩ := groupedPentagonVertex_eq hl.symm
      subst l
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hab⟩,hi⟩
    _ ≤ _ := card_image_le


/-- Weighted probability of a finite event. -/
def groupedEventWeight {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ z ∈ univ.filter E, w z

/-- The weight of an event is monotone for nonnegative weights. -/
theorem groupedEventWeight_mono {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z) (E E' : Ω → Prop) (h : ∀ z, E z → E' z) :
    groupedEventWeight w E ≤ groupedEventWeight w E' := by
  unfold groupedEventWeight
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,h z (mem_filter.mp hz).2⟩
  · intro z _ _
    exact hw z

/-- Unnormalized weighted Paley–Zygmund with a finite family of good events. -/
theorem grouped_finite_second_moment {Ω A : Type*} [Fintype Ω] [Fintype A]
    (w : Ω → ℝ) (G : A → Ω → Prop) (q : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hq : 0 ≤ q)
    (h1 : q ≤ ∑ a, groupedEventWeight w (G a))
    (h2 : (∑ a, ∑ b, groupedEventWeight w (fun z => G a z ∧ G b z)) ≤ 1) :
    q^2 ≤ groupedEventWeight w (fun z => ∃ a, G a z) := by
  classical
  let X : Ω → ℝ := fun z => ∑ a : A, if G a z then 1 else 0
  have hX (z : Ω) : 0 ≤ X z := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hpos (z : Ω) : 0 < X z ↔ ∃ a, G a z := by
    constructor
    · intro h
      by_contra! hn
      simp [X,hn] at h
    · rintro ⟨a,ha⟩
      have hh : (1:ℝ) ≤ X z := by
        unfold X
        simpa [ha] using (single_le_sum
          (f := fun b : A => if G b z then (1:ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) (mem_univ a))
      linarith
  have hmean : (∑ z, w z * X z) = ∑ a, groupedEventWeight w (G a) := by
    simp only [X,mul_sum,groupedEventWeight,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro z _
    split_ifs <;> simp_all
  have hsquare : (∑ z, w z * (X z)^2) =
      ∑ a, ∑ b, groupedEventWeight w (fun z => G a z ∧ G b z) := by
    simp only [X,pow_two,sum_mul,mul_sum,groupedEventWeight,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro z _
    by_cases ha : G a z <;> by_cases hb : G b z <;> simp [ha,hb]
  have hz := weighted_second_moment_nonzero (univ : Finset Ω) w X
    (fun z _ => hw z) (fun z _ => hX z)
  rw [hsquare,hmean] at hz
  have he : (∑ z ∈ univ.filter (fun z => 0 < X z), w z) =
      groupedEventWeight w (fun z => ∃ a,G a z) := by
    unfold groupedEventWeight
    congr 1
    ext z
    simp [hpos]
  rw [he] at hz
  have hE : 0 ≤ groupedEventWeight w (fun z => ∃ a,G a z) :=
    sum_nonneg fun z _ => hw z
  calc
    q^2 ≤ (∑ a, groupedEventWeight w (G a))^2 :=
      pow_le_pow_left₀ hq h1 2
    _ ≤ _ := hz
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2 hE]

/-- The placed pentagon `a` is isolated in the sample `S`: its five triangles are present and
every other triangle containing one of its interior edges is absent. -/
def groupedPentagonIsolated {m : ℕ} (a : GroupedPentagonIndex m)
    (S : Finset (PossibleDFace (Fin (200*m)) 2)) : Prop :=
  groupedPentagonPresent a ⊆ S ∧ Disjoint S (groupedPentagonForbidden a)

/-- The weight of the isolation event is the probability of the prescribed pattern. -/
theorem groupedPentagon_isolated_weight {m : ℕ} (a : GroupedPentagonIndex m) (p : ℝ) :
    groupedEventWeight (bernoulliSubsetWeight p) (groupedPentagonIsolated a) =
      prescribedPatternProb p (groupedPentagonPresent a) (groupedPentagonForbidden a) := by
  unfold groupedEventWeight prescribedPatternProb prescribedPatternSamples groupedPentagonIsolated
  apply sum_congr
  · ext S
    simp only [mem_filter,mem_univ,true_and]
  · intro _ _
    rfl

/-- The joint probability that two placed pentagons are isolated, bounded by the presence of the
triangles of both. -/
theorem grouped_joint_le {m : ℕ} (a b : GroupedPentagonIndex m) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    groupedEventWeight (bernoulliSubsetWeight p)
        (fun S => groupedPentagonIsolated a S ∧ groupedPentagonIsolated b S) ≤
      p^5 * ∏ i : Fin 5, if a i = b i then 1 else p := by
  classical
  have hmon := groupedEventWeight_mono (bernoulliSubsetWeight p)
    (fun S => bernoulliSubsetWeight_nonneg hp hp' S)
    (fun S => groupedPentagonIsolated a S ∧ groupedPentagonIsolated b S)
    (fun S => groupedPentagonPresent a ∪ groupedPentagonPresent b ⊆ S)
    (fun S h => union_subset h.1.1 h.2.1)
  have he : groupedEventWeight (bernoulliSubsetWeight p)
        (fun S => groupedPentagonPresent a ∪ groupedPentagonPresent b ⊆ S) =
      prescribedPatternProb p (groupedPentagonPresent a ∪ groupedPentagonPresent b) ∅ := by
    unfold groupedEventWeight prescribedPatternProb prescribedPatternSamples
    simp
  rw [he, prescribedPatternProb_eq _ _ _ (disjoint_empty_right _)] at hmon
  simp only [card_empty,pow_zero,mul_one] at hmon
  refine hmon.trans ?_
  have hcard := card_union_add_card_inter (groupedPentagonPresent a) (groupedPentagonPresent b)
  rw [card_groupedPentagonPresent a,card_groupedPentagonPresent b] at hcard
  have hcnt := card_grouped_common_present a b
  have hm := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
    (fun i => a i = b i)
  simp only [card_univ,Fintype.card_fin] at hm
  rw [prod_ite, prod_const,prod_const,one_pow,one_mul,← pow_add]
  exact pow_le_pow_of_le_one hp hp' (by omega)

/-- For each fixed pattern, the sum over all other patterns of the
coordinate-agreement weight factors into five one-coordinate sums. -/
theorem grouped_sum_agreement_le {m : ℕ} (a : GroupedPentagonIndex m) (p : ℝ)
    (hp : 0 ≤ p) :
    (∑ b : GroupedPentagonIndex m, ∏ i : Fin 5, if a i = b i then (1:ℝ) else p)
      ≤ (1 + (m:ℝ)*p)^5 := by
  classical
  rw [← Fintype.prod_sum (fun i (x : Fin m) => if a i = x then (1:ℝ) else p)]
  have hsingle (i : Fin 5) :
      (∑ x : Fin m, if a i = x then (1:ℝ) else p) ≤ 1+(m:ℝ)*p := by
    calc
      _ ≤ ∑ x : Fin m, ((if a i = x then (1:ℝ) else 0)+p) := by
        apply sum_le_sum
        intro x _
        split_ifs <;> linarith
      _ = _ := by simp [sum_add_distrib,sum_ite_eq]
  calc
    _ ≤ ∏ _i : Fin 5, (1+(m:ℝ)*p) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact sum_nonneg fun x _ => by split_ifs <;> positivity
      · exact fun i _ => hsingle i
    _ = _ := by simp

/-- The second moment of the number of isolated placed pentagons. -/
theorem grouped_second_moment_le {m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∑ a : GroupedPentagonIndex m, ∑ b : GroupedPentagonIndex m,
      groupedEventWeight (bernoulliSubsetWeight p)
        (fun S => groupedPentagonIsolated a S ∧ groupedPentagonIsolated b S)) ≤
      ((m:ℝ)*p)^5 * (1+(m:ℝ)*p)^5 := by
  classical
  calc
    _ ≤ ∑ a : GroupedPentagonIndex m, p^5 * (1+(m:ℝ)*p)^5 := by
      apply sum_le_sum
      intro a _
      calc
        _ ≤ ∑ b : GroupedPentagonIndex m, p^5 * ∏ i : Fin 5, if a i = b i then 1 else p :=
          sum_le_sum fun b _ => grouped_joint_le a b p hp hp'
        _ = _ := by rw [← mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (grouped_sum_agreement_le a p hp) (pow_nonneg hp _)
    _ = _ := by simp [GroupedPentagonIndex,mul_pow]; ring


/-- The density `p = 1 / (2 m)` on `200 m` vertices. -/
def groupedPentagonP (m : ℕ) : ℝ := 1/(2*(m:ℝ))

/-- The density is nonnegative. -/
theorem grouped_p_nonneg (m : ℕ) : 0 ≤ groupedPentagonP m := by
  unfold groupedPentagonP
  positivity

/-- `m p = 1 / 2`. -/
theorem grouped_mul_p {m : ℕ} (hm : 0 < m) : (m:ℝ)*groupedPentagonP m = 1/2 := by
  unfold groupedPentagonP
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp

/-- The density is at most one. -/
theorem grouped_p_le_one {m : ℕ} (hm : 0 < m) : groupedPentagonP m ≤ 1 := by
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  unfold groupedPentagonP
  apply (div_le_iff₀ (by linarith : 0 < 2*(m:ℝ))).mpr
  linarith

/-- A lower bound for the probability that the forbidden triangles of a pentagon are absent. -/
theorem grouped_absence_lower {m : ℕ} (hm : 0 < m) :
    (1/2:ℝ)^1000 ≤ (1-groupedPentagonP m)^(5*(200*m-2-2)) := by
  have hp := grouped_p_nonneg m
  have hp' := grouped_p_le_one hm
  have hmp := grouped_mul_p hm
  have hBern := one_add_mul_le_pow (a := -groupedPentagonP m) (by linarith) m
  have hhalf : (1/2:ℝ) ≤ (1-groupedPentagonP m)^m := by
    rw [mul_neg, hmp] at hBern
    simpa only [← sub_eq_add_neg, show (1:ℝ)-1/2=1/2 by norm_num] using hBern
  have he : 5*(200*m-2-2) ≤ 1000*m := by omega
  calc
    _ ≤ ((1-groupedPentagonP m)^m)^1000 := pow_le_pow_left₀ (by norm_num) hhalf 1000
    _ = (1-groupedPentagonP m)^(1000*m) := by rw [← pow_mul,Nat.mul_comm m 1000]
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) he

/-- For `n = 200 m` and `p = 100 / n`, some event `G a` holds with probability at least
`(κ 2^{-1005})²`, if each `G a` implies that the placed pentagon `a` is isolated and has at least
the fraction `κ` of its probability of isolation. No independence of the events is assumed. -/
theorem grouped_positive_prob {m : ℕ} (hm : 0 < m) (κ : ℝ) (hκ : 0 ≤ κ)
    (G : GroupedPentagonIndex m → Finset (PossibleDFace (Fin (200*m)) 2) → Prop)
    (hIsolation : ∀ a S, G a S → groupedPentagonIsolated a S)
    (hGood : ∀ a, κ * prescribedPatternProb (groupedPentagonP m)
        (groupedPentagonPresent a) (groupedPentagonForbidden a) ≤
        groupedEventWeight (bernoulliSubsetWeight (groupedPentagonP m)) (G a)) :
    (κ*(1/2:ℝ)^1005)^2 ≤ groupedEventWeight (bernoulliSubsetWeight (groupedPentagonP m))
      (fun S => ∃ a,G a S) := by
  have hp := grouped_p_nonneg m
  have hp' := grouped_p_le_one hm
  have hmp := grouped_mul_p hm
  have hAbs := grouped_absence_lower hm
  apply grouped_finite_second_moment _ G _ (fun _ => bernoulliSubsetWeight_nonneg hp hp' _)
    (by positivity)
  · calc
      _ ≤ κ*(1/2:ℝ)^5*(1-groupedPentagonP m)^(5*(200*m-2-2)) := by
        rw [show (1005:ℕ)=5+1000 by decide, pow_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_left hAbs (by positivity)
      _ = ∑ a : GroupedPentagonIndex m,
          κ * prescribedPatternProb (groupedPentagonP m)
            (groupedPentagonPresent a) (groupedPentagonForbidden a) := by
        simp only [groupedPentagon_isolation_prob, sum_const, card_univ,
          GroupedPentagonIndex, Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
        rw [← hmp]
        ring
      _ ≤ _ := sum_le_sum fun a _ => hGood a
  · calc
      _ ≤ ∑ a : GroupedPentagonIndex m, ∑ b : GroupedPentagonIndex m,
          groupedEventWeight (bernoulliSubsetWeight (groupedPentagonP m))
            (fun S => groupedPentagonIsolated a S ∧ groupedPentagonIsolated b S) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro b _
        exact groupedEventWeight_mono _ (fun _ => bernoulliSubsetWeight_nonneg hp hp' _) _ _
          (fun S h => ⟨hIsolation a S h.1,hIsolation b S h.2⟩)
      _ ≤ _ := grouped_second_moment_le _ hp hp'
      _ ≤ 1 := by rw [hmp]; norm_num


/-- The density is `100 / n` for `n = 200 m`. -/
theorem grouped_p_eq_c_over_n (m : ℕ) :
    groupedPentagonP m = 100 / ((200*m : ℕ):ℝ) := by
  simp only [groupedPentagonP, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hm : m = 0
  · simp [hm]
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
    norm_num

/-- A positive lower bound along the subsequence `200 m` excludes convergence to zero. -/
theorem grouped_not_tendsto_zero (P : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (h : ∀ m : ℕ, 0 < m → q ≤ P (200*m)) :
    ¬ Filter.Tendsto P Filter.atTop (nhds 0) := by
  intro ht
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht q hq
  have hlo := h (N+1) (by omega)
  have hhi := hN (200*(N+1)) (by omega)
  rw [Real.dist_eq,sub_zero,abs_lt] at hhi
  exact (not_lt_of_ge hlo) hhi.2


end TopComb.RandomGraph
