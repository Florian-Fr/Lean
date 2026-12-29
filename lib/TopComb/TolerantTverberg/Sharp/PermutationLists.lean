module

public import TopComb.TolerantTverberg.ColorDeletion
public import TopComb.TolerantTverberg.Sharp.MarkedNets
public import TopComb.VCDimension.Natarajan
import TopComb.Piercing.EpsilonNets
import TopComb.TolerantTverberg.Sharp.Main

/-!
# Deletion of color classes and lists of permutations

The vertex set is `κ × Fin r`, with a color class of `r` vertices for each `a ∈ κ`. A rainbow
partition is given by a permutation of the labels for every color class.

* `TopComb.TolerantTverberg.avoidingPerms g`: the permutations `π` with `π x ≠ g x` for all `x`.
  Their number is at most the number of derangements.
* `TopComb.TolerantTverberg.exists_forall_exists_apply_eq`: two different lists of the largest size
  together allow every label at some position.
* `TopComb.TolerantTverberg.exists_forall_exists_perm_class_deletion_rpow`: Theorem 6.2 (iii), that
  is `t / p_r + O(t ^ (1 / 2 - 1 / (2 v)))` color classes suffice for the deletion of `t` color
  classes, `v = (q - 1) (d + 1)` for a prime power `q ≥ r`.

A test `g` of the avoidance net of the bad vertex labelings gives a list of permutations for each
color. The colors with a list that is not of the largest size are marked. If all choices between two
different lists at each of `v + 1` colors occurred for unmarked tests, then a labeling of `v + 1`
vertices from the topological Tverberg theorem could be extended to permutations in one of these
choices, which contradicts the choice of the marks. So the Natarajan dimension of the lists of the
unmarked tests is at most `v`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 6.
-/

@[expose] public section

open Finset TopComb.Discrepancy TopComb.VCDimension
open scoped Nat

namespace TopComb.TolerantTverberg

variable {r d q : ℕ}

/-! ### Lists of permutations -/

/-- The permutations that differ from `g` at every position. -/
def avoidingPerms (g : Fin r → Fin r) : Finset (Equiv.Perm (Fin r)) := {π | ∀ x, π x ≠ g x}

theorem mem_avoidingPerms {g : Fin r → Fin r} {π : Equiv.Perm (Fin r)} :
    π ∈ avoidingPerms g ↔ ∀ x, π x ≠ g x := by
  simp [avoidingPerms]

/-- The largest lists have as many elements as there are derangements. -/
theorem card_avoidingPerms_le (g : Fin r → Fin r) : #(avoidingPerms g) ≤ numDerangements r := by
  have h := TopComb.card_forall_ne_le_numDerangements g
  rw [Fintype.card_fin] at h
  exact (card_le_card fun π hπ => by simpa [avoidingPerms] using hπ).trans h

/-- Two different lists of the largest size together allow every label at some position. -/
theorem exists_forall_exists_apply_eq {y z : Finset (Equiv.Perm (Fin r))} (hyz : y ≠ z)
    (hy : #y = numDerangements r) (hz : #z = numDerangements r) :
    ∃ x : Fin r, ∀ b : Fin r, ∃ π, (π ∈ y ∨ π ∈ z) ∧ π x = b := by
  by_contra! hcon
  choose g hg using hcon
  have h1 : y = avoidingPerms g := eq_of_subset_of_card_le
    (fun π hπ => mem_avoidingPerms.2 fun x => hg x π (Or.inl hπ))
    (hy ▸ card_avoidingPerms_le g)
  have h2 : z = avoidingPerms g := eq_of_subset_of_card_le
    (fun π hπ => mem_avoidingPerms.2 fun x => hg x π (Or.inr hπ))
    (hz ▸ card_avoidingPerms_le g)
  exact hyz (h1.trans h2.symm)

/-- The number of permutations that agree with `g` somewhere, compared with the size of the list. -/
theorem fixProb_mul_factorial_eq (g : Fin r → Fin r) :
    fixProb r * r ! + (numDerangements r - #(avoidingPerms g)) =
      #{π : Equiv.Perm (Fin r) | ∃ x, π x = g x} := by
  have h1 := one_sub_fixProb r
  rw [eq_div_iff (by positivity), sub_mul, one_mul] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm (Fin r))))
    fun π => ∃ x, π x = g x
  have h3 : ({π | ¬ ∃ x, π x = g x} : Finset (Equiv.Perm (Fin r))) = avoidingPerms g := by
    ext π
    simp [avoidingPerms]
  rw [h3, card_univ, Fintype.card_perm, Fintype.card_fin] at h2
  have h4 : ((#{π : Equiv.Perm (Fin r) | ∃ x, π x = g x} : ℕ) : ℝ) + #(avoidingPerms g) = r ! := by
    exact_mod_cast h2
  linarith

/-! ### Bad partial assignments of permutations -/

section Bad

variable {κ : Type*} [Fintype κ]

/-- The labeling of the vertices given by a partial assignment of permutations to the colors. -/
def permLabeling (h : κ → Option (Equiv.Perm (Fin r))) : κ × Fin r → Option (Fin r) :=
  fun x => (h x.1).map fun π => π x.2

/-- The bad partial assignments of permutations: the images of the faces spanned by the parts have
no common point. -/
def badPerms (f : (κ × Fin r → ℝ) → Fin d → ℝ) : Set (κ → Option (Equiv.Perm (Fin r))) :=
  {h | permLabeling h ∈ badLabelings r f}

variable {f : (κ × Fin r → ℝ) → Fin d → ℝ} {h : κ → Option (Equiv.Perm (Fin r))}

omit [Fintype κ] in
theorem permLabeling_eq_some {x : κ × Fin r} {i : Fin r} :
    permLabeling h x = some i ↔ ∃ π, h x.1 = some π ∧ π x.2 = i := by
  simp [permLabeling]

theorem notMem_badPerms :
    h ∉ badPerms f ↔ (⋂ i, f '' face {x | permLabeling h x = some i}).Nonempty := by
  simp only [badPerms, badLabelings, Set.mem_ofPred_eq, Set.nonempty_iff_ne_empty, ne_eq]

/-- Good assignments stay good if more permutations are assigned. -/
theorem notMem_badPerms_mono {h' : κ → Option (Equiv.Perm (Fin r))} (hh : h ∉ badPerms f)
    (hle : ∀ a π, h a = some π → h' a = some π) : h' ∉ badPerms f := by
  rw [notMem_badPerms] at hh ⊢
  refine hh.mono (Set.iInter_mono fun i => Set.image_mono (face_mono fun x hx => ?_))
  obtain ⟨π, hπ, hi⟩ := permLabeling_eq_some.1 hx
  exact permLabeling_eq_some.2 ⟨π, hle _ _ hπ, hi⟩

/-- For `r ≥ 1` a good assignment has at least one permutation. -/
theorem assigned_nonempty_of_notMem_badPerms {κ : Type} [Fintype κ]
    {f : (κ × Fin r → ℝ) → Fin d → ℝ} {h : κ → Option (Equiv.Perm (Fin r))} (hr : 0 < r)
    (hh : h ∉ badPerms f) : (assigned h).Nonempty := by
  obtain ⟨y, hy⟩ := notMem_badPerms.1 hh
  obtain ⟨x, hx, -⟩ := Set.mem_iInter.1 hy ⟨0, hr⟩
  obtain ⟨u, hu⟩ := face_nonempty_iff.1 ⟨x, hx⟩
  obtain ⟨π, hπ, -⟩ := permLabeling_eq_some.1 hu
  exact ⟨u.1, by simp [assigned, hπ]⟩

end Bad

/-! ### Traces of the lists -/

section Traces

variable {κ G : Type} [Fintype κ] [Fintype G]

open Classical in
/-- The list patterns of the unmarked tests on `l` colors have Natarajan dimension at most `v`, so
there are at most `C₀ (1 + l) ^ v` of them. -/
private theorem card_image_lists_le (hr : 0 < r) (hq : IsPrimePow q) (hrq : r ≤ q)
    {f : (κ × Fin r → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex (κ × Fin r)))
    (γ : G → κ × Fin r → Fin r) (T : G → Finset κ)
    (hQ : ∀ g, ∀ a ∉ T g, #(avoidingPerms fun x => γ g (a, x)) = numDerangements r)
    (hT : ∀ g, ∀ h ∉ badPerms f, #(assigned h) ≤ (q - 1) * (d + 1) + 1 →
      (∀ a π, h a = some π → π ∈ avoidingPerms fun x => γ g (a, x)) →
        ¬ Disjoint (assigned h) (T g)) {l : ℕ} (ω : Fin l → κ) :
    #((univ.filter fun g => ∀ j, ω j ∉ T g).image fun g (j : Fin l) =>
        avoidingPerms fun x => γ g (ω j, x)) ≤
      ∑ i ∈ range ((q - 1) * (d + 1) + 1), l.choose i *
        ((Fintype.card (Finset (Equiv.Perm (Fin r)))).choose 2) ^ i := by
  refine card_le_sum_choose_mul_choose_two_pow _ fun W y z hyz => ?_
  by_contra! hcon
  -- every choice between the lists is the pattern of an unmarked test
  have hreal : ∀ e : Fin ((q - 1) * (d + 1) + 1) → Bool, ∃ g, (∀ j, ω j ∉ T g) ∧
      ∀ i, (avoidingPerms fun x => γ g (ω (W i), x)) = if e i then y i else z i := by
    intro e
    obtain ⟨p, hp, hpe⟩ := hcon e
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hp
    exact ⟨g, (mem_filter.1 hg).2, hpe⟩
  have hy : ∀ i, #(y i) = numDerangements r := fun i => by
    obtain ⟨g, hg, hge⟩ := hreal fun _ => true
    have := hge i
    simp only [↓reduceIte] at this
    rw [← this]
    exact hQ g _ (hg _)
  have hz : ∀ i, #(z i) = numDerangements r := fun i => by
    obtain ⟨g, hg, hge⟩ := hreal fun _ => false
    have := hge i
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    rw [← this]
    exact hQ g _ (hg _)
  have hinj : Function.Injective fun i => ω (W i) := by
    intro i j hij
    by_contra hne
    have h1 : ∀ e : Fin ((q - 1) * (d + 1) + 1) → Bool,
        (if e i then y i else z i) = if e j then y j else z j := fun e => by
      obtain ⟨g, -, hge⟩ := hreal e
      rw [← hge i, ← hge j]
      simp only at hij
      rw [hij]
    have h2 := h1 fun _ => true
    have h3 := h1 fun k => decide (k = i)
    simp only [↓reduceIte] at h2
    simp only [decide_true, ↓reduceIte, decide_eq_true_eq, Ne.symm hne] at h3
    exact hyz j (h2.symm.trans h3)
  choose x hx using fun i => exists_forall_exists_apply_eq (hyz i) (hy i) (hz i)
  -- a labeling of one vertex of each color
  let v : Fin ((q - 1) * (d + 1) + 1) → κ × Fin r := fun i => (ω (W i), x i)
  have hv : Function.Injective v := fun i j hij => hinj (congrArg Prod.fst hij)
  obtain ⟨τ, hτ⟩ := exists_forall_nonempty_iInter_of_extends hr hq hrq hf (W := univ.image v)
    (by rw [card_image_of_injective _ hv]; simp)
  choose π hπ hπx using fun i => hx i (τ ⟨v i, mem_image_of_mem v (mem_univ i)⟩)
  obtain ⟨g, hg, hge⟩ := hreal fun i => decide (π i ∈ y i)
  have hπg : ∀ i, π i ∈ avoidingPerms fun x => γ g (ω (W i), x) := fun i => by
    rw [hge i]
    by_cases h : π i ∈ y i
    · simp only [h, decide_true, ↓reduceIte]
    · simpa only [h, decide_false, Bool.false_eq_true, ↓reduceIte] using (hπ i).resolve_left h
  let h : κ → Option (Equiv.Perm (Fin r)) := fun a =>
    if ha : ∃ i, ω (W i) = a then some (π ha.choose) else none
  have hh : ∀ i, h (ω (W i)) = some (π i) := fun i => by
    have ha : ∃ j, ω (W j) = ω (W i) := ⟨i, rfl⟩
    simp only [h, ha, ↓reduceDIte]
    rw [hinj ha.choose_spec]
  have hh' : ∀ a ρ, h a = some ρ → ∃ i, ω (W i) = a ∧ π i = ρ := fun a ρ ha => by
    by_cases h0 : ∃ i, ω (W i) = a
    · obtain ⟨i, rfl⟩ := h0
      rw [hh i] at ha
      exact ⟨i, rfl, Option.some_injective _ ha⟩
    · simp only [h, h0, ↓reduceDIte, reduceCtorEq] at ha
  have hsupp : assigned h ⊆ univ.image fun i => ω (W i) := fun a ha => by
    obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ha).2
    obtain ⟨i, hi, -⟩ := hh' a ρ hρ
    exact mem_image.2 ⟨i, mem_univ _, hi⟩
  refine hT g h (notMem_badPerms.2 (hτ _ ?_)) ((card_le_card hsupp).trans
    (card_image_le.trans (by simp))) (fun a ρ ha => ?_) ?_
  · rintro ⟨u, hu⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hu
    exact permLabeling_eq_some.2 ⟨π i, hh i, hπx i⟩
  · obtain ⟨i, rfl, rfl⟩ := hh' a ρ ha
    exact hπg i
  · rw [disjoint_left]
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hsupp ha)
    exact hg _

end Traces

/-- **Theorem 6.2 (iii) of arXiv:2612.30206.** Let `r, d ≥ 2`, let `q ≥ r` be a prime power and
`v = (q - 1) (d + 1)`. For a constant `C` and all `t ≥ 1`, every number of at least
`t / p_r + C t ^ (1 / 2 - 1 / (2 v))` color classes of `r` vertices has the following property. For
every continuous map to `ℝ^d` there is a rainbow partition such that the images of the faces spanned
by its parts have a common point after the deletion of any `t` color classes. Here `p_r` is the
probability that a random permutation of `r` elements has a fixed point (`fixProb_eq`). In the
source `q` is the least prime power `≥ r`. -/
theorem exists_forall_exists_perm_class_deletion_rpow (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hq : IsPrimePow q) (hrq : r ≤ q) : ∃ C : ℝ, ∀ (t : ℕ) (κ : Type) [Fintype κ], 1 ≤ t →
      t / fixProb r + C * (t : ℝ) ^ alpha ((q - 1) * (d + 1)) ≤ Fintype.card κ →
      ∀ f : (κ × Fin r → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (κ × Fin r)) →
        ∃ σ : κ → Equiv.Perm (Fin r), ∀ I : Finset κ, #I ≤ t →
          (⋂ i, f '' face {x | σ x.1 x.2 = i ∧ x.1 ∉ I}).Nonempty := by
  classical
  have hr0 : 0 < r := by omega
  set v := (q - 1) * (d + 1) with hv
  have hrv : r ≤ v := by
    have h1 : 1 ≤ q - 1 := Nat.sub_pos_of_lt hq.one_lt
    have h2 : (q - 1) * 3 ≤ v := Nat.mul_le_mul_left _ (by omega)
    omega
  set B := (Fintype.card (Finset (Equiv.Perm (Fin r)))).choose 2 with hB
  have hfac : (0 : ℝ) < r ! := by positivity
  obtain ⟨C', -, key⟩ := exists_forall_deleteLabels_notMem_of_card_cleanTraces_le (r !) v (v + 1)
    (Nat.factorial_pos r) (hr.trans hrv) (by omega) (2 * r * v) ((1 + B) ^ v) (fixProb r)
    (1 / r !) (one_div_pos.2 hfac)
  obtain ⟨C, -, hinv⟩ := exists_forall_lt_sub_rpow (fixProb_pos hr0)
    (alpha_nonneg (by omega : 1 ≤ v)) (alpha_le_half v) C' (v : ℝ)
  refine ⟨C, fun t κ _ ht hκ f hf => ?_⟩
  obtain ⟨hn, htn⟩ := hinv t (Fintype.card κ) ht hκ
  have hn : v ≤ Fintype.card κ := by exact_mod_cast hn
  obtain ⟨F, hF, hFc⟩ := exists_isAvoidanceNet_log_le hr (Fintype.card_fin r)
    (n := r * Fintype.card κ) (by rw [Fintype.card_prod, Fintype.card_fin, mul_comm])
    (by omega : 1 ≤ v) (hn.trans (Nat.le_mul_of_pos_left _ hr0)) (badLabelings r f)
    fun W hW => not_fullyShatters_badLabelings hr0 hq hrq hf hW
  have hlog : Real.log (2 * Fintype.card F) ≤
      2 * r * v * Real.log (Real.exp 1 * Fintype.card κ) ^ 2 := by
    rw [Fintype.card_coe]
    refine hFc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : (v : ℝ) ≤ (r * Fintype.card κ : ℕ) := by
      exact_mod_cast hn.trans (Nat.le_mul_of_pos_left _ hr0)
    have h0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have h2 := one_le_log_exp_mul_div h0 h1
    have h3 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
    have h4 : (r : ℝ) ≤ v := by exact_mod_cast hrv
    have h5 : (0 : ℝ) < r := by exact_mod_cast hr0
    refine pow_le_pow_left₀ (by linarith) (Real.log_le_log (by push_cast; positivity) ?_) 2
    rw [div_le_iff₀ h0]
    push_cast
    have := Real.exp_pos 1
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg this.le h3.le)]
  -- the hits of a test, and the colors with a list that is not of the largest size
  let I : F → Equiv.Perm (Fin r) → κ → Bool := fun g π a => decide (∃ x, π x = g.1 (a, x))
  have hI : ∀ g π a, I g π a = false ↔ π ∈ avoidingPerms fun x => g.1 (a, x) := fun g π a => by
    simp [I, avoidingPerms]
  have hIc : ∀ (g : F) a, ((#{π | I g π a} : ℕ) : ℝ) =
      fixProb r * r ! + (numDerangements r - #(avoidingPerms fun x => g.1 (a, x))) := fun g a => by
    rw [fixProb_mul_factorial_eq]
    simp [I]
  have hle : ∀ (g : F) a,
      (#(avoidingPerms fun x => g.1 (a, x)) : ℝ) ≤ numDerangements r := fun g a => by
    exact_mod_cast card_avoidingPerms_le _
  obtain ⟨χ, hχ⟩ := key κ F (Equiv.Perm (Fin r)) I
    (fun g => {a | #(avoidingPerms fun x => g.1 (a, x)) ≠ numDerangements r}) (badPerms f)
    (by omega) (by rw [Fintype.card_perm, Fintype.card_fin]) hlog
    (fun g a => by rw [hIc]; linarith [hle g a])
    (fun g a ha => by
      rw [hIc, add_mul, one_div_mul_cancel hfac.ne']
      have h1 : #(avoidingPerms fun x => g.1 (a, x)) + 1 ≤ numDerangements r :=
        lt_of_le_of_ne (card_avoidingPerms_le _) (mem_filter.1 ha).2
      have h2 : (#(avoidingPerms fun x => g.1 (a, x)) : ℝ) + 1 ≤ numDerangements r := by
        exact_mod_cast h1
      linarith)
    (fun h hh => by
      obtain ⟨g, hg, hgh⟩ := hF _ hh
      refine ⟨⟨g, hg⟩, fun a π hπ => (hI _ _ _).2 (mem_avoidingPerms.2 fun x h0 => ?_)⟩
      exact hgh (a, x) (permLabeling_eq_some.2 ⟨π, hπ, h0⟩))
    (fun h hh h' hle => notMem_badPerms_mono hh hle)
    (fun h hh => assigned_nonempty_of_notMem_badPerms hr0 hh)
    (fun T hQT hT π l ω => by
      have h1 := card_image_lists_le hr0 hq hrq hf (fun g : F => g.1) T
        (fun g a ha => by
          by_contra h0
          exact ha (hQT g (mem_filter.2 ⟨mem_univ _, h0⟩)))
        (fun g h hh hK hL => hT g h hh hK fun a ρ ha => (hI _ _ _).2 (hL a ρ ha)) ω
      have h2 : #(cleanTraces (fun g a => I g π a) (fun g a => a ∈ T g) ω) ≤
          #((univ.filter fun g => ∀ j, ω j ∉ T g).image fun (g : F) (j : Fin l) =>
            avoidingPerms fun x => g.1 (ω j, x)) := by
        refine (card_le_card ?_).trans (card_image_le
          (f := fun (p : Fin l → Finset (Equiv.Perm (Fin r))) j => decide (π ∉ p j)))
        intro y hy
        simp only [cleanTraces, mem_image, mem_filter, mem_univ, true_and] at hy
        obtain ⟨g, hg, rfl⟩ := hy
        refine mem_image.2 ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ g, hg⟩), ?_⟩
        funext j
        simp [I, avoidingPerms]
      have h3 : ∑ i ∈ range (v + 1), l.choose i * B ^ i ≤ (1 + B) ^ v * (1 + l) ^ v := by
        have h4 := TopComb.Piercing.sum_choose_le_pow l v
        rw [← Nat.range_succ_eq_Iic, add_comm l] at h4
        refine le_trans ?_ (Nat.mul_le_mul_left ((1 + B) ^ v) h4)
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        rw [mul_comm]
        refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) i).trans
          (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.1 (mem_range.1 hi))))
      exact_mod_cast h2.trans (h1.trans h3))
  refine ⟨χ, fun J hJ => ?_⟩
  refine (notMem_badPerms.1 (hχ t htn J hJ)).mono
    (Set.iInter_mono fun i => Set.image_mono (face_mono fun x hx => ?_))
  obtain ⟨π, hπ, hi⟩ := permLabeling_eq_some.1 hx
  obtain ⟨rfl, hxJ⟩ := deleteLabels_eq_some.1 hπ
  exact ⟨hi, hxJ⟩

end TopComb.TolerantTverberg
