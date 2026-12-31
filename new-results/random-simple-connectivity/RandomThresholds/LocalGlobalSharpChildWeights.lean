import RandomThresholds.LocalGlobalDependentSparse
import RandomThresholds.CandidateMass

/-! Exact first-role weights for the sharp-base atlas count. Singleton
candidate classes contribute exactly n; all small nonsingleton
candidate mass is o(n). Decorating each candidate by one actual
first-role label multiplies its weight by its actual class size.
The (1+o(1)) child factor is absorbed in arbitrary sharp-base slack,
never replaced by an inadmissible constant-to-the-q loss. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace RandomThresholds
variable {V ι κ : Type*} [DecidableEq V]

def firstRoleCandidates (F : Finset κ) (C : κ→TestedCandidate V ι) : Finset (κ×V) :=
  F.biUnion (fun x => ((C x).labels).image (fun v => (x,v)))

def firstRoleCandidate (C : κ→TestedCandidate V ι) (x : κ×V) : TestedCandidate V ι := C x.1

theorem firstRoleCandidates_mem {F : Finset κ} {C : κ→TestedCandidate V ι} {x : κ} {v : V} :
    (x,v)∈firstRoleCandidates F C ↔ x∈F ∧ v∈(C x).labels := by
  classical
  simp [firstRoleCandidates]

theorem firstRoleCandidates_weight (p : unitInterval) (F : Finset κ)
    (C : κ→TestedCandidate V ι) :
    ∑ x∈firstRoleCandidates F C,(p:ℝ)^(firstRoleCandidate C x).tests.card =
      ∑ y∈F,((C y).labels.card:ℝ)*(p:ℝ)^(C y).tests.card := by
  classical
  have hdisj : (↑F : Set κ).PairwiseDisjoint (fun y => ((C y).labels).image (fun v => (y,v))) := by
    intro a ha b hb hab
    change Disjoint ((C a).labels.image (fun v => (a,v))) ((C b).labels.image (fun v => (b,v)))
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,he⟩ := mem_image.mp hy
    exact hab (congrArg Prod.fst he).symm
  unfold firstRoleCandidates
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
  simp [firstRoleCandidate,nsmul_eq_mul]

variable [Fintype V] [DecidableEq ι]

def singletonAugmentedFamily (F : Finset κ) : Finset (V⊕κ) :=
  (univ.image Sum.inl) ∪ (F.image Sum.inr)

def singletonAugmentedCandidate (C : κ→TestedCandidate V ι) :
    V⊕κ→TestedCandidate V ι
  | .inl v => ⟨{v},∅⟩
  | .inr x => C x

theorem singletonAugmented_mass (p : unitInterval) (F : Finset κ) (C : κ→TestedCandidate V ι) :
    ∑ x∈singletonAugmentedFamily (V:=V) F,
      ((singletonAugmentedCandidate C x).labels.card:ℝ)*(p:ℝ)^(singletonAugmentedCandidate C x).tests.card =
      Fintype.card V+∑ x∈F,((C x).labels.card:ℝ)*(p:ℝ)^(C x).tests.card := by
  classical
  have hd : Disjoint ((univ : Finset V).image (Sum.inl : V→V⊕κ)) (F.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,h⟩ := mem_image.mp hy
    contradiction
  unfold singletonAugmentedFamily
  rw [sum_union hd,sum_image (fun _ _ _ _ h => Sum.inl.inj h),
    sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  simp [singletonAugmentedCandidate]

/-- Exact first-role decorated class families: singleton weight is n,
remaining weight is precisely the actual nonsingleton label mass. -/
theorem augmented_firstRole_weight (p : unitInterval) (F : Finset κ) (C : κ→TestedCandidate V ι) :
    ∑ x∈firstRoleCandidates (singletonAugmentedFamily (V:=V) F)
        (singletonAugmentedCandidate C),
      (p:ℝ)^(firstRoleCandidate (singletonAugmentedCandidate C) x).tests.card =
      Fintype.card V+∑ x∈F,((C x).labels.card:ℝ)*(p:ℝ)^(C x).tests.card := by
  rw [firstRoleCandidates_weight,singletonAugmented_mass]

/-- Actual first-role mass ≤ (ν′/ν)n eventually, for *arbitrarily*
small base slack ν′>ν>0. The hypothesis is exactly the normalised
nonsingleton mass from the earlier adaptive-merger theorem. -/
theorem augmented_firstRole_weight_eventually_le {ι κ : ℕ→Type*}
    [∀ n, DecidableEq (ι n)] (p : ℕ→unitInterval)
    (F : ∀ n, Finset (κ n)) (C : ∀ n, κ n→TestedCandidate (Fin n) (ι n))
    {ν ν' : ℝ} (hν : 0<ν) (hν' : ν<ν')
    (hmass : Tendsto (fun n : ℕ =>
      (∑ x∈F n,((C n x).labels.card:ℝ)*(p n:ℝ)^(C n x).tests.card)/(n:ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ∑ x∈firstRoleCandidates (singletonAugmentedFamily (V:=Fin n) (F n))
          (singletonAugmentedCandidate (C n)),
        (p n:ℝ)^(firstRoleCandidate (singletonAugmentedCandidate (C n)) x).tests.card ≤
        (ν'/ν)*(n:ℝ) := by
  have hδ : 0<ν'/ν-1 := sub_pos.mpr ((lt_div_iff₀ hν).mpr (by simpa using hν'))
  filter_upwards [eventually_ge_atTop 1,hmass.eventually_le_const hδ] with n hn hmn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [augmented_firstRole_weight,Fintype.card_fin]
  have h := (div_le_iff₀ hn').mp hmn
  linarith

/-- Choose the sharp entropy slack while preserving subcriticality. -/
theorem exists_sharp_base_slack {ν c : ℝ} {a : ℕ} (_hν : 0<ν) (hc : 0<c)
    (hρ : ν*c^a<1) :
    ∃ ν' : ℝ, ν<ν' ∧ ν'*c^a<1 := by
  have hp : 0<c^a := pow_pos hc _
  have hlt : ν<1/c^a := (lt_div_iff₀ hp).mpr hρ
  obtain ⟨ν',h1,h2⟩ := exists_between hlt
  exact ⟨ν',h1,(lt_div_iff₀ hp).mp h2⟩

/-- The exact weighted atlas bin: valid top codes are counted without
an ordering loss, child codes have actual first-role weights, and
internal/external test counts multiply only after validity checks.
The arbitrary small ν′/ν factor in the child weight is absorbed
into the sharp ν′^q base. -/
theorem sharp_merged_family_weighted_count {q : ℕ} {η : Type*}
    (support : ι→Finset V) (u : Set ι) (hsupport : ∀ t∈u,(support t).Nonempty)
    (p : unitInterval) (F : Finset κ) (B : Finset η)
    (C : κ→TestedCandidate V ι) (top : η→(Fin q→κ)→Finset ι)
    (good : Finset (η×(Fin q→κ))) (r n : ℕ) {ν ν' R : ℝ}
    (hν : 0<ν) (_hν' : ν≤ν') (hR : 0≤R)
    (hTop : (B.card:ℝ)≤ν^q*R)
    (hchild : (∑ y∈F,(p:ℝ)^(C y).tests.card)≤(ν'/ν)*n)
    (hgood : ∀ x∈good,x.1∈B ∧ ∀ i,x.2 i∈F)
    (hinternal : ∀ x∈good, ∀ i,(C (x.2 i)).Internal support)
    (hdisj : ∀ x∈good,(Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C (x.2 i)).labels))
    (hcross : ∀ x∈good,∀ t∈top x.1 x.2,∀ i,¬support t⊆(C (x.2 i)).labels)
    (hu : ∀ x∈good,∀ i,(↑(C (x.2 i)).tests:Set ι)⊆u)
    (htop : ∀ x∈good,(↑(top x.1 x.2):Set ι)⊆u)
    (hr : ∀ x∈good,r≤(top x.1 x.2).card) :
    ∑ x∈good,(p:ℝ)^(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests.card ≤
      (n:ℝ)^q*ν'^q*R*(p:ℝ)^r := by
  classical
  have H := actual_merged_family_first_moment support u hsupport p (fun _ => F) B
    (fun _ => C) top good r hgood hinternal hdisj hcross hu htop hr
  have hsub (x : η×(Fin q→κ)) (hx : x∈good) :
      (↑(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests:Set ι)⊆u := by
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      exact hu x hx i hi
    · exact htop x hx ht
  have he : (∑ x∈good,(setBernoulli u p).real
        (testEvent (mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests)) =
      ∑ x∈good,(p:ℝ)^(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests.card :=
    sum_congr rfl fun x hx => real_testEvent u p _ (hsub x hx)
  rw [he] at H
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at H
  have hsum : 0≤∑ y∈F,(p:ℝ)^(C y).tests.card :=
    sum_nonneg fun _ _ => pow_nonneg p.2.1 _
  have hp := pow_le_pow_left₀ hsum hchild q
  have hp0 := pow_nonneg p.2.1 r
  calc
    _ ≤ (B.card:ℝ)*(p:ℝ)^r*(∑ y∈F,(p:ℝ)^(C y).tests.card)^q := H
    _ ≤ (ν^q*R)*(p:ℝ)^r*(((ν'/ν)*(n:ℝ))^q) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hTop hp0) hp
        (pow_nonneg hsum _) (mul_nonneg (mul_nonneg (pow_nonneg hν.le _) hR) hp0)
    _ = _ := by
      rw [mul_pow,div_pow]
      have hνq : ν^q≠0 := pow_ne_zero _ hν.ne'
      field_simp

#print axioms firstRoleCandidates_weight
#print axioms augmented_firstRole_weight_eventually_le
#print axioms exists_sharp_base_slack
#print axioms sharp_merged_family_weighted_count
end RandomThresholds
