import RandomThresholds.LocalGlobalSharpChildWeights
import RandomThresholds.LocalGlobalNearSurfaceProbability

/-! Actual valid tuple counts imply the exact small-boundary and
near-surface scalar bin estimates. The code-family count is the only
unproved input here, supplied by the geometric atlas reconstruction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
namespace RandomThresholds
variable {V ι κ η : Type*} [DecidableEq V] [DecidableEq ι] [Fintype V]

/-- Crude sparsity needs no first-role decoration. Its augmented
candidate weight is at most the augmented first-role mass, which is
eventually ≤2n when the nonsingleton label mass is o(n). -/
theorem augmented_candidate_weight_eventually_le_two_n {ι κ : ℕ→Type*}
    [∀ n, DecidableEq (ι n)] (p : ℕ→unitInterval)
    (F : ∀ n, Finset (κ n)) (C : ∀ n, κ n→TestedCandidate (Fin n) (ι n))
    (hne : ∀ᶠ n in atTop, ∀ y∈F n,(C n y).labels.Nonempty)
    (hmass : Tendsto (fun n : ℕ =>
      (∑ x∈F n,((C n x).labels.card:ℝ)*(p n:ℝ)^(C n x).tests.card)/(n:ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ∑ x∈singletonAugmentedFamily (V:=Fin n) (F n),
        (p n:ℝ)^(singletonAugmentedCandidate (C n) x).tests.card ≤ 2*(n:ℝ) := by
  have hw := augmented_firstRole_weight_eventually_le p F C
    (show (0:ℝ)<1 by norm_num) (show (1:ℝ)<2 by norm_num) hmass
  filter_upwards [hne,hw] with n hnen hwn
  have hmass' := augmented_firstRole_weight (p n) (F n) (C n)
  rw [hmass'] at hwn
  simp only [div_one,Fintype.card_fin] at hwn
  calc
    _ ≤ ∑ x∈singletonAugmentedFamily (V:=Fin n) (F n),
        ((singletonAugmentedCandidate (C n) x).labels.card:ℝ)*
          (p n:ℝ)^(singletonAugmentedCandidate (C n) x).tests.card := by
      apply Finset.sum_le_sum
      intro x hx
      have hpos : 1≤(singletonAugmentedCandidate (C n) x).labels.card := by
        cases x with
        | inl v => simp [singletonAugmentedCandidate]
        | inr y =>
          have hy : y∈F n := by
            simp [singletonAugmentedFamily] at hx
            exact hx
          exact Finset.card_pos.mpr (hnen y hy)
      have hpos' : (1:ℝ)≤(singletonAugmentedCandidate (C n) x).labels.card := by exact_mod_cast hpos
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpos'
        (pow_nonneg (p n).property.1 _)
    _ = _ := singletonAugmented_mass (p n) (F n) (C n)
    _ ≤ _ := by simpa using hwn

/-- Sharp small-boundary bin with literal actual top-test budget
r+j+a=a q+H. The child mass is allowed arbitrarily small slack
ν′/ν; both code validity and original test sets are actual. -/
theorem sharp_smallBoundary_merged_bin_bound {q j H r a n : ℕ}
    (support : ι→Finset V) (u : Set ι) (hsupport : ∀ t∈u,(support t).Nonempty)
    (F : Finset κ) (B : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) (good : Finset (η×(Fin q→κ)))
    {ν ν' c E U : ℝ}
    (ha : 0<a) (hn : 1≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hbudget : r+j+a=a*q+H)
    (hcut : smallBoundaryCut (ν'*c^a) (Real.log (n:ℝ)) q j)
    (hTop : (B.card:ℝ)≤ν^q*Real.exp (E*((j:ℝ)+H+1)*U))
    (hchild : (∑ y∈F,(scaledParam a c n:ℝ)^(C y).tests.card)≤(ν'/ν)*n)
    (hgood : ∀ x∈good,x.1∈B ∧ ∀ i,x.2 i∈F)
    (hinternal : ∀ x∈good, ∀ i,(C (x.2 i)).Internal support)
    (hdisj : ∀ x∈good,(Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C (x.2 i)).labels))
    (hcross : ∀ x∈good,∀ t∈top x.1 x.2,∀ i,¬support t⊆(C (x.2 i)).labels)
    (hu : ∀ x∈good,∀ i,(↑(C (x.2 i)).tests:Set ι)⊆u)
    (htop : ∀ x∈good,(↑(top x.1 x.2):Set ι)⊆u)
    (hr : ∀ x∈good,r≤(top x.1 x.2).card) :
    ∑ x∈good,(scaledParam a c n:ℝ)^(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests.card ≤
      smallBoundaryTerm a (ν'*c^a) c E (Real.log (n:ℝ)) U q j H := by
  have h := sharp_merged_family_weighted_count support u hsupport (scaledParam a c n) F B C top good r n
    hν hν' (Real.exp_nonneg _) hTop hchild hgood hinternal hdisj hcross hu htop hr
  unfold smallBoundaryTerm
  rw [ite_eq_left hcut,← smallBoundaryWeight_eq_actual ha hn (hν.trans_le hν') hc hc1 hbudget]
  exact h

/-- Sharp near-surface bin with the genuine integer ceiling budget.
No replacement of p or ρ by an asymptotically weaker base. -/
theorem sharp_nearSurface_merged_bin_bound {q H a n : ℕ}
    (support : ι→Finset V) (u : Set ι) (hsupport : ∀ t∈u,(support t).Nonempty)
    (F : Finset κ) (B : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) (good : Finset (η×(Fin q→κ)))
    {ν ν' c E D β b U : ℝ}
    (ha : 0<a) (hn : 2≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hcut : b*Real.log (n:ℝ)≤(q:ℝ))
    (hTop : (B.card:ℝ)≤ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2+E*(H:ℝ)*U))
    (hchild : (∑ y∈F,(scaledParam a c n:ℝ)^(C y).tests.card)≤(ν'/ν)*n)
    (hgood : ∀ x∈good,x.1∈B ∧ ∀ i,x.2 i∈F)
    (hinternal : ∀ x∈good, ∀ i,(C (x.2 i)).Internal support)
    (hdisj : ∀ x∈good,(Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C (x.2 i)).labels))
    (hcross : ∀ x∈good,∀ t∈top x.1 x.2,∀ i,¬support t⊆(C (x.2 i)).labels)
    (hu : ∀ x∈good,∀ i,(↑(C (x.2 i)).tests:Set ι)⊆u)
    (htop : ∀ x∈good,(↑(top x.1 x.2):Set ι)⊆u)
    (hr : ∀ x∈good,nearSurfaceBudget a β (Real.log (n:ℝ)) q+H≤(top x.1 x.2).card) :
    ∑ x∈good,(scaledParam a c n:ℝ)^(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests.card ≤
      nearSurfaceTerm a (ν'*c^a) c E D β b (Real.log (n:ℝ)) U q H := by
  have h := sharp_merged_family_weighted_count support u hsupport (scaledParam a c n) F B C top good
    (nearSurfaceBudget a β (Real.log (n:ℝ)) q+H) n
    hν hν' (Real.exp_nonneg _) hTop hchild hgood hinternal hdisj hcross hu htop hr
  unfold nearSurfaceTerm
  rw [ite_eq_left hcut]
  exact h.trans (nearSurfaceWeight_ge_actual ha hn (hν.trans_le hν') hc hc1)

#print axioms augmented_candidate_weight_eventually_le_two_n
#print axioms sharp_smallBoundary_merged_bin_bound
#print axioms sharp_nearSurface_merged_bin_bound
end RandomThresholds
