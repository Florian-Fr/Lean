import RandomThresholds.LocalGlobalLMRootCoverage
import RandomThresholds.LocalGlobalRootedOverhead

/-! Actual faithful LM rooted population exclusion using the exact
trigon/digon relative-code coverage and independent original tests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
namespace RandomThresholds
open Finset Filter Topology MeasureTheory ProbabilityTheory TriComplex LocalGlobal
open scoped Classical BigOperators
noncomputable section

def lmRootEntropyK : ℕ := 24000000
theorem lmRootEntropyK_pos : 1≤lmRootEntropyK := by decide

theorem lmRootCodeBudget_le (q H : ℕ) :
    lmSmallCodeBudget q 3 H≤mergerRoleBudget lmRootEntropyK q (H+1) := by
  have h := lmSmallCodeBudget_le q 3 H
  have hs : (H+3+1)*q ≤4*((H+1)*q) := by nlinarith
  have hlt : (H+3+1)*q<(4*(Nat.sqrt ((H+1)*q)+1))^2 := by
    have hsq := (Nat.sqrt_lt').mp (show Nat.sqrt ((H+1)*q)<Nat.sqrt ((H+1)*q)+1 by omega)
    nlinarith
  have hr := (Nat.sqrt_lt').mpr hlt
  refine h.trans ?_
  unfold mergerRoleBudget lmRootEntropyK
  omega

theorem lmRootRoleBudget_range {q H L N cap : ℕ} (hq : q<6*N+1)
    (hH : H<(6*N*L)^3+6) (hN : N≤cap) (hL : L≤cap) :
    max (q+lmSmallCodeBudget q 3 H) L ≤1000000000*(cap+2)^6 := by
  let x := cap+2
  have hx : 1≤x := by dsimp [x]; omega
  have hx6 : x≤x^6 := le_self_pow₀ hx (by decide)
  have hx1 : 1≤x^6 := one_le_pow₀ hx
  have hcx : cap≤x^6 := (by dsimp [x]; omega : cap≤x).trans hx6
  have hq6 : q≤6*x^6 := by nlinarith
  have hp : (6*N*L)^3≤216*x^6 := by
    calc
      _≤(6*x*x)^3 := Nat.pow_le_pow_left (by gcongr <;> omega) _
      _=_ := by ring
  have hH6 : H≤221*x^6 := by nlinarith
  let R := 3*H+3+1
  have hR : R≤667*x^6 := by dsimp [R]; nlinarith
  have hr : Nat.sqrt (R*q)≤R+q :=
    (Nat.sqrt_le_sqrt (show R*q≤(R+q)^2 by nlinarith)).trans_eq (Nat.sqrt_eq' _)
  unfold lmSmallCodeBudget nearSurfaceRoleBound
  change max (q+200000*(R+1+(R+Nat.sqrt (R*q)))) L≤1000000000*x^6
  rw [max_le_iff]
  constructor
  · nlinarith
  · omega

theorem lmRootBin_tests_valid {n L q H : ℕ} {κ : Type}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (x : RelativeGridIndex (LMRootAtlas L) (κ×Fin n)) (hx : x∈lmRootBin F C L q H) :
    ∀ t∈relativeGridTests (firstRoleCandidate C) (lmRootTop C) x,t.card=3 := by
  have h := relativeGridFamily_tests_subset lmRootBinTestCount lmRootBinActive id
    (↑(sparseLMUniverse n):Set _) (firstRoleCandidates F C)
    (fun _ _ _=>@Finset.univ _ (Fintype.ofFinite _)) (firstRoleCandidate C) (lmRootTop C) hx
  intro t ht
  exact sparseLMUniverse_card t (h ht)

theorem lmRootBin_weighted {n L q H : ℕ} {κ : Type}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    {ν ν' c E U : ℝ} (hn : 1≤n) (hν : 0<ν) (hν' : ν≤ν') (hc : 0<c) (hc1 : c≤1)
    (hTop : (Nat.card (LMRootAtlas L q 0 H):ℝ)≤ν^q*Real.exp (E*((H+1:ℕ):ℝ)*U))
    (hchild : (∑ y∈firstRoleCandidates F C,(scaledParam 2 c n:ℝ)^(firstRoleCandidate C y).tests.card)≤(ν'/ν)*n) :
    (∑ x∈lmRootBin F C L q H,(scaledParam 2 c n:ℝ)^(relativeGridTests
      (firstRoleCandidate C) (lmRootTop C) x).card)≤
      Real.exp (E*U)*rootedWeightedTerm 2 (ν'*c^2) c E 0 5 (Real.log (n:ℝ)) U q H := by
  letI : Fintype (LMRootAtlas L q 0 H) := Fintype.ofFinite _
  let r := 2*q+H-5
  let η := LMRootAtlas L q 0 H
  let top := lmRootTop (L:=L) C q 0 H
  let u := (↑(sparseLMUniverse n):Set (Finset (Fin n)))
  let G := relativeGoodBin q r id u (firstRoleCandidates F C) (univ : Finset η) (firstRoleCandidate C) top
  have hv (x : η×(Fin q→κ×Fin n)) (hx : x∈G) :=
    (mem_relativeGoodBin_iff id u (firstRoleCandidates F C) (univ : Finset η) (firstRoleCandidate C) top x).mp hx
  unfold lmRootBin
  rw [relativeGridFamily_weight]
  split_ifs with ha
  · have hbudget : r+5=2*q+H := by unfold lmRootBinActive at ha; dsimp [r]; omega
    have hTop' : ((univ : Finset η).card:ℝ)≤ν^q*Real.exp (0*(Real.log ((q:ℝ)+2))^2+E*(H:ℝ)*U+E*U) := by
      rw [card_univ,← Nat.card_eq_fintype_card]
      refine hTop.trans_eq ?_
      congr 2
      push_cast
      ring
    have h := sharp_rooted_merged_bin_bound_overhead (q:=q) (H:=H) (r:=r) (a:=2) (n:=n) (k0:=5)
      (ν:=ν) (ν':=ν') (c:=c) (E:=E) (D:=0) (U:=U) (E0:=E)
      (id : Finset (Fin n)→Finset (Fin n)) u
      (fun t ht=>card_pos.mp (show 0<t.card from by rw [sparseLMUniverse_card t ht]; decide))
      (firstRoleCandidates F C) (univ : Finset η) (firstRoleCandidate C) top G
      (by decide) hn hc hc1 hν hν' hbudget hTop' hchild
      (fun x hx=>⟨(hv x hx).1,(hv x hx).2.1⟩)
      (fun x hx=>(hv x hx).2.2.1)
      (fun x hx=>(hv x hx).2.2.2.1)
      (fun x hx=>(hv x hx).2.2.2.2.1)
      (fun x hx=>(hv x hx).2.2.2.2.2.1)
      (fun x hx=>(hv x hx).2.2.2.2.2.2.1)
      (fun x hx=>(hv x hx).2.2.2.2.2.2.2)
    exact h
  · unfold rootedWeightedTerm
    positivity

theorem lm_actual_root_population_relative {κ : ℕ→Type}
    {ε ν' c C0 : ℝ} (hε : 0<ε) (hν' : (256/27:ℝ)*Real.exp ε≤ν')
    (hc : 0<c) (hc1 : c≤1) (hρ : ν'*c^2<1) (hC0 : 0≤C0)
    (E : ∀ m, Set (Finset (Fin m))→Finset (Finset (Fin m))→Prop)
    (L N : ℕ→ℕ)
    (F : ∀ n,Finset (κ n)) (C : ∀ n,κ n→TestedCandidate (Fin n) (Finset (Fin n)))
    (hL : ∀ᶠ n in atTop,L n≤crudeRoleCap C0 n)
    (hN : ∀ᶠ n in atTop,N n≤crudeRoleCap C0 n)
    (hCover : ∀ᶠ n in atTop,∀ Y : Set (Finset (Fin n)),∀ P : MergePartition (Fin n),
      PartitionCertified (E n Y) P→PartitionSmall (L n) P→LMSparseCovered Y P (F n) (C n) (L n))
    (hchild : ∀ᶠ n in atTop,
      (∑ y∈firstRoleCandidates (F n) (C n),(scaledParam 2 c n:ℝ)^(firstRoleCandidate (C n) y).tests.card)≤
        (ν'/((256/27:ℝ)*Real.exp ε))*n) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n:ℝ)^3/192 ≤ (realizedRoots (triangleRoots n) (lmActualRootEvent E L N n) Y).card})
      atTop (𝓝 0) := by
  let ν := (256/27:ℝ)*Real.exp ε
  have hν : 0<ν := by dsimp [ν]; positivity
  have hν2 : 0<ν' := hν.trans_le hν'
  obtain ⟨A,hA,hcount⟩ := eventually_relative_ordinary_root_count
    (K:=lmRootEntropyK) (k:=6) (b:=3) (κ:=1000000000) hε hC0
    (by norm_num) lmRootEntropyK_pos
  apply lm_rooted_weighted_population_vanish_overhead
    (κ:=fun n=>RelativeGridIndex (LMRootAtlas (L n)) (κ n×Fin n))
    (ν:=ν') (C:=A) (D:=0) (E0:=A) hν2 hc hρ (by norm_num) hC0
    (lmActualRootEvent E L N) (fun n=>6*N n+1) (fun n=>(6*N n*L n)^3+6)
    (fun n q H=>lmRootBin (F n) (C n) (L n) q H)
    (fun n _ _ x=>relativeGridTests (firstRoleCandidate (C n)) (lmRootTop (C n)) x)
    (fun n _ _ x=>relativeGridTag (lmRootTag (C n)) x)
  · exact Eventually.of_forall fun n q hq H hH x hx=>lmRootBin_tests_valid (F n) (C n) x hx
  · filter_upwards [hcount,hchild,hL,hN,eventually_ge_atTop 1] with n hn hcn hLn hNn hn1
    intro q hq H hH
    apply lmRootBin_weighted (F n) (C n) (ν:=ν) (ν':=ν') (E:=A) hn1 hν hν' hc hc1
    · apply hn q H (lmSmallCodeBudget q 3 H) (L n) (lmSmallCodeBudget_pos q 3 H) (lmRootCodeBudget_le q H)
      exact_mod_cast lmRootRoleBudget_range hq hH hNn hLn
    · exact hcn
  · filter_upwards [hCover] with n hCov
    intro Y S _ hS
    exact lm_actual_root_relative_coverage Y E S hS (F n) (C n) (fun P hp hs=>hCov Y P hp hs)

#print axioms lmRootCodeBudget_le
#print axioms lmRootRoleBudget_range
#print axioms lmRootBin_weighted
#print axioms lm_actual_root_population_relative
end
end RandomThresholds
