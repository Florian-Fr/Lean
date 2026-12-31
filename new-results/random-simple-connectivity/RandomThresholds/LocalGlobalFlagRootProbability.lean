import RandomThresholds.LocalGlobalFlagRootCoverage
import RandomThresholds.TopologyFlagRelativeWeight

/-! Actual flag rooted population exclusion from exact relative-code
coverage and sharp first-role child weights. No independent root
assumption and no per-root union loss are used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
namespace RandomThresholds
open Finset Filter Topology MeasureTheory ProbabilityTheory PlanarEnumeration Pruning TriComplex
open scoped Classical BigOperators
noncomputable section

theorem flagRootRoleBudget_range {q H L N cap : ℕ} (hq : q<6*N+1) (hH : H<3*N+8)
    (hN : N≤cap) (hL : L≤cap) :
    max (q+flagRootRoleBudget q H) L≤10000000*(cap+2) := by
  have hs : Nat.sqrt ((H+4+1)*q)≤(H+4+1)+q :=
    (Nat.sqrt_le_sqrt (show (H+4+1)*q≤((H+4+1)+q)^2 by nlinarith)).trans_eq (Nat.sqrt_eq' _)
  unfold flagRootRoleBudget nearSurfaceRoleBound
  rw [max_le_iff]
  constructor
  · nlinarith
  · omega

theorem flagRootBin_noDiag {n L q H : ℕ} {κ : Type*}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (x : FlagRootTaggedCode n L κ) (hx : x∈flagRootBin F C L q H) :
    ∀ t∈flagRootCodeTests C x,¬t.IsDiag := by
  unfold flagRootBin at hx
  split at hx
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact flag_relative_good_no_diag F C _ y hy
  · simp at hx

theorem flagRootBin_weighted {n L q H : ℕ} {κ : Type*}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))
    {ν ν' c E U : ℝ} (hn : 1≤n) (hν : 0<ν) (hν' : ν≤ν') (hc : 0<c) (hc1 : c≤1)
    (hTop : (Nat.card (RelativeMarkedAtlas q (flagRootRoleBudget q H) L 4):ℝ)≤
      ν^q*Real.exp (E*((H+1:ℕ):ℝ)*U))
    (hchild : (∑ y∈firstRoleCandidates F C,(scaledParam 3 c n:ℝ)^(firstRoleCandidate C y).tests.card)≤(ν'/ν)*n) :
    (∑ x∈flagRootBin F C L q H,(scaledParam 3 c n:ℝ)^(flagRootCodeTests C x).card)≤
      Real.exp (E*U)*rootedWeightedTerm 3 (ν'*c^3) c E 0 7 (Real.log (n:ℝ)) U q H := by
  unfold flagRootBin
  split
  · rename_i hb
    rw [Finset.sum_map]
    change (∑ x∈flagRelativeGood (q:=q) (D:=flagRootRoleBudget q H) (L:=L) (b:=4)
      F C (3*q+H-7),(scaledParam 3 c n:ℝ)^(flagRelativeCodeTests C x).card)≤_
    have h := flag_relative_good_weighted_sum F C (scaledParam 3 c n) (3*q+H-7)
      hν hν' (Real.exp_nonneg _) hTop hchild
    have hbudget : 3*q+H-7+7=3*q+H := by omega
    have he := rootedWeightedTerm_eq_actual (a:=3) (n:=n) (q:=q) (h:=H)
      (m:=3*q+H-7) (k0:=7) (ν:=ν') (c:=c) (C:=E) (D:=0) (U:=U)
      (by norm_num) hn (hν.trans_le hν') hc hc1 hbudget
    refine h.trans_eq ?_
    norm_num at he
    rw [← he]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show E*((H:ℝ)+1)*U=E*(H:ℝ)*U+E*U by ring,Real.exp_add]
    ring
  · simp
    unfold rootedWeightedTerm
    positivity

/-- Exact actual root-population vanishing at the original square
count scale. Child mass and cover are inputs from the actual strict
merger candidate family, not assumed spatial independence. -/
theorem flag_actual_root_population_relative {κ : ℕ→Type*}
    {t ν0 ε ν' c C0 : ℝ}
    (ht : 0<t) (ht' : t<1/2) (hν0 : ν0=(fuseZ t)⁻¹) (hν01 : 1≤ν0)
    (hε : 0<ε) (hν' : ν0*Real.exp ε≤ν') (hc : 0<c) (hc1 : c≤1)
    (hρ : ν'*c^3<1) (hC0 : 0≤C0)
    (E : ∀ m, SimpleGraph (Fin m)→Finset (Finset (Fin m))→Prop)
    (L N : ℕ→ℕ)
    (F : ∀ n,Finset (κ n)) (C : ∀ n,κ n→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (hL : ∀ᶠ n in atTop,L n≤crudeRoleCap C0 n)
    (hN : ∀ᶠ n in atTop,N n≤crudeRoleCap C0 n)
    (hInternal : ∀ᶠ n in atTop,∀ a∈F n,(C n a).Internal Sym2.toFinset)
    (hCover : ∀ᶠ n in atTop,∀ G : SimpleGraph (Fin n),∀ P : MergePartition (Fin n),
      PartitionCertified (E n G) P→PartitionSmall (L n) P→∀ V∈P.blocks,
      ∃ a∈F n,(C n a).labels=V ∧ ∀ t∈(C n a).tests,t∈G.edgeSet)
    (hchild : ∀ᶠ n in atTop,
      (∑ y∈firstRoleCandidates (F n) (C n),(scaledParam 3 c n:ℝ)^(firstRoleCandidate (C n) y).tests.card)≤
        (ν'/(ν0*Real.exp ε))*n) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n:ℝ)^4*(scaledParam 3 c n:ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (flagActualRootEvent E L N n) G).card})
      atTop (𝓝 0) := by
  let ν := ν0*Real.exp ε
  have hν : 0<ν := by dsimp [ν]; positivity
  have hν2 : 0<ν' := hν.trans_le hν'
  obtain ⟨A,hA,hcount⟩ := eventually_relative_marked_root_count
    (K:=flagMergerAtlasConstant) (k:=1) (b:=4) (κ:=10000000) ht ht' hν0 hν01 hε hC0
    (by norm_num) flagMergerAtlasConstant_pos
  apply flag_rooted_weighted_population_vanish_overhead
    (κ:=fun n=>FlagRootTaggedCode n (L n) (κ n))
    (ν:=ν') (C:=A) (D:=0) (E0:=A) hν2 hc hc1 hρ (by norm_num) hC0
    (flagActualRootEvent E L N) (fun n=>6*N n+1) (fun n=>3*N n+8)
    (fun n q H=>flagRootBin (F n) (C n) (L n) q H)
    (fun n _ _ x=>flagRootCodeTests (C n) x) (fun n _ _ x=>flagRootCodeTag (C n) x)
  · exact Eventually.of_forall fun n q hq H hH x hx=>flagRootBin_noDiag (F n) (C n) x hx
  · filter_upwards [hcount,hchild,hL,hN,eventually_ge_atTop 1] with n hn hcn hLn hNn hn1
    intro q hq H hH
    apply flagRootBin_weighted (F n) (C n) (ν:=ν) (ν':=ν') (E:=A) hn1 hν hν' hc hc1
    · apply hn q H (flagRootRoleBudget q H) (L n) (flagRootRoleBudget_pos q H) (flagRootRoleBudget_le q H)
      rw [pow_one]
      exact_mod_cast flagRootRoleBudget_range hq hH hNn hLn
    · exact hcn
  · filter_upwards [hInternal,hCover] with n hIn hCov
    intro G S _ hS
    exact flag_actual_root_relative_coverage G E S hS (F n) (C n) hIn (fun P hp hs=>hCov G P hp hs)

#print axioms flag_actual_root_population_relative
#print axioms flagRootBin_weighted
end
end RandomThresholds
