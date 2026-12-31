import RandomThresholds.LocalGlobalFlagRootProbability
import RandomThresholds.LocalGlobalLMRootProbability

/-! The weighted population estimate for every positive fraction, and
for all four-vertex flag root supports rather than one parity pattern. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000
namespace RandomThresholds
open Finset Filter Topology MeasureTheory ProbabilityTheory TriComplex
open AbstractSimplicialComplex PlanarEnumeration Pruning LocalGlobal
open scoped Classical BigOperators
noncomputable section

def flagAllRootEvent (E : ∀ n, SimpleGraph (Fin n) → Finset (Finset (Fin n)) → Prop)
    (L M : ℕ → ℕ) (n : ℕ) (S : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | S ∈ powersetCard 4 (univ : Finset (Fin n)) ∧
    ∃ P : MergePartition (Fin n), PartitionCertified (E n G) P ∧ PartitionSmall (L n) P ∧
      Disjoint S (partitionExceptionalLabels P) ∧
      ∃ C : FlagSquareData G.cliqueComplex, (∀ i,C.vertices i ∈ S) ∧
        ∃ hi : Function.Injective (P.classLabel ∘ C.vertices),
          ((C.project _ P.classLabel hi).cycle _).SmallCertificate
            (originalTriComplex (actualFlagQuotient G.cliqueComplex P.classLabel)) (M n)}

theorem flag_all_root_relative_coverage {n L N : ℕ} {κ : Type*}
    (G : SimpleGraph (Fin n)) (E : ∀ m, SimpleGraph (Fin m)→Finset (Finset (Fin m))→Prop)
    (root : Finset (Fin n))
    (hroot : G∈flagAllRootEvent E (fun _=>L) (fun _=>N) n root)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Sym2 (Fin n)))
    (hInternal : ∀ a∈F,(C a).Internal Sym2.toFinset)
    (hCover : ∀ P : MergePartition (Fin n),PartitionCertified (E n G) P→PartitionSmall L P→∀ V∈P.blocks,
      ∃ a∈F,(C a).labels=V ∧ ∀ t∈(C a).tests,t∈G.edgeSet) :
    ∃ q<6*N+1, ∃ H<3*N+8, ∃ x∈flagRootBin F C L q H,
      flagRootCodeTag C x=root ∧ ∀ t∈flagRootCodeTests C x,t∈G.edgeSet := by
  classical
  obtain ⟨hSquare,P,hCert,hSmall,hDis,Cycle,hCycle,hi,x,hMin,_,hDual,hChi,hFree,hN⟩ := hroot
  let S := mod2FillSupport x
  let q := flagSupportQ G P S
  let H := (flagActualTests G P S).card+7-3*q
  have hS : (↑S:Set (FlagQFace G P))={f | x f≠0} := by ext f; simp [S,mod2FillSupport]
  have hScard : S.card≤N := by
    have he : S=(Finset.univ.filter fun f=>x f≠0) := by
      ext f
      simp [S,mod2FillSupport]
    rw [he]
    exact hN

  letI : Fintype (FlagSupportEdge G P S) := Fintype.ofFinite _
  letI : Fintype (↑S : Set (FlagQFace G P)) := Fintype.ofFinite _
  letI : Fintype ((FlagQX G P).SupportVertex (↑S : Set (FlagQFace G P))) := Fintype.ofFinite _
  have hDual' : (FlagSupport G P S).DualConnected := by
    change ((FlagQX G P).supportComplex (↑S:Set _)).DualConnected
    exact hS.symm ▸ hDual
  have hChi' : (FlagSupport G P S).normalizedChi≤1 := by
    change ((FlagQX G P).supportComplex (↑S:Set _)).normalizedChi≤1
    exact hS.symm ▸ hChi
  let freeBound (T : Set (FlagQFace G P)) : Prop :=
    letI : Fintype T := Fintype.ofFinite _
    letI : Fintype ((FlagQX G P).SupportEdge T) := Fintype.ofFinite _
    ((FlagQX G P).supportComplex T).freeEdges.card≤4
  have hFree0 : freeBound {f | x f≠0} := hFree
  have hFree' : (FlagSupport G P S).freeEdges.card≤4 := by
    change freeBound (↑S:Set _)
    exact hS.symm ▸ hFree0
  have hEdge := ((FlagSupport G P S).flag_small_boundary_defect_identity 4 q
    (flag_support_pure_degree G P S))
  change (Nat.card (FlagSupportEdge G P S):ℤ)-3*q+4+3=
    (FlagSupport G P S).branchSurplus+3*(Nat.card (FlagSupport G P S).NormalVertex-q : ℤ)+
      3*(1-(FlagSupport G P S).normalizedChi)+(4-(FlagSupport G P S).freeEdges.card : ℤ) at hEdge
  have hq := flag_support_label_le G P S
  have htest := flagActualTests_count_ge_edges G P S
  change Nat.card (FlagSupportEdge G P S)≤(flagActualTests G P S).card at htest
  have hdef : ((flagActualTests G P S).card:ℤ)=3*(q:ℤ)-4-3+H := by dsimp [H]; omega
  have hqN : q<6*N+1 := by
    have h1 := flag_supportQ_le_tests G P S
    have h2 := flag_actual_tests_card_le G P S
    omega
  have hHN : H<3*N+8 := by
    have h2 := flag_actual_tests_card_le G P S
    dsimp [H]
    omega
  let z := (FlagQX G P).mod2WordChain (List.ofFn ((Cycle.project _ P.classLabel hi).cycle _).darts)
  letI : Fintype (FlagQFace G P) := Fintype.ofFinite _
  have hMin' : (FlagQX G P).IsMinimumMod2Fill z x := by
    -- The original event uses the subtype enumerator, not the canonical chosen finite enumerator.
    let inst0 : Fintype (FlagQFace G P) := Subtype.fintype _
    have he : (Fintype.ofFinite (FlagQFace G P))=inst0 := Subsingleton.elim _ _
    change @IsMinimumMod2Fill _ _ _ (FlagQX G P) (Fintype.ofFinite _) _ z x
    rw [he]
    exact hMin
  obtain ⟨A,l,hl,hA⟩ := flag_mod2_minimum_marked_code G P S hMin' rfl 4 H hDual' hChi' hFree' hdef
  have htag : ∀ i,Cycle.vertices i∈flagTestLabels G P S := by
    intro i
    exact flag_root_vertex_in_original_tests G P Cycle hi x hMin'.1
      (fun i hn=>Finset.disjoint_left.mp hDis (hCycle i) hn) i
  let F' := flagRealizedCandidates G F C
  have hF' : F'⊆F := filter_subset _ _
  have hC' (V : Finset (Fin n)) (hV : V∈P.blocks) : ∃ a∈F',(C a).labels=V := by
    obtain ⟨a,ha,hA,hreal⟩ := hCover P hCert hSmall V hV
    exact ⟨a,mem_filter.mpr ⟨ha,hreal⟩,hA⟩
  obtain ⟨y,hy,hyTag,hyTests⟩ := flag_actual_code_relative_good (D:=flagRootRoleBudget q H)
    (G:=G) (P:=P) (S:=S) F' C A l hl hA Cycle.vertices htag hC' hSmall
    (fun a ha=>hInternal a (hF' ha)) (fun a ha=>(mem_filter.mp ha).2)
  have hy' := flagRootRelativeGood_mono C hF' _ hy
  have hr : (flagActualTests G P S).card=3*q+H-7 := by omega
  have hrootCard := (mem_powersetCard.mp hSquare).2
  have hsub : univ.image Cycle.vertices⊆root := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hCycle i
  have hxc : (univ.image Cycle.vertices).card=4 := by
    rw [card_image_of_injective _ Cycle.injective,card_univ,Fintype.card_fin]
  have heq := eq_of_subset_of_card_le hsub (by rw [hrootCard,hxc])
  refine ⟨q,hqN,H,hHN,⟨q,H,y⟩,?_,?_,?_⟩
  · rw [flagRootBin,ite_eq_left (by omega : 7≤3*q+H)]
    apply Finset.mem_map.mpr
    exact ⟨y,hr ▸ hy',rfl⟩
  · exact hyTag.trans heq
  · exact hyTests

theorem flag_rooted_weighted_population_vanish_overhead_delta {κ : ℕ→Type*} {ν c C D C0 E0 δ : ℝ}
    (hν : 0<ν) (hc : 0<c) (hc1 : c≤1) (hρ1 : ν*c^3<1)
    (hD : 0≤D) (hC0 : 0≤C0) (hδ : 0<δ)
    (Bad : ∀ n, Finset (Fin n)→Set (SimpleGraph (Fin n)))
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (T : ∀ n, ℕ→ℕ→κ n→Finset (Sym2 (Fin n)))
    (tag : ∀ n, ℕ→ℕ→κ n→Finset (Fin n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, ∀ t∈T n q h x, ¬t.IsDiag)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(scaledParam 3 c n:ℝ)^(T n q h x).card)≤
        Real.exp (E0*smallBoundaryPenalty C0 n)*rootedWeightedTerm 3 (ν*c^3) c C D 7 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), ∀ S∈powersetCard 4 (univ : Finset (Fin n)),
      G∈Bad n S→∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=S ∧
        ∀ t∈T n q h x,t∈G.edgeSet) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | δ*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (Bad n) G).card})
      atTop (𝓝 0) := by
  have hmain := rooted_weighted_population_vanish_overhead (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => powersetCard 4 (univ : Finset (Fin n))) Bad 3 (ν*c^3) c C D 7 (8/3) C0 (δ*c^4) E0
    (by norm_num) (by positivity) hρ1 hD (by norm_num) (by norm_num) hC0 (by positivity)
    Q H F (fun n q h x => {G : SimpleGraph (Fin n) | ∀ t∈T n q h x,t∈G.edgeSet}) tag
    (Eventually.of_forall fun n q hq h hh x hx => (Set.toFinite _).measurableSet)
    (by
      filter_upwards [hT,hweight] with n hTn hwn
      intro q hq h hh
      refine le_trans ?_ (hwn q hq h hh)
      exact le_of_eq (sum_congr rfl fun x hx => flagGraphLaw_real_tests n _ (T n q h x) (hTn q hq h hh x hx)))
    hcover
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hscale : (δ*c^4)*((n:ℝ)^(8/3:ℝ)) = δ*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) := by
    have hPow : (scaledParam 3 c n:ℝ)^4 = c^4*(n:ℝ)^(-(4:ℝ)/3) := by
      rw [scaledParam_coe hn hc.le hc1,mul_pow]
      norm_num
      rw [← Real.rpow_natCast ((n:ℝ)^(-(1/(3:ℝ)))) 4, ← Real.rpow_mul hn0.le]
      norm_num
    have hN : (n:ℝ)^4*(n:ℝ)^(-(4:ℝ)/3) = (n:ℝ)^(8/3:ℝ) := by
      rw [← Real.rpow_natCast (n:ℝ) 4, ← Real.rpow_add hn0]
      norm_num
    rw [hPow]
    calc
      _ = (δ*c^4)*((n:ℝ)^4*(n:ℝ)^(-(4:ℝ)/3)) := by rw [hN]
      _ = _ := by ring
  rw [hscale]

theorem lm_rooted_weighted_population_vanish_overhead_delta {κ : ℕ→Type*} {ν c C D C0 E0 δ : ℝ}
    (hν : 0<ν) (hc : 0<c) (hρ1 : ν*c^2<1) (hD : 0≤D) (hC0 : 0≤C0) (hδ : 0<δ)
    (Bad : ∀ n, Finset (Fin n)→Set (Set (Finset (Fin n))))
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (T : ∀ n, ℕ→ℕ→κ n→Finset (Finset (Fin n)))
    (tag : ∀ n, ℕ→ℕ→κ n→Finset (Fin n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, ∀ t∈T n q h x,t.card=3)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(scaledParam 2 c n:ℝ)^(T n q h x).card)≤
        Real.exp (E0*smallBoundaryPenalty C0 n)*rootedWeightedTerm 2 (ν*c^2) c C D 5 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ Y : Set (Finset (Fin n)), ∀ S∈triangleRoots n,
      Y∈Bad n S→∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=S ∧ Y∈testEvent (T n q h x)) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | δ*(n:ℝ)^3 ≤ (realizedRoots (triangleRoots n) (Bad n) Y).card})
      atTop (𝓝 0) := by
  have hmain := rooted_weighted_population_vanish_overhead (fun n => lmLaw n (scaledParam 2 c n))
    triangleRoots Bad 2 (ν*c^2) c C D 5 3 C0 δ E0
    (by norm_num) (by positivity) hρ1 hD (by norm_num) (by norm_num) hC0 hδ
    Q H F (fun n q h x => testEvent (T n q h x)) tag
    (Eventually.of_forall fun n q hq h hh x hx => (Set.toFinite _).measurableSet)
    (by
      filter_upwards [hT,hweight] with n hTn hwn
      intro q hq h hh
      refine le_trans ?_ (hwn q hq h hh)
      exact le_of_eq (sum_congr rfl fun x hx => lmLaw_real_tests n _ (T n q h x) (hTn q hq h hh x hx)))
    hcover
  refine hmain.congr ?_
  intro n
  rw [show δ*(n:ℝ)^(3:ℝ)=δ*(n:ℝ)^3 by norm_num]

theorem flag_all_root_population_relative_delta {κ : ℕ→Type*}
    {t ν0 ε ν' c C0 δ : ℝ}
    (ht : 0<t) (ht' : t<1/2) (hν0 : ν0=(fuseZ t)⁻¹) (hν01 : 1≤ν0)
    (hε : 0<ε) (hν' : ν0*Real.exp ε≤ν') (hc : 0<c) (hc1 : c≤1)
    (hρ : ν'*c^3<1) (hC0 : 0≤C0) (hδ : 0<δ)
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
      {G | δ*((n:ℝ)^4*(scaledParam 3 c n:ℝ)^4) ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (flagAllRootEvent E L N n) G).card})
      atTop (𝓝 0) := by
  let ν := ν0*Real.exp ε
  have hν : 0<ν := by dsimp [ν]; positivity
  have hν2 : 0<ν' := hν.trans_le hν'
  obtain ⟨A,hA,hcount⟩ := eventually_relative_marked_root_count
    (K:=flagMergerAtlasConstant) (k:=1) (b:=4) (κ:=10000000) ht ht' hν0 hν01 hε hC0
    (by norm_num) flagMergerAtlasConstant_pos
  apply flag_rooted_weighted_population_vanish_overhead_delta
    (κ:=fun n=>FlagRootTaggedCode n (L n) (κ n))
    (ν:=ν') (C:=A) (D:=0) (E0:=A) hν2 hc hc1 hρ (by norm_num) hC0 hδ
    (flagAllRootEvent E L N) (fun n=>6*N n+1) (fun n=>3*N n+8)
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
    exact flag_all_root_relative_coverage G E S hS (F n) (C n) hIn (fun P hp hs=>hCov G P hp hs)

theorem lm_actual_root_population_relative_delta {κ : ℕ→Type}
    {ε ν' c C0 δ : ℝ} (hε : 0<ε) (hν' : (256/27:ℝ)*Real.exp ε≤ν')
    (hc : 0<c) (hc1 : c≤1) (hρ : ν'*c^2<1) (hC0 : 0≤C0) (hδ : 0<δ)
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
      {Y | δ*(n:ℝ)^3 ≤ (realizedRoots (triangleRoots n) (lmActualRootEvent E L N n) Y).card})
      atTop (𝓝 0) := by
  let ν := (256/27:ℝ)*Real.exp ε
  have hν : 0<ν := by dsimp [ν]; positivity
  have hν2 : 0<ν' := hν.trans_le hν'
  obtain ⟨A,hA,hcount⟩ := eventually_relative_ordinary_root_count
    (K:=lmRootEntropyK) (k:=6) (b:=3) (κ:=1000000000) hε hC0
    (by norm_num) lmRootEntropyK_pos
  apply lm_rooted_weighted_population_vanish_overhead_delta
    (κ:=fun n=>RelativeGridIndex (LMRootAtlas (L n)) (κ n×Fin n))
    (ν:=ν') (C:=A) (D:=0) (E0:=A) hν2 hc hρ (by norm_num) hC0 hδ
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

#print axioms flag_all_root_relative_coverage
#print axioms flag_rooted_weighted_population_vanish_overhead_delta
#print axioms lm_rooted_weighted_population_vanish_overhead_delta
#print axioms flag_all_root_population_relative_delta
#print axioms lm_actual_root_population_relative_delta
end
end RandomThresholds
