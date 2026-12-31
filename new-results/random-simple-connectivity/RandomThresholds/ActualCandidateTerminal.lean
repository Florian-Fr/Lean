import RandomThresholds.CandidateCoverage
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open TopComb.RandomGraph

theorem tagged_test_union {κ ι : Type} (N K : ℕ) (F : ℕ→ℕ→Finset κ)
    (T : κ→Finset ι) :
    (⋃ w∈taggedCandidateFamily N K F,testEvent (T w.2.2)) =
    ⋃ i∈range N,⋃ j∈range K,⋃ w∈F i j,testEvent (T w) := by
  ext ω
  simp only [Set.mem_iUnion,exists_prop,mem_range]
  constructor
  · rintro ⟨⟨i,j,w⟩,hw,ht⟩
    obtain ⟨hi,hj,hc⟩ := (mem_taggedCandidateFamily_iff N K F i j w).mp hw
    exact ⟨i,hi,j,hj,w,hc,ht⟩
  · rintro ⟨i,hi,j,hj,w,hw,ht⟩
    exact ⟨(i,j,w),(mem_taggedCandidateFamily_iff N K F i j w).mpr ⟨hi,hj,hw⟩,ht⟩

/-- Actual terminal quotient at a sharp subcritical base, assuming only the
bounded local decoder and its proved count (independent of sampled graph).
Both random population bounds are derived here for literal finite candidates. -/
theorem flag_terminal_of_bounded_atlases {c ν β : ℝ}
    (hc : 0<c) (hc1 : c ≤ 1) (hν : 1 ≤ ν) (hr1 : ν*c^3<1)
    (hβ : 1+β*Real.log (ν*c^3)<0)
    (M cap : ℕ→ℕ) (hL : ∀ᶠ n : ℕ in atTop, 1<⌈β*Real.log (n:ℝ)⌉₊+1)
    (hcap : ∀ n : ℕ, let L:=⌈β*Real.log (n:ℝ)⌉₊+1; L≤cap n ∧ M n*L≤cap n)
    (A : ℕ→ℝ) (hA : ∀ᶠ n in atTop,1 ≤ A n)
    (B : ℕ→ℕ→ℕ→ℕ→Type) [∀ n q W h,Fintype (B n q W h)]
    (hB : ∀ᶠ n in atTop,∀ q W h,(Fintype.card (B n q W h):ℝ) ≤ ν^q*(A n)^h)
    (decode : ∀ n q W h,B n q W h→(Fin W→Fin n)→Finset (Sym2 (Fin n)))
    (hsupply : ∀ n G F T,FlagTopEligible G (M n) F T → F.card≤cap n → T.card-3*(F.card-1)≤(cap n)^3 →
      ∃ (b : B n F.card (T.biUnion Sym2.toFinset).card (T.card-3*(F.card-1)))
        (l : Fin (T.biUnion Sym2.toFinset).card→Fin n),
        decode n _ _ _ b l=T ∧ univ.image l=T.biUnion Sym2.toFinset)
    (hsmall : Tendsto (fun n => candidateBinFactor ν (A n) 3 (⌈β*Real.log (n:ℝ)⌉₊+1-2+2)
        ((cap n)^3+2)*(scaledParam 3 c n:ℝ)) atTop (𝓝 0))
    (hlarge : Tendsto (fun n => candidateBinFactor ν (A n) 3 (⌈β*Real.log (n:ℝ)⌉₊+(cap n+1)+1)
        ((cap n)^3+2)*(scaledParam 3 c n:ℝ)) atTop (𝓝 0)) :
    WHP (scaledParam 3 c) (fun n G => ∃ P,
      LowerTerminal (flagMergerObstruction G (M n)) (⌈β*Real.log (n:ℝ)⌉₊+1) ((n:ℝ)/10000000) P) := by
  let L := fun n : ℕ=>⌈β*Real.log (n:ℝ)⌉₊+1
  let small := fun n=>taggedCandidateFamily (L n-2) ((cap n)^3+1)
    (fun i j=>globalCandidateFamily (i+2) n (1+j) 3 3 Sym2.toFinset (decode n))
  let large := fun n=>taggedCandidateFamily (cap n+1) ((cap n)^3+1)
    (fun i j=>globalCandidateFamily (L n+i) n (1+j) 3 3 Sym2.toFinset (decode n))
  let C := fun n (w : ℕ×ℕ×TestedCandidate (Fin n) (Sym2 (Fin n)))=>w.2.2
  have hmass := actual_candidate_bin_mass (d:=3) (b:=1) (C:=3) (by decide) (by decide)
    hc hc1 hν hr1 (fun n=>L n-2) (fun n=>(cap n)^3+1) A hA B hB
    (fun _=>Sym2.toFinset) decode (fun _=>Set.univ) (fun _ t=>t)
    (fun _ _=>⟨rfl,rfl,Set.subset_univ _⟩) (by simpa [L] using hsmall)
  have hbig := actual_candidate_bin_oversized (d:=3) (b:=1) (C:=3) (β:=β)
    (by decide) (by decide) hc hc1 hν hr1 hβ (fun n=>cap n+1) (fun n=>(cap n)^3+1)
    A hA B hB (fun _=>Sym2.toFinset) decode (fun _=>Set.univ) (fun _ t=>t)
    (fun _ _=>⟨rfl,rfl,Set.subset_univ _⟩) (by simpa using hlarge)
  apply flag_actual_merger_terminal_whp L M small C large (fun n w=>(C n w).tests) hL
  · apply hbig.congr' (Eventually.of_forall fun n=>?_)
    congr 1
    dsimp [large,C]
    rw [tagged_test_union]
    simp only [L,Nat.add_assoc,Nat.add_comm 1]
  · exact hmass
  · intro n ω F hF hd hc' he hLn
    obtain ⟨w,hw,_,hr⟩ := flag_large_bin_coverage (SimpleGraph.fromEdgeSet ω) (M n) (L n) (cap n)
      (hcap n).2 (B n) (decode n) (hsupply n _) F hF hd hc' he hLn
    refine ⟨w,hw,?_⟩
    intro e he'
    have h := hr e he'
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h
    exact h.1
  · intro n ω A' hA'
    obtain ⟨w,hw,hl,hr⟩ := flag_small_bin_coverage (SimpleGraph.fromEdgeSet ω) (M n) (L n) (cap n)
      (hcap n).1 (B n) (decode n) (hsupply n _) hA'
    refine ⟨w,hw,hl,?_⟩
    intro e he
    have h := hr e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h
    exact h.1

theorem lm_terminal_of_bounded_atlases {c ν β : ℝ}
    (hc : 0<c) (hc1 : c ≤ 1) (hν : 1 ≤ ν) (hr1 : ν*c^2<1)
    (hβ : 1+β*Real.log (ν*c^2)<0)
    (M cap : ℕ→ℕ) (allow : ℕ→ℕ→ℕ) (hL : ∀ᶠ n : ℕ in atTop, 1<⌈β*Real.log (n:ℝ)⌉₊+1)
    (hcap : ∀ n : ℕ, let L:=⌈β*Real.log (n:ℝ)⌉₊+1; L≤cap n ∧ M n*L≤cap n)
    (A : ℕ→ℝ) (hA : ∀ᶠ n in atTop,1 ≤ A n)
    (B : ℕ→ℕ→ℕ→ℕ→Type) [∀ n q W h,Fintype (B n q W h)]
    (hB : ∀ᶠ n in atTop,∀ q W h,(Fintype.card (B n q W h):ℝ) ≤ ν^q*(A n)^h)
    (decode : ∀ n q W h,B n q W h→(Fin W→Fin n)→Finset (LMTestCoord n))
    (hsupply : ∀ n Y F T,LMTopEligible Y (M n) (allow n) F T → F.card≤cap n → T.card-2*(F.card-1)≤(cap n)^3 →
      ∃ (b : B n F.card (T.biUnion Subtype.val).card (T.card-2*(F.card-1)))
        (l : Fin (T.biUnion Subtype.val).card→Fin n),
        decode n _ _ _ b l=T ∧ univ.image l=T.biUnion Subtype.val)
    (hsmall : Tendsto (fun n => candidateBinFactor ν (A n) 2 (⌈β*Real.log (n:ℝ)⌉₊+1-2+2)
        ((cap n)^3+3)*(scaledParam 2 c n:ℝ)) atTop (𝓝 0))
    (hlarge : Tendsto (fun n => candidateBinFactor ν (A n) 2 (⌈β*Real.log (n:ℝ)⌉₊+(cap n+1)+1)
        ((cap n)^3+3)*(scaledParam 2 c n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∃ P, LowerTerminal (lmMergerObstruction Y (M n) (allow n)) (⌈β*Real.log (n:ℝ)⌉₊+1) ((n:ℝ)/1000) P}) atTop (𝓝 1) := by
  let L := fun n : ℕ=>⌈β*Real.log (n:ℝ)⌉₊+1
  let small := fun n=>taggedCandidateFamily (L n-2) ((cap n)^3+1)
    (fun i j=>globalCandidateFamily (i+2) n (2+j) 2 2 Subtype.val (decode n))
  let large := fun n=>taggedCandidateFamily (cap n+1) ((cap n)^3+1)
    (fun i j=>globalCandidateFamily (L n+i) n (2+j) 2 2 Subtype.val (decode n))
  let C := fun n (w : ℕ×ℕ×TestedCandidate (Fin n) (LMTestCoord n))=>lmDecodedCandidate w.2.2
  have hmass := actual_candidate_bin_mass (d:=2) (b:=2) (C:=2) (by decide) (by decide)
    hc hc1 hν hr1 (fun n=>L n-2) (fun n=>(cap n)^3+1) A hA B hB
    (fun _=>Subtype.val) decode (fun n=>{s : Finset (Fin n) | s.card=3}) (fun _ t=>lmDecodedCandidate t)
    (fun _ t=>⟨rfl,lmDecodedCandidate_tests_card t,lmDecodedCandidate_tests_valid t⟩) (by simpa [L] using hsmall)
  have hbig := actual_candidate_bin_oversized (d:=2) (b:=2) (C:=2) (β:=β)
    (by decide) (by decide) hc hc1 hν hr1 hβ (fun n=>cap n+1) (fun n=>(cap n)^3+1)
    A hA B hB (fun _=>Subtype.val) decode (fun n=>{s : Finset (Fin n) | s.card=3}) (fun _ t=>lmDecodedCandidate t)
    (fun _ t=>⟨rfl,lmDecodedCandidate_tests_card t,lmDecodedCandidate_tests_valid t⟩) (by simpa using hlarge)
  apply lm_actual_merger_terminal_whp L M allow small C large (fun n w=>(C n w).tests)
    (fun n w hw=>lmDecodedCandidate_tests_valid w.2.2) hL
  · apply hbig.congr' (Eventually.of_forall fun n=>?_)
    change _ = (setBernoulli _ _).real _
    congr 1
    dsimp [large,C]
    rw [tagged_test_union _ _ _ (fun w : TestedCandidate (Fin n) (LMTestCoord n)=>(lmDecodedCandidate w).tests)]
    simp only [L,Nat.add_assoc,Nat.add_comm 1]
  · exact hmass
  · intro n Y F hF hd hc' he hLn
    obtain ⟨w,hw,_,hr⟩ := lm_large_bin_coverage Y (M n) (L n) (cap n) (allow n)
      (hcap n).2 (B n) (decode n) (hsupply n _) F hF hd hc' he hLn
    exact ⟨w,hw,hr⟩
  · intro n Y A' hA'
    exact lm_small_bin_coverage Y (M n) (L n) (cap n) (allow n)
      (hcap n).1 (B n) (decode n) (hsupply n _) hA'

end RandomThresholds
