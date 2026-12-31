import RandomThresholds.ActualCandidateBins
import RandomThresholds.CandidateMass
import RandomThresholds.QuasiPolylog
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds

/-- Fixed sharp base and uniform overhead at the allowed original-label cutoff. -/
def candidateBinFactor (ν A : ℝ) (C S K : ℕ) : ℝ :=
  ν*A*((S:ℝ)^4+1)^C*((S:ℝ)+1)^3*((K:ℝ)+1)

theorem globalCandidateFamily_count_uniform {s n H C d S K : ℕ} {ν A : ℝ}
    (hν : 1 ≤ ν) (hA : 1 ≤ A) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hsS : s ≤ S) (hHK : H ≤ K)
    {B : ℕ→ℕ→ℕ→Type} [∀ q W h,Fintype (B q W h)]
    (hB : ∀ q W h,(Fintype.card (B q W h):ℝ) ≤ ν^q*A^h)
    {ι : Type} [DecidableEq ι] (support : ι→Finset (Fin n))
    (decode : ∀ q W h,B q W h→(Fin W→Fin n)→Finset ι) :
    ((globalCandidateFamily s n H C d support decode).card:ℝ) ≤
      (n:ℝ)^s*ν^(s-1)*(candidateBinFactor ν A C S K)^H := by
  apply (globalCandidateFamily_count hν hA hs hH hB support decode).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  unfold candidateBinFactor
  gcongr

def lmDecodedCandidate {n : ℕ} (t : TestedCandidate (Fin n) (LMTestCoord n)) :
    TestedCandidate (Fin n) (Finset (Fin n)) := ⟨t.labels,t.tests.image Subtype.val⟩

theorem lmDecodedCandidate_tests_card {n : ℕ} (t : TestedCandidate (Fin n) (LMTestCoord n)) :
    (lmDecodedCandidate t).tests.card=t.tests.card := card_image_of_injective _ Subtype.val_injective

theorem lmDecodedCandidate_tests_valid {n : ℕ} (t : TestedCandidate (Fin n) (LMTestCoord n)) :
    ∀ e∈(lmDecodedCandidate t).tests,e.card=3 := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact x.property

/-- Uniform scalar asymptotics apply to actual decoded small candidate bins,
with a possibly different original test-coordinate conversion (e.g. LM triples). -/
theorem actual_candidate_bin_mass {ι τ : ℕ→Type} [∀ n,DecidableEq (ι n)]
    {d b C : ℕ} {c ν : ℝ} (hd : 0<d) (hb : 0<b) (hc : 0<c) (hc1 : c ≤ 1)
    (hν : 1 ≤ ν) (hr1 : ν*c^d<1)
    (S K : ℕ→ℕ) (A : ℕ→ℝ) (hA : ∀ᶠ n in atTop,1 ≤ A n)
    (B : ℕ→ℕ→ℕ→ℕ→Type) [∀ n q W h,Fintype (B n q W h)]
    (hB : ∀ᶠ n in atTop,∀ q W h,(Fintype.card (B n q W h):ℝ) ≤ ν^q*(A n)^h)
    (support : ∀ n,ι n→Finset (Fin n))
    (decode : ∀ n q W h,B n q W h→(Fin W→Fin n)→Finset (ι n))
    (u : ∀ n,Set (τ n)) (conv : ∀ n,TestedCandidate (Fin n) (ι n)→TestedCandidate (Fin n) (τ n))
    (hconv : ∀ n t,(conv n t).labels=t.labels ∧ (conv n t).tests.card=t.tests.card ∧
      (↑(conv n t).tests : Set (τ n))⊆u n)
    (hdecay : Tendsto (fun n => candidateBinFactor ν (A n) C (S n+2) (K n+b)*
      (scaledParam d c n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (∑ v : Fin n,rootCandidateWeight (scaledParam d c n)
        (taggedCandidateFamily (S n) (K n) (fun i j =>
          globalCandidateFamily (i+2) n (b+j) C d (support n) (decode n)))
        (fun w=>conv n w.2.2) v)/(n:ℝ)) atTop (𝓝 0) := by
  let R := fun n => candidateBinFactor ν (A n) C (S n+2) (K n+b)
  have hR : ∀ᶠ n in atTop,0 ≤ R n := hA.mono fun n hn=>by dsimp [R,candidateBinFactor]; positivity
  have hun : ∀ᶠ n in atTop,∀ i<S n,R n*(i+2:ℝ)^0*(scaledParam d c n:ℝ) ≤ 1/2 := by
    have hh := hdecay.eventually_le_const (by norm_num : (0:ℝ)<1/2)
    filter_upwards [hh] with n hn i _
    simpa [R] using hn
  apply tagged_candidate_mass_vanish_general (k:=0) hd hb hc hc1 (by linarith) R hR hdecay
    (by positivity) hr1 u S K _ (fun n _ _ w=>conv n w)
  · exact Eventually.of_forall fun n i hi j hj w hw => (hconv n w).2.2
  · exact Eventually.of_forall fun n i hi j hj w hw =>
      (congrArg Finset.card (hconv n w).1).trans
        (globalCandidateFamily_properties (support n) (decode n) hw).1
  · exact Eventually.of_forall fun n i hi j hj w hw => by
      rw [(hconv n w).2.1,(globalCandidateFamily_properties (support n) (decode n) hw).2.1]
      rw [show i+2-1=i+1 by omega, Nat.add_assoc]
  · filter_upwards [hA,hB] with n ha hbn i hi j hj
    have h := globalCandidateFamily_count_uniform (C:=C) (d:=d) (S:=S n+2) (K:=K n+b)
      hν ha (by omega : 1 ≤ i+2) (by omega : 1 ≤ b+j) (by omega) (by omega)
      hbn (support n) (decode n)
    simpa [R] using h
  · exact hun

end RandomThresholds

namespace RandomThresholds

theorem actual_candidate_bin_oversized {ι τ : ℕ→Type} [∀ n,DecidableEq (ι n)]
    {d b C : ℕ} {c ν β : ℝ} (hd : 0<d) (hb : 0<b) (hc : 0<c) (hc1 : c ≤ 1)
    (hν : 1 ≤ ν) (hr1 : ν*c^d<1) (hβ : 1+β*Real.log (ν*c^d)<0)
    (N K : ℕ→ℕ) (A : ℕ→ℝ) (hA : ∀ᶠ n in atTop,1 ≤ A n)
    (B : ℕ→ℕ→ℕ→ℕ→Type) [∀ n q W h,Fintype (B n q W h)]
    (hB : ∀ᶠ n in atTop,∀ q W h,(Fintype.card (B n q W h):ℝ) ≤ ν^q*(A n)^h)
    (support : ∀ n,ι n→Finset (Fin n))
    (decode : ∀ n q W h,B n q W h→(Fin W→Fin n)→Finset (ι n))
    (u : ∀ n,Set (τ n)) (conv : ∀ n,TestedCandidate (Fin n) (ι n)→TestedCandidate (Fin n) (τ n))
    (hconv : ∀ n t,(conv n t).labels=t.labels ∧ (conv n t).tests.card=t.tests.card ∧
      (↑(conv n t).tests : Set (τ n))⊆u n)
    (hdecay : Tendsto (fun n => candidateBinFactor ν (A n) C (⌈β*Real.log (n:ℝ)⌉₊+N n+1)
      (K n+b)*(scaledParam d c n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam d c n)).real
      (⋃ i∈range (N n), ⋃ j∈range (K n), ⋃ w∈globalCandidateFamily
        (⌈β*Real.log (n:ℝ)⌉₊+i+1) n (b+j) C d (support n) (decode n),
        testEvent (conv n w).tests)) atTop (𝓝 0) := by
  let R := fun n => candidateBinFactor ν (A n) C (⌈β*Real.log (n:ℝ)⌉₊+N n+1) (K n+b)
  have hR : ∀ᶠ n in atTop,0 ≤ R n := hA.mono fun n hn=>by dsimp [R,candidateBinFactor]; positivity
  apply oversized_certificates_vanish_general u hd hc.le hc1 R hR hdecay (by positivity) hr1 hβ
    b N K _ (fun n w=>(conv n w).tests)
  · exact Eventually.of_forall fun n i hi j hj w hw => (hconv n w).2.2
  · exact Eventually.of_forall fun n i hi j hj w hw => by
      rw [(hconv n w).2.1,(globalCandidateFamily_properties (support n) (decode n) hw).2.1]
      simp only [Nat.add_sub_cancel]
  · filter_upwards [hA,hB] with n ha hbn i hi j hj
    have h := globalCandidateFamily_count_uniform (C:=C) (d:=d)
      (s:=⌈β*Real.log (n:ℝ)⌉₊+i+1) (S:=⌈β*Real.log (n:ℝ)⌉₊+N n+1) (K:=K n+b)
      hν ha (by omega) (by omega : 1 ≤ b+j) (by omega) (by omega)
      hbn (support n) (decode n)
    simpa [R] using h

end RandomThresholds
