import RandomThresholds.LocalGlobalRootedWeightedSum

/-! Global weighted root populations: each actual encoded certificate
has one marked root label, and every bad root has such a certificate.
Counting realized codes bounds realized roots, and actual Markov
then uses the global expected count, not independence of roots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
namespace RandomThresholds

theorem realizedRoots_le_tagged_codes {Ω α κ : Type*}
    (R : Finset α) (Bad : α→Set Ω) (Q H : ℕ)
    (F : ℕ→ℕ→Finset κ) (A : ℕ→ℕ→κ→Set Ω) (tag : ℕ→ℕ→κ→α)
    (ω : Ω)
    (cover : ∀ r∈R, ω∈Bad r → ∃ q<Q, ∃ h<H, ∃ x∈F q h,
      tag q h x=r ∧ ω∈A q h x) :
    ((realizedRoots R Bad ω).card:ℝ) ≤
      rootEventCount (taggedCandidateFamily Q H F) (fun x => A x.1 x.2.1 x.2.2) ω := by
  let T := taggedCandidateFamily Q H F
  let L := realizedRoots T (fun x => A x.1 x.2.1 x.2.2) ω
  let p (x : ℕ×ℕ×κ) := tag x.1 x.2.1 x.2.2
  have hs : realizedRoots R Bad ω ⊆ L.image p := by
    intro r hr
    obtain ⟨q,hq,h,hh,x,hx,hxt,hxA⟩ := cover r (mem_filter.mp hr).1 (mem_filter.mp hr).2
    have htag : (q,h,x)∈T := mem_biUnion.mpr ⟨q,mem_range.mpr hq,
      mem_biUnion.mpr ⟨h,mem_range.mpr hh,mem_map.mpr ⟨x,hx,rfl⟩⟩⟩
    exact mem_image.mpr ⟨(q,h,x),mem_filter.mpr ⟨htag,hxA⟩,hxt⟩
  rw [← realizedRoots_count]
  exact_mod_cast (card_le_card hs).trans (card_image_le (f:=p) (s:=L))

theorem rooted_weighted_population_vanish {Ω α κ : ℕ→Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (R : ∀ n, Finset (α n)) (Bad : ∀ n, α n→Set (Ω n))
    (a ρ c C D k0 P C0 δ : ℝ)
    (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1) (hD : 0≤D) (hk0 : 0≤k0)
    (hP : k0/a<P) (hC0 : 0≤C0) (hδ : 0<δ)
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (A : ∀ n, ℕ→ℕ→κ n→Set (Ω n)) (tag : ∀ n, ℕ→ℕ→κ n→α n)
    (hE : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, MeasurableSet (A n q h x))
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(μ n).real (A n q h x))≤
        rootedWeightedTerm a ρ c C D k0 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ ω : Ω n, ∀ r∈R n, ω∈Bad n r →
      ∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=r ∧ ω∈A n q h x) :
    Tendsto (fun n => (μ n).real {ω | δ*(n:ℝ)^P ≤ (realizedRoots (R n) (Bad n) ω).card})
      atTop (𝓝 0) := by
  have hlim := (rootedWeightedSum_normalized_tends_zero a ρ c C D k0 P C0
    ha hρ hρ1 hD hk0 hP hC0 Q H).div_const δ
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,hE,hweight,hcover] with n hn hEn hwn hcov
  let T := taggedCandidateFamily (Q n) (H n) (F n)
  let E (x : ℕ×ℕ×κ n) := A n x.1 x.2.1 x.2.2
  have hmeas : ∀ x∈T, MeasurableSet (E x) := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hx
    obtain ⟨h,hh,hxh⟩ := mem_biUnion.mp hxq
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hxh
    exact hEn q (mem_range.mp hq) h (mem_range.mp hh) y hy
  have hp : 0<δ*(n:ℝ)^P := by
    have : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    positivity
  have hsub : {ω | δ*(n:ℝ)^P ≤ (realizedRoots (R n) (Bad n) ω).card} ⊆
      {ω | δ*(n:ℝ)^P≤rootEventCount T E ω} := by
    intro ω hω
    exact hω.trans (realizedRoots_le_tagged_codes (R n) (Bad n) (Q n) (H n) (F n) (A n)
      (tag n) ω (hcov ω))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((rootEventCount_markov (μ n) T E hmeas hp).trans ?_)
  have hs : (∑ x∈T,(μ n).real (E x))≤
      rootedWeightedSum a ρ c C D k0 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) (Q n) (H n) := by
    rw [taggedCandidateFamily_sum]
    unfold rootedWeightedSum
    exact sum_le_sum fun q hq => sum_le_sum fun h hh => hwn q (mem_range.mp hq) h (mem_range.mp hh)
  calc
    _ ≤ _/(δ*(n:ℝ)^P) := div_le_div_of_nonneg_right hs hp.le
    _ = _ := by ring

/-- Exact weighted rooted-bin adapter, with actual valid child tuples,
distinct original tests and one distinguished root role in the code.
The common test budget r+k0=a q+H is the untruncated integer identity. -/
theorem sharp_rooted_merged_bin_bound {V ι κ η : Type*}
    [DecidableEq V] [DecidableEq ι] [Fintype V]
    {q H r a n k0 : ℕ}
    (support : ι→Finset V) (u : Set ι) (hsupport : ∀ t∈u,(support t).Nonempty)
    (F : Finset κ) (B : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) (good : Finset (η×(Fin q→κ)))
    {ν ν' c E D U : ℝ}
    (ha : 0<a) (hn : 1≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hbudget : r+k0=a*q+H)
    (hTop : (B.card:ℝ)≤ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2+E*(H:ℝ)*U))
    (hchild : (∑ y∈F,(scaledParam a c n:ℝ)^(C y).tests.card)≤(ν'/ν)*n)
    (hgood : ∀ x∈good,x.1∈B ∧ ∀ i,x.2 i∈F)
    (hinternal : ∀ x∈good, ∀ i,(C (x.2 i)).Internal support)
    (hdisj : ∀ x∈good,(Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C (x.2 i)).labels))
    (hcross : ∀ x∈good,∀ t∈top x.1 x.2,∀ i,¬support t⊆(C (x.2 i)).labels)
    (hu : ∀ x∈good,∀ i,(↑(C (x.2 i)).tests:Set ι)⊆u)
    (htop : ∀ x∈good,(↑(top x.1 x.2):Set ι)⊆u)
    (hr : ∀ x∈good,r≤(top x.1 x.2).card) :
    ∑ x∈good,(scaledParam a c n:ℝ)^(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests.card ≤
      rootedWeightedTerm a (ν'*c^a) c E D k0 (Real.log (n:ℝ)) U q H := by
  have h := sharp_merged_family_weighted_count support u hsupport (scaledParam a c n) F B C top good r n
    hν hν' (Real.exp_nonneg _) hTop hchild hgood hinternal hdisj hcross hu htop hr
  rw [← rootedWeightedTerm_eq_actual ha hn (hν.trans_le hν') hc hc1 hbudget]
  exact h

/-- Direct graph-law global rooted population with the actual scale
n^4 p^4/6144. The marked test-code families already include the
actual boundary tests. A separate absent-chord factor is not needed
for this upper bound. -/
theorem flag_rooted_weighted_population_vanish {κ : ℕ→Type*} {ν c C D C0 : ℝ}
    (hν : 0<ν) (hc : 0<c) (hc1 : c≤1) (hρ1 : ν*c^3<1)
    (hD : 0≤D) (hC0 : 0≤C0)
    (Bad : ∀ n, Finset (Fin n)→Set (SimpleGraph (Fin n)))
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (T : ∀ n, ℕ→ℕ→κ n→Finset (Sym2 (Fin n)))
    (tag : ∀ n, ℕ→ℕ→κ n→Finset (Fin n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, ∀ t∈T n q h x, ¬t.IsDiag)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(scaledParam 3 c n:ℝ)^(T n q h x).card)≤
        rootedWeightedTerm 3 (ν*c^3) c C D 7 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), ∀ S∈powersetCard 4 (univ : Finset (Fin n)),
      G∈Bad n S→∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=S ∧
        ∀ t∈T n q h x,t∈G.edgeSet) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n:ℝ)^4*(scaledParam 3 c n:ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (Bad n) G).card})
      atTop (𝓝 0) := by
  have hmain := rooted_weighted_population_vanish (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => powersetCard 4 (univ : Finset (Fin n))) Bad 3 (ν*c^3) c C D 7 (8/3) C0 (c^4/6144)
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
  have hscale : (c^4/6144)*((n:ℝ)^(8/3:ℝ)) = (n:ℝ)^4*(scaledParam 3 c n:ℝ)^4/6144 := by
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
      _ = (c^4/6144)*((n:ℝ)^4*(n:ℝ)^(-(4:ℝ)/3)) := by rw [hN]
      _ = _ := by ring
  rw [hscale]

/-- Direct faithful LM-law global bad-root population, normalized by
n³/192 and with actual root deficit five. -/
theorem lm_rooted_weighted_population_vanish {κ : ℕ→Type*} {ν c C D C0 : ℝ}
    (hν : 0<ν) (hc : 0<c) (hρ1 : ν*c^2<1) (hD : 0≤D) (hC0 : 0≤C0)
    (Bad : ∀ n, Finset (Fin n)→Set (Set (Finset (Fin n))))
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (T : ∀ n, ℕ→ℕ→κ n→Finset (Finset (Fin n)))
    (tag : ∀ n, ℕ→ℕ→κ n→Finset (Fin n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, ∀ t∈T n q h x,t.card=3)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(scaledParam 2 c n:ℝ)^(T n q h x).card)≤
        rootedWeightedTerm 2 (ν*c^2) c C D 5 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ Y : Set (Finset (Fin n)), ∀ S∈triangleRoots n,
      Y∈Bad n S→∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=S ∧ Y∈testEvent (T n q h x)) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n:ℝ)^3/192 ≤ (realizedRoots (triangleRoots n) (Bad n) Y).card})
      atTop (𝓝 0) := by
  have hmain := rooted_weighted_population_vanish (fun n => lmLaw n (scaledParam 2 c n))
    triangleRoots Bad 2 (ν*c^2) c C D 5 3 C0 (1/192)
    (by norm_num) (by positivity) hρ1 hD (by norm_num) (by norm_num) hC0 (by norm_num)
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
  rw [show (1/192:ℝ)*(n:ℝ)^(3:ℝ)=(n:ℝ)^3/192 by norm_num; ring]

#print axioms flag_rooted_weighted_population_vanish
#print axioms lm_rooted_weighted_population_vanish
#print axioms realizedRoots_le_tagged_codes
#print axioms rooted_weighted_population_vanish
#print axioms sharp_rooted_merged_bin_bound
end RandomThresholds
