module

public import TopComb.Evasive.FourFifths.ThreeMain

@[expose] public section

noncomputable section
open Set TopComb TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths.Three

/-- Convert the uniform error estimate to the proportion of unordered pairs queried. -/
theorem proportion_of_error {α C:ℝ} (hα:α<1) (_hC:0≤C)
    (h : ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-C*(n:ℝ)^(1+α)≤k) :
    ∀ δ:ℝ,0<δ →
      ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
        Fintype.card V=n → DecidesWithin f k →
        ((4/5:ℝ)-δ)*(n.choose 2:ℝ)≤k := by
  intro δ hδ
  have ht : Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1-α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0<1-α)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually_ge_atTop (2*C/δ),Filter.eventually_ge_atTop (1:ℕ)] with n hn hn' h1
  intro V _ f k hcard hf
  by_cases hδ' : δ≤(4/5:ℝ)
  · have hn1 : (1:ℝ)≤n := by exact_mod_cast h1
    have hnpos:(0:ℝ)<n := by linarith
    have hprod := mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hnpos.le (1+α))
    have he : 1-α+(1+α)=(2:ℝ) := by ring
    rw [← Real.rpow_add hnpos,he,Real.rpow_two] at hprod
    have herr : C*(n:ℝ)^(1+α)≤δ/2*(n:ℝ)^2 := by
      calc
        C*(n:ℝ)^(1+α) = δ/2*((2*C/δ)*(n:ℝ)^(1+α)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by linarith)
    have hbinom : (n.choose 2:ℝ)≤(n:ℝ)^2/2 := by
      rw [choose_two_real]
      nlinarith
    have hineq := mul_le_mul_of_nonneg_left hbinom (show 0≤(4/5:ℝ)-δ by linarith)
    have hl:=hn V f k hcard hf
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : (4/5:ℝ)-δ≤0) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

/-- Its headline four-fifths conclusion, with only the exact finite and analytic inputs. -/
theorem mms_fraction_of_marked_obstruction (obstruction:∀v:Value,¬MarkedAxioms v)
    (prime_input:MMSPrimeInput) :
    ∀ δ:ℝ,0<δ →
      ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
        Fintype.card V=n → DecidesWithin f k →
        ((4/5:ℝ)-δ)*(n.choose 2:ℝ)≤k := by
  have h := mmsInterval_asymptotic (prime_finite_bound_of_marked_obstruction obstruction)
    (by norm_num : (0:ℝ)≤23/40) (by norm_num : (23/40:ℝ)<1)
    (prime_input (23/40) (by norm_num) (by norm_num))
  exact proportion_of_error (by norm_num : (23/40:ℝ)<1) (by norm_num : (0:ℝ)≤13) h

theorem mms_fraction_monotone_of_marked_obstruction (obstruction:∀v:Value,¬MarkedAxioms v)
    (prime_input:MMSPrimeInput) :
    ∀ δ:ℝ,0<δ →
      ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (g:Set (PotentialEdge V)→Bool),
        (Monotone g ∨ Antitone g) →
        (∀ (e:Equiv.Perm V) (S:Set (PotentialEdge V)),g ((potentialEdgeEquiv e) '' S)=g S) →
        (∃ S R,g S≠g R) →
        ∀ (T:DecisionTree (PotentialEdge V) Bool) (k:ℕ),T.depth≤k →
          (∀ S,T.run S=g S) → Fintype.card V=n → ((4/5:ℝ)-δ)*(n.choose 2:ℝ)≤k := by
  intro δ hδ
  filter_upwards [mms_fraction_of_marked_obstruction obstruction prime_input δ hδ] with n hn
  intro V _ g hm hi hnon T k hk hT hc
  obtain ⟨f,hf⟩:=reduce_monotone g hm hi hnon T hk hT
  exact hn V f k hc hf

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.proportion_of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.proportion_of_error
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_fraction_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_fraction_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_fraction_monotone_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_fraction_monotone_of_marked_obstruction
