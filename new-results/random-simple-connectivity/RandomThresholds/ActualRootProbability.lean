import RandomThresholds.ActualChartDensity
import RandomThresholds.QuasiPolylog
set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds

/-- Every realized geometric certificate is charged to an actual finite
original-test code; an inclusion of root events transfers the uniform
grid count without assuming independence of root choices. -/
theorem realizedRoots_card_mono {Ω α : Type*} (F : Finset α)
    (E D : α → Set Ω) (ω : Ω) (h : ∀ a∈F,ω∈E a → ω∈D a) :
    (realizedRoots F E ω).card≤(realizedRoots F D ω).card := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,h a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩

/-- Probability bound for the actual flag minimum-normalized certificate
event from the sharp original-test code, with the exact subpolynomial
overhead allowed by marked-map entropy. -/
theorem flag_actual_root_population_of_code {κ : ℕ → Type*} {c ν : ℝ}
    (hc : 0<c) (hc1 : c≤1) (R : ℕ → ℝ)
    (hR0 : ∀ᶠ n in atTop,0≤R n)
    (hRP : Tendsto (fun n => R n*(scaledParam 3 c n : ℝ)) atTop (𝓝 0))
    (hr : 0≤ν*c^3) (hr1 : ν*c^3<1)
    (L M N K : ℕ → ℕ)
    (F : ∀ n, Finset (Fin n) → ℕ → ℕ → Finset (κ n))
    (T : ∀ n, Finset (Fin n) → κ n → Finset (Sym2 (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, ∀ e ∈ T n S w, ¬ e.IsDiag)
    (hAT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), ∀ hS : S.card = 4,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, Disjoint (squareRootRequired S hS) (T n S w))
    (hBT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), ∀ hS : S.card = 4,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, Disjoint (squareRootAbsent S hS) (T n S w))
    (hcard : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, 3*i+1+j ≤ (T n S w).card)
    (hcount : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ((F n S i j).card : ℝ) ≤
        (n : ℝ)^i*ν^i*(R n)^(1+j))
    (hcover : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card=4 →
      flagActualRootEvent (fun n G => flagMergerObstruction G (M n)) L M n S ⊆
        flagRootGridEvent S (N n) (K n) (F n S) (T n S)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n : ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (flagActualRootEvent (fun n G => flagMergerObstruction G (M n)) L M n) G).card})
      atTop (𝓝 0) := by
  have h := flag_bad_root_population_vanish_general hc hc1 (δ:=1/6144) (by norm_num) R hR0 hRP
    hr hr1 N K F T hT hAT hBT hcard hcount
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hcover] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  have hM := realizedRoots_card_mono (powersetCard 4 (univ : Finset (Fin n)))
    (flagActualRootEvent (fun n G => flagMergerObstruction G (M n)) L M n)
    (fun S => flagRootGridEvent S (N n) (K n) (F n S) (T n S)) G
    (fun S hS h => hn S (mem_powersetCard.mp hS).2 h)
  have hG' : (n:ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 ≤ _ := hG
  have hM' : ((realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (flagActualRootEvent (fun n G => flagMergerObstruction G (M n)) L M n) G).card:ℝ) ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (fun S => flagRootGridEvent S (N n) (K n) (F n S) (T n S)) G).card := by exact_mod_cast hM
  change (1/6144:ℝ)*(n:ℝ)^4*(scaledParam 3 c n : ℝ)^4≤_
  calc
    _ = (n:ℝ)^4*(scaledParam 3 c n : ℝ)^4/6144 := by ring
    _ ≤ _ := hG'.trans hM'

/-- Actual LM absent-triangle certificate event, including the true
singleton-label root and genuine folded digon quotient. -/
theorem lm_actual_root_population_of_code {κ : ℕ → Type*} {c ν : ℝ}
    (hc : 0≤c) (hc1 : c≤1) (R : ℕ → ℝ)
    (hR0 : ∀ᶠ n in atTop,0≤R n)
    (hRP : Tendsto (fun n => R n*(scaledParam 2 c n : ℝ)) atTop (𝓝 0))
    (hr : 0≤ν*c^2) (hr1 : ν*c^2<1)
    (L M N K : ℕ → ℕ) (allow : ℕ → ℕ → ℕ)
    (F : ∀ n,Finset (Fin n) → ℕ → ℕ → Finset (κ n))
    (T : ∀ n,Finset (Fin n) → κ n → Finset (Finset (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, ∀ e ∈ T n S w, e.card = 3)
    (hcard : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, 2*i+1+j ≤ (T n S w).card)
    (hcount : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ((F n S i j).card : ℝ) ≤
        (n : ℝ)^i*ν^i*(R n)^(1+j))
    (hcover : ∀ᶠ n in atTop, ∀ S∈triangleRoots n,
      lmActualRootEvent (fun n Y => lmMergerObstruction Y (M n) (allow n)) L M n S ⊆
        lmRootGridEvent (N n) (K n) (F n S) (T n S)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n : ℝ)^3/192 ≤
        (realizedRoots (triangleRoots n)
          (lmActualRootEvent (fun n Y => lmMergerObstruction Y (M n) (allow n)) L M n) Y).card})
      atTop (𝓝 0) := by
  have h := lm_bad_root_population_vanish_general hc hc1 (δ:=1/192) (by norm_num) R hR0 hRP
    hr hr1 N K F T hT hcard hcount
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hcover] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro Y hY
  have hM := realizedRoots_card_mono (triangleRoots n)
    (lmActualRootEvent (fun n Y => lmMergerObstruction Y (M n) (allow n)) L M n)
    (fun S => lmRootGridEvent (N n) (K n) (F n S) (T n S)) Y (fun S hs h => hn S hs h)
  have hY' : (n:ℝ)^3/192 ≤ _ := hY
  have hM' : ((realizedRoots (triangleRoots n)
          (lmActualRootEvent (fun n Y => lmMergerObstruction Y (M n) (allow n)) L M n) Y).card:ℝ) ≤
        (realizedRoots (triangleRoots n) (fun S => lmRootGridEvent (N n) (K n) (F n S) (T n S)) Y).card := by
    exact_mod_cast hM
  change (1/192:ℝ)*(n:ℝ)^3≤_
  calc
    _ = (n:ℝ)^3/192 := by ring
    _ ≤ _ := hY'.trans hM'

end RandomThresholds
