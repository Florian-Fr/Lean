module

public import TopologicalFLM.SpinVertices
public import TopologicalFLM.ProjectiveDetection
public import TopologicalFLM.ProductCoverClass
public import TopologicalFLM.BinomialCupPower

/-! The Spin class has a nonzero power of degree `2 ^ Nat.clog 2 n - 1`.
Multiplying two projective test maps detects this power in every rank. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry

open TauCeti Examples ConnectedCover Height.DoubleCover
open _root_.CliffordAlgebra

private local instance spinAction (n : ℕ) [NeZero n] : MulAction ℤˣ (realCliffordSpinGroupZero n) :=
  spinSigns n

/-- The class in mod-two singular cohomology of the compact Spin double cover of matrix SO(n). -/
def spinClass (n : ℕ) [NeZero n] : Height.H (SO n) 1 := w₁ (spin_principal n)

private theorem spinCoindex (n : ℕ) [NeZero n] {d : ℕ} (h : d < n) :
    CoindexGE (fun x : realCliffordSpinGroupZero n => (-1 : ℤˣ) • x) d := by
  cases n with
  | zero => omega
  | succ r => exact (spin_reflection_coindex r).of_le (by omega)

private theorem spinSign_comm (n : ℕ) [NeZero n] (x : realCliffordSpinGroupZero n) :
    x * spinSign n = spinSign n * x := by
  apply Subtype.ext
  change x.val * (spinSign n).val = (spinSign n).val * x.val
  simp [spinSign, _root_.CliffordAlgebra.spinGroup.coe_negOne]

/-- Multiplication of two reflection-pair maps detects the sum of the two projective generators. -/
theorem spin_product_test (n : ℕ) [NeZero n] {p q : ℕ} (hp : p < n) (hq : q < n) :
    ∃ g : C(RP p × RP q, SO n), Postnikov.pull g Height.R 1 (spinClass n) =
      Postnikov.pull ContinuousMap.fst Height.R 1 (antipodalClass p) +
      Postnikov.pull ContinuousMap.snd Height.R 1 (antipodalClass q) := by
  obtain ⟨a,A,pa,oa⟩ := projective_test_map (spin_principal n) (spinCoindex n hp)
  obtain ⟨b,B,pb,ob⟩ := projective_test_map (spin_principal n) (spinCoindex n hq)
  let f : C(Sphere p × Sphere q, realCliffordSpinGroupZero n) :=
    (a.comp ContinuousMap.fst) * (b.comp ContinuousMap.snd)
  let g : C(RP p × RP q, SO n) := (A.comp ContinuousMap.fst) * (B.comp ContinuousMap.snd)
  refine ⟨g, w₁_product_pullback (antipodal_principal p) (antipodal_principal q) (spin_principal n) f g ?_ ?_ ?_⟩
  · intro z
    change spinProj n (a z.1 * b z.2) = _
    exact (map_mul (spinProj n) _ _).trans (congrArg₂ (· * ·) (pa _) (pb _))
  · intro x y
    rw [TauCeti.Sphere.neg_one_smul]
    change a (-x) * b y = spinSign n * (a x * b y)
    exact (congrArg (· * b y) (oa x)).trans (mul_assoc _ _ _)
  · intro x y
    rw [TauCeti.Sphere.neg_one_smul]
    change a x * b (-y) = spinSign n * (a x * b y)
    rw [show b (-y) = spinSign n * b y from ob y, ← mul_assoc, spinSign_comm, mul_assoc]

private theorem spin_power_of_odd_choose (n : ℕ) [NeZero n] (i j : ℕ)
    (hi : i+1 < n) (hj : j+1 < n) (hodd : _root_.Odd ((i+1+(j+1)).choose (i+1))) :
    Height.power (spinClass n) (i+1+j) ≠ 0 := by
  obtain ⟨g,hg⟩ := spin_product_test n hi hj
  have top (k : ℕ) := (antipodal_power_iff (k+1) k).2 (Nat.lt_succ_self _)
  have van (k : ℕ) : Height.power (antipodalClass (k+1)) (k+1) = 0 := by
    by_contra hz
    exact (Nat.lt_irrefl _) ((antipodal_power_iff _ _).1 hz)
  have hm := Height.binomial_product_power _ _ i j (top i) (van i) (top j) (van j) hodd
  intro hz
  apply hm
  rw [← hg, ← height_map, hz, map_zero]

/-- The power of degree `maxPow n - 1` in the Spin class is nonzero for every n ≥ 2. -/
theorem spin_top_power (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Height.power (spinClass n) (maxPow n - 2) ≠ 0 := by
  rcases eq_or_lt_of_le hn with he | h
  · subst n
    exact cover_power_of_coindex (spin_principal 2) (spinCoindex 2 (d := 1) (by decide)) (by decide)
  · have hs : 1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa using h)
    let k := Nat.clog 2 n - 2
    have hk : Nat.clog 2 n = k+2 := by dsimp [k]; omega
    let p := 2^(k+1)
    have hpos : 2 ≤ p := by dsimp [p]; rw [pow_succ]; have := Nat.two_pow_pos k; omega
    have hlt : p < n := Nat.pow_lt_of_lt_clog (by omega : k+1 < Nat.clog 2 n)
    have hmax : maxPow n = p*2 := by rw [maxPow, hk, pow_succ]
    have hi : p-1+1=p := by omega
    have hj : p-2+1=p-1 := by omega
    have div : (p+(p-1))/p = 1 := by
      rw [Nat.add_div_left _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have odd : _root_.Odd ((p+(p-1)).choose p) := by
      have odd' := _root_.Choose.choose_pow_modEq_div_nat (p := 2) (p+(p-1)) (k+1)
      change (p+(p-1)).choose p % 2 = ((p+(p-1))/p) % 2 at odd'
      exact Nat.odd_iff.mpr (by simpa only [div] using odd')
    have power := spin_power_of_odd_choose n (p-1) (p-2) (by omega) (by omega) (by rwa [hi,hj])
    exact (congrArg (fun t => Height.power (spinClass n) t ≠ 0)
      (show p-1+1+(p-2) = maxPow n-2 by omega)).mp power

/-- The degree-one cohomology input to the orthogonal bound, in every rank. -/
theorem orthogonal_input_verified : OrthogonalInput := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  refine ⟨spinClass n, fun j hj hz => spin_top_power n hn (Height.persist _ hz (by omega))⟩

/-- The logarithmic and exponential forms of the sharp Spin estimate. -/
theorem special_orthogonal_spin_bound {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 2 ≤ n) (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) :
    Bound (maxPow n-1) 2 (Fintype.card V) := by
  have : NeZero n := ⟨by omega⟩
  have hm : n ≤ maxPow n := Nat.le_pow_clog (by decide) n
  have h := Postnikov.pull_ne e (spin_top_power n hn)
  rw [height_map] at h
  simpa only [show maxPow n-2+1=maxPow n-1 by omega, Nat.card_eq_fintype_card, Bound, Nat.cast_ofNat]
    using Height.cup_power_bound K _ _ h

/-- Both inequalities in (34), for finite simplicial homotopy models of SO(n). -/
theorem special_orthogonal_verified {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 2 ≤ n) (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) :
    Real.exp (Real.sqrt (maxPow n-1 : ℕ)/2)/2 ≤ (Fintype.card V : ℝ) ∧
    Real.exp (Real.sqrt (n-1 : ℕ)/2)/2 ≤ Real.exp (Real.sqrt (maxPow n-1 : ℕ)/2)/2 :=
  special_orthogonal K orthogonal_input_verified n hn e

/-- Corollary 8 for SO(n) with D = n - 1, through Corollary 24 with r = 1. -/
theorem special_orthogonal_estimates {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 2 ≤ n) (e : ContinuousMap.HomotopyEquiv K.Realization (SO n)) :
    Postnikov.Estimates 1 (maxPow n - 1) (Fintype.card V) ∧
    Postnikov.Estimates 1 (n - 1) (Fintype.card V) :=
  special_orthogonal_estimates_of_inputs K orthogonal_input_verified n hn e

end TopologicalFLM.Geometry
