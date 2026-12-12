module

public import TopComb.Rips.Critical.MovingSimplex
public import TopComb.Rips.Critical.SphericalJoin
public import TopComb.Rips.Critical.Nets

@[expose] public section

/-! # The moving-simplex construction at the next spherical dimension -/

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples Finset Metric

private abbrev Vertex (n : ℕ) := Fin (n+2)

private def averageWeights {n : ℕ} {T : Type*} (M : MovingSimplex n) (S : Sphere n → T → ℝ)
    (a : Vertex n → ℝ) (z : Sphere 1) (j : T) : ℝ :=
  ∑ i, a i * S (M.v i z) j

private theorem avg_nonneg {n : ℕ} {T : Type*} {M : MovingSimplex n} {S : Sphere n → T → ℝ}
    (hS : ∀ x j, 0 ≤ S x j) {a : Vertex n → ℝ} (ha : ∀ i, 0 ≤ a i) (z : Sphere 1) (j : T) :
    0 ≤ averageWeights M S a z j :=
  sum_nonneg fun i _ => mul_nonneg (ha i) (hS _ _)

private theorem avg_sum {n : ℕ} {T : Type*} [Fintype T] {M : MovingSimplex n} {S : Sphere n → T → ℝ}
    (hS : ∀ x, ∑ j, S x j = 1) {a : Vertex n → ℝ} (ha : ∑ i, a i = 1) (z : Sphere 1) :
    ∑ j, averageWeights M S a z j = 1 := by
  simp [averageWeights, sum_comm (s := (univ : Finset T)), ← mul_sum, hS,ha]

private theorem avg_neg {n : ℕ} {T : Type*} {M : MovingSimplex n} {S : Sphere n → T → ℝ}
    {flip : T → T} (hS : ∀ x j, S (-x) j = S x (flip j)) {a b : Vertex n → ℝ}
    (hab : ∀ i, a i = b (M.σ i)) (z : Sphere 1) (j : T) :
    averageWeights M S a (-z) j = averageWeights M S b z (flip j) := by
  unfold averageWeights
  simp only [hab, M.odd,hS]
  exact Equiv.sum_comp M.σ (fun i => b i * S (M.v i z) (flip j))

private theorem avg_support {n : ℕ} {T : Type*} {M : MovingSimplex n} {S : Sphere n → T → ℝ}
    {a : Vertex n → ℝ} {z : Sphere 1} {j : T} (h : averageWeights M S a z j ≠ 0) :
    ∃ i, a i ≠ 0 ∧ S (M.v i z) j ≠ 0 := by
  classical
  by_contra! hbad
  apply h
  apply sum_eq_zero
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  · simp [hbad i hi]

private theorem avg_continuous {n : ℕ} {T Z : Type*} [TopologicalSpace Z]
    {M : MovingSimplex n} {S : Sphere n → T → ℝ} (hS : Continuous S)
    {a : Z → Vertex n → ℝ} (ha : ∀ i, Continuous (fun p => a p i))
    {z : Z → Sphere 1} (hz : Continuous z) :
    Continuous (fun p : Z => averageWeights M S (a p) (z p)) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ (fun i _ => (ha i).mul
    ((continuous_apply j).comp (hS.comp ((M.v i).continuous.comp hz))))

private def leftWeight (t : ℝ) := max 0 (1-2*t)
private def rightWeight (t : ℝ) := max 0 (2*t-1)
private def midWeight (t : ℝ) := 1-leftWeight t-rightWeight t

private theorem joinWeights_sum (t : ℝ) : leftWeight t + midWeight t + rightWeight t = 1 := by
  unfold midWeight
  ring

private theorem joinWeights_nonneg (t : JoinInterval) :
    0 ≤ leftWeight t.val ∧ 0 ≤ midWeight t.val ∧ 0 ≤ rightWeight t.val := by
  refine ⟨le_max_left _ _, ?_, le_max_left _ _⟩
  have ht := t.property
  by_cases h : t.val ≤ 1/2
  · rw [midWeight, leftWeight, rightWeight, max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith [ht.1]
  · rw [midWeight, leftWeight, rightWeight, max_eq_left (by linarith), max_eq_right (by linarith)]
    linarith [ht.2]

private theorem right_eq_zero_if_left {t : ℝ} (h : leftWeight t ≠ 0) : rightWeight t = 0 := by
  have ht : 0 ≤ 2*t-1 → leftWeight t = 0 := fun ht => max_eq_left (by linarith)
  exact max_eq_left (le_of_not_ge fun h' => h (ht h'))

/-- The simplex weights interpolate from the mass at x to the nearby weighted
simplex and then to the uniform simplex at z. The outside coefficients have
disjoint positive supports as functions of the join parameter. -/
private def joinedWeights {n : ℕ} {T : Type*} (M : MovingSimplex n) (S : Sphere n → T → ℝ)
    (p : SphereJoinDomain n) (j : T) : ℝ :=
  leftWeight p.2.2.val * S p.1 j +
    midWeight p.2.2.val * averageWeights M S (M.weight p.1 p.2.1) p.2.1 j +
    rightWeight p.2.2.val * averageWeights M S (fun _ => (↑(n+2) : ℝ)⁻¹) p.2.1 j

private theorem joined_continuous {n : ℕ} {T : Type*} (M : MovingSimplex n) {S : Sphere n → T → ℝ}
    (hS : Continuous S) : Continuous (joinedWeights M S) := by
  have hz : Continuous (fun p : SphereJoinDomain n => p.2.1) := continuous_snd.fst
  have hx : Continuous (fun p : SphereJoinDomain n => p.1) := continuous_fst
  have hw := avg_continuous (M := M) hS
    (fun i => (M.weight_continuous i).comp (hx.prodMk hz)) hz
  have hu := avg_continuous (M := M) hS
    (fun i => (continuous_const : Continuous (fun _ : SphereJoinDomain n => ((n+2 : ℕ) : ℝ)⁻¹)))
    hz
  apply continuous_pi
  intro j
  unfold joinedWeights midWeight leftWeight rightWeight
  have ht : Continuous (fun p : SphereJoinDomain n => p.2.2.val) :=
    continuous_subtype_val.comp continuous_snd.snd
  have hd := (continuous_apply j).comp (hS.comp hx)
  have hwa := (continuous_apply j).comp hw
  have hua := (continuous_apply j).comp hu
  fun_prop

private theorem joined_sum_one {n : ℕ} {T : Type*} [Fintype T] (M : MovingSimplex n)
    {S : Sphere n → T → ℝ} (hS : ∀ x, ∑ j, S x j = 1) (p : SphereJoinDomain n) :
    ∑ j, joinedWeights M S p j = 1 := by
  have hu : ∑ _ : Vertex n, (↑(n+2) : ℝ)⁻¹ = 1 := by
    simp [show (n : ℝ) + 2 ≠ 0 by positivity]
  simp only [joinedWeights,sum_add_distrib, ← mul_sum, hS,
    avg_sum (M := M) hS (M.weight_sum p.1 p.2.1), avg_sum (M := M) hS hu, mul_one]
  exact joinWeights_sum _

private theorem joined_nonneg {n : ℕ} {T : Type*} (M : MovingSimplex n)
    {S : Sphere n → T → ℝ} (hS : ∀ x j, 0 ≤ S x j) (p : SphereJoinDomain n) (j : T) :
    0 ≤ joinedWeights M S p j := by
  obtain ⟨h₁,h₂,h₃⟩ := joinWeights_nonneg p.2.2
  exact add_nonneg (add_nonneg (mul_nonneg h₁ (hS _ _))
    (mul_nonneg h₂ (avg_nonneg hS (M.weight_nonneg p.1 p.2.1) _ _)))
    (mul_nonneg h₃ (avg_nonneg hS (fun _ => by positivity) _ _))

private theorem joined_odd {n : ℕ} {T : Type*} (M : MovingSimplex n)
    {S : Sphere n → T → ℝ} {flip : T → T} (hS : ∀ x j, S (-x) j = S x (flip j))
    (p : SphereJoinDomain n) (j : T) :
    joinedWeights M S (sphereJoinFlip p) j = joinedWeights M S p (flip j) := by
  have hu := avg_neg (M := M) hS
    (a := fun _ => (↑(n+2) : ℝ)⁻¹) (b := fun _ => (↑(n+2) : ℝ)⁻¹)
    (fun _ => rfl) p.2.1 j
  simp only [joinedWeights, sphereJoinFlip, hS, avg_neg (M := M) hS (M.weight_neg _ _), hu]

private theorem joined_zero {n : ℕ} {T : Type*} (M : MovingSimplex n)
    (S : Sphere n → T → ℝ) (x : Sphere n) (z : Sphere 1) (t : JoinInterval) (ht : t.val = 0) :
    joinedWeights M S (x,z,t) = S x := by
  funext j
  simp [joinedWeights,leftWeight,rightWeight,midWeight,ht]

private theorem joined_one {n : ℕ} {T : Type*} (M : MovingSimplex n)
    (S : Sphere n → T → ℝ) (x : Sphere n) (z : Sphere 1) (t : JoinInterval) (ht : t.val = 1) :
    joinedWeights M S (x,z,t) = averageWeights M S (fun _ => (↑(n+2) : ℝ)⁻¹) z := by
  funext j
  norm_num [joinedWeights,leftWeight,rightWeight,midWeight,ht]

private theorem joined_support {n : ℕ} {T : Type*} (M : MovingSimplex n) {S : Sphere n → T → ℝ}
    {p : SphereJoinDomain n} {j : T} (h : joinedWeights M S p j ≠ 0) :
    (leftWeight p.2.2.val ≠ 0 ∧ S p.1 j ≠ 0) ∨
      (∃ i, M.weight p.1 p.2.1 i ≠ 0 ∧ S (M.v i p.2.1) j ≠ 0) ∨
      (rightWeight p.2.2.val ≠ 0 ∧ ∃ i, S (M.v i p.2.1) j ≠ 0) := by
  classical
  unfold joinedWeights at h
  by_cases hl : leftWeight p.2.2.val * S p.1 j = 0
  · by_cases hm : averageWeights M S (M.weight p.1 p.2.1) p.2.1 j = 0
    · have hr : rightWeight p.2.2.val * averageWeights M S (fun _ => (↑(n+2) : ℝ)⁻¹) p.2.1 j ≠ 0 := by
        simpa only [hl,hm,mul_zero,add_zero,zero_add] using h
      obtain ⟨i,_,hi⟩ := avg_support (right_ne_zero_of_mul hr)
      exact Or.inr (Or.inr ⟨left_ne_zero_of_mul hr,i,hi⟩)
    · exact Or.inr (Or.inl (avg_support hm))
  · exact Or.inl ⟨left_ne_zero_of_mul hl,right_ne_zero_of_mul hl⟩

private theorem joined_adjacent {n : ℕ} (M : MovingSimplex n) {T : Type*} {U : T → Sphere n}
    {S : Sphere n → T → ℝ} {ε : ℝ} (hS : ∀ x j, S x j ≠ 0 → Rips.θ (U j) x < ε)
    (p : SphereJoinDomain n) {i j : T}
    (hi : joinedWeights M S p i ≠ 0) (hj : joinedWeights M S p j ≠ 0) :
    Rips.θ (U i) (U j) ≤ simplexAngle n + 2*ε := by
  have base : 0 ≤ simplexAngle n := Real.arccos_nonneg _
  have near {u v : Sphere n} (hu : S u i ≠ 0) (hv : S v j ≠ 0)
      (h : Rips.θ u v ≤ simplexAngle n) : Rips.θ (U i) (U j) ≤ simplexAngle n + 2*ε := by
    have htri := Rips.triangle (U i) u (U j)
    have htri' := Rips.triangle u v (U j)
    rw [Rips.comm v (U j)] at htri'
    linarith [hS u i hu, hS v j hv]
  rcases joined_support M hi with ⟨a,hi⟩ | ⟨u,hu,hi⟩ | ⟨a,u,hi⟩ <;>
    rcases joined_support M hj with ⟨b,hj⟩ | ⟨v,hv,hj⟩ | ⟨b,v,hj⟩
  · exact near hi hj (by rw [Rips.self]; exact base)
  · exact near hi hj (M.angle_le_of_weight_ne_zero hv)
  · exact (b (right_eq_zero_if_left a)).elim
  · exact near hi hj (Rips.comm _ _ ▸ (M.angle_le_of_weight_ne_zero hu))
  · exact near hi hj (M.diam _ _ _)
  · exact near hi hj (M.diam _ _ _)
  · exact (a (right_eq_zero_if_left b)).elim
  · exact near hi hj (M.diam _ _ _)
  · exact near hi hj (M.diam _ _ _)

/-- The moving simplex gives an equivariant map from the (n+2)-sphere to
the weak Rips realization at every scale strictly above the simplex angle
and below π. The construction uses finitely many fixed vertices. -/
theorem coindex_succ_succ_of_movingSimplex {n : ℕ} (M : MovingSimplex n) {r : ℝ}
    (hr : simplexAngle n < r) (hπ : r < Real.pi) :
    CoindexGE (Rips.action (Rips.whole n) hπ ((Real.arccos_nonneg _).trans hr.le)) (n+2) := by
  let ε := (r-simplexAngle n)/3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨T,hT,S,hS,nn,ts,odd,close⟩ := sampleWeights n hε
  let G : FlagComplex.Data ↥T := Rips.graph (Rips.sample T hT) hπ
  let H : FlagComplex.Data (Sphere n) := Rips.graph (Rips.whole n) hπ
  have h0 : 0 ≤ r := (Real.arccos_nonneg _).trans hr.le
  have lands (p : SphereJoinDomain n) : joinedWeights M S p ∈ FlagComplex.points G := by
    refine ⟨⟨joined_nonneg M nn p, joined_sum_one M ts p⟩, ?_⟩
    intro i j hi hj
    change Rips.θ i.val j.val ≤ r
    have h := joined_adjacent M close p hi hj
    dsimp [ε] at h
    linarith
  let F : C(SphereJoinDomain n,FlagComplex.points G) :=
    ⟨fun p => ⟨joinedWeights M S p, lands p⟩, (joined_continuous M hS).subtype_mk lands⟩
  have hc : CoindexGE (FlagComplex.flip G) (n+2) := by
    apply coindex_of_sphereJoin F
    · intro p
      exact Subtype.ext (funext (joined_odd M odd p))
    · intro x z z' t ht
      apply Subtype.ext
      exact (joined_zero M S x z t ht).trans (joined_zero M S x z' t ht).symm
    · intro x x' z t ht
      apply Subtype.ext
      exact (joined_one M S x z t ht).trans (joined_one M S x' z t ht).symm
  exact FlagComplex.coindex_of_map (G := G) (H := H)
    (Rips.refl (Rips.sample T hT) hπ h0) (Rips.refl (Rips.whole n) hπ h0)
    (fun i : ↥T => i.val) (fun _ _ h => h) (fun _ => rfl) hc

end TopComb.Rips
