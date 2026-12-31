import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open BigOperators Finset
noncomputable section

namespace RandomThresholds.SpectralSection

variable {V : Type*} [Fintype V]

/-- The link weights come from one symmetric function on ordered triples;
    for a simplicial complex this is the indicator of triangular faces. -/
def edgeWeight (t : V → V → V → ℝ) (u v : V) : ℝ :=
  ∑ z, t u v z

def vertexWeight (w : V → V → ℝ) (u : V) : ℝ :=
  ∑ v, w u v

def energy (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u, ∑ v, w u v * f u * f v

def weightedNormSq (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u, vertexWeight w u * f u ^ 2

def weightedMeanNum (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u, vertexWeight w u * f u

def mass (w : V → V → ℝ) : ℝ :=
  ∑ u, vertexWeight w u

def rowMean (w : V → V → ℝ) (f : V → ℝ) (u : V) : ℝ :=
  (∑ v, w u v * f v) / vertexWeight w u

theorem edgeWeight_symm (t : V → V → V → ℝ)
    (hs : ∀ u v z, t u v z = t v u z) :
    ∀ u v, edgeWeight t u v = edgeWeight t v u := by
  intro u v
  unfold edgeWeight
  exact sum_congr rfl fun z _ => hs u v z

theorem sum_link_energy (t : V → V → V → ℝ) (f : V → ℝ)
    (hc : ∀ u v z, t u v z = t v z u) :
    (∑ u, ∑ v, ∑ z, t u v z * f v * f z) = energy (edgeWeight t) f := by
  calc
    (∑ u, ∑ v, ∑ z, t u v z * f v * f z)
      = ∑ v, ∑ u, ∑ z, t u v z * f v * f z := sum_comm
    _ = ∑ v, ∑ z, ∑ u, t u v z * f v * f z := by
      apply sum_congr rfl
      intro v _
      exact sum_comm
    _ = energy (edgeWeight t) f := by
      unfold energy edgeWeight
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro z _
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun u _ => by rw [hc]

theorem sum_link_norm (w : V → V → ℝ) (f : V → ℝ)
    (hs : ∀ u v, w u v = w v u) :
    (∑ u, ∑ v, w u v * f v ^ 2) = weightedNormSq w f := by
  unfold weightedNormSq vertexWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_mul]
  exact sum_congr rfl fun u _ => by rw [hs]

/-- Sum of the actual weighted link Rayleigh inequalities.  This establishes
    the global quadratic-form inequality A ≤ lamI + (1−lam)A² for normalized
    adjacency, expressed using the original vertex measure. -/
theorem weighted_link_rayleigh
    (t : V → V → V → ℝ) (f : V → ℝ) (lam : ℝ)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t v z u)
    (hl : ∀ u,
      (∑ v, ∑ z, t u v z * f v * f z) ≤
        lam * (∑ v, edgeWeight t u v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight t) u * rowMean (edgeWeight t) f u ^ 2) :
    energy (edgeWeight t) f ≤ lam * weightedNormSq (edgeWeight t) f +
       (1 - lam) * weightedNormSq (edgeWeight t) (rowMean (edgeWeight t) f) := by
  calc
    energy (edgeWeight t) f =
        ∑ u, ∑ v, ∑ z, t u v z * f v * f z := (sum_link_energy t f hc).symm
    _ ≤ ∑ u, (lam * (∑ v, edgeWeight t u v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight t) u * rowMean (edgeWeight t) f u ^ 2) :=
      sum_le_sum fun u _ => hl u
    _ = lam * weightedNormSq (edgeWeight t) f +
         (1 - lam) * weightedNormSq (edgeWeight t) (rowMean (edgeWeight t) f) := by
      rw [sum_add_distrib, ← mul_sum, sum_link_norm _ _ (edgeWeight_symm t hs)]
      unfold weightedNormSq
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      ring

theorem energy_rowMean (w : V → V → ℝ) (f : V → ℝ)
    (hp : ∀ u, vertexWeight w u ≠ 0) :
    energy w f = ∑ u, vertexWeight w u * f u * rowMean w f u := by
  unfold energy rowMean
  apply sum_congr rfl
  intro u _
  calc
    (∑ v, w u v * f u * f v) = f u * (∑ v, w u v * f v) := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    _ = vertexWeight w u * f u * ((∑ v, w u v * f v) / vertexWeight w u) := by
      field_simp [hp u]

/-- The scalar spectral gap forced by the link Rayleigh inequality. -/
theorem eigenvalue_gap {lam t : ℝ}
    (_hl : 0 ≤ lam) (hh : lam < (1/2 : ℝ)) (ht : t < 1)
    (h : t ≤ lam + (1 - lam) * t ^ 2) :
    t ≤ lam / (1 - lam) := by
  have hd : 0 < 1 - lam := by linarith
  apply (le_div_iff₀ hd).2
  by_contra hn
  have hpos : 0 < t * (1 - lam) - lam := by linarith
  have := mul_pos (sub_pos.mpr ht) hpos
  nlinarith

theorem weighted_eigenvalue_gap (t : V → V → V → ℝ) (f : V → ℝ)
    (lam μ : ℝ)
    (hp : ∀ u, vertexWeight (edgeWeight t) u ≠ 0)
    (hn : 0 < weightedNormSq (edgeWeight t) f)
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2 : ℝ)) (hμ : μ < 1)
    (heig : ∀ u, rowMean (edgeWeight t) f u = μ * f u)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t v z u)
    (hl : ∀ u,
      (∑ v, ∑ z, t u v z * f v * f z) ≤
        lam * (∑ v, edgeWeight t u v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight t) u * rowMean (edgeWeight t) f u ^ 2) :
    μ ≤ lam / (1 - lam) := by
  have h := weighted_link_rayleigh t f lam hs hc hl
  have hE : energy (edgeWeight t) f = μ * weightedNormSq (edgeWeight t) f := by
    rw [energy_rowMean _ _ hp]
    unfold weightedNormSq
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [heig]; ring
  have hN : weightedNormSq (edgeWeight t) (rowMean (edgeWeight t) f)
      = μ ^ 2 * weightedNormSq (edgeWeight t) f := by
    unfold weightedNormSq
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [heig]; ring
  rw [hE, hN] at h
  apply eigenvalue_gap hlam hlam' hμ
  by_contra hnineq
  have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hnineq)) hn
  nlinarith only [h, hpos]


theorem weightedMean_shift (w : V → V → ℝ) (f : V → ℝ) (b : ℝ) :
    weightedMeanNum w (fun u => f u - b) = weightedMeanNum w f - b * mass w := by
  unfold weightedMeanNum mass
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by ring

theorem weightedNormSq_shift (w : V → V → ℝ) (f : V → ℝ) (b : ℝ) :
    weightedNormSq w (fun u => f u - b) =
      weightedNormSq w f - 2 * b * weightedMeanNum w f + b ^ 2 * mass w := by
  unfold weightedNormSq weightedMeanNum mass
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

theorem energy_shift (w : V → V → ℝ) (f : V → ℝ) (b : ℝ)
    (hs : ∀ u v, w u v = w v u) :
    energy w (fun u => f u - b) =
      energy w f - 2 * b * weightedMeanNum w f + b ^ 2 * mass w := by
  have h1 : (∑ u, ∑ v, w u v * f u) = weightedMeanNum w f := by
    unfold weightedMeanNum vertexWeight
    exact sum_congr rfl fun u _ => (sum_mul _ _ _).symm
  have h2 : (∑ u, ∑ v, w u v * f v) = weightedMeanNum w f := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hs]
  have h3 : (∑ u, ∑ v, w u v) = mass w := rfl
  calc
    energy w (fun u => f u - b) =
      ∑ u, ∑ v, (w u v * f u * f v - b * (w u v * f u) -
        b * (w u v * f v) + b ^ 2 * w u v) := by
      unfold energy
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ = energy w f - b * weightedMeanNum w f - b * weightedMeanNum w f + b ^ 2 * mass w := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, energy, h1, h2, h3]
    _ = _ := by ring

section Cover

variable {Q : ℕ}

def sectionIndicator (s : V → Fin Q) (x : V × Fin Q) : ℝ :=
  if x.2 = s x.1 then 1 else 0

theorem section_mean (w : (V × Fin Q) → (V × Fin Q) → ℝ)
    (m : V → ℝ) (s : V → Fin Q)
    (hm : ∀ u i, vertexWeight w (u,i) = m u) :
    weightedMeanNum w (sectionIndicator s) = ∑ u, m u := by
  classical
  unfold weightedMeanNum
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp [sectionIndicator, hm, mul_ite, sum_ite_eq']

theorem section_norm (w : (V × Fin Q) → (V × Fin Q) → ℝ)
    (m : V → ℝ) (s : V → Fin Q)
    (hm : ∀ u i, vertexWeight w (u,i) = m u) :
    weightedNormSq w (sectionIndicator s) = ∑ u, m u := by
  classical
  unfold weightedNormSq
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp [sectionIndicator, hm, mul_ite, apply_ite (fun x : ℝ => x ^ 2), sum_ite_eq']

theorem cover_mass (w : (V × Fin Q) → (V × Fin Q) → ℝ)
    (m : V → ℝ) (hm : ∀ u i, vertexWeight w (u,i) = m u) :
    mass w = (Q : ℝ) * ∑ u, m u := by
  classical
  unfold mass
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro u _
  simp [hm]

theorem section_energy (w : (V × Fin Q) → (V × Fin Q) → ℝ)
    (s : V → Fin Q) :
    energy w (sectionIndicator s) = ∑ u, ∑ v, w (u,s u) (v,s v) := by
  classical
  unfold energy
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp [Fintype.sum_prod_type, sectionIndicator, mul_ite]

/-- For a finite indexed cover with pulled-back vertex weights, the selected
    section's directed edge weight is bounded by its centered Rayleigh gap. -/
theorem section_bound (w : (V × Fin Q) → (V × Fin Q) → ℝ)
    (m : V → ℝ) (s : V → Fin Q) (a : ℝ)
    (hq : 0 < Q) (hs : ∀ u v, w u v = w v u)
    (hm : ∀ u i, vertexWeight w (u,i) = m u)
    (hGap : ∀ f, weightedMeanNum w f = 0 → energy w f ≤ a * weightedNormSq w f) :
    (∑ u, ∑ v, w (u,s u) (v,s v)) ≤
      (a + (1 - a) / (Q : ℝ)) * ∑ u, m u := by
  let f := sectionIndicator s
  let b : ℝ := 1 / (Q : ℝ)
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hc : weightedMeanNum w (fun u => f u - b) = 0 := by
    rw [weightedMean_shift, section_mean _ m s hm, cover_mass _ m hm]
    dsimp [b]
    field_simp [hQ]
    ring
  have hb : energy w (fun u => f u - b) ≤ a * weightedNormSq w (fun u => f u - b) :=
    hGap _ hc
  rw [energy_shift _ _ _ hs, weightedNormSq_shift, section_mean _ m s hm,
    section_norm _ m s hm, cover_mass _ m hm, section_energy _ s] at hb
  have hqpos : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hbq : b * (Q : ℝ) = 1 := by dsimp [b]; field_simp
  have hbq2 : b ^ 2 * (Q : ℝ) = b := by
    calc
      _ = b * (b * (Q : ℝ)) := by ring
      _ = b := by rw [hbq, mul_one]
  have h1 : b ^ 2 * ((Q : ℝ) * ∑ u, m u) = b * ∑ u, m u := by
    rw [← mul_assoc, hbq2]
  rw [h1] at hb
  have h2 : (a + (1 - a) / (Q : ℝ)) * ∑ u, m u =
      a * (∑ u, m u - b * ∑ u, m u) + b * ∑ u, m u := by
    dsimp [b]
    ring
  rw [h2]
  linarith only [hb]

end Cover


section AbstractSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spectral theorem transfer: high-eigenvalue directions orthogonal to the
    tested vector do not contribute to its Rayleigh quotient. -/
theorem symmetric_rayleigh_bound (T : E →ₗ[ℝ] E) (hs : T.IsSymmetric)
    (a : ℝ) (x : E)
    (h : ∀ (mu : ℝ) (v : E), v ≠ 0 → T v = mu • v →
      mu ≤ a ∨ inner ℝ v x = 0) :
    inner ℝ x (T x) ≤ a * inner ℝ x x := by
  classical
  let n := Module.finrank ℝ E
  let b := hs.eigenvectorBasis (n := n) rfl
  let ev := hs.eigenvalues (n := n) rfl
  have hcoord (i : Fin n) : (b.repr (T x)).ofLp i = ev i * (b.repr x).ofLp i := by
    exact hs.eigenvectorBasis_apply_self_apply (n := n) rfl x i
  have him : inner ℝ x (T x) = ∑ i, ev i * ((b.repr x).ofLp i)^2 := by
    rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct
    exact sum_congr rfl fun i _ => by rw [hcoord]; simp only [star_trivial]; ring
  have hn : inner ℝ x x = ∑ i, ((b.repr x).ofLp i)^2 := by
    rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct
    exact sum_congr rfl fun i _ => by simp only [star_trivial]; ring
  rw [him, hn, mul_sum]
  apply sum_le_sum
  intro i _
  have hv : b i ≠ 0 := by
    intro hzero
    have hnorm := b.orthonormal.1 i
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have he := h (ev i) (b i) hv (hs.apply_eigenvectorBasis (n := n) rfl i)
  rcases he with hle | hzero
  · exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · rw [b.repr_apply_apply, hzero]; simp

end AbstractSpectral


section WeightedSpectral

open WithLp

def normalizedMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  fun u v => w u v / (Real.sqrt (vertexWeight w u) * Real.sqrt (vertexWeight w v))

def weightedCoord (w : V → V → ℝ) (f : V → ℝ) : EuclideanSpace ℝ V :=
  toLp 2 fun u => Real.sqrt (vertexWeight w u) * f u

def weightedUncoord (w : V → V → ℝ) (x : EuclideanSpace ℝ V) : V → ℝ :=
  fun u => x.ofLp u / Real.sqrt (vertexWeight w u)

theorem normalizedMatrix_hermitian (w : V → V → ℝ)
    (hs : ∀ u v, w u v = w v u) : (normalizedMatrix w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial, normalizedMatrix]
  rw [hs i j, mul_comm (Real.sqrt (vertexWeight w i))]

theorem weightedUncoord_coord (w : V → V → ℝ) (f : V → ℝ)
    (hp : ∀ u, 0 < vertexWeight w u) :
    weightedUncoord w (weightedCoord w f) = f := by
  funext u
  unfold weightedUncoord weightedCoord
  change Real.sqrt (vertexWeight w u) * f u / Real.sqrt (vertexWeight w u) = f u
  field_simp [(Real.sqrt_pos.2 (hp u)).ne']

theorem weightedCoord_uncoord (w : V → V → ℝ) (x : EuclideanSpace ℝ V)
    (hp : ∀ u, 0 < vertexWeight w u) :
    weightedCoord w (weightedUncoord w x) = x := by
  apply PiLp.ext
  intro u
  unfold weightedCoord weightedUncoord
  change Real.sqrt (vertexWeight w u) * (x.ofLp u / Real.sqrt (vertexWeight w u)) = x.ofLp u
  field_simp [(Real.sqrt_pos.2 (hp u)).ne']

theorem weightedCoord_inner (w : V → V → ℝ) (f g : V → ℝ)
    (hp : ∀ u, 0 ≤ vertexWeight w u) :
    inner ℝ (weightedCoord w f) (weightedCoord w g) =
      ∑ u, vertexWeight w u * f u * g u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply sum_congr rfl
  intro u _
  simp only [star_trivial, weightedCoord, ofLp_toLp]
  calc
    _ = (Real.sqrt (vertexWeight w u)) ^ 2 * f u * g u := by ring
    _ = _ := by rw [Real.sq_sqrt (hp u)]

theorem weightedCoord_norm (w : V → V → ℝ) (f : V → ℝ)
    (hp : ∀ u, 0 ≤ vertexWeight w u) :
    inner ℝ (weightedCoord w f) (weightedCoord w f) = weightedNormSq w f := by
  rw [weightedCoord_inner _ _ _ hp]
  unfold weightedNormSq
  exact sum_congr rfl fun u _ => by ring

theorem normalizedMatrix_apply (w : V → V → ℝ) (f : V → ℝ)
    (hp : ∀ u, 0 < vertexWeight w u) [DecidableEq V] :
    Matrix.toEuclideanLin (normalizedMatrix w) (weightedCoord w f) =
      weightedCoord w (rowMean w f) := by
  change Matrix.toLpLin 2 2 (normalizedMatrix w) (weightedCoord w f) = _
  rw [Matrix.toLpLin_apply]
  apply PiLp.ext
  intro u
  change (∑ v, (w u v / (Real.sqrt (vertexWeight w u) * Real.sqrt (vertexWeight w v))) *
      (Real.sqrt (vertexWeight w v) * f v)) =
    Real.sqrt (vertexWeight w u) * ((∑ v, w u v * f v) / vertexWeight w u)
  rw [div_eq_mul_inv, sum_mul, mul_sum]
  apply sum_congr rfl
  intro v _
  have hu := (Real.sqrt_pos.2 (hp u)).ne'
  have hv := (Real.sqrt_pos.2 (hp v)).ne'
  have hh := Real.sq_sqrt (le_of_lt (hp u))
  field_simp [hu, hv, (hp u).ne']
  rw [hh]
  ring

theorem dirichlet_energy (w : V → V → ℝ) (f : V → ℝ)
    (hs : ∀ u v, w u v = w v u) :
    (∑ u, ∑ v, w u v * (f u - f v)^2) =
      2 * (weightedNormSq w f - energy w f) := by
    have h1 : (∑ u, ∑ v, w u v * f u ^ 2) = weightedNormSq w f := by
      unfold weightedNormSq vertexWeight
      exact sum_congr rfl fun u _ => (sum_mul _ _ _).symm
    have h2 := sum_link_norm w f hs
    calc
      _ = ∑ u, ∑ v, (w u v * f u ^ 2 - 2 * (w u v * f u * f v) + w u v * f v^2) := by
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = weightedNormSq w f - 2 * energy w f + weightedNormSq w f := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, energy]
      _ = _ := by ring
theorem energy_le_norm (w : V → V → ℝ) (f : V → ℝ)
    (hs : ∀ u v, w u v = w v u) (hw : ∀ u v, 0 ≤ w u v) :
    energy w f ≤ weightedNormSq w f := by
  have h := dirichlet_energy w f hs
  have hpos : 0 ≤ (∑ u, ∑ v, w u v * (f u - f v)^2) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (hw u v) (sq_nonneg _)
  linarith only [h, hpos]


/-- Connectivity of the positive-weight graph, expressed via its paths. -/
def PositiveConnected (w : V → V → ℝ) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun i j => 0 < w i j) u v

theorem eq_of_energy_eq_norm (w : V → V → ℝ) (f : V → ℝ)
    (hs : ∀ u v, w u v = w v u) (hw : ∀ u v, 0 ≤ w u v)
    (hc : PositiveConnected w) (he : energy w f = weightedNormSq w f) :
    ∀ u v, f u = f v := by
  have h := dirichlet_energy w f hs
  rw [he, sub_self, mul_zero] at h
  have hlocal : ∀ u v, 0 < w u v → f u = f v := by
    intro u v hp
    have hrow := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _))).mp h u (mem_univ u)
    have hentry := (sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hw u j) (sq_nonneg _))).mp hrow v (mem_univ v)
    rcases mul_eq_zero.mp hentry with hwrong | hsq
    · exact False.elim (hp.ne' hwrong)
    · have hs' : f u - f v = 0 := by
        simpa only [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] using hsq
      linarith
  intro u v
  induction hc u v with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hlocal _ _ hstep)

theorem weightedNormSq_pos (w : V → V → ℝ) (f : V → ℝ)
    (hp : ∀ u, 0 < vertexWeight w u) (hf : f ≠ 0) :
    0 < weightedNormSq w f := by
  classical
  have hn : 0 ≤ weightedNormSq w f :=
    sum_nonneg fun u _ => mul_nonneg (hp u).le (sq_nonneg _)
  by_contra h
  have hz : weightedNormSq w f = 0 := le_antisymm (le_of_not_gt h) hn
  apply hf
  funext u
  have hzero := (sum_eq_zero_iff_of_nonneg
    (fun v _ => mul_nonneg (hp v).le (sq_nonneg (f v)))).mp hz u (mem_univ u)
  rcases mul_eq_zero.mp hzero with hwrong | hsq
  · exact False.elim ((hp u).ne' hwrong)
  · simpa only [Pi.zero_apply, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] using hsq

theorem normalizedMatrix_energy (w : V → V → ℝ) (f : V → ℝ)
    (hp : ∀ u, 0 < vertexWeight w u) [DecidableEq V] :
    inner ℝ (weightedCoord w f) (Matrix.toEuclideanLin (normalizedMatrix w)
      (weightedCoord w f)) = energy w f := by
  rw [normalizedMatrix_apply _ _ hp, weightedCoord_inner _ _ _ (fun u => (hp u).le)]
  exact (energy_rowMean _ _ (fun u => (hp u).ne')).symm

theorem weighted_eigenpair (w : V → V → ℝ) (x : EuclideanSpace ℝ V) (mu : ℝ)
    (hp : ∀ u, 0 < vertexWeight w u) [DecidableEq V]
    (he : Matrix.toEuclideanLin (normalizedMatrix w) x = mu • x) :
    ∀ u, rowMean w (weightedUncoord w x) u = mu * weightedUncoord w x u := by
  have h := normalizedMatrix_apply w (weightedUncoord w x) hp
  rw [weightedCoord_uncoord _ _ hp, he] at h
  intro u
  have hu := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp u) h
  change mu * x.ofLp u =
    Real.sqrt (vertexWeight w u) * rowMean w (weightedUncoord w x) u at hu
  unfold weightedUncoord
  rw [← mul_div_assoc]
  apply (eq_div_iff (Real.sqrt_pos.2 (hp u)).ne').2
  rw [mul_comm (rowMean w (fun v => x.ofLp v / Real.sqrt (vertexWeight w v)) u)]
  exact hu.symm


/-- The centered global Rayleigh bound deduced from all actual weighted link
    Rayleigh bounds using the real symmetric spectral theorem.  The positive
    weight graph is connected, so the eigenvalue \(1\) contributes only in the
    constant direction. -/
theorem centered_spectral_gap
    (t : V → V → V → ℝ) (lam : ℝ)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t v z u)
    (hconn : PositiveConnected (edgeWeight t))
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2 : ℝ))
    (hl : ∀ (f : V → ℝ) u,
      (∑ v, ∑ z, t u v z * f v * f z) ≤
        lam * (∑ v, edgeWeight t u v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight t) u * rowMean (edgeWeight t) f u ^ 2)
    (f : V → ℝ) (hf : weightedMeanNum (edgeWeight t) f = 0) :
    energy (edgeWeight t) f ≤ (lam / (1 - lam)) * weightedNormSq (edgeWeight t) f := by
  classical
  let w := edgeWeight t
  let T := Matrix.toEuclideanLin (normalizedMatrix w)
  have hws : ∀ u v, w u v = w v u := edgeWeight_symm t hs
  have hw : ∀ u v, 0 ≤ w u v := fun u v => sum_nonneg fun z _ => ht u v z
  have hT : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (normalizedMatrix_hermitian w hws)
  have h := symmetric_rayleigh_bound T hT (lam / (1 - lam)) (weightedCoord w f) ?_
  · rw [weightedCoord_norm _ _ (fun u => (hp u).le), normalizedMatrix_energy _ _ hp] at h
    exact h
  intro mu x hx he
  let g := weightedUncoord w x
  have hgc : weightedCoord w g = x := weightedCoord_uncoord w x hp
  have hg : g ≠ 0 := by
    intro hg'
    apply hx
    rw [← hgc, hg']
    apply PiLp.ext
    intro u
    change Real.sqrt (vertexWeight w u) * 0 = 0
    ring
  have heig := weighted_eigenpair w x mu hp he
  have hn := weightedNormSq_pos w g hp hg
  have henergy : energy w g = mu * weightedNormSq w g := by
    rw [energy_rowMean _ _ (fun u => (hp u).ne')]
    unfold weightedNormSq
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [heig]; ring
  have hle := energy_le_norm w g hws hw
  have hmu : mu ≤ 1 := by
    by_contra hbad
    have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hbad)) hn
    nlinarith only [henergy, hle, hpos]
  by_cases hlt : mu < 1
  · left
    exact weighted_eigenvalue_gap t g lam mu (fun u => (hp u).ne') hn hlam hlam' hlt heig hs hc (hl g)
  · right
    have heq : mu = 1 := le_antisymm hmu (le_of_not_gt hlt)
    have hconst : ∀ u v, g u = g v := by
      apply eq_of_energy_eq_norm w g hws hw hconn
      rw [henergy, heq, one_mul]
    rw [← hgc, weightedCoord_inner _ _ _ (fun u => (hp u).le)]
    by_cases hV : Nonempty V
    · let u0 : V := Classical.choice hV
      calc
        _ = g u0 * weightedMeanNum w f := by
          unfold weightedMeanNum
          rw [mul_sum]
          exact sum_congr rfl fun u _ => by rw [hconst u u0]; ring
        _ = 0 := by rw [hf, mul_zero]
    · have : IsEmpty V := not_nonempty_iff.mp hV
      simp

end WeightedSpectral

/-- Combined finite cover theorem: an actual family of weighted link
    Rayleigh inequalities forces the stated upper bound on the weight of
    the edges selected by any section. -/
theorem section_bound_from_links {Q : ℕ}
    (t : (V × Fin Q) → (V × Fin Q) → (V × Fin Q) → ℝ)
    (m : V → ℝ) (s : V → Fin Q) (lam : ℝ)
    (hq : 0 < Q)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t v z u)
    (hconn : PositiveConnected (edgeWeight t))
    (hm : ∀ u i, vertexWeight (edgeWeight t) (u,i) = m u)
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2 : ℝ))
    (hl : ∀ (f : V × Fin Q → ℝ) u,
      (∑ v, ∑ z, t u v z * f v * f z) ≤
        lam * (∑ v, edgeWeight t u v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight t) u * rowMean (edgeWeight t) f u ^ 2) :
    (∑ u, ∑ v, edgeWeight t (u,s u) (v,s v)) ≤
      (lam / (1 - lam) + (1 - lam / (1 - lam)) / (Q : ℝ)) * ∑ u, m u := by
  apply section_bound (edgeWeight t) m s (lam / (1 - lam)) hq (edgeWeight_symm t hs) hm
  exact centered_spectral_gap t lam hp ht hs hc hconn hlam hlam' hl


end RandomThresholds.SpectralSection
