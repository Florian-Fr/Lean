module

public import Mathlib.Analysis.Convex.Exposed
public import SignRank.Warren
public import TopComb.Arrangement.ChirotopeCovectors
public import TopComb.Arrangement.HyperplaneRealizationCount
public import TopComb.Arrangement.HyperplaneSeparationCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# The number of order types and of labelled polytopes

The order type of a configuration `x j`, `j ∈ ι`, of points in `ℝ ^ d` is the family of signs of the
determinants of all `(d + 1)`-tuples of the vectors `(1, x j)`. Warren's bound in the form of
`theorem_33_explicit` gives an upper bound for the number of order types; the order type of the
vertices determines the faces of a polytope, and the partitions of a configuration by hyperplanes.

* `ncard_orderTypes_le`: at most `n ^ (d (d + 1) n)` order types of `n ≥ 87` labelled points in
  `ℝ ^ d`, with the degenerate ones; `ncard_orderTypes_le_explicit` is the bound for all `n`.
* `faceSets_eq_of_orderType_eq`: the order type determines the faces of the convex hull.
* `ncard_labelledPolytopes_le`: at most `n ^ (d (d + 1) n)` combinatorial types of labelled
  `d`-polytopes with `n ≥ 87` vertices.
* `two_pow_le_entropy`, `half_sub_lt_realizationDim`: the bounds for the dimension of a realization
  of `m` subsets of an `n`-element set by points and hyperplanes if `m` is much larger than `n ^ 2`.

## References

* J. E. Goodman, R. Pollack, *Upper bounds for configurations and polytopes in `ℝ ^ d`*, Discrete
  Comput. Geom. 1 (1986), 219–227.
* N. Alon, *The number of polytopes, configurations and real matroids*, Mathematika 33 (1986),
  62–71.
* N. Alon, P. Frankl, V. Rödl, *Geometrical realization of set systems and probabilistic
  communication complexity*, 26th Annual Symposium on Foundations of Computer Science (1985),
  277–280.
-/

open Finset TopComb

namespace SignRank

/-! ### Chirotopes of polynomial families -/

section Polynomials

variable {σ ι : Type*} {d : ℕ}

/-- The determinant of a square matrix of polynomials of degree at most `1` whose first column is
constant has degree at most the number of the other columns. -/
theorem totalDegree_det_le (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial σ ℝ))
    (h1 : ∀ i k, (A i k).totalDegree ≤ 1) (h0 : ∀ i, (A i 0).totalDegree = 0) :
    A.det.totalDegree ≤ d := by
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun τ _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h2 : (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ ℝ)).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C (σ := σ) (R := ℝ)), MvPolynomial.totalDegree_C]
  rw [h2, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [Fin.sum_univ_succ, h0, zero_add]
  exact (sum_le_sum fun i _ => h1 _ _).trans (by simp)

/-- **The number of chirotopes of a polynomial family of configurations**: if the coordinates of the
vectors are polynomials of degree at most `1` in the variables `σ` and the first coordinates are
constant, Warren's bound applies to the `(d + 1)`-element sets of indices. -/
theorem ncard_chirotopes_le [Fintype σ] [Fintype ι] (hd : 1 ≤ d)
    (R : ι → Fin (d + 1) → MvPolynomial σ ℝ) (h1 : ∀ j k, (R j k).totalDegree ≤ 1)
    (h0 : ∀ j, (R j 0).totalDegree = 0) :
    ((Set.range fun x : σ → ℝ => chirotope fun j k => MvPolynomial.eval x (R j k)).ncard : ℝ) ≤
      (32 * Real.exp 1 * d * ((Fintype.card ι).choose (d + 1) + Fintype.card σ) /
        Fintype.card σ) ^ Fintype.card σ := by
  classical
  let f : {s : Finset ι // s.card = d + 1} ⊕ σ → MvPolynomial σ ℝ :=
    Sum.elim (fun s => Matrix.det (Matrix.of fun i => R (enumSubset s i))) fun _ => 0
  have hf : ∀ i, (f i).totalDegree ≤ d := by
    rintro (s | s)
    · exact totalDegree_det_le _ (fun _ _ => h1 _ _) fun _ => h0 _
    · simp [f]
  have hcard : Fintype.card ({s : Finset ι // s.card = d + 1} ⊕ σ) =
      (Fintype.card ι).choose (d + 1) + Fintype.card σ := by
    rw [Fintype.card_sum, Fintype.card_finset_len]
  have key := theorem_33_explicit d hd f hf (by rw [hcard]; omega)
  rw [hcard, Nat.cast_add] at key
  refine le_trans (Nat.cast_le.2 ?_) key
  refine Set.ncard_le_ncard_of_injOn
    (fun c => Sum.elim (fun s => c (enumSubset s)) fun _ => 0) ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨x, rfl⟩
    refine ⟨x, funext fun i => ?_⟩
    rcases i with s | s
    · change SignType.sign (MvPolynomial.eval x (Matrix.det _)) = SignType.sign (Matrix.det _)
      rw [RingHom.map_det]
      rfl
    · simp [f]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact chirotope_eq_of_enumSubset fun s => congrFun h (Sum.inl s)

end Polynomials

/-! ### Order types -/

section OrderType

variable {ι : Type*} {d : ℕ}

/-- The vector `(1, x)`. -/
def liftPoint (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 x

/-- The order type of a configuration of points in `ℝ ^ d`: the orientations of all ordered
`(d + 1)`-tuples of the points, with the value `0` for affinely dependent tuples. -/
noncomputable def orderType (x : ι → Fin d → ℝ) : (Fin (d + 1) → ι) → SignType :=
  chirotope fun j => liftPoint (x j)

/-- Affine functions are linear functionals on the lifted points. -/
theorem exists_linear_liftPoint (a : Fin d → ℝ) (b : ℝ) :
    ∃ g : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ, ∀ x, g (liftPoint x) = a ⬝ᵥ x + b := by
  refine ⟨dotProductBilin ℝ ℝ (Fin.cons b a : Fin (d + 1) → ℝ), fun x => ?_⟩
  change (Fin.cons b a : Fin (d + 1) → ℝ) ⬝ᵥ (Fin.cons 1 x : Fin (d + 1) → ℝ) = _
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Linear functionals are affine functions on the lifted points. -/
theorem exists_affine_liftPoint (g : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) :
    ∃ (a : Fin d → ℝ) (b : ℝ), ∀ x, g (liftPoint x) = a ⬝ᵥ x + b := by
  refine ⟨fun k => g (Pi.single k.succ 1), g (Pi.single 0 1), fun x => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ g (liftPoint x), Fin.sum_univ_succ, add_comm, dotProduct]
  have h : ∀ i : Fin (d + 1), (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := fun i => by
    funext j
    simp [Pi.single_apply, eq_comm]
  simp only [h, liftPoint, Fin.cons_zero, Fin.cons_succ, one_mul, smul_eq_mul, mul_comm]

/-- The lifted points of a configuration that spans the space affinely span the space. -/
theorem span_liftPoint_eq_top {x : ι → Fin d → ℝ} (hx : affineSpan ℝ (Set.range x) = ⊤) :
    Submodule.span ℝ (Set.range fun j => liftPoint (x j)) = ⊤ := by
  by_contra hne
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨a, b, hab⟩ := exists_affine_liftPoint g
  let φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    (dotProductBilin ℝ ℝ a).toAffineMap + AffineMap.const ℝ _ b
  have hφ : ∀ y, φ y = a ⬝ᵥ y + b := fun _ => rfl
  have h1 : φ = AffineMap.const ℝ _ 0 := AffineMap.ext_on hx (by
    rintro _ ⟨j, rfl⟩
    rw [hφ, ← hab]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨j, rfl⟩)))
  have h2 : ∀ y, a ⬝ᵥ y + b = 0 := fun y => by
    rw [← hφ, h1]
    rfl
  have hb : b = 0 := by simpa using h2 0
  have ha : a = 0 := by
    funext k
    have := h2 (Pi.single k 1)
    simpa [hb] using this
  refine hg0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
  have h3 : ∀ y, g (liftPoint y) = 0 := fun y => by rw [hab, h2]
  have h4 : (Pi.single 0 1 : Fin (d + 1) → ℝ) = liftPoint 0 := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [liftPoint]
  have h5 : g (Pi.single 0 1) = 0 := by rw [h4, h3]
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using h5
  · have h6 : (Pi.single k.succ 1 : Fin (d + 1) → ℝ) = liftPoint (Pi.single k 1) - liftPoint 0 := by
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [liftPoint]
      · simp [liftPoint, Pi.single_apply]
    have h7 : g (Pi.single k.succ 1) = 0 := by rw [h6, map_sub, h3, h3, sub_zero]
    simpa using h7

/-! ### Faces -/

/-- The faces of the convex hull of a configuration, given by the labels of the points on them: the
sets of labels at which an affine function attains its maximum `b` over the configuration, and the
empty set. -/
def faceSets (x : ι → Fin d → ℝ) : Set (Set ι) :=
  {S | ∃ (a : Fin d → ℝ) (b : ℝ), (∀ j, a ⬝ᵥ x j ≤ b) ∧ S = {j | a ⬝ᵥ x j = b}}

/-- The nonempty sets in `faceSets x` are the sets of labels of the points on the nonempty exposed
faces of the convex hull. -/
theorem mem_faceSets_iff {x : ι → Fin d → ℝ} {S : Set ι} (hS : S.Nonempty) :
    S ∈ faceSets x ↔ ∃ F : Set (Fin d → ℝ), F.Nonempty ∧
      IsExposed ℝ (convexHull ℝ (Set.range x)) F ∧ S = x ⁻¹' F := by
  constructor
  · rintro ⟨a, b, h, rfl⟩
    obtain ⟨j₀, hj₀⟩ := hS
    have hconv : ∀ y ∈ convexHull ℝ (Set.range x), a ⬝ᵥ y ≤ b := by
      have h1 : Convex ℝ {y : Fin d → ℝ | a ⬝ᵥ y ≤ b} :=
        convex_halfSpace_le (dotProductBilin ℝ ℝ a).isLinear b
      exact fun y hy => convexHull_min (by rintro _ ⟨j, rfl⟩; exact h j) h1 hy
    refine ⟨{y ∈ convexHull ℝ (Set.range x) | a ⬝ᵥ y = b},
      ⟨x j₀, subset_convexHull ℝ _ ⟨j₀, rfl⟩, hj₀⟩, fun _ => ?_, ?_⟩
    · refine ⟨(dotProductBilin ℝ ℝ a).toContinuousLinearMap, ?_⟩
      ext y
      refine and_congr_right fun hy => ⟨fun h1 z hz => ?_, fun h1 => ?_⟩
      · change a ⬝ᵥ z ≤ a ⬝ᵥ y
        rw [h1]
        exact hconv z hz
      · have h2 : a ⬝ᵥ x j₀ ≤ a ⬝ᵥ y := h1 _ (subset_convexHull ℝ _ ⟨j₀, rfl⟩)
        exact le_antisymm (hconv y hy) (hj₀.symm.le.trans h2)
    · ext j
      exact ⟨fun hj => ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, hj⟩, fun hj => hj.2⟩
  · rintro ⟨F, hF, hexp, rfl⟩
    obtain ⟨l, rfl⟩ := hexp hF
    obtain ⟨j₀, -, hj₀⟩ := hS
    have hl : ∀ y, l y = (fun k => l (Pi.single k 1)) ⬝ᵥ y := fun y => by
      have h1 := LinearMap.pi_apply_eq_sum_univ l.toLinearMap y
      refine h1.trans (sum_congr rfl fun k _ => ?_)
      have h2 : (fun j => if k = j then (1 : ℝ) else 0) = Pi.single k 1 := by
        funext j
        simp [Pi.single_apply, eq_comm]
      rw [h2, smul_eq_mul, mul_comm]
      rfl
    refine ⟨fun k => l (Pi.single k 1), l (x j₀), fun j => ?_, ?_⟩
    · rw [← hl]
      exact hj₀ _ (subset_convexHull ℝ _ ⟨j, rfl⟩)
    · ext j
      change (_ ∧ _) ↔ _ ⬝ᵥ _ = _
      rw [← hl]
      refine ⟨fun h => le_antisymm (hj₀ _ h.1) (h.2 _ (subset_convexHull ℝ _ ⟨j₀, rfl⟩)),
        fun h => ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, fun z hz => ?_⟩⟩
      rw [h]
      exact hj₀ z hz

theorem faceSets_subset_of_orderType_eq [Finite ι] {x y : ι → Fin d → ℝ}
    (hx : affineSpan ℝ (Set.range x) = ⊤) (h : orderType x = orderType y) :
    faceSets x ⊆ faceSets y := by
  rintro S ⟨a, b, hab, rfl⟩
  obtain ⟨g, hg⟩ := exists_linear_liftPoint (-a) b
  have hg' : ∀ j, g (liftPoint (x j)) = b - a ⬝ᵥ x j := fun j => by
    rw [hg, neg_dotProduct]
    ring
  obtain ⟨g', hg''⟩ := exists_functional_of_chirotope_eq (span_liftPoint_eq_top hx) h g fun j => by
    rw [hg']
    linarith [hab j]
  obtain ⟨a', b', hab'⟩ := exists_affine_liftPoint g'
  have h1 : ∀ j, SignType.sign (a' ⬝ᵥ y j + b') = SignType.sign (b - a ⬝ᵥ x j) := fun j => by
    rw [← hab', hg'', hg']
  refine ⟨-a', b', fun j => ?_, ?_⟩
  · have h2 : 0 ≤ a' ⬝ᵥ y j + b' := by
      rw [← sign_nonneg_iff, h1, sign_nonneg_iff]
      linarith [hab j]
    rw [neg_dotProduct]
    linarith
  · ext j
    have h2 : a' ⬝ᵥ y j + b' = 0 ↔ b - a ⬝ᵥ x j = 0 := by
      rw [← sign_eq_zero_iff, h1, sign_eq_zero_iff]
    simp only [Set.mem_ofPred_eq, neg_dotProduct]
    constructor <;> intro h3
    · linarith [h2.2 (by linarith)]
    · linarith [h2.1 (by linarith)]

/-- **The order type determines the faces of the convex hull.** -/
theorem faceSets_eq_of_orderType_eq [Finite ι] {x y : ι → Fin d → ℝ}
    (hx : affineSpan ℝ (Set.range x) = ⊤) (hy : affineSpan ℝ (Set.range y) = ⊤)
    (h : orderType x = orderType y) : faceSets x = faceSets y :=
  (faceSets_subset_of_orderType_eq hx h).antisymm (faceSets_subset_of_orderType_eq hy h.symm)

/-! ### The number of order types -/

/-- **The number of order types** of `n` labelled points in `ℝ ^ d`, all `n ≥ 1` and `d ≥ 1`. -/
theorem ncard_orderTypes_le_explicit {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ((Set.range fun x : Fin n → Fin d → ℝ => orderType x).ncard : ℝ) ≤
      (32 * Real.exp 1 * (n.choose (d + 1) / n + d)) ^ (n * d) := by
  let R : Fin n → Fin (d + 1) → MvPolynomial (Fin n × Fin d) ℝ := fun j =>
    Fin.cons 1 fun k => MvPolynomial.X (j, k)
  have h1 : ∀ j k, (R j k).totalDegree ≤ 1 := fun j k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [R]
    · simp [R]
  have key := ncard_chirotopes_le hd R h1 fun j => by simp [R]
  have h2 : (Set.range fun x : Fin n → Fin d → ℝ => orderType x) =
      Set.range fun x : Fin n × Fin d → ℝ => chirotope fun j k => MvPolynomial.eval x (R j k) := by
    have h3 : ∀ x : Fin n × Fin d → ℝ, (chirotope fun j k => MvPolynomial.eval x (R j k)) =
        orderType fun j k => x (j, k) := fun x => by
      rw [orderType]
      congr 1
      funext j k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [R, liftPoint]
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun p => x p.1 p.2, h3 _⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun j k => x (j, k), (h3 x).symm⟩
  rw [h2]
  refine key.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  congr 1
  field_simp

theorem thirtyTwo_exp_le : 32 * Real.exp 1 ≤ 87 := by
  have := Real.exp_one_lt_d9
  linarith

/-- **The number of order types** (J. E. Goodman and R. Pollack, *Upper bounds for configurations
and polytopes in `ℝ ^ d`*, 1986): there are at most `n ^ (d (d + 1) n)` order types of `n ≥ 87`
labelled points in `ℝ ^ d`, simple or not. -/
theorem ncard_orderTypes_le {n d : ℕ} (hn : 87 ≤ n) (hd : 1 ≤ d) :
    (Set.range fun x : Fin n → Fin d → ℝ => orderType x).ncard ≤ n ^ (d * (d + 1) * n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 : (n.choose (d + 1) : ℝ) / n + d ≤ (n : ℝ) ^ d := by
    have h2 : n.choose (d + 1) * 2 ≤ n ^ (d + 1) := by
      calc n.choose (d + 1) * 2 ≤ n.choose (d + 1) * (d + 1).factorial :=
            Nat.mul_le_mul_left _ ((Nat.self_le_factorial 2).trans (Nat.factorial_le (by omega)))
        _ = n.descFactorial (d + 1) := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ ≤ _ := Nat.descFactorial_le_pow n (d + 1)
    have h3 : d * 2 ≤ n ^ d := by
      have h4 : d < 2 ^ d := Nat.lt_two_pow_self
      calc d * 2 ≤ 2 ^ d * 2 := by omega
        _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 2)
        _ = 4 ^ d := by rw [← mul_pow]; norm_num
        _ ≤ n ^ d := Nat.pow_le_pow_left (by omega) d
    have h2' : (n.choose (d + 1) : ℝ) * 2 ≤ (n : ℝ) ^ d * n := by
      rw [← pow_succ]
      exact_mod_cast h2
    have h3' : (d : ℝ) * 2 ≤ (n : ℝ) ^ d := by exact_mod_cast h3
    have h4 : (n.choose (d + 1) : ℝ) / n ≤ (n : ℝ) ^ d / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      exact h2'
    linarith
  have h2 := ncard_orderTypes_le_explicit (show 1 ≤ n by omega) hd
  have h3 : ((Set.range fun x : Fin n → Fin d → ℝ => orderType x).ncard : ℝ) ≤
      ((n : ℝ) * (n : ℝ) ^ d) ^ (n * d) := by
    refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact mul_le_mul (thirtyTwo_exp_le.trans (by exact_mod_cast hn)) h1 (by positivity) hn0.le
  rw [← pow_succ', ← pow_mul, show (d + 1) * (n * d) = d * (d + 1) * n by ring] at h3
  exact_mod_cast h3

/-- **The number of labelled polytopes** (J. E. Goodman and R. Pollack, *Upper bounds for
configurations and polytopes in `ℝ ^ d`*, 1986, for simplicial polytopes; N. Alon, *The number of
polytopes, configurations and real matroids*, 1986, for all polytopes): there are at most `n ^ (d (d
+ 1) n)` combinatorial types of `d`-dimensional polytopes with `n ≥ 87` labelled vertices. The
combinatorial type is the set of the faces, as sets of labels. -/
theorem ncard_labelledPolytopes_le {n d : ℕ} (hn : 87 ≤ n) (hd : 1 ≤ d) :
    {T : Set (Set (Fin n)) | ∃ x : Fin n → Fin d → ℝ, affineSpan ℝ (Set.range x) = ⊤ ∧
      (∀ j, {j} ∈ faceSets x) ∧ faceSets x = T}.ncard ≤ n ^ (d * (d + 1) * n) := by
  classical
  refine le_trans ?_ (ncard_orderTypes_le hn hd)
  have hfin : (Set.range fun x : Fin n → Fin d → ℝ => orderType x).Finite := Set.toFinite _
  let c : Set (Set (Fin n)) → (Fin (d + 1) → Fin n) → SignType := fun T =>
    if h : ∃ x : Fin n → Fin d → ℝ, affineSpan ℝ (Set.range x) = ⊤ ∧
      (∀ j, {j} ∈ faceSets x) ∧ faceSets x = T then orderType h.choose else 0
  refine Set.ncard_le_ncard_of_injOn c (fun T hT => ?_) (fun T hT T' hT' h => ?_) hfin
  · have h1 : ∃ x : Fin n → Fin d → ℝ, affineSpan ℝ (Set.range x) = ⊤ ∧
      (∀ j, {j} ∈ faceSets x) ∧ faceSets x = T := hT
    simp only [c]
    rw [dite_eq_left h1]
    exact ⟨_, rfl⟩
  · have h1 : ∃ x : Fin n → Fin d → ℝ, affineSpan ℝ (Set.range x) = ⊤ ∧
      (∀ j, {j} ∈ faceSets x) ∧ faceSets x = T := hT
    have h2 : ∃ x : Fin n → Fin d → ℝ, affineSpan ℝ (Set.range x) = ⊤ ∧
      (∀ j, {j} ∈ faceSets x) ∧ faceSets x = T' := hT'
    simp only [c] at h
    rw [dite_eq_left h1, dite_eq_left h2] at h
    rw [← h1.choose_spec.2.2, ← h2.choose_spec.2.2]
    exact faceSets_eq_of_orderType_eq h1.choose_spec.1 h2.choose_spec.1 h

end OrderType

/-! ### Realization by points and hyperplanes -/

section Realization

variable {n d : ℕ}

/-- The polynomials for the coordinates of `n` points in `ℝ ^ d`, lifted, and of the unit vectors.
-/
noncomputable def frameRows (n d : ℕ) :
    Fin n ⊕ Fin (d + 1) → Fin (d + 1) → MvPolynomial (Fin n × Fin d) ℝ
  | .inl j => Fin.cons 1 fun k => MvPolynomial.X (j, k)
  | .inr i => fun k => if k = i then 1 else 0

/-- The lifted points and the unit vectors. -/
noncomputable def frameVectors (z : Fin n × Fin d → ℝ) (j : Fin n ⊕ Fin (d + 1)) :
    Fin (d + 1) → ℝ :=
  fun k => MvPolynomial.eval z (frameRows n d j k)

theorem frameVectors_inl (z : Fin n × Fin d → ℝ) (j : Fin n) :
    frameVectors z (.inl j) = liftPoint fun k => z (j, k) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [frameVectors, frameRows, liftPoint]

theorem span_frameVectors (z : Fin n × Fin d → ℝ) :
    Submodule.span ℝ (Set.range (frameVectors z)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin (d + 1))).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.subset_span ⟨.inr i, ?_⟩
  funext k
  by_cases h : k = i <;> simp [frameVectors, frameRows, h]

/-- Configurations with the same chirotope have the same separations. -/
theorem isSeparation_of_chirotope_eq {z z' : Fin n × Fin d → ℝ}
    (h : chirotope (frameVectors z) = chirotope (frameVectors z')) {u : Fin n → Bool}
    (hu : IsSeparation (fun j k => z (j, k)) u) : IsSeparation (fun j k => z' (j, k)) u := by
  obtain ⟨a, b, hab⟩ := hu
  obtain ⟨g, hg⟩ := exists_linear_liftPoint a b
  obtain ⟨g', hg'⟩ := IsCovector.of_chirotope_eq (span_frameVectors z) h ⟨g, fun _ => rfl⟩
  obtain ⟨a', b', hab'⟩ := exists_affine_liftPoint g'
  refine ⟨a', b', fun j => ?_⟩
  have h1 : SignType.sign (g' (frameVectors z' (.inl j))) =
      SignType.sign (g (frameVectors z (.inl j))) := hg' (.inl j)
  rw [frameVectors_inl, frameVectors_inl, hab', hg] at h1
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rw [sign_pos ((hab j).1 hj)] at h1
    exact sign_eq_one_iff.1 h1
  · rw [sign_neg ((hab j).2 hj)] at h1
    exact sign_eq_neg_one_iff.1 h1

/-- The number of chirotopes of `n` points in `ℝ ^ d` together with the unit vectors. -/
theorem ncard_frameChirotopes_le (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (Set.range fun z : Fin n × Fin d → ℝ => chirotope (frameVectors z)).ncard ≤
      2 ^ ((n + d + 9) * (n * d)) := by
  have hrow1 : ∀ j k, (frameRows n d j k).totalDegree ≤ 1 := by
    rintro (j | i) k
    · refine Fin.cases ?_ (fun k => ?_) k <;> simp [frameRows]
    · by_cases h : k = i <;> simp [frameRows, h]
  have hrow0 : ∀ j, (frameRows n d j 0).totalDegree = 0 := by
    rintro (j | i)
    · simp [frameRows]
    · by_cases h : 0 = i <;> simp [frameRows, h]
  have key := ncard_chirotopes_le hd (frameRows n d) hrow1 hrow0
  have hn0 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hd0 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have h1 : 32 * Real.exp 1 * d * (((Fintype.card (Fin n ⊕ Fin (d + 1))).choose (d + 1) : ℕ) +
      (Fintype.card (Fin n × Fin d) : ℕ)) / (Fintype.card (Fin n × Fin d) : ℕ) ≤
        (2 : ℝ) ^ (n + d + 9) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul]
    have h2 : (((n + (d + 1)).choose (d + 1) : ℕ) : ℝ) ≤ 2 ^ (n + d + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (n + (d + 1)) (d + 1)
    have h3 : (d : ℝ) ≤ 2 ^ (n + d + 1) := by
      have : d ≤ 2 ^ (n + d + 1) := Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have h4 : 32 * Real.exp 1 * d * (((n + (d + 1)).choose (d + 1) : ℕ) + (n : ℝ) * d) / (n * d) =
        32 * Real.exp 1 * (((n + (d + 1)).choose (d + 1) : ℕ) / n + d) := by field_simp
    have h5 : (((n + (d + 1)).choose (d + 1) : ℕ) : ℝ) / n ≤ 2 ^ (n + d + 1) :=
      (div_le_self (Nat.cast_nonneg _) hn0).trans h2
    rw [h4]
    calc 32 * Real.exp 1 * (((n + (d + 1)).choose (d + 1) : ℕ) / n + d) ≤
          87 * (2 ^ (n + d + 1) + 2 ^ (n + d + 1)) :=
          mul_le_mul thirtyTwo_exp_le (add_le_add h5 h3) (by positivity) (by norm_num)
      _ ≤ 2 ^ 8 * 2 ^ (n + d + 1) := by
          have : (0 : ℝ) < 2 ^ (n + d + 1) := by positivity
          linarith
      _ = _ := by rw [← pow_add]; congr 1; omega
  have h2 := key.trans (pow_le_pow_left₀ (by positivity) h1 _)
  rw [← pow_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  exact_mod_cast h2

/-- The number of realizable matrices by order types and separations. -/
theorem card_realizableMatrices_le_separations (m : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (realizableMatrices m n d).card ≤ 2 ^ ((n + d + 9) * (n * d)) *
      (2 * ∑ i ∈ range (d + 1), (n - 1).choose i) ^ m := by
  classical
  set C := Set.range fun z : Fin n × Fin d → ℝ => chirotope (frameVectors z) with hC
  have hCfin : C.Finite := Set.toFinite _
  have hrep : ∀ c ∈ C, ∃ z : Fin n × Fin d → ℝ, chirotope (frameVectors z) = c := fun c hc => hc
  choose! z hz using hrep
  have hsub : realizableMatrices m n d ⊆ hCfin.toFinset.biUnion fun c =>
      Fintype.piFinset fun _ : Fin m => separations fun j k => z c (j, k) := by
    intro M hM
    obtain ⟨P, a, b, h⟩ := (mem_realizableMatrices.1 hM).strict
    have hmem : chirotope (frameVectors fun p : Fin n × Fin d => P p.1 p.2) ∈ C := ⟨_, rfl⟩
    refine mem_biUnion.2 ⟨_, hCfin.mem_toFinset.2 hmem, Fintype.mem_piFinset.2 fun i => ?_⟩
    exact mem_separations.2 (isSeparation_of_chirotope_eq (hz _ hmem).symm ⟨a i, b i, h i⟩)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have h1 : ∀ c ∈ hCfin.toFinset,
      (Fintype.piFinset fun _ : Fin m => separations fun j k => z c (j, k)).card ≤
        (2 * ∑ i ∈ range (d + 1), (n - 1).choose i) ^ m := fun c _ => by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (card_separations_le _ hn) m
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [← Set.ncard_eq_toFinset_card _ hCfin]
  exact ncard_frameChirotopes_le hn hd

/-- **The entropy inequality for the least dimension** (Theorem 1.1 (ii) of N. Alon, P. Frankl and
V. Rödl, *Geometrical realization of set systems and probabilistic communication complexity*, 1985):
if `d` is the least dimension in which all families of `m` subsets of an `n`-element set are
realizable by points and hyperplanes, and `d ≤ n / 2`, then `2 ^ (n m) ≤ 2 ^ (n ^ 3 + 5 n ^ 2 + H (d
/ n) n m + m)`. The entropy `H` has the unit `log 2` here. -/
theorem two_pow_le_entropy {m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hdn : 2 * realizationDim n m ≤ n) :
    (2 : ℝ) ^ (n * m) ≤ 2 ^ (n ^ 3 + 5 * n ^ 2 + m) *
      Real.exp (Real.binEntropy (realizationDim n m / n) * n * m) := by
  have hd := one_le_realizationDim (n := n) (m := m) hn hm
  set d := realizationDim n m with hdef
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 : (realizableMatrices m n d) = univ := eq_univ_iff_forall.2 fun M =>
    mem_realizableMatrices.2 (isHyperplaneRealizable_realizationDim M)
  have h2 := card_realizableMatrices_le_separations (n := n) (d := d) m (by omega) hd
  rw [h1, card_univ, show Fintype.card (Fin m → Fin n → Bool) = 2 ^ (n * m) by simp [← pow_mul],
    mul_pow, ← mul_assoc, ← pow_add] at h2
  have h3 : (n + d + 9) * (n * d) + m ≤ n ^ 3 + 5 * n ^ 2 + m := by
    have h4 : 4 * ((n + d + 9) * (n * d)) ≤ 4 * (n ^ 3 + 5 * n ^ 2) := by
      calc 4 * ((n + d + 9) * (n * d)) = (2 * n + 2 * d + 18) * n * (2 * d) := by ring
        _ ≤ (2 * n + n + 18) * n * n := by gcongr
        _ ≤ 4 * (n ^ 3 + 5 * n ^ 2) := by nlinarith [sq_nonneg n, Nat.zero_le (n ^ 3)]
    omega
  have h4 : (∑ i ∈ range (d + 1), ((n - 1).choose i : ℝ)) ≤
      Real.exp (n * Real.binEntropy (d / n)) := by
    refine (sum_le_sum fun i _ => Nat.cast_le.2 (Nat.choose_le_choose i (Nat.sub_le n 1))).trans
      (sum_choose_le_exp_binEntropy (div_pos (Nat.cast_pos.2 hd) hn0) ?_
        (by rw [div_mul_cancel₀ _ hn0.ne']))
    rw [div_le_iff₀ hn0]
    have : (2 : ℝ) * d ≤ n := by exact_mod_cast hdn
    linarith
  have h2' : (2 : ℝ) ^ (n * m) ≤ 2 ^ ((n + d + 9) * (n * d) + m) *
      (∑ i ∈ range (d + 1), ((n - 1).choose i : ℝ)) ^ m := by exact_mod_cast h2
  refine h2'.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) h3) ?_ (by positivity)
    (by positivity))
  refine (pow_le_pow_left₀ (by positivity) h4 m).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- **Large set systems need half the dimension** (Corollary 1.3 of N. Alon, P. Frankl and V. Rödl,
*Geometrical realization of set systems and probabilistic communication complexity*, 1985; the upper
bound is `TopComb.realizationDim_le_half_add`): for `ε > 0` there are `K` and `N` such that for `n ≥
N` and `m ≥ K n ^ 2` some family of `m` subsets of an `n`-element set is not realizable by points
and hyperplanes in dimension `(1 / 2 - ε) n` or less. -/
theorem half_sub_lt_realizationDim {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ) (N : ℕ), ∀ n ≥ N, ∀ m : ℕ, K * n ^ 2 ≤ m →
      (1 / 2 - ε) * n < realizationDim n m := by
  rcases le_or_gt (1 / 2) ε with hε2 | hε2
  · refine ⟨1, 2, fun n hn m hm => ?_⟩
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hm1 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    have h1 := one_le_realizationDim (n := n) (m := m) hn (Nat.cast_pos.1 hm1)
    have h2 : (1 : ℝ) ≤ realizationDim n m := Nat.one_le_cast.2 h1
    nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := Real.log 2 - Real.binEntropy (1 / 2 - ε) with hc
  have hc0 : 0 < c := sub_pos.2 (Real.binEntropy_lt_log_two.2 (by
    intro h
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.log 2 / c)
  refine ⟨12 * Real.log 2 / c + 1, max N 2, fun n hn m hm => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : 1 ≤ m := Nat.cast_pos.1 hm0
  by_contra hcon
  push Not at hcon
  set d := realizationDim n m with hdef
  have hdn : 2 * d ≤ n := by
    have : (2 : ℝ) * d ≤ n := by nlinarith
    exact_mod_cast this
  have h1 := two_pow_le_entropy hn2 hm1 hdn
  rw [← hdef] at h1
  have h2 : Real.binEntropy (d / n) ≤ Real.binEntropy (1 / 2 - ε) := by
    have hle : (d : ℝ) / n ≤ 1 / 2 - ε := (div_le_iff₀ hn0).2 hcon
    refine Real.binEntropy_strictMonoOn.monotoneOn ⟨by positivity, ?_⟩ ⟨by linarith, ?_⟩ hle
    · rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      linarith
    · rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      linarith
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_pow] at h3
  push_cast at h3
  have h4 : Real.binEntropy (d / n) * n * m ≤ (Real.log 2 - c) * n * m := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn0.le) hm0.le
    rw [hc]
    linarith
  -- `c n m ≤ (n ^ 3 + 5 n ^ 2 + m) log 2`
  have h5 : c * n * m ≤ ((n : ℝ) ^ 3 + 5 * n ^ 2 + m) * Real.log 2 := by linarith
  have h6 : 2 * Real.log 2 < n * c := by
    have : 2 * Real.log 2 / c < n := hN.trans_le (Nat.cast_le.2 ((le_max_left _ _).trans hn))
    rwa [div_lt_iff₀ hc0] at this
  have h7 : (12 * Real.log 2 + c) * n ^ 2 ≤ c * m := by
    have := mul_le_mul_of_nonneg_left hm hc0.le
    have h8 : c * ((12 * Real.log 2 / c + 1) * (n : ℝ) ^ 2) = (12 * Real.log 2 + c) * n ^ 2 := by
      field_simp
    rwa [h8] at this
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h8 : m * (2 * Real.log 2) < m * (n * c) := mul_lt_mul_of_pos_left h6 hm0
  have h9 : ((12 * Real.log 2 + c) * n ^ 2) * n ≤ c * m * n := mul_le_mul_of_nonneg_right h7 hn0.le
  have h10 : (n : ℝ) ^ 2 * 2 ≤ n ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
  have h11 := mul_le_mul_of_nonneg_right h10 hl2.le
  have h12 : 0 < c * (n : ℝ) ^ 3 := by positivity
  have h13 : 0 < Real.log 2 * (n : ℝ) ^ 3 := by positivity
  nlinarith

end Realization

end SignRank
