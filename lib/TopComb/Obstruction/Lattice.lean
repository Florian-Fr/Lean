module

public import TopComb.Obstruction.KuhnGen
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The Kuhn interpolation on `[0,1] × Δ_N^r`

Fix `m ≥ 1`. A point `(t, x₀, …, x_{r-1}) ∈ [0,1] × Δ_N^r` has the product coordinates
`pco m t x = (m t, u(x₀), …, u(x_{r-1})) ∈ ℝ^{1 + rN}`, where `u = PLApprox.uc m` are the
cumulative coordinates of `Δ_N` (coordinate `0` is time; `bidx k i` is coordinate `i` of block
`k`). The faces of `Δ_N` are cut out by equalities between consecutive cumulative coordinates and
with `0` and `m`. So the Kuhn triangulation of `ℝ^{1+rN}` restricts to a triangulation of every
product cell `[0,1] × σ₀ × ⋯ × σ_{r-1}`. It is invariant under permutations of the blocks.

The lattice `PLat r N m` consists of the integer vectors with time coordinate in `[0, m]` and each
block in `PLApprox.Lat N m`. The hat function of `c` is `Ψ m c t x = hat (pco m t x - c)`, and the
interpolation of values `Y c` is `Hint m Y t x = ∑_{c ∈ PLat} Ψ m c t x • Y c`. On the domain
(`t ∈ [0,1]`, `xₖ ∈ Δ_N`):
* `vtx_mem_PLat`, `sum_Ψ_smul`, `sum_Ψ`: partition of unity over the Kuhn vertices;
* locality of a lattice point `c` of positive weight (`exists_vtx_of_Ψ_pos`):
  `pt_blk_mem_face` (its blocks lie in the closed faces of the supports of the `xₖ`),
  `time_eq_zero`, `time_eq_m`, `abs_time_sub_lt`, `abs_sub_pt_blk_lt` (it is `2/m`-close);
* `exists_affine_Hint`: `Hint` is affine on every Kuhn simplex;
* `Hint_tupAct`: if the values are equivariant, `Y (lact π c) = L (Y c)` for a linear `L`, then
  `Hint m Y t (π • x) = L (Hint m Y t x)`.
-/

noncomputable section

open Finset

namespace TopComb

namespace Obstruction

variable {r N : ℕ}

/-! ### Product coordinates -/

/-- The index of coordinate `i` of block `k`. -/
def bidx (k : Fin r) (i : Fin N) : Fin (r * N + 1) := Fin.succ (finProdFinEquiv (k, i))

theorem bidx_ne_zero (k : Fin r) (i : Fin N) : bidx k i ≠ 0 := Fin.succ_ne_zero _

theorem bidx_injective {k k' : Fin r} {i i' : Fin N} (h : bidx k i = bidx k' i') :
    k = k' ∧ i = i' := by
  have := finProdFinEquiv.injective (Fin.succ_injective _ h)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem idx_cases (a : Fin (r * N + 1)) : a = 0 ∨ ∃ k i, a = bidx k i := by
  induction a using Fin.cases with
  | zero => exact Or.inl rfl
  | succ q =>
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective q
    exact Or.inr ⟨k, i, rfl⟩

/-- The product coordinates as a linear map of `(t, x)`. -/
def pcoL (m : ℕ) : ℝ × (Fin r → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (r * N + 1) → ℝ) where
  toFun p := Fin.cons ((m : ℝ) * p.1) fun q =>
    PLApprox.ucL m (p.2 (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2
  map_add' p p' := by
    funext a
    induction a using Fin.cases with
    | zero => simp [mul_add]
    | succ q => simp
  map_smul' c p := by
    funext a
    induction a using Fin.cases with
    | zero => simp; ring
    | succ q => simp

/-- The product coordinates `(m t, u(x₀), …, u(x_{r-1}))`. -/
def pco (m : ℕ) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) : Fin (r * N + 1) → ℝ := pcoL m (t, x)

@[simp] theorem pco_zero (m : ℕ) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    pco m t x 0 = m * t := rfl

@[simp] theorem pco_bidx (m : ℕ) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) (k : Fin r) (i : Fin N) :
    pco m t x (bidx k i) = PLApprox.uc m (x k) i := by
  simp only [pco, pcoL, bidx, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ,
    Equiv.symm_apply_apply, PLApprox.ucL_apply]

theorem continuous_pco (m : ℕ) :
    Continuous fun p : ℝ × (Fin r → Fin (N + 1) → ℝ) => pco m p.1 p.2 :=
  (pcoL m).continuous_of_finiteDimensional

/-! ### The lattice -/

/-- Block `k` of an integer vector. -/
def blk (c : Fin (r * N + 1) → ℤ) (k : Fin r) : Fin N → ℤ := fun i => c (bidx k i)

/-- The lattice points of `[0,1] × Δ_N^r`. -/
def PLat (r N m : ℕ) : Finset (Fin (r * N + 1) → ℤ) :=
  (Fintype.piFinset fun _ => Icc (0 : ℤ) m).filter fun c => ∀ k, Monotone (blk c k)

theorem mem_PLat {m : ℕ} {c : Fin (r * N + 1) → ℤ} :
    c ∈ PLat r N m ↔ (0 ≤ c 0 ∧ c 0 ≤ m) ∧ ∀ k, blk c k ∈ PLApprox.Lat N m := by
  simp only [PLat, mem_filter, Fintype.mem_piFinset, mem_Icc, PLApprox.mem_Lat]
  constructor
  · rintro ⟨h, hmono⟩
    exact ⟨h 0, fun k => ⟨hmono k, fun i => h _⟩⟩
  · rintro ⟨h0, hk⟩
    refine ⟨fun a => ?_, fun k => (hk k).1⟩
    rcases idx_cases a with rfl | ⟨k, i, rfl⟩
    · exact h0
    · exact (hk k).2 i

/-- The time of a lattice point. -/
def ltime (m : ℕ) (c : Fin (r * N + 1) → ℤ) : ℝ := (c 0 : ℝ) / m

/-! ### Hat functions and the interpolation -/

/-- The hat function of the lattice point `c`. -/
def Ψ (m : ℕ) (c : Fin (r * N + 1) → ℤ) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) : ℝ :=
  Kuhn.hat (pco m t x - fun a => (c a : ℝ))

/-- The PL interpolation of the values `Y` at the lattice points. -/
def Hint {M : Type*} [AddCommGroup M] [Module ℝ M] (m : ℕ) (Y : (Fin (r * N + 1) → ℤ) → M)
    (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) : M :=
  ∑ c ∈ PLat r N m, Ψ m c t x • Y c

theorem Ψ_nonneg (m : ℕ) (c : Fin (r * N + 1) → ℤ) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    0 ≤ Ψ m c t x := Kuhn.hat_nonneg _

theorem continuous_Ψ (m : ℕ) (c : Fin (r * N + 1) → ℤ) :
    Continuous fun p : ℝ × (Fin r → Fin (N + 1) → ℝ) => Ψ m c p.1 p.2 :=
  Kuhn.continuous_hat.comp ((continuous_pco m).sub continuous_const)

theorem continuous_Hint {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] (m : ℕ) (Y : (Fin (r * N + 1) → ℤ) → M) :
    Continuous fun p : ℝ × (Fin r → Fin (N + 1) → ℝ) => Hint m Y p.1 p.2 :=
  continuous_finsetSum _ fun c _ => (continuous_Ψ m c).smul continuous_const

/-! ### Partition of unity -/

/-- The domain `[0,1] × Δ_N^r`. -/
def InDom (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) : Prop :=
  (0 ≤ t ∧ t ≤ 1) ∧ ∀ k, x k ∈ Simplex N

theorem vtx_mem_PLat {m : ℕ} {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) {j : ℕ}
    (hj : 0 < Kuhn.wt (pco m t x) j) : Kuhn.vtx (pco m t x) j ∈ PLat r N m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine mem_PLat.2 ⟨⟨Kuhn.le_vtx hj ?_, Kuhn.vtx_le hj ?_⟩, fun k => PLApprox.mem_Lat.2 ⟨?_, ?_⟩⟩
  · simp only [Int.cast_zero, pco_zero]
    exact mul_nonneg hm hd.1.1
  · simp only [Int.cast_natCast, pco_zero]
    exact mul_le_of_le_one_right hm hd.1.2
  · intro i i' hii'
    exact Kuhn.vtx_mono hj (by simpa using PLApprox.uc_mono (m := m) (hd.2 k) hii')
  · intro i
    refine ⟨Kuhn.le_vtx hj ?_, Kuhn.vtx_le hj ?_⟩
    · simpa using PLApprox.uc_nonneg (m := m) (hd.2 k) i
    · simpa using PLApprox.uc_le (m := m) (hd.2 k) i

theorem sum_Ψ_smul {M : Type*} [AddCommGroup M] [Module ℝ M] {m : ℕ} {t : ℝ}
    {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) (F : (Fin (r * N + 1) → ℤ) → M) :
    ∑ c ∈ PLat r N m, Ψ m c t x • F c =
      ∑ j ∈ range (r * N + 1 + 1), Kuhn.wt (pco m t x) j • F (Kuhn.vtx (pco m t x) j) :=
  Kuhn.sum_hat_smul _ _ (fun _ hj => vtx_mem_PLat hd hj) F

theorem sum_Ψ {m : ℕ} {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) :
    ∑ c ∈ PLat r N m, Ψ m c t x = 1 := by
  have := sum_Ψ_smul (m := m) hd fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at this
  rw [this, Kuhn.sum_wt]

/-- The product coordinates are reproduced by the lattice points. -/
theorem sum_Ψ_smul_coord {m : ℕ} {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x)
    (a : Fin (r * N + 1)) :
    ∑ c ∈ PLat r N m, Ψ m c t x * (c a : ℝ) = pco m t x a := by
  have := sum_Ψ_smul (m := m) hd fun c => (c a : ℝ)
  simp only [smul_eq_mul] at this
  rw [this]
  have := congrFun (Kuhn.sum_wt_smul_vtx (pco m t x)) a
  simpa [Finset.sum_apply] using this

theorem sum_Ψ_smul_ltime {m : ℕ} (hm : 0 < m) {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ}
    (hd : InDom t x) : ∑ c ∈ PLat r N m, Ψ m c t x * ltime m c = t := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [ltime, mul_div_assoc', ← sum_div, sum_Ψ_smul_coord hd, pco_zero]
  field_simp

theorem sum_Ψ_smul_pt {m : ℕ} (hm : 0 < m) {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ}
    (hd : InDom t x) (k : Fin r) :
    ∑ c ∈ PLat r N m, Ψ m c t x • PLApprox.pt m (blk c k) = x k := by
  simp only [PLApprox.pt]
  rw [PLApprox.sum_smul_ptR _ _ (sum_Ψ hd) m]
  conv_rhs => rw [← PLApprox.ptR_uc hm (x k) (hd.2 k).2]
  congr 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blk]
  rw [sum_Ψ_smul_coord hd, pco_bidx]

/-! ### Locality -/

theorem exists_vtx_of_Ψ_pos {m : ℕ} {c : Fin (r * N + 1) → ℤ} {t : ℝ}
    {x : Fin r → Fin (N + 1) → ℝ} (h : 0 < Ψ m c t x) :
    ∃ j ≤ r * N + 1, c = Kuhn.vtx (pco m t x) j ∧ 0 < Kuhn.wt (pco m t x) j :=
  Kuhn.exists_vtx_of_hat_pos h

theorem mem_PLat_of_Ψ_pos {m : ℕ} {c : Fin (r * N + 1) → ℤ} {t : ℝ}
    {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) (h : 0 < Ψ m c t x) : c ∈ PLat r N m := by
  obtain ⟨j, -, rfl, hj⟩ := exists_vtx_of_Ψ_pos h
  exact vtx_mem_PLat hd hj

/-- The rounding rule of a vertex of positive weight, on the cumulative sums of block `k`. -/
theorem bb_blk_vtx {m : ℕ} {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) {j : ℕ}
    (hj : 0 < Kuhn.wt (pco m t x) j) (k : Fin r) {l : ℕ} (hl : l ≤ N + 1) :
    PLApprox.bb m (fun i => (blk (Kuhn.vtx (pco m t x) j) k i : ℝ)) l =
      PLApprox.rnd (Kuhn.tt (Kuhn.perm (pco m t x)) (Kuhn.fr (pco m t x)) (j + 1))
        (m * PLApprox.cs (x k) l) := by
  have hc0 := (Kuhn.tt_succ_bounds hj).1
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp [PLApprox.bb_zero, PLApprox.cs, PLApprox.rnd, not_lt.2 hc0]
  rcases Nat.lt_or_ge N l with hNl | hNl
  · rw [PLApprox.bb_of_lt _ _ hNl, show l = N + 1 by omega, PLApprox.cs_full, (hd.2 k).2,
      mul_one]
    simp [PLApprox.rnd, not_lt.2 hc0]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin N, l = (i : ℕ) + 1 := ⟨⟨l - 1, by omega⟩, by simp; omega⟩
    rw [PLApprox.bb_succ]
    simp only [blk]
    rw [Kuhn.vtx_eq_rnd hj, pco_bidx]
    rfl

/-- **Locality**: the blocks of a lattice point of positive weight lie in the closed faces of the
supports of the `xₖ`. -/
theorem pt_blk_mem_face {m : ℕ} (hm : 0 < m) {c : Fin (r * N + 1) → ℤ} {t : ℝ}
    {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) (h : 0 < Ψ m c t x) (k : Fin r) :
    PLApprox.pt m (blk c k) ∈ face (supp (x k)) := by
  obtain ⟨j, -, rfl, hj⟩ := exists_vtx_of_Ψ_pos h
  refine ⟨PLApprox.pt_mem_Simplex hm ((mem_PLat.1 (vtx_mem_PLat hd hj)).2 k), fun v hv => ?_⟩
  rw [mem_supp] at hv ⊢
  intro h0
  apply hv
  simp only [PLApprox.pt, PLApprox.ptR]
  rw [bb_blk_vtx hd hj k (by omega), bb_blk_vtx hd hj k (by omega), PLApprox.cs_succ,
    PLApprox.xs_fin, h0, add_zero, sub_self, zero_div]

theorem time_eq_zero {m : ℕ} {c : Fin (r * N + 1) → ℤ} {x : Fin r → Fin (N + 1) → ℝ}
    (h : 0 < Ψ m c 0 x) : c 0 = 0 := by
  obtain ⟨j, -, rfl, hj⟩ := exists_vtx_of_Ψ_pos h
  exact Kuhn.vtx_eq_int hj (by simp)

theorem time_eq_m {m : ℕ} {c : Fin (r * N + 1) → ℤ} {x : Fin r → Fin (N + 1) → ℝ}
    (h : 0 < Ψ m c 1 x) : c 0 = m := by
  obtain ⟨j, -, rfl, hj⟩ := exists_vtx_of_Ψ_pos h
  exact Kuhn.vtx_eq_int hj (by simp)

theorem abs_sub_rnd_lt {c : ℝ} (hc0 : 0 ≤ c) (s : ℝ) : |s - PLApprox.rnd c s| < 1 := by
  have h1 := Int.floor_add_fract s
  have hf0 := Int.fract_nonneg s
  have hf1 := Int.fract_lt_one s
  simp only [PLApprox.rnd]
  split_ifs with hc
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

/-- A lattice point of positive weight is `1/m`-close in time. -/
theorem abs_time_sub_lt {m : ℕ} (hm : 0 < m) {c : Fin (r * N + 1) → ℤ} {t : ℝ}
    {x : Fin r → Fin (N + 1) → ℝ} (h : 0 < Ψ m c t x) : |t - ltime m c| < 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨j, -, rfl, hj⟩ := exists_vtx_of_Ψ_pos h
  have := Kuhn.abs_sub_vtx_lt hj 0
  rw [pco_zero] at this
  rw [ltime, show t - (Kuhn.vtx (pco m t x) j 0 : ℝ) / m =
      ((m : ℝ) * t - Kuhn.vtx (pco m t x) j 0) / m by field_simp, abs_div, abs_of_pos hm',
    div_lt_div_iff_of_pos_right hm']
  exact this

/-- A lattice point of positive weight is `2/m`-close in every coordinate of every block. -/
theorem abs_sub_pt_blk_lt {m : ℕ} (hm : 0 < m) {c : Fin (r * N + 1) → ℤ} {t : ℝ}
    {x : Fin r → Fin (N + 1) → ℝ} (hd : InDom t x) (h : 0 < Ψ m c t x) (k : Fin r)
    (v : Fin (N + 1)) : |x k v - PLApprox.pt m (blk c k) v| < 2 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨j, -, rfl, hj⟩ := exists_vtx_of_Ψ_pos h
  have hc0 := (Kuhn.tt_succ_bounds hj).1
  have e : x k v - PLApprox.pt m (blk (Kuhn.vtx (pco m t x) j) k) v =
      ((m * PLApprox.cs (x k) (v + 1) - PLApprox.rnd (Kuhn.tt (Kuhn.perm (pco m t x))
        (Kuhn.fr (pco m t x)) (j + 1)) (m * PLApprox.cs (x k) (v + 1))) -
      (m * PLApprox.cs (x k) v - PLApprox.rnd (Kuhn.tt (Kuhn.perm (pco m t x))
        (Kuhn.fr (pco m t x)) (j + 1)) (m * PLApprox.cs (x k) v))) / m := by
    rw [← bb_blk_vtx hd hj k (by omega), ← bb_blk_vtx hd hj k (by omega), PLApprox.cs_succ,
      PLApprox.xs_fin, PLApprox.pt, PLApprox.ptR]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hm', div_lt_div_iff_of_pos_right hm']
  calc _ ≤ _ := abs_sub _ _
    _ < 1 + 1 := add_lt_add (abs_sub_rnd_lt hc0 _) (abs_sub_rnd_lt hc0 _)
    _ = 2 := by norm_num

/-! ### Affine on Kuhn simplices -/

/-- **`Hint` is affine on every Kuhn simplex.** -/
theorem exists_affine_Hint {M : Type*} [AddCommGroup M] [Module ℝ M] (m : ℕ)
    (Y : (Fin (r * N + 1) → ℤ) → M) (a : Fin (r * N + 1) → ℤ)
    (π : Equiv.Perm (Fin (r * N + 1))) :
    ∃ g : ℝ × (Fin r → Fin (N + 1) → ℝ) →ᵃ[ℝ] M, ∀ t x, pco m t x ∈ Kuhn.KSet a π →
      Hint m Y t x = g (t, x) := by
  obtain ⟨g, hg⟩ := Kuhn.exists_affine_sum_hat (PLat r N m) Y a π
  exact ⟨g.comp (pcoL m).toAffineMap, fun t x hx => hg _ hx⟩

/-! ### Lattice points as points of `[0,1] × Δ_N^r` -/

/-- The point `(c₀/m, pt (blk c 0), …, pt (blk c (r-1)))` of a lattice point. -/
def lpt (m : ℕ) (c : Fin (r * N + 1) → ℤ) : ℝ × (Fin r → Fin (N + 1) → ℝ) :=
  (ltime m c, fun k => PLApprox.pt m (blk c k))

theorem pco_lpt {m : ℕ} (hm : 0 < m) (c : Fin (r * N + 1) → ℤ) :
    pco m (lpt m c).1 (lpt m c).2 = fun a => (c a : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext a
  rcases idx_cases a with rfl | ⟨k, i, rfl⟩
  · simp only [pco_zero, lpt, ltime]
    field_simp
  · simp only [pco_bidx, lpt, PLApprox.uc_pt hm, blk]

theorem sum_Ψ_smul_lpt {m : ℕ} (hm : 0 < m) {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ}
    (hd : InDom t x) : ∑ c ∈ PLat r N m, Ψ m c t x • lpt m c = (t, x) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simpa [lpt] using sum_Ψ_smul_ltime hm hd
  · rw [Prod.snd_sum]
    funext k
    simpa [lpt, Finset.sum_apply] using sum_Ψ_smul_pt hm hd k

/-- **The Kuhn vertices of a point, as points of `[0,1] × Δ_N^r`, are affinely independent.** -/
theorem affineIndependent_lpt_vtx {m : ℕ} (hm : 0 < m) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    AffineIndependent ℝ fun j : Fin (r * N + 1 + 1) => lpt m (Kuhn.vtx (pco m t x) j) := by
  refine AffineIndependent.of_comp (pcoL m).toAffineMap ?_
  convert Kuhn.affineIndependent_vtx (pco m t x) using 1
  funext j
  exact pco_lpt hm _

theorem hat_intCast (d : Fin (r * N + 1) → ℤ) :
    Kuhn.hat (fun a => (d a : ℝ)) = if d = 0 then 1 else 0 := by
  split_ifs with hd
  · subst hd
    have : Kuhn.spread (fun _ : Fin (r * N + 1) => (0 : ℝ)) = 0 := by
      refine le_antisymm (Kuhn.spread_le fun o o' => ?_) ?_
      · cases o <;> cases o' <;> simp
      · simpa using Kuhn.le_spread (fun _ : Fin (r * N + 1) => (0 : ℝ)) none none
    simp [Kuhn.hat, this]
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    have h1 := Kuhn.le_spread (fun a => (d a : ℝ)) (some i) none
    have h2 := Kuhn.le_spread (fun a => (d a : ℝ)) none (some i)
    simp only [Kuhn.ext0_some, Kuhn.ext0_none, sub_zero, zero_sub] at h1 h2
    have h3 : (1 : ℝ) ≤ |(d i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    have : 1 ≤ Kuhn.spread (fun a => (d a : ℝ)) := by
      rcases abs_cases (d i : ℝ) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    exact max_eq_left (by linarith)

theorem Ψ_lpt {m : ℕ} (hm : 0 < m) (c c' : Fin (r * N + 1) → ℤ) :
    Ψ m c' (lpt m c).1 (lpt m c).2 = if c' = c then 1 else 0 := by
  have e : (pco m (lpt m c).1 (lpt m c).2 - fun a => (c' a : ℝ)) =
      fun a => ((c - c') a : ℝ) := by
    rw [pco_lpt hm]
    funext a
    simp
  rw [Ψ, e, hat_intCast]
  simp only [sub_eq_zero, eq_comm]

/-- **Vertex values**: `Hint` takes the value `Y c` at the lattice point `c`. -/
theorem Hint_lpt {M : Type*} [AddCommGroup M] [Module ℝ M] {m : ℕ} (hm : 0 < m)
    (Y : (Fin (r * N + 1) → ℤ) → M) {c : Fin (r * N + 1) → ℤ} (hc : c ∈ PLat r N m) :
    Hint m Y (lpt m c).1 (lpt m c).2 = Y c := by
  simp only [Hint, Ψ_lpt hm, ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq' (PLat r N m) c Y, ite_eq_left hc]

/-! ### Equivariance -/

/-- The permutation of the coordinates induced by a permutation `π` of the blocks. -/
def bperm (π : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r * N + 1)) :=
  ((finSuccEquiv (r * N)).trans (Equiv.optionCongr
    ((finProdFinEquiv.symm.trans (Equiv.prodCongr π (Equiv.refl (Fin N)))).trans
      finProdFinEquiv))).trans (finSuccEquiv (r * N)).symm

@[simp] theorem bperm_zero (π : Equiv.Perm (Fin r)) : bperm (N := N) π 0 = 0 := by
  simp only [bperm, Equiv.trans_apply, finSuccEquiv_zero, Equiv.optionCongr_apply, Option.map_none,
    finSuccEquiv_symm_none]

@[simp] theorem bperm_bidx (π : Equiv.Perm (Fin r)) (k : Fin r) (i : Fin N) :
    bperm π (bidx k i) = bidx (π k) i := by
  simp only [bperm, bidx, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
    Option.map_some, finSuccEquiv_symm_some, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]

theorem bperm_symm (π : Equiv.Perm (Fin r)) : (bperm (N := N) π).symm = bperm π.symm := by
  ext1 a
  rw [Equiv.symm_apply_eq]
  rcases idx_cases a with rfl | ⟨k, i, rfl⟩
  · simp
  · simp

/-- The action of `𝔖_r` on lattice points: `(π • c)` has blocks `blk c (π⁻¹ k)`. -/
def lact (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) : Fin (r * N + 1) → ℤ :=
  c ∘ bperm π.symm

@[simp] theorem lact_zero (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) :
    lact π c 0 = c 0 := by
  simp [lact]

@[simp] theorem blk_lact (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) (k : Fin r) :
    blk (lact π c) k = blk c (π.symm k) := by
  funext i
  simp [lact, blk]

theorem lact_lact_symm (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) :
    lact π (lact π.symm c) = c := by
  funext a
  simp only [lact, Function.comp_apply, Equiv.symm_symm]
  rw [← bperm_symm, Equiv.apply_symm_apply]

theorem lact_symm_lact (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) :
    lact π.symm (lact π c) = c := by
  simpa using lact_lact_symm π.symm c

theorem lact_mem_PLat {m : ℕ} (π : Equiv.Perm (Fin r)) {c : Fin (r * N + 1) → ℤ}
    (hc : c ∈ PLat r N m) : lact π c ∈ PLat r N m := by
  rw [mem_PLat] at hc ⊢
  exact ⟨by simpa using hc.1, fun k => by simpa using hc.2 (π.symm k)⟩

theorem ltime_lact (m : ℕ) (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) :
    ltime m (lact π c) = ltime m c := by
  simp [ltime]

theorem pco_tupAct (m : ℕ) (t : ℝ) (π : Equiv.Perm (Fin r)) (x : Fin r → Fin (N + 1) → ℝ) :
    pco m t (tupAct π x) = pco m t x ∘ bperm π.symm := by
  funext a
  rcases idx_cases a with rfl | ⟨k, i, rfl⟩
  · simp
  · simp [tupAct]

theorem Ψ_lact (m : ℕ) (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) (t : ℝ)
    (x : Fin r → Fin (N + 1) → ℝ) : Ψ m (lact π c) t (tupAct π x) = Ψ m c t x := by
  have e : (pco m t (tupAct π x) - fun a => (lact π c a : ℝ)) =
      (pco m t x - fun a => (c a : ℝ)) ∘ bperm π.symm := by
    rw [pco_tupAct]
    funext a
    simp [lact]
  rw [Ψ, Ψ, e, Kuhn.hat_comp]

/-- **Equivariance of the interpolation.** -/
theorem Hint_tupAct {M : Type*} [AddCommGroup M] [Module ℝ M] (m : ℕ)
    {Y : (Fin (r * N + 1) → ℤ) → M} (π : Equiv.Perm (Fin r)) (L : M →ₗ[ℝ] M)
    (hY : ∀ c, Y (lact π c) = L (Y c)) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    Hint m Y t (tupAct π x) = L (Hint m Y t x) := by
  rw [Hint, Hint, map_sum]
  refine (Finset.sum_nbij' (lact π.symm) (lact π) (fun c hc => lact_mem_PLat _ hc)
    (fun c hc => lact_mem_PLat _ hc) (fun c _ => lact_lact_symm π c)
    (fun c _ => lact_symm_lact π c) fun c _ => ?_)
  rw [map_smul, ← hY, lact_lact_symm, ← Ψ_lact m π (lact π.symm c), lact_lact_symm]

end Obstruction

end TopComb
