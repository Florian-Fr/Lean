module

public import AdmissiblePrescribable.PLApprox.Hat
public import AdmissiblePrescribable.PL.Intersection

@[expose] public section

/-!
# The edgewise subdivision of `Δ_N` and PL interpolation (PLApproxInput, step 2)

Fix `m ≥ 1`. The cumulative coordinates `u(x)ᵢ = m (x₀ + ⋯ + xᵢ)` (`i < N`) identify the
hyperplane `∑ x = 1` with `ℝ^N`; on `Δ_N` they are monotone with values in `[0, m]`. The lattice
points `Lat N m` are the monotone `b ∈ ℤ^N` with `0 ≤ bᵢ ≤ m`; `pt b ∈ Δ_N` is the point with
`u(pt b) = b`. The hat function of `b` is `ψ b x = hat (u x - b)` (`Kuhn.hat`), and the PL
interpolation of values `Y b ∈ ℝ^d` is `interp Y x = ∑_{b ∈ Lat} ψ b x • Y b`.

At `x ∈ Δ_N` let `a = ⌊u x⌋`, `t = u x - a` and let `π` sort `t` decreasingly
(`kfl`, `kfr`, `kperm`). The Kuhn vertices of `x` are `kv x j = a + pre π j` (`j ≤ N`) with
weights `μ π t j` (`Kuhn.μ`):
* `ψ_eq`: `ψ b x = μ j` if `b = kv x j`, and `0` otherwise;
* `kv_mem_Lat`: a vertex of positive weight is a lattice point;
* `sum_ψ_smul`: `∑_{b ∈ Lat} ψ b x • F b = ∑ⱼ μ j • F (kv x j)`; hence `∑ ψ b x = 1`
  (`sum_ψ`) and `∑ ψ b x • pt b = x` (`sum_ψ_smul_pt`);
* `abs_sub_pt_lt`: if `ψ b x > 0` then `|xᵥ - (pt b)ᵥ| < 2/m`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace PLApprox

variable {N : ℕ}

/-! ### Cumulative coordinates -/

/-- `x` as a sequence, zero beyond `N`. -/
def xs (x : Fin (N + 1) → ℝ) (k : ℕ) : ℝ := if h : k < N + 1 then x ⟨k, h⟩ else 0

/-- The cumulative sums `cs x k = x₀ + ⋯ + x_{k-1}`. -/
def cs (x : Fin (N + 1) → ℝ) (k : ℕ) : ℝ := ∑ l ∈ range k, xs x l

/-- The cumulative coordinates `u(x)ᵢ = m (x₀ + ⋯ + xᵢ)`. -/
def uc (m : ℕ) (x : Fin (N + 1) → ℝ) : Fin N → ℝ := fun i => m * cs x (i + 1)

/-- `bb b 0 = 0`, `bb b k = b_{k-1}` (`1 ≤ k ≤ N`), `bb b k = m` (`k > N`). -/
def bb (m : ℕ) (b : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if h : k < N then b ⟨k, h⟩ else m

/-- The point with cumulative coordinates `b`. -/
def ptR (m : ℕ) (b : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  fun v => (bb m b (v + 1) - bb m b v) / m

/-- The lattice points: monotone `b ∈ ℤ^N` with `0 ≤ bᵢ ≤ m`. -/
def Lat (N m : ℕ) : Finset (Fin N → ℤ) :=
  (Fintype.piFinset fun _ => Icc (0 : ℤ) m).filter Monotone

/-- The lattice point `b` as a point of `Δ_N`. -/
def pt (m : ℕ) (b : Fin N → ℤ) : Fin (N + 1) → ℝ := ptR m fun i => (b i : ℝ)

theorem mem_Lat {m : ℕ} {b : Fin N → ℤ} : b ∈ Lat N m ↔ Monotone b ∧ ∀ i, 0 ≤ b i ∧ b i ≤ m := by
  simp only [Lat, mem_filter, Fintype.mem_piFinset, mem_Icc]
  exact and_comm

theorem xs_fin (x : Fin (N + 1) → ℝ) (v : Fin (N + 1)) : xs x v = x v := by
  simp [xs, v.2]

theorem cs_succ (x : Fin (N + 1) → ℝ) (k : ℕ) : cs x (k + 1) = cs x k + xs x k :=
  sum_range_succ _ _

theorem cs_full (x : Fin (N + 1) → ℝ) : cs x (N + 1) = ∑ v, x v := by
  rw [cs, Finset.sum_range (fun l => xs x l)]
  exact sum_congr rfl fun v _ => xs_fin x v

theorem bb_zero (m : ℕ) (b : Fin N → ℝ) : bb m b 0 = 0 := rfl

theorem bb_succ (m : ℕ) (b : Fin N → ℝ) (i : Fin N) : bb m b ((i : ℕ) + 1) = b i := by
  simp [bb, i.2]

theorem bb_of_lt (m : ℕ) (b : Fin N → ℝ) {k : ℕ} (hk : N < k) : bb m b k = m := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [bb, show ¬ k < N by omega]

/-- Cumulative sums of `ptR b` telescope. -/
theorem cs_ptR {m : ℕ} (b : Fin N → ℝ) {k : ℕ} (hk : k ≤ N + 1) :
    cs (ptR m b) k = bb m b k / m := by
  have e : ∀ l ∈ range k, xs (ptR m b) l = (bb m b (l + 1) - bb m b l) / m := by
    intro l hl
    have : l < N + 1 := by simp at hl; omega
    simp [xs, this, ptR]
  rw [cs, sum_congr rfl e, ← sum_div, sum_range_sub (bb m b), bb_zero, sub_zero]

theorem uc_ptR {m : ℕ} (hm : 0 < m) (b : Fin N → ℝ) : uc m (ptR m b) = b := by
  funext i
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [uc, cs_ptR b (by omega), bb_succ]
  field_simp

theorem bb_uc {m : ℕ} (x : Fin (N + 1) → ℝ) (hx : ∑ v, x v = 1) {k : ℕ} (hk : k ≤ N + 1) :
    bb m (uc m x) k = m * cs x k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [bb_zero, cs]
  rcases Nat.lt_or_ge N k with hNk | hNk
  · rw [bb_of_lt _ _ hNk, show k = N + 1 by omega, cs_full, hx, mul_one]
  · obtain ⟨i, rfl⟩ : ∃ i : Fin N, k = (i : ℕ) + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
    rw [bb_succ]
    rfl

theorem ptR_uc {m : ℕ} (hm : 0 < m) (x : Fin (N + 1) → ℝ) (hx : ∑ v, x v = 1) :
    ptR m (uc m x) = x := by
  funext v
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [ptR, bb_uc x hx (by omega), bb_uc x hx (by omega), cs_succ, xs_fin]
  field_simp
  ring

theorem uc_injOn {m : ℕ} (hm : 0 < m) {x y : Fin (N + 1) → ℝ} (hx : ∑ v, x v = 1)
    (hy : ∑ v, y v = 1) (h : uc m x = uc m y) : x = y := by
  rw [← ptR_uc hm x hx, ← ptR_uc hm y hy, h]

/-! ### Lattice points are points of `Δ_N` -/

theorem bb_mono {m : ℕ} {b : Fin N → ℤ} (hb : b ∈ Lat N m) {k : ℕ} :
    bb m (fun i => (b i : ℝ)) k ≤ bb m (fun i => (b i : ℝ)) (k + 1) := by
  obtain ⟨hmono, hbd⟩ := mem_Lat.1 hb
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rcases Nat.lt_or_ge 0 N with hN | hN
    · rw [bb_zero, show (0 : ℕ) + 1 = ((⟨0, hN⟩ : Fin N) : ℕ) + 1 from rfl, bb_succ]
      exact_mod_cast (hbd _).1
    · rw [bb_zero, bb_of_lt _ _ (by omega)]
      positivity
  rcases Nat.lt_or_ge N k with hNk | hNk
  · rw [bb_of_lt _ _ hNk, bb_of_lt _ _ (by omega)]
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, k = (i : ℕ) + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
  rw [bb_succ]
  rcases Nat.lt_or_ge ((i : ℕ) + 1) N with hi | hi
  · rw [show (i : ℕ) + 1 + 1 = ((⟨(i : ℕ) + 1, hi⟩ : Fin N) : ℕ) + 1 from rfl, bb_succ]
    exact_mod_cast hmono (Fin.mk_le_mk.2 (Nat.le_succ _))
  · rw [bb_of_lt _ _ (by omega)]
    exact_mod_cast (hbd i).2

theorem pt_mem_Simplex {m : ℕ} (hm : 0 < m) {b : Fin N → ℤ} (hb : b ∈ Lat N m) :
    pt m b ∈ Simplex N := by
  refine ⟨fun v => div_nonneg (sub_nonneg.2 (bb_mono hb)) (by positivity), ?_⟩
  rw [← cs_full, pt, cs_ptR _ le_rfl, bb_of_lt _ _ (by omega)]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem uc_pt {m : ℕ} (hm : 0 < m) (b : Fin N → ℤ) : uc m (pt m b) = fun i => (b i : ℝ) :=
  uc_ptR hm _

theorem pt_injective {m : ℕ} (hm : 0 < m) : Function.Injective (pt (N := N) m) := by
  intro b b' h
  have := congrArg (uc m) h
  rw [uc_pt hm, uc_pt hm] at this
  funext i
  exact_mod_cast congrFun this i

/-! ### Cumulative coordinates on `Δ_N` -/

theorem cs_mono {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) {k l : ℕ} (hkl : k ≤ l) :
    cs x k ≤ cs x l := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono hkl) fun j _ _ => ?_
  unfold xs
  split_ifs
  · exact hx.1 _
  · exact le_rfl

theorem cs_nonneg {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (k : ℕ) : 0 ≤ cs x k :=
  (cs_mono hx (Nat.zero_le k)).trans_eq' (by simp [cs])

theorem cs_le_one {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) {k : ℕ} (hk : k ≤ N + 1) :
    cs x k ≤ 1 :=
  (cs_mono hx hk).trans_eq (by rw [cs_full, hx.2])

theorem uc_mono {m : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) : Monotone (uc m x) :=
  fun i j hij => mul_le_mul_of_nonneg_left (cs_mono hx (by simpa using hij)) (by positivity)

theorem uc_nonneg {m : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (i : Fin N) :
    0 ≤ uc m x i :=
  mul_nonneg (by positivity) (cs_nonneg hx _)

theorem uc_le {m : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (i : Fin N) : uc m x i ≤ m :=
  (mul_le_mul_of_nonneg_left (cs_le_one hx (by omega)) (by positivity)).trans_eq (mul_one _)

/-! ### The Kuhn data of a point -/

/-- `⌊u x⌋`. -/
def kfl (m : ℕ) (x : Fin (N + 1) → ℝ) : Fin N → ℤ := fun i => ⌊uc m x i⌋

/-- The fractional part `u x - ⌊u x⌋`. -/
def kfr (m : ℕ) (x : Fin (N + 1) → ℝ) : Fin N → ℝ := fun i => Int.fract (uc m x i)

/-- A permutation sorting the fractional parts decreasingly. -/
def kperm (m : ℕ) (x : Fin (N + 1) → ℝ) : Equiv.Perm (Fin N) := Tuple.sortDesc (kfr m x)

/-- The `j`-th Kuhn vertex `⌊u x⌋ + pre π j`. -/
def kv (m : ℕ) (x : Fin (N + 1) → ℝ) (j : ℕ) : Fin N → ℤ := kfl m x + Kuhn.pre (kperm m x) j

/-- The weight of the `j`-th Kuhn vertex. -/
def kμ (m : ℕ) (x : Fin (N + 1) → ℝ) (j : ℕ) : ℝ := Kuhn.μ (kperm m x) (kfr m x) j

theorem kfr_ordered (m : ℕ) (x : Fin (N + 1) → ℝ) : Kuhn.Ordered (kperm m x) (kfr m x) :=
  ⟨fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Tuple.antitone_sortDesc _⟩

theorem uc_eq_kfl_add_kfr (m : ℕ) (x : Fin (N + 1) → ℝ) :
    uc m x = (fun i => (kfl m x i : ℝ)) + kfr m x := by
  funext i
  simp [kfl, kfr, Int.floor_add_fract]

/-! ### Hat functions -/

/-- The hat function of the lattice point `b`. -/
def ψ (m : ℕ) (b : Fin N → ℤ) (x : Fin (N + 1) → ℝ) : ℝ :=
  Kuhn.hat (uc m x - fun i => (b i : ℝ))

theorem continuous_uc (m : ℕ) : Continuous (uc (N := N) m) := by
  refine continuous_pi fun i => continuous_const.mul ?_
  refine continuous_finsetSum _ fun l _ => ?_
  unfold xs
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_ψ (m : ℕ) (b : Fin N → ℤ) : Continuous (ψ m b) :=
  Kuhn.continuous_hat.comp ((continuous_uc m).sub continuous_const)

theorem ψ_nonneg (m : ℕ) (b : Fin N → ℤ) (x : Fin (N + 1) → ℝ) : 0 ≤ ψ m b x :=
  Kuhn.hat_nonneg _

/-- **The hat function on a Kuhn simplex**: if `u y - a` is ordered by `π`, then `ψ b y` is the
weight of the vertex `b` if `b = a + pre π j`, and `0` otherwise. -/
theorem ψ_eq_of_ordered (m : ℕ) {y : Fin (N + 1) → ℝ} {a : Fin N → ℤ} {π : Equiv.Perm (Fin N)}
    (h : Kuhn.Ordered π (uc m y - fun i => (a i : ℝ))) (b : Fin N → ℤ) :
    ψ m b y = ∑ j ∈ range (N + 1),
      if b = a + Kuhn.pre π j then Kuhn.μ π (uc m y - fun i => (a i : ℝ)) j else 0 := by
  have hsub : (uc m y - fun i => (b i : ℝ)) =
      (uc m y - fun i => (a i : ℝ)) - fun i => ((b - a) i : ℝ) := by
    funext i; simp only [Pi.sub_apply, Int.cast_sub]; ring
  by_cases hex : ∃ j ∈ range (N + 1), b = a + Kuhn.pre π j
  · obtain ⟨j, hj, rfl⟩ := hex
    have hjN : j ≤ N := by simp at hj; omega
    rw [sum_eq_single_of_mem j hj (fun j' hj' hne => ?_), ite_eq_left rfl, ψ, hsub,
      show a + Kuhn.pre π j - a = Kuhn.pre π j by abel, Kuhn.hat_sub_pre h hjN]
    rw [ite_eq_right]
    intro he
    exact hne (Kuhn.pre_injective (by simp at hj'; omega) hjN (add_left_cancel he).symm)
  · rw [sum_eq_zero fun j hj => ite_eq_right fun he => hex ⟨j, hj, he⟩, ψ, hsub]
    refine Kuhn.hat_sub_eq_zero h _ fun j hj he => hex ⟨j, by simp; omega, ?_⟩
    rw [← he]; abel

theorem ψ_eq (m : ℕ) (x : Fin (N + 1) → ℝ) (b : Fin N → ℤ) :
    ψ m b x = ∑ j ∈ range (N + 1), if b = kv m x j then kμ m x j else 0 := by
  have h : (uc m x - fun i => (kfl m x i : ℝ)) = kfr m x := by
    rw [uc_eq_kfl_add_kfr]; abel
  rw [ψ_eq_of_ordered m (a := kfl m x) (π := kperm m x) (by rw [h]; exact kfr_ordered m x) b, h]
  rfl

/-! ### Vertices of positive weight are lattice points -/

theorem kv_mem_Lat {m : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) {j : ℕ}
    (hμ : 0 < kμ m x j) : kv m x j ∈ Lat N m := by
  set π := kperm m x with hπ
  set t := kfr m x
  have ho := kfr_ordered m x
  have hpos : Kuhn.tt π t (j + 1) < Kuhn.tt π t j := by
    have : 0 < Kuhn.tt π t j - Kuhn.tt π t (j + 1) := hμ
    linarith
  -- included coordinates have fractional part `> tt (j+1)`, excluded ones `≤ tt (j+1)`
  have hin : ∀ i, Kuhn.pre π j i = 1 → Kuhn.tt π t (j + 1) < t i := by
    intro i hi
    simp only [Kuhn.pre] at hi
    split_ifs at hi with hl
    · rw [← Kuhn.tt_succ_symm (π := π) (t := t) i]
      exact hpos.trans_le (Kuhn.tt_antitone ho (by omega))
    · exact absurd hi (by norm_num)
  have hout : ∀ i, Kuhn.pre π j i = 0 → t i ≤ Kuhn.tt π t (j + 1) := by
    intro i hi
    simp only [Kuhn.pre] at hi
    split_ifs at hi with hl
    · exact absurd hi (by norm_num)
    · rw [← Kuhn.tt_succ_symm (π := π) (t := t) i]
      exact Kuhn.tt_antitone ho (by omega)
  have h01 : ∀ i, Kuhn.pre π j i = 0 ∨ Kuhn.pre π j i = 1 := fun i => by
    simp only [Kuhn.pre]; split_ifs <;> simp
  have hfl : ∀ i, (kfl m x i : ℝ) + t i = uc m x i := fun i => by
    simp [kfl, t, kfr, Int.floor_add_fract]
  refine mem_Lat.2 ⟨fun i i' hii' => ?_, fun i => ⟨?_, ?_⟩⟩
  · -- monotone
    have hu := uc_mono (m := m) hx hii'
    have hfl_mono : kfl m x i ≤ kfl m x i' := Int.floor_mono hu
    simp only [kv, Pi.add_apply, ← hπ]
    rcases hfl_mono.lt_or_eq with hlt | heq
    · rcases h01 i with h0 | h1 <;> rcases h01 i' with h0' | h1' <;> omega
    · rcases h01 i with h0 | h1
      · rcases h01 i' with h0' | h1' <;> omega
      · rcases h01 i' with h0' | h1'
        · exfalso
          have e1 := hin i h1
          have e2 := hout i' h0'
          have e3 := hfl i
          have e4 := hfl i'
          rw [heq] at e3
          linarith
        · omega
  · simp only [kv, Pi.add_apply, ← hπ]
    have := Int.floor_nonneg.2 (uc_nonneg (m := m) hx i)
    rcases h01 i with h | h <;> simp only [kfl] at this ⊢ <;> omega
  · simp only [kv, Pi.add_apply, ← hπ]
    have hle : kfl m x i ≤ m := Int.floor_le_iff.2 (by
      have := uc_le (m := m) hx i
      push_cast; linarith)
    rcases h01 i with h | h
    · omega
    · rcases hle.lt_or_eq with hlt | heq
      · omega
      · exfalso
        have e1 := hin i h
        have e3 := hfl i
        rw [heq] at e3
        have := uc_le (m := m) hx i
        have := Kuhn.tt_nonneg ho (j + 1)
        push_cast at e3
        linarith

/-! ### Partition of unity and reproduction -/

theorem kv_injective (m : ℕ) (x : Fin (N + 1) → ℝ) {j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N)
    (h : kv m x j = kv m x j') : j = j' :=
  Kuhn.pre_injective hj hj' (add_left_cancel h)

theorem sum_ψ_smul {M : Type*} [AddCommGroup M] [Module ℝ M] {m : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ Simplex N) (F : (Fin N → ℤ) → M) :
    ∑ b ∈ Lat N m, ψ m b x • F b = ∑ j ∈ range (N + 1), kμ m x j • F (kv m x j) := by
  simp only [ψ_eq, sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq' (Lat N m) (kv m x j) fun b => kμ m x j • F b]
  split_ifs with hmem
  · rfl
  · have : kμ m x j = 0 := by
      by_contra hne
      exact hmem (kv_mem_Lat hx ((Kuhn.μ_nonneg (kfr_ordered m x) j).lt_of_ne' hne))
    rw [this, zero_smul]

theorem sum_kμ (m : ℕ) (x : Fin (N + 1) → ℝ) : ∑ j ∈ range (N + 1), kμ m x j = 1 :=
  Kuhn.sum_μ

theorem sum_ψ {m : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    ∑ b ∈ Lat N m, ψ m b x = 1 := by
  have := sum_ψ_smul (m := m) hx (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at this
  rw [this, sum_kμ]

/-- `ptR` is affine: it commutes with affine combinations. -/
theorem sum_smul_ptR {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∑ j ∈ s, w j = 1) (m : ℕ)
    (b : ι → Fin N → ℝ) : ∑ j ∈ s, w j • ptR m (b j) = ptR m (∑ j ∈ s, w j • b j) := by
  have hbb : ∀ k, ∑ j ∈ s, w j * bb m (b j) k = bb m (∑ j ∈ s, w j • b j) k := by
    intro k
    cases k with
    | zero => simp [bb]
    | succ k =>
      simp only [bb]
      split_ifs
      · simp [Finset.sum_apply]
      · rw [← sum_mul, hw, one_mul]
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ptR]
  rw [← hbb, ← hbb, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun j _ => by ring

theorem sum_ψ_smul_pt {m : ℕ} (hm : 0 < m) {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    ∑ b ∈ Lat N m, ψ m b x • pt m b = x := by
  rw [sum_ψ_smul hx]
  simp only [pt]
  rw [sum_smul_ptR _ _ (sum_kμ m x)]
  conv_rhs => rw [← ptR_uc hm x hx.2]
  congr 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kv, Pi.add_apply, Int.cast_add]
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_kμ, one_mul]
  have := Kuhn.sum_μ_pre (π := kperm m x) (t := kfr m x) i
  simp only [kμ] at this ⊢
  rw [this, uc_eq_kfl_add_kfr]
  rfl

/-! ### Locality -/

theorem abs_sub_lt_of_ψ_pos {m : ℕ} {b : Fin N → ℤ} {x : Fin (N + 1) → ℝ} (h : 0 < ψ m b x)
    (i : Fin N) : |uc m x i - b i| < 1 := by
  have := Kuhn.abs_lt_one_of_hat_pos h i
  simpa using this

/-- If `ψ b x > 0`, then `x` and `pt b` are `2/m`-close in every coordinate. -/
theorem abs_sub_pt_lt {m : ℕ} (hm : 0 < m) {b : Fin N → ℤ} {x : Fin (N + 1) → ℝ}
    (hx : ∑ v, x v = 1) (h : 0 < ψ m b x) (v : Fin (N + 1)) : |x v - pt m b v| < 2 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk : ∀ k ≤ N + 1, |m * cs x k - bb m (fun i => (b i : ℝ)) k| < 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [cs, bb_zero]
    rcases Nat.lt_or_ge N k with hNk | hNk
    · rw [bb_of_lt _ _ hNk, show k = N + 1 by omega, cs_full, hx]; simp
    · obtain ⟨i, rfl⟩ : ∃ i : Fin N, k = (i : ℕ) + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
      rw [bb_succ]
      exact abs_sub_lt_of_ψ_pos h i
  have e : x v - pt m b v = ((m * cs x (v + 1) - bb m (fun i => (b i : ℝ)) (v + 1)) -
      (m * cs x v - bb m (fun i => (b i : ℝ)) v)) / m := by
    rw [cs_succ, xs_fin, pt, ptR]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hm', div_lt_div_iff_of_pos_right hm']
  have h1 := hk (v + 1) (by omega)
  have h2 := hk v (by omega)
  calc _ ≤ |m * cs x (v + 1) - bb m (fun i => (b i : ℝ)) (v + 1)| +
        |m * cs x v - bb m (fun i => (b i : ℝ)) v| := abs_sub _ _
    _ < 1 + 1 := add_lt_add h1 h2
    _ = 2 := by norm_num

end PLApprox

end AdmissiblePrescribable

end
