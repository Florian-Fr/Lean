module

public import AdmissiblePrescribable.Por.Defs
public import AdmissiblePrescribable.Por.Ramsey
public import AdmissiblePrescribable.Por.PLines
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Pór's stretching lemma (one stage)

`stage` is [Pór, Lemma 3.2]: a long sequence that is `q`-ordered in its first `k` coordinates
(`q ≥ 100`) and in general position for `k` and `k + 1` coordinates has a long subsequence that
becomes `q`-ordered in its first `k + 1` coordinates after a linear change of coordinates. The
`(k + 2)`-tuples are coloured by the signs of minors and by Pór's alternatives for ratios of
minors, and Ramsey's theorem (`ramsey_fin`) gives a homogeneous subsequence.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

/-! ## Prefix-injective linear maps -/

/-- `T` is injective on the first `p` coordinates: if `T v` vanishes below `p` then so does `v`. -/
def PrefInj (p : ℕ) (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) : Prop :=
  ∀ v : ℕ → ℝ, (∀ t < p, T v t = 0) → ∀ t < p, v t = 0

theorem PrefInj.comp {p : ℕ} {T₁ T₂ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)} (h₁ : PrefInj p T₁)
    (h₂ : PrefInj p T₂) : PrefInj p (T₂ ∘ₗ T₁) :=
  fun v hv => h₁ v (h₂ (T₁ v) hv)

theorem PrefInj.id (p : ℕ) : PrefInj p LinearMap.id := fun _ hv => hv

theorem injective_of_prefInj {p₀ : ℕ} {T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)}
    (h : ∀ p, p₀ ≤ p → PrefInj p T) : Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext t
  exact h (max p₀ (t + 1)) (le_max_left _ _) v (fun s _ => by simp [hv])
    t (lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _))

theorem GP.map {p N : ℕ} {u : Fin N → ℕ → ℝ} (h : GP p u) {T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)}
    (hT : PrefInj p T) : GP p (fun i => T (u i)) := by
  intro s hs hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply h s hs
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨w, hw0, ?_⟩
  have key : ∀ t < p, (∑ a, w a • u (s a)) t = 0 := by
    apply hT
    intro t ht
    have := congrFun hw ⟨t, ht⟩
    simpa [Matrix.vecMul, dotProduct, prefMat, map_sum, map_smul, Finset.sum_apply] using this
  funext t
  have := key t t.2
  simpa [Matrix.vecMul, dotProduct, prefMat, Finset.sum_apply] using this

theorem GP.comp {p N M : ℕ} {u : Fin N → ℕ → ℝ} (h : GP p u) {e : Fin M → Fin N}
    (he : Function.Injective e) : GP p (fun i => u (e i)) :=
  fun s hs => h (e ∘ s) (he.comp hs)

theorem OrdQ.comp {q : ℝ} {D N M : ℕ} {u : Fin N → ℕ → ℝ} (h : OrdQ q D u) (e : Fin M ↪o Fin N) :
    OrdQ q D (fun i => u (e i)) :=
  ⟨fun i => h.1 (e i), fun i j hij => h.2 (e i) (e j) (e.strictMono hij)⟩

/-! ## Inserting a coordinate -/

/-- Insert the coordinate `L v` at position `j`, shifting coordinates `j, …, k - 1` up by one;
coordinate `k` is consumed and coordinates above `k` are kept. -/
def insMap (k j : ℕ) (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  LinearMap.pi fun t => if t < j then LinearMap.proj t else if t = j then L
    else if t ≤ k then LinearMap.proj (t - 1) else LinearMap.proj t

theorem insMap_apply (k j : ℕ) (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) (v : ℕ → ℝ) (t : ℕ) :
    insMap k j L v t = if t < j then v t else if t = j then L v
      else if t ≤ k then v (t - 1) else v t := by
  simp only [insMap, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem insMap_of_lt {k j : ℕ} (hj : j ≤ k) (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) (v : ℕ → ℝ) {t : ℕ}
    (ht : k < t) : insMap k j L v t = v t := by
  rw [insMap_apply]
  split_ifs <;> first | rfl | omega

theorem prefInj_insMap {k j : ℕ} (hj : j ≤ k) {L : (ℕ → ℝ) →ₗ[ℝ] ℝ} {γ : ℝ} (hγ : γ ≠ 0)
    (hL : ∀ v : ℕ → ℝ, (∀ t < k, v t = 0) → L v = γ * v k) {p : ℕ} (hp : k + 1 ≤ p) :
    PrefInj p (insMap k j L) := by
  intro v hv
  have h1 : ∀ t < k, v t = 0 := by
    intro t ht
    by_cases htj : t < j
    · have := hv t (by omega)
      simpa [insMap_apply, htj] using this
    · have := hv (t + 1) (by omega)
      simpa [insMap_apply, show ¬ t + 1 < j by omega, show t + 1 ≠ j by omega,
        show t + 1 ≤ k by omega] using this
  have h2 : v k = 0 := by
    have := hv j (by omega)
    rw [insMap_apply] at this
    simp only [lt_irrefl, ite_false, ite_true, hL v h1] at this
    exact (mul_eq_zero.mp this).resolve_left hγ
  intro t ht
  rcases lt_trichotomy t k with h | h | h
  · exact h1 t h
  · exact h ▸ h2
  · have := hv t ht
    rwa [insMap_of_lt hj _ _ h] at this

/-! ## Determinants with one variable row -/

/-- `v ↦ det` of the matrix with rows `R` and the row `v` inserted at position `j`. -/
def detIns {k : ℕ} (j : Fin (k + 1)) (R : Fin k → Fin (k + 1) → ℝ) :
    (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (n := Fin (k + 1)) (R := ℝ)).toMultilinearMap.toLinearMap
    (Fin.insertNth j 0 R) j

theorem detIns_apply {k : ℕ} (j : Fin (k + 1)) (R : Fin k → Fin (k + 1) → ℝ)
    (v : Fin (k + 1) → ℝ) : detIns j R v = (Matrix.of (Fin.insertNth j v R)).det := by
  simp [detIns, MultilinearMap.toLinearMap_apply, Fin.update_insertNth, Matrix.det]
  rfl

theorem detIns_single_last {k : ℕ} (j : Fin (k + 1)) (R : Fin k → Fin (k + 1) → ℝ) :
    detIns j R (Pi.single (Fin.last k) 1) =
      (-1) ^ ((j : ℕ) + k) * (Matrix.of fun a b => R a (Fin.castSucc b)).det := by
  rw [detIns_apply, Matrix.det_succ_row _ j, Finset.sum_eq_single (Fin.last k)]
  · simp only [Matrix.of_apply, Fin.insertNth_apply_same, Pi.single_eq_same, mul_one,
      Fin.val_last]
    congr 2
    ext a b
    simp [Matrix.submatrix, Fin.insertNth_apply_succAbove]
  · intro b _ hb
    simp [hb]
  · simp

/-! ## Tuples with inserted entries -/

/-- `Fin.insertNth` for non-dependent tuples. -/
def ins {β : Type*} {n : ℕ} (p : Fin (n + 1)) (x : β) (z : Fin n → β) : Fin (n + 1) → β :=
  Fin.insertNth p x z

@[simp] theorem ins_apply_same {β : Type*} {n : ℕ} (p : Fin (n + 1)) (x : β) (z : Fin n → β) :
    ins p x z p = x := Fin.insertNth_apply_same _ _ _

@[simp] theorem ins_apply_succAbove {β : Type*} {n : ℕ} (p : Fin (n + 1)) (x : β)
    (z : Fin n → β) (r : Fin n) : ins p x z (p.succAbove r) = z r :=
  Fin.insertNth_apply_succAbove _ _ _ _


theorem succ_succAbove_eq {n : ℕ} (p r : Fin (n + 1)) (h : r ≠ p) :
    p.succ.succAbove r = p.castSucc.succAbove r := by
  have h' : (r : ℕ) ≠ p := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne h' with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega),
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega),
      Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]

theorem insertNth_two_succ {α : Type*} {n : ℕ} (p : Fin (n + 1)) (x y : α) (z : Fin n → α)
    (r : Fin (n + 1)) :
    ins p.castSucc x (ins p y z) (p.succ.succAbove r) =
      ins p x z r := by
  rcases Fin.eq_self_or_eq_succAbove p r with rfl | ⟨r', rfl⟩
  · rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    simp
  · rw [succ_succAbove_eq _ _ (Fin.succAbove_ne _ _)]
    simp

theorem insertNth_two_apply_succ {α : Type*} {n : ℕ} (p : Fin (n + 1)) (x y : α)
    (z : Fin n → α) : ins p.castSucc x (ins p y z) p.succ = y := by
  have : p.succ = p.castSucc.succAbove p := (Fin.succAbove_of_le_castSucc _ _ le_rfl).symm
  rw [this, ins_apply_succAbove, ins_apply_same]

theorem comp_insertNth {α β : Type*} {n : ℕ} (G : α → β) (p : Fin (n + 1)) (x : α)
    (z : Fin n → α) :
    (fun r => G (ins p x z r)) = ins p (G x) (fun r => G (z r)) := by
  funext r
  rcases Fin.eq_self_or_eq_succAbove p r with rfl | ⟨r', rfl⟩ <;> simp

/-- `x` fits into the strictly increasing tuple `z` at position `p`. -/
def InSlot {n : ℕ} (z : Fin n → ℕ) (p : Fin (n + 1)) (x : ℕ) : Prop :=
  (∀ r : Fin n, r.castSucc < p → z r < x) ∧ ∀ r : Fin n, p ≤ r.castSucc → x < z r

theorem strictMono_insertNth {n : ℕ} {z : Fin n → ℕ} (hz : StrictMono z) {p : Fin (n + 1)}
    {x : ℕ} (hx : InSlot z p x) : StrictMono (ins p x z) := by
  intro a b hab
  rcases Fin.eq_self_or_eq_succAbove p a with ha | ⟨a', ha⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove p b with hb | ⟨b', hb⟩ <;> subst ha hb
  · exact absurd hab (lt_irrefl _)
  · simp only [ins_apply_same, ins_apply_succAbove]
    exact hx.2 _ ((Fin.lt_succAbove_iff_le_castSucc _ _).mp hab)
  · simp only [ins_apply_same, ins_apply_succAbove]
    exact hx.1 _ ((Fin.succAbove_lt_iff_castSucc_lt _ _).mp hab)
  · simp only [ins_apply_succAbove]
    exact hz ((Fin.strictMono_succAbove p).lt_iff_lt.mp hab)

theorem inSlot_insertNth {n : ℕ} {z : Fin n → ℕ} {p : Fin (n + 1)} {x y : ℕ}
    (hx : InSlot z p x) (hxy : x < y) : InSlot (ins p y z) p.castSucc x := by
  constructor
  · intro r hr
    rcases Fin.eq_self_or_eq_succAbove p r with rfl | ⟨r', rfl⟩
    · exact absurd hr (lt_irrefl _)
    · rw [ins_apply_succAbove]
      apply hx.1
      rw [← Fin.succAbove_lt_iff_castSucc_lt]
      exact Fin.castSucc_lt_castSucc_iff.mp hr
  · intro r hr
    rcases Fin.eq_self_or_eq_succAbove p r with rfl | ⟨r', rfl⟩
    · simpa using hxy
    · rw [ins_apply_succAbove]
      apply hx.2
      rw [← Fin.lt_succAbove_iff_le_castSucc]
      exact lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.mp hr) (Fin.succAbove_ne _ _).symm

theorem insertNth_lt {n m : ℕ} {z : Fin n → ℕ} (hz : ∀ r, z r < m) {p : Fin (n + 1)} {x : ℕ}
    (hx : x < m) (r : Fin (n + 1)) : ins p x z r < m := by
  rcases Fin.eq_self_or_eq_succAbove p r with rfl | ⟨r', rfl⟩ <;> simp [hx, hz]

/-! ## The colouring -/

/-- Determinant of the first `k + 1` coordinates of `k + 1` vectors. -/
def prefixDet {k : ℕ} (W : Fin (k + 1) → ℕ → ℝ) : ℝ :=
  (Matrix.of fun r (t : Fin (k + 1)) => W r t).det

/-- Which of Pór's two "slow growth" alternatives holds for the ratio `ρ` at position `p`. -/
def colourVal (k : ℕ) (p : Fin (k + 1)) (ρ : ℝ) (x y : ℕ → ℝ) : Fin 3 :=
  if 1 ≤ (p : ℕ) ∧ ρ < 4 / 3 * (y ((p : ℕ) - 1) / x ((p : ℕ) - 1)) then 1
  else if (p : ℕ) < k ∧ 2 / 3 * (y p / x p) < ρ then 2 else 0

/-- The colour of `k + 2` vectors `W 0, …, W (k+1)`. -/
def colourOf (k : ℕ) (W : Fin (k + 2) → ℕ → ℝ) : Bool × (Fin (k + 1) → Fin 3) :=
  (decide (0 < prefixDet fun r => W r.succ), fun p =>
    colourVal k p (prefixDet (fun r => W (p.castSucc.succAbove r)) /
      prefixDet (fun r => W (p.succ.succAbove r))) (W p.castSucc) (W p.succ))

/-- `±1` according to a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> norm_num [sgn]

/-- The situation after Ramsey's theorem: `α 0, …, α (m-1)` is a sequence whose first `k`
coordinates are `q`-ordered, all `(k+1)`-determinants have sign `sgn σ`, all
`k`-determinants are nonzero and all `k+2`-tuples have colour `f`. -/
structure Homog (k m : ℕ) (q : ℝ) (α : ℕ → ℕ → ℝ) (σ : Bool) (f : Fin (k + 1) → Fin 3) :
    Prop where
  pos : ∀ i < m, ∀ t < k, 0 < α i t
  ord : ∀ i j, i < j → j < m → ∀ t, t + 1 < k →
    q * (α i (t + 1) * α j t) < α j (t + 1) * α i t
  sign : ∀ J : Fin (k + 1) → ℕ, StrictMono J → (∀ r, J r < m) →
    0 < sgn σ * prefixDet (fun r => α (J r))
  colour : ∀ I : Fin (k + 2) → ℕ, StrictMono I → (∀ r, I r < m) →
    (colourOf k (fun r => α (I r))).2 = f
  gpk : ∀ J : Fin k → ℕ, StrictMono J → (∀ r, J r < m) →
    (Matrix.of fun r (t : Fin k) => α (J r) t).det ≠ 0

/-- The determinant with the vector `α i` inserted at position `j` among `α (z ·)`. -/
def cval {k : ℕ} (α : ℕ → ℕ → ℝ) (j : Fin (k + 1)) (z : Fin k → ℕ) (i : ℕ) : ℝ :=
  prefixDet (fun r => α (ins j i z r))

section Homog

variable {k m : ℕ} {q : ℝ} {α : ℕ → ℕ → ℝ} {σ : Bool} {f : Fin (k + 1) → Fin 3}

theorem Homog.cval_pos (H : Homog k m q α σ f) {z : Fin k → ℕ} (hz : StrictMono z)
    (hzm : ∀ r, z r < m) {j : Fin (k + 1)} {x : ℕ} (hx : InSlot z j x) (hxm : x < m) :
    0 < sgn σ * cval α j z x :=
  H.sign _ (strictMono_insertNth hz hx) (insertNth_lt hzm hxm)

theorem Homog.colour_slot (H : Homog k m q α σ f) {z : Fin k → ℕ} (hz : StrictMono z)
    (hzm : ∀ r, z r < m) {j : Fin (k + 1)} {x y : ℕ} (hx : InSlot z j x) (hy : InSlot z j y)
    (hxy : x < y) (hym : y < m) :
    f j = colourVal k j (cval α j z y / cval α j z x) (α x) (α y) := by
  have hI := H.colour (ins j.castSucc x (ins j y z))
    (strictMono_insertNth (strictMono_insertNth hz hy) (inSlot_insertNth hx hxy))
    (insertNth_lt (insertNth_lt hzm hym) (hxy.trans hym))
  rw [← hI]
  simp only [colourOf, cval, ins_apply_succAbove, insertNth_two_succ,
    insertNth_two_apply_succ, ins_apply_same]

end Homog

/-! ## The new coordinate as a linear functional -/

/-- The first `k + 1` coordinates. -/
def res (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun t : Fin (k + 1) => (t : ℕ))

@[simp] theorem res_apply (k : ℕ) (v : ℕ → ℝ) (t : Fin (k + 1)) : res k v t = v t := rfl

/-- `v ↦ det` of the rows `α (z ·)` with `v` inserted at position `j`. -/
def Lfun {k : ℕ} (α : ℕ → ℕ → ℝ) (j : Fin (k + 1)) (z : Fin k → ℕ) :
    (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
  detIns j (fun r => res k (α (z r)))

theorem Lfun_res {k : ℕ} (α : ℕ → ℕ → ℝ) (j : Fin (k + 1)) (z : Fin k → ℕ) (i : ℕ) :
    Lfun α j z (res k (α i)) = cval α j z i := by
  rw [Lfun, detIns_apply, cval, prefixDet]
  congr 1
  ext r t
  rcases Fin.eq_self_or_eq_succAbove j r with rfl | ⟨r', rfl⟩
  · simp [ins]
  · simp [ins]

theorem Lfun_res_of_zero {k : ℕ} (α : ℕ → ℕ → ℝ) (j : Fin (k + 1)) (z : Fin k → ℕ)
    (v : ℕ → ℝ) (hv : ∀ t < k, v t = 0) :
    Lfun α j z (res k v) = Lfun α j z (Pi.single (Fin.last k) 1) * v k := by
  have : res k v = v k • (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℝ) := by
    funext t
    by_cases ht : t = Fin.last k
    · subst ht
      simp
    · have : (t : ℕ) < k := by
        have := Fin.val_lt_last ht
        simpa using this
      simp [ht, hv _ this]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem Homog.Lfun_single_ne_zero {k m : ℕ} {q : ℝ} {α : ℕ → ℕ → ℝ} {σ : Bool}
    {f : Fin (k + 1) → Fin 3} (H : Homog k m q α σ f) (j : Fin (k + 1)) {z : Fin k → ℕ}
    (hz : StrictMono z) (hzm : ∀ r, z r < m) :
    Lfun α j z (Pi.single (Fin.last k) 1) ≠ 0 := by
  rw [Lfun, detIns_single_last]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  convert H.gpk z hz hzm using 2
  ext a b
  simp

/-- The coefficient of coordinate `u` in a linear functional on `ℝ^{k+1}`. -/
def coef {k : ℕ} (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ) (u : ℕ) : ℝ :=
  if h : u < k + 1 then L (fun t => if (⟨u, h⟩ : Fin (k + 1)) = t then 1 else 0) else 0

theorem apply_res_eq_sum {k : ℕ} (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ) (v : ℕ → ℝ) :
    L (res k v) = ∑ u ∈ range (k + 1), coef L u * v u := by
  rw [LinearMap.pi_apply_eq_sum_univ, ← Fin.sum_univ_eq_sum_range (fun u => coef L u * v u)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : (t : ℕ) < k + 1 := t.isLt
  simp [coef, ht, mul_comm]

theorem coef_last {k : ℕ} (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ) :
    coef L k = L (Pi.single (Fin.last k) 1) := by
  simp only [coef, show k < k + 1 from Nat.lt_succ_self k, ↓reduceDIte]
  congr 1
  funext t
  simp [Pi.single_apply, eq_comm, Fin.ext_iff]

/-! ## OrdQ after inserting a coordinate -/

theorem ordQ_insMap {n k j : ℕ} {q : ℝ} (hj : j ≤ k) (u : Fin n → ℕ → ℝ)
    (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ i, ∀ t < k, 0 < u i t)
    (hord : ∀ i i' : Fin n, i < i' → ∀ t, t + 1 < k →
      q * (u i (t + 1) * u i' t) < u i' (t + 1) * u i t)
    (hL : ∀ i, 0 < L (u i))
    (hleft : 1 ≤ j → ∀ i i' : Fin n, i < i' →
      q * (L (u i) * u i' (j - 1)) < L (u i') * u i (j - 1))
    (hright : j < k → ∀ i i' : Fin n, i < i' → q * (u i j * L (u i')) < u i' j * L (u i)) :
    OrdQ q (k + 1) (fun i => insMap k j L (u i)) := by
  constructor
  · intro i t ht
    dsimp only
    rw [insMap_apply]
    split_ifs with h1 h2 h3
    · exact hpos i t (by omega)
    · exact hL i
    · exact hpos i _ (by omega)
    · omega
  · intro i i' hii' t ht
    dsimp only
    simp only [insMap_apply]
    rcases lt_trichotomy (t + 1) j with h | h | h
    · simp only [h, (show t < j by omega), ↓reduceIte]
      exact hord i i' hii' t (by omega)
    · simp only [(show t < j by omega), h, lt_irrefl, ↓reduceIte, ↓reduceIte]
      have := hleft (by omega) i i' hii'
      rwa [show j - 1 = t by omega] at this
    · rcases Nat.lt_or_ge j t with h' | h'
      · simp only [show ¬ t + 1 < j by omega, show t + 1 ≠ j by omega, show t + 1 ≤ k by omega,
          show ¬ t < j by omega, show t ≠ j by omega, show t ≤ k by omega, ↓reduceIte, ↓reduceIte]
        have := hord i i' hii' (t - 1) (by omega)
        rw [show t - 1 + 1 = t by omega] at this
        rwa [show t + 1 - 1 = t by omega]
      · have htj : t = j := by omega
        subst htj
        simp only [lt_irrefl, ↓reduceIte, ↓reduceIte, show ¬ t + 1 < t by omega,
          show t + 1 ≠ t by omega, show t + 1 ≤ k by omega, Nat.add_sub_cancel]
        exact hright (by omega) i i' hii'

/-! ## Chains of ratio bounds -/

theorem chain_pow {P : ℕ → ℝ} {hi : ℕ} {lo : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, lo ≤ x → x + 1 ≤ hi → c * P x ≤ P (x + 1)) :
    ∀ n x, lo ≤ x → x + n ≤ hi → c ^ n * P x ≤ P (x + n) := by
  intro n
  induction n with
  | zero => intro x _ _; simp
  | succ n ih =>
    intro x hx hxn
    calc c ^ (n + 1) * P x = c * (c ^ n * P x) := by ring
      _ ≤ c * P (x + n) := mul_le_mul_of_nonneg_left (ih x hx (by omega)) hc
      _ ≤ P (x + (n + 1)) := h (x + n) (by omega) (by omega)

theorem div_eq_sgn_div {s a b : ℝ} (hs : s ≠ 0) : b / a = (s * b) / (s * a) :=
  (mul_div_mul_left b a hs).symm

theorem cross_lt {q A B C D : ℝ} (hB : 0 < B) (hD : 0 < D) (h : q * (A / B) < C / D) :
    q * (A * D) < C * B := by
  rw [← mul_div_assoc, div_lt_div_iff₀ hB hD] at h
  linarith

/-! ## Case A: some position has slow growth on both sides -/

section CaseA

variable {k m : ℕ} {q : ℝ} {α : ℕ → ℕ → ℝ} {σ : Bool} {f : Fin (k + 1) → Fin 3}

/-- The positions `0, …, j - 1` and `m - k + j, …, m - 1`. -/
def zA (k m j : ℕ) : Fin k → ℕ := fun r => if (r : ℕ) < j then r else m - k + r

theorem zA_strictMono (j : ℕ) : StrictMono (zA k m j) := by
  intro a b hab
  have : (a : ℕ) < b := hab
  have hb : (b : ℕ) < k := b.isLt
  simp only [zA]
  split_ifs <;> omega

theorem zA_lt (hkm : k ≤ m) (j : ℕ) (r : Fin k) : zA k m j r < m := by
  have hr : (r : ℕ) < k := r.isLt
  simp only [zA]
  split_ifs <;> omega

theorem inSlot_zA {j : Fin (k + 1)} {x : ℕ} (hx1 : (j : ℕ) ≤ x) (hx2 : x + k < m + j) :
    InSlot (zA k m j) j x := by
  constructor
  · intro r hr
    have : (r : ℕ) < j := by simpa [Fin.lt_def] using hr
    simp only [zA, this, ↓reduceIte]
    omega
  · intro r hr
    have : (j : ℕ) ≤ r := by simpa [Fin.le_def] using hr
    simp only [zA, show ¬ (r : ℕ) < j by omega, ↓reduceIte]
    omega

theorem Homog.caseA (H : Homog k m q α σ f) {j : Fin (k + 1)} (hf : f j = 0) {K' n : ℕ}
    (hq : 1 ≤ q) (hK : q < (4 / 3 : ℝ) ^ K') (hm : k + K' * n + 1 ≤ m) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ s, s < n → w s < m) ∧
      ∃ T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), (∀ p, k + 1 ≤ p → PrefInj p T) ∧
        (∀ v t, k < t → T v t = v t) ∧ OrdQ q (k + 1) (fun s : Fin n => T (α (w s))) := by
  have hkm : k ≤ m := by omega
  set z := zA k m j with hzdef
  have hz := zA_strictMono (k := k) (m := m) (j : ℕ)
  have hzm := zA_lt hkm (j : ℕ)
  set C : ℕ → ℝ := fun i => sgn σ * cval α j z i with hC
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
  -- the middle region
  have hCpos : ∀ x, (j : ℕ) ≤ x → x + k < m + j → 0 < C x := fun x h1 h2 =>
    H.cval_pos hz hzm (inSlot_zA h1 h2) (by omega)
  have hcol : ∀ x, (j : ℕ) ≤ x → x + 1 + k < m + j →
      colourVal k j (C (x + 1) / C x) (α x) (α (x + 1)) = 0 := by
    intro x h1 h2
    rw [← hf, H.colour_slot hz hzm (inSlot_zA h1 (by omega)) (inSlot_zA (by omega) h2)
      (Nat.lt_succ_self x) (by omega),
      show C (x + 1) / C x = cval α j z (x + 1) / cval α j z x from
        (div_eq_sgn_div (sgn_ne_zero σ)).symm]
  -- the two chains
  have hQ : 1 ≤ (j : ℕ) → ∀ x, (j : ℕ) ≤ x → x + 1 ≤ m + j - k - 1 →
      4 / 3 * (C x / α x ((j : ℕ) - 1)) ≤ C (x + 1) / α (x + 1) ((j : ℕ) - 1) := by
    intro hj1 x h1 h2
    have h := hcol x h1 (by omega)
    have hc1 : ¬ C (x + 1) / C x < 4 / 3 * (α (x + 1) ((j : ℕ) - 1) / α x ((j : ℕ) - 1)) := by
      intro hlt
      simp [colourVal, hj1, hlt] at h
    have hCx := hCpos x h1 (by omega)
    have ha0 := H.pos x (by omega) ((j : ℕ) - 1) (by omega)
    have ha1 := H.pos (x + 1) (by omega) ((j : ℕ) - 1) (by omega)
    rw [not_lt, le_div_iff₀ hCx] at hc1
    rw [le_div_iff₀ ha1]
    calc 4 / 3 * (C x / α x (↑j - 1)) * α (x + 1) (↑j - 1)
        = 4 / 3 * (α (x + 1) (↑j - 1) / α x (↑j - 1)) * C x := by ring
      _ ≤ C (x + 1) := hc1
  have hR : (j : ℕ) < k → ∀ x, (j : ℕ) ≤ x → x + 1 ≤ m + j - k - 1 →
      4 / 3 * (α x j / C x) ≤ α (x + 1) j / C (x + 1) := by
    intro hjk' x h1 h2
    have h := hcol x h1 (by omega)
    have hc2 : ¬ 2 / 3 * (α (x + 1) j / α x j) < C (x + 1) / C x := by
      intro hlt
      by_cases hj1 : 1 ≤ (j : ℕ) ∧
          C (x + 1) / C x < 4 / 3 * (α (x + 1) ((j : ℕ) - 1) / α x ((j : ℕ) - 1))
      · simp [colourVal, hj1] at h
      · simp [colourVal, hj1, hjk', hlt] at h
    have hCx := hCpos x h1 (by omega)
    have hCx1 := hCpos (x + 1) (by omega) (by omega)
    have hb0 := H.pos x (by omega) _ hjk'
    have hb1 := H.pos (x + 1) (by omega) _ hjk'
    rw [not_lt, div_le_iff₀ hCx] at hc2
    rw [le_div_iff₀ hCx1]
    calc 4 / 3 * (α x j / C x) * C (x + 1)
        ≤ 4 / 3 * (α x j / C x) * (2 / 3 * (α (x + 1) j / α x j) * C x) := by
          gcongr
      _ = 8 / 9 * α (x + 1) j := by field_simp; ring
      _ ≤ α (x + 1) j := by linarith
  -- the output sequence
  set w : ℕ → ℕ := fun s => (j : ℕ) + K' * s with hw
  have hwm : ∀ s, s < n → (j : ℕ) ≤ w s ∧ w s + k < m + j := by
    intro s hs
    have := Nat.mul_le_mul_left K' hs.le
    constructor <;> simp only [hw] <;> omega
  have hstep : ∀ s d, s + d + 1 < n → w (s + d + 1) = w s + K' * (d + 1) := by
    intro s d _
    simp only [hw]
    ring
  have hpowK : ∀ d : ℕ, q < (4 / 3 : ℝ) ^ (K' * (d + 1)) := fun d =>
    hK.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)))
  have hwmono : StrictMono w := by
    intro a b hab
    simp only [hw]
    have : K' ≠ 0 := by
      rintro rfl
      simp only [pow_zero] at hK
      linarith
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hab (Nat.pos_of_ne_zero this)) _
  refine ⟨w, hwmono, fun s hs => by have := hwm s hs; omega, ?_⟩
  set L : (ℕ → ℝ) →ₗ[ℝ] ℝ := sgn σ • (Lfun α j z ∘ₗ res k) with hL
  have hLα : ∀ i, L (α i) = C i := fun i => by
    simp [hL, hC, Lfun_res]
  refine ⟨insMap k j L, fun p hp => prefInj_insMap hjk
    (mul_ne_zero (sgn_ne_zero σ) (H.Lfun_single_ne_zero j hz hzm)) ?_ hp,
    fun v t ht => insMap_of_lt hjk L v ht, ?_⟩
  · intro v hv
    simp only [hL, LinearMap.smul_apply, LinearMap.comp_apply, Lfun_res_of_zero α j z v hv,
      smul_eq_mul]
    ring
  -- the chains between output points
  have hpair : ∀ s s' : Fin n, s < s' → ∃ d, (s' : ℕ) = s + d + 1 := fun s s' h =>
    ⟨s' - s - 1, by have : (s : ℕ) < s' := h; omega⟩
  apply ordQ_insMap hjk
  · intro s t ht
    exact H.pos _ (by have := hwm s s.isLt; omega) t ht
  · intro s s' hss' t ht
    exact H.ord _ _ (hwmono hss') (by have := hwm s' s'.isLt; omega) t ht
  · intro s
    rw [hLα]
    exact hCpos _ (hwm s s.isLt).1 (hwm s s.isLt).2
  · intro hj1 s s' hss'
    obtain ⟨d, hd⟩ := hpair s s' hss'
    have hs := hwm s s.isLt
    have hs' := hwm s' s'.isLt
    rw [hLα, hLα]
    have hch := chain_pow (P := fun x => C x / α x ((j : ℕ) - 1)) (lo := j)
      (hi := m + j - k - 1) (by norm_num) (hQ hj1) (K' * (d + 1)) (w s) hs.1
      (by rw [hd, hstep _ _ (by omega)] at hs'; omega)
    rw [← hstep _ _ (by omega), ← hd] at hch
    have hP := div_pos (hCpos _ hs.1 hs.2) (H.pos (w s) (by omega) ((j : ℕ) - 1) (by omega))
    refine cross_lt (H.pos (w s) (by omega) ((j : ℕ) - 1) (by omega))
      (H.pos (w s') (by omega) ((j : ℕ) - 1) (by omega)) ?_
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hpowK d) hP) hch
  · intro hjk' s s' hss'
    obtain ⟨d, hd⟩ := hpair s s' hss'
    have hs := hwm s s.isLt
    have hs' := hwm s' s'.isLt
    rw [hLα, hLα]
    have hch := chain_pow (P := fun x => α x j / C x) (lo := j)
      (hi := m + j - k - 1) (by norm_num) (hR hjk') (K' * (d + 1)) (w s) hs.1
      (by rw [hd, hstep _ _ (by omega)] at hs'; omega)
    rw [← hstep _ _ (by omega), ← hd] at hch
    have hP := div_pos (H.pos (w s) (by omega) _ hjk') (hCpos _ hs.1 hs.2)
    refine cross_lt (hCpos _ hs.1 hs.2) (hCpos _ hs'.1 hs'.2) ?_
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hpowK d) hP) hch

end CaseA

/-! ## Case B: impossible -/

theorem caseB_absurd_pos {B ax ay az X Y Z ρ1 ρ2 ε : ℝ} (hε : ε ≤ 1 / 20)
    (hax : 0 < ax) (hay : 0 < ay) (haz : 0 < az) (hρ1 : 2 / 3 * (ay / ax) < ρ1) (hρ2 : 0 < ρ2)
    (hρ2' : ρ2 < 4 / 3 * (az / ay)) (hY : Y = ρ1 * X + Z / ρ2)
    (hX : |X - B * ax| ≤ ε * |B * ax|) (hYb : |Y - B * ay| ≤ ε * |B * ay|)
    (hZ : |Z - B * az| ≤ ε * |B * az|) (hB : 0 < B) : False := by
  have hBax : 0 < B * ax := mul_pos hB hax
  have hBay : 0 < B * ay := mul_pos hB hay
  have hBaz : 0 < B * az := mul_pos hB haz
  rw [abs_of_pos hBax] at hX
  rw [abs_of_pos hBay] at hYb
  rw [abs_of_pos hBaz] at hZ
  have hX' : (1 - ε) * (B * ax) ≤ X := by linarith [(abs_le.mp hX).1]
  have hYu : Y ≤ (1 + ε) * (B * ay) := by linarith [(abs_le.mp hYb).2]
  have hZ' : (1 - ε) * (B * az) ≤ Z := by linarith [(abs_le.mp hZ).1]
  have hρ1pos : 0 < ρ1 := lt_trans (by positivity) hρ1
  have hε1 : 0 < 1 - ε := by linarith
  have h1 : 2 / 3 * (1 - ε) * (B * ay) < ρ1 * X := by
    calc 2 / 3 * (1 - ε) * (B * ay) = (2 / 3 * (ay / ax)) * ((1 - ε) * (B * ax)) := by
          field_simp
      _ < ρ1 * ((1 - ε) * (B * ax)) := mul_lt_mul_of_pos_right hρ1 (mul_pos hε1 hBax)
      _ ≤ ρ1 * X := mul_le_mul_of_nonneg_left hX' hρ1pos.le
  have h2 : 3 / 4 * (1 - ε) * (B * ay) < Z / ρ2 := by
    rw [lt_div_iff₀ hρ2]
    calc 3 / 4 * (1 - ε) * (B * ay) * ρ2
        < 3 / 4 * (1 - ε) * (B * ay) * (4 / 3 * (az / ay)) :=
          mul_lt_mul_of_pos_left hρ2' (by positivity)
      _ = (1 - ε) * (B * az) := by field_simp
      _ ≤ Z := hZ'
  have h3 : 0 < (17 / 12 * (1 - ε) - (1 + ε)) * (B * ay) := mul_pos (by linarith) hBay
  linarith

theorem caseB_absurd {B ax ay az X Y Z ρ1 ρ2 ε : ℝ} (hε : ε ≤ 1 / 20)
    (hax : 0 < ax) (hay : 0 < ay) (haz : 0 < az) (hρ1 : 2 / 3 * (ay / ax) < ρ1) (hρ2 : 0 < ρ2)
    (hρ2' : ρ2 < 4 / 3 * (az / ay)) (hY : Y = ρ1 * X + Z / ρ2)
    (hX : |X - B * ax| ≤ ε * |B * ax|) (hYb : |Y - B * ay| ≤ ε * |B * ay|)
    (hZ : |Z - B * az| ≤ ε * |B * az|) (hB : B ≠ 0) : False := by
  rcases hB.lt_or_gt with hB | hB
  · refine caseB_absurd_pos (B := -B) (X := -X) (Y := -Y) (Z := -Z) hε hax hay haz hρ1 hρ2
      hρ2' (by rw [hY]; ring) ?_ ?_ ?_ (by linarith)
    · rw [show -X - -B * ax = -(X - B * ax) by ring, abs_neg, neg_mul, abs_neg]; exact hX
    · rw [show -Y - -B * ay = -(Y - B * ay) by ring, abs_neg, neg_mul, abs_neg]; exact hYb
    · rw [show -Z - -B * az = -(Z - B * az) by ring, abs_neg, neg_mul, abs_neg]; exact hZ
  · exact caseB_absurd_pos hε hax hay haz hρ1 hρ2 hρ2' hY hX hYb hZ hB

theorem cval_eq_zero {k : ℕ} (α : ℕ → ℕ → ℝ) (j : Fin (k + 1)) (z : Fin k → ℕ) (r : Fin k)
    {i : ℕ} (h : z r = i) : cval α j z i = 0 := by
  rw [cval, prefixDet]
  refine Matrix.det_zero_of_row_eq (Fin.succAbove_ne j r).symm ?_
  funext t
  simp [ins, h]

section CaseB

variable {k m : ℕ} {q : ℝ} {α : ℕ → ℕ → ℝ} {σ : Bool} {f : Fin (k + 1) → Fin 3}

/-- The positions `3, 6, …, 3j` and `m - 1 - 3(k - j), …, m - 4`. -/
def zB (k m j : ℕ) : Fin k → ℕ := fun r => if (r : ℕ) < j then 3 * (r + 1) else m - 1 - 3 * (k - r)

theorem zB_strictMono (hm : 6 * k + 10 ≤ m) (j : ℕ) : StrictMono (zB k m j) := by
  intro a b hab
  have : (a : ℕ) < b := hab
  have hb : (b : ℕ) < k := b.isLt
  simp only [zB]
  split_ifs <;> omega

theorem zB_lt (hm : 6 * k + 10 ≤ m) (j : ℕ) (r : Fin k) : zB k m j r < m := by
  have hr : (r : ℕ) < k := r.isLt
  simp only [zB]
  split_ifs <;> omega

theorem inSlot_zB (hm : 6 * k + 10 ≤ m) {j : ℕ} (hj : j < k + 1) {x : ℕ} (hx1 : 3 * j < x)
    (hx2 : x + 1 + 3 * (k - j) < m) : InSlot (zB k m j) ⟨j, hj⟩ x := by
  constructor
  · intro r hr
    have : (r : ℕ) < j := by simpa [Fin.lt_def] using hr
    simp only [zB, this, ↓reduceIte]
    omega
  · intro r hr
    have : j ≤ (r : ℕ) := by simpa [Fin.le_def] using hr
    have hr' : (r : ℕ) < k := r.isLt
    simp only [zB, show ¬ (r : ℕ) < j by omega, ↓reduceIte]
    omega

theorem Homog.caseB (H : Homog k m q α σ f) (hq : 100 ≤ q) (hm : 6 * k + 20 ≤ m) {j : ℕ}
    (hj : j + 1 < k + 1) (h2 : f ⟨j, by omega⟩ = 2) (h1 : f ⟨j + 1, hj⟩ = 1) : False := by
  set J0 : Fin (k + 1) := ⟨j, by omega⟩ with hJ0
  set J1 : Fin (k + 1) := ⟨j + 1, hj⟩ with hJ1
  have hm' : 6 * k + 10 ≤ m := by omega
  set z0 := zB k m j with hz0
  set z1 := zB k m (j + 1) with hz1
  have hz0m : StrictMono z0 := zB_strictMono hm' j
  have hz1m : StrictMono z1 := zB_strictMono hm' (j + 1)
  have hz0l := zB_lt hm' j
  have hz1l := zB_lt hm' (j + 1)
  set x := 3 * (j + 1) with hx
  set y := 3 * (j + 1) + 3 with hy
  set zz := m - 1 - 3 * (k - j) with hzz
  have sx0 : InSlot z0 J0 x := inSlot_zB hm' _ (by omega) (by omega)
  have sy0 : InSlot z0 J0 y := inSlot_zB hm' _ (by omega) (by omega)
  have sy1 : InSlot z1 J1 y := inSlot_zB hm' _ (by omega) (by omega)
  have sz1 : InSlot z1 J1 zz := inSlot_zB hm' _ (by omega) (by omega)
  -- colours
  have hc0 := H.colour_slot hz0m hz0l sx0 sy0 (by omega) (by omega)
  have hc1 := H.colour_slot hz1m hz1l sy1 sz1 (by omega) (by omega)
  rw [h2] at hc0
  rw [h1] at hc1
  have hρ1 : 2 / 3 * (α y j / α x j) < cval α J0 z0 y / cval α J0 z0 x := by
    unfold colourVal at hc0
    split_ifs at hc0 with hA hB
    · exact absurd hc0 (by decide)
    · exact hB.2
    · exact absurd hc0 (by decide)
  have hρ2 : cval α J1 z1 zz / cval α J1 z1 y < 4 / 3 * (α zz j / α y j) := by
    unfold colourVal at hc1
    split_ifs at hc1 with hA hB
    · have hA2 := hA.2
      rwa [show (J1 : ℕ) - 1 = j from rfl] at hA2
    · exact absurd hc1 (by decide)
    · exact absurd hc1 (by decide)
  -- signs
  have px0 := H.cval_pos hz0m hz0l sx0 (by omega)
  have py0 := H.cval_pos hz0m hz0l sy0 (by omega)
  have py1 := H.cval_pos hz1m hz1l sy1 (by omega)
  have pz1 := H.cval_pos hz1m hz1l sz1 (by omega)
  have hs := sgn_ne_zero σ
  have nx0 : cval α J0 z0 x ≠ 0 := fun h => by simp [h] at px0
  have ny1 : cval α J1 z1 y ≠ 0 := fun h => by simp [h] at py1
  have nz1 : cval α J1 z1 zz ≠ 0 := fun h => by simp [h] at pz1
  have hρ2pos : 0 < cval α J1 z1 zz / cval α J1 z1 y := by
    rw [div_eq_sgn_div hs]
    exact div_pos pz1 py1
  -- zeros
  have zx1 : cval α J1 z1 x = 0 :=
    cval_eq_zero α J1 z1 ⟨j, by omega⟩ (by simp [hz1, zB, hx])
  have zz0 : cval α J0 z0 zz = 0 :=
    cval_eq_zero α J0 z0 ⟨j, by omega⟩ (by simp [hz0, zB, hzz])
  -- the combination without coordinate `k`
  set L0 := Lfun α J0 z0 with hL0
  set L1 := Lfun α J1 z1 with hL1
  have hγ1 : L1 (Pi.single (Fin.last k) 1) ≠ 0 := H.Lfun_single_ne_zero J1 hz1m hz1l
  set lam := -(L0 (Pi.single (Fin.last k) 1)) / L1 (Pi.single (Fin.last k) 1) with hlam
  set β : ℕ → ℝ := fun u => coef L0 u + lam * coef L1 u with hβ
  have hΔ : ∀ i, ∑ u ∈ range k, β u * α i u = cval α J0 z0 i + lam * cval α J1 z1 i := by
    intro i
    rw [← Lfun_res, ← Lfun_res, ← hL0, ← hL1, apply_res_eq_sum, apply_res_eq_sum,
      sum_range_succ, sum_range_succ, coef_last, coef_last]
    have hc : L0 (Pi.single (Fin.last k) 1) + lam * L1 (Pi.single (Fin.last k) 1) = 0 := by
      rw [hlam]
      field_simp
      ring
    simp only [hβ, add_mul, sum_add_distrib, mul_assoc]
    rw [← mul_sum]
    linear_combination (-(α i k)) * hc
  -- the zeros of the combination
  set ζ : ℕ → ℕ := fun s => if s ≤ j then 3 * s else m - 1 - 3 * (k - s) with hζ
  have hζK : ζ k = m - 1 := by simp [hζ, show ¬ k ≤ j by omega]
  have hpos : ∀ i ≤ ζ k, ∀ t < k, 0 < α i t := fun i hi t ht =>
    H.pos i (by rw [hζK] at hi; omega) t ht
  have hord : ∀ i i', i < i' → i' ≤ ζ k → ∀ t, t + 1 < k →
      q * (α i (t + 1) * α i' t) < α i' (t + 1) * α i t := fun i i' h h' =>
    H.ord i i' h (by rw [hζK] at h'; omega)
  have hβne : ∃ t < k, β t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := hΔ x
    rw [Finset.sum_eq_zero (fun u hu => by rw [hcon u (Finset.mem_range.mp hu), zero_mul]),
      zx1, mul_zero, add_zero] at h0
    exact nx0 h0.symm
  have hgap : ∀ s < k, ζ s + 3 ≤ ζ (s + 1) := by
    intro s hs
    simp only [hζ]
    split_ifs <;> omega
  have hzero : ∀ s, 1 ≤ s → s < k → ∑ u ∈ range k, β u * α (ζ s) u = 0 := by
    intro s hs1 hs2
    rw [hΔ]
    by_cases hsj : s ≤ j
    · have hζs : ζ s = 3 * s := by simp [hζ, hsj]
      rw [hζs, cval_eq_zero α J0 z0 ⟨s - 1, by omega⟩
          (by simp only [hz0, zB, show s - 1 < j by omega, ↓reduceIte]; omega),
        cval_eq_zero α J1 z1 ⟨s - 1, by omega⟩
          (by simp only [hz1, zB, show s - 1 < j + 1 by omega, ↓reduceIte]; omega)]
      ring
    · have hζs : ζ s = m - 1 - 3 * (k - s) := by simp [hζ, hsj]
      rw [hζs, cval_eq_zero α J0 z0 ⟨s, hs2⟩
          (by simp only [hz0, zB, show ¬ s < j by omega, ↓reduceIte]),
        cval_eq_zero α J1 z1 ⟨s, hs2⟩
          (by simp only [hz1, zB, show ¬ s < j + 1 by omega, ↓reduceIte])]
      ring
  have hζj : ζ j = 3 * j := by simp [hζ]
  have hζj1 : ζ (j + 1) = m - 1 - 3 * (k - (j + 1)) := by simp [hζ]
  have hq3 : (3 : ℝ) < q := by linarith
  have Px := plines hq3 hpos hord hβne hgap hzero (t := j) (i := x) (by omega)
    (by rw [hζj]; omega) (by rw [hζj1]; omega)
  have Py := plines hq3 hpos hord hβne hgap hzero (t := j) (i := y) (by omega)
    (by rw [hζj]; omega) (by rw [hζj1]; omega)
  have Pz := plines hq3 hpos hord hβne hgap hzero (t := j) (i := zz) (by omega)
    (by rw [hζj]; omega) (by rw [hζj1]; omega)
  rw [hΔ] at Px Py Pz
  rw [zx1, mul_zero, add_zero] at Px
  rw [zz0, zero_add] at Pz
  have hε : 2 / (q - 1) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine caseB_absurd hε (H.pos x (by omega) j (by omega)) (H.pos y (by omega) j (by omega))
    (H.pos zz (by omega) j (by omega)) hρ1 hρ2pos hρ2 ?_ Px.2 Py.2 Pz.2 Px.1
  field_simp

end CaseB

/-! ## One stage of stretching -/

theorem fin3_eq_two {v : Fin 3} (h0 : v ≠ 0) (h1 : v ≠ 1) : v = 2 := by
  fin_cases v <;> simp_all

theorem fin3_eq_one {v : Fin 3} (h0 : v ≠ 0) (h2 : v ≠ 2) : v = 1 := by
  fin_cases v <;> simp_all

theorem colourVal_zero_ne_one (k : ℕ) (ρ : ℝ) (x y : ℕ → ℝ) : colourVal k 0 ρ x y ≠ 1 := by
  unfold colourVal
  split_ifs with h1 h2 <;> simp_all

theorem colourVal_last_ne_two (k : ℕ) (ρ : ℝ) (x y : ℕ → ℝ) :
    colourVal k (Fin.last k) ρ x y ≠ 2 := by
  unfold colourVal
  split_ifs with h1 h2 <;> simp_all

/-- **Pór's stretching lemma, one stage** ([Pór, Lemma 3.2]): a long sequence whose first `k`
coordinates are `q`-ordered and which is in general position for `k` and `k + 1` coordinates has
a subsequence of length `n` that becomes `q`-ordered in its first `k + 1` coordinates after an
invertible linear change of the first `k + 1` coordinates. -/
theorem stage {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : 100 ≤ q) (n : ℕ) :
    ∃ N, ∀ a : Fin N → ℕ → ℝ, OrdQ q k a → GP k a → GP (k + 1) a →
      ∃ e : Fin n ↪o Fin N, ∃ T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), (∀ p, k + 1 ≤ p → PrefInj p T) ∧
        (∀ v t, k < t → T v t = v t) ∧ OrdQ q (k + 1) (fun i => T (a (e i))) := by
  obtain ⟨K', hK⟩ := pow_unbounded_of_one_lt q (by norm_num : (1 : ℝ) < 4 / 3)
  set m := 6 * k + 20 + K' * n with hm
  obtain ⟨N, hN⟩ := ramsey_fin (k + 2) (Bool × (Fin (k + 1) → Fin 3)) (m + 1)
  refine ⟨N, fun a ha hgk hgk1 => ?_⟩
  obtain ⟨e₀, ⟨σ, f⟩, he₀⟩ := hN N le_rfl (fun s => colourOf k (fun r => a (s r)))
  set α : ℕ → ℕ → ℝ := fun i => if h : i < m then a (e₀ ⟨i + 1, by omega⟩) else 0 with hα
  have hαi : ∀ i (h : i < m), α i = a (e₀ ⟨i + 1, by omega⟩) := fun i h => by
    simp only [hα, h, ↓reduceDIte]
  have H : Homog k m q α σ f := by
    refine ⟨fun i hi t ht => ?_, fun i j hij hj t ht => ?_, fun J hJ hJm => ?_,
      fun I hI hIm => ?_, fun J hJ hJm => ?_⟩
    · rw [hαi i hi]
      exact ha.1 _ t ht
    · rw [hαi i (hij.trans hj), hαi j hj]
      exact ha.2 _ _ (e₀.strictMono (by rw [Fin.lt_def]; simp; omega)) t ht
    · have hmono : StrictMono (Fin.cons (0 : Fin (m + 1))
          (fun r => (⟨J r + 1, by have := hJm r; omega⟩ : Fin (m + 1)))) := by
        rw [Fin.strictMono_cons]
        refine ⟨fun r => by rw [Fin.lt_def]; simp, fun r r' hrr' => ?_⟩
        rw [Fin.lt_def]
        simp [hJ hrr']
      have h := he₀ (OrderEmbedding.ofStrictMono _ hmono)
      have hrows : (fun r => a ((OrderEmbedding.ofStrictMono _ hmono).trans e₀ r.succ)) =
          fun r => α (J r) := by
        funext r
        rw [hαi _ (hJm r)]
        simp
      have hfst := congrArg Prod.fst h
      simp only [colourOf] at hfst
      rw [hrows] at hfst
      have hne : prefixDet (fun r => α (J r)) ≠ 0 := by
        have := hgk1 (fun r => e₀ ⟨J r + 1, by have := hJm r; omega⟩)
          (fun r r' h => hJ.injective (by simpa using e₀.injective h))
        have e : (Matrix.of fun r (t : Fin (k + 1)) => α (J r) t) =
            prefMat a (fun r => e₀ ⟨J r + 1, by have := hJm r; omega⟩) := by
          ext r t
          simp only [Matrix.of_apply, prefMat]
          rw [hαi _ (hJm r)]
        rw [prefixDet, e]
        exact this
      cases σ
      · have : ¬ 0 < prefixDet (fun r => α (J r)) := by simpa using hfst
        have := lt_of_le_of_ne (not_lt.mp this) hne
        simp only [sgn]
        simp
        linarith
      · have : 0 < prefixDet (fun r => α (J r)) := by simpa using hfst
        simp [sgn, this]
    · have hmono : StrictMono (fun r => (⟨I r + 1, by have := hIm r; omega⟩ : Fin (m + 1))) :=
        fun r r' h => by rw [Fin.lt_def]; simp [hI h]
      have h := congrArg Prod.snd (he₀ (OrderEmbedding.ofStrictMono _ hmono))
      have hrows : (fun r => a ((OrderEmbedding.ofStrictMono _ hmono).trans e₀ r)) =
          fun r => α (I r) := by
        funext r
        rw [hαi _ (hIm r)]
        simp
      simpa only [hrows] using h
    · have := hgk (fun r => e₀ ⟨J r + 1, by have := hJm r; omega⟩)
        (fun r r' h => hJ.injective (by simpa using e₀.injective h))
      have e : (Matrix.of fun r (t : Fin k) => α (J r) t) =
          prefMat a (fun r => e₀ ⟨J r + 1, by have := hJm r; omega⟩) := by
        ext r t
        simp only [Matrix.of_apply, prefMat]
        rw [hαi _ (hJm r)]
      rw [e]
      exact this
  by_cases hA : ∃ j, f j = 0
  · obtain ⟨j, hj⟩ := hA
    obtain ⟨w, hw, hwm, T, hT1, hT2, hT3⟩ :=
      H.caseA hj (by linarith) hK (n := n) (by rw [hm]; omega)
    have hmono : StrictMono (fun s : Fin n => e₀ ⟨w s + 1, by have := hwm s s.isLt; omega⟩) :=
      fun s s' h => e₀.strictMono (by rw [Fin.lt_def]; simp [hw h])
    refine ⟨OrderEmbedding.ofStrictMono _ hmono, T, hT1, hT2, ?_⟩
    convert hT3 using 2 with s
    rw [hαi _ (hwm s s.isLt)]
    rfl
  · push Not at hA
    exfalso
    have hIm : StrictMono (fun r : Fin (k + 2) => (r : ℕ)) := fun _ _ h => h
    have hcol := H.colour _ hIm (fun r => by have := r.isLt; omega)
    have hf0 : f 0 = 2 := by
      refine fin3_eq_two (hA 0) ?_
      rw [← hcol]
      exact colourVal_zero_ne_one _ _ _ _
    have hfk : f (Fin.last k) = 1 := by
      refine fin3_eq_one (hA _) ?_
      rw [← hcol]
      exact colourVal_last_ne_two _ _ _ _
    have hex : ∃ p, ∃ h : p < k + 1, f ⟨p, h⟩ = 1 := ⟨k, Nat.lt_succ_self k, hfk⟩
    classical
    set p0 := Nat.find hex with hp0
    obtain ⟨hp0lt, hp0f⟩ := Nat.find_spec hex
    have hp0pos : p0 ≠ 0 := by
      intro h0
      have : f ⟨p0, hp0lt⟩ = f 0 := by congr 1; exact Fin.ext h0
      rw [this, hf0] at hp0f
      exact absurd hp0f (by decide)
    have hj2 : f ⟨p0 - 1, by omega⟩ = 2 := by
      refine fin3_eq_two (hA _) fun h1 => ?_
      exact Nat.find_min hex (show p0 - 1 < p0 by omega) ⟨by omega, h1⟩
    refine H.caseB hq (by rw [hm]; omega) (j := p0 - 1) (by omega) hj2 ?_
    convert hp0f using 3
    omega

end AdmissiblePrescribable
