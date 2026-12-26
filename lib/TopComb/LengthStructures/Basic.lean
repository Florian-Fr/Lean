module

public import TopComb.LengthStructures.FiniteDistance
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Length structures and their distances

A *length structure* on a topological space `X` consists of a class of admissible paths and a length
for each admissible path (`LengthStructure`). A path is a map `γ : ℝ → X`, read on an interval
`[a, b]`. Admissible paths can be restricted, concatenated and composed with affine changes of the
parameter; the length is additive, depends continuously on the end of the path, and does not change
under affine changes of the parameter.

The associated distance `L.pathEDist x y` is the infimum of the lengths of the admissible paths from
`x` to `y`. The set `X` with this distance is the type synonym `L.Space`, a pseudo extended metric
space, with the identity map `L.toSpace : X ≃ L.Space`. It is a length space
(`LengthStructure.instIsLengthSpaceSpace`), and the length of an admissible path for the distance is
at most its length (`LengthStructure.eVariationOn_toSpace_le`).

The length structure is *compatible* with the topology of `X` (`LengthStructure.IsCompatible`) if
for a neighbourhood `U` of `x` the lengths of the paths from `x` to points outside `U` are bounded
from below by a positive number. This holds if and only if the topology of `L.Space` is finer than
that of `X` (`LengthStructure.isCompatible_iff_continuous`), and then the distance separates the
points of a Hausdorff space (`LengthStructure.emetricSpace`).

Each extended metric space has the length structure `ofMetric X` of all continuous paths with the
length `eVariationOn`; its distance is `TauCeti.intrinsicEDist`. So the length spaces are the spaces
whose distance comes from a length structure (`isLengthSpace_iff_exists_lengthStructure`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 2.1–2.4.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

/-- A **length structure** on a topological space `X` (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Section 2.1.1): a class of admissible paths, closed under restriction,
concatenation and affine changes of the parameter, and a length of admissible paths, which is
additive, continuous in the end of the path, and invariant under affine changes of the parameter.
Constant paths are admissible and have length `0`. A path is a map `ℝ → X`, read on an interval
`[a, b]`; the values of `len` on paths that are not admissible have no meaning. -/
structure LengthStructure (X : Type*) [TopologicalSpace X] where
  /-- `Adm γ a b` says that `γ`, read on `[a, b]`, is an admissible path. -/
  Adm : (ℝ → X) → ℝ → ℝ → Prop
  /-- The length of `γ`, read on `[a, b]`. -/
  len : (ℝ → X) → ℝ → ℝ → ℝ≥0∞
  /-- The parameter interval is not empty. -/
  le_of_adm {γ : ℝ → X} {a b : ℝ} : Adm γ a b → a ≤ b
  /-- Admissible paths are continuous. -/
  continuousOn_of_adm {γ : ℝ → X} {a b : ℝ} : Adm γ a b → ContinuousOn γ (Icc a b)
  /-- Admissibility depends only on the values of the path on `[a, b]`. -/
  adm_congr {γ δ : ℝ → X} {a b : ℝ} : Adm γ a b → EqOn γ δ (Icc a b) → Adm δ a b
  /-- The length depends only on the values of the path on `[a, b]`. -/
  len_congr {γ δ : ℝ → X} {a b : ℝ} : Adm γ a b → EqOn γ δ (Icc a b) → len γ a b = len δ a b
  /-- Constant paths are admissible. -/
  adm_const (x : X) {a b : ℝ} : a ≤ b → Adm (fun _ => x) a b
  /-- Constant paths have length `0`. -/
  len_const (x : X) {a b : ℝ} : a ≤ b → len (fun _ => x) a b = 0
  /-- Restrictions of admissible paths are admissible. -/
  adm_mono {γ : ℝ → X} {a b c d : ℝ} : Adm γ a b → a ≤ c → c ≤ d → d ≤ b → Adm γ c d
  /-- Concatenations of admissible paths are admissible. -/
  adm_trans {γ : ℝ → X} {a b c : ℝ} : Adm γ a b → Adm γ b c → Adm γ a c
  /-- Admissibility is invariant under increasing affine changes of the parameter. -/
  adm_comp_affine {γ : ℝ → X} {α β c d : ℝ} : 0 < α → Adm γ (α * c + β) (α * d + β) →
    Adm (fun t => γ (α * t + β)) c d
  /-- Admissible paths can be traversed backwards. -/
  adm_comp_neg {γ : ℝ → X} {c d : ℝ} : Adm γ (-d) (-c) → Adm (fun t => γ (-t)) c d
  /-- The length is additive. -/
  len_add_len {γ : ℝ → X} {a b c : ℝ} : Adm γ a c → a ≤ b → b ≤ c →
    len γ a b + len γ b c = len γ a c
  /-- The length of `γ` on `[a, t]` depends continuously on `t`, if `γ` has finite length. -/
  continuousOn_len {γ : ℝ → X} {a b : ℝ} : Adm γ a b → len γ a b ≠ ∞ →
    ContinuousOn (fun t => len γ a t) (Icc a b)
  /-- The length is invariant under increasing affine changes of the parameter. -/
  len_comp_affine {γ : ℝ → X} {α β c d : ℝ} : 0 < α → Adm γ (α * c + β) (α * d + β) →
    len (fun t => γ (α * t + β)) c d = len γ (α * c + β) (α * d + β)
  /-- The length is invariant under the change of direction. -/
  len_comp_neg {γ : ℝ → X} {c d : ℝ} : Adm γ (-d) (-c) →
    len (fun t => γ (-t)) c d = len γ (-d) (-c)

namespace LengthStructure

variable {X : Type*} [TopologicalSpace X] (L : LengthStructure X) {γ δ : ℝ → X}
  {a b c d t : ℝ} {x y z : X}

/-! ### Admissible paths -/

theorem adm_self (γ : ℝ → X) (a : ℝ) : L.Adm γ a a :=
  L.adm_congr (L.adm_const (γ a) le_rfl) fun t ht => by
    rw [Icc_self, mem_singleton_iff] at ht
    rw [ht]

/-- A path on a one-point interval has length `0`. -/
@[simp]
theorem len_self (γ : ℝ → X) (a : ℝ) : L.len γ a a = 0 := by
  rw [L.len_congr (δ := fun _ => γ a) (L.adm_self γ a) fun t ht => ?_, L.len_const _ le_rfl]
  rw [Icc_self, mem_singleton_iff] at ht
  rw [ht]

variable {L}

/-- A piece of an admissible path is at most as long as the path. -/
theorem len_mono (h : L.Adm γ a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    L.len γ c d ≤ L.len γ a b := by
  rw [← L.len_add_len h (hac.trans hcd) hdb,
    ← L.len_add_len (L.adm_mono h le_rfl (hac.trans hcd) hdb) hac hcd]
  exact le_add_self.trans le_self_add

/-- The lengths of the pieces of an admissible path add up to the length of the path. -/
theorem sum_len (h : L.Adm γ a b) {u : ℕ → ℝ} (hu : Monotone u) (hu' : ∀ i, u i ∈ Icc a b) (n : ℕ) :
    ∑ i ∈ Finset.range n, L.len γ (u i) (u (i + 1)) = L.len γ (u 0) (u n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact L.len_add_len (L.adm_mono h (hu' 0).1 (hu (Nat.zero_le _)) (hu' (n + 1)).2)
      (hu (Nat.zero_le n)) (hu n.le_succ)

/-- **Affine changes of the parameter.** If `φ t = α * t + β` with `α ≠ 0` maps `[c, d]` onto
`[a, b]` and `γ` is an admissible path on `[a, b]`, then `γ ∘ φ` is an admissible path on `[c, d]`
of the same length. -/
theorem adm_comp_and_len_comp (h : L.Adm γ a b) {α β : ℝ} (hα : α ≠ 0) (hcd : c ≤ d)
    (hφ : (fun t => α * t + β) '' Icc c d = Icc a b) :
    L.Adm (fun t => γ (α * t + β)) c d ∧ L.len (fun t => γ (α * t + β)) c d = L.len γ a b := by
  have hab := L.le_of_adm h
  rcases hα.lt_or_gt with hα | hα
  · -- A decreasing map is the change of direction followed by an increasing map.
    have hanti : AntitoneOn (fun t => α * t + β) (Icc c d) := fun s _ t _ hst =>
      add_le_add_left (mul_le_mul_of_nonpos_left hst hα.le) β
    have e : Icc (α * d + β) (α * c + β) = Icc a b := by
      rw [← hφ]
      exact (ContinuousOn.image_Icc_of_antitoneOn hcd (by fun_prop) hanti).symm
    have hle : α * d + β ≤ α * c + β :=
      hanti (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
    obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff hle).1 e
    have h1 : L.Adm (fun t => γ (-α * t + β)) (-d) (-c) :=
      L.adm_comp_affine (neg_pos.2 hα) (by simpa only [neg_mul_neg] using h)
    have h2 := L.adm_comp_neg h1
    have h3 := L.len_comp_neg h1
    have h4 := L.len_comp_affine (γ := γ) (β := β) (c := -d) (d := -c) (neg_pos.2 hα)
      (by simpa only [neg_mul_neg] using h)
    simp only [neg_mul_neg] at h2 h3 h4
    exact ⟨h2, h3.trans h4⟩
  · have hmono : MonotoneOn (fun t => α * t + β) (Icc c d) := fun s _ t _ hst =>
      add_le_add_left (mul_le_mul_of_nonneg_left hst hα.le) β
    have e : Icc (α * c + β) (α * d + β) = Icc a b := by
      rw [← hφ]
      exact (ContinuousOn.image_Icc_of_monotoneOn hcd (by fun_prop) hmono).symm
    have hle : α * c + β ≤ α * d + β :=
      hmono (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
    obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff hle).1 e
    exact ⟨L.adm_comp_affine hα h, L.len_comp_affine hα h⟩

/-- An admissible path can be read on any interval of positive length. -/
theorem exists_adm_on (h : L.Adm γ a b) (hcd : c < d) :
    ∃ δ, L.Adm δ c d ∧ δ c = γ a ∧ δ d = γ b ∧ L.len δ c d = L.len γ a b := by
  rcases (L.le_of_adm h).eq_or_lt with rfl | hab
  · exact ⟨fun _ => γ a, L.adm_const _ hcd.le, rfl, rfl, by
      rw [L.len_const _ hcd.le, L.len_self]⟩
  · have hdc : 0 < d - c := sub_pos.2 hcd
    have e1 : (b - a) / (d - c) * c + (a - (b - a) / (d - c) * c) = a := by ring
    have e2 : (b - a) / (d - c) * d + (a - (b - a) / (d - c) * c) = b := by
      field_simp; ring
    have hα : 0 < (b - a) / (d - c) := div_pos (sub_pos.2 hab) hdc
    refine ⟨fun t => γ ((b - a) / (d - c) * t + (a - (b - a) / (d - c) * c)),
      L.adm_comp_affine hα (by rwa [e1, e2]), congrArg γ e1, congrArg γ e2, ?_⟩
    rw [L.len_comp_affine hα (by rwa [e1, e2]), e1, e2]

/-- **Concatenation.** An admissible path on `[a, b]` and an admissible path on `[b, c]` with the
same value at `b` fit together to an admissible path on `[a, c]`. -/
theorem exists_concat (h : L.Adm γ a b) (h' : L.Adm δ b c) (hb : γ b = δ b) :
    ∃ σ, L.Adm σ a c ∧ EqOn σ γ (Icc a b) ∧ EqOn σ δ (Icc b c) ∧
      L.len σ a c = L.len γ a b + L.len δ b c := by
  classical
  let σ : ℝ → X := fun t => if t ≤ b then γ t else δ t
  have h1 : EqOn σ γ (Icc a b) := fun t ht => ite_eq_left ht.2
  have h2 : EqOn σ δ (Icc b c) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact (ite_eq_left le_rfl).trans hb
    · exact ite_eq_right (not_le.2 hlt)
  have h3 := L.adm_congr h h1.symm
  have h4 := L.adm_congr h' h2.symm
  refine ⟨σ, L.adm_trans h3 h4, h1, h2, ?_⟩
  rw [L.len_congr h h1.symm, L.len_congr h' h2.symm,
    L.len_add_len (L.adm_trans h3 h4) (L.le_of_adm h) (L.le_of_adm h')]

/-- **Concatenation of several paths.** Let `u 0 ≤ u 1 ≤ …` be parameters and let `σ i` be an
admissible path on `[u i, u (i + 1)]` from `p i` to `p (i + 1)`, for `i < n`. These paths fit
together to an admissible path on `[u 0, u n]`, whose length is the sum of their lengths. -/
theorem exists_concat_range {u : ℕ → ℝ} {p : ℕ → X} {σ : ℕ → ℝ → X}
    (n : ℕ) (h : ∀ i < n, L.Adm (σ i) (u i) (u (i + 1))) (h0 : ∀ i < n, σ i (u i) = p i)
    (h1 : ∀ i < n, σ i (u (i + 1)) = p (i + 1)) :
    ∃ τ, L.Adm τ (u 0) (u n) ∧ τ (u 0) = p 0 ∧ τ (u n) = p n ∧
      (∀ i < n, EqOn τ (σ i) (Icc (u i) (u (i + 1)))) ∧
      L.len τ (u 0) (u n) = ∑ i ∈ Finset.range n, L.len (σ i) (u i) (u (i + 1)) := by
  induction n with
  | zero => exact ⟨fun _ => p 0, L.adm_self _ _, rfl, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨τ, hτ, hτ0, hτn, hτe, hτl⟩ := ih (fun i hi => h i (by omega))
      (fun i hi => h0 i (by omega)) fun i hi => h1 i (by omega)
    have hu (i : ℕ) (hi : i < n + 1) : u i ≤ u (i + 1) := L.le_of_adm (h i hi)
    have hu0 (i : ℕ) (hi : i ≤ n + 1) : u 0 ≤ u i := by
      induction i with
      | zero => rfl
      | succ i ihi => exact (ihi (by omega)).trans (hu i (by omega))
    have hun (i : ℕ) (hi : i ≤ n) : u i ≤ u n := by
      induction hi using Nat.decreasingInduction with
      | of_succ i hi ihi => exact (hu i (by omega)).trans ihi
      | self => rfl
    obtain ⟨ρ, hρ, hρ1, hρ2, hρl⟩ := exists_concat hτ (h n (by omega))
      (hτn.trans (h0 n (by omega)).symm)
    refine ⟨ρ, hρ, ?_, ?_, fun i hi => ?_, ?_⟩
    · rw [hρ1 ⟨le_rfl, hu0 n (by omega)⟩, hτ0]
    · rw [hρ2 ⟨hu n (by omega), le_rfl⟩, h1 n (by omega)]
    · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact hρ2
      · intro t ht
        rw [hρ1 ⟨(hu0 i (by omega)).trans ht.1, ht.2.trans (hun (i + 1) (by omega))⟩]
        exact hτe i hlt ht
    · rw [hρl, hτl, Finset.sum_range_succ]

/-- The length with a sign: `L(γ, b, a) = -L(γ, a, b)` for `a ≤ b`. -/
noncomputable def signedLen (L : LengthStructure X) (γ : ℝ → X) (a b : ℝ) : ℝ :=
  if a ≤ b then (L.len γ a b).toReal else -(L.len γ b a).toReal

theorem signedLen_of_le (h : a ≤ b) : L.signedLen γ a b = (L.len γ a b).toReal := ite_eq_left h

theorem signedLen_symm (γ : ℝ → X) (a b : ℝ) : L.signedLen γ b a = -L.signedLen γ a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [signedLen, h.le, not_le.2 h]
  · simp [signedLen]
  · simp [signedLen, h.le, not_le.2 h]

/-- The length with a sign is additive for all orders of the three parameters. -/
theorem signedLen_add {p q r : ℝ} (h : L.Adm γ a b) (hfin : L.len γ a b ≠ ∞) (hp : p ∈ Icc a b)
    (hq : q ∈ Icc a b) (hr : r ∈ Icc a b) :
    L.signedLen γ p q = L.signedLen γ p r + L.signedLen γ r q := by
  have hf (s : ℝ) (hs : s ∈ Icc a b) : L.signedLen γ a s = (L.len γ a s).toReal :=
    signedLen_of_le hs.1
  have key (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      L.signedLen γ s t = L.signedLen γ a t - L.signedLen γ a s := by
    wlog hst : s ≤ t generalizing s t
    · rw [signedLen_symm, this t s ht hs (le_of_not_ge hst), neg_sub]
    have hne {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : L.len γ c d ≠ ∞ :=
      ne_top_of_le_ne_top hfin (len_mono h hac hcd hdb)
    rw [signedLen_of_le hst, hf s hs, hf t ht,
      ← L.len_add_len (L.adm_mono h le_rfl ht.1 ht.2) hs.1 hst,
      ENNReal.toReal_add (hne le_rfl hs.1 hs.2) (hne hs.1 hst ht.2), add_sub_cancel_left]
  rw [key p q hp hq, key p r hp hr, key r q hr hq]
  ring

/-! ### The distance -/

/-- The **distance associated with a length structure**: the infimum of the lengths of the
admissible paths from `x` to `y`, and `∞` if there is none. -/
noncomputable def pathEDist (L : LengthStructure X) (x y : X) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → X) (a : ℝ) (b : ℝ) (_ : L.Adm γ a b) (_ : γ a = x) (_ : γ b = y), L.len γ a b

theorem pathEDist_le_len (h : L.Adm γ a b) : L.pathEDist (γ a) (γ b) ≤ L.len γ a b :=
  iInf₂_le_of_le γ a <| iInf₂_le_of_le b h <| iInf₂_le_of_le rfl rfl le_rfl

theorem pathEDist_lt_iff {r : ℝ≥0∞} : L.pathEDist x y < r ↔
    ∃ γ a b, L.Adm γ a b ∧ γ a = x ∧ γ b = y ∧ L.len γ a b < r := by
  simp only [pathEDist, iInf_lt_iff, exists_prop]

theorem le_pathEDist_iff {r : ℝ≥0∞} : r ≤ L.pathEDist x y ↔
    ∀ γ a b, L.Adm γ a b → γ a = x → γ b = y → r ≤ L.len γ a b := by
  simp only [pathEDist, le_iInf_iff]

/-- Points at distance less than `r` are joined by an admissible path of length less than `r`,
parametrized by any given interval of positive length. -/
theorem exists_adm_of_pathEDist_lt {r : ℝ≥0∞} (h : L.pathEDist x y < r) (hcd : c < d) :
    ∃ γ, L.Adm γ c d ∧ γ c = x ∧ γ d = y ∧ L.len γ c d < r := by
  obtain ⟨γ, a, b, hγ, rfl, rfl, hlen⟩ := pathEDist_lt_iff.1 h
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_adm_on hγ hcd
  exact ⟨δ, h1, h2, h3, h4 ▸ hlen⟩

variable (L)

theorem pathEDist_self (x : X) : L.pathEDist x x = 0 :=
  nonpos_iff_eq_zero.1 <| (pathEDist_le_len (L.adm_const x (le_refl (0 : ℝ)))).trans_eq
    (L.len_self _ _)

theorem pathEDist_comm (x y : X) : L.pathEDist x y = L.pathEDist y x := by
  have hle (x y : X) : L.pathEDist x y ≤ L.pathEDist y x := by
    refine le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_
    have h : L.Adm γ (-(-a)) (-(-b)) := by simpa only [neg_neg] using hγ
    have h1 := pathEDist_le_len (L.adm_comp_neg h)
    rw [L.len_comp_neg h] at h1
    simpa only [neg_neg, hx, hy] using h1
  exact le_antisymm (hle x y) (hle y x)

theorem pathEDist_triangle (x y z : X) :
    L.pathEDist x z ≤ L.pathEDist x y + L.pathEDist y z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simpa using hε.ne'
  have h1 := ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).1.ne hε2
  have h2 := ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).2.ne hε2
  obtain ⟨γ, hγ, hγ0, hγ1, hγl⟩ := exists_adm_of_pathEDist_lt h1 (zero_lt_one' ℝ)
  obtain ⟨δ, hδ, hδ0, hδ1, hδl⟩ := exists_adm_of_pathEDist_lt h2 (one_lt_two (α := ℝ))
  obtain ⟨σ, hσ, hσ1, hσ2, hσl⟩ := exists_concat hγ hδ (hγ1.trans hδ0.symm)
  have h3 := pathEDist_le_len hσ
  rw [hσ1 (left_mem_Icc.2 zero_le_one), hσ2 (right_mem_Icc.2 one_le_two), hγ0, hδ1, hσl] at h3
  refine (h3.trans (add_le_add hγl.le hδl.le)).trans_eq ?_
  rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-! ### The space with the associated distance -/

/-- The set `X` with the distance associated with the length structure `L`. Its topology is the one
of the distance and not the given one. -/
def Space (_L : LengthStructure X) : Type _ := X

/-- The identity from `X` to `X` with the distance associated with `L`. -/
def toSpace : X ≃ L.Space := Equiv.refl X

noncomputable instance : PseudoEMetricSpace L.Space where
  edist x y := L.pathEDist (L.toSpace.symm x) (L.toSpace.symm y)
  edist_self _ := L.pathEDist_self _
  edist_comm _ _ := L.pathEDist_comm _ _
  edist_triangle _ _ _ := L.pathEDist_triangle _ _ _

@[simp]
theorem edist_toSpace (x y : X) : edist (L.toSpace x) (L.toSpace y) = L.pathEDist x y := rfl

theorem pathEDist_toSpace_symm (x y : L.Space) :
    L.pathEDist (L.toSpace.symm x) (L.toSpace.symm y) = edist x y := rfl

variable {L}

/-- **The length for the associated distance is at most the length.** -/
theorem eVariationOn_toSpace_le (h : L.Adm γ a b) :
    eVariationOn (L.toSpace ∘ γ) (Icc a b) ≤ L.len γ a b := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  calc ∑ i ∈ Finset.range n, edist ((L.toSpace ∘ γ) (u (i + 1))) ((L.toSpace ∘ γ) (u i))
      ≤ ∑ i ∈ Finset.range n, L.len γ (u i) (u (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_comm]
        exact pathEDist_le_len (L.adm_mono h (hus i).1 (hu i.le_succ) (hus (i + 1)).2)
    _ = L.len γ (u 0) (u n) := sum_len h hu hus n
    _ ≤ L.len γ a b := len_mono h (hus 0).1 (hu (Nat.zero_le n)) (hus n).2

/-- **Admissible paths of finite length are continuous for the associated distance** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 2.1.4). -/
theorem continuousOn_toSpace (h : L.Adm γ a b) (hfin : L.len γ a b ≠ ∞) :
    ContinuousOn (L.toSpace ∘ γ) (Icc a b) := by
  intro t ht
  have hne (s : ℝ) (hs : s ∈ Icc a b) : L.len γ a s ≠ ∞ :=
    ne_top_of_le_ne_top hfin (len_mono h le_rfl hs.1 hs.2)
  -- The distance of `γ s` and `γ t` is at most the difference of the lengths on `[a, s]`, `[a, t]`.
  have key (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      L.pathEDist (γ s) (γ t) ≤ L.len γ a t - L.len γ a s := by
    have h1 := L.len_add_len (L.adm_mono h le_rfl ht.1 ht.2) hs.1 hst
    rw [← h1, ENNReal.add_sub_cancel_left (hne s hs)]
    exact pathEDist_le_len (L.adm_mono h hs.1 hst ht.2)
  have hlim : Tendsto (fun s => (L.len γ a t - L.len γ a s) + (L.len γ a s - L.len γ a t))
      (𝓝[Icc a b] t) (𝓝 0) := by
    have h1 : Tendsto (fun s => L.len γ a s) (𝓝[Icc a b] t) (𝓝 (L.len γ a t)) :=
      L.continuousOn_len h hfin t ht
    have h2 := (ENNReal.Tendsto.sub tendsto_const_nhds h1 (.inl (hne t ht))).add
      (ENNReal.Tendsto.sub h1 (tendsto_const_nhds (x := L.len γ a t)) (.inl (hne t ht)))
    simpa using h2
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hlim.eventually_lt_const hε, self_mem_nhdsWithin] with s hs hsI
  refine lt_of_le_of_lt ?_ hs
  rcases le_total s t with hst | hst
  · exact (key s t hsI ht hst).trans le_self_add
  · rw [edist_comm]
    exact (key t s ht hsI hst).trans le_add_self

/-- **The space with the distance associated with a length structure is a length space.** -/
instance instIsLengthSpaceSpace : IsLengthSpace L.Space := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
  obtain ⟨γ, a, b, hγ, hx, hy, hlen⟩ := pathEDist_lt_iff.1 hc
  obtain ⟨δ, hδ, h⟩ := exists_isCurveJoining_of_continuousOn (L.le_of_adm hγ)
    (continuousOn_toSpace hγ (hlen.trans_le le_top).ne) (congrArg L.toSpace hx)
    (congrArg L.toSpace hy)
  exact ⟨δ, hδ, h.trans_lt ((eVariationOn_toSpace_le hγ).trans_lt hlen)⟩

/-- Two points are **accessible** from each other if an admissible path of finite length joins
them. -/
def Accessible (L : LengthStructure X) (x y : X) : Prop :=
  ∃ γ a b, L.Adm γ a b ∧ γ a = x ∧ γ b = y ∧ L.len γ a b ≠ ∞

/-- Two points are accessible from each other if and only if their distance is finite. -/
theorem accessible_iff : L.Accessible x y ↔ L.pathEDist x y ≠ ∞ := by
  simp only [← lt_top_iff_ne_top, pathEDist_lt_iff, Accessible]

/-- Accessibility is an equivalence relation. -/
theorem equivalence_accessible (L : LengthStructure X) : Equivalence L.Accessible where
  refl x := accessible_iff.2 (by simp [L.pathEDist_self])
  symm {x y} h := accessible_iff.2 (by rw [L.pathEDist_comm]; exact accessible_iff.1 h)
  trans {x y z} h h' := accessible_iff.2 <| ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨accessible_iff.1 h, accessible_iff.1 h'⟩) (L.pathEDist_triangle x y z)

/-! ### Compatibility with the topology -/

/-- A length structure is **compatible** with the topology of `X` if for a neighbourhood `U` of a
point `x` the lengths of the admissible paths from `x` to points outside `U` are bounded from below
by a positive number (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Section 2.1.1, condition (4)). -/
def IsCompatible (L : LengthStructure X) : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ ε > 0, ∀ γ a b, L.Adm γ a b → γ a = x → γ b ∉ U → ε ≤ L.len γ a b

/-- For a compatible length structure, a neighbourhood of `x` contains the points at small
distance. -/
theorem IsCompatible.exists_pathEDist_lt (hL : L.IsCompatible) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, ∀ y, L.pathEDist x y < ε → y ∈ U := by
  obtain ⟨ε, hε, h⟩ := hL x U hU
  refine ⟨ε, hε, fun y hy => by_contra fun hyU => ?_⟩
  obtain ⟨γ, a, b, hγ, hx, rfl, hlen⟩ := pathEDist_lt_iff.1 hy
  exact (h γ a b hγ hx hyU).not_gt hlen

/-- **The topology of the associated distance.** A length structure is compatible with the topology
of `X` if and only if the topology of the associated distance is finer (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 2.1.5). -/
theorem isCompatible_iff_continuous : L.IsCompatible ↔ Continuous L.toSpace.symm := by
  constructor
  · refine fun hL => continuous_iff_continuousAt.2 fun x U hU => ?_
    obtain ⟨ε, hε, h⟩ := hL.exists_pathEDist_lt hU
    refine mem_map.2 (mem_of_superset (Metric.eball_mem_nhds x hε) fun y hy =>
      h _ (?_ : edist x y < ε))
    rwa [Metric.mem_eball, edist_comm] at hy
  · intro hc x U hU
    obtain ⟨ε, hε, h⟩ := EMetric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (x := L.toSpace x) hU)
    refine ⟨ε, hε, fun γ a b hγ hx hb => not_lt.1 fun hlt => hb ?_⟩
    have hb' : L.toSpace (γ b) ∈ Metric.eball (L.toSpace x) ε := by
      rw [Metric.mem_eball, edist_comm, edist_toSpace, ← hx]
      exact (pathEDist_le_len hγ).trans_lt hlt
    exact h hb'

theorem IsCompatible.continuous (hL : L.IsCompatible) : Continuous L.toSpace.symm :=
  isCompatible_iff_continuous.1 hL

/-- For a compatible length structure on a Hausdorff space, distinct points have positive
distance. -/
theorem IsCompatible.eq_of_pathEDist_eq_zero [T0Space X] (hL : L.IsCompatible)
    (h : L.pathEDist x y = 0) : x = y := by
  have key {x y : X} (h : L.pathEDist x y = 0) {U : Set X} (hU : U ∈ 𝓝 x) : y ∈ U := by
    obtain ⟨ε, hε, h'⟩ := hL.exists_pathEDist_lt hU
    exact h' y (h ▸ hε)
  refine Inseparable.eq (inseparable_iff_forall_isOpen.2 fun U hU => ⟨fun hx => ?_, fun hy => ?_⟩)
  · exact key h (hU.mem_nhds hx)
  · exact key (by rwa [L.pathEDist_comm]) (hU.mem_nhds hy)

/-- The extended metric space of a compatible length structure on a Hausdorff space. The pseudo
extended metric is the instance on `L.Space`. -/
@[reducible]
noncomputable def emetricSpace [T0Space X] (hL : L.IsCompatible) : EMetricSpace L.Space where
  eq_of_edist_eq_zero h := hL.eq_of_pathEDist_eq_zero h

/-! ### Complete length structures -/

/-- A length structure is **complete** if any two points at finite distance are joined by an
admissible path whose length is their distance (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 2.1.10). -/
def IsComplete (L : LengthStructure X) : Prop :=
  ∀ x y : X, L.pathEDist x y ≠ ∞ →
    ∃ γ a b, L.Adm γ a b ∧ γ a = x ∧ γ b = y ∧ L.len γ a b = L.pathEDist x y

/-- The space with the distance associated with a complete length structure is strictly
intrinsic. -/
theorem IsComplete.isStrictlyIntrinsic (hL : L.IsComplete) : IsStrictlyIntrinsic L.Space := by
  refine ⟨fun x y h => ?_⟩
  obtain ⟨γ, a, b, hγ, hx, hy, hlen⟩ := hL _ _ h
  obtain ⟨δ, hδ, h'⟩ := exists_isCurveJoining_of_continuousOn (L.le_of_adm hγ)
    (continuousOn_toSpace hγ (hlen ▸ h)) (congrArg L.toSpace hx) (congrArg L.toSpace hy)
  exact ⟨δ, hδ, le_antisymm (h'.trans_le ((eVariationOn_toSpace_le hγ).trans_eq hlen)) hδ.edist_le⟩

end LengthStructure

/-! ### The length structure of a metric -/

section OfMetric

variable (X : Type*) [PseudoEMetricSpace X]

/-- The **length structure of a metric**: all continuous paths are admissible, and the length is
`eVariationOn`. -/
noncomputable def ofMetric : LengthStructure X where
  Adm γ a b := a ≤ b ∧ ContinuousOn γ (Icc a b)
  len γ a b := eVariationOn γ (Icc a b)
  le_of_adm h := h.1
  continuousOn_of_adm h := h.2
  adm_congr h h' := ⟨h.1, h.2.congr h'.symm⟩
  len_congr _ h := eVariationOn.eq_of_eqOn h
  adm_const _ _ _ h := ⟨h, continuousOn_const⟩
  len_const _ _ _ _ := eVariationOn.constant_on <|
    subsingleton_singleton.anti (image_subset_iff.2 fun _ _ => rfl)
  adm_mono h hac hcd hdb := ⟨hcd, h.2.mono (Icc_subset_Icc hac hdb)⟩
  adm_trans h h' := ⟨h.1.trans h'.1, by
    rw [← Icc_union_Icc_eq_Icc h.1 h'.1]
    exact h.2.union_of_isClosed h'.2 isClosed_Icc isClosed_Icc⟩
  adm_comp_affine hα h := ⟨le_of_mul_le_mul_left (by linarith [h.1]) hα,
    h.2.comp (by fun_prop) fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
  adm_comp_neg h := ⟨neg_le_neg_iff.1 h.1,
    h.2.comp (by fun_prop) fun t ht => ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩
  len_add_len {γ a b c} h hab hbc := by
    simpa using eVariationOn.Icc_add_Icc γ (s := univ) hab hbc (mem_univ b)
  continuousOn_len {γ a b} h hfin t ht := by
    have hBV : BoundedVariationOn γ (Icc a b) := hfin
    have ha : a ∈ Icc a b := left_mem_Icc.2 h.1
    have h1 := (hBV.continuousWithinAt_variationOnFromTo_iff ha ht).2 (h.2 t ht)
    have key (s : ℝ) (hs : s ∈ Icc a b) :
        ENNReal.ofReal (variationOnFromTo γ (Icc a b) a s) = eVariationOn γ (Icc a s) := by
      rw [variationOnFromTo.eq_of_le _ _ hs.1, inter_eq_right.2 (Icc_subset_Icc_right hs.2),
        ENNReal.ofReal_toReal (hBV.mono (Icc_subset_Icc_right hs.2))]
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [key t ht] at h2
    exact h2.congr' (eventually_mem_nhdsWithin.mono key)
  len_comp_affine {γ α β c d} hα h := by
    have hcd : c ≤ d := le_of_mul_le_mul_left (by linarith [h.1]) hα
    have hmono : MonotoneOn (fun t => α * t + β) (Icc c d) := fun s _ t _ hst =>
      add_le_add_left (mul_le_mul_of_nonneg_left hst hα.le) β
    rw [← ContinuousOn.image_Icc_of_monotoneOn hcd (by fun_prop) hmono]
    exact eVariationOn.comp_eq_of_monotoneOn γ _ hmono
  len_comp_neg {γ c d} h := by
    have hcd : c ≤ d := neg_le_neg_iff.1 h.1
    have hanti : AntitoneOn (fun t : ℝ => -t) (Icc c d) := fun s _ t _ hst => neg_le_neg hst
    rw [← ContinuousOn.image_Icc_of_antitoneOn hcd (by fun_prop) hanti]
    exact eVariationOn.comp_eq_of_antitoneOn γ _ hanti

variable {X}

theorem ofMetric_adm_iff {γ : ℝ → X} {a b : ℝ} :
    (ofMetric X).Adm γ a b ↔ a ≤ b ∧ ContinuousOn γ (Icc a b) := Iff.rfl

@[simp]
theorem ofMetric_len (γ : ℝ → X) (a b : ℝ) :
    (ofMetric X).len γ a b = eVariationOn γ (Icc a b) := rfl

/-- The distance associated with the length structure of a metric is the intrinsic distance. -/
@[simp]
theorem pathEDist_ofMetric (x y : X) : (ofMetric X).pathEDist x y = intrinsicEDist x y := by
  refine le_antisymm ?_ (LengthStructure.le_pathEDist_iff.2 fun γ a b hγ hx hy => ?_)
  · rw [intrinsicEDist_eq_iInf_isCurveJoining]
    refine le_iInf₂ fun γ hγ => ?_
    rw [← hγ.source, ← hγ.target]
    exact LengthStructure.pathEDist_le_len (L := ofMetric X) ⟨zero_le_one, hγ.continuousOn⟩
  · rw [← hx, ← hy]
    exact intrinsicEDist_le_eVariationOn_Icc hγ.1 hγ.2

/-- The length structure of a metric is compatible with the topology. -/
theorem isCompatible_ofMetric : (ofMetric X).IsCompatible := by
  intro x U hU
  obtain ⟨ε, hε, h⟩ := EMetric.mem_nhds_iff.1 hU
  refine ⟨ε, hε, fun γ a b hγ hx hb => not_lt.1 fun hlt => hb (h ?_)⟩
  rw [Metric.mem_eball, edist_comm, ← hx]
  exact (eVariationOn.edist_le γ (left_mem_Icc.2 hγ.1) (right_mem_Icc.2 hγ.1)).trans_lt hlt

/-- In a length space the distance is the one associated with the length structure of the metric. -/
theorem pathEDist_ofMetric_eq_edist [IsLengthSpace X] (x y : X) :
    (ofMetric X).pathEDist x y = edist x y := by
  rw [pathEDist_ofMetric, isLengthSpace_iff_edist_eq_intrinsicEDist.1 ‹_›]

/-- The length structure of a strictly intrinsic metric is complete. -/
theorem isComplete_ofMetric [IsStrictlyIntrinsic X] : (ofMetric X).IsComplete := by
  intro x y h
  rw [pathEDist_ofMetric_eq_edist] at h ⊢
  obtain ⟨γ, hγ, hlen⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq x y h
  exact ⟨γ, 0, 1, ⟨zero_le_one, hγ.continuousOn⟩, hγ.source, hγ.target, hlen⟩

end OfMetric

/-- **A distance is intrinsic if and only if it is associated with a length structure** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 2.1.6 and Proposition 2.4.1).
The length structure lives on some topology of the set, which can be the topology of the distance.
-/
theorem isLengthSpace_iff_exists_lengthStructure {X : Type*} [PseudoEMetricSpace X] :
    IsLengthSpace X ↔ ∃ (τ : TopologicalSpace X) (L : @LengthStructure X τ),
      ∀ x y : X, edist x y = L.pathEDist x y := by
  constructor
  · exact fun _ => ⟨inferInstance, ofMetric X, fun x y => (pathEDist_ofMetric_eq_edist x y).symm⟩
  · rintro ⟨τ, L, h⟩
    exact isLengthSpace_of_isometryEquiv (IsometryEquiv.mk L.toSpace fun x y => (h x y).symm)

/-- **A distance is strictly intrinsic if and only if it is associated with a complete length
structure** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 2.1.10). -/
theorem isStrictlyIntrinsic_iff_exists_lengthStructure {X : Type*} [PseudoEMetricSpace X] :
    IsStrictlyIntrinsic X ↔ ∃ (τ : TopologicalSpace X) (L : @LengthStructure X τ),
      L.IsComplete ∧ ∀ x y : X, edist x y = L.pathEDist x y := by
  constructor
  · exact fun _ => ⟨inferInstance, ofMetric X, isComplete_ofMetric,
      fun x y => (pathEDist_ofMetric_eq_edist x y).symm⟩
  · rintro ⟨τ, L, hL, h⟩
    have := hL.isStrictlyIntrinsic
    exact isStrictlyIntrinsic_of_isometryEquiv
      (IsometryEquiv.mk L.toSpace fun x y => (h x y).symm)

end TopComb.LengthStructures
