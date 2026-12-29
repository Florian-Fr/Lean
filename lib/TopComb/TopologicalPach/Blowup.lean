module

public import TopComb.TopologicalPach.BlowupCounting
public import TopComb.TopologicalPach.Box
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Large blow-ups of uniform hypergraphs
Mubayi's Theorem 1, arXiv:2611.33108, in a partite form. The more general statement
allows any fixed finite family of tests on a prescribed number of coordinates.
The exponent of the logarithm depends on the arity of these tests rather than the
total number of parts. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Real

/-- Finite estimate on the largest possible side of a box in a relation determined by
tests of arity `k`. -/
theorem projection_log_estimate {h k q n t : ℕ} (hh : 0 < h) (hk : 2 ≤ k)
    (hn : 0 < n) (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ)
    (A : Finset (Fin h → Fin n)) (e : Fin q → Fin k → Fin h)
    (E : Fin q → Finset (Fin k → Fin n))
    (hA : ∀ a, a ∈ A ↔ ∀ j, (fun l => a (e j l)) ∈ E j)
    (hdense : δ * (n:ℝ)^h ≤ #A)
    (hno : ¬ ∃ v : Fin h → Fin t → Fin n,
        (∀ i, Function.Injective (v i)) ∧ v ∈ boxArrays A t) :
    log n ≤ ((q:ℝ) * 2^(k+1) / δ + h + 2) * (t:ℝ)^(k-1) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have htr : 0 < (t:ℝ) := by exact_mod_cast ht
  have hhr : 0 < (h:ℝ) := by exact_mod_cast hh
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hne : A.Nonempty := card_pos.1 (Nat.cast_pos.1 ((mul_pos hδ (pow_pos hnr _)).trans_le hdense))
  let J := (univ : Finset (Fin h → Fin (2*t)))
  let C := (#(patternArrays A J):ℝ)
  let M := (Fintype.card (Fin h → Fin (2*t) → Fin n):ℝ)
  let L := patternLogDensity A J
  let P := (#(realizedPatterns A (2*t)):ℝ)
  have hC : 0 < C := patternArrays_pos hne J
  have hM : 0 < M := by
    unfold M
    simp
    positivity
  have hP : 0 < P := by
    unfold P realizedPatterns
    exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem (realizedPattern A) (mem_univ (fun i _ => hne.choose i))⟩
  have hL : L ≤ 0 := by
    change log C - log M ≤ 0
    have hCM : C ≤ M := by
      unfold C M
      exact_mod_cast card_le_univ (patternArrays A J)
    linarith [log_le_log hC hCM]
  have hQ : log P ≤ (q:ℝ) * ((2:ℝ)*t)^k * log 2 := by
    have hpc : P ≤ (2:ℝ)^(q*(2*t)^k) := by
      unfold P
      simpa using (show (#(realizedPatterns A (2*t)):ℝ) ≤
        (2:ℝ)^(Fintype.card (Fin q) * (2*t)^k) by
        exact_mod_cast card_realizedPatterns_le (s := 2*t) A e E hA)
    have hp := log_le_log hP hpc
    rw [log_pow] at hp
    push_cast at hp
    exact hp
  have hpδ : δ ≤ (#A:ℝ)/(Fintype.card (Fin h → Fin n):ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact (le_div_iff₀ (pow_pos hnr _)).2 hdense
  have hlow := log_full_pattern_ge hne (show 0 < 2*t by omega)
  change -log P ≤ (#A:ℝ)/(Fintype.card (Fin h → Fin n):ℝ) * L at hlow
  have hlower : - ((q:ℝ) * ((2:ℝ)*t)^k * log 2) ≤ δ * L :=
    (neg_le_neg hQ).trans (hlow.trans (mul_le_mul_of_nonpos_right hpδ hL))
  have hc : C * (n:ℝ)^t ≤ (h:ℝ) * (t:ℝ)^(2*t) * M := by
    unfold C M J
    simpa using (show (#(patternArrays A (univ : Finset (Fin h → Fin (2*t)))):ℝ) *
      (Fintype.card (Fin n):ℝ)^t ≤ (Fintype.card (Fin h):ℝ) * (t:ℝ)^(2*t) *
      Fintype.card (Fin h → Fin (2*t) → Fin n) by
      exact_mod_cast card_full_arrays_mul_le A t hno)
  have hu := log_le_log (mul_pos hC (pow_pos hnr _)) hc
  rw [log_mul hC.ne' (pow_ne_zero _ hnr.ne'),
      log_mul (mul_ne_zero hhr.ne' (pow_ne_zero _ htr.ne')) hM.ne',
      log_mul hhr.ne' (pow_ne_zero _ htr.ne'), log_pow, log_pow] at hu
  have hupper : L ≤ log h + 2 * t * log t - t * log n := by
    change log C - log M ≤ _
    push_cast at hu
    linarith
  have hmain :
      δ * (t:ℝ) * log n ≤
        (q:ℝ) * ((2:ℝ)*t)^k * log 2 + δ * log h + δ * (2*t) * log t := by
    have := hlower.trans (mul_le_mul_of_nonneg_left hupper hδ.le)
    linarith
  have htPow : (t:ℝ)^2 ≤ (t:ℝ)^k := pow_le_pow_right₀ ht1 hk
  have htPow1 : 1 ≤ (t:ℝ)^k := one_le_pow₀ ht1
  have hlog2 : log 2 ≤ (2:ℝ) := log_le_self (by norm_num)
  have hlogh : log h ≤ (h:ℝ) := log_le_self hhr.le
  have hlogt : log t ≤ (t:ℝ) := log_le_self htr.le
  have hterm1 :
      (q:ℝ) * ((2:ℝ)*t)^k * log 2 ≤ (q:ℝ) * 2^(k+1) * (t:ℝ)^k := by
    rw [mul_pow, pow_succ]
    calc
      _ ≤ (q:ℝ) * (2^k * t^k) * 2 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = _ := by ring
  have hterm2 : δ * log h ≤ δ * h * (t:ℝ)^k :=
    (mul_le_mul_of_nonneg_left hlogh hδ.le).trans
      (le_mul_of_one_le_right (by positivity) htPow1)
  have hterm3 : δ * (2*t) * log t ≤ δ * 2 * (t:ℝ)^k := by
    calc
      _ ≤ δ * (2*t) * t := mul_le_mul_of_nonneg_left hlogt (by positivity)
      _ = δ * 2 * (t:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htPow (by positivity)
  have hres := hmain.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
  have he : (t:ℝ)^k = (t:ℝ) * (t:ℝ)^(k-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  apply le_of_mul_le_mul_left _ (mul_pos hδ htr)
  calc
    _ ≤ (q:ℝ) * 2^(k+1) * (t:ℝ)^k + δ * h * (t:ℝ)^k + δ * 2 * (t:ℝ)^k := by
      exact hres
    _ = _ := by rw [he]; field_simp

/-- The partite blow-up estimate: fixing the number of parts, the arity of the coordinate
tests and their number, a dense relation has a box whose maximum side length is at least
a constant times the `(k-1)`th root of the logarithm. -/
theorem projection_logarithmic_bound {h k q : ℕ} (hh : 0 < h) (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) [NeZero n] (A : Finset (Fin h → Fin n))
      (e : Fin q → Fin k → Fin h) (E : Fin q → Finset (Fin k → Fin n)),
      (∀ a, a ∈ A ↔ ∀ j, (fun l => a (e j l)) ∈ E j) →
      1 ≤ m → δ * (n:ℝ)^h ≤ #A →
      (¬ ∃ v : Fin h → Fin (m+1) → Fin n,
        (∀ i, Function.Injective (v i)) ∧ v ∈ boxArrays A (m+1)) →
      c * (log n) ^ ((k-1:ℕ):ℝ)⁻¹ ≤ m := by
  let C := (q:ℝ) * 2^(k+1) / δ + h + 2
  have hC : 0 < C := by unfold C; positivity
  let B := C ^ ((k-1:ℕ):ℝ)⁻¹
  have hB : 0 < B := rpow_pos_of_pos hC _
  refine ⟨(2*B)⁻¹, by positivity, ?_⟩
  intro n m _ A e E he hm hdense hno
  have hn := NeZero.pos n
  have hbound : log n ≤ C * ((m+1 : ℕ):ℝ)^(k-1) :=
    projection_log_estimate hh hk hn (Nat.succ_pos m) hδ A e E he hdense hno
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hx := rpow_le_rpow hlog hbound (by positivity : 0 ≤ ((k-1:ℕ):ℝ)⁻¹)
  have hk' : ((k-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show k-1 ≠ 0 by omega)
  rw [mul_rpow hC.le (by positivity), ← rpow_natCast_mul (by positivity),
      mul_inv_cancel₀ hk', rpow_one] at hx
  rw [inv_mul_le_iff₀ (by positivity)]
  refine hx.trans ?_
  change B * ((m+1:ℕ):ℝ) ≤ _
  push_cast
  nlinarith [show (1:ℝ) ≤ m by exact_mod_cast hm]

/-- The arity-`d` case for a family of transversals determined by conditions on the facets
obtained by omitting each color. -/
theorem sharp_logarithmic_bound {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) [NeZero n] (A : Finset (Fin (d+1) → Fin n)),
      (∃ E : Fin (d+1) → Finset (Fin d → Fin n), ∀ a, a ∈ A ↔ ∀ i, Fin.removeNth i a ∈ E i) →
      1 ≤ m → δ * (n:ℝ)^(d+1) ≤ #A → ¬ HasBox A (m+1) →
      c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ m := by
  obtain ⟨c, hc, h⟩ := projection_logarithmic_bound (h := d+1) (q := d+1) (Nat.succ_pos _) hd hδ
  refine ⟨c, hc, ?_⟩
  intro n m _ A hA hm ha hn
  obtain ⟨E, hE⟩ := hA
  exact h n m A Fin.succAbove E hE hm ha hn


/-- A dense relation determined by bounded-arity coordinate tests contains an injective
box of side at least a constant times the `(k-1)`th root of the logarithm.
Taking the tests to be all `k`-subsets of the parts gives the clique blow-up theorem
of Mubayi, arXiv:2611.33108, Theorem 1, in its partite form. -/
theorem exists_injective_projection_box {h k q : ℕ} (hh : 0 < h) (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (A : Finset (Fin h → Fin n))
      (e : Fin q → Fin k → Fin h) (E : Fin q → Finset (Fin k → Fin n)),
      (∀ a, a ∈ A ↔ ∀ j, (fun l => a (e j l)) ∈ E j) →
      δ * (n:ℝ)^h ≤ #A →
      ∃ t : ℕ, c * (log n) ^ ((k-1:ℕ):ℝ)⁻¹ ≤ t ∧
        ∃ v : Fin h → Fin t → Fin n, (∀ i, Function.Injective (v i)) ∧
          v ∈ boxArrays A t := by
  classical
  obtain ⟨c, hc, hbound⟩ := projection_logarithmic_bound (q := q) hh hk hδ
  refine ⟨c, hc, ?_⟩
  intro n _ A e E hA hdense
  let B (t : ℕ) : Prop := ∃ v : Fin h → Fin t → Fin n,
      (∀ i, Function.Injective (v i)) ∧ v ∈ boxArrays A t
  have hB1 : B 1 := by
    have hnr : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    obtain ⟨a,ha⟩ := card_pos.1 (Nat.cast_pos.1 ((mul_pos hδ (pow_pos hnr _)).trans_le hdense))
    exact ⟨fun i _ => a i, fun _ _ _ _ => Subsingleton.elim _ _, mem_boxArrays.2 fun _ => ha⟩
  have hBno : ∃ m : ℕ, ¬ B (m+1) := by
    refine ⟨n, ?_⟩
    rintro ⟨v, hv, _⟩
    have hb := Fintype.card_le_of_injective (v ⟨0,hh⟩) (hv ⟨0,hh⟩)
    simp at hb
  let m := Nat.find hBno
  have hno : ¬ B (m+1) := Nat.find_spec hBno
  have hm : 1 ≤ m := by
    by_contra! hz
    have hz' : m = 0 := by omega
    exact hno (by simpa [hz'] using hB1)
  have hb : B m := by
    by_contra hn
    have hfind : Nat.find hBno ≤ m-1 :=
      Nat.find_min' hBno (by simpa [Nat.sub_add_cancel hm] using hn)
    change m ≤ m-1 at hfind
    omega
  exact ⟨m, hbound n m A e E hA hm hdense hno, hb⟩

/-- The sharp bound for an intersection of facet constraints in a colorful complex,
in existential form. -/
theorem exists_sharp_box {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (A : Finset (Fin (d+1) → Fin n)),
      (∃ E : Fin (d+1) → Finset (Fin d → Fin n), ∀ a, a ∈ A ↔ ∀ i, Fin.removeNth i a ∈ E i) →
      δ * (n:ℝ)^(d+1) ≤ #A →
      ∃ t : ℕ, c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ t ∧ HasBox A t := by
  obtain ⟨c, hc, h⟩ := exists_injective_projection_box
    (h := d+1) (q := d+1) (Nat.succ_pos _) hd hδ
  refine ⟨c, hc, ?_⟩
  intro n _ A hA hden
  obtain ⟨E,hE⟩ := hA
  exact h n A Fin.succAbove E hE hden


/-- The transversals of the parts that induce a complete `k`-uniform hypergraph. For each
ordered choice of `k` distinct parts, `E` gives the allowed edges on those parts. -/
def transversalCliques {h k n : ℕ}
    (E : (Fin k ↪ Fin h) → Finset (Fin k → Fin n)) :
    Finset (Fin h → Fin n) :=
  univ.filter fun a => ∀ j, (fun l => a (j l)) ∈ E j

/-- Mubayi's large blow-up theorem for transversal cliques in a partite hypergraph.
The conclusion gives injections identifying the vertices of each part of the blow-up. -/
theorem exists_partite_clique_blowup {h k : ℕ} (hh : 0 < h) (hk : 2 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n]
      (E : (Fin k ↪ Fin h) → Finset (Fin k → Fin n)),
      δ * (n:ℝ)^h ≤ #(transversalCliques E) →
      ∃ t : ℕ, c * (log n) ^ ((k-1:ℕ):ℝ)⁻¹ ≤ t ∧
        ∃ v : Fin h → Fin t → Fin n, (∀ i, Function.Injective (v i)) ∧
          ∀ (a : Fin h → Fin t) (j : Fin k ↪ Fin h),
            (fun l => v (j l) (a (j l))) ∈ E j := by
  classical
  let q := Fintype.card (Fin k ↪ Fin h)
  let r := (Fintype.equivFin (Fin k ↪ Fin h)).symm
  obtain ⟨c, hc, hblow⟩ := exists_injective_projection_box (q := q) hh hk hδ
  refine ⟨c, hc, ?_⟩
  intro n _ E hden
  let e (i : Fin q) : Fin k → Fin h := r i
  have ht : ∀ a : Fin h → Fin n, a ∈ transversalCliques E ↔
      ∀ i : Fin q, (fun l => a (e i l)) ∈ E (r i) := by
    intro a
    simp only [transversalCliques, mem_filter, mem_univ, true_and, e]
    constructor
    · intro ha i; exact ha (r i)
    · intro ha j
      obtain ⟨i, rfl⟩ := r.surjective j
      exact ha i
  obtain ⟨t, ht', v, hv, hb⟩ := hblow n (transversalCliques E) e (E ∘ r) ht hden
  refine ⟨t,ht',v,hv,?_⟩
  intro a j
  exact (mem_filter.1 (mem_boxArrays.1 hb a)).2 j

end TopComb.TopologicalPach
