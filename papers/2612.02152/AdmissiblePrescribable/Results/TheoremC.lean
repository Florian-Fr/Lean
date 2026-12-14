module

public import TopComb.LinAlg.PerlesSigron
public import AdmissiblePrescribable.Results.LowerBound
public import AdmissiblePrescribable.Results.Codim3
public import AdmissiblePrescribable.Decomp.OrderStat

@[expose] public section

/-!
# Theorem C: Theorem 4.2 without the metastable range and without Mabillard–Wagner

**This result is not in the paper.**

`theorem_C`: if `∑ᵢ d̂ᵢ < (r - 1)d`, then for every `N` there is a continuous `F : Δ_N → ℝ^d`
with `F(σ₁) ∩ ⋯ ∩ F(σ_r) = ∅` for all pairwise disjoint faces with `dim σᵢ ≤ dᵢ`. No
`MWInput`, no metastable range, no codimension or prime-power hypothesis, and no `r ≥ 2`.

## Proof

Put `a = k₁ = min dᵢ`. Choose vertex images `p v ∈ ℝ^d` generic (below) and let
`F(x) = ∑_v P_a(x)_v p_v`, with `P_a` the push into the `a`-skeleton (`Decomp/OrderStat.lean`).
Only the following two facts about `F` are used.
* `F` is continuous (`continuous_Pk_apply`).
* For `x ∈ face σ`, `F(x) = ∑_{v ∈ c} μ_v p_v` with `c = supp P_a(x) ⊆ σ`, `#c ≤ a + 1`; and if
  `#σ ≤ a + 1`, then `P_a(x) = x`, so `F(x) = ∑_{v ∈ σ} x_v p_v` with `∑ x_v = 1`.

So a common point `y` of the images of `σ₁, …, σ_r` lies in `aff p(σᵢ)` for the small indices
(`dᵢ = a`) and in `span p(cᵢ)` for the others, with pairwise disjoint `cᵢ` of size `≤ a + 1`.

Homogenize as in `TopComb/LinAlg/PerlesSigron.lean`: `Pᵥ = (1, pᵥ) ∈ ℝ^{d+1}`, `e₀ = (1, 0)`. Then
`(1, y) ∈ span P(cᵢ)` for small and `(1, y) ∈ span P(cᵢ) ⊔ ℝe₀` for big indices. *Cone general
position* (`ConeGP`) bounds the codimension of such an intersection from below by `min (min C₁ d +
C₂) (d + 1)` with `C₁ = ∑_{big} (d - #cᵢ)`, `C₂ = ∑_{small} (d + 1 - #cᵢ)`. Under `∑ d̂ᵢ < (r - 1)d`
this is `d + 1`, so the intersection is `0` and cannot contain `(1, y)`.

`ConeGP` is a lower bound, not an equality as in `LinSGP`; this makes the induction on the number
of points (`coneGP_snoc`) simpler than `linSGP_snoc`: appending a vector `x` to a family either
keeps the dimension of the intersection (if `x` avoids `V' ⊔ U`) or, if `V' ⊔ U = ⊤`, the
codimension is additive and the trivial bound `codim (span P(c) ⊔ G) ≥ codim G - #c` suffices.
-/

noncomputable section

open Finset Module Submodule

namespace AdmissiblePrescribable
open TopComb

namespace ThmC

open StrongGP

variable {n m m' : ℕ}

/-- `e₀ = (1, 0, …, 0)`. -/
def e0 (n : ℕ) : StrongGP.W n := Pi.single 0 1

/-- The extra summand of a family: `ℝe₀` for cone families, `⊥` for affine families. -/
def Gc (n : ℕ) (b : Bool) : Submodule ℝ (StrongGP.W n) := if b then ℝ ∙ e0 n else ⊥

/-- The subspace of the family `c` with flag `b`: `span P(c) ⊔ G b`. -/
def Vc (P : Fin m → StrongGP.W n) (c : Finset (Fin m)) (b : Bool) : Submodule ℝ (StrongGP.W n) :=
  span ℝ (P '' ↑c) ⊔ Gc n b

/-- The expected codimension of a single family. -/
def gc (n : ℕ) (c : Finset (Fin m)) (b : Bool) : ℕ := if b then n - #c else n + 1 - #c

/-- `C₁`: the expected codimension of the cone families. -/
def C1 {ι : Type} (n : ℕ) (A : Finset ι) (c : ι → Finset (Fin m)) (β : ι → Bool) : ℕ :=
  ∑ i ∈ A, if β i then n - #(c i) else 0

/-- `C₂`: the expected codimension of the affine families. -/
def C2 {ι : Type} (n : ℕ) (A : Finset ι) (c : ι → Finset (Fin m)) (β : ι → Bool) : ℕ :=
  ∑ i ∈ A, if β i then 0 else n + 1 - #(c i)

/-- The lower bound `min (min C₁ n + C₂) (n + 1)`. -/
def bound {ι : Type} (n : ℕ) (A : Finset ι) (c : ι → Finset (Fin m)) (β : ι → Bool) : ℕ :=
  min (min (C1 n A c β) n + C2 n A c β) (n + 1)

/-- **Cone general position**: for pairwise disjoint families `c i` (`i ∈ A`) with flags `β i`,
the codimension of `⨅ᵢ (span P(cᵢ) ⊔ G (β i))` is at least `bound`. -/
def ConeGP (P : Fin m → StrongGP.W n) : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (A : Finset ι) (c : ι → Finset (Fin m)) (β : ι → Bool),
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (c i) (c j)) →
    bound n A c β ≤ codim n (A.inf fun i => Vc P (c i) (β i))

/-! ### Elementary facts -/

lemma e0_ne_zero : e0 n ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [e0] at this

lemma finrank_Gc_le (b : Bool) : finrank ℝ (Gc n b) ≤ if b then 1 else 0 := by
  cases b
  · show finrank ℝ (⊥ : Submodule ℝ (StrongGP.W n)) ≤ 0
    rw [finrank_bot]
  · simp only [Gc, ↓reduceIte]
    exact (finrank_span_singleton e0_ne_zero).le

lemma finrank_span_image_le (P : Fin m → StrongGP.W n) (c : Finset (Fin m)) :
    finrank ℝ (span ℝ (P '' ↑c)) ≤ #c := by
  classical
  have : P '' ↑c = ↑(c.image P) := by simp
  rw [this]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- The trivial bound for one family. -/
lemma gc_le_codim_Vc (P : Fin m → StrongGP.W n) (c : Finset (Fin m)) (b : Bool) :
    gc n c b ≤ codim n (Vc P c b) := by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (span ℝ (P '' ↑c)) (Gc n b)
  have h2 := finrank_span_image_le P c
  have h3 := finrank_Gc_le (n := n) b
  unfold gc codim Vc
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega

lemma bound_le (n : ℕ) {ι : Type} (A : Finset ι) (c : ι → Finset (Fin m)) (β : ι → Bool) :
    bound n A c β ≤ n + 1 := min_le_right _ _

lemma eq_bot_of_bound {Z : Submodule ℝ (StrongGP.W n)} (h : n + 1 ≤ codim n Z) : Z = ⊥ := by
  rw [← Submodule.finrank_eq_zero]
  unfold codim at h
  omega

/-! ### Base case -/

lemma coneGP_zero (P : Fin 0 → StrongGP.W n) : ConeGP P := by
  intro ι _ A c β _
  have hc : ∀ i, c i = ∅ := fun i => Finset.eq_empty_of_isEmpty _
  by_cases hs : ∃ i ∈ A, β i = false
  · obtain ⟨i, hi, hb⟩ := hs
    have : A.inf (fun i => Vc P (c i) (β i)) = ⊥ := by
      refine eq_bot_iff.2 ((Finset.inf_le hi).trans ?_)
      simp [Vc, Gc, hb, hc]
    rw [this, codim_bot]
    exact bound_le n A c β
  · push Not at hs
    have hC2 : C2 n A c β = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hs i hi]
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [bound, C1, C2]
    · have hle : A.inf (fun i => Vc P (c i) (β i)) ≤ ℝ ∙ e0 n := by
        refine (Finset.inf_le hi).trans ?_
        have hb : β i = true := by simpa using hs i hi
        simp [Vc, Gc, hb, hc]
      have h1 := Submodule.finrank_mono hle
      have h2 := (finrank_span_singleton (K := ℝ) (e0_ne_zero (n := n))).le
      unfold bound codim
      rw [hC2]
      omega

/-! ### Avoidance -/

/-- A vector with `x₀ = 1` outside finitely many proper subspaces. -/
lemma exists_avoid' {τ : Type} [Finite τ] (Y : τ → Submodule ℝ (StrongGP.W n)) :
    ∃ x : StrongGP.W n, x 0 = 1 ∧ ∀ t, Y t ≠ ⊤ → x ∉ Y t := by
  let Y' : Option τ → Submodule ℝ (StrongGP.W n) := fun o => o.elim (H0 n) Y
  obtain ⟨x, hx⟩ := exists_forall_notMem (fun i : {o // Y' o ≠ ⊤} => Y' i.1) (fun i => i.2)
  have hx0 : x 0 ≠ 0 := fun h => hx ⟨none, H0_ne_top⟩ (mem_H0.2 h)
  refine ⟨(x 0)⁻¹ • x, by simp [hx0], fun t ht hmem => hx ⟨some t, ht⟩ ?_⟩
  have := (Y t).smul_mem (x 0) hmem
  rwa [smul_smul, mul_inv_cancel₀ hx0, one_smul] at this

/-- The finitely many subspaces `V' ⊔ U` that the new vector has to avoid. -/
def Yfam (P : Fin m → StrongGP.W n) (t : (Finset (Fin m) × Bool) × Finset (Finset (Fin m) × Bool)) :
    Submodule ℝ (StrongGP.W n) :=
  Vc P t.1.1 t.1.2 ⊔ t.2.inf fun q => Vc P q.1 q.2

/-! ### Inductive step -/

lemma card_restr_of_notMem {S : Finset (Fin (m + 1))} (h : Fin.last m ∉ S) :
    #(restr S) = #S := by
  have e : S = (restr S).map Fin.castSuccEmb := by
    ext v
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp [h]
    · simp [mem_restr]
  conv_rhs => rw [e]
  rw [card_map]

lemma card_restr_of_mem {S : Finset (Fin (m + 1))} (h : Fin.last m ∈ S) :
    #(restr S) + 1 = #S := by
  have e : S = insert (Fin.last m) ((restr S).map Fin.castSuccEmb) := by
    ext v
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp [h]
    · simp [mem_restr, Fin.castSucc_ne_last]
  conv_rhs => rw [e]
  rw [card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), card_map]

lemma V_snoc_of_notMem (P : Fin m → StrongGP.W n) (x : StrongGP.W n) {S : Finset (Fin (m + 1))}
    (hS : Fin.last m ∉ S) (b : Bool) :
    Vc (Fin.snoc P x : Fin (m + 1) → StrongGP.W n) S b = Vc P (restr S) b := by
  rw [Vc, Vc, span_snoc_of_notMem P x hS]

lemma V_snoc_of_mem (P : Fin m → StrongGP.W n) (x : StrongGP.W n) {S : Finset (Fin (m + 1))}
    (hS : Fin.last m ∈ S) (b : Bool) :
    Vc (Fin.snoc P x : Fin (m + 1) → StrongGP.W n) S b = Vc P (restr S) b ⊔ ℝ ∙ x := by
  rw [Vc, Vc, span_snoc_of_mem P x hS, sup_right_comm]

/-- Arithmetic of the step when `x` avoids `V' ⊔ U`: the bound decreases. -/
lemma bound_snoc_le {ι : Type} [DecidableEq ι] {A : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ A)
    (c : ι → Finset (Fin (m + 1))) (T : ι → Finset (Fin m)) (β : ι → Bool)
    (hT : ∀ i ∈ A.erase i₀, #(T i) = #(c i)) (hT₀ : #(T i₀) + 1 = #(c i₀)) :
    bound n A c β ≤ bound n A T β := by
  have e1 : ∑ i ∈ A.erase i₀, (if β i then n - #(c i) else 0) =
      ∑ i ∈ A.erase i₀, (if β i then n - #(T i) else 0) :=
    sum_congr rfl fun i hi => by rw [hT i hi]
  have e2 : ∑ i ∈ A.erase i₀, (if β i then 0 else n + 1 - #(c i)) =
      ∑ i ∈ A.erase i₀, (if β i then 0 else n + 1 - #(T i)) :=
    sum_congr rfl fun i hi => by rw [hT i hi]
  unfold bound C1 C2
  rw [← add_sum_erase _ _ hi₀, ← add_sum_erase _ _ hi₀, ← add_sum_erase _ _ hi₀,
    ← add_sum_erase _ _ hi₀, e1, e2]
  cases β i₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Arithmetic of the step when `V' ⊔ U = ⊤`: the bound is subadditive. -/
lemma bound_le_add {ι : Type} [DecidableEq ι] {A : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ A)
    (c : ι → Finset (Fin m)) (β : ι → Bool) :
    bound n A c β ≤ gc n (c i₀) (β i₀) + bound n (A.erase i₀) c β := by
  unfold bound C1 C2 gc
  rw [← add_sum_erase _ _ hi₀, ← add_sum_erase _ _ hi₀]
  cases β i₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

lemma bound_congr {ι : Type} {A : Finset ι} (c : ι → Finset (Fin m))
    (T : ι → Finset (Fin m')) (β : ι → Bool) (hT : ∀ i ∈ A, #(T i) = #(c i)) :
    bound n A c β = bound n A T β := by
  have h1 : (∑ i ∈ A, if β i then n - #(c i) else 0) =
      ∑ i ∈ A, if β i then n - #(T i) else 0 := sum_congr rfl fun i hi => by rw [hT i hi]
  have h2 : (∑ i ∈ A, if β i then 0 else n + 1 - #(c i)) =
      ∑ i ∈ A, if β i then 0 else n + 1 - #(T i) := sum_congr rfl fun i hi => by rw [hT i hi]
  unfold bound C1 C2
  rw [h1, h2]

lemma coneGP_snoc {P : Fin m → StrongGP.W n} (hC : ConeGP P) {x : StrongGP.W n}
    (hx : ∀ t, Yfam P t ≠ ⊤ → x ∉ Yfam P t) :
    ConeGP (Fin.snoc P x : Fin (m + 1) → StrongGP.W n) := by
  classical
  intro ι _ A c β hS
  set T : ι → Finset (Fin m) := fun i => restr (c i)
  have hTd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (T i) (T j) := fun i hi j hj hij => by
    simp only [T, Finset.disjoint_left, mem_restr]
    exact fun _ ha hb => Finset.disjoint_left.1 (hS i hi j hj hij) ha hb
  by_cases hlast : ∃ i₀ ∈ A, Fin.last m ∈ c i₀
  · obtain ⟨i₀, hi₀, hl⟩ := hlast
    have hnot : ∀ i ∈ A.erase i₀, Fin.last m ∉ c i := fun i hi h =>
      Finset.disjoint_left.1 (hS i (mem_of_mem_erase hi) i₀ hi₀ (ne_of_mem_erase hi)) h hl
    have hTc : ∀ i ∈ A.erase i₀, #(T i) = #(c i) := fun i hi => card_restr_of_notMem (hnot i hi)
    set V' := Vc P (T i₀) (β i₀)
    set U := (A.erase i₀).inf fun i => Vc P (T i) (β i) with hU
    have hsplit : (A.inf fun i => Vc (Fin.snoc P x : Fin (m + 1) → StrongGP.W n) (c i) (β i)) =
        (V' ⊔ ℝ ∙ x) ⊓ U := by
      rw [← insert_erase hi₀, inf_insert, V_snoc_of_mem P x hl]
      congr 1
      exact Finset.inf_congr rfl fun i hi => V_snoc_of_notMem P x (hnot i hi) _
    have hsplit' : (A.inf fun i => Vc P (T i) (β i)) = V' ⊓ U := by
      rw [← insert_erase hi₀, inf_insert]
    rw [hsplit]
    by_cases htop : V' ⊔ U = ⊤
    · -- codimension is additive
      have hV₁ := gc_le_codim_Vc (Fin.snoc P x : Fin (m + 1) → StrongGP.W n) (c i₀) (β i₀)
      rw [V_snoc_of_mem P x hl] at hV₁
      change gc n (c i₀) (β i₀) ≤ codim n (V' ⊔ ℝ ∙ x) at hV₁
      have hUb : bound n (A.erase i₀) c β ≤ codim n U := by
        rw [bound_congr c T β hTc]
        exact hC ι (A.erase i₀) T β fun i hi j hj hij =>
          hTd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
      have htop' : (V' ⊔ ℝ ∙ x) ⊔ U = ⊤ :=
        eq_top_iff.2 (htop.symm.le.trans (sup_le_sup_right le_sup_left _))
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V' ⊔ ℝ ∙ x) U
      rw [htop', finrank_top, finrank_W] at h1
      have := finrank_le_W (V' ⊔ ℝ ∙ x)
      have := finrank_le_W U
      have hb := bound_le_add (n := n) hi₀ c β
      unfold codim at *
      omega
    · -- `x` avoids `V' ⊔ U`: the dimension of the intersection does not change
      have hxU : x ∉ V' ⊔ U := by
        have : V' ⊔ U = Yfam P ((T i₀, β i₀),
            (A.erase i₀).image fun i => (T i, β i)) := by
          simp only [Yfam, Finset.inf_image]
          rfl
        rw [this] at htop ⊢
        exact hx _ htop
      have hxV : x ∉ V' := fun h => hxU (le_sup_left (b := U) h)
      have h1 := StrongGP.finrank_sup_span_singleton hxV
      have h2 := StrongGP.finrank_sup_span_singleton hxU
      have e : V' ⊔ ℝ ∙ x ⊔ U = V' ⊔ U ⊔ ℝ ∙ x := sup_right_comm _ _ _
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq (V' ⊔ ℝ ∙ x) U
      have h4 := Submodule.finrank_sup_add_finrank_inf_eq V' U
      rw [e, h2, h1] at h3
      have hold := hC ι A T β hTd
      rw [hsplit'] at hold
      have hb := bound_snoc_le (n := n) hi₀ c T β hTc (card_restr_of_mem hl)
      unfold codim at *
      omega
  · push Not at hlast
    have hV : (A.inf fun i => Vc (Fin.snoc P x : Fin (m + 1) → StrongGP.W n) (c i) (β i)) =
        A.inf fun i => Vc P (T i) (β i) :=
      Finset.inf_congr rfl fun i hi => V_snoc_of_notMem P x (hlast i hi) _
    rw [hV, bound_congr c T β fun i hi => card_restr_of_notMem (hlast i hi)]
    exact hC ι A T β hTd

theorem exists_coneGP (n m : ℕ) : ∃ P : Fin m → StrongGP.W n, (∀ j, P j 0 = 1) ∧ ConeGP P := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, coneGP_zero _⟩
  | succ m ih =>
    obtain ⟨P, hP, hC⟩ := ih
    obtain ⟨x, hx0, hx⟩ := exists_avoid' (Yfam P)
    refine ⟨Fin.snoc P x, fun j => ?_, coneGP_snoc hC hx⟩
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [hP, hx0]

/-! ### Back to `ℝ^n` -/

/-- `(1, ∑_{v ∈ c} μ_v p_v) = ∑_{v ∈ c} μ_v (1, p_v) + (1 - ∑_{v ∈ c} μ_v) e₀`. -/
lemma ιA_sum (p : Fin m → Fin n → ℝ) (c : Finset (Fin m)) (μ : Fin m → ℝ) :
    ιA n (∑ v ∈ c, μ v • p v) =
      ∑ v ∈ c, μ v • ιA n (p v) + (1 - ∑ v ∈ c, μ v) • e0 n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [e0, Finset.sum_apply]
  · simp [e0, Finset.sum_apply, Fin.cons_succ]

lemma sum_mem_span (P : Fin m → StrongGP.W n) (c : Finset (Fin m)) (μ : Fin m → ℝ) :
    ∑ v ∈ c, μ v • P v ∈ span ℝ (P '' ↑c) :=
  Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (subset_span ⟨v, hv, rfl⟩)

/-- A linear combination of `p(c)` gives a point of `span P(c) ⊔ ℝe₀`; an affine one a point of
`span P(c)`. -/
lemma ιA_mem_V {P : Fin m → StrongGP.W n} (hP : ∀ j, P j 0 = 1) (c : Finset (Fin m)) (μ : Fin m → ℝ)
    (b : Bool) (hb : b = false → ∑ v ∈ c, μ v = 1) :
    ιA n (∑ v ∈ c, μ v • Fin.tail (P v)) ∈ Vc P c b := by
  have hPι : ∀ v, ιA n (Fin.tail (P v)) = P v := fun v => by
    rw [ιA_apply, ← hP v, Fin.cons_self_tail]
  rw [ιA_sum]
  simp only [hPι]
  cases b
  · rw [hb rfl, sub_self, zero_smul, add_zero]
    exact Submodule.mem_sup_left (sum_mem_span P c μ)
  · exact Submodule.add_mem_sup (sum_mem_span P c μ)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-! ### The map -/

/-- The map of Theorem C: `F(x) = ∑_v P_a(x)_v p_v`. -/
def coneMap {N d : ℕ} (a : ℕ) (p : Fin (N + 1) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) :
    Fin d → ℝ :=
  ∑ v, Pk a x v • p v

theorem continuous_coneMap {N d : ℕ} (a : ℕ) (p : Fin (N + 1) → Fin d → ℝ) :
    Continuous (coneMap a p) :=
  continuous_finsetSum _ fun v _ => (continuous_Pk_apply a v).smul continuous_const

lemma sum_eq_sum_of_supp {N d : ℕ} (z : Fin (N + 1) → ℝ) (p : Fin (N + 1) → Fin d → ℝ)
    {c : Finset (Fin (N + 1))} (hc : supp z ⊆ c) :
    ∑ v, z v • p v = ∑ v ∈ c, z v • p v := by
  refine (Finset.sum_subset (subset_univ c) fun v _ hv => ?_).symm
  have : v ∉ supp z := fun h => hv (hc h)
  rw [mem_supp, not_not] at this
  rw [this, zero_smul]

/-- On a face with at most `a + 1` vertices, `F` is the affine map. -/
lemma coneMap_of_card_le {N d a : ℕ} (p : Fin (N + 1) → Fin d → ℝ) {σ : Finset (Fin (N + 1))}
    (hσ : #σ ≤ a + 1) {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) :
    coneMap a p x = ∑ v ∈ σ, x v • p v ∧ ∑ v ∈ σ, x v = 1 := by
  obtain ⟨⟨hx0, hx1⟩, hxσ⟩ := hx
  have hPk : Pk a x = x := Pk_eq_self hx0 ((card_le_card hxσ).trans hσ)
  refine ⟨?_, ?_⟩
  · rw [coneMap, hPk]
    exact sum_eq_sum_of_supp x p hxσ
  · rw [← hx1]
    refine (Finset.sum_subset (subset_univ σ) fun v _ hv => ?_)
    have : v ∉ supp x := fun h => hv (hxσ h)
    rwa [mem_supp, not_not] at this

/-- On any face, `F` takes values in the span of at most `a + 1` of the face's vertex images. -/
lemma coneMap_mem {N d a : ℕ} (p : Fin (N + 1) → Fin d → ℝ) {σ : Finset (Fin (N + 1))}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) :
    supp (Pk a x) ⊆ σ ∧ #(supp (Pk a x)) ≤ a + 1 ∧
      coneMap a p x = ∑ v ∈ supp (Pk a x), Pk a x v • p v :=
  ⟨supp_Pk_subset.trans hx.2, card_supp_Pk_le, sum_eq_sum_of_supp _ p subset_rfl⟩

end ThmC

open ThmC StrongGP

/-- **Theorem C** (not in the paper): if
`∑ d̂ᵢ < (r - 1)d`, then for every `N` there is a continuous `f : Δ_N → ℝ^d` with
`f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint faces with `dim σᵢ ≤ dᵢ`. No `MWInput`, no
metastable range, no codimension or prime-power hypothesis, no `r ≥ 2`.

Superseded by `Final.theorem_C` (`Results/Final.lean`), the final form. -/
theorem theorem_C {r d : ℕ} {dd : Fin r → ℕ} (hhat : ∑ i, dhat dd i < (r - 1) * d) (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ := by
  classical
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hhat
    · exact h
  set a := k1 dd
  -- `a < d`
  have hra : r * a ≤ ∑ i, dhat dd i := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ univ) => k1_le_dhat dd i
  have had : a < d := by
    by_contra h
    have : r * d ≤ r * a := Nat.mul_le_mul_left r (by omega)
    have : (r - 1) * d ≤ r * d := Nat.mul_le_mul_right d (Nat.sub_le r 1)
    omega
  obtain ⟨P, hP, hC⟩ := exists_coneGP d (N + 1)
  set p : Fin (N + 1) → Fin d → ℝ := fun j => Fin.tail (P j)
  refine ⟨coneMap a p, (continuous_coneMap a p).continuousOn, ?_⟩
  rintro σ ⟨hσ, hdisj⟩ ⟨y, hy⟩
  choose x hx hxy using hy
  -- the families: `σᵢ` for the small indices, `supp P_a(xᵢ)` for the others
  set β : Fin r → Bool := fun i => decide (dd i ≠ a)
  set c : Fin r → Finset (Fin (N + 1)) := fun i => if dd i = a then σ i else supp (Pk a (x i))
  have hcσ : ∀ i, c i ⊆ σ i := fun i => by
    by_cases h : dd i = a
    · simp [c, h]
    · simpa [c, h] using (coneMap_mem (a := a) p (hx i)).1
  have hccard : ∀ i, #(c i) ≤ a + 1 := fun i => by
    by_cases h : dd i = a
    · simpa [c, h] using (hσ i).2
    · simpa [c, h] using (coneMap_mem (a := a) p (hx i)).2.1
  have hmem : ∀ i, ιA d y ∈ Vc P (c i) (β i) := fun i => by
    by_cases h : dd i = a
    · obtain ⟨e1, e2⟩ := coneMap_of_card_le (a := a) p (by have := (hσ i).2; omega) (hx i)
      rw [← hxy i, e1]
      simp only [c, h, ↓reduceIte]
      exact ιA_mem_V hP _ _ _ fun _ => e2
    · rw [← hxy i, (coneMap_mem (a := a) p (hx i)).2.2]
      simp only [c, h, ↓reduceIte]
      exact ιA_mem_V hP _ _ _ fun hb => by simp [β, h] at hb
  -- the bound is `d + 1`
  have hb : d + 1 ≤ bound d univ c β := by
    have hg : ∀ i, d - dhat dd i ≤ gc d (c i) (β i) := fun i => by
      have := hccard i
      by_cases h : dd i = a
      · rw [dhat_of_eq h]
        simp [gc, β, h]
        omega
      · rw [dhat_of_ne h]
        simp [gc, β, h]
        omega
    have hsum : C1 d univ c β + C2 d univ c β = ∑ i, gc d (c i) (β i) := by
      rw [C1, C2, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases β i <;> simp [gc]
    have hdhat : ∀ i, dhat dd i ≤ d := fun i => (dhat_le_succ_k1 dd i).trans had
    have hsub : ∑ i, (d - dhat dd i) + ∑ i, dhat dd i = r * d := by
      rw [← sum_add_distrib]
      simp [fun i => Nat.sub_add_cancel (hdhat i)]
    have h1 : ∑ i, (d - dhat dd i) ≤ ∑ i, gc d (c i) (β i) := sum_le_sum fun i _ => hg i
    have hrd : (r - 1) * d + d = r * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
    -- an affine family exists
    obtain ⟨i₁, hi₁⟩ := exists_eq_k1 hr dd
    have h2 : d - a ≤ C2 d univ c β := by
      refine le_trans ?_ (single_le_sum (f := fun i => if β i then 0 else d + 1 - #(c i))
        (fun _ _ => Nat.zero_le _) (mem_univ i₁))
      have := hccard i₁
      have hb1 : β i₁ = false := by simp [β, hi₁, a]
      show d - a ≤ if β i₁ then 0 else d + 1 - #(c i₁)
      rw [hb1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    unfold bound
    omega
  have hZ := eq_bot_of_bound (hb.trans (hC (Fin r) univ c β fun i _ j _ hij =>
    (hdisj i j hij).mono (hcσ i) (hcσ j)))
  have hy : ℝ ∙ ιA d y ≤ univ.inf fun i => Vc P (c i) (β i) :=
    Finset.le_inf fun i _ => (Submodule.span_singleton_le_iff_mem _ _).2 (hmem i)
  rw [hZ, le_bot_iff, Submodule.span_singleton_eq_bot] at hy
  have := congrFun hy 0
  simp at this

/-- **Theorem 4.2 without `MWInput` and without the range hypothesis** (via Theorem C, which is
not in the paper): for every `N` and every tuple with `∑ d̂ᵢ < (r-1)d`, there is a continuous
`f : Δ_N → ℝ^d` with `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint faces with
`dim σᵢ ≤ dᵢ`.

Superseded by `Final.theorem_4_2` (`Results/Final.lean`), the final form. -/
theorem theorem_4_2_noMW {r d : ℕ} {dd : Fin r → ℕ} (hhat : ∑ i, dhat dd i < (r - 1) * d)
    (N : ℕ) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → ¬ ImagesMeet f σ :=
  theorem_C hhat N

/-- If `∑ d̂ᵢ < (r - 1)d`, then `dd` is not topologically Tverberg prescribable. -/
theorem not_topPrescribable_of_sum_dhat_lt {r d : ℕ} {dd : Fin r → ℕ}
    (hhat : ∑ i, dhat dd i < (r - 1) * d) : ¬ TopPrescribable r d dd := by
  rintro ⟨N, hN⟩
  obtain ⟨f, hf, hno⟩ := theorem_C hhat N
  obtain ⟨σ, hσ, hm⟩ := hN f hf
  exact hno σ hσ hm

/-- If `dd` is admissible but its balanced replacement `d̂` is not, then `dd` is not
topologically Tverberg prescribable. No `MWInput`, `AKSStatement` or range hypothesis. -/
theorem not_topPrescribable_of_not_admissible_dhat {r d : ℕ} {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (h : ¬ Admissible r d (dhat dd)) : ¬ TopPrescribable r d dd :=
  not_topPrescribable_of_sum_dhat_lt (sum_dhat_lt_of_not_admissible hadm h)

/-- **Theorem 1.4 (a)**, the disjunct "`d̂` not admissible", without `MWInput`, `AKSStatement` and
the hypotheses `r ≥ 2`, `d ≥ 5`, `(r+1)dᵢ + 3 ≤ rd` (via Theorem C, not in the paper).

Superseded by `Final.theorem_1_4_a_dhat` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_a_noMW {r d : ℕ} {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (h : ¬ Admissible r d (dhat dd)) : ¬ TopPrescribable r d dd :=
  not_topPrescribable_of_not_admissible_dhat hadm h

/-- **Theorem 1.2 (ii.a)**, the disjunct "`d̂` not admissible", without `MWInput`, `AKSStatement`
and the range hypothesis (via Theorem C, not in the paper).

Superseded by `Final.theorem_1_2_ii_a_dhat` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_a_noMW {r d : ℕ} {dd : Fin r → ℕ} (hadm : Admissible r d dd)
    (h : ¬ Admissible r d (dhat dd)) : ¬ TopPrescribable r d dd :=
  not_topPrescribable_of_not_admissible_dhat hadm h

end AdmissiblePrescribable

end
