module

public import AdmissiblePrescribable.PL.Moves
public import AdmissiblePrescribable.Results.Codim3

@[expose] public section

/-!
# Codimension 2: Theorems 7.1, 7.2, 1.6 (b), 1.4 (b), 1.2 (ii.b)

* `theorem_7_1`: for `r ≥ 2`, `d₁ ≤ ⋯ ≤ d_r ≤ d - 2`, `d_r ≥ 3` and `∑ dᵢ = (r-1)d`, a complex
  `K` admits a continuous `f : |K| → ℝ^d` with `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint
  faces with `dim σᵢ = dᵢ` iff there is an `𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`.
  * (1) ⇒ (2) (`exists_srMap_of_noCoincidenceEq`) needs only `PLApproxInput`: the condition is
    open (`exists_pos_noCoincidenceEq_of_near`), so a general-position approximation keeps it,
    and the test map of the approximation is nonzero.
  * (2) ⇒ (1) (`exists_noCoincidence_of_srMap`) gives `dim σᵢ ≤ dᵢ`. Restrict to the
    `d_r`-skeleton (`PiK_skel`), take a general-position map, then `ObstructionInput`,
    `corollary_5_2` (`FingerMove`) and `exists_noCoincidence_of_phi_eq_zero`
    (`GlobalDisjunction`), and extend back to `|K|` (`exists_continuous_extension`).
* `theorem_1_6_b`: Theorem 1.6 (b), the same with `2 ≤ dᵢ`, `d ≥ 5` and `dim σᵢ ≤ dᵢ`.
* `theorem_7_2`: for unbalanced such tuples every `K` admits such an `f` (Theorem 3.1 gives the
  `𝔖_r`-map); `theorem_7_2_of_not_isPrimePow`: also for balanced tuples if `r` is not a prime
  power (`AKSInput`).
* `theorem_1_4_b`, `theorem_1_2_ii_b`: failure of the topological AP-conjecture in this range when
  the balanced replacement is not admissible or `r` is not a prime power;
  `not_topAPConjecture_of_codim2_3_8`: the instance `r = 3`, `d = 8`, `(4, 6, 6)`, outside the
  codimension-3 range of Theorem 1.4 (a).

The paper's `⌊d/2⌋ ≤ d₁` (in Theorems 7.1 and 7.2) is not assumed; see the remark after
[paper, Thm. 7.1] and `PL/Moves.lean`. `FingerMove` and `GlobalDisjunction` are the paper's own
Lemma 5.1 and Theorem 6.1. They enter here as hypotheses, like `PLApproxInput` and
`ObstructionInput`. All four are proved (`fingerMove_unconditional`, `Final.theorem_6_1`,
`plApproxInput`, `obstructionInput`). `Results/Codim2Cited.lean` derives Lemma 5.1 and
Theorem 6.1 from the inputs `Codim2Inputs`, and `Results/Final.lean` states the final forms.
-/

noncomputable section

open Finset Filter Topology

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-! ### Faces and the space of a complex -/

theorem isClosed_face (σ : Finset (Fin (N + 1))) : IsClosed (face σ) := by
  have h : face σ = Simplex N ∩ ⋂ v, ⋂ (_ : v ∉ σ), {x : Fin (N + 1) → ℝ | x v = 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨hx, fun v hv => notMem_supp.1 fun h => hv (hs h)⟩
    · rintro ⟨hx, h0⟩
      exact ⟨hx, fun v hv => Classical.byContradiction fun h => mem_supp.1 hv (h0 v h)⟩
  rw [h]
  exact (isClosed_Simplex N).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const)

theorem isCompact_Simplex (N : ℕ) : IsCompact (Simplex N) :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_Simplex N) fun _ hx v _ => ⟨hx.1 v, Simplex_le_one hx v⟩

theorem isCompact_face (σ : Finset (Fin (N + 1))) : IsCompact (face σ) :=
  (isCompact_Simplex N).of_isClosed_subset (isClosed_face σ) (face_subset_Simplex σ)

theorem face_nonempty {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) : (face σ).Nonempty := by
  obtain ⟨v, hv⟩ := hσ
  exact ⟨vertex v, vertex_mem_Simplex v, by rw [supp_vertex]; exact singleton_subset_iff.2 hv⟩

theorem Cx.face_subset_space (K : Cx N) {σ : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces) :
    face σ ⊆ K.space := fun _ hx =>
  ⟨hx.1.1, hx.1.2, K.down_closed σ hσ _ hx.2 (supp_nonempty_of_mem_Simplex hx.1)⟩

theorem Cx.space_eq_biUnion (K : Cx N) : K.space = ⋃ σ ∈ K.faces, face σ := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    exact ⟨supp x, hx.2.2, ⟨hx.1, hx.2.1⟩, subset_rfl⟩
  · rintro ⟨σ, hσ, hx⟩
    exact K.face_subset_space hσ hx

theorem Cx.isClosed_space (K : Cx N) : IsClosed K.space := by
  rw [K.space_eq_biUnion]
  exact (Set.toFinite K.faces).isClosed_biUnion fun σ _ => isClosed_face σ

/-- A map continuous on a closed set `A ⊆ ℝ^{N+1}` agrees on `A` with a continuous map
`ℝ^{N+1} → ℝ^d` (Tietze). -/
theorem exists_continuous_extension {A : Set (Fin (N + 1) → ℝ)} (hA : IsClosed A)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f A) :
    ∃ F : (Fin (N + 1) → ℝ) → Fin d → ℝ, Continuous F ∧ Set.EqOn F f A := by
  let F : C(A, Fin d → ℝ) := ⟨A.domRestrict f, hf.domRestrict⟩
  obtain ⟨g, hg⟩ := F.exists_restrict_eq hA
  exact ⟨g, g.continuous, fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩⟩

/-! ### Skeleta -/

/-- The `k`-skeleton `sk_k(K)`: the faces of `K` of dimension `≤ k`. -/
def Cx.skel (K : Cx N) (k : ℕ) : Cx N where
  faces := {σ | σ ∈ K.faces ∧ #σ ≤ k + 1}
  nonempty_of_mem σ h := K.nonempty_of_mem σ h.1
  down_closed σ h τ hτ hne := ⟨K.down_closed σ h.1 τ hτ hne, (card_le_card hτ).trans h.2⟩

/-- `Π_r^{d₁,…,d_r}(sk_k K) = Π_r^{d₁,…,d_r}(K)` if all `dᵢ ≤ k` [paper, proof of Thm. 7.1]. -/
theorem PiK_skel (K : Cx N) {dd : Fin r → ℕ} {k : ℕ} (hk : ∀ i, dd i ≤ k) :
    PiK (K.skel k) dd = PiK K dd := by
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    exact ⟨hx, fun i => (hK i).1⟩
  · rintro ⟨hx, hK⟩
    obtain ⟨π, hπ⟩ := hx.2.2
    exact ⟨hx, fun i => ⟨hK i, (hπ i).trans (Nat.add_le_add_right (hk (π i)) 1)⟩⟩

/-! ### The condition of Theorem 7.1 (1) is open -/

/-- [paper, proof of Thm. 7.1, (⇒)]: if `f` is continuous on `|K|` and has no coincidences on
the top cells `IsExactCell K dd σ`, then neither has any map uniformly `δ`-close to `f` on `|K|`,
for some `δ > 0`. On each of the finitely many compact products `σ₁ × ⋯ × σ_r`, the spread
`∑ᵢⱼ ‖f xᵢ - f xⱼ‖` has a positive minimum. -/
theorem exists_pos_noCoincidenceEq_of_near {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space)
    (hno : NoCoincidenceEq K dd f) :
    ∃ δ > 0, ∀ g : (Fin (N + 1) → ℝ) → Fin d → ℝ,
      (∀ x ∈ K.space, ‖g x - f x‖ < δ) → NoCoincidenceEq K dd g := by
  have hσ : ∀ σ : Fin r → Finset (Fin (N + 1)), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsExactCell K dd σ → ∀ g : (Fin (N + 1) → ℝ) → Fin d → ℝ,
        (∀ x ∈ K.space, ‖g x - f x‖ < δ) → ¬ ImagesMeet g σ := by
    intro σ
    by_cases hex : IsExactCell K dd σ
    swap
    · exact Eventually.of_forall fun _ h => absurd h hex
    let C : Set (Fin r → Fin (N + 1) → ℝ) := Set.univ.pi fun i => face (σ i)
    have hC : IsCompact C := isCompact_univ_pi fun i => isCompact_face (σ i)
    have hCK : ∀ x ∈ C, ∀ i, x i ∈ K.space := fun x hx i =>
      K.face_subset_space (hex.1 i) (hx i (Set.mem_univ i))
    let s : (Fin r → Fin (N + 1) → ℝ) → ℝ := fun x => ∑ i, ∑ j, ‖f (x i) - f (x j)‖
    have hfi : ∀ i, ContinuousOn (fun x : Fin r → Fin (N + 1) → ℝ => f (x i)) C := fun i =>
      hf.comp (continuous_apply i).continuousOn fun x hx => hCK x hx i
    have hs : ContinuousOn s C := continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hfi i).sub (hfi j)).norm
    have hCne : C.Nonempty :=
      Set.univ_pi_nonempty_iff.2 fun i => face_nonempty (K.nonempty_of_mem _ (hex.1 i))
    obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hCne hs
    have hpos : 0 < s x₀ := by
      rcases (show 0 ≤ s x₀ from sum_nonneg fun i _ => sum_nonneg fun j _ =>
        norm_nonneg _).lt_or_eq with h | h
      · exact h
      exfalso
      apply hno σ hex
      rw [imagesMeet_iff_interPts_nonempty]
      refine ⟨x₀, fun i => hx₀ i (Set.mem_univ i), fun i j => ?_⟩
      have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ =>
        norm_nonneg _).1 h.symm i (mem_univ i)
      have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg _).1 h1 j (mem_univ j)
      exact sub_eq_zero.1 (norm_eq_zero.1 h2)
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        exact absurd ⟨0, fun i => i.elim0⟩ (hno σ hex)
      · exact h
    have hrr : (0 : ℝ) < 2 * r * r := by
      have : (0 : ℝ) < r := Nat.cast_pos.2 hr
      positivity
    have hc : (0 : ℝ) < s x₀ / (2 * r * r) := div_pos hpos hrr
    filter_upwards [Ioo_mem_nhdsGT hc] with δ hδ _ g hg hm
    rw [imagesMeet_iff_interPts_nonempty] at hm
    obtain ⟨x, hxσ, hgx⟩ := hm
    have hxC : x ∈ C := fun i _ => hxσ i
    have hterm : ∀ i j, ‖f (x i) - f (x j)‖ < 2 * δ := fun i j => by
      have h1 := hg (x i) (hCK x hxC i)
      have h2 := hg (x j) (hCK x hxC j)
      calc ‖f (x i) - f (x j)‖ ≤ ‖f (x i) - g (x i)‖ + ‖g (x i) - f (x j)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖g (x i) - f (x i)‖ + ‖g (x j) - f (x j)‖ := by rw [norm_sub_rev, hgx i j]
        _ < δ + δ := add_lt_add h1 h2
        _ = 2 * δ := by ring
    have hlt : s x < s x₀ := by
      have hne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩
      calc s x < ∑ _i : Fin r, ∑ _j : Fin r, 2 * δ :=
            sum_lt_sum_of_nonempty hne fun i _ => sum_lt_sum_of_nonempty hne fun j _ => hterm i j
        _ = 2 * r * r * δ := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ < s x₀ := (lt_div_iff₀' hrr).1 hδ.2
    exact absurd (hmin hxC) (not_le.2 hlt)
  obtain ⟨δ, hδ, hδpos⟩ := ((eventually_all.2 hσ).and eventually_mem_nhdsWithin).exists
  exact ⟨δ, hδpos, fun g hg σ hex => hδ σ hex g hg⟩

/-! ### Theorem 7.1 -/

/-- **Theorem 7.1, (1) ⇒ (2)** [paper]: if `f : |K| → ℝ^d` is continuous with
`f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for pairwise disjoint faces with `dim σᵢ = dᵢ`, then there is an
`𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`. A general-position approximation keeps the open
condition, has no coincidences on the cells of dimension `< (r-1)d`, and so its test map works.
Only `PLApproxInput` is needed. -/
theorem exists_srMap_of_noCoincidenceEq (pl : PLApproxInput r d) (hr : 2 ≤ r)
    {dd : Fin r → ℕ} (hdd : ∀ i, dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space)
    (hno : NoCoincidenceEq K dd f) :
    ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g := by
  obtain ⟨δ, hδ, hnear⟩ := exists_pos_noCoincidenceEq_of_near hf hno
  obtain ⟨g, hg, -, hgf⟩ := pl dd hr hdd N K f hf δ hδ
  have hno' := hnear g hgf
  refine exists_srMap_of_noCoincidence K dd hg.continuousOn fun σ hσ hK hm => ?_
  rcases hσ.prodDim_lt_or_isExactCell hK hsum with hlt | hex
  · rw [imagesMeet_iff_interPts_nonempty, hg.interPts_eq_empty (hσ.isPiCell hK) hlt] at hm
    exact Set.not_nonempty_empty hm
  · exact hno' σ hex hm

/-- **Theorem 7.1, (2) ⇒ (1)** [paper], with `dim σᵢ ≤ dᵢ` as at the end of the paper's proof:
an `𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})` yields a continuous `f : |K| → ℝ^d` with
`f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint faces with `dim σᵢ ≤ dᵢ`. -/
theorem exists_noCoincidence_of_srMap_at (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (fm : FingerMove r d) {dd : Fin r → ℕ} (gd : GlobalDisjunctionAt r d dd) (hr : 2 ≤ r)
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  have hd : 2 ≤ d := by have := hdd ⟨0, by omega⟩; omega
  have hdd' : ∀ i, dd i ≤ d := fun i => by have := hdd i; omega
  -- reduce to the `d_r`-skeleton
  let last : Fin r := ⟨r - 1, by omega⟩
  have hk : ∀ i, dd i ≤ dd last := fun i => hmono (Fin.le_def.2 (Nat.le_sub_one_of_lt i.isLt))
  let K' := K.skel (dd last)
  have hK' : ∀ σ ∈ K'.faces, ∃ i, #σ ≤ dd i + 1 := fun σ hσ => ⟨last, hσ.2⟩
  have hg' : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K' dd) (SW r d) g := by
    rw [PiK_skel K hk]
    exact hg
  -- general position, obstruction theory, finger moves, global disjunction
  obtain ⟨f₁, hf₁, hf₁s, -⟩ := pl dd hr hdd' N K' (fun _ => 0) continuousOn_const 1 one_pos
  have hφ := ob dd hr hd hdd' hsum N K' hg' f₁ hf₁
  obtain ⟨f₂, hf₂, hf₂s, hφ₂⟩ := corollary_5_2 fm hr hmono hdd hsum hK' hf₁ hf₁s hφ
  obtain ⟨f₃, hf₃, -, hno₃⟩ := exists_noCoincidence_of_phi_eq_zero_at gd hsum hK' hf₂ hf₂s hφ₂
  -- extend from `|sk K|` to `|K|`
  obtain ⟨F, hF, hFf⟩ := exists_continuous_extension K'.isClosed_space hf₃.continuousOn
  have hσK' : ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ → (∀ i, σ i ∈ K.faces) →
      ∀ i, σ i ∈ K'.faces := fun σ hσ hK i =>
    ⟨hK i, (hσ.1 i).2.trans (Nat.add_le_add_right (hk i) 1)⟩
  refine ⟨F, hF.continuousOn, fun σ hσ hK hm => hno₃ σ hσ (hσK' σ hσ hK) ?_⟩
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy i
  exact ⟨x, hx, (hFf (K'.face_subset_space (hσK' σ hσ hK i) hx)).symm⟩

/-- **Theorem 7.1, (2) ⇒ (1)**, from `GlobalDisjunction` (`exists_noCoincidence_of_srMap_at`, which
uses Theorem 6.1 only for `dd`). -/
theorem exists_noCoincidence_of_srMap (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (fm : FingerMove r d) (gd : GlobalDisjunction r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  exists_noCoincidence_of_srMap_at pl ob fm
    (gd.at hr ((five_le_iff_exists_three_le hr hdd hsum).2 h3) hmono hdd h3 hsum) hr hmono hdd
    hsum K hg

/-- **Theorem 7.1** (sufficiency of the deleted product criterion) [paper]: let `r ≥ 2` and
`d₁ ≤ ⋯ ≤ d_r ≤ d - 2` with `d_r ≥ 3` and `∑ dᵢ = (r-1)d`. A complex `K` admits a continuous
`f : |K| → ℝ^d` with `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint faces with `dim σᵢ = dᵢ`
iff there is an `𝔖_r`-map `Π_r^{d₁,…,d_r}(K) → S(W_r^{⊕d})`. The paper also assumes
`⌊d/2⌋ ≤ d₁`, which is not needed (remark after Thm. 7.1).

Superseded by `Final.theorem_7_1` (`Results/Final.lean`), the final form. -/
theorem theorem_7_1 (pl : PLApproxInput r d) (ob : ObstructionInput r d) (fm : FingerMove r d)
    (gd : GlobalDisjunction r d) (hr : 2 ≤ r) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidenceEq K dd f) ↔
      ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g := by
  constructor
  · rintro ⟨f, hf, hno⟩
    exact exists_srMap_of_noCoincidenceEq pl hr (fun i => by have := hdd i; omega) hsum K hf hno
  · intro hg
    obtain ⟨f, hf, hno⟩ := exists_noCoincidence_of_srMap pl ob fm gd hr hmono hdd h3 hsum K hg
    exact ⟨f, hf, hno.noCoincidenceEq⟩

/-- **Theorem 1.6 (b)** [paper]: the sufficiency of the deleted product criterion for `r ≥ 2`,
`d ≥ 5`, `2 ≤ d₁ ≤ ⋯ ≤ d_r ≤ d - 2` and `∑ dᵢ = (r-1)d`, with `dim σᵢ ≤ dᵢ`. The "if" direction
(from `f` to the `𝔖_r`-map) needs no hypotheses (`exists_srMap_of_noCoincidence`).

Superseded by `Final.theorem_1_6_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_6_b (pl : PLApproxInput r d) (ob : ObstructionInput r d) (fm : FingerMove r d)
    (gd : GlobalDisjunction r d) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    (∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
        IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) ↔
      ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  have hdd' : ∀ i, dd i + 2 ≤ d := fun i => (hdd i).2
  constructor
  · exact exists_noCoincidence_of_srMap pl ob fm gd hr hmono hdd'
      ((five_le_iff_exists_three_le hr hdd' hsum).1 hd) hsum K
  · rintro ⟨f, hf, hno⟩
    exact exists_srMap_of_noCoincidence K dd hf hno

/-! ### Theorem 7.2 -/

/-- **Theorem 7.2** (improved counterexamples) [paper]: let `r ≥ 2` and `d₁ ≤ ⋯ ≤ d_r ≤ d - 2` with
`d_r ≥ 3` and `∑ dᵢ = (r-1)d`, unbalanced. Then every complex `K` admits a continuous
`f : |K| → ℝ^d` with `f(σ₁) ∩ ⋯ ∩ f(σ_r) = ∅` for all pairwise disjoint faces with
`dim σᵢ ≤ dᵢ`. By Theorem 3.1 (`∑ d̂ᵢ < ∑ dᵢ = (r-1)d`) and Theorem 7.1. The paper also assumes
`⌊d/2⌋ ≤ d₁`, which is not needed.

Superseded by `Final.theorem_7_2` (`Results/Final.lean`), the final form. -/
theorem theorem_7_2 (pl : PLApproxInput r d) (ob : ObstructionInput r d) (fm : FingerMove r d)
    (gd : GlobalDisjunction r d) (hr : 2 ≤ r) {dd : Fin r → ℕ} (hmono : Monotone dd)
    (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d)
    (hunb : ¬ Balanced dd) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f :=
  exists_noCoincidence_of_srMap pl ob fm gd hr hmono hdd h3 hsum K
    (theorem_3_1_cx hr (hsum ▸ sum_dhat_lt_of_not_balanced hunb) K)

/-- [paper, remark after Thm. 7.2]: if `r` is not a prime power, the conclusion of Theorem 7.2
holds without assuming `dd` unbalanced; the `𝔖_r`-map comes from `AKSInput` (the paper cites
Özaydin).

Superseded by `Final.theorem_7_2_of_not_isPrimePow` (`Results/Final.lean`), the final form. -/
theorem theorem_7_2_of_not_isPrimePow (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (fm : FingerMove r d) (gd : GlobalDisjunction r d) (aks : AKSInput r) (hr : 2 ≤ r)
    (hnpp : ¬ IsPrimePow r) {dd : Fin r → ℕ} (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d)
    (h3 : ∃ i, 3 ≤ dd i) (hsum : ∑ i, dd i = (r - 1) * d) (K : Cx N) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  have hd : 5 ≤ d := (five_le_iff_exists_three_le hr hdd hsum).2 h3
  exact exists_noCoincidence_of_srMap pl ob fm gd hr hmono hdd h3 hsum K
    (exists_srMap_PiK_SW hr (by omega) (Or.inr hnpp) aks K)

/-! ### Failure of the topological AP-conjecture in codimension 2 -/

/-- The codimension-2 counterexample step: if `Π_{N,r}^{d₁,…,d_r} → S(W_r^{⊕d})` has an
`𝔖_r`-map for every `N`, then `dd` is not topologically Tverberg prescribable (Theorem 7.1 for
`K = Δ_N`), using Theorem 6.1 only for `dd`. -/
theorem not_topPrescribable_of_srMap_at (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (fm : FingerMove r d) {dd : Fin r → ℕ} (gd : GlobalDisjunctionAt r d dd) (hr : 2 ≤ r)
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hg : ∀ N : ℕ, ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) g) :
    ¬ TopPrescribable r d dd := by
  rintro ⟨N, hN⟩
  obtain ⟨f, hf, hno⟩ := exists_noCoincidence_of_srMap_at pl ob fm gd hr hmono hdd hsum
    (Cx.full N) (by rw [PiK_full]; exact hg N)
  obtain ⟨σ, hσ, hm⟩ := hN f (by rwa [Cx.full_space] at hf)
  exact hno σ hσ (fun i => (hσ.1 i).1) hm

/-- The codimension-2 counterexample step from `GlobalDisjunction`
(`not_topPrescribable_of_srMap_at`). -/
theorem not_topPrescribable_of_srMap_codim2 (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (fm : FingerMove r d) (gd : GlobalDisjunction r d) (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d)
    (hg : ∀ N : ℕ, ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiSet r N dd) (SW r d) g) :
    ¬ TopPrescribable r d dd :=
  not_topPrescribable_of_srMap_at pl ob fm
    (gd.at hr ((five_le_iff_exists_three_le hr hdd hsum).2 h3) hmono hdd h3 hsum) hr hmono hdd
    hsum hg

/-- **Theorem 1.4 (b)** [paper] for one tuple `dd`, using Theorem 6.1 only for `dd`
(`GlobalDisjunctionAt`).

Superseded by `Final.theorem_1_4_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_b_at (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (fm : FingerMove r d) {dd : Fin r → ℕ} (gd : GlobalDisjunctionAt r d dd) (aks : AKSInput r)
    (hr : 2 ≤ r) (hd : 3 ≤ d) (hadm : Admissible r d dd) (hrange : ∀ i, dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd := by
  have h' : ∑ i, dhat dd i < (r - 1) * d ∨ ¬ IsPrimePow r :=
    h.symm.imp_left (sum_dhat_lt_of_not_admissible hadm)
  exact not_topPrescribable_of_srMap_at pl ob fm gd hr hadm.1 hrange hsum fun N =>
    exists_srMap_PiSet_SW (N := N) hr hd h' aks

/-- **Theorem 1.4 (b)** [paper]: let `r ≥ 2`, `d ≥ 5`, and `dd` admissible with
`⌊d/2⌋ ≤ d₁ ≤ ⋯ ≤ d_r ≤ d - 2` and `∑ dᵢ = (r-1)d`. If `r` is not a prime power or the balanced
replacement `d̂` is not admissible, then `dd` is not topologically Tverberg prescribable.

Superseded by `Final.theorem_1_4_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_4_b (pl : PLApproxInput r d) (ob : ObstructionInput r d) (fm : FingerMove r d)
    (gd : GlobalDisjunction r d) (aks : AKSInput r) (hr : 2 ≤ r) (hd : 5 ≤ d) {dd : Fin r → ℕ}
    (hadm : Admissible r d dd) (hrange : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (h : ¬ IsPrimePow r ∨ ¬ Admissible r d (dhat dd)) :
    ¬ TopPrescribable r d dd :=
  theorem_1_4_b_at pl ob fm
    (gd.at hr hd hadm.1 hrange ((five_le_iff_exists_three_le hr hrange hsum).1 hd) hsum) aks hr
    (by omega) hadm hrange hsum h

/-- **Theorem 1.2 (ii.b)** [paper]: for an admissible tuple with `2 ≤ dᵢ ≤ d - 2` and
`∑ dᵢ = (r-1)d`, the topological AP-conjecture fails if the balanced replacement is not admissible
or `r` is not a prime power. (For `d ≤ 4` the only such tuple is `r = 2`, `d = 4`, `(2, 2)`, which
is balanced with `r` prime, so then there is nothing to prove.)

Superseded by `Final.theorem_1_2_ii_b` (`Results/Final.lean`), the final form. -/
theorem theorem_1_2_ii_b (pl : PLApproxInput r d) (ob : ObstructionInput r d)
    (fm : FingerMove r d) (gd : GlobalDisjunction r d) (aks : AKSInput r) (hr : 2 ≤ r)
    {dd : Fin r → ℕ} (hadm : Admissible r d dd) (hrange : ∀ i, 2 ≤ dd i ∧ dd i + 2 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (h : ¬ Admissible r d (dhat dd) ∨ ¬ IsPrimePow r) :
    ¬ TopPrescribable r d dd := by
  by_cases hd : 5 ≤ d
  · exact theorem_1_4_b pl ob fm gd aks hr hd hadm (fun i => (hrange i).2) hsum h.symm
  exfalso
  have h0 := hrange ⟨0, by omega⟩
  have hdd2 : ∀ i, dd i = 2 := fun i => by have := hrange i; omega
  have hbal : Balanced dd := fun i j => by rw [hdd2 i, hdd2 j]; omega
  have hr2 : r = 2 := by
    have hs : ∑ i, dd i = 2 * r := by simp [hdd2, mul_comm]
    have hd4 : d = 4 := by omega
    rw [hs, hd4] at hsum
    omega
  rcases h with h | h
  · rw [show dhat dd = dd from funext (dhat_eq_self_of_balanced hbal)] at h
    exact h hadm
  · exact h (hr2 ▸ Nat.prime_two.isPrimePow)

/-- An improved counterexample outside the codimension-3 range of Theorem 1.4 (a): `r = 3`,
`d = 8`, `(4, 6, 6)` is admissible with `∑ dᵢ = 16 = (r-1)d` and `d₃ = 6 > (rd-3)/(r+1) = 21/4`;
its balanced replacement `(4, 5, 5)` has sum `14 < 16`. Given Lemma 5.1 and Theorem 6.1 for
`(r, d) = (3, 8)` and the inputs of Theorem 7.1, the topological AP-conjecture fails.

Superseded by `Final.not_topAPConjecture_3_8` (`Results/Final.lean`), the final form. -/
theorem not_topAPConjecture_of_codim2_3_8 (pl : PLApproxInput 3 8) (ob : ObstructionInput 3 8)
    (fm : FingerMove 3 8) (gd : GlobalDisjunction 3 8) : ¬ TopAPConjecture := by
  intro hconj
  have hmono : Monotone (![4, 6, 6] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hadm : Admissible 3 8 ![4, 6, 6] :=
    ⟨hmono, by decide, by simp [Fin.sum_univ_three]⟩
  have hk1 : k1 (![4, 6, 6] : Fin 3 → ℕ) = 4 := (k1_eq_of_monotone hmono (by norm_num)).trans rfl
  have hnot : ¬ Admissible 3 8 (dhat ![4, 6, 6]) := fun h => by
    have := h.2.2
    simp [Fin.sum_univ_three, dhat, hk1] at this
  have aks : AKSInput 3 := fun _ h => absurd Nat.prime_three.isPrimePow h
  exact theorem_1_2_ii_b pl ob fm gd aks (by norm_num) hadm (by decide)
    (by simp [Fin.sum_univ_three]) (Or.inl hnot) (hconj 3 8 _ (by norm_num) (by norm_num) hadm)

end AdmissiblePrescribable

end
