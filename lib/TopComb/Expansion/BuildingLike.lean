module

public import TopComb.Expansion.Averaging
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Expansion of building-like complexes

Let `S` be a finite pure complex with facets of `r` vertices, and `G` a finite group of
automorphisms that is transitive on the facets. Suppose that for the elements `s` of a finite
`G`-set and the faces `τ` there are subcomplexes `B s τ ∋ τ`, compatible with `G` and increasing in
`τ`, without reduced cohomology in the degree of `τ`. If `B s τ` contains at most `a` faces of each
orbit of faces with `n + 1` vertices, for all faces `τ` with `n` vertices, then `S` is a coboundary
expander in degree `n - 1` with constant `1 / (C(r, n + 1) a)`, for the norm that weights a face by
the number of facets containing it, divided so that the faces of each dimension have total weight
`1` (`topNorm`). This is Theorem 1.3 of A. Lubotzky, R. Meshulam, S. Mozes, *Expansion of
building-like complexes* (arXiv:1407.6303), after M. Gromov (2010).

* `exists_contraction`: acyclic carriers give contractions with `c τ ⊆ B τ`;
* `isExpanding_of_acyclicCarriers`: the theorem.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.Expansion

/-! ### Contractions from acyclic carriers -/

section Carrier

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem evalTwo_eq_sum_support (φ : Finset α → ZMod 2) (c : Finset α →₀ ZMod 2) :
    evalTwo φ c = ∑ s ∈ c.support, φ s := by
  rw [evalTwo, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [h _ (Finsupp.mem_support_iff.1 hs), one_smul]

theorem eq_zero_of_evalTwo {c : Finset α →₀ ZMod 2} (h : ∀ φ, evalTwo φ c = 0) : c = 0 := by
  ext s
  have h1 := h fun t => if t = s then 1 else 0
  rw [evalTwo_eq_sum_support, Finset.sum_ite_eq'] at h1
  by_contra h2
  rw [ite_eq_left (Finsupp.mem_support_iff.2 h2)] at h1
  exact one_ne_zero h1

/-- A chain with coefficients `ℤ/2` on the faces of `B` with `m` vertices that is a cycle is the
boundary of a chain on the faces of `B` with `m + 1` vertices, if the cohomology vanishes.
Boundaries are expressed by evaluation of coboundaries. -/
theorem exists_filling {B : Set (Finset α)} {m : ℕ} (hB : CohomologyVanishes B m)
    {z : Finset α →₀ ZMod 2} (hz : ∀ s ∈ z.support, s ∈ B ∧ #s = m)
    (hcyc : ∀ φ, evalTwo (cobdTwo φ) z = 0) :
    ∃ y : Finset α →₀ ZMod 2, (∀ s ∈ y.support, s ∈ B ∧ #s = m + 1) ∧
      ∀ φ, evalTwo (cobdTwo φ) y = evalTwo φ z := by
  rcases m with _ | m
  · -- the empty face is the boundary of a vertex
    by_cases hz0 : z = 0
    · exact ⟨0, by simp, fun φ => by simp [hz0]⟩
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 hz0
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (hz s hs).2
    have hsupp : z.support = {∅} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hs, fun t ht => Finset.card_eq_zero.1 (hz t ht).2⟩
    obtain ⟨v, hv⟩ : ∃ v, {v} ∈ B := by
      by_contra! h
      obtain ⟨ψ, hψ⟩ := hB (fun _ => 1) fun t ht hc => by
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
        exact absurd ht (h v)
      have := hψ ∅ (hz ∅ hs).1 rfl
      simp [cobdTwo_apply] at this
    refine ⟨Finsupp.single {v} 1, fun s hs => ?_, fun φ => ?_⟩
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
      exact ⟨hv, Finset.card_singleton v⟩
    · rw [evalTwo_eq_sum_support φ z, hsupp, evalTwo_single, cobdTwo_apply]
      simp
  · classical
    rename_i inst
    let o : LinearOrder α := linearOrderOfSTO WellOrderingRel
    obtain rfl : inst = o.toDecidableEq := Subsingleton.elim _ _
    obtain ⟨y, hy, hyz⟩ := (cohomologyVanishes_iff_hZero B m).1 hB z
      ((Finsupp.mem_supported _ _).2 fun s hs => hz s hs)
      (eq_zero_of_evalTwo fun φ => by rw [evalTwo_bd]; exact hcyc φ)
    exact ⟨y, fun s hs => (Finsupp.mem_supported _ _).1 hy hs,
      fun φ => by rw [← evalTwo_bd, hyz]⟩

/-- **Contractions from acyclic carriers** (compare Proposition 2.1 of arXiv:1407.6303). Let `B τ`,
for the faces `τ` of `S` with at most `n` vertices, be sets of faces of `S` that contain `τ`,
increase with `τ`, and have no cohomology in the degree of `τ`. Then there are sets `c τ` of faces
of `B τ` that form a contraction on the faces with `m` vertices, for all `m ≤ n`. A contraction
without carriers, over every commutative ring, is `TopComb.exists_contraction`. -/
theorem exists_contraction {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {n : ℕ}
    (B : Finset α → Set (Finset α)) (hmem : ∀ τ ∈ S, #τ ≤ n → τ ∈ B τ)
    (hmono : ∀ τ ∈ S, #τ ≤ n → ∀ σ ⊆ τ, B σ ⊆ B τ)
    (hac : ∀ τ ∈ S, #τ ≤ n → CohomologyVanishes (B τ) #τ) :
    ∃ c : Finset α → Finset (Finset α),
      (∀ τ ∈ S, #τ ≤ n → ∀ η ∈ c τ, η ∈ B τ ∧ #η = #τ + 1) ∧ ∀ m ≤ n, IsContraction S m c := by
  have key : ∀ m ≤ n + 1, ∃ c : Finset α → Finset α →₀ ZMod 2, ∀ τ ∈ S, #τ < m →
      (∀ η ∈ (c τ).support, η ∈ B τ ∧ #η = #τ + 1) ∧
        ∀ φ, evalTwo (cobdTwo φ) (c τ) = φ τ + ∑ v ∈ τ, evalTwo φ (c (τ.erase v)) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun τ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (by omega)
      have hex : ∀ τ : Finset α, ∃ y : Finset α →₀ ZMod 2, τ ∈ S → #τ = m →
          (∀ η ∈ y.support, η ∈ B τ ∧ #η = #τ + 1) ∧
            ∀ φ, evalTwo (cobdTwo φ) y = φ τ + ∑ v ∈ τ, evalTwo φ (c (τ.erase v)) := by
        intro τ
        by_cases hτ : τ ∈ S ∧ #τ = m
        swap
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hτ⟩
        obtain ⟨hτS, hτm⟩ := hτ
        have hface : ∀ v ∈ τ, τ.erase v ∈ S ∧ #(τ.erase v) + 1 = m := fun v hv =>
          ⟨hS τ hτS _ (Finset.erase_subset v τ), by
            rw [Finset.card_erase_of_mem hv, hτm]
            have := Finset.card_pos.2 ⟨v, hv⟩
            omega⟩
        set z : Finset α →₀ ZMod 2 := Finsupp.single τ 1 + ∑ v ∈ τ, c (τ.erase v) with hz
        have hzφ : ∀ φ, evalTwo φ z = φ τ + ∑ v ∈ τ, evalTwo φ (c (τ.erase v)) := fun φ => by
          rw [hz, map_add, map_sum, evalTwo_single, one_mul]
        obtain ⟨y, hy, hyz⟩ := exists_filling (hac τ hτS (by omega)) (z := z) (fun s hs => by
            rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
            · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
              exact ⟨hmem s hτS (by omega), rfl⟩
            · obtain ⟨v, hv, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
              obtain ⟨h2, h3⟩ := hface v hv
              obtain ⟨h4, h5⟩ := (hc _ h2 (by omega)).1 s h1
              exact ⟨hmono τ hτS (by omega) _ (Finset.erase_subset v τ) h4, by omega⟩)
          fun φ => by
            rw [hzφ]
            have h1 : ∀ v ∈ τ, evalTwo (cobdTwo φ) (c (τ.erase v)) =
                φ (τ.erase v) + cobdTwo (fun s => evalTwo φ (c s)) (τ.erase v) := fun v hv => by
              rw [(hc _ (hface v hv).1 (by have := (hface v hv).2; omega)).2 φ]
              rfl
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, cobdTwo_apply, ← add_assoc,
              CharTwo.add_self_eq_zero, zero_add]
            exact congrFun (cobdTwo_cobdTwo fun s => evalTwo φ (c s)) τ
        exact ⟨y, fun _ _ => ⟨hy, fun φ => by rw [hyz, hzφ]⟩⟩
      choose y hy using hex
      refine ⟨fun τ => if #τ = m then y τ else c τ, fun τ hτ hτm => ?_⟩
      have h1 : ∀ v ∈ τ, #(τ.erase v) ≠ m := fun v hv => by
        rw [Finset.card_erase_of_mem hv]
        have := Finset.card_pos.2 ⟨v, hv⟩
        omega
      have h2 : ∀ φ : Finset α → ZMod 2,
          ∑ v ∈ τ, evalTwo φ (if #(τ.erase v) = m then y (τ.erase v) else c (τ.erase v)) =
            ∑ v ∈ τ, evalTwo φ (c (τ.erase v)) := fun φ =>
        Finset.sum_congr rfl fun v hv => by rw [ite_eq_right (h1 v hv)]
      simp_rw [h2]
      by_cases h3 : #τ = m
      · simp only [ite_eq_left h3]
        exact hy τ hτ h3
      · simp only [ite_eq_right h3]
        exact hc τ hτ (by omega)
  obtain ⟨c, hc⟩ := key (n + 1) le_rfl
  refine ⟨fun τ => (c τ).support, fun τ hτ hn => (hc τ hτ (by omega)).1, fun m hm τ hτ hτm φ => ?_⟩
  have h := (hc τ hτ (by omega)).2 φ
  simp only [evalTwo_eq_sum_support] at h
  exact h.symm

end Carrier

/-! ### The theorem -/

section Group

variable {α : Type*} [DecidableEq α] [Fintype α] {G : Type*} [Group G] [Fintype G] [MulAction G α]
  {S : Set (Finset α)} {r n : ℕ}

omit [Fintype G] in
/-- The number of facets that contain a face is invariant. -/
theorem card_facets_smul (hG : ∀ g : G, ∀ s ∈ S, g • s ∈ S) (g : G) (η : Finset α) :
    #((SetChain.facesFin S r).filter (g • η ⊆ ·)) = #((SetChain.facesFin S r).filter (η ⊆ ·)) := by
  refine (Finset.card_bij (fun σ _ => g • σ) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_)
    fun σ hσ => ?_).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
    obtain ⟨h3, h4⟩ := SetChain.mem_facesFin.1 h1
    exact Finset.mem_filter.2 ⟨SetChain.mem_facesFin.2 ⟨hG g σ h3, by
      rw [Finset.card_smul_finset, h4]⟩, Finset.smul_finset_subset_smul_finset h2⟩
  · exact smul_left_cancel g h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
    obtain ⟨h3, h4⟩ := SetChain.mem_facesFin.1 h1
    refine ⟨g⁻¹ • σ, Finset.mem_filter.2 ⟨SetChain.mem_facesFin.2 ⟨hG g⁻¹ σ h3, by
      rw [Finset.card_smul_finset, h4]⟩, ?_⟩, smul_inv_smul g σ⟩
    rw [← inv_smul_smul g η]
    exact Finset.smul_finset_subset_smul_finset h2

open scoped Classical in
/-- If the group is transitive on the facets, the order of the stabilizer of a face `η` is at most
`|G|` times the fraction of the facets that contain `η`. -/
theorem card_facets_mul_card_stabilizer_le (hG : ∀ g : G, ∀ s ∈ S, g • s ∈ S)
    (htrans : ∀ σ ∈ S, ∀ σ' ∈ S, #σ = r → #σ' = r → ∃ g : G, g • σ = σ') {η σ₀ : Finset α}
    (hσ₀ : σ₀ ∈ S) (hσ₀r : #σ₀ = r) (hη : η ⊆ σ₀) :
    #(SetChain.facesFin S r) * #((univ : Finset G).filter fun g => g • η = η) ≤
      Fintype.card G * #((SetChain.facesFin S r).filter (η ⊆ ·)) := by
  have h1 : ∑ g : G, #((SetChain.facesFin S r).filter (g • η ⊆ ·)) =
      Fintype.card G * #((SetChain.facesFin S r).filter (η ⊆ ·)) := by
    simp_rw [card_facets_smul hG]
    simp
  rw [← h1, ← smul_eq_mul]
  simp_rw [Finset.card_filter (fun σ => _ • η ⊆ σ)]
  rw [Finset.sum_comm]
  refine Finset.card_nsmul_le_sum _ _ _ fun σ hσ => ?_
  obtain ⟨h2, h3⟩ := SetChain.mem_facesFin.1 hσ
  obtain ⟨h, rfl⟩ := htrans σ₀ hσ₀ σ h2 hσ₀r h3
  rw [← Finset.card_filter]
  refine Finset.card_le_card_of_injOn (fun g => h * g) (fun g hg => ?_)
    fun _ _ _ _ h4 => mul_left_cancel h4
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  rw [mul_smul, (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2]
  exact Finset.smul_finset_subset_smul_finset hη

open scoped Classical in
/-- **Expansion of building-like complexes** (Theorem 1.3 of A. Lubotzky, R. Meshulam and S. Mozes,
arXiv:1407.6303). Let `S` be a finite complex in which every face lies in a face with `r` vertices,
and let `G` be a finite group of automorphisms that is transitive on the faces with `r` vertices.
Let `ι` be a finite nonempty `G`-set, and let `B s τ` be subsets of `S`, for `s ∈ ι` and the faces
`τ` with at most `n` vertices, such that

* `τ ∈ B s τ`, `B s σ ⊆ B s τ` for `σ ⊆ τ`, and `g B s τ ⊆ B (g s) (g τ)`;
* the reduced cohomology of `B s τ` with coefficients `ℤ/2` vanishes in the degree of `τ`;
* `B s τ` contains at most `a` faces of each `G`-orbit of faces with `n + 1` vertices, for all faces
  `τ` with `n` vertices.

Then `S` is a coboundary expander on the faces with `n` vertices, with constant
`1 / (C(r, n + 1) a)`, for the norm `topNorm` that weights each face by the number of the faces with
`r` vertices containing it, divided so that the faces of each dimension have total weight `1`. -/
theorem isExpanding_of_acyclicCarriers (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hpure : ∀ s ∈ S, ∃ σ ∈ S, #σ = r ∧ s ⊆ σ) (hG : ∀ g : G, ∀ s ∈ S, g • s ∈ S)
    (htrans : ∀ σ ∈ S, ∀ σ' ∈ S, #σ = r → #σ' = r → ∃ g : G, g • σ = σ')
    {ι : Type*} [Fintype ι] [Nonempty ι] [MulAction G ι] (B : ι → Finset α → Set (Finset α))
    (hBS : ∀ s, ∀ τ ∈ S, #τ ≤ n → B s τ ⊆ S) (hmem : ∀ s, ∀ τ ∈ S, #τ ≤ n → τ ∈ B s τ)
    (hmono : ∀ s, ∀ τ ∈ S, #τ ≤ n → ∀ σ ⊆ τ, B s σ ⊆ B s τ)
    (hequi : ∀ (g : G) (s : ι), ∀ τ ∈ S, #τ ≤ n → ∀ η ∈ B s τ, g • η ∈ B (g • s) (g • τ))
    (hac : ∀ s, ∀ τ ∈ S, #τ ≤ n → CohomologyVanishes (B s τ) #τ) {a : ℕ} (ha : 0 < a)
    (hcount : ∀ s, ∀ τ ∈ S, #τ = n → ∀ η ∈ S, #η = n + 1 →
      ∀ P : Finset (Finset α), (∀ θ ∈ P, θ ∈ B s τ ∧ ∃ g : G, g • η = θ) → #P ≤ a) :
    IsExpanding (topNorm S r) S n (1 / (r.choose (n + 1) * a)) := by
  by_cases hne : ∃ η ∈ S, #η = n + 1
  swap
  · -- there are no faces with `n + 1` vertices
    push Not at hne
    choose c hcB hc using fun s =>
      exists_contraction hS (B s) (hmem s) (hmono s) (hac s)
    intro φ
    obtain ⟨s⟩ := ‹Nonempty ι›
    have h1 : classNorm (topNorm S r) S n φ = 0 := classNorm_eq_zero_of_isCoboundary
      ((hc s n le_rfl).cohomologyVanishes (fun τ hτ hτn η hη =>
        ⟨hBS s τ hτ hτn.le (hcB s τ hτ hτn.le η hη).1, by rw [(hcB s τ hτ hτn.le η hη).2, hτn]⟩) φ
          fun t ht htn => absurd htn (hne t ht))
    rw [h1, mul_zero]
    exact FaceNorm.norm_nonneg _ _
  obtain ⟨η₀, hη₀S, hη₀n⟩ := hne
  obtain ⟨σ₀, hσ₀S, hσ₀r, hησ₀⟩ := hpure η₀ hη₀S
  have hnr : n + 1 ≤ r := by rw [← hη₀n, ← hσ₀r]; exact Finset.card_le_card hησ₀
  have hfne : (SetChain.facesFin S r).Nonempty := ⟨σ₀, SetChain.mem_facesFin.2 ⟨hσ₀S, hσ₀r⟩⟩
  choose c hcB hc using fun s => exists_contraction hS (B s) (hmem s) (hmono s) (hac s)
  set f : ℝ := ((#(SetChain.facesFin S r) : ℕ) : ℝ) with hf
  have hf0 : 0 < f := by rw [hf]; exact_mod_cast hfne.card_pos
  have hchoose : (0 : ℝ) < r.choose (n + 1) := by exact_mod_cast Nat.choose_pos hnr
  let w : Finset α → ℝ := fun s => #((SetChain.facesFin S r).filter (s ⊆ ·)) /
    (r.choose #s * #(SetChain.facesFin S r))
  have hw : ∀ s, 0 ≤ w s := fun s => by positivity
  have hN : topNorm S r = FaceNorm.ofWeight w hw := by
    unfold topNorm
    congr! 7
  have hwg : ∀ (g : G) (s : Finset α), w (g • s) = w s := fun g s => by
    simp only [w]
    rw [card_facets_smul hG, Finset.card_smul_finset]
  have hw1 : ∑ τ ∈ SetChain.facesFin S n, w τ = 1 := by
    have h := topNorm_norm_one S r hS (Nat.le_of_succ_le hnr) hfne
    rw [FaceNorm.norm, hN, FaceNorm.ofWeight_apply, Finset.filter_true_of_mem (by simp)] at h
    exact h
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have main := isExpanding_of_contractions (S := S) (n := n) w hw c (fun s => hc s n le_rfl)
    (fun s τ hτ hτn η hη => ⟨hBS s τ hτ hτn.le (hcB s τ hτ hτn.le η hη).1, by
      rw [(hcB s τ hτ hτn.le η hη).2, hτn]⟩)
    (Λ := Fintype.card ι * (r.choose (n + 1) * a)) (by positivity) ?_
  · have h1 : (Fintype.card ι : ℝ) / (Fintype.card ι * (r.choose (n + 1) * a)) =
        1 / (r.choose (n + 1) * a) := by field_simp
    rw [h1, ← hN] at main
    exact main
  intro η hηS hηn
  set St := (univ : Finset G).filter fun g => g • η = η with hSt
  -- the sum over the pairs whose carrier contains the face
  let T : G → ℝ := fun g => ∑ s, ∑ τ ∈ SetChain.facesFin S n, if g • η ∈ B s τ then w τ else 0
  have hT1 : ∀ g : G, ∑ s, ∑ τ ∈ (SetChain.facesFin S n).filter (η ∈ c s ·), w τ ≤ T g := by
    intro g
    simp only [T]
    rw [← Equiv.sum_comp (MulAction.toPerm g)
      fun s => ∑ τ ∈ SetChain.facesFin S n, if g • η ∈ B s τ then w τ else 0]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : ∑ τ ∈ SetChain.facesFin S n, (if g • η ∈ B (g • s) τ then w τ else 0) =
        ∑ τ ∈ SetChain.facesFin S n, if g • η ∈ B (g • s) (g • τ) then w (g • τ) else 0 := by
      refine (Finset.sum_bij (fun τ _ => g • τ) (fun τ hτ => ?_)
        (fun τ _ τ' _ h => smul_left_cancel g h) (fun τ hτ => ?_) fun _ _ => rfl).symm
      · obtain ⟨h2, h3⟩ := SetChain.mem_facesFin.1 hτ
        exact SetChain.mem_facesFin.2 ⟨hG g τ h2, by rw [Finset.card_smul_finset, h3]⟩
      · obtain ⟨h2, h3⟩ := SetChain.mem_facesFin.1 hτ
        exact ⟨g⁻¹ • τ, SetChain.mem_facesFin.2 ⟨hG g⁻¹ τ h2, by
          rw [Finset.card_smul_finset, h3]⟩, smul_inv_smul g τ⟩
    rw [MulAction.toPerm_apply, h1, Finset.sum_filter]
    refine Finset.sum_le_sum fun τ hτ => ?_
    obtain ⟨h2, h3⟩ := SetChain.mem_facesFin.1 hτ
    rw [hwg]
    by_cases h4 : η ∈ c s τ
    · rw [ite_eq_left h4, ite_eq_left (hequi g s τ h2 h3.le η (hcB s τ h2 h3.le η h4).1)]
    · rw [ite_eq_right h4]
      split_ifs
      exacts [hw τ, le_rfl]
  have hfib : ∀ s, ∀ τ ∈ SetChain.facesFin S n,
      #((univ : Finset G).filter fun g => g • η ∈ B s τ) ≤ #St * a := by
    intro s τ hτ
    obtain ⟨h2, h3⟩ := SetChain.mem_facesFin.1 hτ
    refine (Finset.card_le_mul_card_image (f := fun g : G => g • η) _ #St fun θ hθ => ?_).trans
      (Nat.mul_le_mul_left _ ?_)
    · obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hθ
      refine Finset.card_le_card_of_injOn (fun g => h⁻¹ * g) (fun g hg => ?_)
        fun _ _ _ _ h4 => mul_left_cancel h4
      have h4 : g • η = h • η := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [mul_smul, h4, inv_smul_smul]
    · refine hcount s τ h2 h3 η hηS hηn _ fun θ hθ => ?_
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hθ
      exact ⟨(Finset.mem_filter.1 hg).2, g, rfl⟩
  have hT2 : ∑ g, T g ≤ Fintype.card ι * (#St * a) := by
    simp only [T]
    rw [Finset.sum_comm]
    calc _ = ∑ s, ∑ τ ∈ SetChain.facesFin S n,
            (#((univ : Finset G).filter fun g => g • η ∈ B s τ) : ℝ) * w τ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _s : ι, ∑ τ ∈ SetChain.facesFin S n, (#St * a : ℝ) * w τ := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun τ hτ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (hw τ)
          exact_mod_cast hfib s τ hτ
      _ = _ := by
          simp_rw [← Finset.mul_sum, hw1]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          ring
  obtain ⟨σ, hσS, hσr, hησ⟩ := hpure η hηS
  have hstab : f * #St ≤ Fintype.card G * (w η * r.choose (n + 1) * f) := by
    have h1 := card_facets_mul_card_stabilizer_le hG htrans hσS hσr hησ
    have h2 : w η * r.choose (n + 1) * f = #((SetChain.facesFin S r).filter (η ⊆ ·)) := by
      simp only [w, hηn, hf]
      rw [hf] at hf0
      field_simp
    rw [h2, hf]
    exact_mod_cast h1
  have hstab' : (#St : ℝ) ≤ Fintype.card G * (w η * r.choose (n + 1)) := by
    refine le_of_mul_le_mul_left ?_ hf0
    linarith
  set X := ∑ s, ∑ τ ∈ (SetChain.facesFin S n).filter (η ∈ c s ·), w τ
  have h3 : Fintype.card G * X ≤ Fintype.card ι * (#St * a) := by
    refine le_trans ?_ hT2
    calc (Fintype.card G : ℝ) * X = ∑ _g : G, X := by simp
      _ ≤ _ := Finset.sum_le_sum fun g _ => hT1 g
  have h5 : X ≤ Fintype.card ι * (r.choose (n + 1) * a) * w η := by
    refine le_of_mul_le_mul_left (h3.trans ?_) hGpos
    calc (Fintype.card ι : ℝ) * (#St * a) ≤
          Fintype.card ι * (Fintype.card G * (w η * r.choose (n + 1)) * a) := by gcongr
      _ = _ := by ring
  convert h5

end Group

end TopComb.Expansion
