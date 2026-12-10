module

public import AdmissiblePrescribable.Combinatorics.Poset

@[expose] public section

/-!
# The spaces `X_{N,k}`, `J_N`, `Y` (Blueprint §3.1–3.2): closedness, compactness, invariance

* `isClosed_nonneg_card_supp_le`: on the nonnegative orthant, `|supp z| ≤ c` is closed
  (Blueprint Lemma 3.1);
* `disjoint_supp_iff`: disjointness of supports is `∀ v, a v * b v = 0`;
* compactness and `𝔖_r`-invariance of `X`, `J`, `Y`; nonemptiness of `X` and `J`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r : ℕ}

/-! ### Supports -/

theorem disjoint_supp_iff {U : Type*} [Fintype U] {a b : U → ℝ} :
    Disjoint (supp a) (supp b) ↔ ∀ v, a v * b v = 0 := by
  rw [Finset.disjoint_left]
  simp only [mem_supp, ne_eq, mul_eq_zero]
  constructor
  · intro h v
    by_contra hv
    push Not at hv
    exact h hv.1 hv.2
  · intro h v ha hb
    rcases h v with h' | h'
    · exact ha h'
    · exact hb h'

theorem card_supp_le_iff {U : Type*} [Fintype U] {z : U → ℝ} {c : ℕ} :
    (supp z).card ≤ c ↔ ∀ T : Finset U, T.card = c + 1 → ∃ v ∈ T, z v = 0 := by
  constructor
  · intro h T hT
    by_contra hne
    push Not at hne
    have : T ⊆ supp z := fun v hv => mem_supp.mpr (hne v hv)
    have := card_le_card this
    omega
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (show c + 1 ≤ (supp z).card by omega)
    obtain ⟨v, hv, hz⟩ := h T hTc
    exact mem_supp.mp (hTs hv) hz

/-- **Lemma 3.1.** On the nonnegative orthant, `|supp z| ≤ c` is a closed condition. -/
theorem isClosed_nonneg_card_supp_le {U : Type*} [Fintype U] (c : ℕ) :
    IsClosed {z : U → ℝ | (∀ v, 0 ≤ z v) ∧ (supp z).card ≤ c} := by
  have : {z : U → ℝ | (∀ v, 0 ≤ z v) ∧ (supp z).card ≤ c} =
      {z | ∀ v, 0 ≤ z v} ∩ ⋂ T ∈ (univ.filter fun T : Finset U => T.card = c + 1),
        {z | ∃ v ∈ T, z v ≤ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨h0, hc⟩
      refine ⟨h0, fun T hT => ?_⟩
      obtain ⟨v, hv, hz⟩ := card_supp_le_iff.mp hc T hT
      exact ⟨v, hv, hz.le⟩
    · rintro ⟨h0, hT⟩
      refine ⟨h0, card_supp_le_iff.mpr fun T hTc => ?_⟩
      obtain ⟨v, hv, hz⟩ := hT T hTc
      exact ⟨v, hv, le_antisymm hz (h0 v)⟩
  rw [this]
  refine IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · refine isClosed_biInter fun T _ => ?_
    have : {z : U → ℝ | ∃ v ∈ T, z v ≤ 0} = ⋃ v ∈ T, {z | z v ≤ 0} := by
      ext z; simp
    rw [this]
    exact T.finite_toSet.isClosed_biUnion fun v _ => isClosed_le (continuous_apply v)
      continuous_const

theorem isClosed_disjoint_supp {U : Type*} [Fintype U] {α : Type*} [TopologicalSpace α]
    {f g : α → U → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Disjoint (supp (f x)) (supp (g x))} := by
  simp only [disjoint_supp_iff, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_eq
    (((continuous_apply v).comp hf).mul ((continuous_apply v).comp hg)) continuous_const

/-- `supp` of an entry of `tupAct π x`. -/
theorem supp_tupAct_apply {U : Type*} [Fintype U] (π : Equiv.Perm (Fin r)) (x : Fin r → U → ℝ)
    (i : Fin r) : supp (tupAct π x i) = supp (x (π.symm i)) := rfl

/-! ### The simplex -/

theorem mem_Simplex {N : ℕ} {x : Fin (N + 1) → ℝ} :
    x ∈ Simplex N ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 := Iff.rfl

theorem Simplex_le_one {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (v : Fin (N + 1)) :
    x v ≤ 1 := by
  rw [← hx.2]
  exact Finset.single_le_sum (fun w _ => hx.1 w) (mem_univ v)

theorem isClosed_Simplex (N : ℕ) : IsClosed (Simplex N) := by
  change IsClosed ({x : Fin (N + 1) → ℝ | ∀ v, 0 ≤ x v} ∩ {x | ∑ v, x v = 1})
  refine IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const

/-- The vertex `e_v ∈ Δ_N`. -/
def vertex {N : ℕ} (v : Fin (N + 1)) : Fin (N + 1) → ℝ :=
  fun w => if w = v then 1 else 0

theorem vertex_mem_Simplex {N : ℕ} (v : Fin (N + 1)) : vertex v ∈ Simplex N := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold vertex; split_ifs <;> norm_num
  · simp [vertex]

theorem supp_vertex {N : ℕ} (v : Fin (N + 1)) : supp (vertex v) = {v} := by
  ext w
  simp [mem_supp, vertex]

/-! ### `X_{N,k}` -/

theorem mem_X {N k : ℕ} {x : Fin r → Fin (N + 1) → ℝ} :
    x ∈ X r N k ↔ (∀ i, x i ∈ Simplex N ∧ (supp (x i)).card ≤ k + 1) ∧
      ∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j)) := Iff.rfl

theorem isClosed_X (N k : ℕ) : IsClosed (X r N k) := by
  have : X r N k = (⋂ i, {x | x i ∈ Simplex N}) ∩ (⋂ i, (fun x : Fin r → Fin (N + 1) → ℝ => x i) ⁻¹'
      {z | (∀ v, 0 ≤ z v) ∧ (supp z).card ≤ k + 1}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | Disjoint (supp (x i)) (supp (x j))} := by
    ext x
    simp only [mem_X, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i => (h1 i).1, fun i => ⟨(h1 i).1.1, (h1 i).2⟩⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i => ⟨h1 i, (h2 i).2⟩, h3⟩
  rw [this]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun i => (isClosed_Simplex N).preimage (continuous_apply i)
  · exact isClosed_iInter fun i => (isClosed_nonneg_card_supp_le _).preimage (continuous_apply i)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_disjoint_supp (continuous_apply i) (continuous_apply j)

theorem X_subset_cube (N k : ℕ) :
    X r N k ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
  intro x hx i _ v _
  exact ⟨((hx.1 i).1.1 v), Simplex_le_one (hx.1 i).1 v⟩

theorem isCompact_cube {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : κ => Set.Icc (0 : ℝ) 1) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem isCompact_X (N k : ℕ) : IsCompact (X r N k) :=
  isCompact_cube.of_isClosed_subset (isClosed_X N k) (X_subset_cube N k)

theorem tupAct_mem_X {N k : ℕ} (π : Equiv.Perm (Fin r)) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ X r N k) : tupAct π x ∈ X r N k := by
  refine ⟨fun i => hx.1 (π.symm i), fun i j hij => hx.2 _ _ ?_⟩
  simpa using hij

theorem tupAct_mem_X_iff {N k : ℕ} (π : Equiv.Perm (Fin r)) {x : Fin r → Fin (N + 1) → ℝ} :
    tupAct π x ∈ X r N k ↔ x ∈ X r N k :=
  ⟨fun h => by simpa using tupAct_mem_X π.symm h, tupAct_mem_X π⟩

/-- The point `(e_0, e_1, …, e_{r-1}) ∈ X_{N,k}` (needs `r ≤ N + 1`). -/
theorem X_nonempty {N k : ℕ} (hr : r ≤ N + 1) : (X r N k).Nonempty := by
  refine ⟨fun i => vertex ⟨i, by omega⟩, fun i => ⟨vertex_mem_Simplex _, ?_⟩, fun i j hij => ?_⟩
  · simp [supp_vertex]
  · simp only [supp_vertex, Finset.disjoint_singleton]
    intro h
    exact hij (Fin.ext (by simpa using congrArg Fin.val h))

/-! ### The deleted join `J_N` -/

theorem mem_J {N : ℕ} {z : Fin r → Fin (N + 1) → ℝ} :
    z ∈ J r N ↔ (∀ i v, 0 ≤ z i v) ∧ ∑ i, ∑ v, z i v = 1 ∧
      ∀ i j, i ≠ j → Disjoint (supp (z i)) (supp (z j)) := Iff.rfl

theorem J_le_one {N : ℕ} {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) (i : Fin r)
    (v : Fin (N + 1)) : z i v ≤ 1 := by
  rw [← hz.2.1]
  calc z i v ≤ ∑ w, z i w := Finset.single_le_sum (fun w _ => hz.1 i w) (mem_univ v)
    _ ≤ ∑ j, ∑ w, z j w :=
      Finset.single_le_sum (f := fun j => ∑ w, z j w)
        (fun j _ => Finset.sum_nonneg fun w _ => hz.1 j w) (mem_univ i)

theorem isClosed_J (N : ℕ) : IsClosed (J r N) := by
  have : J r N = {z | ∀ i v, 0 ≤ z i v} ∩ {z | ∑ i, ∑ v, z i v = 1} ∩
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {z | Disjoint (supp (z i)) (supp (z j))} := by
    ext z
    simp [mem_J, and_assoc]
  rw [this]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun v =>
      isClosed_le continuous_const ((continuous_apply v).comp (continuous_apply i))
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun v _ =>
      (continuous_apply v).comp (continuous_apply i)) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_disjoint_supp (continuous_apply i) (continuous_apply j)

theorem isCompact_J (N : ℕ) : IsCompact (J r N) :=
  isCompact_cube.of_isClosed_subset (isClosed_J N)
    fun _z hz i _ v _ => ⟨hz.1 i v, J_le_one hz i v⟩

theorem tupAct_mem_J {N : ℕ} (π : Equiv.Perm (Fin r)) {z : Fin r → Fin (N + 1) → ℝ}
    (hz : z ∈ J r N) : tupAct π z ∈ J r N := by
  refine ⟨fun i v => hz.1 _ v, ?_, fun i j hij => hz.2.2 _ _ ?_⟩
  · rw [← hz.2.1]
    exact Equiv.sum_comp π.symm (fun i => ∑ v, z i v)
  · simpa using hij

theorem tupAct_mem_J_iff {N : ℕ} (π : Equiv.Perm (Fin r)) {z : Fin r → Fin (N + 1) → ℝ} :
    tupAct π z ∈ J r N ↔ z ∈ J r N :=
  ⟨fun h => by simpa using tupAct_mem_J π.symm h, tupAct_mem_J π⟩

/-- `J_N` is nonempty for `r ≥ 1`. -/
theorem J_nonempty {N : ℕ} (hr : 1 ≤ r) : (J r N).Nonempty := by
  let i0 : Fin r := ⟨0, hr⟩
  refine ⟨fun i => if i = i0 then vertex 0 else 0, fun i v => ?_, ?_, fun i j hij => ?_⟩
  · show 0 ≤ (if i = i0 then vertex 0 else 0) v
    split_ifs
    · exact (vertex_mem_Simplex 0).1 v
    · exact le_rfl
  · rw [Finset.sum_eq_single i0]
    · simpa using (vertex_mem_Simplex (N := N) 0).2
    · intro j _ hj
      simp [hj]
    · simp
  · rw [disjoint_supp_iff]
    intro v
    by_cases hi : i = i0
    · have hj : j ≠ i0 := fun h => hij (hi.trans h.symm)
      simp [hj]
    · simp [hi]

/-! ### The order complex `Y` -/

theorem mem_Y {dd : Fin r → ℕ} {y : (Fin r → Fin (r + 1)) → ℝ} :
    y ∈ Y dd ↔ (∀ φ, 0 ≤ y φ) ∧ (∀ φ, y φ ≠ 0 → φ ∈ Qlt dd) ∧ ∑ φ, y φ = 1 ∧
      ∀ φ ψ, y φ ≠ 0 → y ψ ≠ 0 → Pre φ ψ ∨ Pre ψ φ := Iff.rfl

theorem Y_le_one {dd : Fin r → ℕ} {y : (Fin r → Fin (r + 1)) → ℝ} (hy : y ∈ Y dd)
    (φ : Fin r → Fin (r + 1)) : y φ ≤ 1 := by
  rw [← hy.2.2.1]
  exact Finset.single_le_sum (fun ψ _ => hy.1 ψ) (mem_univ φ)

theorem isClosed_Y (dd : Fin r → ℕ) : IsClosed (Y dd) := by
  have h1 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ | ∀ φ, 0 ≤ y φ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun φ => isClosed_le continuous_const (continuous_apply φ)
  have h2 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ | ∀ φ, φ ∉ Qlt dd → y φ = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun φ => ?_
    by_cases h : φ ∈ Qlt dd
    · simp [h]
    · simpa [h] using isClosed_eq (continuous_apply φ) continuous_const
  have h3 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ | ∑ φ, y φ = 1} :=
    isClosed_eq (continuous_finsetSum _ fun φ _ => continuous_apply φ) continuous_const
  have h4 : IsClosed {y : (Fin r → Fin (r + 1)) → ℝ |
      ∀ φ ψ, ¬ (Pre φ ψ ∨ Pre ψ φ) → y φ * y ψ = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun φ => isClosed_iInter fun ψ => ?_
    by_cases h : Pre φ ψ ∨ Pre ψ φ
    · simp [h]
    · exact isClosed_iInter fun _ => isClosed_eq
        (by fun_prop : Continuous fun y : (Fin r → Fin (r + 1)) → ℝ => y φ * y ψ)
        continuous_const
  have : Y dd = {y | ∀ φ, 0 ≤ y φ} ∩ {y | ∀ φ, φ ∉ Qlt dd → y φ = 0} ∩
      {y | ∑ φ, y φ = 1} ∩ {y | ∀ φ ψ, ¬ (Pre φ ψ ∨ Pre ψ φ) → y φ * y ψ = 0} := by
    ext y
    simp only [mem_Y, Set.mem_inter_iff, Set.mem_ofPred_eq, mul_eq_zero]
    constructor
    · rintro ⟨h0, hQ, hs, hc⟩
      refine ⟨⟨⟨h0, fun φ hφ => ?_⟩, hs⟩, fun φ ψ hφψ => ?_⟩
      · by_contra h
        exact hφ (hQ φ h)
      · by_contra h
        push Not at h
        exact hφψ (hc φ ψ h.1 h.2)
    · rintro ⟨⟨⟨h0, hQ⟩, hs⟩, hc⟩
      refine ⟨h0, fun φ hφ => ?_, hs, fun φ ψ hφ hψ => ?_⟩
      · by_contra h
        exact hφ (hQ φ h)
      · by_contra h
        rcases hc φ ψ h with h' | h'
        · exact hφ h'
        · exact hψ h'
  rw [this]
  exact ((h1.inter h2).inter h3).inter h4

theorem isCompact_Y (dd : Fin r → ℕ) : IsCompact (Y dd) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_Y dd)
    fun _y hy φ _ => ⟨hy.1 φ, Y_le_one hy φ⟩

theorem qAct_mem_Y {dd : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) {y : (Fin r → Fin (r + 1)) → ℝ}
    (hy : y ∈ Y dd) : qAct σ y ∈ Y dd := by
  refine ⟨fun φ => hy.1 _, fun φ hφ => ?_, by rw [sum_qAct]; exact hy.2.2.1,
    fun φ ψ hφ hψ => ?_⟩
  · simpa using tupAct_mem_Qlt σ (hy.2.1 _ hφ)
  · rcases hy.2.2.2 _ _ hφ hψ with h | h
    · left
      simpa using (pre_tupAct_iff σ).mpr h
    · right
      simpa using (pre_tupAct_iff σ).mpr h

end AdmissiblePrescribable

end
