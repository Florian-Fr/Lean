module

public import TopComb.Obstruction.DegreeCalculus

@[expose] public section

/-!
# The collar identity for a cell with `N` walls

Let a cell be parametrized by a chart `χ : (ℝ^N) × W → X` on `(0, c)^N × B`, for a bounded open
set `B` of a finite-dimensional space `W`, and let `Φ : ℝ → X → (ℝ^N) × W` be a homotopy, read
in coordinates of the target. The cell has `N` walls `{gᵢ = 0}`. The **collar map** on
`(−1, c)^N × B` is `A(g, w) = Φ(t(g), χ(g⁺, w))`, where `g⁺ = (max(gᵢ, 0))ᵢ` and
`t(g) = min(1, ∑ᵢ max(0, −gᵢ))`. It is `Φ 0 ∘ χ` on the cell.

Suppose that `Φ 1` has no zeros on the closed cell, `Φ t` has none on the outer faces
`{gᵢ = c}` and `[0, c]^N × ∂B` and none on the codimension-two faces `{gᵢ = gⱼ = 0}`
(`t ∈ [0, 1]`), and `Φ 0` has none on the walls (`CollarHypN`). Moving the time to `1` shows that
the collar map has degree `0`, and its zeros lie in the cell or in one of the `N` slabs
`{−1 < gᵢ < 0, 0 < gⱼ < c (j ≠ i)} × B`; finite additivity (`brouwerDegree_eq_sum`) gives the
collar identity `collar_identityN`:

`deg(Φ 0 ∘ χ, (0, c)^N × B) + ∑ᵢ deg(A, slabᵢ) = 0`.

A slab has even degree if a linear involution `σ` of `W` keeps the wall in place up to a linear
automorphism of the target, preserves `B` and negates a separating functional `s` with no zeros
of the homotopy on `{gᵢ = 0, s = 0}` (`WallPair`, `even_brouwerDegree_slab`): the two halves
`s > 0`, `s < 0` are exchanged by `σ`, so their degrees agree up to sign
(`TopComb.brouwerDegree_image_of_equivariant_eq`). Then the cell has even degree
(`even_brouwerDegree_cellN`). This is the parity argument of arXiv:1509.02959, Section 3, for the
cells `θ_{k,ℓ}` with `k` walls.
-/

noncomputable section

open Set Topology TauCeti

namespace TopComb.Hyperoctahedral

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite additivity** of the degree over pairwise disjoint open sets containing the zeros. -/
theorem brouwerDegree_eq_sum {ι : Type*} [Fintype ι] {f : E → E} {Ω : Set E} {Ω' : ι → Set E}
    (hΩ : IsOpen Ω) (hΩ' : ∀ i, IsOpen (Ω' i)) (hsub : ∀ i, Ω' i ⊆ Ω) (hf : ContinuousOn f Ω)
    (hK : IsCompact {x ∈ Ω | f x = 0}) (hcov : ∀ x ∈ Ω, f x = 0 → ∃ i, x ∈ Ω' i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Ω' i) (Ω' j)) :
    brouwerDegree f Ω 0 = ∑ i, brouwerDegree f (Ω' i) 0 := by
  classical
  have hU : ∀ s : Finset ι, IsOpen (⋃ i ∈ s, Ω' i) := fun s => isOpen_biUnion fun i _ => hΩ' i
  have hUsub : ∀ s : Finset ι, (⋃ i ∈ s, Ω' i) ⊆ Ω := fun s => iUnion₂_subset fun i _ => hsub i
  have hKs : ∀ s : Finset ι, IsCompact {x ∈ ⋃ i ∈ s, Ω' i | f x = 0} := by
    intro s
    convert hK.inter_right (isOpen_biUnion (s := ((sᶜ : Finset ι) : Set ι))
      fun i _ => hΩ' i).isClosed_compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_compl_iff, Finset.coe_compl,
      Finset.mem_coe, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨⟨i, hi, hx⟩, h0⟩
      exact ⟨⟨hsub i hx, h0⟩, fun j hj hxj =>
        (hdisj i j (fun e => hj (e ▸ hi))).ne_of_mem hx hxj rfl⟩
    · rintro ⟨⟨hx, h0⟩, hn⟩
      obtain ⟨i, hi⟩ := hcov x hx h0
      exact ⟨⟨i, by_contra fun h => hn i h hi, hi⟩, h0⟩
  have key : ∀ s : Finset ι,
      brouwerDegree f (⋃ i ∈ s, Ω' i) 0 = ∑ i ∈ s, brouwerDegree f (Ω' i) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [brouwerDegree_empty]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih]
      have e : (⋃ i ∈ insert a s, Ω' i) = Ω' a ∪ ⋃ i ∈ s, Ω' i :=
        Finset.set_biUnion_insert a s Ω'
      have hK' := hKs (insert a s)
      rw [e] at hK' ⊢
      refine brouwerDegree_eq_add ((hΩ' a).union (hU s)) (hΩ' a) (hU s) subset_union_left
        subset_union_right (hf.mono (union_subset (hsub a) (hUsub s))) hK'
        (fun x hx _ => hx) (fun x hx hx' _ => ?_)
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx'
      exact (hdisj a i (fun e => ha (e ▸ hi))).ne_of_mem hx hxi rfl
  rw [← brouwerDegree_eq_of_zeros_subset hΩ (hU Finset.univ) (hUsub _) hf hK fun x hx h0 => ?_]
  · simpa using key Finset.univ
  · obtain ⟨i, hi⟩ := hcov x hx h0
    exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i, hi⟩

end Sum

section Boxes

variable {N : ℕ}

/-- The cell `(0, c)^N`. -/
def cellBox (N : ℕ) (c : ℝ) : Set (Fin N → ℝ) := pi univ fun _ => Ioo 0 c

/-- The closed cell `[0, c]^N`. -/
def cellBoxC (N : ℕ) (c : ℝ) : Set (Fin N → ℝ) := pi univ fun _ => Icc 0 c

/-- The collar `(−1, c)^N`. -/
def colBox (N : ℕ) (c : ℝ) : Set (Fin N → ℝ) := pi univ fun _ => Ioo (-1) c

/-- The slab over the wall `gᵢ = 0`: `−1 < gᵢ < 0` and `0 < gⱼ < c` for `j ≠ i`. -/
def slabBox (c : ℝ) (i : Fin N) : Set (Fin N → ℝ) :=
  pi univ fun j => if j = i then Ioo (-1) 0 else Ioo 0 c

/-- The closed slab. -/
def slabBoxC (c : ℝ) (i : Fin N) : Set (Fin N → ℝ) :=
  pi univ fun j => if j = i then Icc (-1) 0 else Icc 0 c

/-- `g⁺ = (max(gᵢ, 0))ᵢ`. -/
def clampN (g : Fin N → ℝ) : Fin N → ℝ := fun i => max (g i) 0

/-- `t(g) = min(1, ∑ᵢ max(0, −gᵢ))`. -/
def timeN (g : Fin N → ℝ) : ℝ := min 1 (∑ i, max 0 (-g i))

theorem isOpen_cellBox (c : ℝ) : IsOpen (cellBox N c) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isOpen_colBox (c : ℝ) : IsOpen (colBox N c) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isOpen_slabBox (c : ℝ) (i : Fin N) : IsOpen (slabBox c i) :=
  isOpen_set_pi finite_univ fun j _ => by split_ifs <;> exact isOpen_Ioo

theorem isClosed_cellBoxC (c : ℝ) : IsClosed (cellBoxC N c) :=
  isClosed_set_pi fun _ _ => isClosed_Icc

theorem isClosed_slabBoxC (c : ℝ) (i : Fin N) : IsClosed (slabBoxC c i) :=
  isClosed_set_pi fun j _ => by split_ifs <;> exact isClosed_Icc

theorem mem_slabBox {c : ℝ} {i : Fin N} {g : Fin N → ℝ} :
    g ∈ slabBox c i ↔ g i ∈ Ioo (-1) 0 ∧ ∀ j, j ≠ i → g j ∈ Ioo 0 c := by
  simp only [slabBox, mem_univ_pi]
  constructor
  · intro h
    exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; simpa using h1
    · simpa [hj] using h2 j hj

theorem mem_slabBoxC {c : ℝ} {i : Fin N} {g : Fin N → ℝ} :
    g ∈ slabBoxC c i ↔ g i ∈ Icc (-1) 0 ∧ ∀ j, j ≠ i → g j ∈ Icc 0 c := by
  simp only [slabBoxC, mem_univ_pi]
  constructor
  · intro h
    exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; simpa using h1
    · simpa [hj] using h2 j hj

theorem colBox_subset_Icc (c : ℝ) :
    colBox N c ⊆ Icc (fun _ => (-1 : ℝ)) (fun _ => c) :=
  fun _ hg => ⟨fun i => (hg i (mem_univ i)).1.le, fun i => (hg i (mem_univ i)).2.le⟩

theorem isBounded_colBox (c : ℝ) : Bornology.IsBounded (colBox N c) :=
  (Metric.isBounded_Icc _ _).subset (colBox_subset_Icc c)

theorem cellBox_subset_colBox {c : ℝ} : cellBox N c ⊆ colBox N c :=
  pi_mono fun _ _ => Ioo_subset_Ioo (by norm_num) le_rfl

theorem slabBox_subset_colBox {c : ℝ} (hc : 0 < c) (i : Fin N) : slabBox c i ⊆ colBox N c :=
  pi_mono fun j _ => by
    split_ifs
    · exact Ioo_subset_Ioo le_rfl hc.le
    · exact Ioo_subset_Ioo (by norm_num) le_rfl

theorem isBounded_cellBox (c : ℝ) : Bornology.IsBounded (cellBox N c) :=
  (isBounded_colBox c).subset cellBox_subset_colBox

theorem isBounded_slabBox {c : ℝ} (hc : 0 < c) (i : Fin N) :
    Bornology.IsBounded (slabBox c i) :=
  (isBounded_colBox c).subset (slabBox_subset_colBox hc i)

theorem closure_prod_subset {W : Type*} [TopologicalSpace W] {P Pc : Set (Fin N → ℝ)}
    {B : Set W} (h : P ⊆ Pc) (hc : IsClosed Pc) : closure (P ×ˢ B) ⊆ Pc ×ˢ closure B := by
  rw [closure_prod_eq]; exact prod_mono (closure_minimal h hc) subset_rfl

theorem continuous_clampN : Continuous (clampN (N := N)) :=
  continuous_pi fun i => (continuous_apply i).max continuous_const

theorem continuous_timeN : Continuous (timeN (N := N)) :=
  continuous_const.min (continuous_finsetSum _ fun i _ =>
    continuous_const.max (continuous_apply i).neg)

theorem timeN_mem (g : Fin N → ℝ) : timeN g ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ => le_max_left _ _), min_le_left _ _⟩

theorem timeN_of_nonneg {g : Fin N → ℝ} (h : ∀ i, 0 ≤ g i) : timeN g = 0 := by
  simp only [timeN]
  rw [Finset.sum_eq_zero fun i _ => max_eq_left (by linarith [h i]), min_eq_right zero_le_one]

theorem clampN_of_nonneg {g : Fin N → ℝ} (h : ∀ i, 0 ≤ g i) : clampN g = g :=
  funext fun i => max_eq_left (h i)

theorem timeN_eq_one {g : Fin N → ℝ} {i : Fin N} (h : g i ≤ -1) : timeN g = 1 := by
  refine min_eq_left ?_
  calc (1 : ℝ) ≤ max 0 (-g i) := le_max_of_le_right (by linarith)
    _ ≤ ∑ j, max 0 (-g j) :=
      Finset.single_le_sum (f := fun j => max 0 (-g j)) (fun j _ => le_max_left _ _)
        (Finset.mem_univ i)

theorem clampN_mem {c : ℝ} (hc : 0 ≤ c) {g : Fin N → ℝ} (h : ∀ i, g i ≤ c) :
    clampN g ∈ cellBoxC N c :=
  fun i _ => ⟨le_max_right _ _, max_le (h i) hc⟩

end Boxes

section Collar

variable {N : ℕ} {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]

/-- The collar map `A(g, w) = Φ(t(g), χ(g⁺, w))`. -/
def collarMapN (Φ : ℝ → X → (Fin N → ℝ) × W) (χ : (Fin N → ℝ) × W → X)
    (u : (Fin N → ℝ) × W) : (Fin N → ℝ) × W :=
  Φ (timeN u.1) (χ (clampN u.1, u.2))

/-- The hypotheses of the collar identity on `(0, c)^N × B`. -/
structure CollarHypN (Φ : ℝ → X → (Fin N → ℝ) × W) (χ : (Fin N → ℝ) × W → X) (c : ℝ)
    (B : Set W) : Prop where
  pos : 0 < c
  isOpen : IsOpen B
  isBounded : Bornology.IsBounded B
  continuous : Continuous fun p : ℝ × X => Φ p.1 p.2
  continuous_chart : Continuous χ
  one : ∀ g ∈ cellBoxC N c, ∀ w ∈ closure B, Φ 1 (χ (g, w)) ≠ 0
  outer : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g ∈ cellBoxC N c, ∀ w ∈ closure B,
    ((∃ i, g i = c) ∨ w ∈ frontier B) → Φ t (χ (g, w)) ≠ 0
  corner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g ∈ cellBoxC N c, ∀ w ∈ closure B, ∀ i j, i ≠ j →
    g i = 0 → g j = 0 → Φ t (χ (g, w)) ≠ 0
  wall : ∀ g ∈ cellBoxC N c, ∀ w ∈ closure B, ∀ i, g i = 0 → Φ 0 (χ (g, w)) ≠ 0

variable {Φ : ℝ → X → (Fin N → ℝ) × W} {χ : (Fin N → ℝ) × W → X} {c : ℝ} {B : Set W}

omit [NormedSpace ℝ W] in
theorem CollarHypN.continuous_collarMapN (h : CollarHypN Φ χ c B) :
    Continuous (collarMapN Φ χ) :=
  h.continuous.comp ((continuous_timeN.comp continuous_fst).prodMk
    (h.continuous_chart.comp ((continuous_clampN.comp continuous_fst).prodMk continuous_snd)))

omit [NormedSpace ℝ W] in
/-- Zeros of the collar map in the closed collar lie in the open collar, and in the cell or in
one of the slabs. -/
theorem CollarHypN.zero_mem (h : CollarHypN Φ χ c B) {u : (Fin N → ℝ) × W}
    (hg : ∀ i, u.1 i ∈ Icc (-1) c) (hw : u.2 ∈ closure B) (hz : collarMapN Φ χ u = 0) :
    u.2 ∈ B ∧ (∀ i, u.1 i ∈ Ioo (-1) c) ∧
      ((∀ i, 0 < u.1 i) ∨ ∃ i, u.1 i < 0 ∧ ∀ j, j ≠ i → 0 < u.1 j) := by
  obtain ⟨g, w⟩ := u
  simp only at hg hw ⊢
  have ht := timeN_mem g
  have hcl := clampN_mem h.pos.le fun i => (hg i).2
  have hzero : Φ (timeN g) (χ (clampN g, w)) = 0 := hz
  refine ⟨?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · by_contra hB
    exact h.outer _ ht _ hcl _ hw (Or.inr ⟨hw, by rwa [h.isOpen.interior_eq]⟩) hzero
  · rcases (hg i).1.lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (timeN_eq_one h1.symm.le ▸ hzero) (h.one _ hcl _ hw)
  · rcases (hg i).2.lt_or_eq with h1 | h1
    · exact h1
    · refine absurd hzero (h.outer _ ht _ hcl _ hw (Or.inl ⟨i, ?_⟩))
      simp only [clampN, h1, max_eq_left h.pos.le]
  · by_cases hall : ∀ i, 0 < g i
    · exact Or.inl hall
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    by_cases hj : ∃ j, j ≠ i ∧ g j ≤ 0
    · obtain ⟨j, hji, hj⟩ := hj
      exact absurd hzero (h.corner _ ht _ hcl _ hw i j (Ne.symm hji) (max_eq_right hi)
        (max_eq_right hj))
    push Not at hj
    rcases hi.lt_or_eq with hi | hi
    · exact Or.inr ⟨i, hi, hj⟩
    · have hnn : ∀ j, 0 ≤ g j := fun j => by
        by_cases hji : j = i
        · rw [hji, hi]
        · exact (hj j hji).le
      rw [timeN_of_nonneg hnn, clampN_of_nonneg hnn] at hzero
      exact absurd hzero (h.wall _ (fun j _ => ⟨hnn j, (hg j).2⟩) _ hw i hi)

omit [NormedSpace ℝ W] in
theorem mem_Icc_of_mem_closure_colBox {u : (Fin N → ℝ) × W}
    (hu : u ∈ closure (colBox N c ×ˢ B)) : (∀ i, u.1 i ∈ Icc (-1) c) ∧ u.2 ∈ closure B := by
  have := closure_prod_subset (B := B) (P := colBox N c) (Pc := pi univ fun _ => Icc (-1) c)
    (fun g hg i _ => Ioo_subset_Icc_self (hg i (mem_univ i)))
    (isClosed_set_pi fun _ _ => isClosed_Icc) hu
  exact ⟨fun i => this.1 i (mem_univ i), this.2⟩

variable [FiniteDimensional ℝ W]

theorem CollarHypN.isCompact_zeros (h : CollarHypN Φ χ c B) {P : Set (Fin N → ℝ)}
    (hP : IsOpen P) (hPc : P ⊆ colBox N c)
    (hfr : ∀ u ∈ frontier (P ×ˢ B), collarMapN Φ χ u ≠ 0) :
    IsCompact {u ∈ P ×ˢ B | collarMapN Φ χ u = 0} :=
  isCompact_zeros_of_notMem_image_frontier (hP.prod h.isOpen)
    (((isBounded_colBox c).subset hPc).prod h.isBounded) h.continuous_collarMapN.continuousOn
    fun ⟨u, hu, h0⟩ => hfr u hu h0

/-- The collar map has degree `0`: the time can be moved to `1`, where there are no zeros. -/
theorem CollarHypN.brouwerDegree_collarMapN_eq_zero (h : CollarHypN Φ χ c B) :
    brouwerDegree (collarMapN Φ χ) (colBox N c ×ˢ B) 0 = 0 := by
  let K : ℝ × ((Fin N → ℝ) × W) → (Fin N → ℝ) × W := fun p =>
    Φ (min 1 (p.1 + timeN p.2.1)) (χ (clampN p.2.1, p.2.2))
  have hK : Continuous K := h.continuous.comp
    ((continuous_const.min (continuous_fst.add (continuous_timeN.comp
      (continuous_fst.comp continuous_snd)))).prodMk (h.continuous_chart.comp
      ((continuous_clampN.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))))
  have h0 : EqOn (collarMapN Φ χ) (fun u => K (0, u)) (colBox N c ×ˢ B) := fun u _ => by
    simp only [collarMapN, K, zero_add, min_eq_right (timeN_mem u.1).2]
  have hOpen : IsOpen (colBox N c ×ˢ B) := (isOpen_colBox c).prod h.isOpen
  rw [brouwerDegree_congr_on h0, brouwerDegree_eq_of_homotopyOn hOpen
    ((isBounded_colBox c).prod h.isBounded) hK.continuousOn ?_]
  · refine brouwerDegree_eq_zero_of_forall_ne fun u hu => ?_
    simp only [K, min_eq_left (by linarith [(timeN_mem u.1).1] : (1 : ℝ) ≤ 1 + timeN u.1)]
    exact h.one _ (clampN_mem h.pos.le fun i => (hu.1 i (mem_univ i)).2.le) _
      (subset_closure hu.2)
  · intro t ht u hu
    rw [hOpen.frontier_eq] at hu
    obtain ⟨hg, hw⟩ := mem_Icc_of_mem_closure_colBox hu.1
    have hcl := clampN_mem h.pos.le fun i => (hg i).2
    have htime : min 1 (t + timeN u.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (add_nonneg ht.1 (timeN_mem _).1), min_le_left _ _⟩
    by_cases hB : u.2 ∈ B
    · have : ∃ i, u.1 i = -1 ∨ u.1 i = c := by
        by_contra hn
        push Not at hn
        exact hu.2 ⟨fun i _ => ⟨lt_of_le_of_ne (hg i).1 (hn i).1.symm,
          lt_of_le_of_ne (hg i).2 (hn i).2⟩, hB⟩
      obtain ⟨i, hi | hi⟩ := this
      · simp only [K, timeN_eq_one hi.le, min_eq_left (by linarith [ht.1] : (1 : ℝ) ≤ t + 1)]
        exact h.one _ hcl _ hw
      · refine h.outer _ htime _ hcl _ hw (Or.inl ⟨i, ?_⟩)
        simp only [clampN, hi, max_eq_left h.pos.le]
    · exact h.outer _ htime _ hcl _ hw (Or.inr ⟨hw, by rwa [h.isOpen.interior_eq]⟩)

/-- **The collar identity**: the degree of `Φ 0 ∘ χ` on the cell plus the degrees of the collar
map on the `N` slabs is `0`. -/
theorem CollarHypN.collar_identityN (h : CollarHypN Φ χ c B) :
    brouwerDegree (fun u => Φ 0 (χ u)) (cellBox N c ×ˢ B) 0 +
      ∑ i, brouwerDegree (collarMapN Φ χ) (slabBox c i ×ˢ B) 0 = 0 := by
  have hOpen : IsOpen (colBox N c ×ˢ B) := (isOpen_colBox c).prod h.isOpen
  let Ω' : Option (Fin N) → Set ((Fin N → ℝ) × W) := fun o =>
    Option.elim o (cellBox N c ×ˢ B) fun i => slabBox c i ×ˢ B
  have hKc := h.isCompact_zeros (isOpen_colBox c) subset_rfl fun u hu hz => by
    rw [hOpen.frontier_eq] at hu
    obtain ⟨hg, hw⟩ := mem_Icc_of_mem_closure_colBox hu.1
    obtain ⟨hB, hI, -⟩ := h.zero_mem hg hw hz
    exact hu.2 ⟨fun i _ => hI i, hB⟩
  have hsum := brouwerDegree_eq_sum (f := collarMapN Φ χ) (Ω' := Ω') hOpen
    (fun o => by
      cases o with
      | none => exact (isOpen_cellBox c).prod h.isOpen
      | some i => exact (isOpen_slabBox c i).prod h.isOpen)
    (fun o => by
      cases o with
      | none => exact prod_mono cellBox_subset_colBox subset_rfl
      | some i => exact prod_mono (slabBox_subset_colBox h.pos i) subset_rfl)
    h.continuous_collarMapN.continuousOn hKc
    (fun u hu hz => by
      obtain ⟨hB, hI, hc | ⟨i, hi, hj⟩⟩ :=
        h.zero_mem (fun i => Ioo_subset_Icc_self (hu.1 i (mem_univ i))) (subset_closure hu.2) hz
      · exact ⟨none, fun i _ => ⟨hc i, (hI i).2⟩, hB⟩
      · exact ⟨some i, mem_slabBox.2 ⟨⟨(hI i).1, hi⟩, fun j hj' => ⟨hj j hj', (hI j).2⟩⟩, hB⟩)
    (fun o o' hne => by
      refine Set.disjoint_left.2 fun u hu hu' => ?_
      cases o with
      | none =>
        cases o' with
        | none => exact hne rfl
        | some i => exact absurd (hu.1 i (mem_univ i)).1 (not_lt.2 (mem_slabBox.1 hu'.1).1.2.le)
      | some i =>
        cases o' with
        | none => exact absurd (hu'.1 i (mem_univ i)).1 (not_lt.2 (mem_slabBox.1 hu.1).1.2.le)
        | some i' =>
          have hii : i ≠ i' := fun e => hne (e ▸ rfl)
          exact absurd ((mem_slabBox.1 hu'.1).2 i hii).1
            (not_lt.2 (mem_slabBox.1 hu.1).1.2.le))
  rw [h.brouwerDegree_collarMapN_eq_zero, Fintype.sum_option] at hsum
  have e0 : brouwerDegree (collarMapN Φ χ) (cellBox N c ×ˢ B) 0 =
      brouwerDegree (fun u => Φ 0 (χ u)) (cellBox N c ×ˢ B) 0 := by
    refine brouwerDegree_congr_on fun u hu => ?_
    have hnn : ∀ i, 0 ≤ u.1 i := fun i => (hu.1 i (mem_univ i)).1.le
    simp only [collarMapN, timeN_of_nonneg hnn, clampN_of_nonneg hnn]
  rw [← e0]
  exact hsum.symm

/-- **Pairing data for the wall `gᵢ = 0`**: a linear involution `σ` of `W` preserving `B`, a
linear automorphism `T` of the target with `Φ t (χ (g, σ w)) = T (Φ t (χ (g, w)))` on the wall,
and a functional `sep` negated by `σ`, with no zeros of the homotopy on `{gᵢ = 0, sep = 0}`. -/
structure WallPair (Φ : ℝ → X → (Fin N → ℝ) × W) (χ : (Fin N → ℝ) × W → X) (c : ℝ)
    (B : Set W) (i : Fin N) where
  /-- The involution of `W`. -/
  σ : W ≃L[ℝ] W
  /-- The automorphism of the target. -/
  T : ((Fin N → ℝ) × W) ≃L[ℝ] ((Fin N → ℝ) × W)
  /-- The separating functional. -/
  sep : W →L[ℝ] ℝ
  σ_σ : ∀ w, σ (σ w) = w
  mapsTo : ∀ w ∈ B, σ w ∈ B
  sep_σ : ∀ w, sep (σ w) = -sep w
  equivariant : ∀ t g w, g i = 0 → Φ t (χ (g, σ w)) = T (Φ t (χ (g, w)))
  sep_ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ g ∈ cellBoxC N c, g i = 0 → ∀ w ∈ closure B, sep w = 0 →
    Φ t (χ (g, w)) ≠ 0

/-- **A paired slab has even degree.** -/
theorem CollarHypN.even_brouwerDegree_slab (h : CollarHypN Φ χ c B) {i : Fin N}
    (P : WallPair Φ χ c B i) : Even (brouwerDegree (collarMapN Φ χ) (slabBox c i ×ˢ B) 0) := by
  have hOpen : IsOpen (slabBox c i ×ˢ B) := (isOpen_slabBox c i).prod h.isOpen
  have hKc := h.isCompact_zeros (isOpen_slabBox c i) (slabBox_subset_colBox h.pos i)
    fun u hu hz => by
      rw [hOpen.frontier_eq] at hu
      have hc := closure_prod_subset (fun g hg => mem_slabBoxC.2 ⟨Ioo_subset_Icc_self
        (mem_slabBox.1 hg).1, fun j hj => Ioo_subset_Icc_self ((mem_slabBox.1 hg).2 j hj)⟩)
        (isClosed_slabBoxC c i) hu.1
      obtain ⟨⟨hi1, hi2⟩, hj⟩ := mem_slabBoxC.1 hc.1
      have hg : ∀ j, u.1 j ∈ Icc (-1) c := fun j => by
        by_cases hji : j = i
        · subst hji; exact ⟨hi1, hi2.trans h.pos.le⟩
        · exact ⟨by linarith [(hj j hji).1], (hj j hji).2⟩
      obtain ⟨hB, hI, hpos | ⟨i', hi', hj'⟩⟩ := h.zero_mem hg hc.2 hz
      · linarith [hpos i]
      · by_cases hii : i' = i
        · subst hii
          exact hu.2 ⟨mem_slabBox.2 ⟨⟨(hI i').1, hi'⟩, fun j hji => ⟨hj' j hji, (hI j).2⟩⟩, hB⟩
        · linarith [(hj i' hii).1]
  set f := collarMapN Φ χ
  let P₁ : Set W := B ∩ {w | 0 < P.sep w}
  let P₂ : Set W := B ∩ {w | P.sep w < 0}
  have hP₁ : IsOpen P₁ := h.isOpen.inter (isOpen_lt continuous_const P.sep.continuous)
  have hP₂ : IsOpen P₂ := h.isOpen.inter (isOpen_lt P.sep.continuous continuous_const)
  have hsplit : brouwerDegree f (slabBox c i ×ˢ B) 0 =
      brouwerDegree f (slabBox c i ×ˢ P₁) 0 + brouwerDegree f (slabBox c i ×ˢ P₂) 0 := by
    refine brouwerDegree_eq_add hOpen ((isOpen_slabBox c i).prod hP₁)
      ((isOpen_slabBox c i).prod hP₂) (prod_mono subset_rfl inter_subset_left)
      (prod_mono subset_rfl inter_subset_left) h.continuous_collarMapN.continuousOn hKc
      (fun u hu hz => ?_) (fun u hu hu' _ => by
        have h1 : 0 < P.sep u.2 := hu.2.2
        have h2 : P.sep u.2 < 0 := hu'.2.2
        linarith)
    have hgi := (mem_slabBox.1 hu.1).1
    rcases lt_trichotomy (P.sep u.2) 0 with hs | hs | hs
    · exact Or.inr ⟨hu.1, hu.2, hs⟩
    · exfalso
      have hcl : clampN u.1 ∈ cellBoxC N c := clampN_mem h.pos.le fun j => by
        by_cases hji : j = i
        · subst hji; linarith [hgi.2, h.pos]
        · exact ((mem_slabBox.1 hu.1).2 j hji).2.le
      exact P.sep_ne _ (timeN_mem _) _ hcl (max_eq_right hgi.2.le) _ (subset_closure hu.2) hs hz
    · exact Or.inl ⟨hu.1, hu.2, hs⟩
  let σ' : ((Fin N → ℝ) × W) ≃L[ℝ] ((Fin N → ℝ) × W) :=
    (ContinuousLinearEquiv.refl ℝ (Fin N → ℝ)).prodCongr P.σ
  have himg : σ' '' (slabBox c i ×ˢ P₁) = slabBox c i ×ˢ P₂ := by
    ext ⟨g, w⟩
    simp only [σ', mem_image, mem_prod, Prod.exists, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.coe_refl', id_eq, Prod.mk.injEq, P₁, P₂, mem_inter_iff,
      mem_ofPred_eq]
    constructor
    · rintro ⟨g', w', ⟨hg, hw, hs⟩, rfl, rfl⟩
      exact ⟨hg, P.mapsTo w' hw, by rw [P.sep_σ]; linarith⟩
    · rintro ⟨hg, hw, hs⟩
      exact ⟨g, P.σ w, ⟨hg, P.mapsTo w hw, by rw [P.sep_σ]; linarith⟩, rfl, P.σ_σ w⟩
  have hp := brouwerDegree_image_of_equivariant_eq σ' P.T (A := f) (P := slabBox c i ×ˢ P₁)
    fun u hu => by
      have hgi := (mem_slabBox.1 hu.1).1
      simp only [f, σ', collarMapN, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.coe_refl', id_eq]
      exact P.equivariant _ _ _ (max_eq_right hgi.2.le)
  rw [himg] at hp
  rw [hsplit]
  rcases hp with hp | hp <;> rw [hp]
  · exact ⟨_, rfl⟩
  · exact ⟨0, by ring⟩

/-- **The parity theorem for a cell with `N` walls**: under the collar hypotheses and with
pairing data for every wall, `Φ 0 ∘ χ` has even degree on the cell. -/
theorem CollarHypN.even_brouwerDegree_cellN (h : CollarHypN Φ χ c B)
    (P : ∀ i, WallPair Φ χ c B i) :
    Even (brouwerDegree (fun u => Φ 0 (χ u)) (cellBox N c ×ˢ B) 0) := by
  have hid := h.collar_identityN
  have hev : Even (∑ i, brouwerDegree (collarMapN Φ χ) (slabBox c i ×ˢ B) 0) :=
    Finset.even_sum _ fun i _ => h.even_brouwerDegree_slab (P i)
  rw [eq_neg_of_add_eq_zero_left hid]
  exact hev.neg

end Collar

end TopComb.Hyperoctahedral
