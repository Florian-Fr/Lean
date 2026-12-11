module

public import TopComb.Spaces.Join
public import AdmissiblePrescribable.Spaces.Model
public import AdmissiblePrescribable.Decomp.Staircase
public import TopComb.Basic.Rep

@[expose] public section

/-!
# The staircase complex `𝒦` (Blueprint §6: Def. 6.1, Lemmas 6.2–6.4)

The vertex set is `U = Fin r → Fin (N + 1)` with the componentwise order and the action
`tupAct` of Blueprint 1.2. We define:

* `stairProj c i = c_i = {w i | w ∈ c}`;
* `IsStairFace k c` (Def. 6.1): `c` is a nonempty chain whose projections `c_i` are pairwise
  disjoint and have at most `k + 1` elements; `stairFaces r N k` is the set of faces;
* `stairU0 r N = U₀`: the tuples with pairwise distinct entries;
* `gvert φ = pr (1_{S_φ}) ∈ W_r` (Lemma 6.4), with `S_φ = oneSet φ`.

We prove:

* Lemma 6.2 (a)–(f): `IsStairFace.mono`, `IsStairFace.map`, `isStairFace_singleton`
  (a); `IsStairFace.mem_stairU0` (b); `tupAct_mem_stairU0`, `eq_one_of_tupAct_eq` (c);
  `IsStairFace.tupAct_eq` (d); `IsStairFace.card_le_aux`, `IsStairFace.card_le` (e);
  `IsStairFace.eq_one_of_map_eq` (f);
* Lemma 6.3 (`Theta_mem_realization`): `Θ(x) ∈ |𝒦|` for `x ∈ X_{N,k}`, and the equivariance
  `Theta_tupAct_apply`;
* Lemma 6.4 (`gvert_tupAct`, `sum_smul_gvert_ne_zero`, `sum_smul_gvert_ne_zero_of_mem_Y`);
* the reindexing identities `sum_Theta_tupAct_smul` and `sum_qAct_smul` used for the
  equivariance of the maps of Prop. 6.5 and Prop. 7.1.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {r N k : ℕ}

/-! ### Definition 6.1 -/

/-- The projection `c_i = {w i | w ∈ c}` of a finite set of vertices (Blueprint Def. 6.1). -/
def stairProj (c : Finset (Fin r → Fin (N + 1))) (i : Fin r) : Finset (Fin (N + 1)) :=
  c.image fun w => w i

/-- **Definition 6.1** (faces of the staircase complex). A finite set `c` of vertices
`w : Fin r → Fin (N + 1)` is a face if it is nonempty, a chain for the componentwise order, its
projections `c_i` are pairwise disjoint, and `|c_i| ≤ k + 1` for all `i`. -/
def IsStairFace (k : ℕ) (c : Finset (Fin r → Fin (N + 1))) : Prop :=
  c.Nonempty ∧ (∀ w ∈ c, ∀ w' ∈ c, w ≤ w' ∨ w' ≤ w) ∧
    (∀ i j, i ≠ j → Disjoint (stairProj c i) (stairProj c j)) ∧ ∀ i, #(stairProj c i) ≤ k + 1

/-- The staircase complex `𝒦` of Blueprint Def. 6.1, as its set of faces. -/
def stairFaces (r N k : ℕ) : Set (Finset (Fin r → Fin (N + 1))) :=
  {c | IsStairFace k c}

/-- `U₀`: the vertices `w` with pairwise distinct entries (Blueprint Def. 6.1). -/
def stairU0 (r N : ℕ) : Set (Fin r → Fin (N + 1)) :=
  {w | Function.Injective w}

section Faces

variable {c c' : Finset (Fin r → Fin (N + 1))}

@[simp] theorem mem_stairFaces : c ∈ stairFaces r N k ↔ IsStairFace k c := Iff.rfl

theorem mem_stairProj {i : Fin r} {v : Fin (N + 1)} : v ∈ stairProj c i ↔ ∃ w ∈ c, w i = v := by
  simp [stairProj]

theorem apply_mem_stairProj {w : Fin r → Fin (N + 1)} (hw : w ∈ c) (i : Fin r) :
    w i ∈ stairProj c i :=
  mem_image_of_mem _ hw

theorem stairProj_mono (h : c' ⊆ c) (i : Fin r) : stairProj c' i ⊆ stairProj c i :=
  image_subset_image h

theorem stairProj_map (π : Equiv.Perm (Fin r)) (c : Finset (Fin r → Fin (N + 1))) (i : Fin r) :
    stairProj (c.map (tupActEquiv π).toEmbedding) i = stairProj c (π.symm i) := by
  rw [stairProj, map_eq_image, image_image]
  rfl

theorem tupAct_le_tupAct (π : Equiv.Perm (Fin r)) {w w' : Fin r → Fin (N + 1)} (h : w ≤ w') :
    tupAct π w ≤ tupAct π w' :=
  fun i => h (π.symm i)

/-! ### Lemma 6.2 -/

theorem IsStairFace.nonempty (hc : IsStairFace k c) : c.Nonempty := hc.1

/-- **Lemma 6.2(a)**: faces are closed under nonempty subsets. -/
theorem IsStairFace.mono (hc : IsStairFace k c) (h : c' ⊆ c) (hne : c'.Nonempty) :
    IsStairFace k c' :=
  ⟨hne, fun w hw w' hw' => hc.2.1 w (h hw) w' (h hw'),
    fun i j hij => (hc.2.2.1 i j hij).mono (stairProj_mono h i) (stairProj_mono h j),
    fun i => (card_le_card (stairProj_mono h i)).trans (hc.2.2.2 i)⟩

/-- **Lemma 6.2(a)**: `𝒦` is `𝔖_r`-invariant. -/
theorem IsStairFace.map (hc : IsStairFace k c) (π : Equiv.Perm (Fin r)) :
    IsStairFace k (c.map (tupActEquiv π).toEmbedding) := by
  refine ⟨hc.1.map, ?_, fun i j hij => ?_, fun i => ?_⟩
  · intro w hw w' hw'
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
    obtain ⟨u', hu', rfl⟩ := mem_map.1 hw'
    rcases hc.2.1 u hu u' hu' with h | h
    · exact Or.inl (tupAct_le_tupAct π h)
    · exact Or.inr (tupAct_le_tupAct π h)
  · rw [stairProj_map, stairProj_map]
    exact hc.2.2.1 _ _ fun h => hij (π.symm.injective h)
  · rw [stairProj_map]
    exact hc.2.2.2 _

/-- **Lemma 6.2(a)**: `{w}` is a face for every `w ∈ U₀`. -/
theorem isStairFace_singleton {w : Fin r → Fin (N + 1)} (hw : w ∈ stairU0 r N) :
    IsStairFace k {w} := by
  refine ⟨singleton_nonempty w, ?_, fun i j hij => ?_, fun i => ?_⟩
  · intro u hu u' hu'
    rw [mem_singleton] at hu hu'
    subst hu hu'
    exact Or.inl le_rfl
  · simp only [stairProj, image_singleton, disjoint_singleton]
    exact fun h => hij (hw h)
  · simp [stairProj]

/-- **Lemma 6.2(b)**: every face lies in `U₀`. -/
theorem IsStairFace.mem_stairU0 (hc : IsStairFace k c) {w : Fin r → Fin (N + 1)} (hw : w ∈ c) :
    w ∈ stairU0 r N := by
  intro i j hij
  by_contra hne
  refine disjoint_left.1 (hc.2.2.1 i j hne) (apply_mem_stairProj hw i) ?_
  rw [hij]
  exact apply_mem_stairProj hw j

/-- **Lemma 6.2(c)**: `U₀` is invariant. -/
theorem tupAct_mem_stairU0 (π : Equiv.Perm (Fin r)) {w : Fin r → Fin (N + 1)}
    (hw : w ∈ stairU0 r N) : tupAct π w ∈ stairU0 r N :=
  Function.Injective.comp hw π.symm.injective

/-- **Lemma 6.2(c)**: `𝔖_r` acts freely on `U₀`. -/
theorem eq_one_of_tupAct_eq {w : Fin r → Fin (N + 1)} (hw : w ∈ stairU0 r N)
    {π : Equiv.Perm (Fin r)} (h : tupAct π w = w) : π = 1 := by
  have h1 : ∀ i, π.symm i = i := fun i => hw (congrFun h i)
  refine Equiv.ext fun i => ?_
  have := h1 (π i)
  rw [Equiv.symm_apply_apply] at this
  rw [Equiv.Perm.one_apply]
  exact this.symm

/-- **Lemma 6.2(d)**: a face contains at most one point of each orbit. -/
theorem IsStairFace.tupAct_eq (hc : IsStairFace k c) {w : Fin r → Fin (N + 1)} (hw : w ∈ c)
    {π : Equiv.Perm (Fin r)} (hπw : tupAct π w ∈ c) : tupAct π w = w := by
  have hsum : ∑ i, ((tupAct π w i : Fin (N + 1)) : ℕ) = ∑ i, (w i : ℕ) :=
    sum_tupAct π (fun i => (w i : ℕ))
  funext i
  rcases hc.2.1 _ hπw _ hw with h | h
  · exact Fin.ext ((sum_eq_sum_iff_of_le fun j _ => Fin.le_iff_val_le_val.1 (h j)).1 hsum i
      (mem_univ i))
  · exact Fin.ext ((sum_eq_sum_iff_of_le fun j _ => Fin.le_iff_val_le_val.1 (h j)).1 hsum.symm i
      (mem_univ i)).symm

/-- **Lemma 6.2(e)**, first inequality: `|c| ≤ 1 + ∑ᵢ (|cᵢ| - 1)`. The rank
`w ↦ ∑ᵢ #{a ∈ cᵢ | a < wᵢ}` is strictly increasing along the chain `c`. -/
theorem IsStairFace.card_le_aux (hc : IsStairFace k c) :
    #c ≤ ∑ i, (#(stairProj c i) - 1) + 1 := by
  classical
  set M := ∑ i, (#(stairProj c i) - 1) with hM
  let rk : (Fin r → Fin (N + 1)) → ℕ := fun w => ∑ i, #((stairProj c i).filter (· < w i))
  have hrk_le : ∀ w ∈ c, rk w ≤ M := by
    intro w hw
    refine sum_le_sum fun i _ => ?_
    have hsub : (stairProj c i).filter (· < w i) ⊆ (stairProj c i).erase (w i) := by
      intro v hv
      rw [mem_filter] at hv
      exact mem_erase.2 ⟨hv.2.ne, hv.1⟩
    exact (card_le_card hsub).trans (card_erase_of_mem (apply_mem_stairProj hw i)).le
  have hrk_lt : ∀ w ∈ c, ∀ w' ∈ c, w ≤ w' → w ≠ w' → rk w < rk w' := by
    intro w hw w' hw' hle hne
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ w' i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hsub : ∀ j, (stairProj c j).filter (· < w j) ⊆ (stairProj c j).filter (· < w' j) := by
      intro j v hv
      rw [mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.trans_le (hle j)⟩
    refine sum_lt_sum (fun j _ => card_le_card (hsub j)) ⟨i, mem_univ _, card_lt_card ?_⟩
    rw [ssubset_iff_of_subset (hsub i)]
    refine ⟨w i, mem_filter.2 ⟨apply_mem_stairProj hw i, lt_of_le_of_ne (hle i) hi⟩, ?_⟩
    rw [mem_filter]
    exact fun h => lt_irrefl _ h.2
  have hinj : Set.InjOn rk (c : Set (Fin r → Fin (N + 1))) := by
    intro w hw w' hw' h
    by_contra hne
    rcases hc.2.1 w hw w' hw' with hle | hle
    · exact (hrk_lt w hw w' hw' hle hne).ne h
    · exact (hrk_lt w' hw' w hw hle (Ne.symm hne)).ne h.symm
  have := card_le_card_of_injOn rk (t := range (M + 1))
    (fun w hw => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (hrk_le w hw)))) hinj
  simpa using this

/-- **Lemma 6.2(e)**: a face has at most `r k + 1` vertices. -/
theorem IsStairFace.card_le (hc : IsStairFace k c) : #c ≤ r * k + 1 := by
  refine hc.card_le_aux.trans (Nat.add_le_add_right ?_ 1)
  calc ∑ i, (#(stairProj c i) - 1) ≤ ∑ _i : Fin r, k :=
        sum_le_sum fun i _ => by have := hc.2.2.2 i; omega
    _ = r * k := by simp

/-- **Lemma 6.2(f)**: only `π = 1` maps a face onto itself. -/
theorem IsStairFace.eq_one_of_map_eq (hc : IsStairFace k c) {π : Equiv.Perm (Fin r)}
    (h : c.map (tupActEquiv π).toEmbedding = c) : π = 1 := by
  obtain ⟨w, hw⟩ := hc.1
  have hπw : tupAct π w ∈ c := by
    rw [← h]
    exact mem_map_of_mem _ hw
  exact eq_one_of_tupAct_eq (hc.mem_stairU0 hw) (hc.tupAct_eq hw hπw)

end Faces

/-! ### Lemma 6.3 -/

theorem Theta_zero (w : Fin r → Fin (N + 1)) :
    Theta (0 : Fin r → Fin (N + 1) → ℝ) w = 0 := by
  simpa using Theta_smul le_rfl (0 : Fin r → Fin (N + 1) → ℝ) w

/-- Equivariance of `Θ` (Blueprint Lemma 6.3): `Θ(π • A) = π • Θ(A)` for the action
`(π • p)(w) = p(π⁻¹ • w)` on `ℝ^U`. -/
theorem Theta_tupAct_apply (π : Equiv.Perm (Fin r)) (A : Fin r → Fin (N + 1) → ℝ)
    (w : Fin r → Fin (N + 1)) : Theta (tupAct π A) w = Theta A (tupAct π⁻¹ w) := by
  rw [← Theta_tupAct π A (tupAct π⁻¹ w), tupAct_tupAct_inv]

/-- **Lemma 6.3** (staircase coordinates on `X`): for `x ∈ X_{N,k}`, the vector `Θ(x)` lies in
the realization `|𝒦|` of the staircase complex. -/
theorem Theta_mem_realization (hr : 0 < r) {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ X r N k) :
    Theta x ∈ Realization (stairFaces r N k) := by
  have hx0 : ∀ i v, 0 ≤ x i v := fun i v => (hx.1 i).1.1 v
  have hsum : ∑ w, Theta x w = 1 := sum_Theta hr hx0 fun i => (hx.1 i).1.2
  have hpos : ∀ w ∈ supp (Theta x), 0 < Theta x w := fun w hw =>
    lt_of_le_of_ne Theta_nonneg (Ne.symm (mem_supp.1 hw))
  have hproj : ∀ i, stairProj (supp (Theta x)) i ⊆ supp (x i) := by
    intro i v hv
    obtain ⟨w, hw, rfl⟩ := mem_stairProj.1 hv
    exact mem_supp.2 (pos_of_Theta_pos (hpos w hw) i).ne'
  refine ⟨fun w => Theta_nonneg, hsum, ?_, ?_, fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := Theta x)
      (by rw [hsum]; exact one_ne_zero)
    exact ⟨w, mem_supp.2 hw⟩
  · intro w hw w' hw'
    by_cases heq : w = w'
    · exact Or.inl heq.le
    · exact isChain_Theta_pos hx0 (hpos w hw) (hpos w' hw') heq
  · exact (hx.2 i j hij).mono (hproj i) (hproj j)
  · exact (card_le_card (hproj i)).trans (hx.1 i).2

/-! ### Reindexing sums -/

private theorem tupAct_finsetSum {M ι : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin r))
    (s : Finset ι) (y : ι → Fin r → M) :
    tupAct π (∑ k ∈ s, y k) = ∑ k ∈ s, tupAct π (y k) := by
  funext i
  simp only [tupAct_apply, Finset.sum_apply]

/-- Equivariance of `A ↦ ∑_w Θ(A)(w) f(w)` for equivariant vertex values `f`. -/
theorem sum_Theta_tupAct_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (π : Equiv.Perm (Fin r)) (A : Fin r → Fin (N + 1) → ℝ)
    {f : (Fin r → Fin (N + 1)) → Fin r → M} (hf : ∀ w, f (tupAct π w) = tupAct π (f w)) :
    ∑ w, Theta (tupAct π A) w • f w = tupAct π (∑ w, Theta A w • f w) := by
  calc ∑ w, Theta (tupAct π A) w • f w
      = ∑ w, Theta (tupAct π A) (tupAct π w) • f (tupAct π w) :=
        (Equiv.sum_comp (tupActEquiv π) (fun w => Theta (tupAct π A) w • f w)).symm
    _ = ∑ w, tupAct π (Theta A w • f w) := by simp only [Theta_tupAct, hf, tupAct_smul]
    _ = tupAct π (∑ w, Theta A w • f w) := (tupAct_finsetSum π _ _).symm

/-- Equivariance of `B ↦ ∑_φ B_φ g(φ)` for equivariant vertex values `g`. -/
theorem sum_qAct_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (π : Equiv.Perm (Fin r))
    (B : (Fin r → Fin (r + 1)) → ℝ) {g : (Fin r → Fin (r + 1)) → Fin r → M}
    (hg : ∀ φ, g (tupAct π φ) = tupAct π (g φ)) :
    ∑ φ, qAct π B φ • g φ = tupAct π (∑ φ, B φ • g φ) := by
  calc ∑ φ, qAct π B φ • g φ = ∑ φ, qAct π B (tupAct π φ) • g (tupAct π φ) :=
        (Equiv.sum_comp (tupActEquiv π) (fun φ => qAct π B φ • g φ)).symm
    _ = ∑ φ, tupAct π (B φ • g φ) := by
        simp only [qAct_apply, tupAct_symm_tupAct, hg, tupAct_smul]
    _ = tupAct π (∑ φ, B φ • g φ) := (tupAct_finsetSum π _ _).symm

/-! ### Lemma 6.4 -/

/-- The vertex values on `Y` (Blueprint Lemma 6.4): `g(φ) = pr(1_{S_φ}) ∈ W_r`, where
`S_φ = oneSet φ` is the paper's `φ⁻¹(2)`. -/
def gvert (φ : Fin r → Fin (r + 1)) : Fin r → ℝ :=
  pr fun i => if i ∈ oneSet φ then (1 : ℝ) else 0

theorem sum_gvert (φ : Fin r → Fin (r + 1)) : ∑ i, gvert φ i = 0 :=
  sum_pr _

/-- **Lemma 6.4(a)**: `g(σ • φ) = σ • g(φ)`. -/
theorem gvert_tupAct (σ : Equiv.Perm (Fin r)) (φ : Fin r → Fin (r + 1)) :
    gvert (tupAct σ φ) = tupAct σ (gvert φ) := by
  rw [gvert, gvert, ← pr_tupAct]
  congr 1
  funext i
  simp only [mem_oneSet, tupAct_apply]

/-- **Lemma 6.4(b)**: for a nonempty chain `τ` in `Q_{≺1̂}` and weights `β ≥ 0` on `τ` with
`∑ β = 1`, the convex combination `∑_{φ ∈ τ} β_φ g(φ)` is nonzero. -/
theorem sum_smul_gvert_ne_zero (hr : 0 < r) {dd : Fin r → ℕ}
    {τ : Finset (Fin r → Fin (r + 1))} (hne : τ.Nonempty) (hQ : ∀ φ ∈ τ, φ ∈ Qlt dd)
    (hc : ∀ φ ∈ τ, ∀ ψ ∈ τ, Pre φ ψ ∨ Pre ψ φ) {β : (Fin r → Fin (r + 1)) → ℝ}
    (hβ : ∑ φ ∈ τ, β φ = 1) : ∑ φ ∈ τ, β φ • gvert φ ≠ 0 := by
  classical
  have h01 : ∀ φ ∈ τ, ∀ i, (φ i : ℕ) ≤ 1 := fun φ hφ => (mem_Qlt_iff.1 (hQ φ hφ)).1
  obtain ⟨φ₁, hφ₁, hmin⟩ := τ.exists_min_image (fun φ => #(oneSet φ)) hne
  obtain ⟨φ₂, hφ₂, hmax⟩ := τ.exists_max_image (fun φ => #(oneSet φ)) hne
  -- `S_{φ₁}` is the smallest and `S_{φ₂}` the largest set of the chain.
  have hsub₁ : ∀ φ ∈ τ, oneSet φ₁ ⊆ oneSet φ := by
    intro φ hφ
    rcases hc φ hφ φ₁ hφ₁ with h | h
    · exact (pre_iff_oneSet_subset (h01 φ hφ) (h01 φ₁ hφ₁)).1 h
    · have h' := (pre_iff_oneSet_subset (h01 φ₁ hφ₁) (h01 φ hφ)).1 h
      rw [eq_of_subset_of_card_le h' (hmin φ hφ)]
  have hsub₂ : ∀ φ ∈ τ, oneSet φ ⊆ oneSet φ₂ := by
    intro φ hφ
    rcases hc φ hφ φ₂ hφ₂ with h | h
    · have h' := (pre_iff_oneSet_subset (h01 φ hφ) (h01 φ₂ hφ₂)).1 h
      rw [eq_of_subset_of_card_le h' (hmax φ hφ)]
    · exact (pre_iff_oneSet_subset (h01 φ₂ hφ₂) (h01 φ hφ)).1 h
  obtain ⟨i, hi⟩ := (mem_Qlt_iff.1 (hQ φ₁ hφ₁)).2.1
  obtain ⟨j, hj⟩ : ∃ j, j ∉ oneSet φ₂ := by
    by_contra h
    push Not at h
    have h1 : #(univ : Finset (Fin r)) ≤ #(oneSet φ₂) := card_le_card fun j _ => h j
    have h2 := (mem_Qlt_iff.1 (hQ φ₂ hφ₂)).2.2
    have h3 := s_lt hr dd
    rw [card_univ, Fintype.card_fin] at h1
    omega
  set v : Fin r → ℝ := ∑ φ ∈ τ, β φ • fun l => if l ∈ oneSet φ then (1 : ℝ) else 0 with hv
  have hpr : ∑ φ ∈ τ, β φ • gvert φ = pr v := by
    rw [hv, pr_sum]
    simp only [pr_smul, gvert]
  have hvi : v i = 1 := by
    rw [hv, Finset.sum_apply]
    refine (sum_congr rfl fun φ hφ => ?_).trans hβ
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ite_eq_left (hsub₁ φ hφ hi), mul_one]
  have hvj : v j = 0 := by
    rw [hv, Finset.sum_apply]
    refine sum_eq_zero fun φ hφ => ?_
    have : j ∉ oneSet φ := fun h => hj (hsub₂ φ hφ h)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ite_eq_right this, mul_zero]
  rw [hpr]
  intro h
  have := pr_eq_zero_iff.1 h i j
  rw [hvi, hvj] at this
  exact one_ne_zero this

/-- **Lemma 6.4(b)** for points of `Y`: `∑_φ y_φ g(φ) ≠ 0` for `y ∈ Y`. -/
theorem sum_smul_gvert_ne_zero_of_mem_Y (hr : 0 < r) {dd : Fin r → ℕ}
    {y : (Fin r → Fin (r + 1)) → ℝ} (hy : y ∈ Y dd) : ∑ φ, y φ • gvert φ ≠ 0 := by
  have hsum : ∑ φ ∈ supp y, y φ = 1 := by
    rw [← hy.2.2.1]
    exact sum_subset (subset_univ _) fun φ _ hφ => notMem_supp.1 hφ
  have hsupp : ∑ φ, y φ • gvert φ = ∑ φ ∈ supp y, y φ • gvert φ :=
    (sum_subset (subset_univ _) fun φ _ hφ => by rw [notMem_supp.1 hφ, zero_smul]).symm
  rw [hsupp]
  refine sum_smul_gvert_ne_zero hr ?_ (fun φ hφ => hy.2.1 φ (mem_supp.1 hφ))
    (fun φ hφ ψ hψ => hy.2.2.2 φ ψ (mem_supp.1 hφ) (mem_supp.1 hψ)) hsum
  obtain ⟨φ, -, hφ⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := y)
    (by rw [hy.2.2.1]; exact one_ne_zero)
  exact ⟨φ, mem_supp.2 hφ⟩

end AdmissiblePrescribable

end
