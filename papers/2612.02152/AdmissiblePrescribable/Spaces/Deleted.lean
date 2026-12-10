module

public import AdmissiblePrescribable.Spaces.Basic

@[expose] public section

/-!
# Symmetrized deleted products `Π^e_N` and chessboard complexes `Σ^e_N` (Blueprint §3.1)

* `PiSet r N e = Π^e_N`: tuples of points of `Δ_N` with pairwise disjoint supports whose support
  sizes fit `e` (paper Def. 2.1);
* `SigmaSet r N e = Σ^e_N`: points of the deleted join `J_N` whose support sizes fit `e`
  (paper Def. 2.2);
* `tw z i = t_i(z) = ∑_v z_{i,v}`, the join weights of `z ∈ J_N`.

Closedness and compactness are Blueprint Lemma 3.1; invariance is the last bullet of §3.1.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r : ℕ}

/-- The vector of support sizes `(|supp x_i|)_i`. -/
def suppCard {U : Type*} [Fintype U] (x : Fin r → U → ℝ) : Fin r → ℕ :=
  fun i => (supp (x i)).card

@[simp] theorem suppCard_apply {U : Type*} [Fintype U] (x : Fin r → U → ℝ) (i : Fin r) :
    suppCard x i = (supp (x i)).card := rfl

theorem suppCard_tupAct {U : Type*} [Fintype U] (π : Equiv.Perm (Fin r)) (x : Fin r → U → ℝ) :
    suppCard (tupAct π x) = tupAct π (suppCard x) := rfl

/-- **Symmetrized deleted product** `Π^e_N` (Blueprint §3.1, paper Def. 2.1). -/
def PiSet (r N : ℕ) (e : Fin r → ℕ) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | (∀ i, x i ∈ Simplex N) ∧ (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧
    Fits (suppCard x) e}

/-- **Symmetric multiple chessboard complex** `Σ^e_N` (Blueprint §3.1, paper Def. 2.2). -/
def SigmaSet (r N : ℕ) (e : Fin r → ℕ) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {z | z ∈ J r N ∧ Fits (suppCard z) e}

/-- The join weights `t_i(z) = ∑_v z_{i,v}`. -/
def tw {N : ℕ} (z : Fin r → Fin (N + 1) → ℝ) (i : Fin r) : ℝ := ∑ v, z i v

theorem mem_PiSet {N : ℕ} {e : Fin r → ℕ} {x : Fin r → Fin (N + 1) → ℝ} :
    x ∈ PiSet r N e ↔ (∀ i, x i ∈ Simplex N) ∧
      (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧ Fits (suppCard x) e := Iff.rfl

theorem mem_SigmaSet {N : ℕ} {e : Fin r → ℕ} {z : Fin r → Fin (N + 1) → ℝ} :
    z ∈ SigmaSet r N e ↔ z ∈ J r N ∧ Fits (suppCard z) e := Iff.rfl

theorem SigmaSet_subset_J (N : ℕ) (e : Fin r → ℕ) : SigmaSet r N e ⊆ J r N :=
  fun _ hz => hz.1

/-- `X_{N,k} = Π^{(k,…,k)}_N`. -/
theorem X_eq_PiSet (N k : ℕ) : X r N k = PiSet r N (fun _ => k) := by
  ext x
  simp only [mem_X, mem_PiSet, Fits, suppCard_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (h1 i).1, h2, ⟨1, fun i => (h1 i).2⟩⟩
  · rintro ⟨h1, h2, π, hπ⟩
    exact ⟨fun i => ⟨h1 i, hπ i⟩, h2⟩

/-! ### Closedness and compactness (Blueprint Lemma 3.1) -/

/-- On the nonnegative orthant, "support sizes fit `e`" is a closed condition. -/
theorem isClosed_nonneg_fits {N : ℕ} (e : Fin r → ℕ) :
    IsClosed {x : Fin r → Fin (N + 1) → ℝ | (∀ i v, 0 ≤ x i v) ∧ Fits (suppCard x) e} := by
  have : {x : Fin r → Fin (N + 1) → ℝ | (∀ i v, 0 ≤ x i v) ∧ Fits (suppCard x) e} =
      ⋃ π : Equiv.Perm (Fin r), ⋂ i, (fun x : Fin r → Fin (N + 1) → ℝ => x i) ⁻¹'
        {z | (∀ v, 0 ≤ z v) ∧ (supp z).card ≤ e (π i) + 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fits, suppCard_apply, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage]
    constructor
    · rintro ⟨h0, π, hπ⟩
      exact ⟨π, fun i => ⟨h0 i, hπ i⟩⟩
    · rintro ⟨π, hπ⟩
      exact ⟨fun i => (hπ i).1, π, fun i => (hπ i).2⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun π => isClosed_iInter fun i =>
    (isClosed_nonneg_card_supp_le _).preimage (continuous_apply i)

theorem isClosed_PiSet (N : ℕ) (e : Fin r → ℕ) : IsClosed (PiSet r N e) := by
  have : PiSet r N e = X r N N ∩
      {x : Fin r → Fin (N + 1) → ℝ | (∀ i v, 0 ≤ x i v) ∧ Fits (suppCard x) e} := by
    ext x
    simp only [mem_PiSet, mem_X, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun i => ⟨h1 i, ?_⟩, h2⟩, fun i => (h1 i).1, h3⟩
      exact (card_le_univ _).trans (by simp)
    · rintro ⟨⟨h1, h2⟩, _, h3⟩
      exact ⟨fun i => (h1 i).1, h2, h3⟩
  rw [this]
  exact (isClosed_X N N).inter (isClosed_nonneg_fits e)

theorem isCompact_PiSet (N : ℕ) (e : Fin r → ℕ) : IsCompact (PiSet r N e) :=
  isCompact_cube.of_isClosed_subset (isClosed_PiSet N e)
    fun _x hx i _ v _ => ⟨(hx.1 i).1 v, Simplex_le_one (hx.1 i) v⟩

theorem isClosed_SigmaSet (N : ℕ) (e : Fin r → ℕ) : IsClosed (SigmaSet r N e) := by
  have : SigmaSet r N e = J r N ∩
      {x : Fin r → Fin (N + 1) → ℝ | (∀ i v, 0 ≤ x i v) ∧ Fits (suppCard x) e} := by
    ext z
    simp only [mem_SigmaSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [this]
  exact (isClosed_J N).inter (isClosed_nonneg_fits e)

theorem isCompact_SigmaSet (N : ℕ) (e : Fin r → ℕ) : IsCompact (SigmaSet r N e) :=
  (isCompact_J N).of_isClosed_subset (isClosed_SigmaSet N e) (SigmaSet_subset_J N e)

/-! ### Invariance -/

theorem tupAct_mem_PiSet {N : ℕ} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ PiSet r N e) : tupAct π x ∈ PiSet r N e := by
  refine ⟨fun i => hx.1 _, fun i j hij => hx.2.1 _ _ (by simpa using hij), ?_⟩
  rw [suppCard_tupAct, fits_tupAct_left_iff]
  exact hx.2.2

theorem tupAct_mem_PiSet_iff {N : ℕ} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {x : Fin r → Fin (N + 1) → ℝ} : tupAct π x ∈ PiSet r N e ↔ x ∈ PiSet r N e :=
  ⟨fun h => by simpa using tupAct_mem_PiSet π.symm h, tupAct_mem_PiSet π⟩

theorem tupAct_mem_SigmaSet {N : ℕ} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ SigmaSet r N e) : tupAct π z ∈ SigmaSet r N e := by
  refine ⟨tupAct_mem_J π hz.1, ?_⟩
  rw [suppCard_tupAct, fits_tupAct_left_iff]
  exact hz.2

theorem tupAct_mem_SigmaSet_iff {N : ℕ} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {z : Fin r → Fin (N + 1) → ℝ} : tupAct π z ∈ SigmaSet r N e ↔ z ∈ SigmaSet r N e :=
  ⟨fun h => by simpa using tupAct_mem_SigmaSet π.symm h, tupAct_mem_SigmaSet π⟩

/-! ### Join weights -/

@[simp] theorem tw_apply {N : ℕ} (z : Fin r → Fin (N + 1) → ℝ) (i : Fin r) :
    tw z i = ∑ v, z i v := rfl

theorem tw_tupAct {N : ℕ} (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (N + 1) → ℝ) :
    tw (tupAct π z) = tupAct π (tw z) := rfl

theorem continuous_tw {N : ℕ} : Continuous (tw : (Fin r → Fin (N + 1) → ℝ) → Fin r → ℝ) :=
  continuous_pi fun i => continuous_finsetSum _ fun v _ =>
    (continuous_apply v).comp (continuous_apply i)

theorem tw_nonneg {N : ℕ} {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) (i : Fin r) :
    0 ≤ tw z i :=
  Finset.sum_nonneg fun v _ => hz.1 i v

theorem sum_tw {N : ℕ} {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) : ∑ i, tw z i = 1 :=
  hz.2.1

/-- On `J_N`, `t_i(z) = 0` iff `z_i = 0`. -/
theorem tw_eq_zero_iff {N : ℕ} {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N) (i : Fin r) :
    tw z i = 0 ↔ z i = 0 := by
  rw [tw_apply, Finset.sum_eq_zero_iff_of_nonneg fun v _ => hz.1 i v]
  simp [funext_iff]

/-- Normalizing a nonzero block of `z ∈ J_N` gives a point of `Δ_N` with the same support. -/
theorem inv_tw_smul_mem_Simplex {N : ℕ} {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ J r N)
    {i : Fin r} (hi : 0 < tw z i) : (tw z i)⁻¹ • z i ∈ Simplex N := by
  refine ⟨fun v => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hi.le) (hz.1 i v)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hi.ne'

theorem supp_inv_tw_smul {N : ℕ} {z : Fin r → Fin (N + 1) → ℝ} {i : Fin r} (hi : 0 < tw z i) :
    supp ((tw z i)⁻¹ • z i) = supp (z i) :=
  supp_smul (inv_ne_zero hi.ne') _

end AdmissiblePrescribable

end
