module

public import AdmissiblePrescribable.PLApprox.Map
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

/-!
# Generic values (PLApproxInput, step 4)

For a tuple `D = (D₁, …, D_r)` of finite sets of lattice points and values `Y`, `InjD Y D` says
that the lifted values `Ŷ b = (Y b, 1) ∈ ℝ^{d+1}` satisfy: if `∑_{b ∈ Dᵢ} cᵢ b • Ŷ b = v` for all
`i`, then all `cᵢ b` vanish (and `v = 0`). For pairwise disjoint `Dᵢ ⊆ Lat` with `#Dᵢ ≤ d + 1` and
`∑ #Dᵢ ≤ (r - 1)(d + 1)` (`Adm`), this holds for a dense set of `Y` (`dense_gen`).

* `InjD` is the injectivity of the coincidence matrix `cMat Y D`, whose entries are affine in `Y`.
* `dense_det_ne_zero`: a determinant with entries affine in `y`, nonzero somewhere, is nonzero on
  a dense set (restricted to a line it is a univariate polynomial).
* `injD_vert`: the witness. Send `Dᵢ` injectively to vertices of the standard simplex
  `0, e₁, …, e_d`, such that every vertex is missed by some `Dᵢ` (`exists_assign`, possible since
  `∑ (d + 1 - #Dᵢ) ≥ d + 1`).
-/

noncomputable section

open Finset Polynomial Matrix

namespace AdmissiblePrescribable

namespace PLApprox

variable {N d r : ℕ}

/-! ### Polynomial genericity -/

/-- A determinant whose entries are affine in `y`, nonzero at some point, is nonzero on a dense
set. -/
theorem dense_det_ne_zero {ι V : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    (A : V → Matrix ι ι ℝ)
    (hA : ∀ y₀ y₁ : V, ∀ τ : ℝ, ∀ i j,
      A (y₀ + τ • (y₁ - y₀)) i j = A y₀ i j + τ * (A y₁ i j - A y₀ i j))
    {y₁ : V} (h₁ : (A y₁).det ≠ 0) : Dense {y | (A y).det ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨y₀, hy₀⟩
  by_contra hne
  have h0 : ∀ y ∈ U, (A y).det = 0 := fun y hy => by
    by_contra h
    exact hne ⟨y, hy, h⟩
  let P : ℝ[X] := (Matrix.of fun i j => Polynomial.C (A y₀ i j) + Polynomial.X * Polynomial.C (A y₁ i j - A y₀ i j)).det
  have hP : ∀ τ : ℝ, P.eval τ = (A (y₀ + τ • (y₁ - y₀))).det := by
    intro τ
    simp only [P]
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [hA]
  have hc : Continuous fun τ : ℝ => y₀ + τ • (y₁ - y₀) := by fun_prop
  have hmem : (fun τ : ℝ => y₀ + τ • (y₁ - y₀)) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hy₀)
  have hP0 : P = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((infinite_of_mem_nhds _ hmem).mono fun τ hτ => ?_)
    show IsRoot P τ
    rw [IsRoot.def, hP]
    exact h0 _ hτ
  apply h₁
  have e : y₀ + (1 : ℝ) • (y₁ - y₀) = y₁ := by rw [one_smul]; abel
  have := hP 1
  rw [hP0, eval_zero, e] at this
  exact this.symm

/-- A finite intersection of open dense sets is dense. -/
theorem dense_biInter_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {U : ι → Set X}
    (ho : ∀ i ∈ s, IsOpen (U i)) (hd : ∀ i ∈ s, Dense (U i)) : Dense (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.set_biInter_insert]
    exact (hd j (mem_insert_self _ _)).inter_of_isOpen_left
      (ih (fun i hi => ho i (mem_insert_of_mem hi)) fun i hi => hd i (mem_insert_of_mem hi))
      (ho j (mem_insert_self _ _))

/-! ### The coincidence matrix -/

/-- The lifted value `(Y b, 1) ∈ ℝ^{d+1}`. -/
def hatY (Y : (Fin N → ℤ) → Fin d → ℝ) (b : Fin N → ℤ) : Fin (d + 1) → ℝ :=
  fun k => if h : (k : ℕ) < d then Y b ⟨k, h⟩ else 1

/-- Column labels of the coincidence matrix: the points of the `Dᵢ`, and `d + 1` coordinates. -/
abbrev Cols (d : ℕ) (D : Fin r → Finset (Fin N → ℤ)) := (Σ i, ↥(D i)) ⊕ Fin (d + 1)

/-- The coincidence matrix: `(c, v) ↦ (∑_{b ∈ Dᵢ} cᵢ b • Ŷ b - v)ᵢ`. -/
def cMat (Y : (Fin N → ℤ) → Fin d → ℝ) (D : Fin r → Finset (Fin N → ℤ)) :
    Matrix (Fin r × Fin (d + 1)) (Cols d D) ℝ :=
  Matrix.of fun a => Sum.elim (fun p => if p.1 = a.1 then hatY Y p.2 a.2 else 0)
    (fun k => if k = a.2 then -1 else 0)

/-- `D` is generic for `Y`: the coincidence matrix is injective. -/
def InjD (Y : (Fin N → ℤ) → Fin d → ℝ) (D : Fin r → Finset (Fin N → ℤ)) : Prop :=
  ∀ c : Cols d D → ℝ, cMat Y D *ᵥ c = 0 → c = 0

theorem cMat_mulVec (Y : (Fin N → ℤ) → Fin d → ℝ) (D : Fin r → Finset (Fin N → ℤ))
    (c : Cols d D → ℝ) (a : Fin r) (k : Fin (d + 1)) :
    (cMat Y D *ᵥ c) (a, k) = ∑ b : ↥(D a), hatY Y b k * c (Sum.inl ⟨a, b⟩) - c (Sum.inr k) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cMat, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma, ite_mul, zero_mul, neg_one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_eq_single a fun j hj => by simp [hj], sub_eq_add_neg]
  simp

theorem InjD.eq_zero {Y : (Fin N → ℤ) → Fin d → ℝ} {D : Fin r → Finset (Fin N → ℤ)}
    (h : InjD Y D) (c : Fin r → (Fin N → ℤ) → ℝ) (v : Fin (d + 1) → ℝ)
    (hc : ∀ i, ∑ b ∈ D i, c i b • hatY Y b = v) : ∀ i, ∀ b ∈ D i, c i b = 0 := by
  have h0 := h (Sum.elim (fun p => c p.1 p.2) v) (by
    funext ⟨a, k⟩
    rw [cMat_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    have := congrFun (hc a) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, ← Finset.sum_coe_sort (D a)]
    simp [mul_comm])
  intro i b hb
  have := congrFun h0 (Sum.inl ⟨i, ⟨b, hb⟩⟩)
  simpa using this

theorem cMat_line (Y₀ Y₁ : (Fin N → ℤ) → Fin d → ℝ) (τ : ℝ) (D : Fin r → Finset (Fin N → ℤ))
    (a : Fin r × Fin (d + 1)) (c : Cols d D) :
    cMat (Y₀ + τ • (Y₁ - Y₀)) D a c = cMat Y₀ D a c + τ * (cMat Y₁ D a c - cMat Y₀ D a c) := by
  rcases c with ⟨j, b⟩ | k
  · simp only [cMat, Matrix.of_apply, Sum.elim_inl, hatY]
    split_ifs <;> simp
  · simp only [cMat, Matrix.of_apply, Sum.elim_inr]
    split_ifs <;> simp

theorem continuous_cMat (D : Fin r → Finset (Fin N → ℤ)) :
    Continuous fun Y : (Fin N → ℤ) → Fin d → ℝ => cMat Y D := by
  refine continuous_pi fun a => continuous_pi fun c => ?_
  rcases c with ⟨j, b⟩ | k
  · simp only [cMat, Matrix.of_apply, Sum.elim_inl, hatY]
    split_ifs
    · exact (continuous_apply _).comp (continuous_apply _)
    · exact continuous_const
    · exact continuous_const
  · exact continuous_const

/-- If `det (B * cMat Y D) ≠ 0` then `D` is generic for `Y`. -/
theorem injD_of_det {Y : (Fin N → ℤ) → Fin d → ℝ} {D : Fin r → Finset (Fin N → ℤ)}
    (B : Matrix (Cols d D) (Fin r × Fin (d + 1)) ℝ) (h : (B * cMat Y D).det ≠ 0) : InjD Y D := by
  intro c hc
  by_contra hne
  exact h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hne, by rw [← Matrix.mulVec_mulVec, hc,
    Matrix.mulVec_zero]⟩)

theorem det_gram_ne_zero {Y : (Fin N → ℤ) → Fin d → ℝ} {D : Fin r → Finset (Fin N → ℤ)}
    (h : InjD Y D) : ((cMat Y D).transpose * cMat Y D).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hc
  apply h
  have : c ⬝ᵥ (((cMat Y D).transpose * cMat Y D) *ᵥ c) = 0 := by rw [hMc, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
  exact dotProduct_self_eq_zero.1 this

/-- The set of `Y` for which `D` is generic is dense, provided some witness exists. -/
theorem dense_injD {D : Fin r → Finset (Fin N → ℤ)} {Y₁ : (Fin N → ℤ) → Fin d → ℝ}
    (h₁ : InjD Y₁ D) :
    ∃ V : Set ((Fin N → ℤ) → Fin d → ℝ), IsOpen V ∧ Dense V ∧ ∀ Y ∈ V, InjD Y D := by
  classical
  let B := (cMat Y₁ D).transpose
  refine ⟨{Y | (B * cMat Y D).det ≠ 0}, ?_, ?_, fun Y hY => injD_of_det B hY⟩
  · exact isOpen_ne_fun ((continuous_const.matrix_mul (continuous_cMat D)).matrix_det)
      continuous_const
  · refine dense_det_ne_zero (fun Y => B * cMat Y D) (fun Y₀ Y₂ τ i j => ?_)
      (det_gram_ne_zero h₁)
    simp only [Matrix.mul_apply, cMat_line]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring

/-! ### The witness -/

/-- The vertex `e_k` of the standard simplex in `ℝ^d` (`0` for `k = d`). -/
def vert (k : Fin (d + 1)) : Fin d → ℝ := fun l => if (l : ℕ) = k then 1 else 0

theorem hatY_vert (s : (Fin N → ℤ) → Fin (d + 1)) (b : Fin N → ℤ) (k : Fin (d + 1)) :
    hatY (fun b => vert (s b)) b k = if (k : ℕ) < d then (if k = s b then 1 else 0) else 1 := by
  unfold hatY vert
  by_cases h : (k : ℕ) < d
  · simp [h, Fin.ext_iff]
  · simp [h]

/-- **The witness**: if `s` is injective on each `Dᵢ` and every vertex is missed by some `Dᵢ`,
then `D` is generic for `b ↦ vert (s b)`. -/
theorem injD_vert {D : Fin r → Finset (Fin N → ℤ)} (s : (Fin N → ℤ) → Fin (d + 1))
    (hinj : ∀ i, Set.InjOn s (D i)) (hmiss : ∀ k, ∃ i, ∀ b ∈ D i, s b ≠ k) :
    InjD (fun b => vert (s b)) D := by
  intro c hc
  have eq : ∀ (i : Fin r) (k : Fin (d + 1)), ∑ b : ↥(D i), (if (k : ℕ) < d then (if k = s b then (1 : ℝ) else 0) else 1) *
      c (Sum.inl ⟨i, b⟩) = c (Sum.inr k) := by
    intro i k
    have := congrFun hc (i, k)
    rw [cMat_mulVec, Pi.zero_apply, sub_eq_zero] at this
    simpa only [hatY_vert] using this
  have hlast : ∀ k : Fin (d + 1), ¬ (k : ℕ) < d → k = Fin.last d := fun k hk =>
    Fin.ext (by have := k.2; simp; omega)
  have hA : ∀ k : Fin (d + 1), (k : ℕ) < d → c (Sum.inr k) = 0 := by
    intro k hk
    obtain ⟨i, hi⟩ := hmiss k
    rw [← eq i k]
    refine Fintype.sum_eq_zero _ fun b => ?_
    simp [hk, Ne.symm (hi _ b.2)]
  have hB : ∀ i (b : ↥(D i)), ((s b : Fin (d + 1)) : ℕ) < d → c (Sum.inl ⟨i, b⟩) = 0 := by
    intro i b hb
    have hs : ∀ b' : ↥(D i), b' ≠ b → (if ((s b : Fin (d + 1)) : ℕ) < d then
        (if s b = s b' then (1 : ℝ) else 0) else 1) * c (Sum.inl ⟨i, b'⟩) = 0 := by
      intro b' hb'
      have : s b ≠ s b' := fun h => hb' (Subtype.ext (hinj i b'.2 b.2 h.symm))
      simp [hb, this]
    have h1 := eq i (s b)
    rw [Fintype.sum_eq_single b hs, hA (s b) hb] at h1
    simpa [hb] using h1
  have hC : ∀ k : Fin (d + 1), ¬ (k : ℕ) < d → c (Sum.inr k) = 0 := by
    intro k hk
    obtain ⟨i, hi⟩ := hmiss k
    rw [← eq i k]
    refine Fintype.sum_eq_zero _ fun b => ?_
    have hb : ((s b : Fin (d + 1)) : ℕ) < d := by
      by_contra h3
      exact hi _ b.2 (by rw [hlast _ h3, hlast _ hk])
    simp [hB i b hb]
  have hD : ∀ i (b : ↥(D i)), c (Sum.inl ⟨i, b⟩) = 0 := by
    intro i b
    by_cases hb : ((s b : Fin (d + 1)) : ℕ) < d
    · exact hB i b hb
    · have hs : ∀ b' : ↥(D i), b' ≠ b → (if ((s b : Fin (d + 1)) : ℕ) < d then
          (if s b = s b' then (1 : ℝ) else 0) else 1) * c (Sum.inl ⟨i, b'⟩) = 0 := by
        intro b' hb'
        have : ((s b' : Fin (d + 1)) : ℕ) < d := by
          by_contra h3
          exact hb' (Subtype.ext (hinj i b'.2 b.2 (by rw [hlast _ h3, hlast _ hb])))
        simp [hB i b' this]
      have h1 := eq i (s b)
      rw [Fintype.sum_eq_single b hs, hC (s b) hb] at h1
      simpa [hb] using h1
  funext x
  rcases x with ⟨i, b⟩ | k
  · exact hD i b
  · by_cases hk : (k : ℕ) < d
    · exact hA k hk
    · exact hC k hk

/-- **Assignment of vertices.** If the `Dᵢ` are pairwise disjoint, `#Dᵢ ≤ d + 1` and
`∑ #Dᵢ ≤ (r - 1)(d + 1)`, there is `s` injective on each `Dᵢ` such that every vertex is missed by
some `Dᵢ`. -/
theorem exists_assign (hr : 1 ≤ r) {D : Fin r → Finset (Fin N → ℤ)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (hcard : ∀ i, #(D i) ≤ d + 1)
    (hsum : ∑ i, #(D i) ≤ (r - 1) * (d + 1)) :
    ∃ s : (Fin N → ℤ) → Fin (d + 1), (∀ i, Set.InjOn s (D i)) ∧
      ∀ k, ∃ i, ∀ b ∈ D i, s b ≠ k := by
  classical
  set n := d + 1 with hn
  let cap : Fin r → ℕ := fun i => n - #(D i)
  have hcap : n ≤ ∑ i, cap i := by
    have e : ∑ i, cap i + ∑ i, #(D i) = r * n := by
      rw [← sum_add_distrib]
      simp only [cap]
      rw [sum_congr rfl fun i _ => Nat.sub_add_cancel (hcard i)]
      simp
    have : (r - 1) * n + n = r * n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
    linarith
  let S : Finset (Σ _ : Fin r, ℕ) := univ.sigma fun i => range (cap i)
  have hS : Fintype.card (Fin n) ≤ Fintype.card ↥S := by
    rw [Fintype.card_fin, Fintype.card_coe, card_sigma]
    simpa using hcap
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hS
  let blk : Fin n → Fin r := fun k => (emb k : Σ _ : Fin r, ℕ).1
  have hblk : ∀ i, #(univ.filter fun k : Fin n => blk k = i) ≤ cap i := by
    intro i
    calc _ ≤ #(range (cap i)) := by
          refine card_le_card_of_injOn (fun k => (emb k : Σ _ : Fin r, ℕ).2) (fun k hk => ?_)
            (fun k hk k' hk' h => ?_)
          · have hk1 : blk k = i := by simpa using hk
            have h1 := (emb k).2
            simp only [S, mem_sigma, mem_univ, true_and] at h1
            simp only [mem_coe, mem_range]
            rw [← hk1]
            exact mem_range.1 h1
          · have hk1 : blk k = i := by simpa using hk
            have hk2 : blk k' = i := by simpa using hk'
            exact emb.injective (Subtype.ext (Sigma.ext (hk1.trans hk2.symm) (heq_of_eq h)))
      _ = cap i := card_range _
  have hA : ∀ i, #(D i) ≤ #(univ.filter fun k : Fin n => ¬ blk k = i) := by
    intro i
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun k => blk k = i)
    rw [card_univ, Fintype.card_fin] at h1
    have h2 := hblk i
    have h3 := hcard i
    simp only [cap] at h2
    omega
  have he : ∀ i, Nonempty (↥(D i) ↪ ↥(univ.filter fun k : Fin n => ¬ blk k = i)) := fun i =>
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hA i)
  have e := fun i => Classical.choice (he i)
  refine ⟨fun b => if h : ∃ i, b ∈ D i then (e (Classical.choose h) ⟨b, Classical.choose_spec h⟩ :
    Fin n) else 0, ?_⟩
  have key : ∀ i b (hb : b ∈ D i), (if h : ∃ i, b ∈ D i then
      (e (Classical.choose h) ⟨b, Classical.choose_spec h⟩ : Fin n) else 0) = e i ⟨b, hb⟩ := by
    intro i b hb
    have aux : ∀ j (hj : j = i) (hb' : b ∈ D j), (e j ⟨b, hb'⟩ : Fin n) = e i ⟨b, hb⟩ := by
      rintro j rfl hb'
      rfl
    split
    · next h =>
      refine aux _ ?_ _
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj _ _ hne) (Classical.choose_spec h) hb
    · next h => exact absurd ⟨i, hb⟩ h
  refine ⟨fun i b hb b' hb' h => ?_, fun k => ⟨blk k, fun b hb h => ?_⟩⟩
  · simp only at h
    rw [key i b hb, key i b' hb'] at h
    have := (e i).injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · simp only at h
    rw [key _ b hb] at h
    have := (e (blk k) ⟨b, hb⟩).2
    simp only [mem_filter, mem_univ, true_and] at this
    exact this (by rw [h])

/-! ### Generic values are dense -/

/-- Admissible tuples of lattice-point sets. -/
def Adm (d m : ℕ) (D : Fin r → Finset (Fin N → ℤ)) : Prop :=
  (∀ i, D i ⊆ Lat N m) ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ (∀ i, #(D i) ≤ d + 1) ∧
    ∑ i, #(D i) ≤ (r - 1) * (d + 1)

/-- Values generic for all admissible tuples. -/
def Gen (N d r m : ℕ) : Set ((Fin N → ℤ) → Fin d → ℝ) :=
  {Y | ∀ D : Fin r → Finset (Fin N → ℤ), Adm d m D → InjD Y D}

/-- **Generic values are dense.** -/
theorem dense_gen (hr : 1 ≤ r) (m : ℕ) : Dense (Gen N d r m) := by
  classical
  let S : Finset (Fin r → Finset (Fin N → ℤ)) := Fintype.piFinset fun _ => (Lat N m).powerset
  have hV : ∀ D : Fin r → Finset (Fin N → ℤ), ∃ V : Set ((Fin N → ℤ) → Fin d → ℝ),
      IsOpen V ∧ Dense V ∧ ∀ Y ∈ V, Adm d m D → InjD Y D := by
    intro D
    by_cases hD : Adm d m D
    · obtain ⟨s, hs1, hs2⟩ := exists_assign hr hD.2.1 hD.2.2.1 hD.2.2.2
      obtain ⟨V, hV1, hV2, hV3⟩ := dense_injD (injD_vert s hs1 hs2)
      exact ⟨V, hV1, hV2, fun Y hY _ => hV3 Y hY⟩
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ h => absurd h hD⟩
  choose V hVo hVd hVinj using hV
  refine (dense_biInter_finset S (fun D _ => hVo D) fun D _ => hVd D).mono fun Y hY D hD => ?_
  refine hVinj D Y (Set.mem_iInter₂.1 hY D ?_) hD
  exact Fintype.mem_piFinset.2 fun i => mem_powerset.2 (hD.1 i)

end PLApprox

end AdmissiblePrescribable

end
