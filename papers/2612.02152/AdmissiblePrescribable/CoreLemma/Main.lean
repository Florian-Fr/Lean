module

public import AdmissiblePrescribable.CoreLemma.Witness
public import AdmissiblePrescribable.CoreLemma.Semicont
public import AdmissiblePrescribable.CoreLemma.Deduction
public import AdmissiblePrescribable.PLApprox.GP
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-!
# The Core Lemma

`coreLemma_dense d`: for every finite set `U` of indices, the points `p : ι → ℝ^d` such that every
family of distinct sets `L_j ⊆ U` with `#L_j ≤ d` whose open simplices (equivalently: the open
cones of the lifted points `(p u, 1)`) share a point meets transversally,
`dim ⋂ⱼ span (p(L_j), 1) + (#κ - 1)(d + 1) ≤ ∑ⱼ #L_j`, are dense.

The statement is, verbatim, `TransverseInput d` of `PLApprox/Transverse.lean`
(`∀ ι U, Dense {p | PLApprox.TransverseAt U p}` with `TransverseAt` unfolded).

Proof (following the upper bound of Brakensiek–Gopi–Makam [arXiv:2206.05256, Thm. 1.16]):
* `Dilworth.lean`: feasible weights `δ` and a partition `𝓑` with `∑ δ = ∑_{B ∈ 𝓑} (D - #A_B)`;
* `Witness.lean`: a configuration with independent blocks and `dim ⋂ + ∑ δ ≤ D`;
* this file: transfer of the witness to lifted points `(p, 1)` (a linear change of coordinates
  making the last coordinate nonzero, then column scaling), and semicontinuity
  (`Semicont.lean`) of the kernel dimension of the coincidence matrix `psiMat` and of the block
  matrices: the bound holds on an open dense set of `p`;
* `Deduction.lean`: on that set, a common point with nonzero coordinates forces transversality.
-/

noncomputable section

open Finset Module Matrix

namespace AdmissiblePrescribable

namespace CoreLemma

open PLApprox (liftw)

variable {d : ℕ} {σ : Type*}

/-! ### Affine dependence on `p` -/

theorem liftw_line (p₀ p₁ : σ → Fin d → ℝ) (τ : ℝ) (u : σ) (k : Fin (d + 1)) :
    liftw ((p₀ + τ • (p₁ - p₀)) u) 1 k =
      liftw (p₀ u) 1 k + τ * (liftw (p₁ u) 1 k - liftw (p₀ u) 1 k) := by
  unfold liftw
  split_ifs <;> simp

theorem continuous_liftw (u : σ) (k : Fin (d + 1)) :
    Continuous fun p : σ → Fin d → ℝ => liftw (p u) 1 k := by
  unfold liftw
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply u)
  · exact continuous_const

/-! ### The coincidence matrix -/

/-- `(c, v) ↦ (∑_{u ∈ A j} c_{j,u} (p u, 1) - v)ⱼ`. -/
def psiMat {κ : Type*} [DecidableEq κ] (p : σ → Fin d → ℝ) (A : κ → Finset σ) :
    Matrix (κ × Fin (d + 1)) ((Σ j, ↥(A j)) ⊕ Fin (d + 1)) ℝ :=
  Matrix.of fun a => Sum.elim (fun q => if q.1 = a.1 then liftw (p q.2) 1 a.2 else 0)
    (fun k => if k = a.2 then -1 else 0)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem psiMat_mulVec (p : σ → Fin d → ℝ) (A : κ → Finset σ)
    (c : ((Σ j, ↥(A j)) ⊕ Fin (d + 1)) → ℝ) (j : κ) (k : Fin (d + 1)) :
    (psiMat p A *ᵥ c) (j, k) = (∑ u : ↥(A j), c (Sum.inl ⟨j, u⟩) • liftw (p u) 1) k -
      c (Sum.inr k) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, psiMat, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma, ite_mul, zero_mul, neg_one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Fintype.sum_eq_single j fun j' hj => by simp [hj], sub_eq_add_neg]
  simp [mul_comm]

/-- The intersection of the spans of the blocks. -/
abbrev Wsp (x : σ → Fin (d + 1) → ℝ) (A : κ → Finset σ) : Submodule ℝ (Fin (d + 1) → ℝ) :=
  ⨅ j, Submodule.span ℝ (x '' (A j : Set σ))

/-- The projection `(c, v) ↦ v` on the kernel of the coincidence matrix. -/
def vProj (p : σ → Fin d → ℝ) (A : κ → Finset σ) :
    ↥(LinearMap.ker (psiMat p A).mulVecLin) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  (LinearMap.funLeft ℝ ℝ Sum.inr).comp (Submodule.subtype _)

omit [Fintype σ] [DecidableEq σ] in
theorem vProj_range (p : σ → Fin d → ℝ) (A : κ → Finset σ) :
    LinearMap.range (vProj p A) = Wsp (fun u => liftw (p u) 1) A := by
  apply le_antisymm
  · rintro _ ⟨⟨c, hc⟩, rfl⟩
    refine (Submodule.mem_iInf _).2 fun j => ?_
    rw [LinearMap.mem_ker] at hc
    have hv : (fun k => c (Sum.inr k)) = ∑ u : ↥(A j), c (Sum.inl ⟨j, u⟩) • liftw (p u) 1 := by
      funext k
      have := congrFun hc (j, k)
      rw [Matrix.mulVecLin_apply, psiMat_mulVec] at this
      simp only [Pi.zero_apply] at this
      linarith
    show (fun k => c (Sum.inr k)) ∈ _
    rw [hv]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, u.2, rfl⟩)
  · intro w hw
    have hex : ∀ j, ∃ a : σ → ℝ, ∑ u ∈ A j, a u • liftw (p u) 1 = w := fun j =>
      (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 ((Submodule.mem_iInf _).1 hw j)
    choose a ha using hex
    let c : ((Σ j, ↥(A j)) ⊕ Fin (d + 1)) → ℝ := Sum.elim (fun q => a q.1 q.2) w
    have hc : c ∈ LinearMap.ker (psiMat p A).mulVecLin := by
      rw [LinearMap.mem_ker]
      funext ⟨j, k⟩
      rw [Matrix.mulVecLin_apply, psiMat_mulVec]
      simp only [c, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
      rw [Finset.sum_coe_sort (A j) fun u => a j u • liftw (p u) 1, ha j, sub_self]
    exact ⟨⟨c, hc⟩, rfl⟩

omit [DecidableEq σ] in
theorem finrank_Wsp_le (p : σ → Fin d → ℝ) (A : κ → Finset σ) :
    finrank ℝ ↥(Wsp (fun u => liftw (p u) 1) A) ≤
      finrank ℝ ↥(LinearMap.ker (psiMat p A).mulVecLin) := by
  rw [← vProj_range]
  exact LinearMap.finrank_range_le _

omit [Fintype σ] [DecidableEq σ] in
theorem finrank_ker_le (p : σ → Fin d → ℝ) (A : κ → Finset σ)
    (hind : ∀ j, LinearIndependent ℝ fun u : ↥(A j) => liftw (p u) 1) :
    finrank ℝ ↥(LinearMap.ker (psiMat p A).mulVecLin) ≤
      finrank ℝ ↥(Wsp (fun u => liftw (p u) 1) A) := by
  rw [← vProj_range, LinearMap.finrank_range_of_inj]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨c, hc⟩ h0
  have hv : (fun k => c (Sum.inr k)) = 0 := h0
  rw [LinearMap.mem_ker] at hc
  have hblock : ∀ j, ∑ u : ↥(A j), c (Sum.inl ⟨j, u⟩) • liftw (p u) 1 = 0 := by
    intro j
    funext k
    have := congrFun hc (j, k)
    rw [Matrix.mulVecLin_apply, psiMat_mulVec] at this
    have h2 := congrFun hv k
    simp only [Pi.zero_apply] at this h2 ⊢
    linarith
  ext q
  rcases q with ⟨j, u⟩ | k
  · exact Fintype.linearIndependent_iff.1 (hind j) _ (hblock j) u
  · exact congrFun hv k

/-! ### Block matrices -/

/-- The block matrix with columns `(p u, 1)`, `u ∈ L`. -/
def blkMat (p : σ → Fin d → ℝ) (L : Finset σ) : Matrix (Fin (d + 1)) ↥L ℝ :=
  Matrix.of fun k u => liftw (p u) 1 k

omit [DecidableEq σ] in
theorem linearIndependent_of_ker (p : σ → Fin d → ℝ) (L : Finset σ)
    (h : finrank ℝ ↥(LinearMap.ker (blkMat p L).mulVecLin) ≤ 0) :
    LinearIndependent ℝ fun u : ↥L => liftw (p u) 1 := by
  have hbot : LinearMap.ker (blkMat p L).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have : g ∈ LinearMap.ker (blkMat p L).mulVecLin := by
    rw [LinearMap.mem_ker]
    funext k
    have := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, blkMat, Matrix.of_apply,
      Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl fun u _ => mul_comm _ _
  rw [hbot] at this
  exact fun u => congrFun ((Submodule.mem_bot ℝ).1 this) u

omit [Fintype σ] [DecidableEq σ] in
theorem ker_blk_of_linearIndependent (p : σ → Fin d → ℝ) (L : Finset σ)
    (h : LinearIndependent ℝ fun u : ↥L => liftw (p u) 1) :
    finrank ℝ ↥(LinearMap.ker (blkMat p L).mulVecLin) ≤ 0 := by
  have hbot : LinearMap.ker (blkMat p L).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    funext u
    refine Fintype.linearIndependent_iff.1 h g ?_ u
    funext k
    have := congrFun hg k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, blkMat, Matrix.of_apply,
      Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl fun u _ => mul_comm _ _
  rw [hbot, finrank_bot]

/-! ### Transfer of the witness to lifted points -/

/-- A vector `m` with nonzero last coordinate and `m ⬝ y ≠ 0` for finitely many `y ≠ 0`. -/
theorem exists_dot_ne_zero (T : Finset (Fin (d + 1) → ℝ)) (hT : ∀ y ∈ T, y ≠ 0) :
    ∃ m : Fin (d + 1) → ℝ, m (Fin.last d) ≠ 0 ∧ ∀ y ∈ T, m ⬝ᵥ y ≠ 0 := by
  classical
  let T' := insert (Pi.single (Fin.last d) 1) T
  have hT' : ∀ y ∈ T', y ≠ 0 := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact fun h => by simpa using congrFun h (Fin.last d)
    · exact hT y hy
  have hd : ∀ y ∈ T', Dense {m : Fin (d + 1) → ℝ | (Matrix.of fun _ _ : Fin 1 => m ⬝ᵥ y).det ≠ 0}
      := by
    intro y hy
    refine PLApprox.dense_det_ne_zero (fun m => Matrix.of fun _ _ : Fin 1 => m ⬝ᵥ y)
      (fun m₀ m₁ τ i j => ?_) (y₁ := y) ?_
    · simp only [Matrix.of_apply, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    · simpa [Matrix.det_unique] using fun h => hT' y hy (dotProduct_self_eq_zero.1 h)
  have ho : ∀ y ∈ T', IsOpen {m : Fin (d + 1) → ℝ | (Matrix.of fun _ _ : Fin 1 => m ⬝ᵥ y).det ≠ 0}
      := by
    intro y _
    simp only [Matrix.det_unique, Matrix.of_apply]
    exact isOpen_ne_fun (continuous_id.dotProduct continuous_const) continuous_const
  obtain ⟨m, hm⟩ := (PLApprox.dense_biInter_finset T'
    (U := fun y => {m : Fin (d + 1) → ℝ | (Matrix.of fun _ _ : Fin 1 => m ⬝ᵥ y).det ≠ 0})
    ho hd).nonempty
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Matrix.det_unique, Matrix.of_apply] at hm
  refine ⟨m, ?_, fun y hy => hm y (mem_insert_of_mem hy)⟩
  have := hm _ (mem_insert_self _ _)
  simpa [dotProduct_single] using this

/-- The change of coordinates `v ↦ (v_0, …, v_{d-1}, m ⬝ v)`. -/
def chg (m : Fin (d + 1) → ℝ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun v k := if (k : ℕ) < d then v k else m ⬝ᵥ v
  map_add' v w := by
    funext k
    simp only [Pi.add_apply, dotProduct_add]
    split_ifs <;> rfl
  map_smul' c v := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct_smul, RingHom.id_apply]
    split_ifs <;> rfl

theorem chg_injective {m : Fin (d + 1) → ℝ} (hm : m (Fin.last d) ≠ 0) :
    Function.Injective (chg m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hlow : ∀ k : Fin (d + 1), (k : ℕ) < d → v k = 0 := by
    intro k hk
    have := congrFun hv k
    simpa [chg, hk] using this
  have hlast : m ⬝ᵥ v = 0 := by
    have := congrFun hv (Fin.last d)
    simpa [chg] using this
  have hdot : m ⬝ᵥ v = m (Fin.last d) * v (Fin.last d) := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, hlow _, mul_zero, sum_const_zero, zero_add]
  have hv0 : v (Fin.last d) = 0 := by
    rw [hdot] at hlast
    exact (mul_eq_zero.1 hlast).resolve_left hm
  funext k
  by_cases hk : (k : ℕ) < d
  · exact hlow k hk
  · have : k = Fin.last d := Fin.ext (by have := k.is_lt; simp at hk ⊢; omega)
    rw [this, hv0]
    rfl

omit [DecidableEq κ] [Fintype σ] in
/-- **Transfer.** A witness `X₀` with independent blocks gives lifted points `(p₁, 1)` with
independent blocks and a smaller or equal intersection dimension. -/
theorem exists_lift_of_witness (A : κ → Finset σ) (X₀ : σ → Fin (d + 1) → ℝ)
    (hind : ∀ j, LinearIndependent ℝ fun u : ↥(A j) => X₀ u) :
    ∃ p₁ : σ → Fin d → ℝ, (∀ j, LinearIndependent ℝ fun u : ↥(A j) => liftw (p₁ u) 1) ∧
      finrank ℝ ↥(Wsp (fun u => liftw (p₁ u) 1) A) ≤ finrank ℝ ↥(Wsp X₀ A) := by
  classical
  let S : Finset σ := univ.biUnion A
  have hS : ∀ u ∈ S, X₀ u ≠ 0 := by
    intro u hu
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hu
    exact (hind j).ne_zero ⟨u, hj⟩
  obtain ⟨m, hm, hmS⟩ := exists_dot_ne_zero (S.image X₀) (by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    exact hS u hu)
  have hmu : ∀ u ∈ S, m ⬝ᵥ X₀ u ≠ 0 := fun u hu => hmS _ (mem_image_of_mem _ hu)
  let M := chg m
  have hM := chg_injective hm
  let e := LinearEquiv.ofInjectiveEndo M hM
  let p₁ : σ → Fin d → ℝ := fun u k => X₀ u k.castSucc / (m ⬝ᵥ X₀ u)
  have hlift : ∀ u ∈ S, liftw (p₁ u) 1 = (m ⬝ᵥ X₀ u)⁻¹ • M (X₀ u) := by
    intro u hu
    funext k
    simp only [liftw, p₁, Pi.smul_apply, smul_eq_mul, M, chg, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hk
    · rw [div_eq_inv_mul]
      rfl
    · rw [inv_mul_cancel₀ (hmu u hu)]
  have hmemS : ∀ j, ∀ u ∈ A j, u ∈ S := fun j u hu => mem_biUnion.2 ⟨j, mem_univ _, hu⟩
  refine ⟨p₁, fun j => ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : M (∑ u : ↥(A j), (g u * (m ⬝ᵥ X₀ u)⁻¹) • X₀ u) = 0 := by
      rw [map_sum]
      rw [← hg]
      refine sum_congr rfl fun u _ => ?_
      rw [map_smul, hlift u (hmemS j u u.2), smul_smul]
    have h2 := Fintype.linearIndependent_iff.1 (hind j) _
      ((LinearMap.map_eq_zero_iff M hM).1 h1)
    intro u
    have := h2 u
    exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (hmu u (hmemS j u u.2)))
  · let f : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := e.symm.toLinearMap
    have hle : (Wsp (fun u => liftw (p₁ u) 1) A).map f ≤ Wsp X₀ A := by
      rw [Submodule.map_le_iff_le_comap, Submodule.comap_iInf]
      refine le_iInf fun j => (iInf_le _ j).trans ?_
      rw [Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rw [hlift u (hmemS j u hu), map_smul]
      have : f (M (X₀ u)) = X₀ u := e.symm_apply_apply (X₀ u)
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    have hfr : finrank ℝ ↥((Wsp (fun u => liftw (p₁ u) 1) A).map f) =
        finrank ℝ ↥(Wsp (fun u => liftw (p₁ u) 1) A) :=
      LinearEquiv.finrank_map_eq e.symm _
    rw [← hfr]
    exact Submodule.finrank_mono hle

/-! ### The good set for one family -/

/-- For one family `A` with `#A j ≤ d`, the Core Lemma holds on an open dense set of `p`. -/
theorem exists_open_dense_family (A : κ → Finset σ) (hsz : ∀ j, #(A j) ≤ d) :
    ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O, Function.Injective A →
      (∃ v : Fin (d + 1) → ℝ, ∀ j, ∃ a : σ → ℝ, (∀ u ∈ A j, a u ≠ 0) ∧
        ∑ u ∈ A j, a u • liftw (p u) 1 = v) →
      (finrank ℝ ↥(Wsp (fun u => liftw (p u) 1) A) : ℤ) +
        ((Fintype.card κ : ℤ) - 1) * (d + 1) ≤ ∑ j, (#(A j) : ℤ) := by
  classical
  have hA : ∀ j, #(A j) ≤ d + 1 := fun j => (hsz j).trans (Nat.le_succ d)
  obtain ⟨δ, hδ, 𝓑, hne, hpd, hcov, hid⟩ := exists_dilworth A hA
  have hsum : ∑ j, δ j ≤ d + 1 := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
    · simp
    · have := hδ univ ⟨j₀, mem_univ _⟩
      omega
  obtain ⟨X₀, hX₀ind, hX₀W⟩ := exists_witness A δ hδ hsum
  obtain ⟨p₁, hp₁ind, hp₁W⟩ := exists_lift_of_witness A X₀ hX₀ind
  -- the kernel bound at `p₁`
  have hk₁ : finrank ℝ ↥(LinearMap.ker (psiMat p₁ A).mulVecLin) ≤ d + 1 - ∑ j, δ j := by
    have h1 := finrank_ker_le p₁ A hp₁ind
    have h2 : finrank ℝ ↥(Wsp X₀ A) + ∑ j, δ j ≤ d + 1 := hX₀W
    omega
  obtain ⟨O₁, hO₁o, hO₁d, hO₁⟩ := exists_open_dense_finrank_ker_le (fun p => psiMat p A)
    (fun p₀ p₂ τ a c => by
      rcases c with ⟨j, u⟩ | k
      · simp only [psiMat, Matrix.of_apply, Sum.elim_inl]
        split_ifs
        · exact liftw_line p₀ p₂ τ u a.2
        · simp
      · simp only [psiMat, Matrix.of_apply, Sum.elim_inr]
        split_ifs <;> simp)
    (by
      refine continuous_pi fun a => continuous_pi fun c => ?_
      rcases c with ⟨j, u⟩ | k
      · simp only [psiMat, Matrix.of_apply, Sum.elim_inl]
        split_ifs
        · exact continuous_liftw (u : σ) a.2
        · exact continuous_const
      · exact continuous_const) hk₁
  have hblk : ∀ j, ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧
      ∀ p ∈ O, finrank ℝ ↥(LinearMap.ker (blkMat p (A j)).mulVecLin) ≤ 0 := fun j =>
    exists_open_dense_finrank_ker_le (fun p => blkMat p (A j))
      (fun p₀ p₂ τ k u => liftw_line p₀ p₂ τ u k)
      (continuous_pi fun k => continuous_pi fun u => continuous_liftw (u : σ) k)
      (ker_blk_of_linearIndependent p₁ (A j) (hp₁ind j))
  choose O₂ hO₂o hO₂d hO₂ using hblk
  refine ⟨O₁ ∩ ⋂ j ∈ (univ : Finset κ), O₂ j, hO₁o.inter (isOpen_biInter_finset fun j _ =>
    hO₂o j), ?_, ?_⟩
  · exact hO₁d.inter_of_isOpen_left (PLApprox.dense_biInter_finset _ (fun j _ => hO₂o j)
      fun j _ => hO₂d j) hO₁o
  · rintro p ⟨hp₁, hp₂⟩ hinj hv
    simp only [Set.mem_iInter] at hp₂
    have hind : ∀ j, LinearIndependent ℝ fun u : ↥(A j) => liftw (p u) 1 := fun j =>
      linearIndependent_of_ker p (A j) (hO₂ j p (hp₂ j (mem_univ _)))
    have hW : finrank ℝ ↥(Wsp (fun u => liftw (p u) 1) A) + ∑ j, δ j ≤ d + 1 := by
      have h1 := finrank_Wsp_le p A
      have h2 := hO₁ p hp₁
      omega
    have := finrank_add_le_of_dilworth (D := d + 1) (fun u => liftw (p u) 1) A hinj hind δ 𝓑
      hne hpd hcov hid hW hv
    push_cast at this
    exact this

/-! ### The Core Lemma -/

/-- Finitely many families: the good set of all families on `σ` is dense. -/
theorem exists_dense_all :
    ∃ G : Set (σ → Fin d → ℝ), Dense G ∧ ∀ p ∈ G, ∀ (k : ℕ) (A : Fin k → Finset σ),
      Function.Injective A → (∀ j, #(A j) ≤ d) →
      (∃ v : Fin (d + 1) → ℝ, ∀ j, ∃ a : σ → ℝ, (∀ u ∈ A j, a u ≠ 0) ∧
        ∑ u ∈ A j, a u • liftw (p u) 1 = v) →
      (finrank ℝ ↥(Wsp (fun u => liftw (p u) 1) A) : ℤ) + ((k : ℤ) - 1) * (d + 1) ≤
        ∑ j, (#(A j) : ℤ) := by
  classical
  let N := Fintype.card (Finset σ)
  let Q := Σ k : Fin (N + 1), (Fin k → Finset σ)
  have hO : ∀ q : Q, ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      (∀ j, #(q.2 j) ≤ d) → Function.Injective q.2 →
      (∃ v : Fin (d + 1) → ℝ, ∀ j, ∃ a : σ → ℝ, (∀ u ∈ q.2 j, a u ≠ 0) ∧
        ∑ u ∈ q.2 j, a u • liftw (p u) 1 = v) →
      (finrank ℝ ↥(Wsp (fun u => liftw (p u) 1) q.2) : ℤ) + (((q.1 : ℕ) : ℤ) - 1) * (d + 1) ≤
        ∑ j, (#(q.2 j) : ℤ) := by
    intro q
    by_cases hsz : ∀ j, #(q.2 j) ≤ d
    · obtain ⟨O, hOo, hOd, hOP⟩ := exists_open_dense_family q.2 hsz
      refine ⟨O, hOo, hOd, fun p hp _ hinj hv => ?_⟩
      have := hOP p hp hinj hv
      simpa using this
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun p _ h => absurd h hsz⟩
  choose O hOo hOd hOP using hO
  refine ⟨⋂ q ∈ (univ : Finset Q), O q, PLApprox.dense_biInter_finset _ (fun q _ => hOo q)
    fun q _ => hOd q, ?_⟩
  intro p hp k A hinj hsz hv
  simp only [Set.mem_iInter] at hp
  have hk : k < N + 1 := by
    have := Fintype.card_le_of_injective A hinj
    simp only [Fintype.card_fin] at this
    omega
  exact hOP ⟨⟨k, hk⟩, A⟩ p (hp _ (mem_univ _)) hsz hinj hv

/-- **The Core Lemma.** This is `TransverseInput d` (`PLApprox/Transverse.lean`) with
`TransverseAt` unfolded. -/
theorem coreLemma_dense (d : ℕ) :
    ∀ (ι : Type) (U : Finset ι), Dense {p : ι → Fin d → ℝ |
      ∀ (κ : Type) [Fintype κ] (L : κ → Finset ι), (∀ j, L j ⊆ U) → Function.Injective L →
        (∀ j, #(L j) ≤ d) →
        (∃ v : Fin (d + 1) → ℝ, ∀ j, ∃ a : ι → ℝ, (∀ u ∈ L j, 0 < a u) ∧
          ∑ u ∈ L j, a u • liftw (p u) 1 = v) →
        (finrank ℝ ↥(⨅ j, Submodule.span ℝ ((fun u => liftw (p u) 1) '' (L j : Set ι))) : ℤ) +
            ((Fintype.card κ : ℤ) - 1) * (d + 1) ≤ ∑ j, (#(L j) : ℤ)} := by
  intro ι U
  classical
  obtain ⟨G, hGd, hG⟩ := exists_dense_all (d := d) (σ := ↥U)
  -- restriction to `U` is an open map
  let r : (ι → Fin d → ℝ) → (↥U → Fin d → ℝ) := fun p u => p u
  have hr : IsOpenMap r := by
    have h := (Homeomorph.piEquivPiSubtypeProd (fun i => i ∈ U) fun _ => Fin d → ℝ).isOpenMap
    exact isOpenMap_fst.comp h
  refine (hGd.preimage hr).mono fun p hp => ?_
  intro κ _ L hLU hinj hsz hv
  -- transport to `Fin k` and `↥U`
  let k := Fintype.card κ
  let eκ := Fintype.equivFin κ
  let emb : ↥U ↪ ι := Function.Embedding.subtype _
  let A : Fin k → Finset ↥U := fun i => (L (eκ.symm i)).subtype (· ∈ U)
  have hAmap : ∀ i, (A i).map emb = L (eκ.symm i) := fun i =>
    Finset.subtype_map_of_mem fun x hx => hLU _ hx
  have hAinj : Function.Injective A := by
    intro i i' h
    have := congrArg (fun s => s.map emb) h
    simp only [hAmap] at this
    exact eκ.symm.injective (hinj this)
  have hAsz : ∀ i, #(A i) ≤ d := fun i => by
    rw [← card_map emb, hAmap]
    exact hsz _
  have himg : ∀ i, (fun u : ↥U => liftw (r p u) 1) '' (A i : Set ↥U) =
      (fun u => liftw (p u) 1) '' (L (eκ.symm i) : Set ι) := by
    intro i
    rw [← hAmap i, coe_map, Set.image_image]
    rfl
  obtain ⟨v, hv⟩ := hv
  have hvA : ∃ v : Fin (d + 1) → ℝ, ∀ i, ∃ a : ↥U → ℝ, (∀ u ∈ A i, a u ≠ 0) ∧
      ∑ u ∈ A i, a u • liftw (r p u) 1 = v := by
    refine ⟨v, fun i => ?_⟩
    obtain ⟨a, hapos, ha⟩ := hv (eκ.symm i)
    refine ⟨fun u => a u, fun u hu => ?_, ?_⟩
    · have : (u : ι) ∈ L (eκ.symm i) := by
        rw [← hAmap i]
        exact mem_map_of_mem emb hu
      exact (hapos _ this).ne'
    · rw [← ha, ← hAmap i, sum_map]
      rfl
  have := hG (r p) hp k A hAinj hAsz hvA
  have hW : Wsp (fun u : ↥U => liftw (r p u) 1) A =
      ⨅ j, Submodule.span ℝ ((fun u => liftw (p u) 1) '' (L j : Set ι)) := by
    simp only [Wsp, himg]
    exact eκ.symm.iInf_comp (g := fun j => Submodule.span ℝ ((fun u => liftw (p u) 1) ''
      (L j : Set ι)))
  have hsumA : ∑ i, (#(A i) : ℤ) = ∑ j, (#(L j) : ℤ) := by
    rw [← eκ.symm.sum_comp (fun j => (#(L j) : ℤ))]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_map emb, hAmap]
  rw [hW, hsumA] at this
  exact this

end CoreLemma

end AdmissiblePrescribable
