module

public import AdmissiblePrescribable.Basic.Continuity
public import AdmissiblePrescribable.Basic.Rep
public import AdmissiblePrescribable.Prescribable.Defs

@[expose] public section

/-!
# The deleted-join lift (Blueprint Prop. 8.2; [paper, Lemma 2.3])

An `𝔖_r`-map `g : Π^e_M → W_r^{⊕d} ∖ 0` lifts to an `𝔖_r`-map
`L : Σ^e_M → W_r^{⊕(d+1)} ∖ 0`. For `z ∈ Σ^e_M` with join weights `t_i = t_i(z)` and
`𝒯(z) = ∏ᵢ tᵢ`, put

* `G(z) = 𝒯(z) • g((z_i / t_i)_i)` if `𝒯(z) > 0`, and `G(z) = 0` otherwise (`liftG`);
* `L(z) = (G(z), pr t(z)) ∈ W_r^{⊕d} × W_r ≅ W_r^{⊕(d+1)}` (`liftL`).

`G` is continuous because `g` is bounded on the compact set `Π^e_M` and `𝒯 → 0`
(`continuousOn_ite_pos_smul`). `L(z) = 0` forces `t = (1/r, …, 1/r)`, hence `𝒯(z) > 0` and
`G(z) ≠ 0`.

The auxiliary definitions live in the namespace `AdmissiblePrescribable.JoinLift`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace JoinLift

variable {r d M : ℕ}

/-- `𝒯(z) = ∏ᵢ tᵢ(z)`, the product of the join weights (Blueprint Prop. 8.2). -/
def tprod (z : Fin r → Fin (M + 1) → ℝ) : ℝ :=
  ∏ i, tw z i

/-- The normalized tuple `(z_i / t_i(z))_i` (Blueprint Prop. 8.2). -/
def tnorm (z : Fin r → Fin (M + 1) → ℝ) : Fin r → Fin (M + 1) → ℝ :=
  fun i => (tw z i)⁻¹ • z i

/-- `G(z) = 𝒯(z) • g((z_i / t_i)_i)` if `𝒯(z) > 0`, else `0` (Blueprint Prop. 8.2). -/
def liftG (g : (Fin r → Fin (M + 1) → ℝ) → Fin r → Fin d → ℝ)
    (z : Fin r → Fin (M + 1) → ℝ) : Fin r → Fin d → ℝ :=
  if 0 < tprod z then tprod z • g (tnorm z) else 0

/-- `L(z) = (G(z), pr t(z)) ∈ W_r^{⊕d} × W_r ≅ W_r^{⊕(d+1)}` (Blueprint Prop. 8.2). -/
def liftL (g : (Fin r → Fin (M + 1) → ℝ) → Fin r → Fin d → ℝ)
    (z : Fin r → Fin (M + 1) → ℝ) : Fin r → Fin (d + 1) → ℝ :=
  pairW (liftG g z) (fun i (_ : Fin 1) => pr (tw z) i)

/-! ### `𝒯` and the normalized tuple -/

theorem continuous_tprod : Continuous (tprod : (Fin r → Fin (M + 1) → ℝ) → ℝ) :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_tw

theorem tprod_nonneg {z : Fin r → Fin (M + 1) → ℝ} (hz : z ∈ J r M) : 0 ≤ tprod z :=
  prod_nonneg fun i _ => tw_nonneg hz i

theorem tw_pos_of_tprod_pos {z : Fin r → Fin (M + 1) → ℝ} (hz : z ∈ J r M)
    (h : 0 < tprod z) (i : Fin r) : 0 < tw z i := by
  refine (tw_nonneg hz i).lt_of_ne fun h0 => h.ne' ?_
  exact prod_eq_zero (mem_univ i) h0.symm

@[simp] theorem tprod_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (M + 1) → ℝ) :
    tprod (tupAct π z) = tprod z := by
  rw [tprod, tw_tupAct, prod_tupAct, tprod]

theorem tnorm_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (M + 1) → ℝ) :
    tnorm (tupAct π z) = tupAct π (tnorm z) :=
  rfl

/-- **Well-definedness** in Prop. 8.2: for `z ∈ Σ^e_M` with `𝒯(z) > 0`, `(z_i / t_i)_i ∈ Π^e_M`. -/
theorem tnorm_mem_PiSet {e : Fin r → ℕ} {z : Fin r → Fin (M + 1) → ℝ}
    (hz : z ∈ SigmaSet r M e) (h : 0 < tprod z) : tnorm z ∈ PiSet r M e := by
  have hpos := tw_pos_of_tprod_pos hz.1 h
  have hsupp : ∀ i, supp (tnorm z i) = supp (z i) := fun i => supp_inv_tw_smul (hpos i)
  refine ⟨fun i => inv_tw_smul_mem_Simplex hz.1 (hpos i), fun i j hij => ?_, ?_⟩
  · rw [hsupp, hsupp]
    exact hz.1.2.2 i j hij
  · have : suppCard (tnorm z) = suppCard z := funext fun i => by simp only [suppCard_apply, hsupp]
    rw [this]
    exact hz.2

theorem continuousOn_tnorm :
    ContinuousOn (tnorm : (Fin r → Fin (M + 1) → ℝ) → Fin r → Fin (M + 1) → ℝ)
      {z | ∀ i, tw z i ≠ 0} := by
  refine continuousOn_pi.2 fun i => ?_
  have h1 : ContinuousOn (fun z : Fin r → Fin (M + 1) → ℝ => (tw z i)⁻¹)
      {z | ∀ i, tw z i ≠ 0} :=
    ((continuous_apply i).comp continuous_tw).continuousOn.inv₀ fun z hz => hz i
  exact h1.smul (continuous_apply i).continuousOn

/-- **Well-definedness** for a complex `K`: for `z ∈ Σ^e(K)` with `𝒯(z) > 0`,
`(z_i / t_i)_i ∈ Π^e(K)`. -/
theorem tnorm_mem_PiK {N : ℕ} {K : Cx N} {e : Fin r → ℕ} {z : Fin r → Fin (N + 1) → ℝ}
    (hz : z ∈ SigmaK K e) (h : 0 < tprod z) : tnorm z ∈ PiK K e := by
  have hz' := tnorm_mem_PiSet hz.1 h
  refine ⟨hz', fun i => ?_⟩
  have hsupp : supp (tnorm z i) = supp (z i) :=
    supp_inv_tw_smul (tw_pos_of_tprod_pos hz.1.1 h i)
  have hne := supp_nonempty_of_mem_Simplex (hz'.1 i)
  rw [hsupp] at hne ⊢
  exact hz.2 i hne

/-! ### `G`

The lemmas below are stated for a pair of sets `P` (in the role of `Π`) and `S` (in the role of
`Σ`) with `S ⊆ J_M` and `tnorm z ∈ P` whenever `z ∈ S` and `𝒯(z) > 0`; this covers both `Δ_N` and
a complex `K`. -/

section General

variable {P S : Set (Fin r → Fin (M + 1) → ℝ)} {g : (Fin r → Fin (M + 1) → ℝ) → Fin r → Fin d → ℝ}

theorem liftG_mem_W (hg : IsSrMap tupAct tupAct P (Wne r d) g)
    (hPS : ∀ z ∈ S, 0 < tprod z → tnorm z ∈ P) {z : Fin r → Fin (M + 1) → ℝ} (hz : z ∈ S) :
    liftG g z ∈ W r d := by
  unfold liftG
  split_ifs with h
  · exact smul_mem_W _ (hg.mapsTo (hPS z hz h)).1
  · exact zero_mem_W

theorem liftG_tupAct (hg : IsSrMap tupAct tupAct P (Wne r d) g)
    (hPS : ∀ z ∈ S, 0 < tprod z → tnorm z ∈ P) (π : Equiv.Perm (Fin r))
    {z : Fin r → Fin (M + 1) → ℝ} (hz : z ∈ S) :
    liftG g (tupAct π z) = tupAct π (liftG g z) := by
  unfold liftG
  rw [tprod_tupAct]
  split_ifs with h
  · rw [tnorm_tupAct, hg.equivariant π (hPS z hz h), tupAct_smul]
  · rfl

theorem continuousOn_liftG (hP : IsCompact P) (hg : IsSrMap tupAct tupAct P (Wne r d) g)
    (hS : S ⊆ J r M) (hPS : ∀ z ∈ S, 0 < tprod z → tnorm z ∈ P) :
    ContinuousOn (liftG g) S := by
  obtain ⟨C, hC⟩ := norm_le_of_isCompact_continuousOn hP hg.continuousOn
  have hcont : ContinuousOn (fun z => g (tnorm z)) {z | z ∈ S ∧ 0 < tprod z} := by
    refine hg.continuousOn.comp (continuousOn_tnorm.mono fun z hz i => ?_) fun z hz => ?_
    · exact (tw_pos_of_tprod_pos (hS hz.1) hz.2 i).ne'
    · exact hPS z hz.1 hz.2
  exact continuousOn_ite_pos_smul continuous_tprod.continuousOn
    (fun z hz => tprod_nonneg (hS hz)) hcont fun z hz h => hC _ (hPS z hz h)

/-! ### `L` -/

theorem liftL_tupAct (hg : IsSrMap tupAct tupAct P (Wne r d) g)
    (hPS : ∀ z ∈ S, 0 < tprod z → tnorm z ∈ P) (π : Equiv.Perm (Fin r))
    {z : Fin r → Fin (M + 1) → ℝ} (hz : z ∈ S) :
    liftL g (tupAct π z) = tupAct π (liftL g z) := by
  unfold liftL
  rw [liftG_tupAct hg hPS π hz, ← pairW_tupAct]
  congr 1
  funext i j
  rw [tw_tupAct, pr_tupAct]
  rfl

theorem liftL_mem_Wne (hr : 1 ≤ r) (hg : IsSrMap tupAct tupAct P (Wne r d) g) (hS : S ⊆ J r M)
    (hPS : ∀ z ∈ S, 0 < tprod z → tnorm z ∈ P) {z : Fin r → Fin (M + 1) → ℝ} (hz : z ∈ S) :
    liftL g z ∈ Wne r (d + 1) := by
  refine ⟨pairW_mem_W (liftG_mem_W hg hPS hz) (mem_W_iff_forall.2 fun _ => sum_pr (tw z)), ?_⟩
  intro h0
  obtain ⟨hG, hpr⟩ := pairW_eq_zero_iff.1 h0
  -- `pr t = 0` forces all weights to be equal, hence positive.
  have hpr' : pr (tw z) = 0 := by
    funext i
    simpa using congrFun (congrFun hpr i) 0
  have heq := pr_eq_zero_iff.1 hpr'
  let i0 : Fin r := ⟨0, hr⟩
  have hsum : (r : ℝ) * tw z i0 = 1 := by
    rw [← sum_tw (hS hz), sum_congr rfl fun i _ => heq i i0]
    simp
  have hpos : ∀ i, 0 < tw z i := by
    intro i
    rw [heq i i0]
    refine (tw_nonneg (hS hz) i0).lt_of_ne fun h => ?_
    rw [← h, mul_zero] at hsum
    exact zero_ne_one hsum
  have hT : 0 < tprod z := prod_pos fun i _ => hpos i
  have hg0 := (hg.mapsTo (hPS z hz hT)).2
  unfold liftG at hG
  rw [ite_eq_left hT] at hG
  exact hg0 ((smul_eq_zero.1 hG).resolve_left hT.ne')

/-- The deleted-join lift for a pair `(P, S)` as above, with `P` compact. -/
theorem exists_srMap_lift (hr : 1 ≤ r) (hP : IsCompact P)
    (hg : IsSrMap tupAct tupAct P (Wne r d) g) (hS : S ⊆ J r M)
    (hPS : ∀ z ∈ S, 0 < tprod z → tnorm z ∈ P) :
    ∃ L : (Fin r → Fin (M + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ,
      IsSrMap tupAct tupAct S (Wne r (d + 1)) L := by
  refine ⟨liftL g, ?_, fun z hz => liftL_mem_Wne hr hg hS hPS hz,
    fun π z hz => liftL_tupAct hg hPS π hz⟩
  have hpr : Continuous fun z : Fin r → Fin (M + 1) → ℝ => fun i (_ : Fin 1) => pr (tw z) i :=
    continuous_pi fun i => continuous_pi fun _ =>
      (continuous_apply i).comp (continuous_pr.comp continuous_tw)
  exact continuous_pairW.comp_continuousOn
    ((continuousOn_liftG hP hg hS hPS).prodMk hpr.continuousOn)

end General

end JoinLift

/-! ### `Π^e(K)` is compact -/

/-- `Π^e(K)` is closed: in a limit, supports can only shrink, and faces of `K` are closed under
nonempty subsets. -/
theorem isClosed_PiK {r N : ℕ} (K : Cx N) (e : Fin r → ℕ) : IsClosed (PiK K e) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxP : x ∈ PiSet r N e :=
    (isClosed_PiSet N e).closure_subset (closure_mono (PiK_subset K e) hx)
  refine ⟨hxP, fun i => ?_⟩
  let U : Set (Fin r → Fin (N + 1) → ℝ) := ⋂ v ∈ supp (x i), {y | y i v ≠ 0}
  have hU : IsOpen U := isOpen_biInter_finset fun v _ =>
    isOpen_ne_fun ((continuous_apply v).comp (continuous_apply i)) continuous_const
  have hxU : x ∈ U := Set.mem_iInter₂.2 fun v hv => mem_supp.1 hv
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
  have hsub : supp (x i) ⊆ supp (y i) := fun v hv => mem_supp.2 (Set.mem_iInter₂.1 hyU v hv)
  exact K.down_closed _ (hy.2 i) _ hsub (supp_nonempty_of_mem_Simplex (hxP.1 i))

theorem isCompact_PiK {r N : ℕ} (K : Cx N) (e : Fin r → ℕ) : IsCompact (PiK K e) :=
  (isCompact_PiSet N e).of_isClosed_subset (isClosed_PiK K e) (PiK_subset K e)

open JoinLift in
/-- **Proposition 8.2** (deleted-join lift; [paper, Lemma 2.3]). An `𝔖_r`-map
`g : Π^e_M → W_r^{⊕d} ∖ 0` yields an `𝔖_r`-map `L : Σ^e_M → W_r^{⊕(d+1)} ∖ 0`, namely
`L(z) = (G(z), pr t(z))` with `G(z) = 𝒯(z) g((z_i / t_i)_i)` (`JoinLift.liftL`). -/
theorem exists_srMap_Sigma_of_Pi {r d M : ℕ} (hr : 1 ≤ r) {e : Fin r → ℕ}
    {g : (Fin r → Fin (M + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiSet r M e) (Wne r d) g) :
    ∃ L : (Fin r → Fin (M + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ,
      IsSrMap tupAct tupAct (SigmaSet r M e) (Wne r (d + 1)) L :=
  exists_srMap_lift hr (isCompact_PiSet M e) hg (fun _ hz => hz.1)
    fun _ hz h => tnorm_mem_PiSet hz h

open JoinLift in
/-- **Lemma 2.3** [paper] for a simplicial complex `K ⊆ Δ_N`: an `𝔖_r`-map
`g : Π_r^e(K) → W_r^{⊕d} ∖ 0` yields an `𝔖_r`-map `L : Σ_r^e(K) → W_r^{⊕(d+1)} ∖ 0`, by the same
formula as `exists_srMap_Sigma_of_Pi`. -/
theorem exists_srMap_SigmaK_of_PiK {r d N : ℕ} (hr : 1 ≤ r) (K : Cx N) {e : Fin r → ℕ}
    {g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiK K e) (Wne r d) g) :
    ∃ L : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (d + 1) → ℝ,
      IsSrMap tupAct tupAct (SigmaK K e) (Wne r (d + 1)) L :=
  exists_srMap_lift hr (isCompact_PiK K e) hg (fun _ hz => hz.1.1)
    fun _ hz h => tnorm_mem_PiK hz h

end AdmissiblePrescribable

end
