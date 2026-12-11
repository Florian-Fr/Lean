module

public import AdmissiblePrescribable.Decomp.OrderStat
public import TopComb.Decomp.Superlevel
public import TopComb.Spaces.Deleted
public import TopComb.Spaces.Join
public import AdmissiblePrescribable.Spaces.Model

@[expose] public section

/-!
# The explicit map `Π^{d'}_{N'} → 𝓗` (Blueprint Prop. 8.1)

Let `d' = lower r ((r - 1) d)` (Blueprint Lemma 2.2 with `T = (r - 1) d`) and
`N' = (r - 1)(d + 2) ≤ N`. For `x ∈ Π^{d'}_{N'}` with zero-padding `x̃ ∈ (Δ_N)^r`, and
`k = k₁`, put

* `ρᵢ = ρ_k(xᵢ)` (Lemma 4.3), `R = ∑ᵢ ρᵢ`, `ε = 1 / (2 (N + 1))`;
* `Dᵢ = ∑_v P_k(xᵢ)_v`;
* `Aᵢ = (1 - R/ε)₊ • P_k(x̃ᵢ) / max(Dᵢ, ε)` (`psiA`);
* `B_φ = λ_{S_φ}(ρ) / max(R, ε)` for `φ ∈ Q_{≺1̂}` and `B_φ = 0` otherwise (`psiB`).

Then `Ψ(x) = (A, B)` (`psiH`) is continuous and equivariant on the whole ambient space, and maps
`Π^{d'}_{N'}` into `𝓗 = X_{N,k₁} * Y` (`psiH_mem_Hocolim`). Since `ρ_k` and `P_k` commute with
zero-padding, we compute them on `ℝ^{N'+1}` and pad only `P_k(xᵢ)`.

The auxiliary definitions live in the namespace `AdmissiblePrescribable.ToHocolim`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

namespace ToHocolim

variable {r M N : ℕ}

/-! ### Zero-padding `ℝ^{M+1} → ℝ^{N+1}` -/

/-- Zero-padding: a vector on the vertices `0, …, M` viewed as a vector on `0, …, N`. -/
def pad (N : ℕ) (x : Fin (M + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun v => if h : (v : ℕ) < M + 1 then x ⟨v, h⟩ else 0

theorem pad_castLE (hMN : M ≤ N) (x : Fin (M + 1) → ℝ) (u : Fin (M + 1)) :
    pad N x (Fin.castLE (by omega) u) = x u := by
  simp [pad, u.isLt]

theorem pad_nonneg {x : Fin (M + 1) → ℝ} (hx : ∀ v, 0 ≤ x v) (v : Fin (N + 1)) :
    0 ≤ pad N x v := by
  unfold pad
  split_ifs
  exacts [hx _, le_rfl]

theorem pad_smul (c : ℝ) (x : Fin (M + 1) → ℝ) : pad N (c • x) = c • pad N x := by
  funext v
  simp only [pad, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem continuous_pad : Continuous (pad (M := M) N) := by
  refine continuous_pi fun v => ?_
  unfold pad
  by_cases h : (v : ℕ) < M + 1
  · simp only [h, ↓reduceDIte]
    exact continuous_apply _
  · simp only [h, ↓reduceDIte]
    exact continuous_const

theorem supp_pad (hMN : M ≤ N) (x : Fin (M + 1) → ℝ) :
    supp (pad N x) = (supp x).map (Fin.castLEEmb (by omega)) := by
  ext v
  simp only [mem_supp, mem_map, Fin.coe_castLEEmb]
  constructor
  · intro h
    unfold pad at h
    split_ifs at h with hv
    · exact ⟨⟨v, hv⟩, h, Fin.ext rfl⟩
    · exact absurd rfl h
  · rintro ⟨u, hu, rfl⟩
    rwa [pad_castLE hMN]

theorem sum_pad (hMN : M ≤ N) (x : Fin (M + 1) → ℝ) : ∑ v, pad N x v = ∑ v, x v := by
  rw [← sum_subset (subset_univ ((univ : Finset (Fin (M + 1))).map
    (Fin.castLEEmb (show M + 1 ≤ N + 1 by omega))))]
  · rw [sum_map]
    exact sum_congr rfl fun u _ => pad_castLE hMN x u
  · intro v _ hv
    unfold pad
    split_ifs with h
    · exact (hv (mem_map.2 ⟨⟨v, h⟩, mem_univ _, Fin.ext rfl⟩)).elim
    · rfl

/-! ### The ingredients of `Ψ` -/

/-- `ε = 1 / (2 (N + 1))` (Blueprint Prop. 8.1). -/
def epsH (N : ℕ) : ℝ :=
  1 / (2 * ((N : ℝ) + 1))

/-- `ρ = (ρ_k(xᵢ))ᵢ` (Blueprint Prop. 8.1, Lemma 4.3). -/
def rhoT (k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) : Fin r → ℝ :=
  fun i => rho k (x i)

/-- `R = ∑ᵢ ρᵢ` (Blueprint Prop. 8.1). -/
def Rsum (k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) : ℝ :=
  ∑ i, rhoT k x i

/-- `Dᵢ = ∑_v P_k(xᵢ)_v` (Blueprint Prop. 8.1). -/
def Dsum (k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) (i : Fin r) : ℝ :=
  ∑ v, Pk k (x i) v

/-- The tuple `(P_k(x̃ᵢ) / max(Dᵢ, ε))ᵢ`; it lies in `X_{N,k}` when `R < ε`. -/
def xPush (N k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) : Fin r → Fin (N + 1) → ℝ :=
  fun i => pad N ((max (Dsum k x i) (epsH N))⁻¹ • Pk k (x i))

/-- `A = (1 - R/ε)₊ • (P_k(x̃ᵢ) / max(Dᵢ, ε))ᵢ` (Blueprint Prop. 8.1). -/
def psiA (N k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) : Fin r → Fin (N + 1) → ℝ :=
  max (1 - Rsum k x / epsH N) 0 • xPush N k x

open Classical in
/-- `λ_{S_φ}(ρ)` for `φ ∈ Q_{≺1̂}`, and `0` for all other `φ` (Blueprint Prop. 8.1). -/
def lamQ (dd : Fin r → ℕ) (x : Fin r → Fin (M + 1) → ℝ) : (Fin r → Fin (r + 1)) → ℝ :=
  fun φ => if φ ∈ Qlt dd then lam (rhoT (k1 dd) x) (oneSet φ) else 0

/-- `B = λ(ρ) / max(R, ε)` (Blueprint Prop. 8.1). -/
def psiB (N : ℕ) (dd : Fin r → ℕ) (x : Fin r → Fin (M + 1) → ℝ) :
    (Fin r → Fin (r + 1)) → ℝ :=
  (max (Rsum (k1 dd) x) (epsH N))⁻¹ • lamQ dd x

/-- **The map `Ψ` of Blueprint Prop. 8.1**: `Ψ(x) = (A, B)`. -/
def psiH (N : ℕ) (dd : Fin r → ℕ) (x : Fin r → Fin (M + 1) → ℝ) :
    (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ) :=
  (psiA N (k1 dd) x, psiB N dd x)

theorem epsH_pos (N : ℕ) : 0 < epsH N := by
  unfold epsH
  positivity

theorem max_epsH_pos (a : ℝ) (N : ℕ) : 0 < max a (epsH N) :=
  lt_max_of_lt_right (epsH_pos N)

theorem rhoT_nonneg (k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) (i : Fin r) : 0 ≤ rhoT k x i :=
  rho_nonneg

theorem Rsum_nonneg (k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) : 0 ≤ Rsum k x :=
  sum_nonneg fun i _ => rhoT_nonneg k x i

/-! ### Continuity -/

theorem continuous_rhoT (k : ℕ) : Continuous (rhoT (r := r) (M := M) k) :=
  continuous_pi fun i => (continuous_rho k).comp (continuous_apply i)

theorem continuous_Rsum (k : ℕ) : Continuous (Rsum (r := r) (M := M) k) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_rhoT k)

theorem continuous_Dsum (k : ℕ) (i : Fin r) :
    Continuous fun x : Fin r → Fin (M + 1) → ℝ => Dsum k x i :=
  continuous_finsetSum _ fun v _ => (continuous_Pk_apply k v).comp (continuous_apply i)

theorem continuous_xPush (N k : ℕ) : Continuous (xPush (r := r) (M := M) N k) := by
  refine continuous_pi fun i => continuous_pad.comp ?_
  have hP : Continuous fun x : Fin r → Fin (M + 1) → ℝ => Pk k (x i) :=
    (continuous_Pk k).comp (continuous_apply i)
  exact (((continuous_Dsum k i).max continuous_const).inv₀ fun _ => (max_epsH_pos _ N).ne').smul hP

theorem continuous_psiA (N k : ℕ) : Continuous (psiA (r := r) (M := M) N k) :=
  ((continuous_const.sub ((continuous_Rsum k).div_const _)).max continuous_const).smul
    (continuous_xPush N k)

theorem continuous_lamQ (dd : Fin r → ℕ) : Continuous (lamQ (M := M) dd) := by
  refine continuous_pi fun φ => ?_
  unfold lamQ
  by_cases h : φ ∈ Qlt dd
  · simp only [h, ↓reduceIte]
    exact (continuous_lam _).comp (continuous_rhoT _)
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem continuous_psiB (N : ℕ) (dd : Fin r → ℕ) : Continuous (psiB (M := M) N dd) :=
  (((continuous_Rsum _).max continuous_const).inv₀ fun _ => (max_epsH_pos _ N).ne').smul
    (continuous_lamQ dd)

theorem continuous_psiH (N : ℕ) (dd : Fin r → ℕ) : Continuous (psiH (M := M) N dd) :=
  (continuous_psiA N (k1 dd)).prodMk (continuous_psiB N dd)

/-! ### Equivariance -/

theorem rhoT_tupAct (k : ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → Fin (M + 1) → ℝ) :
    rhoT k (tupAct π x) = tupAct π (rhoT k x) :=
  rfl

theorem Rsum_tupAct (k : ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → Fin (M + 1) → ℝ) :
    Rsum k (tupAct π x) = Rsum k x := by
  rw [Rsum, rhoT_tupAct, sum_tupAct, Rsum]

theorem xPush_tupAct (N k : ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → Fin (M + 1) → ℝ) :
    xPush N k (tupAct π x) = tupAct π (xPush N k x) :=
  rfl

theorem psiA_tupAct (N k : ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → Fin (M + 1) → ℝ) :
    psiA N k (tupAct π x) = tupAct π (psiA N k x) := by
  rw [psiA, psiA, Rsum_tupAct, xPush_tupAct, tupAct_smul]

theorem lamQ_tupAct (dd : Fin r → ℕ) (π : Equiv.Perm (Fin r)) (x : Fin r → Fin (M + 1) → ℝ) :
    lamQ dd (tupAct π x) = qAct π (lamQ dd x) := by
  funext φ
  simp only [lamQ, qAct_apply]
  by_cases h : φ ∈ Qlt dd
  · have h' : tupAct π.symm φ ∈ Qlt dd := (tupAct_mem_Qlt_iff π.symm).2 h
    simp only [h, h', ↓reduceIte]
    rw [oneSet_tupAct, rhoT_tupAct]
    rw [← lam_relabel π (rhoT (k1 dd) x) ((oneSet φ).map π.symm.toEmbedding)]
    congr 1
    ext i
    simp
  · have h' : tupAct π.symm φ ∉ Qlt dd := fun h' => h ((tupAct_mem_Qlt_iff π.symm).1 h')
    simp only [h, h', ↓reduceIte]

theorem psiB_tupAct (N : ℕ) (dd : Fin r → ℕ) (π : Equiv.Perm (Fin r))
    (x : Fin r → Fin (M + 1) → ℝ) : psiB N dd (tupAct π x) = qAct π (psiB N dd x) := by
  rw [psiB, psiB, Rsum_tupAct, lamQ_tupAct, qAct_smul]

/-- `Ψ` is equivariant on the whole ambient space. -/
theorem psiH_tupAct (N : ℕ) (dd : Fin r → ℕ) (π : Equiv.Perm (Fin r))
    (x : Fin r → Fin (M + 1) → ℝ) : psiH N dd (tupAct π x) = hAct π (psiH N dd x) := by
  rw [psiH, psiH, psiA_tupAct, psiB_tupAct]
  rfl

/-! ### The `B`-part: `λ(ρ) / R` is a point of the order complex `Y` -/

/-- Blueprint Prop. 8.1, `B`-part: `supp ρ = {i | |supp xᵢ| ≥ k + 2}` (Lemma 4.3(b)). -/
theorem supp_rhoT {x : Fin r → Fin (M + 1) → ℝ} (hx : ∀ i v, 0 ≤ x i v) (k : ℕ) :
    supp (rhoT k x) = univ.filter fun i => k + 2 ≤ suppCard x i := by
  ext i
  rw [mem_filter, mem_supp, show rhoT k x i = rho k (x i) from rfl, Ne,
    rho_eq_zero_iff (hx i), suppCard_apply]
  simp only [mem_univ, true_and]
  omega

/-- Blueprint Prop. 8.1, `B`-part: if the support sizes of `x` fit `e`, and `eᵢ ≤ k₁` whenever
`dᵢ = k₁`, then at most `s` of the `ρᵢ` are nonzero (Lemma 2.4 with `n = n₁`, `k = k₁`). -/
theorem card_supp_rhoT_le {dd e : Fin r → ℕ} {x : Fin r → Fin (M + 1) → ℝ}
    (hx : x ∈ PiSet r M e) (he : ∀ i, dd i = k1 dd → e i ≤ k1 dd) :
    #(supp (rhoT (k1 dd) x)) ≤ s dd := by
  rw [supp_rhoT (fun i v => (hx.1 i).1 v)]
  have h := hx.2.2.card_large_le (k := k1 dd) (n := #{i | dd i = k1 dd})
    (card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact he i hi)
  have := card_eq_k1_add_s dd
  omega

section LamQ

variable {dd : Fin r → ℕ} {x : Fin r → Fin (M + 1) → ℝ} {φ ψ : Fin r → Fin (r + 1)}

theorem lamQ_nonneg : 0 ≤ lamQ dd x φ := by
  unfold lamQ
  split_ifs
  exacts [lam_nonneg, le_rfl]

theorem mem_Qlt_of_lamQ_ne_zero (h : lamQ dd x φ ≠ 0) : φ ∈ Qlt dd := by
  by_contra hφ
  apply h
  simp only [lamQ, hφ, ↓reduceIte]

theorem lam_pos_of_lamQ_ne_zero (h : lamQ dd x φ ≠ 0) :
    0 < lam (rhoT (k1 dd) x) (oneSet φ) := by
  have hφ := mem_Qlt_of_lamQ_ne_zero h
  have h' : lamQ dd x φ = lam (rhoT (k1 dd) x) (oneSet φ) := by
    simp only [lamQ, hφ, ↓reduceIte]
  rw [h'] at h
  exact lam_nonneg.lt_of_ne (Ne.symm h)

/-- Blueprint Prop. 8.1, `B`-part: the support of `λ(ρ)` on `Q_{≺1̂}` is a chain
(Lemma 4.1(c) and Lemma 3.2). -/
theorem lamQ_chain (hφ : lamQ dd x φ ≠ 0) (hψ : lamQ dd x ψ ≠ 0) : Pre φ ψ ∨ Pre ψ φ := by
  have h1 := (mem_Qlt_iff.1 (mem_Qlt_of_lamQ_ne_zero hφ)).1
  have h2 := (mem_Qlt_iff.1 (mem_Qlt_of_lamQ_ne_zero hψ)).1
  rw [pre_iff_oneSet_subset h1 h2, pre_iff_oneSet_subset h2 h1]
  by_cases h : oneSet φ = oneSet ψ
  · left
    rw [h]
  · rcases isChain_lam_pos (rhoT (k1 dd) x) (lam_pos_of_lamQ_ne_zero hφ)
      (lam_pos_of_lamQ_ne_zero hψ) h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

/-- Blueprint Prop. 8.1, `B`-part: `∑_{φ ∈ Q_{≺1̂}} λ_{S_φ}(ρ) = ∑_{S ≠ ∅} λ_S(ρ) = R`, using
the bijection `φ ↦ S_φ` of Lemma 3.2 and Lemma 4.1(b), (d). -/
theorem sum_lamQ (hs : #(supp (rhoT (k1 dd) x)) ≤ s dd) :
    ∑ φ, lamQ dd x φ = Rsum (k1 dd) x := by
  classical
  have h1 : ∑ φ, lamQ dd x φ =
      ∑ φ ∈ univ.filter (· ∈ Qlt dd), lam (rhoT (k1 dd) x) (oneSet φ) := by
    rw [sum_filter]
    rfl
  have h2 : ∑ φ ∈ univ.filter (· ∈ Qlt dd), lam (rhoT (k1 dd) x) (oneSet φ) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin r) => S.Nonempty ∧ #S ≤ s dd),
        lam (rhoT (k1 dd) x) S := by
    refine sum_nbij' oneSet ofSet ?_ ?_ ?_ ?_ ?_ <;> intro a ha <;>
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
    · exact (mem_Qlt_iff.1 ha).2
    · exact ofSet_mem_Qlt_iff.2 ha
    · exact ofSet_oneSet (mem_Qlt_iff.1 ha).1
    · exact oneSet_ofSet a
  have h3 : ∑ S ∈ univ.filter (fun S : Finset (Fin r) => S.Nonempty ∧ #S ≤ s dd),
        lam (rhoT (k1 dd) x) S =
      ∑ S ∈ univ.filter (fun S : Finset (Fin r) => S.Nonempty), lam (rhoT (k1 dd) x) S := by
    refine sum_subset (fun S hS => ?_) fun S hS hS' => ?_
    · simp only [mem_filter, mem_univ, true_and] at hS ⊢
      exact hS.1
    · simp only [mem_filter, mem_univ, true_and, not_and, not_le] at hS hS'
      by_contra hne
      have hpos : 0 < lam (rhoT (k1 dd) x) S := lam_nonneg.lt_of_ne (Ne.symm hne)
      have := card_le_card (subset_supp_of_lam_pos hpos)
      have := hS' hS
      omega
  rw [h1, h2, h3, sum_lam_nonempty (rhoT_nonneg _ x)]
  rfl

/-- Blueprint Prop. 8.1, `B`-part: for `R > 0`, `λ(ρ) / R ∈ Y`. -/
theorem inv_smul_lamQ_mem_Y (hs : #(supp (rhoT (k1 dd) x)) ≤ s dd)
    (hR : 0 < Rsum (k1 dd) x) : (Rsum (k1 dd) x)⁻¹ • lamQ dd x ∈ Y dd := by
  have hR' := inv_pos.2 hR
  refine ⟨fun φ => mul_nonneg hR'.le lamQ_nonneg, fun φ hφ => ?_, ?_, fun φ ψ hφ hψ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul] at hφ
    exact mem_Qlt_of_lamQ_ne_zero (right_ne_zero_of_mul hφ)
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_lamQ hs, inv_mul_cancel₀ hR.ne']
  · simp only [Pi.smul_apply, smul_eq_mul] at hφ hψ
    exact lamQ_chain (right_ne_zero_of_mul hφ) (right_ne_zero_of_mul hψ)

/-- Blueprint Prop. 8.1, `B`-part: `λ(ρ) = R • y` with `y ∈ Y`, or `λ(ρ) = 0` if `R = 0`. -/
theorem lamQ_mem_Cone (hs : #(supp (rhoT (k1 dd) x)) ≤ s dd) : lamQ dd x ∈ Cone (Y dd) := by
  rcases (Rsum_nonneg (k1 dd) x).eq_or_lt with h | h
  · have h0 : lamQ dd x = 0 := by
      funext φ
      exact (sum_eq_zero_iff_of_nonneg (fun φ _ => lamQ_nonneg)).1
        ((sum_lamQ hs).trans h.symm) φ (mem_univ φ)
    rw [h0]
    exact zero_mem_Cone _
  · have := smul_mem_Cone (inv_smul_lamQ_mem_Y hs h) h.le
    rwa [smul_smul, mul_inv_cancel₀ h.ne', one_smul] at this

end LamQ

theorem smul_mem_Cone_of_mem_Cone {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {a : E}
    (ha : a ∈ Cone S) {c : ℝ} (hc : 0 ≤ c) : c • a ∈ Cone S := by
  rcases ha with h | ⟨c', hc', x, hx, rfl⟩
  · rw [Set.mem_singleton_iff] at h
    rw [h, smul_zero]
    exact zero_mem_Cone S
  · rw [smul_smul]
    exact smul_mem_Cone hx (mul_nonneg hc hc'.le)

/-! ### The `A`-part: for `R < ε`, the pushed tuple lies in `X_{N,k}` -/

/-- A point of `Δ_M` has a coordinate `≥ 1 / (M + 1)`. -/
theorem exists_ge_inv_card {y : Fin (M + 1) → ℝ} (hy : y ∈ Simplex M) :
    ∃ v, 1 / ((M : ℝ) + 1) ≤ y v := by
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le (s := univ) univ_nonempty
    (f := fun _ => 1 / ((M : ℝ) + 1)) (g := y) (by
      rw [hy.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_one_div_cancel (by positivity)])
  exact ⟨v, hv⟩

/-- Blueprint Prop. 8.1, `A`-part: if `R < ε` then every `Dᵢ > ε` (Lemma 4.3(d)). -/
theorem epsH_lt_Dsum {x : Fin r → Fin (M + 1) → ℝ} (hx : ∀ i, x i ∈ Simplex M) (hMN : M ≤ N)
    (k : ℕ) (hR : Rsum k x < epsH N) (i : Fin r) : epsH N < Dsum k x i := by
  obtain ⟨v, hv⟩ := exists_ge_inv_card (hx i)
  have hρ : rho k (x i) ≤ Rsum k x :=
    single_le_sum (f := rhoT k x) (fun j _ => rhoT_nonneg k x j) (mem_univ i)
  have h1 := sub_rho_le_sum_Pk k (x i) v
  have hM : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have h2 : 2 * epsH N ≤ 1 / ((M : ℝ) + 1) := by
    have : 2 * epsH N = 1 / ((N : ℝ) + 1) := by
      unfold epsH
      field_simp
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  unfold Dsum
  linarith

theorem supp_xPush (hMN : M ≤ N) (k : ℕ) (x : Fin r → Fin (M + 1) → ℝ) (i : Fin r) :
    supp (xPush N k x i) =
      (supp (Pk k (x i))).map (Fin.castLEEmb (show M + 1 ≤ N + 1 by omega)) := by
  rw [xPush, supp_pad hMN, supp_smul (inv_ne_zero (max_epsH_pos _ N).ne')]

/-- Blueprint Prop. 8.1, `A`-part: if `R < ε`, then `x' = (P_k(x̃ᵢ) / Dᵢ)ᵢ ∈ X_{N,k}`
(Lemma 4.3(c)). -/
theorem xPush_mem_X {e : Fin r → ℕ} {x : Fin r → Fin (M + 1) → ℝ} (hx : x ∈ PiSet r M e)
    (hMN : M ≤ N) (k : ℕ) (hR : Rsum k x < epsH N) : xPush N k x ∈ X r N k := by
  have hD := epsH_lt_Dsum hx.1 hMN k hR
  refine ⟨fun i => ⟨⟨fun v => ?_, ?_⟩, ?_⟩, fun i j hij => ?_⟩
  · exact pad_nonneg (fun u => mul_nonneg (inv_nonneg.2 (max_epsH_pos _ N).le)
      (Pk_nonneg _ _ _)) v
  · rw [xPush, sum_pad hMN, max_eq_left (hD i).le]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ ((epsH_pos N).trans (hD i)).ne'
  · rw [supp_xPush hMN, card_map]
    exact card_supp_Pk_le
  · rw [supp_xPush hMN, supp_xPush hMN, disjoint_map]
    exact (hx.2.1 i j hij).mono supp_Pk_subset supp_Pk_subset

/-! ### `Ψ` maps `Π^{d'}_{N'}` into `𝓗` -/

/-- Blueprint Prop. 8.1, `Ψ(x) ∈ 𝓗`, for `x ∈ Π^e_M` with `M ≤ N` and `eᵢ ≤ k₁` whenever
`dᵢ = k₁`. With `t = min(1, R/ε)`: `A = (1 - t) x'` with `x' ∈ X_{N,k₁}` (or `A = 0`),
`B = t y` with `y ∈ Y` (or `B = 0`), and `ω₁(A) + ω₂(B) = 1`. -/
theorem psiH_mem_Hocolim (hr : 1 ≤ r) {dd e : Fin r → ℕ} {x : Fin r → Fin (M + 1) → ℝ}
    (hx : x ∈ PiSet r M e) (hMN : M ≤ N) (he : ∀ i, dd i = k1 dd → e i ≤ k1 dd) :
    psiH N dd x ∈ Hocolim r N dd := by
  have hs := card_supp_rhoT_le hx he
  have hε := epsH_pos N
  have hω2 : omega2 (psiB N dd x) = (max (Rsum (k1 dd) x) (epsH N))⁻¹ * Rsum (k1 dd) x := by
    rw [psiB, omega2_smul, omega2, sum_lamQ hs]
  refine ⟨?_, ?_, ?_⟩
  · show psiA N (k1 dd) x ∈ Cone (X r N (k1 dd))
    unfold psiA
    rcases (le_max_right (1 - Rsum (k1 dd) x / epsH N) 0).eq_or_lt with h | h
    · rw [← h, zero_smul]
      exact zero_mem_Cone _
    · have h' : 0 < 1 - Rsum (k1 dd) x / epsH N := (lt_max_iff.1 h).resolve_right (lt_irrefl 0)
      have hRε : Rsum (k1 dd) x < epsH N := by
        rw [sub_pos, div_lt_one hε] at h'
        exact h'
      exact smul_mem_Cone (xPush_mem_X hx hMN _ hRε) h.le
  · exact smul_mem_Cone_of_mem_Cone (lamQ_mem_Cone hs) (inv_nonneg.2 (max_epsH_pos _ N).le)
  · show omega1 (psiA N (k1 dd) x) + omega2 (psiB N dd x) = 1
    rw [hω2, psiA, omega1_smul]
    rcases lt_or_ge (Rsum (k1 dd) x) (epsH N) with hRε | hRε
    · have h1 : 0 ≤ 1 - Rsum (k1 dd) x / epsH N := by
        rw [sub_nonneg, div_le_one hε]
        exact hRε.le
      rw [omega1_of_mem_X hr (xPush_mem_X hx hMN _ hRε), max_eq_right hRε.le, max_eq_left h1]
      field_simp
      ring
    · have h1 : 1 - Rsum (k1 dd) x / epsH N ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hε, one_mul]
        exact hRε
      rw [max_eq_right h1, max_eq_left hRε, zero_mul, zero_add,
        inv_mul_cancel₀ (hε.trans_le hRε).ne']

end ToHocolim

open ToHocolim in
/-- **Proposition 8.1** (explicit map into `𝓗`). Let `d' = lower r ((r - 1) d)` be the tuple of
Lemma 2.2 with `T = (r - 1) d` and `N' = (r - 1)(d + 2) ≤ N`. If `dd` is nondecreasing with
`∑ᵢ d̂ᵢ ≥ (r - 1) d`, there is an `𝔖_r`-map `Ψ : Π^{d'}_{N'} → 𝓗_{r,N}(dd)`, namely
`ToHocolim.psiH`. Points of `Δ_{N'}` are zero-padded to `Δ_N`. -/
theorem exists_srMap_Pi_to_Hocolim {r d N : ℕ} (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hmono : Monotone dd) (hge : (r - 1) * d ≤ ∑ i, dhat dd i) (hN : (r - 1) * (d + 2) ≤ N) :
    ∃ Ψ : (Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ) →
        (Fin r → Fin (N + 1) → ℝ) × ((Fin r → Fin (r + 1)) → ℝ),
      IsSrMap tupAct hAct (PiSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d)))
        (Hocolim r N dd) Ψ :=
  ⟨psiH N dd, IsSrMap.of_continuous (continuous_psiH N dd)
    (fun _ hx => psiH_mem_Hocolim (by omega) hx hN fun _ hi =>
      lower_le_k1 hmono (by omega) hge hi)
    (psiH_tupAct N dd)⟩

end AdmissiblePrescribable

end
