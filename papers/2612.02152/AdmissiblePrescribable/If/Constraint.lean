module

public import AdmissiblePrescribable.Basic.Rep
public import AdmissiblePrescribable.Combinatorics.Tuple
public import AdmissiblePrescribable.Spaces.Deleted
public import AdmissiblePrescribable.Decomp.Superlevel

@[expose] public section

/-!
# The constraint map (Blueprint Proposition 8.3; paper Lemma 8.2)

We construct an `𝔖_r`-map `Φ : J_{N'} → W_r` whose zeros lie in `Σ^{d'}_{N'}`, where
`N' = (r - 1)(d + 2)` and `d' = lower r ((r - 1) d)` (Blueprint §8.0).

Encoding (Blueprint Prop. 8.3, *Setup*): the ground set is `E = Fin r × Fin (N + 1)`, and `𝔖_r`
acts on the first factor (`Constraint.rel`). For `S ⊆ E` the column sizes are
`col S i = |S_i|`. With `k` the lower value of the balanced tuple `e`:

* `I(S) = {i | |S_i| ≤ k + 1}`, `J(S) = {i | |S_i| = k + 2}`;
* `IsJ k S ℓ` says that `ℓ = j(S)`: `ℓ ∈ J(S)` and the column `S_ℓ` contains a vertex that is
  `≤` every vertex in the columns indexed by `J(S)`;
* `Active k e S ℓ` says that the `ℓ`-th entry of `Ψ₀(S)` is `1` (it is `0` otherwise): `S` is not
  a `Σ`-face and either `I(S) ≠ ∅` and `ℓ ∈ I(S)`, or `I(S) = ∅` and `ℓ = j(S)`.

Then `Ψ(z) = ∑_S λ_S(ẑ) Ψ₀(S)` (`Constraint.psi`) and `Φ = pr ∘ Ψ` (`Constraint.phi`).

*Deviation from the blueprint.* `Ψ₀(S)` is defined for every `S ⊆ E` by the case distinction
above, without first asking whether `S` is a join face. On `J_{N'}` only subsets of
`supp ẑ` (which are join faces) carry weight, so this changes nothing; it makes `(F1)` hold for
all `S`. The proof of the main claim is the blueprint's, reorganized as a counting argument:
with `S¹` the smallest non-`Σ`-face of positive weight and
`A = {S non-Σ-face of positive weight | I(S) = ∅}`, each `ℓ ∈ J(S¹)` equals `j(S)` for some
`S ∈ A` (steps 1–4), so `|J(S¹)| ≤ |A|`; and the sizes `|S|`, `S ∈ A`, are distinct numbers in
`[r(k+2), N'+1]` (step 5).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace Constraint

variable {r N : ℕ}

/-! ### Columns, `j(S)`, and `Ψ₀` -/

/-- The column sizes `|S_i| = #{v | (i, v) ∈ S}` of `S ⊆ [r] × 𝒱_N` (Blueprint Prop. 8.3). -/
def col (S : Finset (Fin r × Fin (N + 1))) (i : Fin r) : ℕ :=
  #(S.filter fun p => p.1 = i)

/-- `IsJ k S ℓ`: `ℓ = j(S)` (Blueprint Prop. 8.3), i.e. `|S_ℓ| = k + 2` and the column `S_ℓ`
contains a vertex `v` that is `≤` all vertices of the columns `S_i` with `|S_i| = k + 2`. -/
def IsJ (k : ℕ) (S : Finset (Fin r × Fin (N + 1))) (ℓ : Fin r) : Prop :=
  col S ℓ = k + 2 ∧ ∃ v, (ℓ, v) ∈ S ∧ ∀ p ∈ S, col S p.1 = k + 2 → v ≤ p.2

/-- `Active k e S ℓ`: the `ℓ`-th entry of `Ψ₀(S)` is `1` (Blueprint Prop. 8.3). -/
def Active (k : ℕ) (e : Fin r → ℕ) (S : Finset (Fin r × Fin (N + 1))) (ℓ : Fin r) : Prop :=
  ¬ Fits (col S) e ∧
    ((∃ i, col S i ≤ k + 1) ∧ col S ℓ ≤ k + 1 ∨ (∀ i, k + 2 ≤ col S i) ∧ IsJ k S ℓ)

open Classical in
/-- `Ψ₀(S) ∈ ℝ^r` (Blueprint Prop. 8.3): `0` for `Σ`-faces, `∑_{i ∈ I(S)} e_i` if `I(S) ≠ ∅`, and
`e_{j(S)}` (or `0` if `J(S) = ∅`) otherwise. -/
def psi0 (k : ℕ) (e : Fin r → ℕ) (S : Finset (Fin r × Fin (N + 1))) : Fin r → ℝ :=
  fun ℓ => if Active k e S ℓ then 1 else 0

/-- `ẑ(i, v) = z_{i,v}` (Blueprint Prop. 8.3). -/
def zhat (z : Fin r → Fin (N + 1) → ℝ) : Fin r × Fin (N + 1) → ℝ :=
  fun p => z p.1 p.2

/-- `Ψ(z) = ∑_S λ_S(ẑ) Ψ₀(S)` (Blueprint Prop. 8.3). -/
def psi (k : ℕ) (e : Fin r → ℕ) (z : Fin r → Fin (N + 1) → ℝ) : Fin r → ℝ :=
  ∑ S : Finset (Fin r × Fin (N + 1)), lam (zhat z) S • psi0 k e S

/-- The constraint map `Φ = pr ∘ Ψ`, with values in `W_r = W_r^{⊕1}` (Blueprint Prop. 8.3). -/
def phi (k : ℕ) (e : Fin r → ℕ) (z : Fin r → Fin (N + 1) → ℝ) : Fin r → Fin 1 → ℝ :=
  fun i _ => pr (psi k e z) i

/-! ### Equivariance (F1) -/

/-- The relabeling `(i, v) ↦ (π i, v)` of `[r] × 𝒱_N`. -/
def rel (N : ℕ) (π : Equiv.Perm (Fin r)) : Fin r × Fin (N + 1) ≃ Fin r × Fin (N + 1) :=
  Equiv.prodCongr π (Equiv.refl _)

@[simp] theorem rel_apply (π : Equiv.Perm (Fin r)) (p : Fin r × Fin (N + 1)) :
    rel N π p = (π p.1, p.2) := rfl

@[simp] theorem rel_symm_apply (π : Equiv.Perm (Fin r)) (p : Fin r × Fin (N + 1)) :
    (rel N π).symm p = (π.symm p.1, p.2) := rfl

/-- Relabeling by `π` moves the column `S_i` to position `π i`. -/
theorem col_map (π : Equiv.Perm (Fin r)) (S : Finset (Fin r × Fin (N + 1))) (i : Fin r) :
    col (S.map (rel N π).toEmbedding) (π i) = col S i := by
  unfold col
  rw [filter_map, card_map]
  refine congrArg card (filter_congr fun p _ => ?_)
  simp

theorem col_map' (π : Equiv.Perm (Fin r)) (S : Finset (Fin r × Fin (N + 1))) :
    col (S.map (rel N π).toEmbedding) = tupAct π (col S) := by
  funext j
  rw [tupAct_apply, ← col_map π S (π.symm j), Equiv.apply_symm_apply]

/-- `j(π S) = π j(S)` (part of (F1)). -/
theorem isJ_map {k : ℕ} (π : Equiv.Perm (Fin r)) (S : Finset (Fin r × Fin (N + 1)))
    (ℓ : Fin r) : IsJ k (S.map (rel N π).toEmbedding) (π ℓ) ↔ IsJ k S ℓ := by
  unfold IsJ
  rw [col_map]
  refine and_congr_right fun _ => exists_congr fun v => and_congr ?_ ?_
  · rw [mem_map_equiv]
    simp
  · rw [forall_mem_map]
    simp [col_map]

/-- The entries of `Ψ₀` are permuted by relabeling (part of (F1)). -/
theorem active_map {k : ℕ} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    (S : Finset (Fin r × Fin (N + 1))) (ℓ : Fin r) :
    Active k e (S.map (rel N π).toEmbedding) (π ℓ) ↔ Active k e S ℓ := by
  unfold Active
  rw [isJ_map, col_map', fits_tupAct_left_iff]
  simp only [tupAct_apply, Equiv.symm_apply_apply]
  rw [← π.exists_congr_left (p := fun i => col S i ≤ k + 1),
    ← π.forall_congr_left (p := fun i => k + 2 ≤ col S i)]

/-- **(F1)** `Ψ₀(π S) = π Ψ₀(S)`. -/
theorem psi0_map {k : ℕ} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    (S : Finset (Fin r × Fin (N + 1))) :
    psi0 k e (S.map (rel N π).toEmbedding) = tupAct π (psi0 k e S) := by
  funext ℓ
  have h := active_map (k := k) (e := e) π S (π.symm ℓ)
  rw [Equiv.apply_symm_apply] at h
  simp only [psi0, tupAct_apply]
  by_cases h' : Active k e S (π.symm ℓ)
  · rw [ite_eq_left h', ite_eq_left (h.2 h')]
  · rw [ite_eq_right h', ite_eq_right (mt h.1 h')]

theorem zhat_tupAct (π : Equiv.Perm (Fin r)) (z : Fin r → Fin (N + 1) → ℝ) :
    zhat (tupAct π z) = zhat z ∘ (rel N π).symm := rfl

/-- `Ψ(π z) = π Ψ(z)`: Lemma 4.1(a), (F1), and reindexing `S ↦ π S`. -/
theorem psi_tupAct {k : ℕ} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    (z : Fin r → Fin (N + 1) → ℝ) : psi k e (tupAct π z) = tupAct π (psi k e z) := by
  unfold psi
  rw [zhat_tupAct, ← (Equiv.finsetCongr (rel N π)).sum_comp]
  simp only [Equiv.finsetCongr_apply, lam_relabel, psi0_map]
  funext ℓ
  simp only [Finset.sum_apply, Pi.smul_apply, tupAct_apply]

/-- `Ψ` is continuous (Lemma 4.1(a)). -/
theorem continuous_psi (k : ℕ) (e : Fin r → ℕ) :
    Continuous (psi (N := N) k e) := by
  have hz : Continuous (zhat : (Fin r → Fin (N + 1) → ℝ) → Fin r × Fin (N + 1) → ℝ) :=
    continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  exact continuous_finsetSum _ fun S _ => ((continuous_lam S).comp hz).smul continuous_const

/-- `Φ` is an `𝔖_r`-map `J_N → W_r` (Blueprint Prop. 8.3, continuity and equivariance). -/
theorem isSrMap_phi (k : ℕ) (e : Fin r → ℕ) :
    IsSrMap tupAct tupAct (J r N) (W r 1) (phi k e) := by
  refine ⟨?_, fun z _ => ?_, fun π z _ => ?_⟩
  · exact (continuous_pi fun i => continuous_pi fun _ =>
      (continuous_apply i).comp (continuous_pr.comp (continuous_psi k e))).continuousOn
  · rw [mem_W_iff_forall]
    exact fun _ => sum_pr (psi k e z)
  · funext i j
    simp only [phi, psi_tupAct, pr_tupAct, tupAct_apply]

/-! ### The main claim -/

/-- The column sizes of `supp ẑ` are the support sizes of `z`. -/
theorem col_supp_zhat (z : Fin r → Fin (N + 1) → ℝ) : col (supp (zhat z)) = suppCard z := by
  funext i
  simp only [col, suppCard_apply]
  refine card_nbij' Prod.snd (fun v => (i, v)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_filter, mem_supp] at hp
    rw [mem_coe, mem_supp, ← hp.2]
    exact hp.1
  · intro v hv
    rw [mem_coe, mem_supp] at hv
    rw [mem_coe, mem_filter, mem_supp]
    exact ⟨hv, rfl⟩
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    exact Prod.ext hp.2.symm rfl
  · intro v _
    rfl

/-- **Main claim of Blueprint Prop. 8.3.** Let `e` be balanced with values `k` and `k + 1`, and
`N + 2 ≤ r (k + 2) + #{i | e i = k + 1}` (for `N = N'` this is an equality). If `z ∈ J_N` and
`pr Ψ(z) = 0`, then the support sizes of `z` fit `e`. -/
theorem fits_of_pr_psi_eq_zero {k : ℕ} {e : Fin r → ℕ} (he : ∀ i, e i = k ∨ e i = k + 1)
    (hN : N + 2 ≤ r * (k + 2) + #{i | e i = k + 1}) {z : Fin r → Fin (N + 1) → ℝ}
    (hz : z ∈ J r N) (h0 : pr (psi k e z) = 0) : Fits (suppCard z) e := by
  classical
  by_contra hfit
  -- basic facts about `ẑ` and its support `U` (a join face)
  have hy0 : ∀ p, 0 ≤ zhat z p := fun p => hz.1 p.1 p.2
  have hyne : zhat z ≠ 0 := by
    intro h
    have h1 : ∑ p, zhat z p = 1 := by
      rw [Fintype.sum_prod_type]
      exact hz.2.1
    rw [h] at h1
    simp at h1
  have hcolU := col_supp_zhat z
  have hinj : ∀ p ∈ supp (zhat z), ∀ q ∈ supp (zhat z), p.2 = q.2 → p = q := by
    intro p hp q hq h
    rw [mem_supp] at hp hq
    by_contra hne
    have h1 : p.1 ≠ q.1 := fun h1 => hne (Prod.ext h1 h)
    have hd := hz.2.2 p.1 q.1 h1
    rw [Finset.disjoint_left] at hd
    refine hd (mem_supp.2 hp) ?_
    rw [h]
    exact mem_supp.2 hq
  -- (F3) for subsets of `U`
  have hcardS : ∀ S ⊆ supp (zhat z), #S ≤ N + 1 := by
    intro S hS
    calc #S ≤ #(univ : Finset (Fin (N + 1))) :=
          card_le_card_of_injOn Prod.snd (fun _ _ => mem_coe.2 (mem_univ _))
            fun p hp q hq h => hinj p (hS (mem_coe.1 hp)) q (hS (mem_coe.1 hq)) h
      _ = N + 1 := by simp
  have hsumcol : ∀ S : Finset (Fin r × Fin (N + 1)), #S = ∑ i, col S i := fun S =>
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
  have hmono : ∀ S T : Finset (Fin r × Fin (N + 1)), S ⊆ T → ∀ i, col S i ≤ col T i :=
    fun S T h i => card_le_card (filter_subset_filter _ h)
  have hpsi : ∀ ℓ, psi k e z ℓ = ∑ S, lam (zhat z) S * psi0 k e S ℓ := by
    intro ℓ
    simp only [psi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hm_le : #{i | e i = k + 1} ≤ r := (card_filter_le _ _).trans (by simp)
  have hlamU : 0 < lam (zhat z) (supp (zhat z)) := lam_supp_pos hy0 hyne
  have hfitU : ¬ Fits (col (supp (zhat z))) e := by
    rw [hcolU]
    exact hfit
  -- (F4) for `U`: `Ψ₀(U) ≠ 0`
  have hF4 : ∃ ℓ, Active k e (supp (zhat z)) ℓ := by
    by_cases hI : ∃ i, col (supp (zhat z)) i ≤ k + 1
    · obtain ⟨i, hi⟩ := hI
      exact ⟨i, hfitU, Or.inl ⟨⟨i, hi⟩, hi⟩⟩
    · push Not at hI
      have hI' : ∀ i, k + 2 ≤ col (supp (zhat z)) i := fun i => hI i
      by_cases hB : ((supp (zhat z)).filter fun p => col (supp (zhat z)) p.1 = k + 2).Nonempty
      · obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image _ Prod.snd hB
        rw [mem_filter] at hp₀
        exact ⟨p₀.1, hfitU, Or.inr ⟨hI', hp₀.2, p₀.2, hp₀.1,
          fun p hp hpc => hmin p (mem_filter.2 ⟨hp, hpc⟩)⟩⟩
      · exfalso
        have h3 : ∀ i, k + 3 ≤ col (supp (zhat z)) i := by
          intro i
          by_contra h
          have hci : col (supp (zhat z)) i = k + 2 := by
            have := hI' i
            omega
          obtain ⟨p, hp⟩ : ((supp (zhat z)).filter fun p => p.1 = i).Nonempty := by
            rw [← card_pos]
            unfold col at hci
            omega
          rw [mem_filter] at hp
          exact hB ⟨p, mem_filter.2 ⟨hp.1, by rw [hp.2]; exact hci⟩⟩
        have h4 : r * (k + 3) ≤ #(supp (zhat z)) := by
          rw [hsumcol]
          calc r * (k + 3) = ∑ _i : Fin r, (k + 3) := by simp
            _ ≤ ∑ i, col (supp (zhat z)) i := sum_le_sum fun i _ => h3 i
        have h5 := hcardS _ subset_rfl
        have h6 : r * (k + 3) = r * (k + 2) + r := by ring
        omega
  -- all coordinates of `Ψ(z)` are positive
  have hnn : ∀ S ℓ, 0 ≤ lam (zhat z) S * psi0 k e S ℓ := fun S ℓ =>
    mul_nonneg lam_nonneg (by unfold psi0; split_ifs <;> norm_num)
  have hpos : ∀ ℓ, 0 < psi k e z ℓ := by
    have hall : ∀ i j, psi k e z i = psi k e z j := pr_eq_zero_iff.1 h0
    obtain ⟨ℓ₀, hℓ₀⟩ := hF4
    have hpos0 : 0 < psi k e z ℓ₀ := by
      rw [hpsi]
      calc 0 < lam (zhat z) (supp (zhat z)) * psi0 k e (supp (zhat z)) ℓ₀ := by
            rw [psi0, ite_eq_left hℓ₀, mul_one]
            exact hlamU
        _ ≤ _ := single_le_sum (fun S _ => hnn S ℓ₀) (mem_univ _)
    intro ℓ
    rw [hall ℓ ℓ₀]
    exact hpos0
  -- every coordinate is witnessed by a set of positive weight
  have hwit : ∀ ℓ, ∃ S, 0 < lam (zhat z) S ∧ Active k e S ℓ := by
    intro ℓ
    by_contra hno
    push Not at hno
    have : psi k e z ℓ = 0 := by
      rw [hpsi]
      refine sum_eq_zero fun S _ => ?_
      by_cases hS : 0 < lam (zhat z) S
      · rw [psi0, ite_eq_right (hno S hS), mul_zero]
      · rw [le_antisymm (not_lt.1 hS) lam_nonneg, zero_mul]
    exact (hpos ℓ).ne' this
  -- the chain `𝒞'` of non-`Σ`-faces of positive weight, and its smallest member `S¹`
  have hchain : ∀ S T, 0 < lam (zhat z) S → 0 < lam (zhat z) T → S ⊆ T ∨ T ⊆ S := by
    intro S T hS hT
    by_cases hST : S = T
    · exact Or.inl (subset_of_eq hST)
    · exact isChain_lam_pos (zhat z) hS hT hST
  set C : Finset (Finset (Fin r × Fin (N + 1))) :=
    univ.filter fun S => 0 < lam (zhat z) S ∧ ¬ Fits (col S) e with hC
  have hUC : supp (zhat z) ∈ C := mem_filter.2 ⟨mem_univ _, hlamU, hfitU⟩
  obtain ⟨S₁, hS₁C, hS₁min⟩ := exists_min_image C card ⟨_, hUC⟩
  have hS₁C' := (mem_filter.1 hS₁C).2
  have hS₁sub : ∀ S ∈ C, S₁ ⊆ S := by
    intro S hS
    rcases hchain S₁ S hS₁C'.1 (mem_filter.1 hS).2.1 with h | h
    · exact h
    · exact subset_of_eq (eq_of_subset_of_card_le h (hS₁min S hS)).symm
  -- (F5) and step 1: all columns of `S¹` have size `≤ k + 2`
  have hF5 : ∀ (S : Finset (Fin r × Fin (N + 1))) ℓ, Active k e S ℓ → col S ℓ ≤ k + 2 := by
    rintro S ℓ ⟨-, ⟨-, h⟩ | ⟨-, h, -⟩⟩ <;> omega
  have hstep1 : ∀ ℓ, col S₁ ℓ ≤ k + 2 := by
    intro ℓ
    obtain ⟨S, hS, hact⟩ := hwit ℓ
    have hSC : S ∈ C := mem_filter.2 ⟨mem_univ _, hS, hact.1⟩
    exact (hmono _ _ (hS₁sub S hSC) ℓ).trans (hF5 S ℓ hact)
  -- step 2: `|J(S¹)| ≥ r - t + 1` (Lemma 2.3)
  have hstep2 : #{i | e i = k + 1} + 1 ≤ #{i | col S₁ i = k + 2} := by
    by_contra h
    exact hS₁C'.2 ((fits_iff_of_balanced he).2 ⟨hstep1, by omega⟩)
  -- steps 3–4: every `ℓ ∈ J(S¹)` is `j(S)` for some `S ∈ A`
  set A := C.filter fun S => ∀ i, k + 2 ≤ col S i with hA
  have hjle : ∀ S ∈ C, #(univ.filter fun ℓ => IsJ k S ℓ) ≤ 1 := by
    intro S hS
    have hSU : S ⊆ supp (zhat z) := subset_supp_of_lam_pos (mem_filter.1 hS).2.1
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨ha1, v, hav, hv⟩ := (mem_filter.1 ha).2
    obtain ⟨hb1, w, hbw, hw⟩ := (mem_filter.1 hb).2
    have hvw : v = w := le_antisymm (hv _ hbw hb1) (hw _ hav ha1)
    subst hvw
    exact congrArg Prod.fst (hinj _ (hSU hav) _ (hSU hbw) rfl)
  have hstep3 : #{i | col S₁ i = k + 2} ≤ #A := by
    calc #{i | col S₁ i = k + 2}
        ≤ #(A.biUnion fun S => univ.filter fun ℓ => IsJ k S ℓ) := by
          refine card_le_card fun ℓ hℓ => ?_
          have hℓ' := (mem_filter.1 hℓ).2
          obtain ⟨S, hS, hact⟩ := hwit ℓ
          have hSC : S ∈ C := mem_filter.2 ⟨mem_univ _, hS, hact.1⟩
          have hge := hmono _ _ (hS₁sub S hSC) ℓ
          rcases hact.2 with ⟨-, h⟩ | ⟨hall, hj⟩
          · omega
          · exact mem_biUnion.2 ⟨S, mem_filter.2 ⟨hSC, hall⟩, mem_filter.2 ⟨mem_univ _, hj⟩⟩
      _ ≤ ∑ S ∈ A, #(univ.filter fun ℓ => IsJ k S ℓ) := card_biUnion_le
      _ ≤ ∑ _S ∈ A, 1 := sum_le_sum fun S hS => hjle S (mem_filter.1 hS).1
      _ = #A := by simp
  -- step 5: the sizes `|S|`, `S ∈ A`, are distinct numbers in `[r (k + 2), N + 1]`
  have hstep4 : #A ≤ N + 1 + 1 - r * (k + 2) := by
    have hinjA : Set.InjOn card (A : Set (Finset (Fin r × Fin (N + 1)))) := by
      intro S hS T hT h
      have hS' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hS)).1).2.1
      have hT' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hT)).1).2.1
      rcases hchain S T hS' hT' with h' | h'
      · exact eq_of_subset_of_card_le h' h.ge
      · exact (eq_of_subset_of_card_le h' h.le).symm
    rw [← card_image_of_injOn hinjA, ← Nat.card_Icc]
    refine card_le_card fun n hn => ?_
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hn
    have hSA := mem_filter.1 hS
    have hSC := mem_filter.1 hSA.1
    rw [mem_Icc]
    constructor
    · rw [hsumcol S]
      calc r * (k + 2) = ∑ _i : Fin r, (k + 2) := by simp
        _ ≤ ∑ i, col S i := sum_le_sum fun i _ => hSA.2 i
    · exact hcardS S (subset_supp_of_lam_pos hSC.2.1)
  omega

end Constraint

/-- The main claim of Proposition 8.3 for the explicit constraint map `Φ = pr ∘ Ψ`, with
`N' = (r - 1)(d + 2)` and `d' = lower r ((r - 1) d)`: `Φ(z) = 0` implies `z ∈ Σ^{d'}_{N'}`. -/
theorem Constraint.mem_SigmaSet_of_phi_eq_zero {r d : ℕ} (hr : 2 ≤ r)
    {z : Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ} (hz : z ∈ J r ((r - 1) * (d + 2)))
    (h0 : Constraint.phi ((r - 1) * d / r) (lower r ((r - 1) * d)) z = 0) :
    z ∈ SigmaSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d)) := by
  set T := (r - 1) * d with hT
  refine ⟨hz, Constraint.fits_of_pr_psi_eq_zero (lower_eq_or r T) ?_ hz ?_⟩
  · -- numerology: `N' + 2 = r (k + 2) + ρ`, and `d'` has `ρ` entries equal to `k + 1`
    have hcard : #{i | lower r T i = T / r + 1} = T % r := by
      have : (univ.filter fun i : Fin r => lower r T i = T / r + 1) =
          univ.filter fun i : Fin r => r - T % r ≤ (i : ℕ) := by
        refine filter_congr fun i _ => ?_
        simp only [lower]
        split_ifs <;> omega
      rw [this, card_filter_le_val]
      have := Nat.mod_lt T (by omega : 0 < r)
      omega
    rw [hcard]
    have h1 := Nat.div_add_mod T r
    have h2 : (r - 1) * (d + 2) = T + (r - 1) * 2 := by rw [hT, mul_add]
    rw [h2, mul_add]
    omega
  · funext i
    have := congrFun (congrFun h0 i) 0
    simpa [Constraint.phi] using this

/-- **Proposition 8.3** (constraint map; [paper, Lemma 8.2]). With `N' = (r - 1)(d + 2)` and
`d' = lower r ((r - 1) d)`, there is an `𝔖_r`-map `Φ : J_{N'} → W_r` such that `Φ(z) = 0` implies
`z ∈ Σ^{d'}_{N'}`. -/
theorem exists_constraint_map {r d : ℕ} (hr : 2 ≤ r) :
    ∃ Φ : (Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin r → Fin 1 → ℝ,
      IsSrMap tupAct tupAct (J r ((r - 1) * (d + 2))) (W r 1) Φ ∧
      ∀ z ∈ J r ((r - 1) * (d + 2)), Φ z = 0 →
        z ∈ SigmaSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d)) :=
  ⟨_, Constraint.isSrMap_phi _ _, fun _ hz h0 => Constraint.mem_SigmaSet_of_phi_eq_zero hr hz h0⟩

namespace Constraint

variable {r N : ℕ}

/-- `Ψ` vanishes at every `z` whose support sizes fit `e`: only subsets `S ⊆ supp ẑ` carry weight,
their column sizes fit `e` as well, and `Ψ₀(S) = 0` for such `S`. -/
theorem psi_eq_zero_of_fits {k : ℕ} {e : Fin r → ℕ} {z : Fin r → Fin (N + 1) → ℝ}
    (hfit : Fits (suppCard z) e) : psi k e z = 0 := by
  classical
  refine Finset.sum_eq_zero fun S _ => ?_
  rcases (lam_nonneg (z := zhat z) (S := S)).eq_or_lt with h | h
  · rw [← h, zero_smul]
  · have hS := subset_supp_of_lam_pos h
    have hfitS : Fits (col S) e := by
      refine hfit.mono (fun i => ?_) le_rfl
      rw [← col_supp_zhat z]
      exact card_le_card (filter_subset_filter _ hS)
    have h0 : psi0 k e S = 0 := by
      funext ℓ
      simp only [psi0, Pi.zero_apply]
      split_ifs with hA
      · exact absurd hfitS hA.1
      · rfl
    rw [h0, smul_zero]

/-- `Φ` vanishes on `Σ^e_N`. -/
theorem phi_eq_zero_of_mem_SigmaSet {k : ℕ} {e : Fin r → ℕ} {z : Fin r → Fin (N + 1) → ℝ}
    (hz : z ∈ SigmaSet r N e) : phi k e z = 0 := by
  have h := psi_eq_zero_of_fits (k := k) hz.2
  funext i j
  simp [phi, h, pr_apply]

end Constraint

/-- **Lemma 8.2** [paper], in full. With `N' = (r - 1)(d + 2)` and `d' = lower r ((r - 1) d)` (the
balanced tuple with sum `(r - 1)d`), there is an `𝔖_r`-map `Φ : J_{N'} → W_r` with
`Φ⁻¹(0) = Σ^{d'}_{N'}`. -/
theorem lemma_8_2 {r d : ℕ} (hr : 2 ≤ r) :
    ∃ Φ : (Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin r → Fin 1 → ℝ,
      IsSrMap tupAct tupAct (J r ((r - 1) * (d + 2))) (W r 1) Φ ∧
      ∀ z ∈ J r ((r - 1) * (d + 2)),
        (Φ z = 0 ↔ z ∈ SigmaSet r ((r - 1) * (d + 2)) (lower r ((r - 1) * d))) :=
  ⟨_, Constraint.isSrMap_phi _ _, fun _ hz =>
    ⟨fun h0 => Constraint.mem_SigmaSet_of_phi_eq_zero hr hz h0,
      Constraint.phi_eq_zero_of_mem_SigmaSet⟩⟩

end AdmissiblePrescribable

end
