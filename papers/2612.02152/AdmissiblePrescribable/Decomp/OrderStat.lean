module

public import TopComb.Basic.Action
public import AdmissiblePrescribable.Spaces.Model

@[expose] public section

/-!
# The order statistic `ρ_k` and the push `P_k` into the `k`-skeleton (Blueprint Lemma 4.3)

For `z : U → ℝ` put `ρ_k(z) = max ({0} ∪ {min_{v ∈ T} z v | T ⊆ U, |T| = k + 2})` and
`P_k(z)_v = (z v - ρ_k(z))₊`. For `z ≥ 0`, `ρ_k(z)` is the `(k + 2)`-nd largest entry of `z`
(or `0`), and `P_k(z)` is supported on at most `k + 1` points of `supp z`.

The formulas are global: `ρ_k` and `P_k` are continuous on all of `ℝ^U`. Most of the
statements below hold for every `z`, not only for `z ≥ 0`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable
open TopComb

variable {U U' : Type*} [Fintype U] [Fintype U']

/-- `ρ_k(z) = max ({0} ∪ {min_{v ∈ T} z v | |T| = k + 2})` (Blueprint Lemma 4.3). The `dite`
only makes the integrand total; every `T` in the range is nonempty. -/
def rho (k : ℕ) (z : U → ℝ) : ℝ :=
  (univ.powersetCard (k + 2)).fold max 0 fun T => if h : T.Nonempty then T.inf' h z else 0

/-- `P_k(z)_v = (z v - ρ_k(z))₊` (Blueprint Lemma 4.3). -/
def Pk (k : ℕ) (z : U → ℝ) (v : U) : ℝ :=
  max (z v - rho k z) 0

variable {k : ℕ} {z : U → ℝ} {c : ℝ} {v : U}

/-! ### Basic API -/

/-- `ρ_k(z) ≤ c` iff `c ≥ 0` and every `(k + 2)`-set contains a point with `z ≤ c`. -/
theorem rho_le_iff :
    rho k z ≤ c ↔ 0 ≤ c ∧ ∀ T : Finset U, T.card = k + 2 → ∃ v ∈ T, z v ≤ c := by
  rw [rho, fold_max_le]
  refine and_congr_right fun _ => forall_congr' fun T => ?_
  simp only [mem_powersetCard, subset_univ, true_and]
  refine imp_congr_right fun hT => ?_
  have hT' : T.Nonempty := card_pos.1 (by omega)
  simp only [hT', ↓reduceDIte, inf'_le_iff]

theorem rho_nonneg : 0 ≤ rho k z :=
  (rho_le_iff.1 le_rfl).1

theorem exists_le_rho {T : Finset U} (hT : T.card = k + 2) : ∃ v ∈ T, z v ≤ rho k z :=
  (rho_le_iff.1 le_rfl).2 T hT

theorem Pk_nonneg (k : ℕ) (z : U → ℝ) (v : U) : 0 ≤ Pk k z v :=
  le_max_right _ _

theorem Pk_pos_iff : 0 < Pk k z v ↔ rho k z < z v := by
  simp [Pk, lt_max_iff, sub_pos]

theorem mem_supp_Pk : v ∈ supp (Pk k z) ↔ rho k z < z v := by
  rw [mem_supp, ← Pk_pos_iff]
  exact ⟨fun h => (Pk_nonneg k z v).lt_of_ne' h, ne_of_gt⟩

/-! ### (a) Continuity -/

/-- A finite `max`-fold of continuous functions is continuous. -/
private theorem continuous_fold_max {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (b : ℝ)
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x => s.fold max b (f · x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih => simpa only [fold_insert ha] using (hf a).max ih

/-- Blueprint Lemma 4.3(a): `ρ_k` is continuous on `ℝ^U`. -/
theorem continuous_rho (k : ℕ) : Continuous (rho k : (U → ℝ) → ℝ) := by
  refine continuous_fold_max _ 0 fun T => ?_
  split_ifs with hT
  · exact Continuous.finset_inf'_apply hT fun v _ => continuous_apply v
  · exact continuous_const

theorem continuous_Pk_apply (k : ℕ) (v : U) : Continuous fun z : U → ℝ => Pk k z v :=
  ((continuous_apply v).sub (continuous_rho k)).max continuous_const

/-- `P_k` is continuous on `ℝ^U`. -/
theorem continuous_Pk (k : ℕ) : Continuous (Pk k : (U → ℝ) → U → ℝ) :=
  continuous_pi fun v => continuous_Pk_apply k v

/-! ### (b)–(d) -/

/-- Blueprint Lemma 4.3(b): for `z ≥ 0`, `ρ_k(z) = 0` iff `|supp z| ≤ k + 1`. -/
theorem rho_eq_zero_iff (hz : ∀ v, 0 ≤ z v) : rho k z = 0 ↔ (supp z).card ≤ k + 1 := by
  constructor
  · intro h0
    by_contra hlt
    obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (s := supp z) (n := k + 2) (by omega)
    obtain ⟨v, hvT, hv⟩ := exists_le_rho (z := z) hTc
    exact mem_supp.1 (hTs hvT) (le_antisymm (h0 ▸ hv) (hz v))
  · intro hcard
    refine le_antisymm (rho_le_iff.2 ⟨le_rfl, fun T hT => ?_⟩) rho_nonneg
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have hTs : T ⊆ supp z := fun v hv => mem_supp.2 (hne v hv).ne'
    have := card_le_card hTs
    omega

/-- Blueprint Lemma 4.3(c): `supp P_k(z) ⊆ supp z` (for every `z`). -/
theorem supp_Pk_subset : supp (Pk k z) ⊆ supp z := fun _ hv =>
  mem_supp.2 (rho_nonneg.trans_lt (mem_supp_Pk.1 hv)).ne'

/-- Blueprint Lemma 4.3(c): `|supp P_k(z)| ≤ k + 1` (for every `z`). -/
theorem card_supp_Pk_le : (supp (Pk k z)).card ≤ k + 1 := by
  by_contra hlt
  obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (s := supp (Pk k z)) (n := k + 2) (by omega)
  obtain ⟨v, hvT, hv⟩ := exists_le_rho (z := z) hTc
  exact hv.not_gt (mem_supp_Pk.1 (hTs hvT))

/-- Blueprint Lemma 4.3(d): `z v - ρ_k(z) ≤ ∑_u P_k(z)_u` for every `v` (and every `z`). -/
theorem sub_rho_le_sum_Pk (k : ℕ) (z : U → ℝ) (v : U) : z v - rho k z ≤ ∑ u, Pk k z u :=
  (le_max_left _ _).trans (single_le_sum (fun u _ => Pk_nonneg k z u) (mem_univ v))

/-- If `z ≥ 0` already lies in the `k`-skeleton, then `P_k(z) = z`. -/
theorem Pk_eq_self (hz : ∀ v, 0 ≤ z v) (hcard : (supp z).card ≤ k + 1) : Pk k z = z := by
  funext v
  rw [Pk, (rho_eq_zero_iff hz).2 hcard, sub_zero, max_eq_left (hz v)]

/-! ### Relabeling and homogeneity -/

/-- `ρ_k` is invariant under relabeling the ground set. -/
theorem rho_relabel (e : U ≃ U') (k : ℕ) (z : U → ℝ) : rho k (z ∘ e.symm) = rho k z := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [rho_le_iff, rho_le_iff]
  refine and_congr_right fun _ => ⟨fun h T hT => ?_, fun h T hT => ?_⟩
  · obtain ⟨v, hv, hvc⟩ := h (T.map e.toEmbedding) (by rwa [card_map])
    exact ⟨e.symm v, mem_map_equiv.1 hv, hvc⟩
  · obtain ⟨v, hv, hvc⟩ := h (T.map e.symm.toEmbedding) (by rwa [card_map])
    exact ⟨e v, by simpa using hv, by simpa using hvc⟩

/-- `P_k` is equivariant under relabeling the ground set. -/
theorem Pk_relabel (e : U ≃ U') (k : ℕ) (z : U → ℝ) : Pk k (z ∘ e.symm) = Pk k z ∘ e.symm := by
  funext v
  simp [Pk, rho_relabel]

theorem rho_smul (hc : 0 ≤ c) (k : ℕ) (z : U → ℝ) : rho k (c • z) = c * rho k z := by
  rw [rho, rho, ← fold_hom (op := max) (m := (c * ·)) fun x y => mul_max_of_nonneg x y hc,
    mul_zero]
  refine fold_congr fun T _ => ?_
  split_ifs with hT
  · exact (apply_inf'_eq_inf'_comp hT (c * ·) fun x y => mul_min_of_nonneg x y hc).symm
  · simp

theorem Pk_smul (hc : 0 ≤ c) (k : ℕ) (z : U → ℝ) : Pk k (c • z) = c • Pk k z := by
  funext v
  simp only [Pk, Pi.smul_apply, smul_eq_mul, rho_smul hc, ← mul_sub]
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

end AdmissiblePrescribable

end
