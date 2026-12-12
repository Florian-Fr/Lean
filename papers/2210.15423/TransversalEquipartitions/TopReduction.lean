module

public import TransversalEquipartitions.AvisRamos
public import TopComb.Kneser.Sarkaria

/-!
# From `k` to `k + 1` Radon pairs: Proposition 7.1

Section 7 of arXiv:2210.15423 derives `k + 1` minimal Radon pairs for families with
`χ(KG^{2^{k+1}}(F)) ≤ m` from `k` minimal Radon pairs for families with
`χ(KG^{2^k}(F)) ≤ 2m`. A first minimal Radon pair `(σ_1^+, σ_1^-)` comes from Sarkaria's
theorem applied to the unions of `2^k` pairwise disjoint members of one color class; the members
of `F` inside `σ_1^+` or inside `σ_1^-` then form a family with `χ(KG^{2^k}) ≤ 2m`.

* `TopRadonForm c d k m`: the statement of Proposition 7.1 for continuous maps;
* `IsRadonPairFor.exists_minimal`: every Radon pair for `f` contains a minimal one;
* `proposition_7_1_of_le`: the step from `k` to `k + 1` for one `d`, given `m ≤ c`;
* `le_of_topRadonForm`: the hypothesis for all `d ≥ 1` gives `m ≤ c`, by Theorem 3.3 and the
  bound of Avis and Ramos;
* `proposition_7_1`: Proposition 7.1 for all `d ≥ 1`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TransversalEquipartitions

/-- The statement in Proposition 7.1 of arXiv:2210.15423: for `n ≥ d + c + 2`, every continuous
map `Δ_{n-1} → ℝ^d` and every family `F` of subsets of `[n]` with `χ(KG^{2^k}(F)) ≤ m` have `k`
minimal Radon pairs avoiding `F`. The simplex is `Δ_n` here, with vertex set `Fin (n + 1)` and
`n + 1 ≥ d + c + 2`. -/
def TopRadonForm (c d k m : ℕ) : Prop :=
  ∀ n, d + c + 1 ≤ n → ∀ F : Set (Finset (Fin (n + 1))), FamilyColorable (2 ^ k) m F →
    ∀ f : (Fin (n + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex n) →
      ∃ σ τ : Fin k → Finset (Fin (n + 1)), (∀ t, IsMinRadonPairFor f (σ t) (τ t)) ∧
        AvoidsFamily σ τ F

/-- Every Radon pair for `f` contains a pair minimal under inclusion of either side. -/
theorem IsRadonPairFor.exists_minimal {n d : ℕ} {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    {σ τ : Finset (Fin (n + 1))} (h : IsRadonPairFor f σ τ) :
    ∃ σ' ⊆ σ, ∃ τ' ⊆ τ, IsMinRadonPairFor f σ' τ' := by
  classical
  let S : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) :=
    univ.filter fun p => p.1 ⊆ σ ∧ p.2 ⊆ τ ∧ IsRadonPairFor f p.1 p.2
  have hS : S.Nonempty := ⟨(σ, τ), by simp [S, h]⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => p.1.card + p.2.card) hS
  obtain ⟨hσ, hτ, hpair⟩ := (mem_filter.mp hp).2
  refine ⟨p.1, hσ, p.2, hτ, hpair, ?_, ?_⟩
  · intro τ' hτ'
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hsmall : (p.1, τ') ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨hσ, hτ'.1.trans hτ, hpair.1.mono_right hτ'.1, z, hz⟩
    have hle := hmin _ hsmall
    dsimp only at hle
    have hlt := card_lt_card hτ'
    omega
  · intro σ' hσ'
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hsmall : (σ', p.2) ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨hσ'.1.trans hσ, hτ, hpair.1.mono_left hσ'.1, z, hz⟩
    have hle := hmin _ hsmall
    dsimp only at hle
    have hlt := card_lt_card hσ'
    omega

/-- The statement for continuous maps contains statement (1) of Theorem 3.3 for linear maps. -/
theorem TopRadonForm.radonForm {c d k m : ℕ} (h : TopRadonForm c d k m) :
    RadonForm c d k m := by
  intro n hn a F hF
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨σ, τ, hmin, hav⟩ :=
    h N (by omega) F hF (linearMap a) (continuous_linearMap a).continuousOn
  exact ⟨σ, τ, fun t => (isMinRadonPairFor_linearMap_iff a _ _).mp (hmin t), hav⟩

/-- The first step of the proof of Proposition 7.1 of arXiv:2210.15423: its hypothesis, for all
`d ≥ 1`, gives `c ≥ Δ(2m, k) ≥ ⌈(2^k - 1) 2m / k⌉ ≥ m`. -/
theorem le_of_topRadonForm {c k m : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : ∀ d, 1 ≤ d → TopRadonForm c d k (2 * m)) : m ≤ c := by
  have hAR := avis_ramos (theorem_3_3 hc hk (by omega) fun d hd => (h d hd).radonForm)
  have hkpow : k ≤ 2 ^ k - 1 := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hkm : k * m ≤ k * c :=
    (Nat.mul_le_mul hkpow (by omega : m ≤ 2 * m)).trans hAR
  exact Nat.le_of_mul_le_mul_left hkm hk

theorem disjoint_of_disjoint_biUnion {α : Type*} [DecidableEq α] {r : ℕ}
    {ρ ρ' : Fin r → Finset α} (h : Disjoint (univ.biUnion ρ) (univ.biUnion ρ')) (j j' : Fin r) :
    Disjoint (ρ j) (ρ' j') :=
  h.mono (subset_biUnion_of_mem ρ (mem_univ j)) (subset_biUnion_of_mem ρ' (mem_univ j'))

/-- Proposition 7.1 of arXiv:2210.15423 for one dimension `d`, with `m ≤ c` as a hypothesis. -/
theorem proposition_7_1_of_le {c d k m : ℕ} (hmc : m ≤ c) (h : TopRadonForm c d k (2 * m)) :
    TopRadonForm c d (k + 1) m := by
  classical
  intro n hn F hF f hf
  obtain ⟨col, hcol, hprop⟩ := hF
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  -- the unions of `2^k` pairwise disjoint members of `F` of color `i`
  let G : Fin m → Set (Finset (Fin (n + 1))) := fun i =>
    {B | ∃ ρ : Fin (2 ^ k) → Finset (Fin (n + 1)), (∀ j, ρ j ∈ F ∧ col (ρ j) = i) ∧
      (∀ j j', j ≠ j' → Disjoint (ρ j) (ρ j')) ∧ B = univ.biUnion ρ}
  have hG (i : Fin m) : (G i).Intersecting := by
    rintro _ ⟨ρ, hρ, hρd, rfl⟩ _ ⟨ρ', hρ', hρd', rfl⟩ hdis
    let ρ'' : Fin (2 ^ (k + 1)) → Finset (Fin (n + 1)) := fun a =>
      if ha : a.val < 2 ^ k then ρ ⟨a.val, ha⟩
      else ρ' ⟨a.val - 2 ^ k, by have := a.isLt; omega⟩
    have hmem (a : Fin (2 ^ (k + 1))) : ρ'' a ∈ F ∧ col (ρ'' a) = i := by
      simp only [ρ'']
      split_ifs
      · exact hρ _
      · exact hρ' _
    have hdisj (a b : Fin (2 ^ (k + 1))) (hab : a ≠ b) : Disjoint (ρ'' a) (ρ'' b) := by
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp only [ρ'']
      split_ifs with ha hb hb'
      · exact hρd _ _ fun h => hab' (Fin.mk.inj_iff.mp h)
      · exact disjoint_of_disjoint_biUnion hdis _ _
      · exact (disjoint_of_disjoint_biUnion hdis _ _).symm
      · exact hρd' _ _ fun h => hab' (by have := Fin.mk.inj_iff.mp h; omega)
    obtain ⟨a, b, hne⟩ := hprop ρ'' (fun a => (hmem a).1) hdisj
    exact hne ((hmem a).2.trans (hmem b).2.symm)
  -- a first Radon pair, by Sarkaria's theorem
  let Gall : Set (Finset (Fin (n + 1))) := ⋃ i, G i
  have hf' : ContinuousOn f (Cx.ofMissing Gall).space := hf.mono fun x hx => ⟨hx.1, hx.2.1⟩
  obtain ⟨π, hπ, hπd, z, hz⟩ := sarkaria (r := 2) (N := n) Nat.prime_two.isPrimePow
    (by omega) Gall G (fun i => noDisjointFamily_two_iff.mpr (hG i)) subset_rfl f hf'
  have hpair : IsRadonPairFor f (π 0) (π 1) := ⟨hπd 0 1 (by decide), z, hz 0, hz 1⟩
  obtain ⟨σ1, hσ1, τ1, hτ1, hmin1⟩ := hpair.exists_minimal
  -- the members of `F` in `σ1` or in `τ1`
  let F' : Set (Finset (Fin (n + 1))) := {A | A ∈ F ∧ (A ⊆ σ1 ∨ A ⊆ τ1)}
  have hF' : FamilyColorable (2 ^ k) (2 * m) F' := by
    refine ⟨fun A => 2 * col A + if A ⊆ σ1 then 0 else 1, fun A hA => ?_, fun ρ hρ hρd => ?_⟩
    · have := hcol A hA.1
      dsimp only
      split_ifs <;> omega
    · by_contra hall
      push Not at hall
      let j0 : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
      have hcolj (j : Fin (2 ^ k)) : col (ρ j) = col (ρ j0) ∧ (ρ j ⊆ σ1 ↔ ρ j0 ⊆ σ1) := by
        have := hall j j0
        split_ifs at this with h1 h2 h2
        · exact ⟨by omega, iff_of_true h1 h2⟩
        · exfalso; omega
        · exfalso; omega
        · exact ⟨by omega, iff_of_false h1 h2⟩
      have hi : col (ρ j0) < m := hcol _ (hρ j0).1
      have hB : univ.biUnion ρ ∈ Gall :=
        Set.mem_iUnion.mpr ⟨⟨_, hi⟩, ρ, fun j => ⟨(hρ j).1, (hcolj j).1⟩, hρd, rfl⟩
      by_cases h0 : ρ j0 ⊆ σ1
      · refine (hπ 0).2 _ hB (biUnion_subset.mpr fun j _ => ?_)
        exact ((hcolj j).2.mpr h0).trans hσ1
      · refine (hπ 1).2 _ hB (biUnion_subset.mpr fun j _ => ?_)
        exact (((hρ j).2.resolve_left fun h => h0 ((hcolj j).2.mp h))).trans hτ1
  -- `k` further Radon pairs
  obtain ⟨σ', τ', hmin', hav'⟩ := h n hn F' hF' f hf
  refine ⟨Fin.cons σ1 σ', Fin.cons τ1 τ', fun t => ?_, ?_⟩
  · refine Fin.cases ?_ (fun t => ?_) t
    · simpa only [Fin.cons_zero] using hmin1
    · simpa only [Fin.cons_succ] using hmin' t
  · intro s A hA hall
    have h0 := hall 0
    simp only [Fin.cons_zero] at h0
    have hA' : A ∈ F' := by
      refine ⟨hA, ?_⟩
      split_ifs at h0
      · exact Or.inl h0
      · exact Or.inr h0
    refine hav' (fun t => s t.succ) A hA' fun t => ?_
    simpa only [Fin.cons_succ] using hall t.succ

/-- Proposition 7.1 of arXiv:2210.15423: if every continuous map `Δ_{n-1} → ℝ^d`, `n ≥ d + c + 2`,
and every family with `χ(KG^{2^k}) ≤ 2m` have `k` minimal Radon pairs avoiding the family, then
every family with `χ(KG^{2^{k+1}}) ≤ m` has `k + 1` such pairs. The hypothesis is taken for all
`d ≥ 1`, as in `theorem_3_3`; `proposition_7_1_of_le` is the version for one `d`. -/
theorem proposition_7_1 {c k m : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : ∀ d, 1 ≤ d → TopRadonForm c d k (2 * m)) (d : ℕ) (hd : 1 ≤ d) :
    TopRadonForm c d (k + 1) m :=
  proposition_7_1_of_le (le_of_topRadonForm hc hk hm h) (h d hd)

end TransversalEquipartitions
