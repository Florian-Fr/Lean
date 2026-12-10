module

public import AdmissiblePrescribable.Prescribable.Inputs
public import AdmissiblePrescribable.Prime.Radial
public import AdmissiblePrescribable.Prime.TargetComplex

@[expose] public section

/-!
# Volovikov's theorem for `r` prime (fidelity check of `VolovikovInput`)

* `volovikovInput_prime`: for `r = p` prime, `VolovikovInput p D` holds. A nontrivial element
  `h` with `h^p = 1` of `𝔖_p` is a `p`-cycle, so it moves every face of the target complex `K`
  of `Prime/TargetComplex.lean`. Hence `H` acts freely on `|K|`, and PaperLib's simplicial Dold
  theorem applies to the composite `X → S(W_p^{⊕D}) → |K|` (radial projection). This checks the
  statement of `VolovikovInput` against Dold's theorem in the case `α = 1`. For every `r`,
  `VolovikovInput` is proved in `Volovikov/` (`Volovikov.volovikovInput`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

/-- An abelian subgroup `H ≤ 𝔖_p` whose elements satisfy `h^q = 1` (`q` prime) and which acts
transitively on `[p]` consists of `p`-cycles: every `h ≠ 1` in `H` generates a transitive
subgroup. (A transitive abelian group acts regularly, so `h` has no fixed point; its cycles all
have length `q`, whence `q ∣ p`, `q = p` and `h` is a `p`-cycle.) -/
theorem exists_pow_apply_eq_of_transitive {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {H : Subgroup (Equiv.Perm (Fin p))} (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g)
    (hpow : ∀ h ∈ H, h ^ q = 1) (htrans : ∀ i₀ i : Fin p, ∃ h ∈ H, h i₀ = i)
    {h : Equiv.Perm (Fin p)} (hh : h ∈ H) (hne : h ≠ 1) (i₀ i : Fin p) :
    ∃ m : ℕ, (h ^ m) i₀ = i := by
  classical
  have hfp : ∀ i, h i ≠ i := by
    intro k hk
    apply hne
    ext i
    obtain ⟨g, hg, rfl⟩ := htrans k i
    rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, hcomm h hh g hg, Equiv.Perm.mul_apply, hk]
  have : Fact q.Prime := ⟨hq⟩
  have hord : orderOf h = q := orderOf_eq_prime (hpow h hh) hne
  have hsupp : h.support = univ := by
    ext i
    simp [Equiv.Perm.mem_support, hfp i]
  have hqp : q = p := by
    have hmod := Equiv.Perm.card_compl_support_modEq (p := q) (n := 1) (σ := h)
      (by rw [pow_one]; exact hpow h hh)
    rw [hsupp, Finset.compl_univ, Finset.card_empty, Fintype.card_fin] at hmod
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.modEq_zero_iff_dvd.mp hmod.symm)
  have hcy : h.IsCycle := Equiv.Perm.isCycle_of_prime_order' (by rw [hord]; exact hq)
    (by rw [hord, hqp, Fintype.card_fin]; have := hp.two_le; omega)
  exact hcy.exists_pow_eq (hfp i₀) (hfp i)

/-- A subgroup `H ≤ 𝔖_p` without fixed points on `S(W_p^{⊕D})`, `D ≥ 1`, acts transitively on
`[p]`: otherwise the centered indicator of an orbit gives an `H`-fixed point. -/
theorem transitive_of_forall_SW {p D : ℕ} (hD : 0 < D) {H : Subgroup (Equiv.Perm (Fin p))}
    (hfix : ∀ y ∈ SW p D, ∃ h ∈ H, tupAct h y ≠ y) (i₀ i₁ : Fin p) : ∃ h ∈ H, h i₀ = i₁ := by
  classical
  by_contra hcon
  push Not at hcon
  set O : Finset (Fin p) := univ.filter fun i => ∃ h ∈ H, h i₀ = i with hO
  have hi₀O : i₀ ∈ O := by
    simp only [O, mem_filter, mem_univ, true_and]
    exact ⟨1, H.one_mem, rfl⟩
  have hi₁O : i₁ ∉ O := by
    simp only [O, mem_filter, mem_univ, true_and, not_exists, not_and]
    exact hcon
  have hOinv : ∀ h ∈ H, ∀ i, h.symm i ∈ O ↔ i ∈ O := by
    intro h hh i
    simp only [O, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, hgi⟩
      refine ⟨h * g, H.mul_mem hh hg, ?_⟩
      rw [Equiv.Perm.mul_apply, hgi, Equiv.apply_symm_apply]
    · rintro ⟨g, hg, hgi⟩
      refine ⟨h⁻¹ * g, H.mul_mem (H.inv_mem hh) hg, ?_⟩
      rw [Equiv.Perm.mul_apply, hgi, Equiv.Perm.inv_def]
  let y : Fin p → Fin D → ℝ := fun i _ => (if i ∈ O then (p : ℝ) else 0) - O.card
  have hyW : y ∈ W p D := by
    rw [mem_W_iff_forall]
    intro j
    simp [y, Finset.sum_sub_distrib, Finset.sum_ite_mem]
    ring
  have hy0 : y ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 i₁) ⟨0, hD⟩
    simp only [y, hi₁O, Pi.zero_apply] at h1
    have : O.card ≠ 0 := Finset.card_ne_zero.mpr ⟨i₀, hi₀O⟩
    simp_all
  obtain ⟨h, hh, hne⟩ := hfix _ (normalize_mem_SW ⟨hyW, hy0⟩)
  apply hne
  rw [← normalize_tupAct]
  congr 1
  funext i j
  simp only [tupAct_apply, y, hOinv h hh i]

/-- **Volovikov's theorem for `r` prime** is Dold's theorem: `VolovikovInput p D` holds. -/
theorem volovikovInput_prime {p : ℕ} (hp : p.Prime) (D : ℕ) : VolovikovInput p D := by
  classical
  intro q hq H hcomm hpow hfix X _ _ _ hconn g hgc hgS hgeq
  have hp2 : 2 ≤ p := hp.two_le
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · -- `S(W_p^{⊕0})` is empty, while `X` is not.
    obtain ⟨x⟩ := hconn.nonempty
    exact (SW_subset_Wne (hgS x)).2 (Subsingleton.elim _ _)
  have htrans := transitive_of_forall_SW hD hfix
  have htriv : ∀ (h : H) ⦃σ : Finset (Σ _ : Fin D, Fin p)⦄, σ ∈ targetCx p D hp2 →
      σ.map ⟨(h • ·), MulAction.injective h⟩ = σ → h = 1 := by
    intro h σ hσ hmap
    by_contra hne
    have hne' : (h : Equiv.Perm (Fin p)) ≠ 1 := fun h1 => hne (Subtype.ext h1)
    have hinv : ∀ w ∈ σ, h • w ∈ σ := fun w hw => by
      rw [← hmap]
      exact Finset.mem_map_of_mem _ hw
    have hinvk : ∀ m : ℕ, ∀ w ∈ σ, (h ^ m) • w ∈ σ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro w hw
        rw [pow_succ', mul_smul]
        exact hinv _ (ih w hw)
    obtain ⟨⟨j, i₀⟩, hw⟩ := hσ.1
    obtain ⟨i, hi⟩ := hσ.2 j
    obtain ⟨m, hm⟩ :=
      exists_pow_apply_eq_of_transitive hp hq hcomm hpow htrans h.2 hne' i₀ i
    apply hi
    have h' := hinvk m ⟨j, i₀⟩ hw
    rw [Sigma.smul_mk] at h'
    convert h' using 2
    rw [← hm]
    rfl
  let _ := (targetCx p D hp2).realizationMulAction H
  have : Nontrivial H := by
    obtain ⟨h, hh, h01⟩ := htrans ⟨0, by omega⟩ ⟨1, by omega⟩
    refine nontrivial_of_ne ⟨h, hh⟩ 1 fun h1 => ?_
    have h1' : h = 1 := congrArg Subtype.val h1
    rw [h1', Equiv.Perm.one_apply, Fin.mk.injEq] at h01
    omega
  have hfree : IsFreeAction H (targetCx p D hp2).Realization :=
    AbstractSimplicialComplex.IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer
      (targetCx p D hp2) H htriv
  have hdim : (targetCx p D hp2).dimension ≤ (((p - 1) * D - 1 : ℕ) : WithBot ℕ∞) := by
    rw [mul_comm]
    exact dimension_targetCx_le hp2
  -- The `H`-map `F = Φ ∘ g : X → |K|`.
  have hmem : ∀ x, g x ∈ Wne p D := fun x => SW_subset_Wne (hgS x)
  let F : X → (targetCx p D hp2).Realization :=
    fun x => ⟨Finsupp.equivFunOnFinite.symm (radial (g x)), radial_mem_realization hp2 (hmem x)⟩
  have hF : Continuous F := by
    rw [((targetCx p D hp2).isClosedEmbedding_realization_coe
      (Set.toFinite _)).isInducing.continuous_iff]
    have h2 := continuousOn_radial.comp_continuous hgc hmem
    convert h2 using 1
    funext x
    simp [F]
  have hFeq : ∀ (h : H) (x : X), F (h • x) = h • F x := by
    intro h x
    apply Subtype.ext
    rw [AbstractSimplicialComplex.realizationMulAction_smul_val (targetCx p D hp2) h]
    ext w
    have hw : w = h • (⟨w.1, h⁻¹ • w.2⟩ : Σ _ : Fin D, Fin p) := by
      rw [Sigma.smul_mk, smul_inv_smul]
    conv_rhs => rw [hw, Finsupp.mapDomain_apply_of_injective (MulAction.injective h)]
    simp only [F, Finsupp.coe_equivFunOnFinite_symm]
    rw [hgeq, radial_tupAct]
    rfl
  exact (AbstractSimplicialComplex.isEmpty_equivariantMap_realization_of_isNConnected
    (targetCx p D hp2) hconn hfree hdim).false ⟨⟨F, hF⟩, hFeq⟩

end AdmissiblePrescribable

end
