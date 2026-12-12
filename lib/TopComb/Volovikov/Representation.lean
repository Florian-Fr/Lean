module

public import TopComb.Volovikov.FreeRepresentation

@[expose] public section

/-!
# Volovikov's theorem for linear representations of elementary abelian groups

Let `G ≅ (ℤ/p)^n` (a finite commutative group of exponent `p`, `p` prime) act linearly on a
finite-dimensional real vector space `V` without nonzero fixed vectors, and continuously on a
`(dim V − 1)`-connected space `X`. Then every `G`-equivariant map `X → V` has a zero
(`exists_eq_zero_of_representation`). Equivalently, there is no `G`-map from `X` to the
fixed-point-free sphere `S(V)`. This is Volovikov's lemma (A. Yu. Volovikov, *On the index of
G-spaces*, Sb. Math. 191 (2000); Lemma 3.3 of arXiv:1702.05466) for linear representation spheres
and a connectivity hypothesis on `X`.

The proof splits `V` into nontrivial characters of `G` (`exists_charFamily`), as
`Volovikov.exists_family` does for `ℤ/q`, and applies Volovikov's theorem for a family of
characters (`Volovikov.exists_common_zero`):

* a real functional `ℓ` has the Fourier coefficients `u ↦ ∑_g ζ_p^{−χ(g)} ℓ (g u)`, one for each
  character `χ : G → ℤ/p` (`charAvg`); they transform by `χ` and sum to `|Ĝ| ℓ`, and the
  coefficient of the trivial character vanishes, so a nonzero vector is detected by a coefficient
  of a nontrivial character (`exists_isCharFunctional_ne_zero`);
* each such functional lowers the dimension of the common kernel by at least
  `periodicityDegree p`, since for odd `p` the values `ζ_p^{χ(g)} ≠ ±1` are not real.
-/

noncomputable section

open Module Multiplicative

namespace TopComb.Volovikov

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
  {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V)

local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- A real-linear functional `φ : V → ℂ` transforms by the character `χ : G → ℤ/p`:
`φ (g u) = ζ_p^{χ(g)} φ u`. -/
def IsCharFunctional (χ : G →* Multiplicative (ZMod p)) (φ : V →ₗ[ℝ] ℂ) : Prop :=
  ∀ (g : G) (u : V), φ (ρ g u) = ψ (toAdd (χ g)) * φ u

/-- The Fourier coefficient `u ↦ ∑_g ζ_p^{−χ(g)} ℓ (g u)` of a functional `ℓ`. -/
def charAvg (ℓ : V →ₗ[ℝ] ℂ) (χ : G →* Multiplicative (ZMod p)) : V →ₗ[ℝ] ℂ :=
  ∑ g : G, (ψ (-toAdd (χ g)) : ℂ) • (ℓ ∘ₗ ρ g)

theorem charAvg_apply (ℓ : V →ₗ[ℝ] ℂ) (χ : G →* Multiplicative (ZMod p)) (u : V) :
    charAvg ρ ℓ χ u = ∑ g : G, ψ (-toAdd (χ g)) * ℓ (ρ g u) := by
  simp [charAvg, LinearMap.sum_apply]

theorem isCharFunctional_charAvg (ℓ : V →ₗ[ℝ] ℂ) (χ : G →* Multiplicative (ZMod p)) :
    IsCharFunctional ρ χ (charAvg ρ ℓ χ) := by
  intro h u
  rw [charAvg_apply, charAvg_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
  simp only [Equiv.coe_mulRight, map_mul, toAdd_mul]
  congr 2
  ring

/-- Fourier inversion: if the characters separate the points of `G`, the coefficients of `ℓ`
sum to `|Ĝ| ℓ`. -/
theorem sum_charAvg [Fintype (G →* Multiplicative (ZMod p))]
    (hsep : ∀ g : G, g ≠ 1 → ∃ χ : G →* Multiplicative (ZMod p), χ g ≠ 1)
    (ℓ : V →ₗ[ℝ] ℂ) (u : V) :
    ∑ χ : G →* Multiplicative (ZMod p), charAvg ρ ℓ χ u =
      Fintype.card (G →* Multiplicative (ZMod p)) * ℓ u := by
  classical
  simp only [charAvg_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Fintype.sum_eq_single 1 fun g hg => ?_]
  · simp
  · obtain ⟨χ₀, hχ₀⟩ := hsep g⁻¹ (inv_ne_one.2 hg)
    have h := sum_hom_apply_eq_zero (p := p) (g := g⁻¹) hχ₀
    have : ∀ χ : G →* Multiplicative (ZMod p), ψ (-toAdd (χ g)) = ψ (toAdd (χ g⁻¹)) :=
      fun χ => by rw [map_inv, toAdd_inv]
    simp_rw [this, h, zero_mul]

/-- The coefficient of the trivial character vanishes if `ρ` has no nonzero fixed vector. -/
theorem charAvg_one (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) (ℓ : V →ₗ[ℝ] ℂ) (u : V) :
    charAvg (p := p) ρ ℓ 1 u = 0 := by
  simp only [charAvg_apply, MonoidHom.one_apply, toAdd_one, neg_zero, AddChar.map_zero_eq_one,
    one_mul]
  rw [← map_sum ℓ, hfix (∑ g : G, ρ g u) ?_, map_zero]
  intro h
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  rfl

/-- For `p = 2`, the coefficients of a real functional are real. -/
theorem charAvg_im (h2 : p = 2) (ℓ : Dual ℝ V) (χ : G →* Multiplicative (ZMod p)) (u : V) :
    (charAvg ρ (Complex.ofRealCLM.toLinearMap ∘ₗ ℓ) χ u).im = 0 := by
  subst h2
  simp [charAvg_apply, Complex.im_sum, Complex.mul_im, stdAddChar_two_im]

/-- A nonzero vector is detected by a functional transforming by a nontrivial character, real if
`p = 2`. -/
theorem exists_isCharFunctional_ne_zero [Fintype (G →* Multiplicative (ZMod p))]
    (hsep : ∀ g : G, g ≠ 1 → ∃ χ : G →* Multiplicative (ZMod p), χ g ≠ 1)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) {v : V} (hv : v ≠ 0) :
    ∃ χ : G →* Multiplicative (ZMod p), χ ≠ 1 ∧ ∃ φ : V →ₗ[ℝ] ℂ, IsCharFunctional ρ χ φ ∧
      (p = 2 → ∀ u, (φ u).im = 0) ∧ φ v ≠ 0 := by
  obtain ⟨ℓ₀, hℓ₀⟩ := Module.Projective.exists_dual_ne_zero ℝ hv
  set ℓ : V →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ ℓ₀ with hℓ
  by_contra! hno
  have hall : ∀ χ : G →* Multiplicative (ZMod p), charAvg ρ ℓ χ v = 0 := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      exact charAvg_one (p := p) ρ hfix ℓ v
    · exact hno χ hχ _ (isCharFunctional_charAvg ρ ℓ χ) (fun h2 u => charAvg_im ρ h2 ℓ₀ χ u)
  have hsum := sum_charAvg ρ hsep ℓ v
  simp only [hall, Finset.sum_const_zero] at hsum
  have hc0 : (Fintype.card (G →* Multiplicative (ZMod p)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hℓv : ℓ v = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hc0
  exact hℓ₀ (by simpa [hℓ] using hℓv)

/-- A functional transforming by a nontrivial character and nonzero on an invariant subspace `K`
lowers its dimension by at least `periodicityDegree p`. -/
theorem finrank_map_ker_add_le_of_char [FiniteDimensional ℝ V] {K : Submodule ℝ V}
    (hK : ∀ g, ∀ v ∈ K, ρ g v ∈ K) {χ : G →* Multiplicative (ZMod p)} (hχ : χ ≠ 1)
    {φ : V →ₗ[ℝ] ℂ} (hφ : IsCharFunctional ρ χ φ) {v : V} (hvK : v ∈ K) (hv : φ v ≠ 0) :
    finrank ℝ ((LinearMap.ker (φ.domRestrict K)).map K.subtype) + periodicityDegree p ≤
      finrank ℝ K := by
  rw [Submodule.finrank_map_subtype_eq,
    ← LinearMap.finrank_range_add_finrank_ker (φ.domRestrict K), add_comm]
  gcongr
  unfold periodicityDegree
  split_ifs with hp
  · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    have hmem : φ.domRestrict K ⟨v, hvK⟩ ∈ LinearMap.range (φ.domRestrict K) :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv hmem
  · obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
      by_contra! h
      exact hχ (MonoidHom.ext h)
    have ha : toAdd (χ g) ≠ 0 := by
      rwa [Ne, ← ofAdd_eq_one, ofAdd_toAdd]
    have htop : LinearMap.range (φ.domRestrict K) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      set c : ℂ := ψ (toAdd (χ g)) with hc
      have hcim : c.im ≠ 0 := stdAddChar_im_ne_zero hp ha
      have hσv : φ (ρ g v) = c * φ v := hφ g v
      set w := φ v
      set t := z / w
      set β : ℝ := t.im / c.im
      set α : ℝ := t.re - β * c.re
      have key : (α : ℂ) + β * c = t := by
        apply Complex.ext
        · simp [α, β]
        · simp [α, β]
          field_simp
      refine ⟨⟨α • v + β • ρ g v, K.add_mem (K.smul_mem _ hvK) (K.smul_mem _ (hK _ _ hvK))⟩,
        ?_⟩
      rw [LinearMap.domRestrict_apply, map_add, map_smul, map_smul, hσv, Complex.real_smul,
        Complex.real_smul]
      have hz : z = t * w := (div_mul_cancel₀ z hv).symm
      rw [hz]
      linear_combination w * key
    rw [htop, finrank_top, Complex.finrank_real_complex]

/-- **A real representation of an elementary abelian group without fixed vectors splits into
nontrivial characters.** For an invariant subspace `K`, there are `m` functionals `φ_j : V → ℂ`
transforming by nontrivial characters `χ_j`, real if `p = 2`, whose only common zero in `K` is
`0`, with `m · periodicityDegree p ≤ dim K`. -/
theorem exists_charFamily [FiniteDimensional ℝ V] [Fintype (G →* Multiplicative (ZMod p))]
    (hsep : ∀ g : G, g ≠ 1 → ∃ χ : G →* Multiplicative (ZMod p), χ g ≠ 1)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (K : Submodule ℝ V) (hK : ∀ g, ∀ v ∈ K, ρ g v ∈ K) :
    ∃ (m : ℕ) (χ : Fin m → (G →* Multiplicative (ZMod p))) (φ : Fin m → V →ₗ[ℝ] ℂ),
      (∀ j, χ j ≠ 1) ∧ (∀ j, IsCharFunctional ρ (χ j) (φ j)) ∧
      (p = 2 → ∀ j u, (φ j u).im = 0) ∧ (∀ v ∈ K, (∀ j, φ j v = 0) → v = 0) ∧
      m * periodicityDegree p ≤ finrank ℝ K := by
  induction hd : finrank ℝ K using Nat.strong_induction_on generalizing K with
  | _ d ih =>
  by_cases hK0 : ∀ v ∈ K, v = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun _ j => j.elim0, fun v hv _ => hK0 v hv, by simp⟩
  push Not at hK0
  obtain ⟨v, hvK, hv⟩ := hK0
  obtain ⟨χ₀, hχ₀, φ₀, hφ₀, hreal₀, hφ₀v⟩ := exists_isCharFunctional_ne_zero ρ hsep hfix hv
  set K' := (LinearMap.ker (φ₀.domRestrict K)).map K.subtype with hK'def
  have hmem : ∀ u, u ∈ K' ↔ u ∈ K ∧ φ₀ u = 0 := by
    intro u
    simp only [hK'def, Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hu, hφu⟩
      exact ⟨⟨u, hu⟩, hφu, rfl⟩
  have hK' : ∀ g, ∀ u ∈ K', ρ g u ∈ K' := by
    intro g u hu
    rw [hmem] at hu ⊢
    exact ⟨hK g u hu.1, by rw [hφ₀, hu.2, mul_zero]⟩
  have hdrop : finrank ℝ K' + periodicityDegree p ≤ finrank ℝ K :=
    finrank_map_ker_add_le_of_char ρ hK hχ₀ hφ₀ hvK hφ₀v
  have hpd : 0 < periodicityDegree p := by
    unfold periodicityDegree
    split_ifs <;> norm_num
  obtain ⟨m, χ, φ, hχ, hφ, hreal, hzero, hcount⟩ := ih (finrank ℝ K') (by omega) K' hK' rfl
  refine ⟨m + 1, Fin.cons χ₀ χ, Fin.cons φ₀ φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_succ.2 ⟨by simpa using hχ₀, fun j => by simpa using hχ j⟩
  · exact Fin.forall_fin_succ.2 ⟨by simpa using hφ₀, fun j => by simpa using hφ j⟩
  · intro h2
    exact Fin.forall_fin_succ.2 ⟨by simpa using hreal₀ h2, fun j => by simpa using hreal h2 j⟩
  · intro u hu hz
    exact hzero u ((hmem u).2 ⟨hu, by simpa using hz 0⟩) fun j => by simpa using hz j.succ
  · rw [add_mul, one_mul]
    omega

end TopComb.Volovikov

namespace TopComb

open Volovikov

/-- **Volovikov's lemma for linear representation spheres** (A. Yu. Volovikov; Lemma 3.3 of
arXiv:1702.05466, for `Y = S(V)` and a connectivity hypothesis on `X`): let `G` be a finite
commutative group of exponent `p`, `p` prime, acting linearly on a finite-dimensional real vector
space `V` without nonzero fixed vectors, and continuously on a `(dim V − 1)`-connected space `X`.
Then every `G`-equivariant map `X → V` has a zero; so there is no `G`-map `X → S(V)`. -/
theorem exists_eq_zero_of_representation {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : TopologicalSpace.IsNConnected (finrank ℝ V - 1) X)
    {Φ : X → V} (hΦ : Continuous Φ) (hΦe : ∀ (g : G) (x : X), Φ (g • x) = ρ g (Φ x)) :
    ∃ x, Φ x = 0 := by
  classical
  have := Fintype.ofFinite G
  have : Finite (G →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun χ : G →* Multiplicative (ZMod p) => (χ : G → _))
      DFunLike.coe_injective
  have := Fintype.ofFinite (G →* Multiplicative (ZMod p))
  obtain ⟨m, χ, φ, hχ, hφ, hreal, hzero, hcount⟩ :=
    exists_charFamily ρ (fun g hg => exists_hom_ne_one_of_comm hcomm hexp hg) hfix ⊤
      fun _ _ _ => Submodule.mem_top
  rw [finrank_top] at hcount
  obtain ⟨x, hx⟩ := exists_common_zero hcomm hexp χ hχ
    (hX.mono (by rw [Fintype.card_fin]; omega)) (fun j x => φ j (Φ x))
    (fun j => (φ j).continuous_of_finiteDimensional.comp hΦ)
    (fun j g x => by
      rw [ζ_pow_val]
      exact (congrArg (φ j) (hΦe g x)).trans (hφ j g (Φ x)))
    (fun h2 j x => hreal h2 j _)
  exact ⟨x, hzero _ Submodule.mem_top hx⟩

end TopComb

end
