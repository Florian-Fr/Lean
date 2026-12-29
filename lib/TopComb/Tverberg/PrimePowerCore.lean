module

public import TopComb.Tverberg.RepresentationCore
public import TopComb.Index.RepresentationZeroBorel
public import TopComb.Tverberg.NumberBasic
public import TopComb.Index.FadellHusseini.Spheres
public import TopComb.LensSpace.WeightSphere

@[expose] public section

/-!
# Prime-power deletion cores

Theorem 3 of arXiv:2605.21305v2 for every prime power.
-/

noncomputable section
open Set Finset Module
namespace TopComb
open Volovikov

/-- Every nontrivial elementary abelian 2-group admits a fixed-vector-free
isometric real representation in every dimension. -/
theorem exists_sign_representation_dim {G : Type} [Group G] [Nontrivial G] {m : ℕ}
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ 2 = 1) :
    ∃ τ : Representation ℝ G (Fin m → ℝ), (∀ u, (∀ g, τ g u = u) → u = 0) ∧
      ∀ g u, ‖τ g u‖ = ‖u‖ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨χ, hχ⟩ := exists_hom_ne_one_of_comm hcomm hexp hg
  let s : G →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp
    ((Units.coeHom ℤ).comp (FadellHusseini.toUnits.comp χ))
  have hs (g : G) : s g = 1 ∨ s g = -1 := by
    rcases Int.units_eq_one_or (FadellHusseini.toUnits (χ g)) with h | h
    · left; simp [s, h]
    · right; simp [s, h]
  have hsneg : s g = -1 := by
    rcases Int.units_eq_one_or (FadellHusseini.toUnits (χ g)) with h | h
    · have he := FadellHusseini.bijective_toUnits.1 (h.trans (map_one _).symm)
      exact (hχ he).elim
    · simp [s, h]
  let τ : Representation ℝ G (Fin m → ℝ) :=
    (algebraMap ℝ (Module.End ℝ (Fin m → ℝ))).toMonoidHom.comp s
  have hτ (g : G) (x : Fin m → ℝ) : τ g x = s g • x := rfl
  refine ⟨τ, fun u hu => ?_, fun h u => ?_⟩
  · have he := hu g
    rw [hτ, hsneg, neg_one_smul] at he
    funext i
    have hi := congrFun he i
    change -(u i) = u i at hi
    change u i = 0
    linarith
  · rw [hτ]
    rcases hs h with h | h <;> simp [h]

/-- For every nonnegative integer `m`, a nonzero character of an elementary
abelian `p`-group gives an isometric representation of real dimension
`2(m+1)` without nonzero fixed vectors. -/
theorem exists_complex_representation_dim {G : Type} [Group G] [Nontrivial G] {p m : ℕ}
    [Fact p.Prime] (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1) :
    ∃ τ : Representation ℝ G (EuclideanSpace ℂ (Fin (m + 1))),
      (∀ u, (∀ g, τ g u = u) → u = 0) ∧ ∀ g u, ‖τ g u‖ = ‖u‖ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨χ, hχ⟩ := exists_hom_ne_one_of_comm hcomm hexp hg
  let ℓ : Fin (m + 1) → ZMod p := fun _ => 1
  let τ : Representation ℝ G (EuclideanSpace ℂ (Fin (m + 1))) := (WeightSphere.rep ℓ).comp χ
  refine ⟨τ, fun u hu => ?_, fun g u => WeightSphere.norm_rep (ℓ := ℓ) (χ g) u⟩
  have hcircle : ZMod.toCircle (χ g).toAdd ≠ 1 := by
    intro he
    have := ZMod.injective_toCircle (he.trans (AddChar.map_zero_eq_one _).symm)
    exact hχ this
  have hc : (ZMod.toCircle (χ g).toAdd : ℂ) ≠ 1 := fun h => hcircle (Subtype.ext h)
  ext i
  have h := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1)) => x i) (hu g)
  change WeightSphere.rep ℓ (χ g) u i = u i at h
  rw [WeightSphere.rep_apply, show ℓ i = 1 by rfl, one_mul] at h
  have he : ((ZMod.toCircle (χ g).toAdd : ℂ) - 1) * u i = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hc)

/-- All powers of two satisfy the deletion-core bound of Theorem 3. -/
theorem exists_tverberg_core_two_pow {m n d k t : ℕ} (hm : 0 < m)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (hdim : CoveringDimLE (topologicalTverbergPoints (2 ^ m) f) k)
    (hn : (2 ^ m - 1) * (d + 1) + t * (k + 1) ≤ n) :
    ∃ y, ∀ A : Finset (Fin (n + 1)), A.card ≤ t →
      IsTverbergCoreWitness (r := 2 ^ m) f y A := by
  classical
  let G := Fin m → Multiplicative (ZMod 2)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial G := inferInstanceAs (Nontrivial (Fin m → Multiplicative (ZMod 2)))
  have hcard : Fintype.card G = 2 ^ m := by simp [G, Fintype.card_pi]
  have hexp (g : G) : g ^ 2 = 1 := by
    funext i
    exact (show ∀ g : Multiplicative (ZMod 2), g ^ 2 = 1 by decide) (g i)
  obtain ⟨τ, hτ, hτn⟩ := exists_sign_representation_dim (m := t * (k + 1)) mul_comm hexp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := exists_tverberg_core_of_aux_rep (p := 2) (k := k) (t := t) mul_comm hexp τ hτ hτn
    (by simp) hf (show CoveringDimLE (topologicalTverbergPoints (Fintype.card G) f) k by rwa [hcard])
    (by simpa [hcard] using hn)
  rwa [hcard] at h

/-- The deletion-core bound of Theorem 3 for prime powers when
the excess dimension `t(k+1)` is positive and even. -/
theorem exists_tverberg_core_prime_pow_even {p m n d k t : ℕ} (hp : p.Prime)
    (hm : 0 < m) (ht : 0 < t) (hEven : Even (t * (k + 1)))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (hdim : CoveringDimLE (topologicalTverbergPoints (p ^ m) f) k)
    (hn : (p ^ m - 1) * (d + 1) + t * (k + 1) ≤ n) :
    ∃ y, ∀ A : Finset (Fin (n + 1)), A.card ≤ t →
      IsTverbergCoreWitness (r := p ^ m) f y A := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let G := Fin m → Multiplicative (ZMod p)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial G := inferInstanceAs (Nontrivial (Fin m → Multiplicative (ZMod p)))
  have hcard : Fintype.card G = p ^ m := by simp [G, Fintype.card_pi]
  have hexp (g : G) : g ^ p = 1 := by
    funext i
    change p • (g i).toAdd = 0
    simp [nsmul_eq_mul]
  obtain ⟨j, hj⟩ := hEven
  have hpos : 0 < t * (k + 1) := Nat.mul_pos ht (by omega)
  obtain ⟨q, hq⟩ : ∃ q, t * (k + 1) = 2 * (q + 1) := ⟨j - 1, by omega⟩
  obtain ⟨τ, hτ, hτn⟩ := exists_complex_representation_dim (G := G) (p := p) (m := q) mul_comm hexp
  have h := exists_tverberg_core_of_aux_rep (p := p) (k := k) (t := t) mul_comm hexp τ hτ hτn
    (by rw [finrank_real_euclideanSpace_complex, hq]) hf
    (show CoveringDimLE (topologicalTverbergPoints (Fintype.card G) f) k by rwa [hcard])
    (by simpa [hcard] using hn)
  rwa [hcard] at h

/-- The case of no deletions is the topological Tverberg theorem, for every
prime power and without a covering-dimension hypothesis. -/
theorem exists_tverberg_core_zero_deletions {r n d : ℕ} (hr : IsPrimePow r)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (hn : (r - 1) * (d + 1) ≤ n) :
    ∃ y, ∀ A : Finset (Fin (n + 1)), A.card ≤ 0 →
      IsTverbergCoreWitness (r := r) f y A := by
  classical
  obtain ⟨σ, -, hdisj, y, hy⟩ := tverbergAt_of_isPrimePow hr hn f hf
  choose a ha hfa using hy
  refine ⟨y, fun A hA => ⟨a, fun i => ⟨(ha i).1, hfa i⟩,
    fun i j hij => (hdisj i j hij).mono (ha i).2 (ha j).2, ?_⟩⟩
  have he : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
  simp [he]

/-- **Theorem 3 of Soberón, arXiv:2605.21305v2.** If the set of
`p^m`-fold Tverberg points has covering dimension at most `k`,
then there is a single point that admits a Tverberg witness after
any deletion of at most `t` vertices, at the stated dimension threshold. -/
theorem exists_tverberg_core_prime_pow {p m n d k t : ℕ} (hp : p.Prime)
    (hm : 0 < m)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n))
    (hdim : CoveringDimLE (topologicalTverbergPoints (p ^ m) f) k)
    (hn : (p ^ m - 1) * (d + 1) + t * (k + 1) ≤ n) :
    ∃ y, ∀ A : Finset (Fin (n + 1)), A.card ≤ t →
      IsTverbergCoreWitness (r := p ^ m) f y A := by
  classical
  by_cases ht : t = 0
  · subst t
    exact exists_tverberg_core_zero_deletions (hp.isPrimePow.pow hm.ne') hf (by simpa using hn)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let G := Fin m → Multiplicative (ZMod p)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial G := inferInstanceAs (Nontrivial (Fin m → Multiplicative (ZMod p)))
  have hcard : Fintype.card G = p ^ m := by simp [G, Fintype.card_pi]
  have hexp (g : G) : g ^ p = 1 := by
    funext i
    change p • (g i).toAdd = 0
    simp [nsmul_eq_mul]
  have h := exists_tverberg_core_of_genus_obstruction (G := G) (k := k) (t := t) ?_ hf
    (show CoveringDimLE (topologicalTverbergPoints (Fintype.card G) f) k by rwa [hcard])
    (by simpa [hcard] using hn)
  · rwa [hcard] at h
  · intro X V _ _ _ _ _ _ _ ρ hρ hX hn' φ hφ hφe
    exact not_genusLE_representationZeros_borel (p := p) mul_comm hexp ρ hρ hX hn'
      (Nat.mul_pos (Nat.pos_of_ne_zero ht) (by omega)) hφ hφe

end TopComb
