module

public import TopComb.BurnsideRing.Congruences
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rational Burnside ring of a finite group

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (4.9), (4.10), (4.12), (4.13)(ii),
(iii), pp. 253–255, for a finite group `G`: `A(G)₀ = ℚ ⊗ A(G)`, the rational marks
`φ_H ⊗ ℚ`, and the isomorphism `φ ⊗ ℚ : A(G)₀ ≅ C(Φ(G), ℚ)`, here the ring of all functions on
the (finite, discrete) set of conjugacy classes of subgroups.

* `rationalGhost : ℚ ⊗[ℤ] A(G) →ₐ[ℚ] (OrbitType G → ℚ)`, `q ⊗ x ↦ q φ(x)`, and
  `bijective_rationalGhost` (4.13)(iii), by `|G| C(G) ⊂ φ A(G)` and a dimension count.
* `rationalPrime o`: the prime ideal `ker(φ_H ⊗ ℚ)` of `A(G)₀`, `(H) = o` (4.9), equal to the
  inverse image of `{f | f(o) = 0}` under `φ ⊗ ℚ` (4.12), and `bijective_rationalPrime`.
-/

@[expose] public section

open MulAction TensorProduct

namespace TopComb

namespace BurnsideRing

variable {G : Type*} [Group G] [Finite G]

/-- The marks with rational values, `x ↦ (o ↦ φ_o(x))`, as a homomorphism of `ℤ`-algebras. -/
noncomputable def ghostRat : BurnsideRing G →ₐ[ℤ] (OrbitType G → ℚ) :=
  (((Int.castRingHom ℚ).compLeft (OrbitType G)).comp ghostHom).toIntAlgHom

@[simp]
lemma ghostRat_apply (x : BurnsideRing G) (o : OrbitType G) :
    ghostRat x o = (ghostHom x o : ℚ) :=
  rfl

/-- tom Dieck IV (4.10): `φ ⊗ ℚ : A(G)₀ = ℚ ⊗ A(G) → C(Φ(G), ℚ)`. -/
noncomputable def rationalGhost : ℚ ⊗[ℤ] BurnsideRing G →ₐ[ℚ] (OrbitType G → ℚ) :=
  AlgHom.liftEquiv ℤ ℚ (BurnsideRing G) (OrbitType G → ℚ) ghostRat

@[simp]
lemma rationalGhost_tmul (q : ℚ) (x : BurnsideRing G) :
    rationalGhost (q ⊗ₜ x : ℚ ⊗[ℤ] BurnsideRing G) = q • ghostRat x := by
  simp [rationalGhost]

lemma rationalGhost_one_tmul (x : BurnsideRing G) (o : OrbitType G) :
    rationalGhost ((1 : ℚ) ⊗ₜ x : ℚ ⊗[ℤ] BurnsideRing G) o = (ghostHom x o : ℚ) := by
  simp

omit [Finite G] in
/-- Every rational function on a finite set has an integral multiple with integer values. -/
lemma exists_int_mul_eq [Fintype (OrbitType G)] (z : OrbitType G → ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ w : OrbitType G → ℤ, ∀ o, (N : ℚ) * z o = w o := by
  classical
  refine ⟨∏ o, (z o).den, Finset.prod_ne_zero_iff.mpr fun o _ => (z o).den_nz, fun o =>
    (z o).num * ∏ o' ∈ Finset.univ.erase o, ((z o').den : ℤ), fun o => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun o => (z o).den) (Finset.mem_univ o)]
  push_cast
  rw [mul_comm, ← mul_assoc, Rat.mul_den_eq_num]

theorem surjective_rationalGhost :
    Function.Surjective (rationalGhost : ℚ ⊗[ℤ] BurnsideRing G → _) := by
  have : Fintype (OrbitType G) := Fintype.ofFinite _
  intro z
  obtain ⟨N, hN, w, hw⟩ := exists_int_mul_eq z
  obtain ⟨a, ha⟩ := card_smul_mem_range_ghostHom (G := G) w
  refine ⟨((N : ℚ) * Nat.card G)⁻¹ ⊗ₜ a, ?_⟩
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  ext o
  rw [rationalGhost_tmul, Pi.smul_apply, ghostRat_apply, ha]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [← hw o]
  field_simp

/-- The `ℚ`-basis `1 ⊗ [G/H]` of `A(G)₀`. -/
noncomputable def rationalBasis : Module.Basis (OrbitType G) ℚ (ℚ ⊗[ℤ] BurnsideRing G) :=
  Algebra.TensorProduct.basis ℚ basis

instance : FiniteDimensional ℚ (ℚ ⊗[ℤ] BurnsideRing G) :=
  have : Fintype (OrbitType G) := Fintype.ofFinite _
  Module.Finite.of_basis rationalBasis

/-- **tom Dieck IV (4.13)(iii)** for finite `G`: `φ ⊗ ℚ : A(G)₀ → C(Φ(G), ℚ)` is bijective. -/
theorem bijective_rationalGhost :
    Function.Bijective (rationalGhost : ℚ ⊗[ℤ] BurnsideRing G → _) := by
  have : Fintype (OrbitType G) := Fintype.ofFinite _
  refine ⟨?_, surjective_rationalGhost⟩
  have hdim : Module.finrank ℚ (ℚ ⊗[ℤ] BurnsideRing G) = Module.finrank ℚ (OrbitType G → ℚ) := by
    rw [Module.finrank_eq_card_basis rationalBasis, Module.finrank_fintype_fun_eq_card]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := rationalGhost.toLinearMap)).mpr surjective_rationalGhost

/-- `φ ⊗ ℚ` as a ring isomorphism. -/
noncomputable def rationalGhostEquiv : ℚ ⊗[ℤ] BurnsideRing G ≃ₐ[ℚ] (OrbitType G → ℚ) :=
  AlgEquiv.ofBijective rationalGhost bijective_rationalGhost

/-- tom Dieck IV (4.9): the rational mark `φ_H ⊗ ℚ : A(G)₀ → ℚ`. -/
noncomputable def rationalMark (H : Subgroup G) : ℚ ⊗[ℤ] BurnsideRing G →ₐ[ℚ] ℚ :=
  (Pi.evalAlgHom ℚ (fun _ => ℚ) (OrbitType.mk H)).comp rationalGhost

@[simp]
lemma rationalMark_tmul (H : Subgroup G) (q : ℚ) (x : BurnsideRing G) :
    rationalMark H (q ⊗ₜ x : ℚ ⊗[ℤ] BurnsideRing G) = q * mark H x := by
  simp [rationalMark]

/-- The prime ideal `{f | f(o) = 0}` of `C(Φ(G), ℚ)` (tom Dieck IV (4.11) for the finite
discrete space `Φ(G)`). -/
def evalPrime (o : OrbitType G) : PrimeSpectrum (OrbitType G → ℚ) :=
  ⟨RingHom.ker (Pi.evalRingHom (fun _ => ℚ) o), RingHom.ker_isPrime _⟩

/-- tom Dieck IV (4.9): `ς(H) = q(H, 0) = ker(φ_H ⊗ ℚ) ∈ Spec A(G)₀`. -/
noncomputable def rationalPrime (o : OrbitType G) : PrimeSpectrum (ℚ ⊗[ℤ] BurnsideRing G) :=
  ⟨RingHom.ker (rationalMark o.out).toRingHom, RingHom.ker_isPrime _⟩

/-- tom Dieck IV (4.12): `Spec φ ∘ F = ς`. -/
theorem comap_rationalGhost_evalPrime (o : OrbitType G) :
    PrimeSpectrum.comap (rationalGhost : ℚ ⊗[ℤ] BurnsideRing G →ₐ[ℚ] _).toRingHom (evalPrime o) =
      rationalPrime o := by
  ext x
  simp [evalPrime, rationalPrime, rationalMark, PrimeSpectrum.comap]

/-- The primes `{f | f(o) = 0}` are all prime ideals of `C(Φ(G), ℚ)`, each once. -/
theorem bijective_evalPrime : Function.Bijective (evalPrime : OrbitType G → _) := by
  let e := PrimeSpectrum.sigmaToPiHomeo (fun _ : OrbitType G => ℚ)
  have he : ∀ o, e ⟨o, ⊥⟩ = evalPrime o := by
    intro o
    ext f
    simp [e, PrimeSpectrum.sigmaToPiHomeo_apply, evalPrime, PrimeSpectrum.sigmaToPi,
      PrimeSpectrum.comap]
  have hσ : Function.Bijective (fun o : OrbitType G =>
      (⟨o, ⊥⟩ : Σ _ : OrbitType G, PrimeSpectrum ℚ)) := by
    refine ⟨fun a b h => congrArg Sigma.fst h, fun ⟨o, q⟩ => ⟨o, ?_⟩⟩
    rw [Subsingleton.elim q ⊥]
  have := e.bijective.comp hσ
  convert this using 1
  ext o : 1
  exact (he o).symm

/-- **tom Dieck IV (4.9)** for finite `G`: `ς : Φ(G) → Spec A(G)₀` is bijective. -/
theorem bijective_rationalPrime : Function.Bijective (rationalPrime : OrbitType G → _) := by
  have h := ((PrimeSpectrum.homeomorphOfRingEquiv
    (rationalGhostEquiv (G := G)).toRingEquiv).symm.bijective).comp bijective_evalPrime
  convert h using 1
  ext o : 1
  rw [← comap_rationalGhost_evalPrime]
  rfl

/-- tom Dieck IV (4.13)(ii) for finite `G`: `Spec A(G)₀` is discrete (as is `Φ(G)`), so the
bijection `ς` is a homeomorphism. -/
instance : DiscreteTopology (PrimeSpectrum (ℚ ⊗[ℤ] BurnsideRing G)) :=
  have : IsArtinianRing (ℚ ⊗[ℤ] BurnsideRing G) := IsArtinianRing.of_finite ℚ _
  inferInstance

end BurnsideRing

end TopComb
