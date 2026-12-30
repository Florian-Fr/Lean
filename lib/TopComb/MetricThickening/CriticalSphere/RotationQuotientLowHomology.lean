module

public import TopComb.GroupTheory.BinaryAlternating
public import TopComb.GroupTheory.CentralExtensionHomology
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientGroupHomology
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralCodimensionOne
public import TopComb.MetricThickening.CriticalSphere.TetrahedralQuotient

/-!
# Low-degree homology of the simplex rotation quotient modulo a prime

For `n ≥ 2` the inverse image of the rotation group of a regular `(n+1)`-simplex in `Spin(n+1)` is a
binary cover of the alternating group on the `n + 2` vertices (`isBinaryCover_spinSimplex`). Its
central extensions by groups of prime exponent `p ≠ 3` split, and so
`H₂(SO(n+1)/A_{n+2}; 𝔽_p) = 0` (`isZero_rotationQuotientSecondHomology_zmod`).

With the first integral homology this gives `H₁ = H₂ = 0` modulo two
(`isZero_rotationQuotientHomology_modTwo`). This is the last statement in Lemma 4.2 of S. Lim,
F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*,
arXiv:2612.10355. The proof there uses the Schur multipliers of the alternating groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti Equiv Equiv.Perm

namespace TopComb.CriticalSphere

open RegularFrame StarCycle

/-- The action of the binary simplex group on the vertices. -/
def spinSimplexPerm (n : ℕ) [NeZero (n + 1)] : SpinSimplexGroup n →* Perm (Vertices n) :=
  ((alternatingGroup (Vertices n)).subtype.comp
    (MonoidHom.ofInjective (alternatingRotation_injective n)).symm.toMonoidHom).comp
      (spinSimplexProjection n)

theorem spinSimplexPerm_eq_iff {n : ℕ} [NeZero (n + 1)] (g : SpinSimplexGroup n)
    (σ : alternatingGroup (Vertices n)) :
    spinSimplexPerm n g = σ ↔ spinProjection n g.val = alternatingRotation n σ := by
  let e := MonoidHom.ofInjective (alternatingRotation_injective n)
  have h : spinSimplexPerm n g = σ ↔ e.symm (spinSimplexProjection n g) = σ :=
    Subtype.ext_iff.symm
  exact h.trans ((MulEquiv.symm_apply_eq e).trans Subtype.ext_iff)

/-- The binary simplex group is a binary cover of the alternating group on the vertices. -/
theorem isBinaryCover_spinSimplex (n : ℕ) [NeZero (n + 1)] [Nontrivial (Fin (n + 1) → ℝ)]
    (hn : 2 ≤ n) :
    IsBinaryCover (spinSimplexPerm n) (spinSimplexNegOne n) where
  range_eq := by
    ext σ
    constructor
    · rintro ⟨g, rfl⟩
      exact Subtype.property _
    · intro hσ
      obtain ⟨g, hg⟩ := spinSimplexProjection_surjective n ⟨alternatingRotation n ⟨σ, hσ⟩, _, rfl⟩
      exact ⟨g, (spinSimplexPerm_eq_iff g ⟨σ, hσ⟩).2 (congrArg Subtype.val hg)⟩
  ker_eq g hg := by
    refine mem_ker_spinSimplexProjection g (Subtype.ext ?_)
    exact ((spinSimplexPerm_eq_iff g 1).1 hg).trans (map_one _)
  map_zeta := by
    -- `ζ` is the square of a lift of a product of two disjoint transpositions
    have hab : (0 : Vertices n) ≠ 1 := by simp
    obtain ⟨c, d, hca, hcb, hda, hdb, hcd⟩ :=
      exists_two_letters (by rw [Fintype.card_fin]; omega) (0 : Vertices n) 1
    obtain ⟨g, hg⟩ := spinSimplexProjection_surjective n ⟨alternatingRotation n
      (doubleSwap hab hcd), _, rfl⟩
    have hg := congrArg Subtype.val hg
    have h1 : (swap (0 : Vertices n) 1).Disjoint (swap c d) :=
      disjoint_swap_swap (by simp [hca.symm, hda.symm, hcb.symm, hdb.symm, hcd])
    rw [← spinSimplex_sq_of_projection_doubleSwap hab hcd hca.symm hda.symm hcb.symm hdb.symm g hg,
      map_pow, (spinSimplexPerm_eq_iff g (doubleSwap hab hcd)).2 hg]
    change (swap (0 : Vertices n) 1 * swap c d) ^ 2 = 1
    rw [h1.commute.mul_pow, pow_two, swap_mul_self, pow_two, swap_mul_self, one_mul]
  zeta_ne_one := spinSimplexNegOne_ne_one n
  zeta_sq := spinSimplexNegOne_sq n
  sq_eq hab hcd hac had hbc hbd g hg :=
    spinSimplex_sq_of_projection_doubleSwap hab hcd hac had hbc hbd g
      ((spinSimplexPerm_eq_iff g (doubleSwap hab hcd)).1 hg)

/-- The second homology of the binary simplex group modulo a prime number `p ≠ 3` vanishes. -/
theorem isZero_groupHomologyTwo_spinSimplex_zmod (n p : ℕ) [NeZero (n + 1)] [Fact p.Prime]
    (hn : 2 ≤ n) (hp : p ≠ 3) :
    IsZero (groupHomology (Rep.trivial (ZMod p) (SpinSimplexGroup n) (ZMod p)) 2) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin (n + 1) → ℝ) := inferInstance
  refine isZero_groupHomologyTwo_zmod_of_split_central_extensions p _ fun q hq hc hk =>
    (isBinaryCover_spinSimplex n hn).exists_section ?_ q hq hc
      ((Nat.coprime_primes Fact.out Nat.prime_three).2 hp) hk
  rw [Fintype.card_fin]
  omega

/-- The homology of the rotation quotient in degrees at most two is the homology of the binary
simplex group. -/
def rotationQuotientLowHomologyIso (R : Type) [CommRing R] (n j : ℕ) [NeZero (n + 1)] (hn : 2 ≤ n)
    (hj : j ≤ 2) : ((singularChains R).obj (TopCat.of (SimplexRotationQuotient n))).homology j ≅
      groupHomology (Rep.trivial R (SpinSimplexGroup n) R) j :=
  rotationQuotientLowHomologyIsoBinaryGroup R n j hn hj ≪≫
    (groupHomologyTrivialEquiv R ((SpinSimplexGroup n).mulEquivOpMop.trans
      (MulEquiv.inv' (SpinSimplexGroup n).op).symm) j).symm

/-- **The second homology of `SO(n+1)/A_{n+2}` modulo a prime number `p ≠ 3` vanishes** for
`n ≥ 2`. -/
theorem isZero_rotationQuotientSecondHomology_zmod (n p : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hp : p ≠ 3) :
    IsZero (((singularChains (ZMod p)).obj
      (TopCat.of (SimplexRotationQuotient n))).homology 2) := by
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  exact (isZero_groupHomologyTwo_spinSimplex_zmod n p hn hp).of_iso
    (rotationQuotientLowHomologyIso (ZMod p) n 2 hn le_rfl)

/-- The integral homology in degree zero has no torsion. -/
theorem eq_zero_of_nsmul_homology_zero (X : TopCat.{0}) {p : ℕ} (hp : p ≠ 0)
    (z : ((singularChains ℤ).obj X).homology 0) (hz : p • z = 0) : z = 0 := by
  have : Module.Free ℤ (((singularChains ℤ).obj X).homology 0) :=
    ModuleCat.free_singularHomology_zero _
  exact (smul_eq_zero_iff_right (R := ℤ) (Nat.cast_ne_zero.2 hp)).1
    ((Nat.cast_smul_eq_nsmul ℤ p z).trans hz)

/-- The first homology of `SO(n+1)/A_{n+2}` modulo two vanishes for `n ≥ 2`. -/
theorem isZero_rotationQuotientFirstHomology_modTwo (n : ℕ) (hn : 2 ≤ n) :
    IsZero (((singularChains (ZMod 2)).obj
      (TopCat.of (SimplexRotationQuotient n))).homology 1) := by
  refine isZero_homology_zmod_of_coprime_torsion 2 (n := 0)
    (fun z => eq_zero_of_nsmul_homology_zero _ two_ne_zero z) fun z => ?_
  rcases hn.eq_or_lt with rfl | hn
  · refine ⟨3, by decide, ?_⟩
    let e := tetrahedralRotationQuotientFirstHomologyAddEquiv
    apply e.injective
    rw [map_nsmul, map_zero]
    generalize e z = w
    revert w
    decide
  · exact ⟨1, by decide,
      (ModuleCat.isZero_iff_subsingleton.1 (isZero_rotationQuotientFirstHomology n hn)).elim _ _⟩

end TopComb.CriticalSphere
