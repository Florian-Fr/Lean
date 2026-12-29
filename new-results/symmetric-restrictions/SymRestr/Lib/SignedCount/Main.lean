module

public import SymRestr.Lib.SignedCount.Perturbation
public import SymRestr.Lib.SignedCount.Model

/-!
# The signed number of zeros of a torus-equivariant map

Let the torus `Tᴶ` act on the product `S` of the unit spheres of `(ℂⁿ)ᴶ`, and let
`F : (ℂⁿ)ᴶ → ℂ^ι` be differentiable at the points of `S`, with `F_l (t z) = t^{w_l} F_l (z)` on `S`
for weights `w_l ∈ ℤᴶ`, where `|ι| = |J| (n - 1)`. If all zeros of `F` in `S` are nondegenerate,
there are finitely many zero orbits, and the sum of their signs is the coefficient of
`∏_j x_j^{n-1}` in `∏_l ∑_j w_{l j} x_j`.

* `SymRestr.sum_zeroSign_eq_coeff`: this statement, for a set of representatives of the orbits,
  which exists by `SymRestr.exists_isZeroTransversal`;
* `SymRestr.sum_zeroSign_eq_coeff_cast`: the same with coefficients in a commutative ring;
* `SymRestr.card_transversal_eq_coeff`: the number of zero orbits if all signs agree.

The proof is by the homotopy invariance of the Brouwer degree: two such maps with the same weights
are joined by a generic equivariant homotopy, and for one of them the zeros can be computed.
-/

@[expose] public section

noncomputable section

open Module Topology Filter Set

namespace SymRestr

variable {J ι : Type*} {n : ℕ} [Fintype J] [Fintype ι] {w : ι → J → ℤ}

/-- Two equivariant maps with the same weights and with nondegenerate zeros have the same signed
number of zero orbits. -/
theorem sum_zeroSign_eq_of_weights {F G : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = Fintype.card J * (n - 1))
    (hF : IsTorusEquivariant w F) (hdF : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z)
    (h0F : ∀ z ∈ unitSpheres J n, F z = 0 → IsNondegenerateZero F z)
    (hG : IsTorusEquivariant w G) (hdG : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ G z)
    (h0G : ∀ z ∈ unitSpheres J n, G z = 0 → IsNondegenerateZero G z)
    {R R' : Finset (J → EuclideanSpace ℂ (Fin n))} (hR : IsZeroTransversal F R)
    (hR' : IsZeroTransversal G R') :
    ∑ z ∈ R, zeroSign F z = ∑ z ∈ R', zeroSign G z := by
  obtain ⟨a, q, ha⟩ := exists_generic_homotopy hn hcard hF hdF hG hdG hR hR'
  let Λ : ((ι → ℂ) × (J → ℂ)) ≃ₗ[ℂ] (J → EuclideanSpace ℂ (Fin n)) :=
    .ofFinrankEq _ _ (finrank_source hn hcard).symm
  obtain ⟨r, r', hr, hz, h⟩ := brouwerDegree_augmented_eq_of_homotopy Λ
    ((continuousOn_genericHomotopy (w := w) (continuousOn_unitSpheres hdF)
      (continuousOn_unitSpheres hdG) q).mono (prod_mono_left (subset_univ _))) ha
  have h0 : genericHomotopy w F G q 0 = F := by
    funext z l
    simp [genericHomotopy]
  have h1 : genericHomotopy w F G q 1 = G := by
    funext z l
    simp [genericHomotopy]
  have ha0 := ha 0 (left_mem_Icc.2 zero_le_one)
  have ha1 := ha 1 (right_mem_Icc.2 zero_le_one)
  have hz0 := hz 0 (left_mem_Icc.2 zero_le_one)
  have hz1 := hz 1 (right_mem_Icc.2 zero_le_one)
  rw [h0] at h ha0 hz0
  rw [h1] at h ha1 hz1
  rw [← brouwerDegree_augmented Λ hF hdF h0F hR ha0 hr hz0, h,
    brouwerDegree_augmented Λ hG hdG h0G hR' ha1 hr hz1]

/-- **The signed number of zeros.** Let the torus `Tᴶ` act on the product `S` of the unit spheres of
`(ℂⁿ)ᴶ`, and let `F : (ℂⁿ)ᴶ → ℂ^ι` be a map that is differentiable at the points of `S` and
satisfies `F_l (t z) = t^{w_l} F_l (z)` for `z ∈ S`, where `|ι| = |J| (n - 1)`. Assume that all
zeros of `F` in `S` are nondegenerate, and let `R` contain exactly one point of every orbit of
zeros. Then the sum of the signs of the points of `R` is the coefficient of `∏_j x_j^{n-1}` in
`∏_l ∑_j w_{l j} x_j`. -/
theorem sum_zeroSign_eq_coeff {F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = Fintype.card J * (n - 1))
    (hF : IsTorusEquivariant w F) (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z)
    (h0 : ∀ z ∈ unitSpheres J n, F z = 0 → IsNondegenerateZero F z)
    {R : Finset (J → EuclideanSpace ℂ (Fin n))} (hR : IsZeroTransversal F R) {m : J →₀ ℕ}
    (hm : ∀ j, m j = n - 1) :
    ∑ z ∈ R, zeroSign F z =
      (∏ l, ∑ j, MvPolynomial.C (w l j) * MvPolynomial.X j : MvPolynomial J ℤ).coeff m := by
  obtain ⟨G, hG, hdG, h0G, R', hR', h⟩ := exists_model_transversal hn hcard w hm
  rw [← h]
  exact sum_zeroSign_eq_of_weights hn hcard hF hd h0 hG (fun z _ ↦ hdG z) h0G hR hR'

/-- The signed number of zeros with coefficients in a commutative ring. -/
theorem sum_zeroSign_eq_coeff_cast (K : Type*) [CommRing K]
    {F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = Fintype.card J * (n - 1))
    (hF : IsTorusEquivariant w F) (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z)
    (h0 : ∀ z ∈ unitSpheres J n, F z = 0 → IsNondegenerateZero F z)
    {R : Finset (J → EuclideanSpace ℂ (Fin n))} (hR : IsZeroTransversal F R) {m : J →₀ ℕ}
    (hm : ∀ j, m j = n - 1) :
    ((∑ z ∈ R, zeroSign F z : ℤ) : K) =
      (∏ l, ∑ j, (w l j : K) • MvPolynomial.X j : MvPolynomial J K).coeff m := by
  rw [sum_zeroSign_eq_coeff hn hcard hF hd h0 hR hm, ← eq_intCast (Int.castRingHom K),
    ← MvPolynomial.coeff_map]
  congr 1
  simp [MvPolynomial.smul_eq_C_mul]

/-- **The number of zeros.** If all zeros in `S` have the same sign `ε`, then `ε` times the number
of zero orbits is the coefficient of `∏_j x_j^{n-1}` in `∏_l ∑_j w_{l j} x_j`. -/
theorem card_transversal_eq_coeff {F : (J → EuclideanSpace ℂ (Fin n)) → ι → ℂ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = Fintype.card J * (n - 1))
    (hF : IsTorusEquivariant w F) (hd : ∀ z ∈ unitSpheres J n, DifferentiableAt ℝ F z)
    (h0 : ∀ z ∈ unitSpheres J n, F z = 0 → IsNondegenerateZero F z)
    {R : Finset (J → EuclideanSpace ℂ (Fin n))} (hR : IsZeroTransversal F R) {m : J →₀ ℕ}
    (hm : ∀ j, m j = n - 1) {ε : ℤ}
    (hε : ∀ z ∈ unitSpheres J n, F z = 0 → zeroSign F z = ε) :
    R.card * ε =
      (∏ l, ∑ j, MvPolynomial.C (w l j) * MvPolynomial.X j : MvPolynomial J ℤ).coeff m := by
  rw [← sum_zeroSign_eq_coeff hn hcard hF hd h0 hR hm, Finset.sum_congr rfl fun z hz ↦
    hε z (hR.mem_unitSpheres z hz) (hR.apply_eq_zero z hz), Finset.sum_const, nsmul_eq_mul]

end SymRestr
