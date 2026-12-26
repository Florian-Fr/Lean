module

public import TopComb.Algebra.HomogeneousComponentMul
public import TopComb.GTheorem.Generic
public import TopComb.GTheorem.MSequence
public import TopComb.Polytope.BoundarySphere

/-!
# The necessity part of the g-theorem

For a complex `K` with facets of `n` vertices, the `g`-numbers are `g_0 = 1` and
`g_i = h_i - h_{i-1}` for `1 ≤ i ≤ n / 2`.

* `TopComb.GTheorem.gNumber`: the numbers `g_i`.
* `TopComb.GTheorem.exists_isMSequence_of_isGorensteinStar`: **the necessity part of the
  g-theorem.** The `g`-numbers of a complex that is Gorenstein* over a field of characteristic two
  (a homology sphere) are an M-sequence.
* `TopComb.GTheorem.exists_isMSequence_of_homeomorph_sphere`: **the g-numbers of all simplicial
  spheres** are an M-sequence, that is, there is an order ideal of monomials with `g_i` elements of
  degree `i` for `i ≤ n / 2`.
* `TopComb.GTheorem.exists_isMSequence_boundaryComplex`: the case of simplicial polytopes.
* `TopComb.GTheorem.hNumber_le_succ_of_homeomorph_sphere`,
  `TopComb.GTheorem.hNumber_le_succ_boundaryComplex`: **the generalized lower bound inequalities**
  `h_i ≤ h_{i+1}` for `i + 1 ≤ n / 2`. With the Dehn–Sommerville equations the `h`-vector is
  symmetric and unimodal.

The inequalities were conjectured by P. McMullen, *The numbers of faces of simplicial polytopes*,
Israel J. Math. 9 (1971), 559–570. For polytopes they are due to R. P. Stanley, *The number of faces
of a simplicial convex polytope*, Adv. Math. 35 (1980), 236–238. For spheres they are due to K.
Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454. A second proof
is that of S. Papadakis, V. Petrotou, *The characteristic 2 anisotropicity of simplicial spheres*,
arXiv:2012.09815, whose approach is used here.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing Module TopComb.Polytope

namespace TopComb.GTheorem

universe u v

/-- The `g`-numbers `g_0 = h_0` and `g_i = h_i - h_{i-1}` for `i ≥ 1` of a complex whose facets have
`n` vertices. -/
noncomputable def gNumber {ι : Type*} (K : PreAbstractSimplicialComplex ι) (n : ℕ) : ℕ → ℤ
  | 0 => K.hNumber n 0
  | i + 1 => K.hNumber n (i + 1) - K.hNumber n i

/-! ### Homogeneous components -/

section Component

variable {ι K : Type*} [Field K]

variable [Fintype ι] {n : ℕ} {L : PreAbstractSimplicialComplex ι} {Θ : Matrix (Fin n) ι K}

/-- The kernel of the reduction is homogeneous. -/
theorem reduction_homogeneousComponent {p : MvPolynomial ι K} (h : reduction L Θ p = 0) (i : ℕ) :
    reduction L Θ (homogeneousComponent i p) = 0 := by
  classical
  obtain ⟨r, q, hr, rfl⟩ := reduction_eq_zero_iff.mp h
  have hθ : ∀ j x, reduction L Θ (x * Θ.toMvPolynomial j) = 0 := fun j x =>
    reduction_eq_zero_iff.mpr ⟨0, Pi.single j x, by simp, by
      rw [zero_add, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
        fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]⟩
  have h1 : reduction L Θ (homogeneousComponent i r) = 0 := by
    refine reduction_eq_zero_iff.mpr ⟨homogeneousComponent i r, 0, fun m hm => hr m ?_, by simp⟩
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    exact MvPolynomial.mem_support_iff.mpr fun h => hm (by rw [h, ite_self])
  rw [map_add, map_add, h1, zero_add, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : (Θ.toMvPolynomial j).IsHomogeneous 1 := Matrix.toMvPolynomial_isHomogeneous Θ j
  cases i with
  | zero => rw [mul_comm, homogeneousComponent_zero_mul hj, map_zero]
  | succ i => rw [mul_comm, homogeneousComponent_succ_mul hj, mul_comm, hθ]

variable (L Θ) in
/-- The ideal of the polynomials whose class in the reduction is a multiple of the class of `l`. -/
noncomputable def lefschetzIdeal (l : MvPolynomial ι K) : Ideal (MvPolynomial ι K) :=
  (Ideal.span {reduction L Θ l}).comap (reduction L Θ)

theorem mem_lefschetzIdeal_iff {l p : MvPolynomial ι K} :
    p ∈ lefschetzIdeal L Θ l ↔ ∃ q, reduction L Θ p = reduction L Θ (q * l) := by
  have hsurj : Function.Surjective (reduction L Θ) :=
    (paramQuotientMk_surjective L Θ).comp (stanleyReisnerMk_surjective K L.faceIdeal)
  rw [lefschetzIdeal, Ideal.mem_comap, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := hsurj x
    exact ⟨q, by rw [map_mul, hx]⟩
  · rintro ⟨q, hq⟩
    exact ⟨reduction L Θ q, by rw [hq, map_mul]⟩

/-- For linear maps `a`, `b` with `ker a ≤ ker b`, the rank of `a` is the rank of `b` plus the
dimension of the image of `ker b` under `a`. -/
theorem finrank_range_add_finrank_map_ker {V W W' : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (a : V →ₗ[K] W) (b : V →ₗ[K] W') (h : LinearMap.ker a ≤ LinearMap.ker b) :
    finrank K (LinearMap.range b) + finrank K ((LinearMap.ker b).map a) =
      finrank K (LinearMap.range a) := by
  have h1 := a.finrank_range_add_finrank_ker
  have h2 := b.finrank_range_add_finrank_ker
  have h3 := (a.domRestrict (LinearMap.ker b)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h3
  omega

variable {l : MvPolynomial ι K} (hl : l.IsHomogeneous 1)
include hl

/-- **The quotient by a linear form that is injective in degree `i`.** -/
theorem finrank_lefschetzIdeal_succ {i : ℕ}
    (hinj : ∀ u ∈ gradedPiece L Θ i, u ≠ 0 → reduction L Θ l * u ≠ 0) :
    finrank K ((homogeneousSubmodule ι K (i + 1)).map
        ((lefschetzIdeal L Θ l).restrictScalars K).mkQ) + finrank K (gradedPiece L Θ i) =
      finrank K (gradedPiece L Θ (i + 1)) := by
  have : FiniteDimensional K (homogeneousSubmodule ι K (i + 1)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  set P := homogeneousSubmodule ι K (i + 1) with hP
  set a := (reduction L Θ).toLinearMap.domRestrict P with ha
  set b := ((lefschetzIdeal L Θ l).restrictScalars K).mkQ.domRestrict P with hb
  have hbmem : ∀ p : P, p ∈ LinearMap.ker b ↔ (p : MvPolynomial ι K) ∈ lefschetzIdeal L Θ l :=
    fun p => LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)
  have hker : LinearMap.ker a ≤ LinearMap.ker b := fun p hp => by
    refine (hbmem p).mpr (mem_lefschetzIdeal_iff.mpr ⟨0, ?_⟩)
    rw [zero_mul, map_zero]
    exact hp
  have h1 := finrank_range_add_finrank_map_ker a b hker
  have h2 : (LinearMap.ker b).map a =
      (gradedPiece L Θ i).map (LinearMap.mulLeft K (reduction L Θ l)) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq⟩ := mem_lefschetzIdeal_iff.mp ((hbmem p).mp hp)
      have h3 := reduction_homogeneousComponent (L := L) (Θ := Θ)
        (p := (p : MvPolynomial ι K) - q * l)
        (by rw [map_sub, hq, sub_self]) (i + 1)
      rw [map_sub, mul_comm q, homogeneousComponent_succ_mul hl, homogeneousComponent_of_mem p.2,
        ite_eq_left rfl, map_sub, sub_eq_zero, map_mul] at h3
      exact ⟨_, ⟨_, homogeneousComponent_isHomogeneous i q, rfl⟩, h3.symm⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have h3 : q * l ∈ P := IsHomogeneous.mul hq hl
      refine ⟨⟨q * l, h3⟩, (hbmem _).mpr (mem_lefschetzIdeal_iff.mpr ⟨q, rfl⟩), ?_⟩
      exact (map_mul (reduction L Θ) q l).trans (mul_comm _ _)
  have h4 : finrank K ((gradedPiece L Θ i).map (LinearMap.mulLeft K (reduction L Θ l))) =
      finrank K (gradedPiece L Θ i) := by
    rw [← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).mpr fun u hu => ?_)
    by_contra h0
    exact hinj u u.2 (fun h => h0 (Subtype.ext h)) hu
  rw [h2, h4, hb, LinearMap.range_domRestrict, ha, LinearMap.range_domRestrict] at h1
  exact h1

theorem finrank_lefschetzIdeal_zero :
    finrank K ((homogeneousSubmodule ι K 0).map
        ((lefschetzIdeal L Θ l).restrictScalars K).mkQ) = finrank K (gradedPiece L Θ 0) := by
  have : FiniteDimensional K (homogeneousSubmodule ι K 0) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  set a := (reduction L Θ).toLinearMap.domRestrict (homogeneousSubmodule ι K 0) with ha
  set b := ((lefschetzIdeal L Θ l).restrictScalars K).mkQ.domRestrict
    (homogeneousSubmodule ι K 0) with hb
  have hker : LinearMap.ker a = LinearMap.ker b := by
    ext p
    rw [LinearMap.mem_ker]
    refine Iff.trans ?_ (LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)).symm
    change reduction L Θ p = 0 ↔ (p : MvPolynomial ι K) ∈ lefschetzIdeal L Θ l
    rw [mem_lefschetzIdeal_iff]
    constructor
    · exact fun h => ⟨0, by rw [h, zero_mul, map_zero]⟩
    · rintro ⟨q, hq⟩
      have h3 := reduction_homogeneousComponent (L := L) (Θ := Θ)
        (p := (p : MvPolynomial ι K) - q * l)
        (by rw [map_sub, hq, sub_self]) 0
      rwa [map_sub, mul_comm q, homogeneousComponent_zero_mul hl, homogeneousComponent_of_mem p.2,
        ite_eq_left rfl, sub_zero] at h3
  have h1 := finrank_range_add_finrank_map_ker a b hker.le
  have h2 : (LinearMap.ker a).map a = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  rw [← hker, h2, finrank_bot, add_zero, hb, LinearMap.range_domRestrict, ha,
    LinearMap.range_domRestrict] at h1
  exact h1

end Component

/-! ### The theorem for Gorenstein* complexes -/

section GorensteinStar

variable {k : Type u} [Field k] [CharP k 2] {ι : Type v} [DecidableEq ι]
  {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The necessity part of the g-theorem for homology spheres modulo two.** Let `L` be a complex of
dimension `d` on a finite set of vertices that is Gorenstein* over a field of characteristic two.
Then the numbers `g_0 = 1`, `g_i = h_i - h_{i-1}` for `1 ≤ i ≤ (d + 1) / 2`, and `0` for
`i > (d + 1) / 2` are an M-sequence: there is an order ideal of monomials with `g_i` elements of
degree `i`. -/
theorem exists_isMSequence_of_isGorensteinStar [Finite ι] (hL : IsGorensteinStar k L d) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧
      ∀ i, (g i : ℤ) = if 2 * i ≤ d + 1 then gNumber L (d + 1) i else 0 := by
  have := Fintype.ofFinite ι
  set K := GenericField k ι (d + 1)
  set Θ := genericMatrix k ι (d + 1) with hΘ
  set l := genericForm (genericRow k ι (d + 1)) with hl'
  have hl : l.IsHomogeneous 1 := isHomogeneous_genericForm
  set I := lefschetzIdeal L Θ l with hI
  have h0 := finrank_lefschetzIdeal_zero (L := L) (Θ := Θ) hl
  have hh := finrank_gradedPiece_genericMatrix hL
  have hItop : I ≠ ⊤ := by
    intro htop
    have h1 := hh 0
    rw [hNumber_zero] at h1
    have h2 : finrank K (gradedPiece L Θ 0) = 1 := by exact_mod_cast h1
    rw [← hI, htop] at h0
    have h3 : ((homogeneousSubmodule ι K 0).map
        (((⊤ : Ideal (MvPolynomial ι K)).restrictScalars K).mkQ)) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr ?_
      rintro _ ⟨p, -, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr Submodule.mem_top
    rw [h3, finrank_bot, h2] at h0
    exact zero_ne_one h0
  refine ⟨_, (isMSequence_finrank hItop).truncate ((d + 1) / 2), fun i => ?_⟩
  have hiff : i ≤ (d + 1) / 2 ↔ 2 * i ≤ d + 1 := by omega
  simp only [hiff]
  split_ifs with hi
  swap
  · exact Nat.cast_zero
  cases i with
  | zero =>
    rw [h0, hh 0]
    rfl
  | succ i =>
    have h1 := finrank_lefschetzIdeal_succ (L := L) (Θ := Θ) hl (i := i) fun u hu hne =>
      genericForm_mul_ne_zero_of_isGorensteinStar hL (by omega) hu hne
    have h2 := hh i
    have h3 := hh (i + 1)
    rw [gNumber, ← h2, ← h3, ← h1]
    push_cast
    ring

/-- **The generalized lower bound inequalities for homology spheres modulo two**: `h_i ≤ h_{i+1}`
for `i + 1 ≤ (d + 1) / 2`. -/
theorem hNumber_le_succ_of_isGorensteinStar [Finite ι] (hL : IsGorensteinStar k L d) {i : ℕ}
    (hi : 2 * (i + 1) ≤ d + 1) : L.hNumber (d + 1) i ≤ L.hNumber (d + 1) (i + 1) := by
  obtain ⟨g, -, hg⟩ := exists_isMSequence_of_isGorensteinStar hL
  have h := hg (i + 1)
  rw [ite_eq_left hi, gNumber] at h
  have := Int.natCast_nonneg (g (i + 1))
  omega

end GorensteinStar

/-! ### Spheres and polytopes -/

section Sphere

variable {ι : Type v} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- A finite complex is the image of a complex on a finite set of vertices under an injective map.
-/
theorem exists_map_eq_of_finite (hK : K.faces.Finite) : ∃ (κ : Type v) (_ : Finite κ) (f : κ ↪ ι)
    (L : PreAbstractSimplicialComplex κ), L.map f = K := by
  have : Finite {a : ι // ({a} : Finset ι) ∈ K} :=
    (hK.preimage Finset.singleton_injective.injOn).to_subtype
  exact ⟨_, this, Function.Embedding.subtype _, _, PreCx.toCx_map K⟩

/-- **The necessity part of the g-theorem for simplicial spheres** (K. Adiprasito, 2018; second
proof by S. Papadakis and V. Petrotou, 2020). Let `K` be a finite simplicial complex whose
polyhedron is homeomorphic to the sphere `S^d`. Then the numbers `g_0 = 1`, `g_i = h_i - h_{i-1}`
for `1 ≤ i ≤ (d + 1) / 2`, and `0` for `i > (d + 1) / 2` are an M-sequence: there is an order ideal
of monomials with `g_i` elements of degree `i` for every `i`. -/
theorem exists_isMSequence_of_homeomorph_sphere (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧
      ∀ i, (g i : ℤ) = if 2 * i ≤ d + 1 then gNumber K (d + 1) i else 0 := by
  classical
  obtain ⟨κ, _, f, L, rfl⟩ := exists_map_eq_of_finite hK
  obtain ⟨g, h1, h2⟩ := exists_isMSequence_of_isGorensteinStar
    (LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := ZMod 2)
      ((Nerve.relabelHomeomorph L f).trans e))
  refine ⟨g, h1, fun i => (h2 i).trans ?_⟩
  cases i <;> simp only [gNumber, FaceNumbers.hNumber_map]

/-- **The generalized lower bound inequalities for simplicial spheres** (K. Adiprasito, 2018; second
proof by S. Papadakis and V. Petrotou, 2020): `h_i ≤ h_{i+1}` for
`i + 1 ≤ (d + 1) / 2`, if `K` is a triangulation of the sphere `S^d`. -/
theorem hNumber_le_succ_of_homeomorph_sphere (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {i : ℕ}
    (hi : 2 * (i + 1) ≤ d + 1) : K.hNumber (d + 1) i ≤ K.hNumber (d + 1) (i + 1) := by
  obtain ⟨g, -, hg⟩ := exists_isMSequence_of_homeomorph_sphere hK e
  have h := hg (i + 1)
  rw [ite_eq_left hi, gNumber] at h
  have := Int.natCast_nonneg (g (i + 1))
  omega

end Sphere

section Polytope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}

/-- **The necessity part of the g-theorem for simplicial polytopes** (R. P. Stanley, 1980). For a
simplicial polytope of dimension `d ≥ 1` the numbers `g_0 = 1`, `g_i = h_i - h_{i-1}` for
`1 ≤ i ≤ d / 2`, and `0` for `i > d / 2` are an M-sequence. -/
theorem exists_isMSequence_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd1 : 1 ≤ d) (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧
      ∀ i, (g i : ℤ) = if 2 * i ≤ d then gNumber (boundaryComplex P) d i else 0 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e⟩ := FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
    (isCombinatorialSphere_boundaryComplex hP hsimp hd1 hd)
  exact exists_isMSequence_of_homeomorph_sphere (finite_boundaryComplex hP) e

/-- **The generalized lower bound inequalities for simplicial polytopes**: `h_i ≤ h_{i+1}` for
`i + 1 ≤ d / 2`, for a simplicial polytope of dimension `d`. -/
theorem hNumber_le_succ_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) {i : ℕ} (hi : 2 * (i + 1) ≤ d) :
    (boundaryComplex P).hNumber d i ≤ (boundaryComplex P).hNumber d (i + 1) := by
  obtain ⟨g, -, hg⟩ := exists_isMSequence_boundaryComplex hP hsimp (by omega) hd
  have h := hg (i + 1)
  rw [ite_eq_left hi, gNumber] at h
  have := Int.natCast_nonneg (g (i + 1))
  omega

end Polytope

end TopComb.GTheorem
