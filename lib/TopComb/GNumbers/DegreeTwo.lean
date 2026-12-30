module

public import TopComb.GNumbers.Stars
public import TopComb.TriangulatedSurfaces.Basic
public import TopComb.FaceRing.MonomialBasis
public import TopComb.Rigidity.Pseudomanifold
public import TopComb.Rigidity.LowerBound
public import TopComb.Rigidity.Generic
public import TopComb.Rigidity.Dimension
public import TopComb.GNumbers.IndependenceNumber

/-!
# Affine stresses of degree two

The quotient by the monomials of the nonfaces and by `N` linear forms with the columns `a_v` is, in
degree two, the cokernel of the matrix `quadricMatrix L A` that expresses the products of a vertex
and a linear form by the monomials `x_v ^ 2` and `x_u x_v` of the vertices and edges.

* `TopComb.GNumbers.finrank_quotientPiece_two_add_rank`: the dimension of the quotient in degree two
  and the rank of the matrix have the sum `f_0 + f_1`.
* `TopComb.GNumbers.rank_quadricMatrix_add_choose_le`: the rank is at most `N f_0 - C(N, 2)` if the
  columns span the space.
* `TopComb.GNumbers.mul_le_rank_quadricMatrix_add_choose`: the rank is at least `N f_0 - C(N, 2)` if
  the columns are `(1, p_v)` for an infinitesimally rigid framework `p`.
* `TopComb.GNumbers.finrank_stressPiece_two_add`: for a finite normal pseudomanifold of dimension
  `d ≥ 2` and an infinite field of any characteristic the dimension of the space of affine
  `2`-stresses is `f_1 - (d + 1) f_0 + C(d + 2, 2)`.
* `TopComb.GNumbers.finrank_stressPiece_two`: this dimension is `g_2`.

## References

* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module Matrix

namespace TopComb.GNumbers

universe u v

section Quadrics

variable {ι : Type*} {R : Type*} [CommRing R] {N : ℕ}

/-- The monomials of degree two whose support is a vertex or an edge of `L`. -/
abbrev FaceQuadric (L : PreAbstractSimplicialComplex ι) : Type _ :=
  {m : FaceExponent L // m.1.degree = 2}

variable {L : PreAbstractSimplicialComplex ι}

instance finite_faceQuadric [Finite ι] : Finite (FaceQuadric L) := by
  have : Finite {m : ι →₀ ℕ | m.degree = 2} := Finsupp.finite_of_degree_eq 2
  refine Finite.of_injective (β := {m : ι →₀ ℕ | m.degree = 2}) (fun m => ⟨m.1.1, m.2⟩)
    fun m m' h => ?_
  have h1 : m.1.1 = m'.1.1 := congrArg (fun x : {m : ι →₀ ℕ | m.degree = 2} => x.1) h
  exact Subtype.ext (Subtype.ext h1)

theorem card_faceQuadric [Finite ι] : Nat.card (FaceQuadric L) = L.faceCount 0 + L.faceCount 1 := by
  rw [← finrank_eq_nat_card_basis (facePieceBasis ℚ L 2),
    finrank_facePiece_succ (Set.toFinite _) 1, Finset.sum_range_succ, Finset.sum_range_one]
  simp

variable [Fintype ι]

/-- The matrix of the products of the vertices of `L` and the `N` linear forms with the coefficient
matrix `A`: the rows are the monomials of degree two of the vertices and edges. -/
noncomputable def quadricMatrix (L : PreAbstractSimplicialComplex ι) (A : Fin N → ι → R) :
    Matrix (FaceQuadric L) ({v | {v} ∈ L} × Fin N) R :=
  Matrix.of fun m x => (X x.1.1 * ∑ v, C (A x.2 v) * X v : MvPolynomial ι R).coeff m.1.1

theorem quadricMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (A : Fin N → ι → R) :
    (quadricMatrix L A).map f = quadricMatrix L fun r v => f (A r v) := by
  ext m x
  simp only [quadricMatrix, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_map]
  simp

variable {A : Fin N → ι → R}

theorem coeff_linearForm (a : ι → R) (u : ι) :
    (∑ v, C (a v) * X v : MvPolynomial ι R).coeff (Finsupp.single u 1) = a u := by
  classical
  rw [coeff_sum, Finset.sum_eq_single u]
  · rw [coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one]
  · intro v _ hv
    rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
    exact fun h => hv (Finsupp.single_left_injective one_ne_zero h)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem coeff_X_mul_linearForm [DecidableEq ι] (a : ι → R) {u v : ι} (huv : u ≠ v) (w : ι) :
    (X w * ∑ v, C (a v) * X v : MvPolynomial ι R).coeff (Finsupp.single u 1 + Finsupp.single v 1) =
      (if w = u then a v else 0) + if w = v then a u else 0 := by
  by_cases hu : w = u
  · subst hu
    rw [coeff_X_mul, coeff_linearForm, ite_eq_left rfl, ite_eq_right huv, add_zero]
  by_cases hv : w = v
  · subst hv
    rw [add_comm (Finsupp.single u 1), coeff_X_mul, coeff_linearForm, ite_eq_left rfl,
      ite_eq_right hu, zero_add]
  rw [coeff_X_mul', ite_eq_right, ite_eq_right hu, ite_eq_right hv, add_zero]
  simp [Ne.symm hu, Ne.symm hv]

theorem coeff_X_mul_linearForm_self [DecidableEq ι] (a : ι → R) (u w : ι) :
    (X w * ∑ v, C (a v) * X v : MvPolynomial ι R).coeff (Finsupp.single u 1 + Finsupp.single u 1) =
      if w = u then a u else 0 := by
  by_cases hu : w = u
  · subst hu
    rw [coeff_X_mul, coeff_linearForm, ite_eq_left rfl]
  rw [coeff_X_mul', ite_eq_right, ite_eq_right hu]
  simp [Ne.symm hu]

omit [Fintype ι] in
/-- The monomials of degree two are the products of two variables. -/
theorem exists_eq_single_add_single {m : ι →₀ ℕ} (hm : m.degree = 2) :
    ∃ u v, m = Finsupp.single u 1 + Finsupp.single v 1 := by
  classical
  have h0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr h0
  have hle : Finsupp.single u 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu))
  have h1 : Finsupp.single u 1 + (m - Finsupp.single u 1) = m := add_tsub_cancel_of_le hle
  have h2 : (m - Finsupp.single u 1).degree = 1 := by
    have := congrArg Finsupp.degree h1
    rw [map_add, Finsupp.degree_single, hm] at this
    omega
  obtain ⟨v, hv⟩ := (Set.ext_iff.mp Finsupp.range_single_one (m - Finsupp.single u 1)).mpr h2
  exact ⟨u, v, by rw [← h1]; exact congrArg _ hv.symm⟩

section Kernel

variable [Fintype {v | {v} ∈ L}] (c : {v | {v} ∈ L} × Fin N → R)

/-- The product of the matrix and a vector at the monomial `x_u x_v` of an edge. -/
theorem quadricMatrix_mulVec_edge {u v : {v | {v} ∈ L}} (huv : u ≠ v) {m : FaceQuadric L}
    (hm : m.1.1 = Finsupp.single u.1 1 + Finsupp.single v.1 1) :
    (quadricMatrix L A *ᵥ c) m =
      ((fun r => A r v) ⬝ᵥ fun r => c (u, r)) + (fun r => A r u) ⬝ᵥ fun r => c (v, r) := by
  classical
  have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  simp only [mulVec, dotProduct, quadricMatrix, Matrix.of_apply, hm, Fintype.sum_prod_type,
    coeff_X_mul_linearForm _ huv', add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single u (fun w _ hw => ?_) (by simp)]
    · simp
    · simp [Subtype.coe_ne_coe.mpr hw]
  · rw [Finset.sum_eq_single v (fun w _ hw => ?_) (by simp)]
    · simp
    · simp [Subtype.coe_ne_coe.mpr hw]

/-- The product of the matrix and a vector at the monomial `x_v ^ 2` of a vertex. -/
theorem quadricMatrix_mulVec_vertex {u : {v | {v} ∈ L}} {m : FaceQuadric L}
    (hm : m.1.1 = Finsupp.single u.1 1 + Finsupp.single u.1 1) :
    (quadricMatrix L A *ᵥ c) m = (fun r => A r u) ⬝ᵥ fun r => c (u, r) := by
  classical
  simp only [mulVec, dotProduct, quadricMatrix, Matrix.of_apply, hm, Fintype.sum_prod_type,
    coeff_X_mul_linearForm_self]
  rw [Finset.sum_eq_single u (fun w _ hw => ?_) (by simp)]
  · simp
  · simp [Subtype.coe_ne_coe.mpr hw]

variable {c}

/-- The kernel of the matrix: the equations at the vertices and at the edges. -/
theorem quadricMatrix_mulVec_eq_zero_iff [DecidableEq ι] : quadricMatrix L A *ᵥ c = 0 ↔
    (∀ u, ((fun r => A r u.1) ⬝ᵥ fun r => c (u, r)) = 0) ∧
      ∀ u v : {v | {v} ∈ L}, u ≠ v → {u.1, v.1} ∈ L →
        ((fun r => A r v.1) ⬝ᵥ fun r => c (u, r)) + ((fun r => A r u.1) ⬝ᵥ fun r => c (v, r)) =
          0 := by
  have hs (u v : ι) : (Finsupp.single u 1 + Finsupp.single v 1 : ι →₀ ℕ).support = {u, v} := by
    ext w
    by_cases h1 : u = w <;> by_cases h2 : v = w <;> simp [h1, h2, eq_comm]
  have hd (u v : ι) : (Finsupp.single u 1 + Finsupp.single v 1 : ι →₀ ℕ).degree = 2 := by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  constructor
  · refine fun h => ⟨fun u => ?_, fun u v huv hL => ?_⟩
    · have hu : (Finsupp.single u.1 1 + Finsupp.single u.1 1 : ι →₀ ℕ).support ∈ L := by
        rw [hs, Finset.pair_eq_singleton]
        exact u.2
      rw [← quadricMatrix_mulVec_vertex (m := ⟨⟨_, .inr hu⟩, hd _ _⟩) c rfl, h, Pi.zero_apply]
    · have hu : (Finsupp.single u.1 1 + Finsupp.single v.1 1 : ι →₀ ℕ).support ∈ L := by
        rwa [hs]
      rw [← quadricMatrix_mulVec_edge (m := ⟨⟨_, .inr hu⟩, hd _ _⟩) c huv rfl, h, Pi.zero_apply]
  · rintro ⟨h1, h2⟩
    ext m
    obtain ⟨u, v, hm⟩ := exists_eq_single_add_single m.2
    have hL : {u, v} ∈ L := by
      have h3 := m.1.2
      rw [hm, hs] at h3
      exact h3.resolve_left (Finset.insert_ne_empty _ _)
    have hu : {u} ∈ L := (L.isRelLowerSet_faces hL).2 (by simp) (Finset.singleton_nonempty u)
    have hv : {v} ∈ L := (L.isRelLowerSet_faces hL).2 (by simp) (Finset.singleton_nonempty v)
    by_cases huv : u = v
    · subst huv
      exact (quadricMatrix_mulVec_vertex (u := ⟨u, hu⟩) c hm).trans (h1 _)
    · have huv' : (⟨u, hu⟩ : {v | {v} ∈ L}) ≠ ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val h)
      exact (quadricMatrix_mulVec_edge c huv' hm).trans (h2 _ _ huv' hL)

end Kernel

end Quadrics

section Rank

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] {N : ℕ}
  {L : PreAbstractSimplicialComplex ι} {A : Fin N → ι → K}

/-- **The quotient in degree two**: its dimension and the rank of `quadricMatrix L A` have the sum
`f_0 + f_1`. -/
theorem finrank_quotientPiece_two_add_rank [Fintype {v | {v} ∈ L}] :
    finrank K (quotientPiece (faceFormIdeal L A) 2) + (quadricMatrix L A).rank =
      L.faceCount 0 + L.faceCount 1 := by
  classical
  have := Fintype.ofFinite (FaceQuadric L)
  let I := (faceFormIdeal L A).restrictScalars K
  let P : (FaceQuadric L → K) →ₗ[K] MvPolynomial ι K :=
    Fintype.linearCombination K fun m : FaceQuadric L => monomial m.1.1 (1 : K)
  let E : MvPolynomial ι K →ₗ[K] FaceQuadric L → K := LinearMap.pi fun m => lcoeff K m.1.1
  have hE (p : MvPolynomial ι K) (m : FaceQuadric L) : E p m = p.coeff m.1.1 := rfl
  have hP (x : FaceQuadric L → K) : P x = ∑ m, monomial m.1.1 (x m) := by
    refine (Fintype.linearCombination_apply K _ x).trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hEP (x : FaceQuadric L → K) : E (P x) = x := by
    ext m
    rw [hE, hP, coeff_sum, Finset.sum_eq_single m]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro m' _ h
      rw [coeff_monomial, ite_eq_right]
      exact fun h' => h (Subtype.ext (Subtype.ext h'))
    · exact fun h => absurd (Finset.mem_univ _) h
  -- a homogeneous polynomial of degree two is congruent to its part on the faces
  have hPE (p : MvPolynomial ι K) (hp : p.IsHomogeneous 2) : P (E p) - p ∈ I := by
    change _ ∈ faceFormIdeal L A
    rw [(P (E p) - p).as_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    by_cases hmL : m.support ∈ augFaces L
    · by_cases hd : m.degree = 2
      · have h1 := congrFun (hEP (E p)) ⟨⟨m, hmL⟩, hd⟩
        rw [hE, hE] at h1
        rw [coeff_sub, h1, sub_self, monomial_zero]
        exact zero_mem _
      · have h1 : (P (E p)).IsHomogeneous 2 := by
          rw [hP]
          exact IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ m.2
        rw [(h1.sub hp).coeff_eq_zero hd, monomial_zero]
        exact zero_mem _
    · exact monomial_mem_faceFormIdeal hmL _
  -- the range of the matrix
  have hR (c : {v | {v} ∈ L} × Fin N → K) : quadricMatrix L A *ᵥ c =
      E (∑ x, C (c x) * (X x.1.1 * ∑ v, C (A x.2 v) * X v)) := by
    ext m
    rw [hE, coeff_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_C_mul, mul_comm]
    rfl
  have hker : LinearMap.ker (I.mkQ ∘ₗ P) = LinearMap.range (quadricMatrix L A).mulVecLin := by
    refine le_antisymm (fun x hx => ?_) ?_
    · by_contra hxr
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxr inferInstance
      have hf1 (c) : f (quadricMatrix L A *ᵥ c) = 0 :=
        (Submodule.eq_bot_iff _).mp hf0 _ ⟨_, ⟨c, rfl⟩, rfl⟩
      have h1 : P x ∈ faceFormIdeal L A := by
        have h2 : I.mkQ (P x) = 0 := hx
        exact mkQ_eq_zero_iff.mp h2
      refine hf ?_
      rw [← hEP x]
      have key : ∀ g ∈ ({q | ∃ m : ι →₀ ℕ, m.support ∉ augFaces L ∧ monomial m 1 = q} ∪
          Set.range fun r => ∑ v, C (A r v) * X v : Set (MvPolynomial ι K)),
          ∀ q, f (E (q * g)) = 0 := by
        intro g hg q
        induction q using MvPolynomial.induction_on' with
        | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_zero]
        | monomial m a =>
          rcases hg with ⟨m', hm', rfl⟩ | ⟨r, rfl⟩
          · have h2 : E (monomial m a * monomial m' 1) = 0 := by
              ext m''
              rw [hE, monomial_mul_monomial, coeff_monomial, ite_eq_right, Pi.zero_apply]
              intro h3
              refine hm' ?_
              have h4 : m'.support ⊆ m''.1.1.support := h3 ▸ Finsupp.support_mono le_add_self
              rcases m''.1.2 with h5 | h5
              · exact .inl (Finset.subset_empty.mp (h5 ▸ h4))
              · rcases m'.support.eq_empty_or_nonempty with h6 | h6
                · exact .inl h6
                · exact .inr ((L.isRelLowerSet_faces h5).2 h4 h6)
            rw [h2, map_zero]
          · dsimp only
            by_cases hd : m.degree = 1
            · obtain ⟨w, hw⟩ := (Set.ext_iff.mp Finsupp.range_single_one m).mpr hd
              have hw' : monomial m a = C a * X w := by
                rw [C_mul_X_eq_monomial]
                exact congrArg (monomial · a) hw.symm
              rw [hw', mul_assoc]
              by_cases hwL : {w} ∈ L
              · have h2 := hf1 (Pi.single (⟨w, hwL⟩, r) a)
                rw [hR, Finset.sum_eq_single (⟨w, hwL⟩, r)] at h2
                · rwa [Pi.single_eq_same] at h2
                · intro x _ hx
                  rw [Pi.single_eq_of_ne hx, C_0, zero_mul]
                · exact fun h => absurd (Finset.mem_univ _) h
              · have h2 : E (C a * (X w * ∑ v, C (A r v) * X v)) = 0 := by
                  ext m''
                  rw [hE, coeff_C_mul, coeff_X_mul', ite_eq_right, mul_zero, Pi.zero_apply]
                  intro h3
                  rcases m''.1.2 with h5 | h5
                  · rw [h5] at h3
                    exact absurd h3 (Finset.notMem_empty _)
                  · exact hwL ((L.isRelLowerSet_faces h5).2 (Finset.singleton_subset_iff.mpr h3)
                      (Finset.singleton_nonempty w))
                rw [h2, map_zero]
            · have h2 : E (monomial m a * ∑ v, C (A r v) * X v) = 0 := by
                ext m''
                have h3 : (monomial m a * ∑ v, C (A r v) * X v : MvPolynomial ι K).IsHomogeneous
                    (m.degree + 1) :=
                  (isHomogeneous_monomial a rfl).mul (IsHomogeneous.sum _ _ _ fun v _ => by
                    simpa using (isHomogeneous_C ι (A r v)).mul (isHomogeneous_X K v))
                rw [hE, Pi.zero_apply]
                refine h3.coeff_eq_zero ?_
                rw [m''.2]
                omega
              rw [h2, map_zero]
      refine Submodule.span_induction (p := fun q _ => f (E q) = 0) ?_ (by simp) ?_ ?_
        (?_ : P x ∈ Submodule.span K {q | ∃ a, ∃ g ∈ ({q | ∃ m : ι →₀ ℕ,
          m.support ∉ augFaces L ∧ monomial m 1 = q} ∪
          Set.range fun r => ∑ v, C (A r v) * X v : Set (MvPolynomial ι K)), a * g = q})
      · rintro _ ⟨a, g, hg, rfl⟩
        exact key g hg a
      · intro p q _ _ hp hq
        rw [map_add, map_add, hp, hq, add_zero]
      · intro a p _ hp
        rw [map_smul, map_smul, hp, smul_zero]
      · refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ => add_mem) ?_ h1
        · exact fun g hg => Submodule.subset_span ⟨1, g, hg, one_mul g⟩
        · intro b p _ hp
          refine Submodule.span_induction ?_ (by simp) (fun p q _ _ hp hq => ?_)
            (fun a p _ hp => ?_) hp
          · rintro _ ⟨a, g, hg, rfl⟩
            exact Submodule.subset_span ⟨b * a, g, hg, mul_assoc b a g⟩
          · rw [smul_add]
            exact add_mem hp hq
          · rw [smul_comm]
            exact Submodule.smul_mem _ _ hp
    · rintro _ ⟨c, rfl⟩
      have h1 : (∑ x, C (c x) * (X x.1.1 * ∑ v, C (A x.2 v) * X v) : MvPolynomial ι K) ∈
          faceFormIdeal L A := Ideal.sum_mem _ fun x _ =>
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (row_mem_faceFormIdeal _))
      have h2 : (∑ x, C (c x) * (X x.1.1 * ∑ v, C (A x.2 v) * X v) :
          MvPolynomial ι K).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun x _ => by
        have h3 : (∑ v, C (A x.2 v) * X v : MvPolynomial ι K).IsHomogeneous 1 :=
          IsHomogeneous.sum _ _ _ fun v _ => by
            simpa using (isHomogeneous_C ι (A x.2 v)).mul (isHomogeneous_X K v)
        simpa using (isHomogeneous_C ι (c x)).mul ((isHomogeneous_X K x.1.1).mul h3)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply, hR]
      refine mkQ_eq_zero_iff.mpr ?_
      have h4 := add_mem (hPE _ h2) (show _ ∈ I from h1)
      rwa [sub_add_cancel] at h4
  have hrange : LinearMap.range (I.mkQ ∘ₗ P) = quotientPiece (faceFormIdeal L A) 2 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine Submodule.mem_map_of_mem ((mem_homogeneousSubmodule _ _).mpr ?_)
      rw [hP]
      exact IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ m.2
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨E p, ?_⟩
      rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
      exact mkQ_eq_zero_iff.mpr (hPE p ((mem_homogeneousSubmodule _ _).mp hp))
  have h := LinearMap.finrank_range_add_finrank_ker (I.mkQ ∘ₗ P)
  rw [hker, hrange, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, card_faceQuadric] at h
  exact h

variable [Fintype {v | {v} ∈ L}]

theorem rank_quadricMatrix_add_finrank_ker :
    (quadricMatrix L A).rank + finrank K (LinearMap.ker (quadricMatrix L A).mulVecLin) =
      N * L.faceCount 0 := by
  have h := LinearMap.finrank_range_add_finrank_ker (quadricMatrix L A).mulVecLin
  rwa [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, card_vertices_eq,
    mul_comm] at h

/-- **The upper bound for the rank**: if only the zero vector is orthogonal to all columns of the
vertices, then the rank is at most `N f_0 - C(N, 2)`. -/
theorem rank_quadricMatrix_add_choose_le
    (hA : ∀ y : Fin N → K, (∀ v, {v} ∈ L → y ⬝ᵥ (fun r => A r v) = 0) → y = 0) :
    (quadricMatrix L A).rank + N.choose 2 ≤ N * L.faceCount 0 := by
  classical
  rw [← rank_quadricMatrix_add_finrank_ker (A := A), add_le_add_iff_left,
    ← Rigidity.finrank_alternatingMatrices (K := K)]
  let g : Rigidity.alternatingMatrices N K →ₗ[K] {v | {v} ∈ L} × Fin N → K :=
    { toFun := fun B x => (B.1 *ᵥ fun r => A r x.1.1) x.2
      map_add' := fun B B' => by
        ext x
        simp [add_mulVec]
      map_smul' := fun a B => by
        ext x
        simp [smul_mulVec] }
  have hg (B : Rigidity.alternatingMatrices N K) (v : {v | {v} ∈ L}) :
      (fun r => g B (v, r)) = B.1 *ᵥ fun r => A r v.1 := rfl
  have hmem (B) : g B ∈ LinearMap.ker (quadricMatrix L A).mulVecLin := by
    refine quadricMatrix_mulVec_eq_zero_iff.mpr ⟨fun u => ?_, fun u v _ _ => ?_⟩
    · rw [hg]
      exact Rigidity.dotProduct_mulVec_self B.2 _
    · rw [hg, hg, Rigidity.dotProduct_mulVec_comm B.2, neg_add_cancel]
  refine LinearMap.finrank_le_finrank_of_injective (f := g.codRestrict _ hmem)
    ((injective_iff_map_eq_zero _).mpr fun B hB => ?_)
  have hB' : g B = 0 := congrArg Subtype.val hB
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  refine congrFun (hA (B.1 i) fun v hv => ?_) j
  exact congrFun hB' (⟨v, hv⟩, i)

end Rank

section Rigid

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {K : Type*} [Field K] {n : ℕ}
  {L : PreAbstractSimplicialComplex ι} [Fintype {v | {v} ∈ L}]

/-- **The lower bound for the rank**: if the columns are `(1, p_v)` for an infinitesimally rigid
framework `p` of the graph of `L` in dimension `n`, then the rank is at least
`(n + 1) f_0 - C(n + 1, 2)`. -/
theorem mul_le_rank_quadricMatrix_add_choose {p : {v | {v} ∈ L} → Fin n → K}
    (hp : Rigidity.IsInfinitesimallyRigid (vertexGraph L) p) {A : Fin (n + 1) → ι → K}
    (hA : ∀ v : {v | {v} ∈ L}, (fun r => A r v.1) = vecCons 1 (p v)) :
    (n + 1) * L.faceCount 0 ≤ (quadricMatrix L A).rank + (n + 1).choose 2 := by
  rw [← rank_quadricMatrix_add_finrank_ker (A := A), add_le_add_iff_left]
  refine le_trans ?_ (Rigidity.finrank_trivialMotions_le p)
  let g : ({v | {v} ∈ L} × Fin (n + 1) → K) →ₗ[K] {v | {v} ∈ L} → Fin n → K :=
    { toFun := fun c v i => c (v, i.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdot (c : {v | {v} ∈ L} × Fin (n + 1) → K) (u v : {v | {v} ∈ L}) :
      ((fun r => A r u.1) ⬝ᵥ fun r => c (v, r)) = c (v, 0) + p u ⬝ᵥ g c v := by
    rw [hA]
    simp only [dotProduct, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, one_mul]
    rfl
  have hker {c} (hc : c ∈ LinearMap.ker (quadricMatrix L A).mulVecLin) :=
    quadricMatrix_mulVec_eq_zero_iff.mp (show quadricMatrix L A *ᵥ c = 0 from hc)
  have hmem (c : LinearMap.ker (quadricMatrix L A).mulVecLin) :
      g c.1 ∈ Rigidity.trivialMotions p := by
    refine hp fun u v huv => ?_
    obtain ⟨h1, h2⟩ := hker c.2
    have h3 := h2 u v huv.ne (vertexGraph_adj.mp huv).2
    have h4 := h1 u
    have h5 := h1 v
    rw [hdot] at h4 h5
    rw [hdot, hdot] at h3
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    linear_combination h4 + h5 - h3
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (g.domRestrict (LinearMap.ker (quadricMatrix L A).mulVecLin)).codRestrict _ hmem)
    ((injective_iff_map_eq_zero _).mpr fun c hc => ?_)
  have hc' : g c.1 = 0 := congrArg Subtype.val hc
  refine Subtype.ext (funext fun ⟨v, r⟩ => ?_)
  refine Fin.cases ?_ (fun i => congrFun (congrFun hc' v) i) r
  have h1 := (hker c.2).1 v
  rwa [hdot, hc', Pi.zero_apply, dotProduct_zero, add_zero] at h1

end Rigid

section Pseudomanifold

variable {ι : Type*} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- A finite normal pseudomanifold of dimension `d ≥ 1` has at least `d + 2` vertices. -/
theorem add_two_le_faceCount_zero [Finite ι] (hd : 1 ≤ d)
    (hL : Pseudomanifold.IsNormalPseudomanifold L d) : d + 2 ≤ L.faceCount 0 := by
  obtain ⟨hp, h2⟩ := TriangulatedSurfaces.isClosedWeakPseudomanifold_iff_encard.mp
    hL.isClosedWeakPseudomanifold
  obtain ⟨x, hx⟩ := hL.isConnectedComplex.1
  obtain ⟨F, hF, hxF, hFc⟩ := hp.exists_coface hx
  have hxF' : x ∈ F := hxF (Finset.mem_singleton_self x)
  have hc : (F.erase x).card = d := by rw [Finset.card_erase_of_mem hxF', hFc]; rfl
  have hr : F.erase x ∈ L := (L.isRelLowerSet_faces hF).2 (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by omega))
  obtain ⟨F₁, F₂, hne, h12⟩ := Set.encard_eq_two.mp (h2 _ (isRidge_iff.mpr ⟨hr, hc⟩))
  have h1 : F₁ ∈ L.incidentFacets d (F.erase x) := h12 ▸ .inl rfl
  have h3 : F₂ ∈ L.incidentFacets d (F.erase x) := h12 ▸ .inr rfl
  obtain ⟨h1L, -, h1c⟩ := mem_incidentFacets_iff.mp h1
  obtain ⟨h3L, -, h3c⟩ := mem_incidentFacets_iff.mp h3
  have hlt : F₁.card < (F₁ ∪ F₂).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_left, fun h => hne ?_⟩)
    exact (Finset.eq_of_subset_of_card_le (Finset.union_eq_left.mp h.symm)
      (by rw [h1c, h3c])).symm
  have := Fintype.ofFinite {v | {v} ∈ L}
  have hsub : F₁ ∪ F₂ ⊆ {v | {v} ∈ L}.toFinset := fun v hv => by
    rw [Set.mem_toFinset]
    rcases Finset.mem_union.mp hv with h | h
    · exact (L.isRelLowerSet_faces h1L).2 (Finset.singleton_subset_iff.mpr h)
        (Finset.singleton_nonempty v)
    · exact (L.isRelLowerSet_faces h3L).2 (Finset.singleton_subset_iff.mpr h)
        (Finset.singleton_nonempty v)
  have h4 := Finset.card_le_card hsub
  rw [Set.toFinset_card, card_vertices_eq] at h4
  omega

variable {k : Type*} [Field k] [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
/-- Only the zero vector is orthogonal to `n + 1` generic columns. -/
theorem eq_zero_of_dotProduct_generic {n : ℕ} (e : Fin (n + 1) ↪ ι)
    {y : Fin (n + 1) → GenericField k ι n}
    (h : ∀ s, y ⬝ᵥ (fun r => algebraMap (MvPolynomial (Fin (n + 1) × ι) k) (GenericField k ι n)
      (X (r, e s))) = 0) : y = 0 := by
  let a : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × ι := Prod.map id e
  let f : MvPolynomial (Fin (n + 1) × Fin (n + 1)) k →+* GenericField k ι n :=
    (algebraMap (MvPolynomial (Fin (n + 1) × ι) k) _).comp (rename a).toRingHom
  have hf : Function.Injective f :=
    (IsFractionRing.injective (MvPolynomial (Fin (n + 1) × ι) k) _).comp
      (rename_injective a (Function.injective_id.prodMap e.injective))
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (GenericField k ι n) :=
    f.mapMatrix (Matrix.mvPolynomialX _ _ _)
  have hM (r s) : M r s = algebraMap (MvPolynomial (Fin (n + 1) × ι) k) _ (X (r, e s)) := by
    change f (Matrix.mvPolynomialX _ _ _ r s) = _
    rw [Matrix.mvPolynomialX_apply]
    exact congrArg (algebraMap (MvPolynomial (Fin (n + 1) × ι) k) _) (rename_X a (r, s))
  have hdet : M.det ≠ 0 := by
    rw [← RingHom.map_det, Ne, map_eq_zero_iff f hf]
    exact Matrix.det_mvPolynomialX_ne_zero _ _
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun s => ?_)
  refine Eq.trans ?_ (h s)
  change ∑ r, y r * M r s = ∑ r, _
  exact Finset.sum_congr rfl fun r _ => congrArg (y r * ·) (hM r s)

/-- **Affine `2`-stresses of normal pseudomanifolds**: for a finite normal pseudomanifold of
dimension `d ≥ 2` and `d + 2` generic linear forms over an infinite field, the space of affine
`2`-stresses has the dimension `f_1 - (d + 1) f_0 + C(d + 2, 2)`. -/
theorem finrank_stressPiece_two_add [Infinite k] (hd : 2 ≤ d)
    (hL : Pseudomanifold.IsNormalPseudomanifold L d) :
    finrank (GenericField k ι (d + 1)) (stressPiece k L d 2) + (d + 1) * L.faceCount 0 =
      L.faceCount 1 + (d + 2).choose 2 := by
  classical
  have := Fintype.ofFinite {v | {v} ∈ L}
  let B : Fin (d + 2) → ι → MvPolynomial (Fin (d + 2) × ι) k := fun r v => X (r, v)
  let φ : MvPolynomial (Fin (d + 2) × ι) k →+* GenericField k ι (d + 1) := algebraMap _ _
  have h1 := finrank_quotientPiece_two_add_rank (L := L) (A := fun r v => φ (B r v))
  have h2 : (quadricMatrix L fun r v => φ (B r v)).rank + (d + 2).choose 2 ≤
      (d + 2) * L.faceCount 0 := by
    refine rank_quadricMatrix_add_choose_le fun y hy => ?_
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (d + 2)) (β := {v | {v} ∈ L}) (by
        rw [Fintype.card_fin, card_vertices_eq]
        exact add_two_le_faceCount_zero (by omega) hL)
    exact eq_zero_of_dotProduct_generic (e.trans (Function.Embedding.subtype _))
      fun s => hy _ (e s).2
  have h3 : (d + 2) * L.faceCount 0 ≤
      (quadricMatrix L fun r v => φ (B r v)).rank + (d + 2).choose 2 := by
    obtain ⟨p, hp⟩ := Rigidity.genericallyRigid_of_isNormalPseudomanifold k hd (Set.toFinite _) hL
    have hp' : Rigidity.IsInfinitesimallyRigid (vertexGraph L)
      (p : {v | {v} ∈ L} → Fin (d + 1) → k) := fun m hm => hp fun u v huv =>
        hm u v (vertexGraph_adj.mpr (oneSkeleton_adj.mp huv))
    let p₀ : Fin (d + 2) × ι → k := fun x =>
      if h : {x.2} ∈ L then (vecCons 1 (p ⟨x.2, h⟩) : Fin (d + 2) → k) x.1 else 0
    obtain ⟨f, hf, hr⟩ := Rigidity.exists_forall_rank_map_le (L := GenericField k ι (d + 1))
      (quadricMatrix L B) (eval p₀)
    have hf' : φ f ≠ 0 := by
      rw [Ne, map_eq_zero_iff φ (IsFractionRing.injective (MvPolynomial (Fin (d + 2) × ι) k) _)]
      rintro rfl
      exact hf (map_zero _)
    have h4 := hr φ hf'
    rw [quadricMatrix_map, quadricMatrix_map] at h4
    refine (mul_le_rank_quadricMatrix_add_choose (n := d + 1) hp' fun v => ?_).trans
      (Nat.add_le_add_right h4 _)
    ext r
    have hv : {v.1} ∈ L := v.2
    change eval p₀ (X (r, v.1)) = _
    rw [eval_X]
    exact dite_eq_left hv
  have h5 : finrank (GenericField k ι (d + 1)) (stressPiece k L d 2) =
      finrank (GenericField k ι (d + 1))
        (quotientPiece (faceFormIdeal L fun r v => φ (B r v)) 2) :=
    congrArg (fun I : Ideal (MvPolynomial ι (GenericField k ι (d + 1))) =>
      finrank (GenericField k ι (d + 1)) (quotientPiece I 2)) (stressIdeal_eq_genericIdeal L d)
  rw [h5]
  have h6 : (d + 2) * L.faceCount 0 = (d + 1) * L.faceCount 0 + L.faceCount 0 := by ring
  omega

/-- **The space of affine `2`-stresses of a normal pseudomanifold has the dimension `g_2`.** -/
theorem finrank_stressPiece_two [Infinite k] (hd : 2 ≤ d)
    (hL : Pseudomanifold.IsNormalPseudomanifold L d) :
    (finrank (GenericField k ι (d + 1)) (stressPiece k L d 2) : ℤ) = gNumber L (d + 1) 2 := by
  have h := finrank_stressPiece_two_add (k := k) hd hL
  change _ = L.hNumber (d + 1) 2 - L.hNumber (d + 1) 1
  rw [Rigidity.hNumber_two (by omega), hNumber_one (by omega)]
  have h3 : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
    rw [Nat.choose_succ_succ' (d + 1) 1, Nat.choose_one_right, add_comm]
  zify at h h3
  push_cast
  linarith

end Pseudomanifold

end TopComb.GNumbers
