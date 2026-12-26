module

public import TopComb.KuehnelBounds.LefschetzQuotient
public import TopComb.RealAlg.HarmonicPolynomials
public import TopComb.SubcomplexBounds.Dimensions

/-!
# Complete skeleta in triangulated manifolds

Let `L` be a closed homology manifold of dimension `d` over a field of characteristic two and let
`W` be a set of `r` vertices of `L` such that all subsets of `W` with `m + 1` elements are faces.

* `TopComb.KuehnelBounds.choose_le_middle`: **if `d = 2 m`, then
  `binom (r - m - 2) (m + 1) ≤ (2m+1 choose m+1) dim H̃_m(L; k)`**. This was conjectured by W.
  Kühnel.
* `TopComb.KuehnelBounds.choose_le_sub_add`: for `2 i < d + 1`, if all subsets of `W` with `i + 1`
  elements are faces, then
  `binom (r - d - 2 + i) (i + 1) ≤ h''_{i+1} - h''_i + (d+1 choose i+1) dim H̃_i(L; k)`.
* `TopComb.KuehnelBounds.choose_le_middle_of_chartedSpace`: the first inequality for the
  triangulations of a closed topological manifold of dimension `2 m`.
* `TopComb.KuehnelBounds.novikSwartzNumber_middle`: the cokernel of the multiplication by the
  generic linear form from degree `m` to degree `m + 1` has the dimension
  `(2m+1 choose m+1) dim H̃_m(L; k)`, if `d = 2 m`.

The quotient of the face ring of `L` by the generic linear system of parameters and the generic
linear form maps onto a polynomial ring in the vertices of `W` modulo `d + 2` linear forms, in the
degrees in which all monomials in these variables have faces as supports.

## References

* K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, Remark
  4.9. The remark prints `binom (r - m - 1) (m + 1)` on the left side and uses the rational Betti
  number. The formalization has `binom (r - m - 2) (m + 1)`, as in the bound of W. Kühnel for the
  number of vertices, and coefficients of characteristic two. The boundary of a simplex of dimension
  `2 m + 1`, with `r = 2 m + 2` and `dim H̃_m = 0`, and the projective plane with 6 vertices, with
  `m = 1` and `3 = 3 · 1`, are cases of equality.
* I. Novik, E. Swartz, *Socles of Buchsbaum modules, complexes and posets*, arXiv:0711.0783.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceRingLocalCohomology
  TopComb.GTheorem TopComb.ManifoldFaceNumbers TopComb.SubcomplexBounds Module

namespace TopComb.KuehnelBounds

/-! ### Polynomial rings modulo linear forms -/

section Substitution

variable {ι F : Type*} [Fintype ι] [Field F]

/-- **Elimination of linear forms.** Let `W` be a set of variables and `a_1, …, a_N` linear forms.
There is a linear substitution from the polynomial ring onto a polynomial ring in `|W| - N`
variables that annihilates the variables outside `W` and the linear forms, and it has a homogeneous
right inverse. -/
theorem exists_substitution (W : Finset ι) {N : ℕ} (a : Fin N → ι → F) :
    ∃ (φ : MvPolynomial ι F →ₐ[F] MvPolynomial (Fin (W.card - N)) F)
      (ψ : MvPolynomial (Fin (W.card - N)) F →ₐ[F] MvPolynomial ι F),
      (∀ v, v ∉ W → φ (MvPolynomial.X v) = 0) ∧ (∀ j, φ (linForm ι F (a j)) = 0) ∧
      (∀ (s : ℕ) (q), q.IsHomogeneous s → (ψ q).IsHomogeneous s) ∧ ∀ q, φ (ψ q) = q := by
  classical
  set r := W.card - N with hr
  let f : (ι → F) →ₗ[F] ({v // v ∉ W} → F) × (Fin N → F) :=
    (LinearMap.funLeft F F Subtype.val).prod (Matrix.mulVecLin (Matrix.of a))
  have hfin : r ≤ finrank F (LinearMap.ker f) := by
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range f)
    rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_coe] at h2
    rw [finrank_fintype_fun_eq_card] at h1
    have h3 := Finset.card_le_univ W
    omega
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank hfin
  have hu' : LinearIndependent F fun s => (u s : ι → F) :=
    hu.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _)
  let g : (Fin r → F) →ₗ[F] (ι → F) := Fintype.linearCombination F fun s => (u s : ι → F)
  have hg : LinearMap.ker g = ⊥ := LinearMap.ker_eq_bot.mpr
    (LinearIndependent.fintypeLinearCombination_injective hu')
  obtain ⟨h, hh⟩ := g.exists_leftInverse_of_injective hg
  have hgu : ∀ s, g (Pi.single s 1) = u s := fun s => by
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hW : ∀ s, ∀ v ∉ W, (u s : ι → F) v = 0 := fun s v hv =>
    congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp (u s).2)) ⟨v, hv⟩
  have ha : ∀ s j, ∑ v, a j v * (u s : ι → F) v = 0 := fun s j =>
    congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp (u s).2)) j
  let φ : MvPolynomial ι F →ₐ[F] MvPolynomial (Fin r) F :=
    aeval fun v => linForm (Fin r) F fun s => (u s : ι → F) v
  let ψ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial ι F :=
    aeval fun t => linForm ι F fun v => h (Pi.single v 1) t
  have hφ : ∀ b : ι → F, φ (linForm ι F b) =
      linForm (Fin r) F fun s => ∑ v, b v * (u s : ι → F) v := fun b => by
    rw [linForm_apply, map_sum]
    have h1 : (fun s => ∑ v, b v * (u s : ι → F) v) =
        ∑ v, b v • fun s => (u s : ι → F) v := by
      ext s
      simp
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, map_smul, aeval_X]
  refine ⟨φ, ψ, fun v hv => ?_, fun j => ?_, fun s q hq => ?_, fun q => ?_⟩
  · rw [aeval_X, show (fun s => (u s : ι → F) v) = 0 from funext fun s => hW s v hv, map_zero]
  · rw [hφ, show (fun s => ∑ v, a j v * (u s : ι → F) v) = 0 from funext fun s => ha s j, map_zero]
  · have h1 := hq.aeval (fun t => linForm ι F fun v => h (Pi.single v 1) t) (n := 1) fun t => by
      rw [linForm_apply]
      exact IsHomogeneous.sum _ _ _ fun v _ => by
        rw [smul_eq_C_mul]
        exact isHomogeneous_C_mul_X _ _
    rwa [one_mul] at h1
  · have h1 : φ.comp ψ = AlgHom.id F _ := by
      refine MvPolynomial.algHom_ext fun t => ?_
      rw [AlgHom.comp_apply, aeval_X, hφ, AlgHom.id_apply, ← linForm_single]
      congr 1
      ext s
      have h2 : h (u s) = Pi.single s 1 := by
        rw [← hgu]
        exact LinearMap.congr_fun hh _
      have h3 := congrFun h2 t
      rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply] at h3
      rw [Pi.single_comm, ← h3]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      refine congrArg (fun x => (u s : ι → F) v * h x t) (funext fun w => ?_)
      simp [Pi.single_apply, eq_comm]
    exact AlgHom.congr_fun h1 q

end Substitution

/-! ### The lower bound -/

section LowerBound

variable {ι F : Type*} [Fintype ι] [LinearOrder ι] [Field F] {K : PreAbstractSimplicialComplex ι}

/-- **Complete skeleta and the quotient by linear forms.** Suppose that all subsets of `W` with
`s + 1` elements are faces of `K`. Divide the face ring of `K` by `n ≥ s` linear forms and one more
linear form. The part of degree `s + 1` has at least the dimension of the space of polynomials of
degree `s + 1` in `|W| - (n + 1)` variables. -/
theorem multichoose_le_finrank_sup_span {n s : ℕ} (hs : s ≤ n) (Θ : Matrix (Fin n) ι F) (c : ι → F)
    {W : Finset ι} (hW : ∀ σ ⊆ W, σ.card = s + 1 → σ ∈ K) :
    Nat.multichoose (W.card - (n + 1)) (s + 1) ≤
      finrank F ((homogeneousSubmodule ι F (s + 1)).map
        ((truncatedKernel K Θ ∅ ⊔ Ideal.span {genericForm c}).restrictScalars F).mkQ) := by
  rcases Nat.eq_zero_or_pos (W.card - (n + 1)) with h0 | hpos
  · rw [h0, Nat.multichoose_zero_succ]
    exact Nat.zero_le _
  obtain ⟨φ, ψ, hφW, hφa, hψ, hφψ⟩ := exists_substitution W (Fin.snoc (α := fun _ => ι → F) Θ c)
  have hφΘ : ∀ j, φ (linForm ι F (Θ j)) = 0 := fun j => by
    rw [← hφa j.castSucc]
    exact congrArg (fun b => φ (linForm ι F b)) (Fin.snoc_castSucc (α := fun _ => ι → F) _ _ _).symm
  have hφc : φ (genericForm c) = 0 := by
    have h1 : linForm ι F (Fin.snoc (α := fun _ => ι → F) Θ c (Fin.last n)) = linForm ι F c :=
      congrArg _ (Fin.snoc_last (α := fun _ => ι → F) _ _)
    have := hφa (Fin.last n)
    rwa [h1, linForm_apply, show ∑ v, c v • MvPolynomial.X v = genericForm c from
      Finset.sum_congr rfl fun v _ => smul_eq_C_mul _ _] at this
  -- the substitution annihilates the ideal in degree `s + 1`
  have hmono : ∀ m : ι →₀ ℕ, m.degree = s + 1 → m.support ∉ augFaces K →
      φ (monomial m 1) = 0 := by
    intro m hm hmK
    obtain ⟨v, hvm, hvW⟩ : ∃ v ∈ m.support, v ∉ W := by
      by_contra! h
      obtain ⟨σ, hmσ, hσW, hσ⟩ := Finset.exists_subsuperset_card_eq h
        ((card_support_le_degree m).trans_eq hm) (by omega)
      exact hmK (augFaces_down _ (.inr (hW σ hσW hσ)) _ hmσ)
    have h1 : m - Finsupp.single v 1 + Finsupp.single v 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvm)))
    rw [← h1, ← X_mul_monomial, map_mul, hφW v hvW, zero_mul]
  have hker : ∀ p : MvPolynomial ι F, p.IsHomogeneous (s + 1) →
      p ∈ truncatedKernel K Θ ∅ ⊔ Ideal.span {genericForm c} → φ p = 0 := by
    intro p hp hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 := congrArg (homogeneousComponent (s + 1)) hxy
    rw [map_add, mul_comm q, homogeneousComponent_succ_mul isHomogeneous_genericForm,
      homogeneousComponent_of_mem hp, ite_eq_left rfl] at h1
    rw [← h1, map_add, map_mul, hφc, zero_mul, add_zero]
    exact mem_of_reduction_eq_zero (K := K) (Θ := Θ) (W := LinearMap.ker φ.toLinearMap)
      (fun m hm hmK => hmono m hm hmK)
      (fun m _ j => by
        change φ _ = 0
        rw [map_mul, hφΘ, zero_mul])
      (homogeneousComponent_isHomogeneous _ _) ((hx (s + 1)).2 (Set.notMem_empty _))
  -- the right inverse is injective modulo the ideal
  have hfin : FiniteDimensional F (homogeneousSubmodule ι F (s + 1)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let J := (truncatedKernel K Θ ∅ ⊔ Ideal.span {genericForm c}).restrictScalars F
  let ρ : homogeneousSubmodule (Fin (W.card - (n + 1))) F (s + 1) →ₗ[F]
      (homogeneousSubmodule ι F (s + 1)).map J.mkQ :=
    ((J.mkQ.comp ψ.toLinearMap).domRestrict _).codRestrict _ fun q =>
      ⟨ψ q, hψ _ _ q.2, rfl⟩
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero ρ).mpr fun q hq => Subtype.ext ?_
    have h1 : ψ q ∈ J := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hq)
    rw [← hφψ q, hker _ (hψ _ _ q.2) h1]
    rfl
  have h2 := LinearMap.finrank_le_finrank_of_injective hρ
  rwa [Harmonic.finrank_homogeneousSubmodule, Fintype.card_fin] at h2

end LowerBound

/-! ### Homology manifolds -/

section Manifolds

variable {ι : Type*} [LinearOrder ι] [Finite ι] {k : Type*} [Field k] [CharP k 2]
  {L : PreAbstractSimplicialComplex ι}

/-- **Complete skeleta in homology manifolds.** Let `L` be a closed homology manifold of dimension
`d` over a field of characteristic two and `2 i < d + 1`. If all subsets with `i + 1` elements of a
set `W` with `r` elements are faces of `L`, then
`binom (r - d - 2 + i) (i + 1) ≤ h''_{i+1} - h''_i + (d+1 choose i+1) dim H̃_i(L; k)`. -/
theorem choose_le_sub_add {d : ℕ} (hd : d ≠ 0) (hL : IsHomologyManifold k L d) (hne : L ≠ ⊥) {i : ℕ}
    (hi : 2 * i < d + 1) {W : Finset ι} (hW : ∀ σ ⊆ W, σ.card = i + 1 → σ ∈ L) :
    ((W.card - (d + 2) + i).choose (i + 1) : ℤ) ≤
      novikSwartzNumber k L (d + 1) (i + 1) - novikSwartzNumber k L (d + 1) i +
        (d + 1).choose (i + 1) * (finrank k (homologyOfCard k (augFaces L) (i + 1)) : ℤ) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have h1 := finrank_sup_span_genericForm hL hne ∅ hi
  rw [ite_eq_right (Set.notMem_empty _)] at h1
  rw [Nat.succ_eq_add_one, ← h1]
  have h2 := multichoose_le_finrank_sup_span (K := L) (show i ≤ e + 1 + 1 by omega)
    (genericMatrix k ι (e + 1 + 1)) (genericRow k ι (e + 1 + 1)) hW
  rw [Nat.multichoose_eq, show W.card - (e + 1 + 1 + 1) + (i + 1) - 1 =
    W.card - (e + 1 + 2) + i by omega] at h2
  exact_mod_cast h2

/-- **The middle degree.** Let `L` be a closed homology manifold of dimension `2 m ≥ 2` over a field
of characteristic two. The number `h''_{m+1} - h''_m + (2m+1 choose m+1) dim H̃_m(L; k)`, the
dimension of the part of degree `m + 1` of the quotient of the face ring by the generic linear
system of parameters and the generic linear form, is `(2m+1 choose m+1) dim H̃_m(L; k)`. -/
theorem novikSwartzNumber_middle {m : ℕ} (hm : m ≠ 0) (hL : IsHomologyManifold k L (2 * m))
    (hne : L ≠ ⊥) :
    novikSwartzNumber k L (2 * m + 1) (m + 1) - novikSwartzNumber k L (2 * m + 1) m +
      (2 * m + 1).choose (m + 1) * (finrank k (homologyOfCard k (augFaces L) (m + 1)) : ℤ) =
        (2 * m + 1).choose (m + 1) *
          (finrank k (homologyOfCard k (augFaces L) (m + 1)) : ℤ) := by
  have := Fintype.ofFinite ι
  have h1 := novikSwartzNumber_sub_of_charTwo hL hne (s := m) (by omega) (by omega)
  rw [show 2 * m + 1 - m = m + 1 by omega] at h1
  rw [h1, sub_self, zero_add]

/-- **Kühnel's bound for complete skeleta.** Let `L` be a closed homology manifold of dimension
`2 m ≥ 2` over a field of characteristic two, and let `W` be a set of `r` vertices such that all
subsets of `W` with `m + 1` elements are faces of `L`. Then
`binom (r - m - 2) (m + 1) ≤ (2m+1 choose m+1) dim H̃_m(L; k)`.

This was conjectured by W. Kühnel; see Remark 4.9 of K. Adiprasito, arXiv:1812.10454, which uses the
rational Betti number and prints `binom (r - m - 1) (m + 1)` on the left side. -/
theorem choose_le_middle {m : ℕ} (hm : m ≠ 0) (hL : IsHomologyManifold k L (2 * m)) (hne : L ≠ ⊥)
    {W : Finset ι} (hW : ∀ σ ⊆ W, σ.card = m + 1 → σ ∈ L) :
    (W.card - m - 2).choose (m + 1) ≤
      (2 * m + 1).choose (m + 1) * finrank k (homologyOfCard k (augFaces L) (m + 1)) := by
  have h1 := choose_le_sub_add (by omega) hL hne (show 2 * m < 2 * m + 1 by omega) hW
  rw [novikSwartzNumber_middle hm hL hne] at h1
  rcases le_or_gt (2 * m + 2) W.card with h | h
  · rw [show W.card - (2 * m + 2) + m = W.card - m - 2 by omega] at h1
    exact_mod_cast h1
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

end Manifolds

/-! ### Closed topological manifolds -/

section Topological

open CategoryTheory AlgebraicTopology

variable {ι : Type} [Finite ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {m : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M]

/-- **Kühnel's bound for complete skeleta in closed manifolds.** Let `K` be a triangulation of a
closed topological manifold `M` of dimension `2 m ≥ 2`, and let `W` be a set of `r` vertices such
that all subsets of `W` with `m + 1` elements are faces of `K`. Then
`binom (r - m - 2) (m + 1) ≤ (2m+1 choose m+1) dim H_m(M; F)` for every field `F` of characteristic
two. For `m = 1` this is the inequality `binom (r - 3) 2 ≤ 3 dim H_1(M; F)` for a complete graph
with `r` vertices in a triangulated surface. -/
theorem choose_le_middle_of_chartedSpace (F : Type) [Field F] [CharP F 2] (hm : m ≠ 0) (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) {W : Finset ι} (hW : ∀ σ ⊆ W, σ.card = m + 1 → σ ∈ K) :
    (W.card - m - 2).choose (m + 1) ≤ (2 * m + 1).choose (m + 1) *
      finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj
        (TopCat.of M)) := by
  rw [finrank_singularHomology_poly F hne e, ite_eq_right hm, add_zero]
  exact choose_le_middle hm (isHomologyManifold_of_chartedSpace_ringHom F e) hne hW

end Topological

end TopComb.KuehnelBounds
