module

public import TopComb.FaceRing.LinearForms
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import Mathlib.Algebra.MvPolynomial.Division

/-!
# The face ring of a shellable complex

Let `F₀, …, F_{m-1}` be a shelling of a `d`-dimensional complex `K` on a finite vertex set, `R` a
commutative ring, and `θ₀, …, θ_d` linear forms whose restrictions to each facet `F_j` are a basis
of the linear forms on `F_j`. Then the face ring of `K` is a free module over the polynomial ring
`R[θ₀, …, θ_d]`, and the monomials `x^{R(F_j)}` of the restriction sets are a basis: every element
of the face ring is `∑ j, c_j(θ) x^{R(F_j)}` for unique polynomials `c_j`.

This is a theorem of B. Kind and P. Kleinschmidt, *Schälbare Cohen-Macaulay-Komplexe und ihre
Parametrisierung*, Math. Z. 167 (1979), 173–179; see also Section III.2 of R. Stanley,
*Combinatorics and Commutative Algebra*. The proof here works over every commutative ring. It adds
the facets one by one: the polynomials that vanish on the first `j` facets, modulo those that vanish
on the first `j + 1`, are the multiples of `x^{R(F_j)}` in the polynomial ring on `F_j`.

* `TopComb.FaceRing.existsUnique_sum_paramMap_mul_restrictionMonomial`: existence and uniqueness of
  the coefficients.
* `TopComb.FaceRing.restrictionBasis`: the basis of the face ring over the polynomial ring.
* `TopComb.FaceRing.linearIndependent_restrictionMonomial_quotient`,
  `TopComb.FaceRing.span_restrictionMonomial_quotient`: the monomials of the restriction sets are a
  basis over `R` of the face ring modulo the linear forms.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex

namespace TopComb.FaceRing

variable {ι R : Type*} [CommRing R] {d m : ℕ}

theorem toFace_eq_zero_iff [DecidableEq ι] {F : Finset ι} {p : MvPolynomial ι R} :
    toFace R F p = 0 ↔ ∀ s ∈ p.support, ¬ s.support ⊆ F := by
  constructor
  · intro h s hs hsF
    -- The coefficient of `s` is the coefficient of its restriction.
    have key : ∀ q : MvPolynomial ι R,
        (toFace R F q).coeff (s.comapDomain ((↑) : F → ι) Subtype.val_injective.injOn) =
          q.coeff s := by
      intro q
      induction q using MvPolynomial.induction_on' with
      | add p q hp hq => 
        rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, hp, hq]
      | monomial u a =>
        by_cases hu : u.support ⊆ F
        · obtain ⟨u', rfl⟩ : ∃ u' : F →₀ ℕ, u'.mapDomain (↑) = u :=
            ⟨u.comapDomain _ Subtype.val_injective.injOn,
              Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ (by simpa using hu)⟩
          obtain ⟨s', rfl⟩ : ∃ s' : F →₀ ℕ, s'.mapDomain (↑) = s :=
            ⟨s.comapDomain _ Subtype.val_injective.injOn,
              Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ (by simpa using hsF)⟩
          rw [← rename_monomial, toFace_rename, Finsupp.comapDomain_mapDomain _
            Subtype.val_injective, coeff_rename_mapDomain _ Subtype.val_injective]
        · rw [toFace_monomial_of_not_subset hu, coeff_monomial, ite_eq_right, AddMonoidAlgebra.coeff_zero,
            Finsupp.zero_apply]
          rintro rfl
          exact hu hsF
    exact mem_support_iff.mp hs (by rw [← key p, h, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply])
  · intro h
    rw [p.as_sum, map_sum]
    exact Finset.sum_eq_zero fun s hs => toFace_monomial_of_not_subset (h s hs) _

theorem card_facet {F : Fin m → Finset ι} (hF : IsShellingOrder d F) (j : Fin m) :
    (F j).card = d + 1 := (isShellingOrder_iff.mp hF).1 j

/-- The sets of vertices contained in one of the first `j` facets. -/
def prefixSets (F : Fin m → Finset ι) (j : ℕ) : LowerSet (Set ι) where
  carrier := {s | ∃ i : Fin m, i.1 < j ∧ s ⊆ F i}
  lower' := fun _ _ hts ⟨i, hi, hs⟩ => ⟨i, hi, hts.trans hs⟩

theorem mem_prefixSets {F : Fin m → Finset ι} {j : ℕ} {s : Finset ι} :
    (s : Set ι) ∈ prefixSets F j ↔ ∃ i : Fin m, i.1 < j ∧ s ⊆ F i := by
  change (∃ i : Fin m, i.1 < j ∧ (s : Set ι) ⊆ F i) ↔ _
  simp only [Finset.coe_subset]

/-- The polynomials that vanish on the first `j` facets. -/
noncomputable def prefixIdeal (R : Type*) [CommRing R] (F : Fin m → Finset ι) (j : ℕ) :
    Ideal (MvPolynomial ι R) :=
  stanleyReisnerIdeal R (prefixSets F j)

theorem mem_prefixIdeal {F : Fin m → Finset ι} {j : ℕ} {p : MvPolynomial ι R} :
    p ∈ prefixIdeal R F j ↔ ∀ s ∈ p.support, ∀ i : Fin m, i.1 < j → ¬ s.support ⊆ F i := by
  rw [prefixIdeal, mem_stanleyReisnerIdeal_iff]
  refine forall₂_congr fun s _ => ?_
  rw [mem_prefixSets]
  push Not
  rfl

theorem mem_prefixIdeal_succ [DecidableEq ι] {F : Fin m → Finset ι} {j : Fin m}
    {p : MvPolynomial ι R} :
    p ∈ prefixIdeal R F (j + 1) ↔ p ∈ prefixIdeal R F j ∧ toFace R (F j) p = 0 := by
  rw [mem_prefixIdeal, mem_prefixIdeal, toFace_eq_zero_iff]
  constructor
  · exact fun h => ⟨fun s hs i hi => h s hs i (by omega), fun s hs => h s hs j (by omega)⟩
  · rintro ⟨h, h'⟩ s hs i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact h s hs i hi
    · rw [Fin.ext hi]; exact h' s hs

/-- The monomial of the restriction set of the `j`-th facet. -/
noncomputable def restrictionMonomial (R : Type*) [CommRing R] (F : Fin m → Finset ι)
    (j : Fin m) : MvPolynomial ι R :=
  squarefreeMonomial R (restrictionSet F j)

theorem restrictionMonomial_mem_prefixIdeal {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (j : Fin m) : restrictionMonomial R F j ∈ prefixIdeal R F j := by
  refine squarefreeMonomial_mem_stanleyReisnerIdeal R fun h => ?_
  obtain ⟨i, hi, hs⟩ := mem_prefixSets.mp h
  exact (hF.exists_lt_subset_iff (restrictionSet_subset F j)).mp ⟨i, hi, hs⟩ subset_rfl

/-- Modulo the polynomials vanishing on the first `j + 1` facets, a polynomial vanishing on the
first `j` facets is a multiple of the monomial of the `j`-th restriction set. -/
theorem exists_sub_restrictionMonomial_mul_mem {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (j : Fin m) {p : MvPolynomial ι R} (hp : p ∈ prefixIdeal R F j) :
    ∃ q, p - restrictionMonomial R F j * q ∈ prefixIdeal R F (j + 1) := by
  classical
  set e : ι →₀ ℕ := (restrictionSet F j).sum fun i => Finsupp.single i 1 with he
  refine ⟨p.divMonomial e, ?_⟩
  have hdiv := divMonomial_add_modMonomial p e
  have hq : p - restrictionMonomial R F j * p.divMonomial e = p.modMonomial e := by
    rw [restrictionMonomial, squarefreeMonomial_eq_monomial, sub_eq_iff_eq_add']
    exact hdiv.symm
  rw [hq, mem_prefixIdeal]
  intro s hs i hi hsub
  rw [mem_support_iff] at hs
  by_cases hes : e ≤ s
  · exact hs (coeff_modMonomial_of_le _ hes)
  rw [coeff_modMonomial_of_not_le _ hes, ← mem_support_iff] at hs
  have hsup := mem_prefixIdeal.mp hp s hs
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
  · exact hsup i hi hsub
  · obtain rfl : i = j := Fin.ext hi
    have hR : restrictionSet F i ⊆ s.support := by
      by_contra hR
      obtain ⟨k, hk, hks⟩ := (hF.exists_lt_subset_iff hsub).mpr hR
      exact hsup k hk hks
    exact hes ((finset_sum_single_one_le_iff).mpr (by exact_mod_cast hR))

variable [Fintype ι] {F : Fin m → Finset ι} {Θ : Matrix (Fin (d + 1)) ι R}

section Prefix

variable (hF : IsShellingOrder d F) (hΘ : ∀ j, SpansFace Θ (F j))
include hF hΘ

theorem exists_sub_sum_mem_prefixIdeal {j : ℕ} (hj : j ≤ m) (p : MvPolynomial ι R) :
    ∃ c : Fin m → MvPolynomial (Fin (d + 1)) R,
      p - ∑ i, aeval Θ.toMvPolynomial (c i) * restrictionMonomial R F i ∈ prefixIdeal R F j := by
  classical
  induction j with
  | zero => exact ⟨0, mem_prefixIdeal.mpr fun s _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    set j' : Fin m := ⟨j, hj⟩
    obtain ⟨q, hq⟩ := exists_sub_restrictionMonomial_mul_mem hF j' hc
    obtain ⟨a, ha⟩ := (bijective_aeval_faceForms (hΘ j') (card_facet hF j')).2
      (toFace R (F j') q)
    refine ⟨c + Pi.single j' a, ?_⟩
    have hrest : restrictionMonomial R F j' * (q - aeval Θ.toMvPolynomial a) ∈
        prefixIdeal R F (j + 1) := by
      refine (mem_prefixIdeal_succ (F := F) (j := j')).mpr
        ⟨Ideal.mul_mem_right _ _ (restrictionMonomial_mem_prefixIdeal hF j'), ?_⟩
      rw [map_mul, map_sub, toFace_aeval_toMvPolynomial, ha, sub_self, mul_zero]
    convert add_mem hq hrest using 1
    have : ∑ i, aeval Θ.toMvPolynomial
          ((c + Pi.single j' a : Fin m → MvPolynomial (Fin (d + 1)) R) i) * restrictionMonomial R F i =
        ∑ i, aeval Θ.toMvPolynomial (c i) * restrictionMonomial R F i +
          aeval Θ.toMvPolynomial a * restrictionMonomial R F j' := by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j']
      · rw [Pi.single_eq_same]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, map_zero, zero_mul]
      · simp
    rw [this]
    ring

theorem eq_zero_of_sum_mem_prefixIdeal {j : ℕ} (hj : j ≤ m)
    {c : Fin m → MvPolynomial (Fin (d + 1)) R} (hc : ∀ i : Fin m, j ≤ i.1 → c i = 0)
    (h : ∑ i, aeval Θ.toMvPolynomial (c i) * restrictionMonomial R F i ∈ prefixIdeal R F j) :
    c = 0 := by
  classical
  induction j generalizing c with
  | zero => exact funext fun i => hc i (Nat.zero_le _)
  | succ j ih =>
    set j' : Fin m := ⟨j, hj⟩
    obtain ⟨h₁, h₂⟩ := (mem_prefixIdeal_succ (j := j')).mp h
    set c' : Fin m → MvPolynomial (Fin (d + 1)) R := Function.update c j' 0
    have hsum : ∑ i, aeval Θ.toMvPolynomial (c i) * restrictionMonomial R F i =
        ∑ i, aeval Θ.toMvPolynomial (c' i) * restrictionMonomial R F i +
          aeval Θ.toMvPolynomial (c j') * restrictionMonomial R F j' := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j'),
        ← Finset.sum_erase_add (a := j') Finset.univ
          (fun i => aeval Θ.toMvPolynomial (c' i) * restrictionMonomial R F i) (Finset.mem_univ _)]
      simp only [c', Function.update_self, map_zero, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hc' : c' = 0 := by
      refine ih (by omega) (fun i hi => ?_) ?_
      · by_cases hij : i = j'
        · rw [hij]; exact Function.update_self ..
        · rw [show c' i = c i from Function.update_of_ne hij ..]
          exact hc i (lt_of_le_of_ne hi fun h => hij (Fin.ext h.symm))
      · rw [hsum] at h₁
        exact (Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _
          (restrictionMonomial_mem_prefixIdeal hF j'))).mp h₁
    have hcj : c j' = 0 := by
      rw [hsum, hc'] at h₂
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, map_mul] at h₂
      have hmon : toFace R (F j') (restrictionMonomial R F j') =
          squarefreeMonomial R (Finset.univ.filter fun v : F j' => v.1 ∈ restrictionSet F j') := by
        rw [restrictionMonomial, squarefreeMonomial_def, squarefreeMonomial_def, map_prod]
        refine (Finset.prod_bij (fun (v : F j') _ => v.1) ?_ ?_ ?_ ?_).symm
        · simp
        · exact fun _ _ _ _ h => Subtype.ext h
        · exact fun v hv => ⟨⟨v, restrictionSet_subset F j' hv⟩, by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv, rfl⟩
        · exact fun v _ => (toFace_X_of_mem v.2).symm
      rw [hmon, squarefreeMonomial_eq_monomial] at h₂
      set u := ∑ v : F j' with v.1 ∈ restrictionSet F j', Finsupp.single v 1
      have h₃ : toFace R (F j') (aeval Θ.toMvPolynomial (c j')) = 0 := by
        ext s
        have := congrArg (fun q : MvPolynomial (F j') R => q.coeff (s + u)) h₂
        simpa only [coeff_mul_monomial, mul_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          using this
      rw [toFace_aeval_toMvPolynomial] at h₃
      exact (bijective_aeval_faceForms (hΘ j') (card_facet hF _)).1 (h₃.trans (map_zero _).symm)
    funext i
    by_cases hij : i = j'
    · rw [hij, hcj]; rfl
    · have := congrFun hc' i
      rwa [show c' i = c i from Function.update_of_ne hij ..] at this

end Prefix

omit [Fintype ι] in
theorem stanleyReisnerIdeal_ofFacets (hm : 0 < m) :
    (ofFacets F).stanleyReisnerIdeal R = prefixIdeal R F m := by
  ext p
  rw [PreAbstractSimplicialComplex.mem_stanleyReisnerIdeal_iff, mem_prefixIdeal]
  refine forall₂_congr fun s _ => ?_
  simp only [mem_ofFacets_iff, not_and, not_exists]
  constructor
  · exact fun h i _ => h.2 h.1 i
  · refine fun h => ⟨?_, fun _ i => h i i.2⟩
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact h ⟨0, hm⟩ hm (h0 ▸ Finset.empty_subset _)

/-- **The face ring of a shellable complex** (B. Kind and P. Kleinschmidt, 1979). Let `F` be a
shelling of a `d`-dimensional complex with at least one facet and let `Θ` be the coefficient matrix
of `d + 1` linear forms whose restrictions span the linear forms on each facet. Every element `x` of
the face ring is `∑ j, c_j(θ) x^{R(F_j)}` for unique polynomials `c_j` in `d + 1` variables, where
`R(F_j)` is the restriction set of the facet `F_j`. The ring of coefficients is any commutative
ring. -/
theorem existsUnique_sum_paramMap_mul_restrictionMonomial (hm : 0 < m) (hF : IsShellingOrder d F)
    (hΘ : ∀ j, SpansFace Θ (F j)) (x : (ofFacets F).StanleyReisnerRing R) :
    ∃! c : Fin m → MvPolynomial (Fin (d + 1)) R,
      ∑ j, paramMap (ofFacets F) Θ (c j) *
        stanleyReisnerMk R (ofFacets F).faceIdeal (restrictionMonomial R F j) = x := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R ((ofFacets F).StanleyReisnerRing R)
    exact ⟨0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hker : ∀ p : MvPolynomial ι R, stanleyReisnerMk R (ofFacets F).faceIdeal p = 0 ↔
      p ∈ prefixIdeal R F m := fun p => by
    rw [mk_eq_zero_iff, stanleyReisnerIdeal_ofFacets hm]
  have hsum : ∀ c : Fin m → MvPolynomial (Fin (d + 1)) R,
      ∑ j, paramMap (ofFacets F) Θ (c j) *
        stanleyReisnerMk R (ofFacets F).faceIdeal (restrictionMonomial R F j) =
      stanleyReisnerMk R (ofFacets F).faceIdeal
        (∑ j, aeval Θ.toMvPolynomial (c j) * restrictionMonomial R F j) := fun c => by
    simp only [map_sum, map_mul, paramMap_apply]
  obtain ⟨p, rfl⟩ := stanleyReisnerMk_surjective R _ x
  obtain ⟨c, hc⟩ := exists_sub_sum_mem_prefixIdeal hF hΘ le_rfl p
  refine ⟨c, ?_, fun c' hc' => ?_⟩
  · simp only
    rw [hsum, eq_comm, ← sub_eq_zero, ← map_sub, hker]
    exact hc
  · have h0 : c' - c = 0 := by
      refine eq_zero_of_sum_mem_prefixIdeal hF hΘ le_rfl (fun i hi => absurd i.2 (by omega)) ?_
      rw [← hker, ← hsum]
      simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hc', hsum, ← map_sub, hker]
      exact hc
    exact sub_eq_zero.mp h0

/-! ### Bases -/

/-- The face ring as a module over the polynomial ring in `d` variables, by means of `d` linear
forms with coefficient matrix `Θ`. -/
noncomputable abbrev paramModule {d : ℕ} (K : PreAbstractSimplicialComplex ι)
    (Θ : Matrix (Fin d) ι R) : Module (MvPolynomial (Fin d) R) (K.StanleyReisnerRing R) :=
  (paramMap K Θ).toRingHom.toModule

/-- The monomials of the restriction sets of a shelling are a basis of the face ring over the
polynomial ring of the linear forms with coefficient matrix `Θ`, if the restrictions of the forms to
each facet span the linear forms on the facet (Kind and Kleinschmidt). -/
noncomputable def restrictionBasis (hm : 0 < m) (hF : IsShellingOrder d F)
    (hΘ : ∀ j, SpansFace Θ (F j)) :
    letI := paramModule (ofFacets F) Θ
    Module.Basis (Fin m) (MvPolynomial (Fin (d + 1)) R) ((ofFacets F).StanleyReisnerRing R) :=
  letI := paramModule (ofFacets F) Θ
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective
    (Fintype.linearCombination (MvPolynomial (Fin (d + 1)) R)
      fun j => stanleyReisnerMk R (ofFacets F).faceIdeal (restrictionMonomial R F j))
    (Function.bijective_iff_existsUnique _ |>.mpr
      (existsUnique_sum_paramMap_mul_restrictionMonomial hm hF hΘ))).symm

theorem restrictionBasis_apply (hm : 0 < m) (hF : IsShellingOrder d F)
    (hΘ : ∀ j, SpansFace Θ (F j)) (j : Fin m) :
    letI := paramModule (ofFacets F) Θ
    restrictionBasis hm hF hΘ j =
      stanleyReisnerMk R (ofFacets F).faceIdeal (restrictionMonomial R F j) := by
  let := paramModule (ofFacets F) Θ
  simp only [restrictionBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm,
    LinearEquiv.ofBijective_apply]
  simp [Fintype.linearCombination_apply, Pi.single_apply]

/-- The monomials of the restriction sets of a shelling are linearly independent over `R` in the
face ring modulo the linear forms. -/
theorem linearIndependent_restrictionMonomial_quotient (hm : 0 < m) (hF : IsShellingOrder d F)
    (hΘ : ∀ j, SpansFace Θ (F j)) :
    LinearIndependent R fun j => paramQuotientMk (ofFacets F) Θ
      (stanleyReisnerMk R (ofFacets F).faceIdeal (restrictionMonomial R F j)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmem : ∑ j, paramMap (ofFacets F) Θ (C (a j)) *
      stanleyReisnerMk R (ofFacets F).faceIdeal (restrictionMonomial R F j) ∈
        paramIdeal (ofFacets F) Θ := by
    rw [← paramQuotientMk_eq_zero_iff, ← ha, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, paramQuotientMk_paramMap, constantCoeff_C, smul_one_mul]
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hmem
  choose c hc _ using fun i => existsUnique_sum_paramMap_mul_restrictionMonomial hm hF hΘ (g i)
  have hEq := (existsUnique_sum_paramMap_mul_restrictionMonomial hm hF hΘ _).unique
    (y₁ := fun j => C (a j)) (y₂ := fun j => ∑ i, X i * c i j) rfl (by
      rw [← hg]
      simp only [map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring)
  intro j
  have := congrArg constantCoeff (congrFun hEq j)
  simpa using this

/-- The monomials of the restriction sets of a shelling span the face ring modulo the linear forms
as an `R`-module. -/
theorem span_restrictionMonomial_quotient (hm : 0 < m) (hF : IsShellingOrder d F)
    (hΘ : ∀ j, SpansFace Θ (F j)) :
    Submodule.span R (Set.range fun j => paramQuotientMk (ofFacets F) Θ
      (stanleyReisnerMk R (ofFacets F).faceIdeal (restrictionMonomial R F j))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨x, rfl⟩ := paramQuotientMk_surjective _ _ x
  obtain ⟨c, hc, -⟩ := existsUnique_sum_paramMap_mul_restrictionMonomial hm hF hΘ x
  rw [← hc, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_mul, paramQuotientMk_paramMap, smul_one_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The monomials of the restriction sets of a shelling, as a basis over `R` of the face ring modulo
the linear forms. -/
noncomputable def restrictionQuotientBasis (hm : 0 < m) (hF : IsShellingOrder d F)
    (hΘ : ∀ j, SpansFace Θ (F j)) :
    Module.Basis (Fin m) R (ParamQuotient (ofFacets F) Θ) :=
  Module.Basis.mk (linearIndependent_restrictionMonomial_quotient hm hF hΘ)
    (span_restrictionMonomial_quotient hm hF hΘ).ge

end TopComb.FaceRing
