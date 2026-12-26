module

public import TopComb.MomentAngleTor.KoszulReduction

/-!
# Gradings of the cohomology of the Koszul algebra

The monomial `u α * v ^ m` of the Koszul algebra of a face ring has the degree `|α| + 2 |m|` and the
multidegree `e α + m`. The isomorphism of the cohomology ring of the Koszul algebra with the
cohomology ring of the moment-angle complex respects both gradings: the part of degree `n` is mapped
onto the cohomology of degree `n`, the part of a squarefree multidegree `J` onto the part of the set
`J`, and the parts of the other multidegrees are zero.

## Main definitions and statements

* `TopComb.MomentAngleTor.koszulPart`: the part of the cohomology for a weight of the monomials.
* `TopComb.MomentAngleTor.map_koszulPart_eq`: a criterion for graded isomorphisms.
* `TopComb.MomentAngleTor.koszulCohomologyEquiv R K`: **the theorem of Baskakov, Buchstaber and
  Panov**, the isomorphism of the cohomology rings.
* `TopComb.MomentAngleTor.map_koszulPart_degree`,
  `TopComb.MomentAngleTor.map_koszulPart_multidegree`: the gradings.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
* I. V. Baskakov, V. M. Buchstaber, T. E. Panov, *Algebras of cellular cochains, and torus actions*,
  2004.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Finset TopComb.FaceRing TopComb.PolyhedralProducts
  TopComb.MomentAngleRing PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

/-! ### Degrees in the ring of cochains -/

section Degrees

variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι]

theorem word_mem_range_cochOf (L : List ι) (ρ : Finset ι) : (letters R ι).word L ρ ∈
    LinearMap.range (cochOf (R := R) (X := Affine ι)
      (L.map fun i => if i ∈ ρ then 2 else 1).sum) := by
  induction L with
  | nil => exact ⟨cochOne, rfl⟩
  | cons x L ih =>
    obtain ⟨w, hw⟩ := ih
    rw [LetterSystem.word_cons, consFam, ← hw, List.map_cons, List.sum_cons]
    by_cases h : x ∈ ρ
    · rw [ite_eq_left h, ite_eq_left h]
      exact ⟨_, (cochOf_mul rfl (letterV R x) w).symm⟩
    · rw [ite_eq_right h, ite_eq_right h]
      exact Submodule.smul_mem _ _ ⟨_, (cochOf_mul rfl (letterU R x) w).symm⟩

theorem sortedWord_mem_range_cochOf {I ρ : Finset ι} (h : ρ ⊆ I) {n : ℕ}
    (hn : #(I \ ρ) + 2 * #ρ = n) :
    sortedWord R I ρ ∈ LinearMap.range (cochOf (R := R) (X := Affine ι) n) := by
  have h₁ := word_mem_range_cochOf (R := R) (I.sort (· ≤ ·)) ρ
  have h₂ : ((I.sort (· ≤ ·)).map fun i => if i ∈ ρ then 2 else 1).sum = n := by
    rw [← List.sum_toFinset _ (I.sort_nodup _), Finset.sort_toFinset, sum_ite, sum_const, sum_const,
      filter_mem_eq_inter, inter_eq_right.mpr h, ← sdiff_eq_filter, smul_eq_mul, smul_eq_mul]
    omega
  rwa [h₂] at h₁

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι}

/-- The elements of degree `n` of the finite model have classes of degree `n`. -/
theorem modelClass_mem_range (a : modelCocycles R K) {n : ℕ}
    (h : ∀ α ρ, a.1 α ρ ≠ 0 → #α + 2 * #ρ = n) :
    modelClass R K a ∈ LinearMap.range (cohomologyOf (K := R) (X := Complement K) n) := by
  obtain ⟨w, hw⟩ : modelMap R a.1 ∈ LinearMap.range (cochOf (R := R) (X := Affine ι) n) := by
    rw [modelMap_apply]
    refine Submodule.sum_mem _ fun I _ => Submodule.sum_mem _ fun ρ hρ => ?_
    by_cases h₀ : strand a.1 I ρ = 0
    · rw [h₀, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (sortedWord_mem_range_cochOf (mem_powerset.mp hρ) (h _ _ h₀))
  obtain ⟨z, hz, hzc, hza⟩ := represents_modelClass a
  have hzn := cochDeg_eq_zero hz n
  refine ⟨cochClass (z n) hzn, ?_⟩
  refine (Represents.unique (a := a.1) (represents_modelClass a)
    ⟨cochOf n (z n), cochD_of_eq_zero hzn, cohClass_of _ hzn, mem_cochVan.mpr fun σ => ?_⟩).symm
  have h₁ := mem_cochVan.mp hza σ
  rw [← hw, cochMap_of, map_sub, sub_eq_zero] at h₁
  rw [← hw, cochMap_of, map_sub, sub_eq_zero, cochMap_of, ← cochMap_apply, h₁, cochMap_of]
  exact congrArg (cochOf n) (DirectSum.of_eq_same _ _)

end Degrees

/-! ### Weights of monomials -/

section Weights

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (R : Type*) [CommRing R]
  (K : PreAbstractSimplicialComplex ι) {κ : Type*}

/-- The elements of the Koszul algebra of the polynomial ring with monomials of the weight `k`. -/
def polyPart (w : Finset ι → (ι →₀ ℕ) → κ) (k : κ) :
    Submodule R (ExtAlgebra ι (MvPolynomial ι R)) where
  carrier := {x | ∀ α m, w α m ≠ k → coefs R x α m = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy α m h := by
    have : coefs R (x + y) α m = coefs R x α m + coefs R y α m := rfl
    rw [this, hx α m h, hy α m h, add_zero]
  smul_mem' r x hx α m h := by
    have : coefs R (r • x) α m = r * coefs R x α m := MvPolynomial.coeff_smul m r (x α)
    rw [this, hx α m h, mul_zero]

/-- **The part of the cohomology of the Koszul algebra** for the weight `k` of the monomials. -/
def koszulPart (w : Finset ι → (ι →₀ ℕ) → κ) (k : κ) : Submodule R (faceKoszulDG R K).Cohomology :=
  (((polyPart R w k).map (polyToFace R K).toLinearMap).comap
    (faceKoszulDG R K).cocycles.val.toLinearMap).map
      (Ideal.Quotient.mkₐ R (faceKoszulDG R K).coboundaries).toLinearMap

variable {R K}

theorem mem_koszulPart {w : Finset ι → (ι →₀ ℕ) → κ} {k : κ} {c : (faceKoszulDG R K).Cohomology} :
    c ∈ koszulPart R K w k ↔ ∃ x ∈ polyPart R w k, ∃ h : polyToFace R K x ∈
      (faceKoszulDG R K).cocycles, (faceKoszulDG R K).cls ⟨polyToFace R K x, h⟩ = c := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hy, rfl⟩
  · rintro ⟨x, hx, h, rfl⟩
    exact ⟨⟨_, h⟩, ⟨x, hx, rfl⟩, rfl⟩

omit [Fintype ι] in
open scoped Classical in
/-- The selection of the monomials with a given property. -/
theorem exists_select (x : ExtAlgebra ι (MvPolynomial ι R)) (P : Finset ι → (ι →₀ ℕ) → Prop) :
    ∃ y : ExtAlgebra ι (MvPolynomial ι R),
      ∀ α m, coefs R y α m = if P α m then coefs R x α m else 0 := by
  refine ⟨fun α => ∑ m ∈ (x α).support with P α m, MvPolynomial.monomial m ((x α).coeff m),
    fun α m => ?_⟩
  refine (MvPolynomial.coeff_sum _ _ _).trans ?_
  simp only [MvPolynomial.coeff_monomial, sum_ite_eq', mem_filter]
  by_cases h : P α m
  · rw [ite_eq_left h]
    split_ifs with h₁
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp fun h₂ => h₁ ⟨h₂, h⟩).symm
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]

/-- The cohomology is the sum of its parts, if the differential respects the weight. -/
theorem exists_koszulPart_sum {w w' : Finset ι → (ι →₀ ℕ) → κ}
    (hw : ∀ α m, ∀ j ∉ α, j ∈ m.support → w (insert j α) (m - Finsupp.single j 1) = w' α m)
    (c : (faceKoszulDG R K).Cohomology) :
    ∃ v : κ → (faceKoszulDG R K).Cohomology, (∀ k, v k ∈ koszulPart R K w k) ∧
      ∃ s₀ : Finset κ, ∀ s, s₀ ⊆ s → ∑ k ∈ s, v k = c := by
  classical
  obtain ⟨⟨y, hy⟩, rfl⟩ := (faceKoszulDG R K).cls_surjective c
  obtain ⟨x, rfl⟩ := polyToFace_surjective R K y
  choose p hp using fun k => exists_select x fun α m => w α m = k
  have hd : ∀ α, ∀ m : ι →₀ ℕ, m.support ∈ augFaces K → coefD (coefs R x) α m = 0 := by
    have := (faceKoszulDG R K).mem_cocycles.mp hy
    rwa [← polyToFace_koszulD, polyToFace_eq_zero_iff, coefs_koszulD] at this
  have hpd (k : κ) : polyToFace R K (p k) ∈ (faceKoszulDG R K).cocycles := by
    rw [DGData.mem_cocycles, ← polyToFace_koszulD, polyToFace_eq_zero_iff, coefs_koszulD]
    intro α m hm
    by_cases h : w' α m = k
    · rw [← hd α m hm]
      refine sum_congr rfl fun j hj => ?_
      split_ifs with hjm
      · rw [hp, ite_eq_left ((hw α m j (mem_compl.mp hj) hjm).trans h)]
      · rfl
    · refine sum_eq_zero fun j hj => ?_
      split_ifs with hjm
      · rw [hp, ite_eq_right fun h' => h ((hw α m j (mem_compl.mp hj) hjm).symm.trans h'), mul_zero]
      · rfl
  refine ⟨fun k => (faceKoszulDG R K).cls ⟨_, hpd k⟩, fun k => mem_koszulPart.mpr
    ⟨p k, fun α m h => (hp k α m).trans (ite_eq_right h), hpd k, rfl⟩,
    univ.biUnion fun α => (x α).support.image (w α), fun s hs => ?_⟩
  have h : ∑ k ∈ s, p k = x := by
    refine TwistedAlgebra.ext fun α => MvPolynomial.ext _ _ fun m => ?_
    have h₁ : ((∑ k ∈ s, p k) α).coeff m = ∑ k ∈ s, coefs R (p k) α m := by
      rw [TwistedAlgebra.sum_apply]
      exact MvPolynomial.coeff_sum _ _ _
    rw [h₁]
    simp only [hp]
    rw [sum_ite_eq]
    split_ifs with h₂
    · rfl
    · refine (MvPolynomial.notMem_support_iff.mp fun h₃ => h₂ (hs ?_)).symm
      exact mem_biUnion.mpr ⟨α, mem_univ α, mem_image_of_mem _ h₃⟩
  have h₁ : ∑ k ∈ s, polyToFace R K (p k) = polyToFace R K x :=
    (map_sum (polyToFace R K) p s).symm.trans (congrArg _ h)
  refine ((faceKoszulDG R K).sum_cls s _ hpd (h₁ ▸ hy)).trans ?_
  exact congrArg (faceKoszulDG R K).cls (Subtype.ext h₁)

/-- A linear isomorphism that maps the members of a spanning family of submodules into the members
of an independent family maps them onto these submodules. -/
theorem map_eq_of_iSupIndep {C H : Type*} [AddCommGroup C] [Module R C] [AddCommGroup H]
    [Module R H] {P : κ → Submodule R C} (Φ : C ≃ₗ[R] H) {V : κ → Submodule R H}
    (hV : iSupIndep V) (h : ∀ k, ∀ c ∈ P k, Φ c ∈ V k)
    (hP : ∀ c, ∃ v : κ → C, (∀ k, v k ∈ P k) ∧ ∃ s₀ : Finset κ, ∀ s, s₀ ⊆ s → ∑ k ∈ s, v k = c)
    (k : κ) : (P k).map Φ.toLinearMap = V k := by
  classical
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun c hc => h k c hc) fun d hd => ?_
  obtain ⟨v, hv, s₀, hs₀⟩ := hP (Φ.symm d)
  have hs := hs₀ (insert k s₀) (subset_insert _ _)
  have h₁ := (iSupIndep_iff_finsetSum_eq_imp_eq V).mp hV (insert k s₀) (fun l => Φ (v l))
    (fun l => if l = k then d else 0) (fun l _ => ⟨h l _ (hv l), by
      split_ifs with h₂
      · exact h₂ ▸ hd
      · exact Submodule.zero_mem _⟩) (by
      rw [← map_sum, hs, LinearEquiv.apply_symm_apply, sum_ite_eq',
        ite_eq_left (mem_insert_self k s₀)]) k (mem_insert_self k s₀)
  exact ⟨v k, hv k, h₁.trans (ite_eq_left rfl)⟩

/-- **A criterion for graded isomorphisms**: a linear isomorphism that maps every part into the
corresponding member of an independent family of submodules maps the parts onto these submodules. -/
theorem map_koszulPart_eq {w w' : Finset ι → (ι →₀ ℕ) → κ}
    (hw : ∀ α m, ∀ j ∉ α, j ∈ m.support → w (insert j α) (m - Finsupp.single j 1) = w' α m)
    {H : Type*} [AddCommGroup H] [Module R H] (Φ : (faceKoszulDG R K).Cohomology ≃ₗ[R] H)
    {V : κ → Submodule R H} (hV : iSupIndep V)
    (h : ∀ k, ∀ c ∈ koszulPart R K w k, Φ c ∈ V k) (k : κ) :
    (koszulPart R K w k).map Φ.toLinearMap = V k :=
  map_eq_of_iSupIndep Φ hV h (exists_koszulPart_sum hw) k

end Weights

/-! ### The theorem -/

variable (R : Type) [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]
  (K : PreAbstractSimplicialComplex ι)

/-- **The theorem of Baskakov, Buchstaber and Panov** (2004): the cohomology ring of the
moment-angle complex `Z_K` is the cohomology ring of the Koszul algebra `Λ[u i] ⊗ R[K]` of the face
ring, with `d (u i) = v i`, over every commutative ring `R`. The additive groups of the latter are
the groups `Tor_i(R[K], R)` over the polynomial ring, see
`TopComb.MomentAngleTor.torEquivKoszulPart`. -/
def koszulCohomologyEquiv : (faceKoszulDG R K).Cohomology ≃ₐ[R]
    CohomologyRing R (TopCat.of (momentAngleComplex K)) :=
  (faceReductionEquiv R K).trans (faceModelCohomologyEquiv R K)

variable {R K}

theorem squarefreePart_mem_modelCocycles {x : ExtAlgebra ι (MvPolynomial ι R)}
    (h : polyToFace R K x ∈ (faceKoszulDG R K).cocycles) :
    extMap R (squarefreePart ι R) x ∈ modelCocycles R K := by
  refine mk_mem_cocycles.mp ?_
  have h₁ := congrArg (faceReduction R K) ((faceKoszulDG R K).mem_cocycles.mp h)
  rw [faceReduction_d, faceReduction_polyToFace, map_zero] at h₁
  exact h₁

theorem koszulCohomologyEquiv_cls {x : ExtAlgebra ι (MvPolynomial ι R)}
    (h : polyToFace R K x ∈ (faceKoszulDG R K).cocycles) :
    koszulCohomologyEquiv R K ((faceKoszulDG R K).cls ⟨_, h⟩) =
      complementRestrictEquiv R K (modelClass R K ⟨_, squarefreePart_mem_modelCocycles h⟩) := by
  refine congrArg (complementRestrictEquiv R K) ?_
  rw [← faceModelClass_mk]
  refine congrArg (faceModelClass R K) (Subtype.ext ?_)
  exact faceReduction_polyToFace R K x

/-! ### The degree -/

/-- The degree of the monomial `u α * v ^ m`. -/
def monomialDegree (α : Finset ι) (m : ι →₀ ℕ) : ℕ := #α + 2 * m.degree

theorem degree_faceExp (ρ : Finset ι) : (faceExp ρ).degree = #ρ := by
  simp [Finsupp.degree_eq_sum, faceExp_apply]

theorem iSupIndep_range_cohomologyOf (X : TopCat.{0}) : iSupIndep fun n =>
    LinearMap.range (cohomologyOf (K := R) (X := X) n) := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s v hv h n hn => ?_
  choose! y hy using hv
  have h₁ : ∑ k ∈ s, cohomologyOf k (y k) = 0 := (sum_congr rfl fun k hk => hy k hk).trans h
  have h₂ := congrArg (fun z => z n) h₁
  have h₃ : (∑ k ∈ s, cohomologyOf k (y k)) n = y n := by
    rw [DFinsupp.finsetSum_apply, sum_eq_single n]
    · exact DirectSum.of_eq_same _ _
    · exact fun k _ hk => DirectSum.of_eq_of_ne _ _ _ hk.symm
    · exact fun h => absurd hn h
  rw [← hy n hn, ← h₃]
  exact (congrArg (cohomologyOf n) h₂).trans (map_zero _)

/-- **The theorem of Baskakov, Buchstaber and Panov, the grading**: the isomorphism maps the
cohomology of the Koszul algebra in the degree `n`, where `u i` has the degree `1` and `v i` the
degree `2`, onto the cohomology of `Z_K` in the degree `n`. -/
theorem map_koszulPart_degree (n : ℕ) :
    (koszulPart R K monomialDegree n).map (koszulCohomologyEquiv R K).toLinearEquiv.toLinearMap =
      LinearMap.range (cohomologyOf (K := R) (X := TopCat.of (momentAngleComplex K)) n) := by
  refine map_koszulPart_eq (w' := fun α m => #α + 2 * m.degree - 1) (fun α m j hj hm => ?_) _
    (iSupIndep_range_cohomologyOf _) (fun n c hc => ?_) n
  · have h : (m - Finsupp.single j 1).degree + 1 = m.degree := by
      have h₁ : m - Finsupp.single j 1 + Finsupp.single j 1 = m := tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)))
      conv_rhs => rw [← h₁]
      rw [map_add, Finsupp.degree_single]
    rw [monomialDegree, card_insert_of_notMem hj]
    omega
  · obtain ⟨x, hx, h, rfl⟩ := mem_koszulPart.mp hc
    change koszulCohomologyEquiv R K _ ∈ _
    rw [koszulCohomologyEquiv_cls]
    obtain ⟨y, hy⟩ := modelClass_mem_range (n := n) ⟨_, squarefreePart_mem_modelCocycles h⟩
      fun α ρ h₀ => by
        by_contra hne
        refine h₀ ((squarefreePart_apply R (x α) ρ).trans (hx α (faceExp ρ) ?_))
        rwa [monomialDegree, degree_faceExp]
    rw [← hy]
    exact ⟨_, (ringPull_cohomologyOf R (complementHomotopyEquiv K fun _ : ι => ℂ).toFun n y).symm⟩

/-! ### The multidegree -/

open scoped Classical in
/-- The part of the cohomology of the moment-angle complex for a multidegree. -/
def multidegreePart (R : Type) [CommRing R] (K : PreAbstractSimplicialComplex ι) (a : ι →₀ ℕ) :
    Submodule R (CohomologyRing R (TopCat.of (momentAngleComplex K))) :=
  if a = faceExp a.support then
    cohomologyPart R (resetClosed_momentAngleComplex K) a.support else ⊥

omit [Fintype ι] in
theorem multidegreePart_faceExp (J : Finset ι) : multidegreePart R K (faceExp J) =
    cohomologyPart R (resetClosed_momentAngleComplex K) J := by
  rw [multidegreePart, support_faceExp, ite_eq_left rfl]

omit [Fintype ι] in
theorem multidegreePart_eq_bot {a : ι →₀ ℕ} {i : ι} (h : 2 ≤ a i) :
    multidegreePart R K a = ⊥ := by
  refine ite_eq_right fun h' => ?_
  rw [h', faceExp_apply] at h
  split_ifs at h <;> omega

theorem iSupIndep_multidegreePart : iSupIndep (multidegreePart R K) := by
  intro a
  by_cases h : a = faceExp a.support
  · have h₁ := (isInternal_cohomologyPart (R := R)
      (resetClosed_momentAngleComplex K)).submodule_iSupIndep a.support
    rw [multidegreePart, ite_eq_left h]
    refine h₁.mono_right (iSup₂_le fun b hb => ?_)
    rw [multidegreePart]
    split_ifs with h₂
    · exact le_iSup₂_of_le b.support (fun h₃ => hb (by rw [h₂, h₃, ← h])) le_rfl
    · exact bot_le
  · rw [multidegreePart, ite_eq_right h]
    exact disjoint_bot_left

/-- **The multigrading**: the isomorphism maps the part of the multidegree `a` onto the part of
the cohomology of `Z_K` for the set `J` if `a` is the characteristic function of `J`, and the part
is zero if `a` has an entry at least two (`multidegreePart_faceExp`, `multidegreePart_eq_bot`). -/
theorem map_koszulPart_multidegree (a : ι →₀ ℕ) :
    (koszulPart R K fullExp a).map (koszulCohomologyEquiv R K).toLinearEquiv.toLinearMap =
      multidegreePart R K a := by
  refine map_koszulPart_eq (w' := fullExp) (fun α m j hj hm => fullExp_insert hj hm) _
    iSupIndep_multidegreePart (fun a c hc => ?_) a
  obtain ⟨x, hx, h, rfl⟩ := mem_koszulPart.mp hc
  change koszulCohomologyEquiv R K _ ∈ _
  rw [koszulCohomologyEquiv_cls]
  have hval (α ρ : Finset ι) (h₀ : fullExp α (faceExp ρ) ≠ a) :
      extMap R (squarefreePart ι R) x α ρ = 0 :=
    (squarefreePart_apply R (x α) ρ).trans (hx α (faceExp ρ) h₀)
  by_cases ha : a = faceExp a.support
  · have hs : InStrand a.support (extMap R (squarefreePart ι R) x) := by
      refine fun α ρ hne => hval α ρ fun h' => hne ?_
      ext i
      rw [Finsupp.mem_support_iff, ← h', fullExp, Finsupp.add_apply, faceExp_apply, faceExp_apply,
        mem_union]
      split_ifs <;> simp [*]
    rw [multidegreePart, ite_eq_left ha]
    exact ringPull_mem_cohomologyPart (complementHomotopyEquiv K fun _ : ι => ℂ).toFun
      (fun _ => rfl) (modelClass_mem_cohomologyPart _ hs)
  · have h₀ : modelClass R K ⟨_, squarefreePart_mem_modelCocycles h⟩ = 0 := by
      refine modelClass_eq _ (represents_zero_of_mem fun α ρ _ hd => hval α ρ fun h' => ha ?_)
      have e : a = faceExp (α ∪ ρ) := by
        ext i
        have : i ∈ α → i ∉ ρ := fun h => Finset.disjoint_left.mp hd h
        rw [← h', fullExp, Finsupp.add_apply, faceExp_apply, faceExp_apply, faceExp_apply]
        by_cases h₁ : i ∈ α
        · simp [h₁, this h₁]
        · simp [h₁]
      rw [e, support_faceExp]
    rw [h₀, map_zero]
    exact Submodule.zero_mem _

end TopComb.MomentAngleTor
