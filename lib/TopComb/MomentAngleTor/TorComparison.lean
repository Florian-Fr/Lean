module

public import TopComb.MomentAngleTor.Grading
public import TopComb.MonomialIdeals.KoszulTor

/-!
# The cohomology of the Koszul algebra and `Tor`

The Koszul algebra of the face ring `R[K]` is graded by the number of the exterior generators. The
part of its cohomology for `i` generators is `Tor_i(R[K], R)` over the polynomial ring
`R[v i : i ∈ ι]`. The product of the Koszul algebra defines the product of
`Tor(R[K], R) = ⨁ i, Tor_i(R[K], R)`.

## Main definitions and statements

* `TopComb.MomentAngleTor.isInternal_koszulPart`: the cohomology of the Koszul algebra is the direct
  sum of its parts for a weight that the differential respects.
* `TopComb.MomentAngleTor.koszulHomologyEquivPart`: the comparison with the Koszul homology.
* `TopComb.MomentAngleTor.torEquivKoszulPart`: the comparison with `Tor`.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finset TopComb.FaceRing TopComb.SetChain TopComb.MonomialIdeals
  PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

/-! ### The sum of the parts is direct -/

section Internal

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {R : Type*} [CommRing R]
  {K : PreAbstractSimplicialComplex ι} {κ : Type*}

variable (R K) in
theorem iSupIndep_koszulPart {w : Finset ι → (ι →₀ ℕ) → κ} {t : κ → κ} (ht : Function.Injective t)
    (hw : ∀ α m, ∀ j ∉ α, j ∈ m.support → w (insert j α) (m - Finsupp.single j 1) = t (w α m)) :
    iSupIndep (koszulPart R K w) := by
  classical
  have key (s : Finset κ) (v : κ → (faceKoszulDG R K).Cohomology)
      (hv : ∀ k, v k ∈ koszulPart R K w k) (h : ∑ k ∈ s, v k = 0) (k : κ) (hk : k ∈ s) :
      v k = 0 := by
    choose x hx hd hxv using fun k => mem_koszulPart.mp (hv k)
    have hsum : ∑ k ∈ s, polyToFace R K (x k) = polyToFace R K (∑ k ∈ s, x k) :=
      (map_sum (polyToFace R K) x s).symm
    have hmem : ∑ k ∈ s, polyToFace R K (x k) ∈ (faceKoszulDG R K).cocycles :=
      Subalgebra.sum_mem _ fun k _ => hd k
    rw [← funext hxv, (faceKoszulDG R K).sum_cls s _ hd hmem, DGData.cls_eq_zero_iff] at h
    obtain ⟨g, hg⟩ := h
    obtain ⟨z, rfl⟩ := polyToFace_surjective R K g
    have hz : ∀ α, ∀ m : ι →₀ ℕ, m.support ∈ augFaces K →
        coefD (coefs R z) α m = ∑ k ∈ s, coefs R (x k) α m := by
      have h₁ : polyToFace R K (koszulD MvPolynomial.X z - ∑ k ∈ s, x k) = 0 := by
        rw [map_sub, polyToFace_koszulD, hg, ← hsum]
        exact sub_self _
      intro α m hm
      have h₂ := polyToFace_eq_zero_iff.mp h₁ α m hm
      have h₃ : coefs R (koszulD MvPolynomial.X z - ∑ k ∈ s, x k) α m =
          coefs R (koszulD MvPolynomial.X z) α m - ∑ k ∈ s, coefs R (x k) α m := by
        refine (MvPolynomial.coeff_sub ι m _ _).trans (congrArg (_ - ·) ?_)
        rw [TwistedAlgebra.sum_apply]
        exact MvPolynomial.coeff_sum _ _ _
      rw [h₃, sub_eq_zero, coefs_koszulD] at h₂
      exact h₂
    obtain ⟨y, hy⟩ := exists_select z fun α m => w α m = t k
    rw [← hxv k, DGData.cls_eq_zero_iff]
    refine ⟨polyToFace R K y, ?_⟩
    change _ = polyToFace R K (x k)
    rw [← polyToFace_koszulD, ← sub_eq_zero, ← map_sub, polyToFace_eq_zero_iff]
    intro α m hm
    have h₃ : coefs R (koszulD MvPolynomial.X y - x k) α m =
        coefD (coefs R y) α m - coefs R (x k) α m := by
      rw [← coefs_koszulD]
      exact MvPolynomial.coeff_sub ι m _ _
    rw [h₃, sub_eq_zero]
    by_cases hwk : w α m = k
    · have h₄ : coefD (coefs R y) α m = coefD (coefs R z) α m := by
        refine sum_congr rfl fun j hj => ?_
        split_ifs with hjm
        · rw [hy, ite_eq_left (by rw [hw α m j (mem_compl.mp hj) hjm, hwk])]
        · rfl
      rw [h₄, hz α m hm, sum_eq_single k (fun l _ hl => hx l α m fun h => hl (h.symm.trans hwk))
        fun h => absurd hk h]
    · rw [hx k α m hwk]
      refine sum_eq_zero fun j hj => ?_
      split_ifs with hjm
      · rw [hy, ite_eq_right, mul_zero]
        rw [hw α m j (mem_compl.mp hj) hjm]
        exact fun h => hwk (ht h)
      · rfl
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s v hv h k hk => ?_
  have := key s (fun k => if k ∈ s then v k else 0) (fun k => ?_)
    ((sum_congr rfl fun k hk => ite_eq_left hk).trans h) k hk
  · rwa [ite_eq_left hk] at this
  · split_ifs with h
    · exact hv k h
    · exact Submodule.zero_mem _

variable (R K) in
/-- **The cohomology of the Koszul algebra is the direct sum of its parts** for a weight of the
monomials that the differential respects, for example the number of the exterior generators, the
multidegree, or the pair of both. -/
theorem isInternal_koszulPart [DecidableEq κ] {w : Finset ι → (ι →₀ ℕ) → κ} {t : κ → κ}
    (ht : Function.Injective t)
    (hw : ∀ α m, ∀ j ∉ α, j ∈ m.support → w (insert j α) (m - Finsupp.single j 1) = t (w α m)) :
    DirectSum.IsInternal (koszulPart R K w) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_koszulPart R K ht hw) (eq_top_iff.mpr fun c _ => ?_)
  obtain ⟨v, hv, s₀, hs₀⟩ := exists_koszulPart_sum (w' := fun α m => t (w α m)) hw c
  rw [← hs₀ s₀ subset_rfl]
  exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k (hv k)

end Internal

/-! ### The comparison with the Koszul homology -/

section Homology

variable {ι : Type*} [LinearOrder ι] [Fintype ι] (R : Type*) [CommRing R]
  (K : PreAbstractSimplicialComplex ι)

/-- The number of the exterior generators of the monomial `u α * v ^ m`. -/
def exteriorDegree (α : Finset ι) (_ : ι →₀ ℕ) : ℕ := #α

/-- The cohomology of the Koszul algebra is the direct sum of the parts for the numbers of the
exterior generators. -/
theorem isInternal_koszulPart_exteriorDegree :
    DirectSum.IsInternal (koszulPart R K exteriorDegree) :=
  isInternal_koszulPart R K (t := Nat.succ) Nat.succ_injective
    fun _ _ _ hj _ => card_insert_of_notMem hj

variable {R K}

omit [LinearOrder ι] [Fintype ι] in
theorem smul_eq_stanleyReisnerMk_mul (p : MvPolynomial ι R) (b : K.StanleyReisnerRing R) :
    p • b = MvPolynomial.stanleyReisnerMk R K.faceIdeal p * b := by
  rw [MvPolynomial.stanleyReisnerMk_def]
  exact Algebra.smul_def p b

theorem koszulBoundary_eq_d (f : Finset ι → K.StanleyReisnerRing R) :
    koszulBoundary (MvPolynomial.X : ι → MvPolynomial ι R) (K.StanleyReisnerRing R) f =
      (faceKoszulDG R K).d f := by
  funext τ
  rw [koszulBoundary_apply]
  refine sum_congr rfl fun v hv => ?_
  have h : sgn (MvPolynomial ι R) (insert v τ) v = low (MvPolynomial ι R) v τ := by
    rw [sgn, low, pos, filter_insert, ite_eq_right (lt_irrefl v)]
  have h' : MvPolynomial.stanleyReisnerMk R K.faceIdeal (low (MvPolynomial ι R) v τ) =
      low (K.StanleyReisnerRing R) v τ := by rw [low, map_pow, map_neg, map_one, low]
  rw [h, mul_smul, smul_eq_stanleyReisnerMk_mul, smul_eq_stanleyReisnerMk_mul, h']

theorem mem_koszulPart_exteriorDegree {i : ℕ} {c : (faceKoszulDG R K).Cohomology} :
    c ∈ koszulPart R K exteriorDegree i ↔ ∃ f ∈ koszulCycles (MvPolynomial.X : ι →
      MvPolynomial ι R) (K.StanleyReisnerRing R) i, ∃ h : f ∈ (faceKoszulDG R K).cocycles,
        (faceKoszulDG R K).cls ⟨f, h⟩ = c := by
  rw [mem_koszulPart]
  constructor
  · rintro ⟨x, hx, h, rfl⟩
    refine ⟨_, ⟨fun τ hτ => ?_, ?_⟩, h, rfl⟩
    · have : x τ = 0 := MvPolynomial.ext _ _ fun m => hx τ m hτ
      change MvPolynomial.stanleyReisnerMk R K.faceIdeal (x τ) = 0
      rw [this, map_zero]
    · exact (koszulBoundary_eq_d _).trans h
  · rintro ⟨f, ⟨hf, -⟩, h, rfl⟩
    classical
    choose p hp using fun τ => MvPolynomial.stanleyReisnerMk_surjective R K.faceIdeal (f τ)
    have hx : polyToFace R K (fun τ => if #τ = i then p τ else 0) = f := by
      funext τ
      change MvPolynomial.stanleyReisnerMk R K.faceIdeal (if #τ = i then p τ else 0) = f τ
      split_ifs with hτ
      · exact hp τ
      · rw [map_zero, hf τ hτ]
    refine ⟨_, fun τ m hτ => ?_, hx.symm ▸ h, congrArg _ (Subtype.ext hx)⟩
    have : (if #τ = i then p τ else 0) = 0 := ite_eq_right hτ
    change (if #τ = i then p τ else 0 : MvPolynomial ι R).coeff m = 0
    rw [this]
    rfl

variable (R K) in
/-- The class of a Koszul cycle. -/
def koszulCyclesClass (i : ℕ) : koszulCycles (MvPolynomial.X : ι → MvPolynomial ι R)
    (K.StanleyReisnerRing R) i →ₗ[R] koszulPart R K exteriorDegree i where
  toFun f := ⟨(faceKoszulDG R K).cls ⟨f.1, (koszulBoundary_eq_d f.1).symm.trans f.2.2⟩,
    mem_koszulPart_exteriorDegree.mpr ⟨f.1, f.2, _, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem koszulCyclesClass_eq_zero_iff {i : ℕ} (f : koszulCycles (MvPolynomial.X : ι →
    MvPolynomial ι R) (K.StanleyReisnerRing R) i) : koszulCyclesClass R K i f = 0 ↔
      f.1 ∈ koszulBoundaries (MvPolynomial.X : ι → MvPolynomial ι R)
        (K.StanleyReisnerRing R) i := by
  rw [← Subtype.coe_inj]
  refine ((faceKoszulDG R K).cls_eq_zero_iff _).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun τ => if #τ = i + 1 then g τ else 0, fun τ hτ => ite_eq_right hτ, ?_⟩
    funext τ
    have h₁ := congrFun ((koszulBoundary_eq_d g).trans hg) τ
    have h₂ := (koszulBoundary_apply (MvPolynomial.X : ι → MvPolynomial ι R) (M :=
      K.StanleyReisnerRing R) g τ).symm.trans h₁
    rw [koszulBoundary_apply]
    by_cases hτ : #τ = i
    · refine Eq.trans ?_ h₂
      refine sum_congr rfl fun v hv => congrArg _ (ite_eq_left ?_)
      rw [card_insert_of_notMem (mem_compl.mp hv), hτ]
    · rw [f.2.1 τ hτ]
      refine sum_eq_zero fun v hv => ?_
      rw [ite_eq_right, smul_zero]
      rw [card_insert_of_notMem (mem_compl.mp hv)]
      omega
  · rintro ⟨g, -, hg⟩
    exact ⟨g, (koszulBoundary_eq_d g).symm.trans hg⟩

variable (R K) in
/-- **The Koszul homology of the face ring** in the degree `i` is the part of the cohomology of the
Koszul algebra for `i` exterior generators. -/
def koszulHomologyEquivPart (i : ℕ) : koszulHomology (MvPolynomial.X : ι → MvPolynomial ι R)
    (K.StanleyReisnerRing R) i ≃ₗ[R] koszulPart R K exteriorDegree i :=
  (Submodule.Quotient.restrictScalarsEquiv R _).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (by
      ext f
      exact (koszulCyclesClass_eq_zero_iff f).symm)).trans
      ((koszulCyclesClass R K i).quotKerEquivOfSurjective fun ⟨c, hc⟩ => by
        obtain ⟨f, hf, _, h⟩ := mem_koszulPart_exteriorDegree.mp hc
        exact ⟨⟨f, hf⟩, Subtype.ext h⟩)

end Homology

/-! ### The comparison with `Tor` -/

variable (R : Type) [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]
  (K : PreAbstractSimplicialComplex ι)

/-- The group `Tor_i(R[K], R)` over the polynomial ring `R[v i : i ∈ ι]`. -/
abbrev FaceTor (i : ℕ) : Type :=
  ((Tor (ModuleCat.{0} (MvPolynomial ι R)) i).obj (ModuleCat.of _ (K.StanleyReisnerRing R))).obj
    (ModuleCat.of _ (MvPolynomial ι R ⧸ Ideal.span
      (Set.range (MvPolynomial.X : ι → MvPolynomial ι R))))

/-- **`Tor` and the Koszul algebra**: the group `Tor_i(R[K], R)` over the polynomial ring is the
part of the cohomology of the Koszul algebra for `i` exterior generators. -/
def torEquivKoszulPart (i : ℕ) : FaceTor R K i ≃+ koszulPart R K exteriorDegree i :=
  (torEquivKoszulHomologyX.{0} (ι := ι) R (K.StanleyReisnerRing R) i).toAddEquiv.trans
    (koszulHomologyEquivPart R K i).toAddEquiv

/-- The comparison with `Tor` is linear over the coefficients. -/
theorem torEquivKoszulPart_smul (i : ℕ) (r : R) (x : FaceTor R K i) :
    torEquivKoszulPart R K i ((MvPolynomial.C r : MvPolynomial ι R) • x) =
      r • torEquivKoszulPart R K i x := by
  let e := torEquivKoszulHomologyX.{0} (ι := ι) R (K.StanleyReisnerRing R) i
  have h : e ((MvPolynomial.C r : MvPolynomial ι R) • x) = r • e x :=
    (map_smul e _ x).trans (by rw [← MvPolynomial.algebraMap_eq, algebraMap_smul])
  exact (congrArg (koszulHomologyEquivPart R K i) h).trans (map_smul _ r (e x))

end TopComb.MomentAngleTor
