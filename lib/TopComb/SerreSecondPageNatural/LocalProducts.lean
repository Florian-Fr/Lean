module

public import TopComb.SerreSecondPageNatural.FilteredProducts
public import TopComb.SerreSecondPageNatural.FilteredMaps
public import TopComb.SerreSecondPageNatural.LocalCochains
import all TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic

/-!
# Cup products with local coefficients

Let `L₁`, `L₂` and `L₃` be systems of local coefficients on a space `Y` and `μ : L₁ ⊗ L₂ → L₃` a
pairing. The product of cochains `c` of degree `p` and `c'` of degree `q` with values in `L₁` and
`L₂` has on a `(p + q)`-simplex `σ` the value `μ(c(σ') ⊗ c'(σ''))`, where `σ'` is the front face,
`σ''` is the back face and the value `c'(σ'')` is transported to the initial vertex of `σ`
(`TopComb.localCup`). It satisfies the Leibniz rule (`TopComb.d_localCup`) and induces the cup
product `Hᵖ(Y; L₁) × H^q(Y; L₂) → H^{p + q}(Y; L₃)` (`TopComb.localCupProduct`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory AlgebraicTopology TauCeti
  TauCeti.LocalCoefficientSystem HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

/-! ### The Leibniz rule for functions on simplices -/

section Functions

variable {B : SSet.{0}} {M N L : ModuleCat.{0} k}

/-- The product of functions on simplices with values in modules, for a bilinear map, by front and
back faces. -/
def bilinearProduct (β : M →ₗ[k] N →ₗ[k] L) {p q n : ℕ} (h : p + q = n) (a : B _⦋p⦌ → M)
    (b : B _⦋q⦌ → N) : B _⦋n⦌ → L := fun σ ↦
  β (a (simplexFront p (by omega) σ)) (b (simplexBack p q h.le σ))

/-- **The Leibniz rule** for the product of functions with values in modules. -/
theorem moduleCobd_bilinearProduct (β : M →ₗ[k] N →ₗ[k] L) {p q n : ℕ} (h : p + q = n)
    (a : B _⦋p⦌ → M) (b : B _⦋q⦌ → N) :
    moduleCobd B L n (bilinearProduct β h a b) =
      bilinearProduct β (by omega : p + 1 + q = n + 1) (moduleCobd B M p a) b +
        (-1 : ℤ) ^ p •
          bilinearProduct β (by omega : p + (q + 1) = n + 1) a (moduleCobd B N q b) := by
  funext σ
  subst h
  let u := a (simplexFront p (by omega) σ)
  let v := b (simplexBack (p + 1) q (by omega) σ)
  have h₁ (i : Fin (p + 1)) (j : Fin (p + q + 2)) (hij : (j : ℕ) = i) :
      bilinearProduct β rfl a b (B.δ j σ) =
        β (a (B.δ i.castSucc (simplexFront (p + 1) (by omega) σ))) v := by
    refine congrArg₂ (fun x y ↦ β (a x) (b y)) (map_map_eq ?_ σ) (map_map_eq_map ?_ σ)
    · exact (SimplexCategory.δ_comp_subinterval_zero i.castSucc j (by simp [hij]) (by omega)).symm
    · exact SimplexCategory.subinterval_comp_δ_of_le j (by omega) (by omega)
  have h₂ (i : Fin (q + 1)) (j : Fin (p + q + 2)) (hij : (j : ℕ) = p + 1 + i) :
      bilinearProduct β rfl a b (B.δ j σ) =
        β u (b (B.δ i.succ (simplexBack p (q + 1) (by omega) σ))) := by
    refine congrArg₂ (fun x y ↦ β (a x) (b y)) (map_map_eq_map ?_ σ) (map_map_eq ?_ σ)
    · exact SimplexCategory.subinterval_zero_comp_δ_of_lt j (by omega) (by omega)
    · exact (SimplexCategory.δ_succ_comp_subinterval i j hij.symm (by omega)).symm
  have h₃ : a (B.δ (Fin.last (p + 1)) (simplexFront (p + 1) (by omega) σ)) = u :=
    congrArg a (map_map_eq_map (SimplexCategory.δ_last_comp_subinterval_zero (by omega)) σ)
  have h₄ : b (B.δ 0 (simplexBack p (q + 1) (by omega) σ)) = v :=
    congrArg b (map_map_eq_map (SimplexCategory.δ_zero_comp_subinterval (by omega)) σ)
  have e : p + 1 + (q + 1) = p + q + 2 := by omega
  have hl : moduleCobd B L (p + q) (bilinearProduct β rfl a b) σ =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
          β (a (B.δ i.castSucc (simplexFront (p + 1) (by omega) σ))) v +
        ∑ i : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + i : ℕ) •
          β u (b (B.δ i.succ (simplexBack p (q + 1) (by omega) σ))) := by
    rw [moduleCobd_apply, ← (finCongr e).sum_comp, Fin.sum_univ_add]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [h₁ i _ rfl]
      rfl
    · rw [h₂ i _ rfl]
      rfl
  have hr₁ : bilinearProduct β (by omega : p + 1 + q = p + q + 1) (moduleCobd B M p a) b σ =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
          β (a (B.δ i.castSucc (simplexFront (p + 1) (by omega) σ))) v +
        (-1 : ℤ) ^ (p + 1) • β u v := by
    change β (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      a (B.δ i (simplexFront (p + 1) (by omega) σ))) v = _
    rw [Fin.sum_univ_castSucc, h₃, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
      map_zsmul, LinearMap.smul_apply]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [map_zsmul, LinearMap.smul_apply]
    rfl
  have hr₂ : bilinearProduct β (by omega : p + (q + 1) = p + q + 1) a (moduleCobd B N q b) σ =
      β u v + ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i + 1 : ℕ) •
        β u (b (B.δ i.succ (simplexBack p (q + 1) (by omega) σ))) := by
    change β u (∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
      b (B.δ i (simplexBack p (q + 1) (by omega) σ))) = _
    rw [Fin.sum_univ_succ, h₄, map_add, Fin.val_zero, pow_zero, one_smul, map_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ ↦ map_zsmul _ _ _)
  rw [hl, Pi.add_apply, Pi.smul_apply, hr₁, hr₂, smul_add, Finset.smul_sum, pow_succ, mul_neg_one,
    neg_smul]
  have h₅ (s t w : L) : s + t = s + -w + (w + t) := by abel
  refine Eq.trans (congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ ↦ ?_)) (h₅ _ _ _)
  rw [smul_smul, ← pow_add]
  congr 2
  omega

end Functions

variable {Y : TopCat.{0}}

/-! ### Restriction to a simplex -/

section Restriction

variable (L : LocalCoefficientSystem.{0, 0, 0} k Y)

/-- The value of a cochain on a face `α` of a simplex `σ`, transported to the initial vertex of
`σ`. -/
def localFace {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    (cochainComplex L).X m →ₗ[k] L.obj (initialVertex σ) :=
  (L.map (inv (vertexTransport α.op σ))).hom ∘ₗ
    cochainComplexEval L m ((TopCat.toSSet.obj Y).map α.op σ)

theorem localFace_apply {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    (c : (cochainComplex L).X m) : localFace L α σ c =
      L.map (inv (vertexTransport α.op σ))
        (cochainComplexEval L m ((TopCat.toSSet.obj Y).map α.op σ) c) := rfl

theorem localFace_eq_zero {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    {c : (cochainComplex L).X m}
    (h : cochainComplexEval L m ((TopCat.toSSet.obj Y).map α.op σ) c = 0) :
    localFace L α σ c = 0 := by
  rw [localFace_apply, h, map_zero]

private theorem localFace_eq {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    (c : (cochainComplex L).X m) :
    localFace L α σ c = cochainsEval L σ ((cochains L).map α (show (cochains L).obj ⦋m⦌ from c)) :=
  rfl

theorem localFace_id {n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (c : (cochainComplex L).X n) :
    localFace L (𝟙 _) σ c = cochainComplexEval L n σ c := by
  rw [localFace_eq, (cochains L).map_id]
  rfl

theorem localFace_comp {l m n : ℕ} (γ : ⦋l⦌ ⟶ ⦋m⦌) (α : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (c : (cochainComplex L).X l) :
    L.map (inv (vertexTransport α.op σ))
        (localFace L γ ((TopCat.toSSet.obj Y).map α.op σ) c) = localFace L (γ ≫ α) σ c := by
  rw [localFace_eq, localFace_eq, (cochains L).map_comp]
  rfl

/-- The coboundary in terms of the values on the faces of a simplex. -/
theorem localFace_d {m n : ℕ} (α : ⦋m + 1⦌ ⟶ ⦋n⦌) (σ : (TopCat.toSSet.obj Y) _⦋n⦌)
    (c : (cochainComplex L).X m) : localFace L α σ ((cochainComplex L).d m (m + 1) c) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • localFace L (SimplexCategory.δ i ≫ α) σ c := by
  rw [localFace_apply, cochainComplex_d_eval, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (map_zsmul _ _ _).trans (congrArg _ ?_)
  exact localFace_comp L (SimplexCategory.δ i) α σ c

/-- The restriction of a cochain to a simplex `σ`: the values on the faces of `σ`, transported to
the initial vertex of `σ`. -/
def localRestrict {m n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (c : (cochainComplex L).X m) :
    (Δ[n] : SSet.{0}) _⦋m⦌ → L.obj (initialVertex σ) := fun α ↦
  localFace L (SSet.stdSimplex.objEquiv α) σ c

theorem localRestrict_d {m n : ℕ} (σ : (TopCat.toSSet.obj Y) _⦋n⦌) (c : (cochainComplex L).X m) :
    localRestrict L σ ((cochainComplex L).d m (m + 1) c) =
      moduleCobd _ _ m (localRestrict L σ c) :=
  funext fun α ↦ localFace_d L (SSet.stdSimplex.objEquiv α) σ c

end Restriction

/-! ### The product of cochains -/

variable {L₁ L₂ L₃ : LocalCoefficientSystem.{0, 0, 0} k Y} (μ : L₁ ⊗ L₂ ⟶ L₃)

/-- The bilinear map of the fibres given by a pairing of systems of local coefficients. -/
def fibrePairing (x : FundamentalGroupoid Y) : L₁.obj x →ₗ[k] L₂.obj x →ₗ[k] L₃.obj x :=
  (TensorProduct.mk k (L₁.obj x) (L₂.obj x)).compr₂ (μ.app x).hom

theorem fibrePairing_apply (x : FundamentalGroupoid Y) (u : L₁.obj x) (v : L₂.obj x) :
    fibrePairing μ x u v = μ.app x (u ⊗ₜ[k] v) := rfl

theorem map_fibrePairing {x y : FundamentalGroupoid Y} (γ : x ⟶ y) (u : L₁.obj x) (v : L₂.obj x) :
    L₃.map γ (fibrePairing μ x u v) = fibrePairing μ y (L₁.map γ u) (L₂.map γ v) :=
  (ConcreteCategory.congr_hom (μ.naturality γ) (u ⊗ₜ[k] v)).symm

/-- **The product of cochains** with values in systems of local coefficients, for a pairing of the
coefficients: the value on `σ` is the product of the values on the front face and on the back face
of `σ`, transported to the initial vertex of `σ`. -/
def localCup {p q n : ℕ} (h : p + q = n) :
    (cochainComplex L₁).X p →ₗ[k] (cochainComplex L₂).X q →ₗ[k] (cochainComplex L₃).X n :=
  LinearMap.mk₂ k (fun c c' ↦ (cochainComplexXIso L₃ n).inv fun σ ↦
      fibrePairing μ (initialVertex σ)
        (localFace L₁ (SimplexCategory.subinterval 0 p (by omega)) σ c)
        (localFace L₂ (SimplexCategory.subinterval p q h.le) σ c'))
    (fun c₁ c₂ c' ↦ (congrArg _ (funext fun σ ↦ by
      rw [map_add, map_add, LinearMap.add_apply]; rfl)).trans
        (map_add (cochainComplexXIso L₃ n).inv.hom _ _))
    (fun r c c' ↦ (congrArg _ (funext fun σ ↦ by
      rw [map_smul, map_smul, LinearMap.smul_apply]; rfl)).trans
        (map_smul (cochainComplexXIso L₃ n).inv.hom r _))
    (fun c c₁ c₂ ↦ (congrArg _ (funext fun σ ↦ by rw [map_add, map_add]; rfl)).trans
      (map_add (cochainComplexXIso L₃ n).inv.hom _ _))
    (fun r c c' ↦ (congrArg _ (funext fun σ ↦ by rw [map_smul, map_smul]; rfl)).trans
      (map_smul (cochainComplexXIso L₃ n).inv.hom r _))

theorem cochainComplexEval_localCup {p q n : ℕ} (h : p + q = n) (c : (cochainComplex L₁).X p)
    (c' : (cochainComplex L₂).X q) (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    cochainComplexEval L₃ n σ (localCup μ h c c') = fibrePairing μ (initialVertex σ)
      (localFace L₁ (SimplexCategory.subinterval 0 p (by omega)) σ c)
      (localFace L₂ (SimplexCategory.subinterval p q h.le) σ c') :=
  cochainComplexXIso_inv_eval L₃ n _ σ

theorem localRestrict_localCup {p q n N : ℕ} (h : p + q = n) (c : (cochainComplex L₁).X p)
    (c' : (cochainComplex L₂).X q) (σ : (TopCat.toSSet.obj Y) _⦋N⦌) :
    localRestrict L₃ σ (localCup μ h c c') = bilinearProduct (fibrePairing μ (initialVertex σ)) h
      (localRestrict L₁ σ c) (localRestrict L₂ σ c') := by
  funext α
  refine (localFace_apply L₃ _ σ _).trans ((congrArg _
    (cochainComplexEval_localCup μ h c c' _)).trans ((map_fibrePairing μ _ _ _).trans ?_))
  exact congrArg₂ (fun u v ↦ fibrePairing μ (initialVertex σ) u v) (localFace_comp L₁ _ _ σ c)
    (localFace_comp L₂ _ _ σ c')

/-- **The Leibniz rule** `d (c ⌣ c') = d c ⌣ c' + (-1)ᵖ c ⌣ d c'`. -/
theorem d_localCup {p q n : ℕ} (h : p + q = n) (c : (cochainComplex L₁).X p)
    (c' : (cochainComplex L₂).X q) :
    (cochainComplex L₃).d n (n + 1) (localCup μ h c c') =
      localCup μ (by omega : p + 1 + q = n + 1) ((cochainComplex L₁).d p (p + 1) c) c' +
        (-1 : ℤ) ^ p •
          localCup μ (by omega : p + (q + 1) = n + 1) c ((cochainComplex L₂).d q (q + 1) c') := by
  refine cochainComplex_ext L₃ fun σ ↦ ?_
  let ι : (Δ[n + 1] : SSet.{0}) _⦋n + 1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have hι (x : (cochainComplex L₃).X (n + 1)) :
      cochainComplexEval L₃ (n + 1) σ x = localRestrict L₃ σ x ι := (localFace_id L₃ σ x).symm
  rw [map_add, map_zsmul, hι, hι, hι, localRestrict_d, localRestrict_localCup,
    localRestrict_localCup, localRestrict_localCup, moduleCobd_bilinearProduct, localRestrict_d,
    localRestrict_d]
  rfl

/-- The product of normalized cochains is normalized. -/
theorem isNormalizedLocal_localCup {p q n : ℕ} (h : p + q = n) {c : (cochainComplex L₁).X p}
    (hc : IsNormalizedLocal L₁ c) {c' : (cochainComplex L₂).X q} (hc' : IsNormalizedLocal L₂ c') :
    IsNormalizedLocal L₃ (localCup μ h c c') := by
  intro σ hσ
  rw [cochainComplexEval_localCup]
  rcases simplexFront_or_simplexBack_mem_skeleton (p := p) (p' := q) h.ge h
    (mem_skeleton_of_degenerate hσ) with h₁ | h₁
  · have h₂ : localFace L₁ (SimplexCategory.subinterval 0 p (by omega)) σ c = 0 :=
      localFace_eq_zero L₁ _ σ (hc _ (degenerate_of_mem_skeleton h₁))
    rw [h₂, map_zero, LinearMap.zero_apply]
  · have h₂ : localFace L₂ (SimplexCategory.subinterval p q h.le) σ c' = 0 :=
      localFace_eq_zero L₂ _ σ (hc' _ (degenerate_of_mem_skeleton h₁))
    rw [h₂, map_zero]

/-! ### The product in cohomology -/

theorem d_localCup_eq_zero {p q n : ℕ} (h : p + q = n) {c : (cochainComplex L₁).X p}
    (hc : (cochainComplex L₁).d p (p + 1) c = 0) {c' : (cochainComplex L₂).X q}
    (hc' : (cochainComplex L₂).d q (q + 1) c' = 0) :
    (cochainComplex L₃).d n (n + 1) (localCup μ h c c') = 0 := by
  rw [d_localCup, hc, hc', map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- The class of the product of two cocycles, as a bilinear map. -/
def cocycleLocalCup {p q n : ℕ} (h : p + q = n) :
    LinearMap.ker ((cochainComplex L₁).d p (p + 1)).hom →ₗ[k]
      LinearMap.ker ((cochainComplex L₂).d q (q + 1)).hom →ₗ[k] cohomology L₃ n :=
  LinearMap.mk₂ k (fun c c' ↦ kerClass (localCup μ h c.1 c'.1) (d_localCup_eq_zero μ h c.2 c'.2))
    (fun c₁ c₂ c' ↦ (kerClass_congr (by
      rw [Submodule.coe_add, map_add, LinearMap.add_apply]) _).trans (kerClass_add _ _
        (by rw [map_add, d_localCup_eq_zero μ h c₁.2 c'.2, d_localCup_eq_zero μ h c₂.2 c'.2,
          add_zero])))
    (fun r c c' ↦ (kerClass_congr (by
      rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply]) _).trans (kerClass_smul r _
        (by rw [map_smul, d_localCup_eq_zero μ h c.2 c'.2, smul_zero])))
    (fun c c₁ c₂ ↦ (kerClass_congr (by rw [Submodule.coe_add, map_add]) _).trans (kerClass_add _ _
        (by rw [map_add, d_localCup_eq_zero μ h c.2 c₁.2, d_localCup_eq_zero μ h c.2 c₂.2,
          add_zero])))
    (fun r c c' ↦ (kerClass_congr (by rw [Submodule.coe_smul, map_smul]) _).trans (kerClass_smul r _
        (by rw [map_smul, d_localCup_eq_zero μ h c.2 c'.2, smul_zero])))

/-- **The cup product with local coefficients** `Hᵖ(Y; L₁) × H^q(Y; L₂) → H^{p + q}(Y; L₃)` for a
pairing `μ : L₁ ⊗ L₂ → L₃`. -/
def localCupProduct {p q n : ℕ} (h : p + q = n) :
    cohomology L₁ p →ₗ[k] cohomology L₂ q →ₗ[k] cohomology L₃ n :=
  bilinearDesc ((cochainComplex L₁).moduleCatKerHomologyClass (CochainComplex.next ℕ p))
    ((cochainComplex L₁).moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ p))
    ((cochainComplex L₂).moduleCatKerHomologyClass (CochainComplex.next ℕ q))
    ((cochainComplex L₂).moduleCatKerHomologyClass_surjective (CochainComplex.next ℕ q))
    (cocycleLocalCup μ h)
    (fun c c' hc ↦ by
      obtain ⟨w, hw⟩ :=
        (kerClass_eq_zero_iff _ _).1 ((moduleCatKerHomologyClass_eq c).symm.trans hc)
      refine (kerClass_eq_zero_iff _ _).2 ?_
      cases p with
      | zero =>
        rw [(cochainComplex L₁).shape _ _ (by simp)] at hw
        have hw' : c.1 = 0 := hw.symm
        exact ⟨0, by rw [map_zero, hw', map_zero, LinearMap.zero_apply]⟩
      | succ p =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
        refine ⟨localCup μ (by omega : p + q = m) w c'.1, ?_⟩
        refine (d_localCup μ _ w c'.1).trans ?_
        rw [show (cochainComplex L₂).d q (q + 1) c'.1 = 0 from c'.2, map_zero, smul_zero, add_zero]
        exact congrArg (fun x ↦ localCup μ h x c'.1) hw)
    (fun c c' hc' ↦ by
      obtain ⟨w, hw⟩ :=
        (kerClass_eq_zero_iff _ _).1 ((moduleCatKerHomologyClass_eq c').symm.trans hc')
      refine (kerClass_eq_zero_iff _ _).2 ?_
      cases q with
      | zero =>
        rw [(cochainComplex L₂).shape _ _ (by simp)] at hw
        have hw' : c'.1 = 0 := hw.symm
        exact ⟨0, by rw [map_zero, hw', map_zero]⟩
      | succ q =>
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
        refine ⟨(-1 : ℤ) ^ p • localCup μ (by omega : p + q = m) c.1 w, ?_⟩
        refine (map_zsmul _ _ _).trans ((congrArg _ (d_localCup μ _ c.1 w)).trans ?_)
        rw [show (cochainComplex L₁).d p (p + 1) c.1 = 0 from c.2, map_zero, LinearMap.zero_apply,
          zero_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
        exact congrArg (localCup μ h c.1) hw)

/-- The product of the classes of two cocycles is the class of their product. -/
theorem localCupProduct_kerClass {p q n : ℕ} (h : p + q = n) (c : (cochainComplex L₁).X p)
    (hc : (cochainComplex L₁).d p (p + 1) c = 0) (c' : (cochainComplex L₂).X q)
    (hc' : (cochainComplex L₂).d q (q + 1) c' = 0) :
    localCupProduct μ h (kerClass c hc) (kerClass c' hc') =
      kerClass (localCup μ h c c') (d_localCup_eq_zero μ h hc hc') := by
  rw [← moduleCatKerHomologyClass_eq ⟨c, hc⟩, ← moduleCatKerHomologyClass_eq ⟨c', hc'⟩]
  exact bilinearDesc_apply (β := cocycleLocalCup μ h) _ _

/-- The product of normalized cocycles. -/
def localCocyclesCup {p q n : ℕ} (h : p + q = n) (c : localCocycles L₁ p)
    (c' : localCocycles L₂ q) : localCocycles L₃ n :=
  ⟨localCup μ h c.1 c'.1, isNormalizedLocal_localCup μ h c.2.1 c'.2.1,
    d_localCup_eq_zero μ h c.2.2 c'.2.2⟩

theorem localCupProduct_localClass {p q n : ℕ} (h : p + q = n) (c : localCocycles L₁ p)
    (c' : localCocycles L₂ q) : localCupProduct μ h (localClass L₁ p c) (localClass L₂ q c') =
      localClass L₃ n (localCocyclesCup μ h c c') :=
  localCupProduct_kerClass μ h _ _ _ _

end TopComb
