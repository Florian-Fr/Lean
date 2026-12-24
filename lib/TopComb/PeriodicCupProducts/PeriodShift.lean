module

public import TopComb.PeriodicCupProducts.EquivariantCup
public import TopComb.Cohomology.PeriodicExtensions.YonedaClass

/-!
# The product with the class of a spherical complex

Let `E` be a contractible free `G`-space and let `K` be an oriented spherical complex of projective
representations. The class of `K` is represented by a cocycle `e : Sₙ₊₁(E) → ℤ`, which is obtained
from the augmentation by successive connecting maps. By the Leibniz rule the product `φ ∪ e` is, up
to a sign, obtained from the cocycle `φ` by successive connecting maps. All of these are bijective
in Tate cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti TopComb.SpherePeriod
  TopComb.PeriodicExtensions

namespace TopComb.PeriodicCup

variable {E : TopCat.{0}} {G : Type} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  [IsCancelSMul G E] [ContractibleSpace E] {M N : Rep.{0} ℤ G} {p q : ℕ}

local notation "Z" => Rep.trivial ℤ G ℤ

variable (E G) in
/-- The singular chains of a contractible free `G`-space as a resolution. -/
abbrev res : ProjectiveResolution Z := singularChainsResolution ℤ E G

theorem comp_comp_eq_zero {C : Type*} [Category* C] [HasZeroMorphisms C] {T U V W : C}
    {f : T ⟶ U} {g : U ⟶ V} (h : f ≫ g = 0) (k : V ⟶ W) : f ≫ g ≫ k = 0 := by
  rw [reassoc_of% h, zero_comp]

/-- The product of an integral cocycle and a cocycle is a cocycle. -/
theorem d_cup_eq_zero (φ : (res E G).complex.X p ⟶ Z) (hφ : (res E G).complex.d (p + 1) p ≫ φ = 0)
    (ψ : (res E G).complex.X q ⟶ M) (hψ : (res E G).complex.d (q + 1) q ≫ ψ = 0) :
    (res E G).complex.d (p + q + 1) (p + q) ≫ cup (E := E) rfl φ ψ = 0 := by
  have h₁ := d_cup (E := E) (n := p + q) rfl φ hφ ψ
  have h₂ : cup (E := E) (n := p + q + 1) (by lia) φ
      ((singularChainsRep ℤ E G).d (q + 1) q ≫ ψ) = 0 := by
    have h₃ := cup_comp (E := E) (n := p + q + 1) (p := p) (q := q + 1) (by lia) φ
      ((singularChainsRep ℤ E G).d (q + 1) q ≫ ψ) (0 : M ⟶ M)
    rw [comp_zero, comp_zero] at h₃
    exact (congrArg (cup (E := E) (n := p + q + 1) (by lia) φ) hψ).trans h₃
  exact h₁.trans ((congrArg (((-1 : ℤ) ^ p) • ·) h₂).trans (smul_zero _))

variable [Fintype G]

/-- The product with the cocycle `ψ` is bijective on the Tate cohomology with integral
coefficients in degree `p`. -/
def Shifts (p : ℕ) (ψ : (res E G).complex.X q ⟶ M)
    (hψ : (res E G).complex.d (q + 1) q ≫ ψ = 0) : Prop :=
  ∃ F : tateCohomology Z (p : ℤ) → tateCohomology M ((p + q : ℕ) : ℤ), Function.Bijective F ∧
    ∀ (φ : (res E G).complex.X p ⟶ Z) (hφ : (res E G).complex.d (p + 1) p ≫ φ = 0),
      F (tateClass (res E G) φ hφ) =
        tateClass (res E G) (cup (E := E) rfl φ ψ) (d_cup_eq_zero φ hφ ψ hψ)

theorem tateClass_congr {P : ProjectiveResolution Z} {f g : P.complex.X p ⟶ M} (h : f = g)
    (hf : P.complex.d (p + 1) p ≫ f = 0) : tateClass P f hf = tateClass P g (h ▸ hf) := by
  subst h
  rfl

theorem Shifts.congr {ψ ψ' : (res E G).complex.X q ⟶ M}
    {hψ : (res E G).complex.d (q + 1) q ≫ ψ = 0} (h : Shifts p ψ hψ) (e : ψ = ψ') :
    Shifts p ψ' (e ▸ hψ) := by
  subst e
  exact h

/-- The augmentation. -/
theorem shifts_augment : Shifts p ((res E G).π.f 0) (res E G).complex_d_comp_π_f_zero := by
  refine ⟨id, Function.bijective_id, fun φ hφ ↦ (tateClass_congr ?_ _).symm⟩
  have h₁ : (res E G).π.f 0 = singularAugmentRep ℤ E G :=
    singularChainsRepAugmentation_f_zero ℤ E G
  exact (congrArg (cup (E := E) (add_zero p) φ) h₁).trans (cup_augment φ)

/-- A map of coefficients. -/
theorem Shifts.map {ψ : (res E G).complex.X q ⟶ M} {hψ : (res E G).complex.d (q + 1) q ≫ ψ = 0}
    (h : Shifts p ψ hψ) (f : M ⟶ N)
    (hf : Function.Bijective ((tateCohomologyFunctor ((p + q : ℕ) : ℤ)).map f)) :
    Shifts p (ψ ≫ f) (by rw [reassoc_of% hψ, zero_comp]) := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨_, hf.comp hF, fun φ hφ ↦ ?_⟩
  refine (congrArg _ (h φ hφ)).trans ((map_tateClass (res E G) f _ _).trans ?_)
  exact tateClass_congr (cup_comp (E := E) rfl φ ψ f).symm _

theorem Shifts.iso {ψ : (res E G).complex.X q ⟶ M} {hψ : (res E G).complex.d (q + 1) q ≫ ψ = 0}
    (h : Shifts p ψ hψ) (f : M ⟶ N) (_ : IsIso f) :
    Shifts p (ψ ≫ f) (by rw [reassoc_of% hψ, zero_comp]) :=
  h.map f (ConcreteCategory.bijective_of_isIso ((tateCohomologyFunctor ((p + q : ℕ) : ℤ)).map f))

/-- An acyclic representation has no Tate cohomology. -/
theorem isZero_of_acyclic (h : Acyclic N) (i : ℤ) : IsZero (tateCohomology N i) :=
  (h (𝟙_ (Rep ℤ G)) i).of_iso ((tateCohomologyFunctor i).mapIso (λ_ N).symm)

/-- The sign in the Leibniz rule, as an automorphism of the coefficients. -/
def sign (N : Rep.{0} ℤ G) (p : ℕ) : N ⟶ N := ((-1 : ℤ) ^ p) • 𝟙 N

omit [Fintype G] in
theorem sign_sign (N : Rep.{0} ℤ G) (p : ℕ) : sign N p ≫ sign N p = 𝟙 N := by
  rw [sign, Preadditive.comp_zsmul, Category.comp_id, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]

omit [Fintype G] [IsCancelSMul G E] [ContractibleSpace E] in
/-- The Leibniz rule for a cocycle on the left, with the sign moved to the coefficients. -/
theorem d_cup_sign (φ : (singularChainsRep ℤ E G).X p ⟶ Z)
    (hφ : (singularChainsRep ℤ E G).d (p + 1) p ≫ φ = 0)
    (ψ : (singularChainsRep ℤ E G).X q ⟶ M) :
    (singularChainsRep ℤ E G).d (p + q + 1) (p + q) ≫ cup rfl φ ψ =
      cup (n := p + (q + 1)) rfl φ ((singularChainsRep ℤ E G).d (q + 1) q ≫ ψ) ≫ sign M p := by
  rw [d_cup rfl φ hφ ψ, sign, Preadditive.comp_zsmul, Category.comp_id]

/-- The connecting map of a short exact sequence with acyclic middle term. -/
theorem Shifts.connect {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact) (h₂ : Acyclic S.X₂)
    {ψ : (res E G).complex.X q ⟶ S.X₃} {hψ : (res E G).complex.d (q + 1) q ≫ ψ = 0}
    (h : Shifts p ψ hψ) (f : (res E G).complex.X q ⟶ S.X₂) (hf : f ≫ S.g = ψ)
    (ψ' : (res E G).complex.X (q + 1) ⟶ S.X₁)
    (hf' : ψ' ≫ S.f = (res E G).complex.d (q + 1) q ≫ f)
    (hψ' : (res E G).complex.d (q + 1 + 1) (q + 1) ≫ ψ' = 0) :
    Shifts p ψ' hψ' := by
  obtain ⟨F, hF, h⟩ := h
  have hd := TauCeti.TateCohomology.δ_bijective_of_isZero_X₂ hS ((p + q : ℕ) : ℤ)
    (isZero_of_acyclic h₂ _) (isZero_of_acyclic h₂ _)
  have hi : IsIso (sign S.X₁ p) := ⟨sign S.X₁ p, sign_sign _ _, sign_sign _ _⟩
  have hs := ConcreteCategory.bijective_of_isIso
    ((tateCohomologyFunctor ((p + (q + 1) : ℕ) : ℤ)).map (sign S.X₁ p))
  refine ⟨_, hs.comp (hd.comp hF), fun φ hφ ↦ ?_⟩
  have h₁ : (cup (E := E) (n := p + (q + 1)) rfl φ ψ' ≫ sign S.X₁ p) ≫ S.f =
      (res E G).complex.d (p + q + 1) (p + q) ≫ cup (E := E) rfl φ f := by
    refine Eq.trans ?_ (d_cup_sign (E := E) φ hφ f).symm
    refine Eq.trans ?_ (congrArg (cup (E := E) (n := p + (q + 1)) rfl φ · ≫ sign S.X₂ p) hf')
    refine Eq.trans ?_ (congrArg (· ≫ sign S.X₂ p)
      (cup_comp (E := E) (n := p + (q + 1)) rfl φ ψ' S.f)).symm
    simp only [sign, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id]
  have h₃ := δ_tateClass (res E G) hS (cup (E := E) rfl φ ψ) (d_cup_eq_zero φ hφ ψ hψ)
    (cup (E := E) rfl φ f) ((cup_comp (E := E) rfl φ f S.g).symm.trans (congrArg _ hf))
    (cup (E := E) (n := p + (q + 1)) rfl φ ψ' ≫ sign S.X₁ p) h₁
    (comp_comp_eq_zero (d_cup_eq_zero φ hφ ψ' hψ') _)
  have h₄ := map_tateClass (res E G) (n := p + (q + 1)) (sign S.X₁ p)
    (cup (E := E) (n := p + (q + 1)) rfl φ ψ' ≫ sign S.X₁ p)
    (comp_comp_eq_zero (d_cup_eq_zero φ hφ ψ' hψ') _)
  refine (congrArg _ ((congrArg _ (h φ hφ)).trans h₃)).trans (h₄.trans (tateClass_congr ?_ _))
  exact (Category.assoc _ _ _).trans
    ((congrArg (cup (E := E) (n := p + (q + 1)) rfl φ ψ' ≫ ·) (sign_sign _ _)).trans
      (Category.comp_id _))

section Spherical

variable {n : ℕ} {K : ChainComplex (Rep ℤ G) ℕ} {h : Oriented K n} (φ : PartialMap (res E G) h)

/-- The product with the cocycle of cycles in degree `i`. -/
theorem shifts_cycle (p i : ℕ) (hi : 0 < i) (hn : i ≤ n) :
    Shifts p (φ.cycle i hn) (φ.d_cycle i hn) := by
  match i with
  | 0 => lia
  | 1 =>
    have := h.projective 0
    have : Projective (K.cycles 0) := Projective.of_iso (asIso (K.iCycles 0)).symm (h.projective 0)
    have := h.projective 1
    have h₀ : Shifts p (M := K.homology 0) φ.ground φ.d_ground :=
      ((shifts_augment (E := E) (G := G) (p := p)).iso (N := K.homology 0)
        h.augmentation.inv h.augmentation.isIso_inv).congr φ.augmentation_ground
    have h₁ : Shifts p φ.boundary φ.d_boundary :=
      h₀.connect (homologySequence_exact K 0) (acyclic_projective (K.cycles 0))
        (K.liftCycles (φ.f 0) 0 (by simp) (by simp)) rfl φ.boundary
        (φ.boundary_ι.trans φ.cycle_zero) φ.d_boundary
    exact h₁.connect (cycleSequence_exact K (i := 1) (j := 0) rfl) (acyclic_projective (K.X 1))
      (φ.f 1) φ.f_one (φ.cycle 1 hn) (φ.cycle_i 1 hn) (φ.d_cycle 1 hn)
  | i + 2 =>
    have := h.projective (i + 2)
    exact ((shifts_cycle p (i + 1) (by lia) (by lia)).iso
      (boundaryIso K (i + 1) (h.vanish _ (by lia) (by lia))).inv inferInstance).connect
        (cycleSequence_exact K (i := i + 2) (j := i + 1) rfl) (acyclic_projective (K.X (i + 2)))
        (φ.f (i + 2)) (φ.f_step i hn) (φ.cycle (i + 2) hn) (φ.cycle_i (i + 2) hn)
        (φ.d_cycle (i + 2) hn)

/-- **The product with the cocycle of an oriented spherical complex** is bijective on Tate
cohomology. -/
theorem shifts_topCocycle (p : ℕ) : Shifts p φ.topCocycle φ.d_topCocycle := by
  have hS := homologySequence_exact K n
  have h₁ := isZero_of_acyclic h.top_acyclic
  have hb : Function.Bijective
      ((tateCohomologyFunctor ((p + (n + 1) : ℕ) : ℤ)).map (K.homologyπ n)) :=
    ⟨(ModuleCat.mono_iff_injective _).mp
        ((TateCohomology.exact₂ hS _).mono_g ((h₁ _).eq_zero_of_src _)),
      (ModuleCat.epi_iff_surjective _).mp
        ((TateCohomology.exact₃ hS _).epi_f ((h₁ _).eq_zero_of_tgt _))⟩
  exact (((shifts_cycle φ p n h.positive le_rfl).map (K.homologyπ n) hb).iso
    h.orientation.hom h.orientation.isIso_hom).congr (Category.assoc _ _ _)

end Spherical

end TopComb.PeriodicCup
