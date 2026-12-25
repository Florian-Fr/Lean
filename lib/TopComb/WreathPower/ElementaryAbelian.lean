module

public import TopComb.WreathPower.Products
public import TopComb.WreathSquare.WeylGroupRestriction
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

@[expose] public section

/-!
# Detection by elementary abelian subgroups

Let `p` be a prime number and `F` a field.

* `WreathPower.coeffRes_eq_zero_iff`: the restrictions `coeffRes` of the cohomology of the
  classifying spaces correspond to the restrictions of the group cohomology.
* `WreathPower.eq_zero_of_coeffRes_wreath`: **a class of `Hⁿ(B(G ≀ ℤ/p); 𝔽_p)` is zero if its
  restrictions to `Gᵖ` and `G × ℤ/p` are zero**, Lemma 7.19 of arXiv:2004.12350.
* `WreathPower.DetectedByElementary`: a class of `Hⁿ(G; F)` is zero if its restrictions to all
  elementary abelian `p`-subgroups of `G` are zero. This property passes to products
  (`DetectedByElementary.prod`), to the wreath product with `ℤ/p` (`DetectedByElementary.wreath`)
  and from a subgroup whose index is not zero in `F` to the group
  (`DetectedByElementary.of_index_ne_zero`).

The reference is P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open CategoryTheory TauCeti
open TopComb.Postnikov (H)
open TopComb.GroupRestriction (coeffRes coeffRes_eq_of_conj coeffRes_injective_of_index_ne_zero)

namespace TopComb.WreathPower

/-! ### Classifying spaces and group cohomology -/

section Comparison

variable (F : Type) [Field F] {G K : Type} [Group G] [Group K]

/-- The isomorphism `Hⁿ(BG; F) ≅ Hⁿ(G; F)`. -/
def coeffEquiv (G : Type) [Group G] (n : ℕ) :
    H (classifyingSpace G) (ModuleCat.of F F) n ≃ₗ[F] groupCohomology (Rep.trivial F G F) n :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology F G F n).toLinearEquiv

/-- The isomorphisms `Hⁿ(BG; F) ≅ Hⁿ(G; F)` are natural. -/
theorem coeffEquiv_coeffRes (φ : K →* G) (n : ℕ)
    (x : H (classifyingSpace G) (ModuleCat.of F F) n) :
    coeffEquiv F K n (coeffRes (ModuleCat.of F F) φ n x) =
      trivialRes F φ n (coeffEquiv F G n x) :=
  ConcreteCategory.congr_hom
    (φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality F F n) x

variable {F}

theorem coeffRes_eq_zero_iff (φ : K →* G) (n : ℕ)
    (x : H (classifyingSpace G) (ModuleCat.of F F) n) :
    coeffRes (ModuleCat.of F F) φ n x = 0 ↔ trivialRes F φ n (coeffEquiv F G n x) = 0 := by
  rw [← coeffEquiv_coeffRes]
  exact (coeffEquiv F K n).map_eq_zero_iff.symm

/-- Detection for the cohomology of the classifying spaces. -/
theorem Detects.eq_zero_of_coeffRes {I : Type*} {A : I → Type} [∀ i, Group (A i)]
    {φ : ∀ i, A i →* G} (h : Detects F φ) {n : ℕ}
    {x : H (classifyingSpace G) (ModuleCat.of F F) n}
    (hx : ∀ i, coeffRes (ModuleCat.of F F) (φ i) n x = 0) : x = 0 :=
  (coeffEquiv F G n).map_eq_zero_iff.1 (h n _ fun i => (coeffRes_eq_zero_iff _ n x).1 (hx i))

/-- Homomorphisms that differ by a conjugation have the same restriction. -/
theorem trivialRes_eq_zero_of_conj {φ ψ : K →* G} (a : G) (h : ∀ k, ψ k = a * φ k * a⁻¹) {n : ℕ}
    {x : groupCohomology (Rep.trivial F G F) n} (hx : trivialRes F φ n x = 0) :
    trivialRes F ψ n x = 0 := by
  obtain ⟨x, rfl⟩ := (coeffEquiv F G n).surjective x
  rw [← coeffRes_eq_zero_iff] at hx ⊢
  rwa [coeffRes_eq_of_conj _ a h]

/-- The restriction to the image of an injective homomorphism. -/
theorem trivialRes_range_subtype_eq_zero {φ : K →* G} (hφ : Function.Injective φ) {n : ℕ}
    {x : groupCohomology (Rep.trivial F G F) n} (hx : trivialRes F φ n x = 0) :
    trivialRes F φ.range.subtype n x = 0 := by
  let e := MonoidHom.ofInjective hφ
  have h : φ.range.subtype = φ.comp e.symm.toMonoidHom := MonoidHom.ext fun k =>
    (congrArg Subtype.val (e.apply_symm_apply k)).symm
  rw [h, trivialRes_comp, hx, map_zero]

/-- The restriction along an injective homomorphism is injective if the index of the image is not
zero in `F`. -/
theorem eq_zero_of_trivialRes_of_index {φ : K →* G} (hφ : Function.Injective φ)
    (hi : (φ.range.index : F) ≠ 0) {n : ℕ} {x : groupCohomology (Rep.trivial F G F) n}
    (hx : trivialRes F φ n x = 0) : x = 0 := by
  have h₁ := trivialRes_range_subtype_eq_zero hφ hx
  obtain ⟨x, rfl⟩ := (coeffEquiv F G n).surjective x
  rw [← coeffRes_eq_zero_iff] at h₁
  rw [coeffRes_injective_of_index_ne_zero F _ hi n (h₁.trans (map_zero _).symm), map_zero]

/-- A restriction is zero if it is zero on a subgroup that contains the image. -/
theorem trivialRes_eq_zero_of_mem {φ : K →* G} (S : Subgroup G) (h : ∀ k, φ k ∈ S) {n : ℕ}
    {x : groupCohomology (Rep.trivial F G F) n} (hx : trivialRes F S.subtype n x = 0) :
    trivialRes F φ n x = 0 := by
  rw [show φ = S.subtype.comp (φ.codRestrict S h) from rfl, trivialRes_comp, hx, map_zero]

end Comparison

/-- **Detection for the wreath product with a cyclic group of prime order.** Let `G` be a finite
group. A class of `Hⁿ(B(G ≀ ℤ/p); 𝔽_p)` whose restrictions to the base group `Gᵖ` and to the
subgroup `G × ℤ/p` are zero is zero. This is Lemma 7.19 of arXiv:2004.12350, for all prime
numbers `p`. -/
theorem eq_zero_of_coeffRes_wreath {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {n : ℕ}
    {x : H (classifyingSpace (G ≀ᵣ Multiplicative (ZMod p))) (ModuleCat.of (ZMod p) (ZMod p)) n}
    (h₁ : coeffRes _ (baseHom G p) n x = 0) (h₂ : coeffRes _ (diagonalWreathHom G p) n x = 0) :
    x = 0 :=
  (coeffEquiv (ZMod p) _ n).map_eq_zero_iff.1
    (eq_zero_of_trivialRes_wreath ((coeffRes_eq_zero_iff _ n x).1 h₁)
      ((coeffRes_eq_zero_iff _ n x).1 h₂))

/-! ### Elementary abelian subgroups -/

/-- **Elementary abelian `p`-subgroups.** -/
def IsElementary (p : ℕ) {G : Type} [Group G] (A : Subgroup G) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ a ∈ A, a ^ p = 1

/-- **Detection by elementary abelian subgroups**: a class of `Hⁿ(G; F)` is zero if its
restrictions to all elementary abelian `p`-subgroups of `G` are zero. -/
def DetectedByElementary (F : Type) [Field F] (p : ℕ) (G : Type) [Group G] : Prop :=
  Detects F fun A : {A : Subgroup G // IsElementary p A} => A.1.subtype

section Detected

variable {F : Type} [Field F] {p : ℕ} {G K : Type} [Group G] [Group K]

theorem IsElementary.map {A : Subgroup K} (h : IsElementary p A) (φ : K →* G) :
    IsElementary p (A.map φ) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, h.1 a ha b hb]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, h.2 a ha, map_one]

/-- If the homomorphisms `φ i` detect the cohomology of `G` and their sources are detected by
elementary abelian subgroups, then so is `G`. -/
theorem Detects.detectedByElementary {I : Type*} {A : I → Type} [∀ i, Group (A i)]
    {φ : ∀ i, A i →* G} (h : Detects F φ) (hA : ∀ i, DetectedByElementary F p (A i)) :
    DetectedByElementary F p G := by
  refine fun n x hx => h n x fun i => hA i n _ fun B => ?_
  rw [← trivialRes_comp]
  exact trivialRes_eq_zero_of_mem (φ := (φ i).comp B.1.subtype) (B.1.map (φ i))
    (fun b => ⟨b, b.2, rfl⟩) (hx ⟨_, B.2.map (φ i)⟩)

/-- The case of one homomorphism. -/
theorem DetectedByElementary.of_hom (hK : DetectedByElementary F p K) (φ : K →* G)
    (h : ∀ (n : ℕ) (x : groupCohomology (Rep.trivial F G F) n), trivialRes F φ n x = 0 → x = 0) :
    DetectedByElementary F p G :=
  Detects.detectedByElementary (I := Unit) (φ := fun _ => φ) (fun n x hx => h n x (hx ()))
    fun _ => hK

theorem DetectedByElementary.of_index_ne_zero (hK : DetectedByElementary F p K) {φ : K →* G}
    (hφ : Function.Injective φ) (hi : (φ.range.index : F) ≠ 0) : DetectedByElementary F p G :=
  hK.of_hom φ fun _ _ => eq_zero_of_trivialRes_of_index hφ hi

theorem DetectedByElementary.of_mulEquiv (hK : DetectedByElementary F p K) (e : K ≃* G) :
    DetectedByElementary F p G :=
  hK.of_index_ne_zero (φ := e.toMonoidHom) e.injective (by
    rw [MonoidHom.range_eq_top.2 e.surjective, Subgroup.index_top, Nat.cast_one]
    exact one_ne_zero)

/-- Elementary abelian groups. -/
theorem detectedByElementary_of_isElementary (h : IsElementary p (⊤ : Subgroup G)) :
    DetectedByElementary F p G := fun _ _ hx =>
  eq_zero_of_trivialRes_of_index (⊤ : Subgroup G).subtype_injective (by
    rw [Subgroup.range_subtype, Subgroup.index_top, Nat.cast_one]
    exact one_ne_zero) (hx ⟨⊤, h⟩)

theorem detectedByElementary_of_subsingleton [Subsingleton G] : DetectedByElementary F p G :=
  detectedByElementary_of_isElementary
    ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- **Products** of finite groups that are detected by elementary abelian subgroups are detected by
elementary abelian subgroups. -/
theorem DetectedByElementary.prod [Finite G] [Finite K] (hG : DetectedByElementary F p G)
    (hK : DetectedByElementary F p K) : DetectedByElementary F p (G × K) := by
  refine (Detects.prod hG K).detectedByElementary fun A => ?_
  refine DetectedByElementary.of_mulEquiv (K := K × A.1) ?_ MulEquiv.prodComm
  refine (Detects.prod hK A.1).detectedByElementary fun B => ?_
  refine detectedByElementary_of_isElementary ⟨fun a _ b _ => ?_, fun a _ => ?_⟩
  · exact Prod.ext (Subtype.ext (B.2.1 _ a.1.2 _ b.1.2)) (Subtype.ext (A.2.1 _ a.2.2 _ b.2.2))
  · exact Prod.ext (Subtype.ext (B.2.2 _ a.1.2)) (Subtype.ext (A.2.2 _ a.2.2))

/-- **Powers** of a finite group that is detected by elementary abelian subgroups. -/
theorem DetectedByElementary.pow [Finite G] (hG : DetectedByElementary F p G) (ι : Type)
    [Finite ι] : DetectedByElementary F p (ι → G) := by
  have key : ∀ N : ℕ, DetectedByElementary F p (Fin N → G) := by
    intro N
    induction N with
    | zero => exact detectedByElementary_of_subsingleton
    | succ N ih =>
      refine (hG.prod ih).of_mulEquiv
        { toFun := fun x => Fin.cons x.1 x.2
          invFun := fun x => (x 0, Fin.tail x)
          left_inv := fun _ => rfl
          right_inv := fun x => Fin.cons_self_tail x
          map_mul' := fun x y => funext fun i => Fin.cases rfl (fun _ => rfl) i }
  let e := Finite.equivFin ι
  exact (key (Nat.card ι)).of_mulEquiv
    { toFun := fun x i => x (e i)
      invFun := fun x i => x (e.symm i)
      left_inv := fun x => funext fun i => congrArg x (e.apply_symm_apply i)
      right_inv := fun x => funext fun i => congrArg x (e.symm_apply_apply i)
      map_mul' := fun _ _ => rfl }

/-- **The wreath product with `ℤ/p`** of a finite group that is detected by elementary abelian
`p`-subgroups is detected by elementary abelian `p`-subgroups. -/
theorem DetectedByElementary.wreath [Fact p.Prime] [CharP F p] [Finite G]
    (hG : DetectedByElementary F p G) :
    DetectedByElementary F p (G ≀ᵣ Multiplicative (ZMod p)) := by
  intro n x hx
  have h : ∀ {K : Type} [Group K] (φ : K →* G ≀ᵣ Multiplicative (ZMod p)),
      DetectedByElementary F p K → trivialRes F φ n x = 0 := fun φ hK => hK n _ fun B => by
    rw [← trivialRes_comp]
    exact trivialRes_eq_zero_of_mem (φ := φ.comp B.1.subtype) (B.1.map φ)
      (fun b => ⟨b, b.2, rfl⟩) (hx ⟨_, B.2.map φ⟩)
  refine eq_zero_of_trivialRes_wreath (h _ (hG.pow _)) (h _ (hG.prod ?_))
  refine detectedByElementary_of_isElementary ⟨fun a _ b _ => mul_comm a b, fun a _ => ?_⟩
  refine Multiplicative.toAdd.injective ?_
  change p • a.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end Detected

end TopComb.WreathPower
