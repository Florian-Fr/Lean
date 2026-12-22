module

public import TopComb.Cohomology.CircleRelativeSplitThom
import all TopComb.Cohomology.CircleRelativeBorel
import all TopComb.Cohomology.CircleRelativePrincipal
import all TopComb.Cohomology.CircleBorelModel

/-!
# The circle parity equality for pairs with trivial action

For a trivial circle action, the projection to the ordinary space splits
the Thom sequence. The same projection on the invariant subspace gives
a compatible splitting there. Thus the upper bound in III(4.18) is
attained for every fixed pair, as in III(4.19).
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti Bundle Module Set
open scoped DirectSum

namespace TopComb.CircleRelative

open CircleBorel PairLocalization

variable {k : Type} [Field k]
local notation "𝕜" => (ModuleCat.of k k)

section Geometry

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- For a trivial action the projection to X descends from the product. -/
def projection (hX : ∀ (g : Circle) (x : X), g • x = x) : C(Base X,X) where
  toFun := Quotient.lift Prod.snd (by rintro x y ⟨g,rfl⟩; exact hX g y.2)
  continuous_toFun := continuous_snd.quotient_lift _

omit [MulAction Circle X] in
private theorem product_bijective {Y : TopCat.{0}} (p : Y ⟶ TopCat.of X)
    (e : Y ≃ₜ (MilnorJoin Circle × X) × Pos) (hp : ∀ z, p z = (e z).1.2) (i : ℕ) :
    Function.Bijective (pull 𝕜 p i) := by
  have : ContractibleSpace Pos := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1,one_pos⟩
  let a := ContinuousMap.HomotopyEquiv.prodContractible (MilnorJoin Circle × X) Pos
  let b := (e.toHomotopyEquiv.trans a).trans (second X)
  have hb : p = TopCat.ofHom b.toFun := by
    refine TopCat.ext fun z => ?_
    change p z = second X (a (e z))
    rw [second_apply]
    unfold a
    rw [ContinuousMap.HomotopyEquiv.prodContractible_toFun]
    exact hp z
  rw [hb]
  have := b.isIso_singularCohomologyMap 𝕜 k 𝕜 i
  exact ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap (R := 𝕜) (k := k)
    (M := 𝕜) (TopCat.ofHom b.toFun) i)

variable [ContinuousSMul Circle X] (A : SubMulAction Circle X)

private abbrev L (X : Type) [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] :=
  (line (principal (X := X))).Fiber

private abbrev L' := (⇑(incl A)) *ᵖ (L X)

private def home : (thomPair ℂ (L X)).snd ≃ₜ (MilnorJoin Circle × X) × Pos :=
  (polarHomeo (principal (X := X))).symm

private theorem home_proj (z : (thomPair ℂ (L X)).snd) :
    ((home z).1 : MilnorJoin Circle × X) ∈ Set.range (totalIncl A) ↔
      z.val.proj ∈ Set.range (incl A) := by
  obtain ⟨⟨x,r⟩,rfl⟩ := (home (X := X)).symm.surjective z
  rw [Homeomorph.apply_symm_apply]
  exact mem_total_iff A x

private theorem home_second (hX : ∀ (g : Circle) (x : X), g • x = x)
    (z : (thomPair ℂ (L X)).snd) : projection hX z.val.proj = (home z).1.2 := by
  obtain ⟨⟨x,r⟩,rfl⟩ := (home (X := X)).symm.surjective z
  rw [Homeomorph.apply_symm_apply]
  rfl

private abbrev starIncl : (thomPair ℂ (L' A)).snd ⟶ (thomPair ℂ (L X)).snd :=
  TopPair.Hom.snd (pullbackThomPairMap ℂ (L X) (incl A))

private theorem restricted_home :
    ∃ e : (thomPair ℂ (L' A)).snd ≃ₜ (MilnorJoin Circle × A) × Pos,
      ∀ z, home (starIncl A z) = Prod.map (totalIncl A) id (e z) := by
  let m := Prod.map (totalIncl A) (@id Pos)
  let j := home ∘ (starIncl A)
  have hm : IsEmbedding m := (total_embedding A).prodMap IsEmbedding.id
  have hj : IsEmbedding j := home.isEmbedding.comp
    (punctured_embedding ℂ (L X) (incl A) (incl_embedding A))
  have e : Set.range j = Set.range m := by
    ext v
    obtain ⟨z,rfl⟩ := (home (X := X)).surjective v
    have h₀ : home z ∈ Set.range j ↔ z ∈ Set.range (starIncl A) :=
      ⟨fun ⟨x,hx⟩ => ⟨x,home.injective hx⟩, fun ⟨x,hx⟩ => ⟨x,congrArg home hx⟩⟩
    refine h₀.trans ((mem_punctured_image ℂ (L X) (incl A) z).trans
      ((home_proj A z).symm.trans ?_))
    exact ⟨fun ⟨x,hx⟩ => ⟨(x,(home z).2),Prod.ext hx rfl⟩,
      fun ⟨x,hx⟩ => ⟨x.1,congrArg Prod.fst hx⟩⟩
  let u := hj.toHomeomorph.trans (Homeomorph.setCongr e)
  exact ⟨u.trans hm.toHomeomorph.symm,
    fun x => (congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply (u x))).symm⟩

private theorem proj_starIncl (z : (thomPair ℂ (L' A)).snd) :
    (starIncl A z).val.proj = incl A z.val.proj := by
  let a := pullbackThomPairMap ℂ (L X) (incl A)
  have h : (starIncl A z).val = Bundle.Pullback.lift (incl A) z.val :=
    (TopPair.Hom.w_apply a z).trans (pullbackThomPairMap_fst_apply ℂ (L X) (incl A) _)
  exact congrArg (π ℂ (L X)) h

omit [TopologicalSpace X] [ContinuousSMul Circle X] in
private theorem restricted_action (hX : ∀ (g : Circle) (x : X), g • x = x) :
    ∀ (g : Circle) (a : A), g • a = a :=
  fun g a => Subtype.ext (hX g a.val)

private theorem restricted_second (hX : ∀ (g : Circle) (x : X), g • x = x) :
    ∃ e : (thomPair ℂ (L' A)).snd ≃ₜ (MilnorJoin Circle × A) × Pos,
      ∀ z, projection (restricted_action A hX) z.val.proj = (e z).1.2 := by
  obtain ⟨e,he⟩ := restricted_home A
  refine ⟨e,fun z => Subtype.ext ?_⟩
  have hs (x : Base A) :
      (projection (restricted_action A hX) x : X) = projection hX (incl A x) := by
    induction x using Quotient.inductionOn with
    | h y => rfl
  rw [hs, ← proj_starIncl A z, home_second hX, he]
  rfl

private theorem ordinary_bijective (hX : ∀ (g : Circle) (x : X), g • x = x) (i : ℕ) :
    Function.Bijective (pull 𝕜 ((thomPair ℂ (L X)).map ≫ thomPairProj ℂ (L X) ≫
      TopCat.ofHom (projection hX)) i) := by
  refine product_bijective _ home (fun z => ?_) i
  exact (congrArg (projection hX) (thomPairProj_apply ℂ (L X) z.val)).trans
    (home_second hX z)

private theorem restricted_bijective (hX : ∀ (g : Circle) (x : X), g • x = x) (i : ℕ) :
    Function.Bijective (pull 𝕜 ((thomPair ℂ (L' A)).map ≫ thomPairProj ℂ (L' A) ≫
      TopCat.ofHom (projection (restricted_action A hX))) i) := by
  obtain ⟨e,he⟩ := restricted_second A hX
  refine product_bijective _ e (fun z => ?_) i
  exact (congrArg (projection (restricted_action A hX))
    (thomPairProj_apply ℂ (L' A) z.val)).trans (he z)

/-- **tom Dieck III(4.19)**, circle case. A pair with trivial action,
in particular a pair of fixed spaces, attains the parity bound. -/
theorem finrank_trivial (hX : ∀ (g : Circle) (x : X), g • x = x)
    (h : ∀ i, FiniteDimensional k (Coh k (underlying A) i)) (n : ℕ) :
    finrank k (Coh k (borel A) n) =
      finrank k (⨁ i : Degrees n, ↥(Coh k (underlying A) i.val)) := by
  have : VectorBundle ℝ ℂ (L X) := VectorBundle.restrictScalars ℝ ℂ ℂ (L X)
  obtain ⟨u,hu⟩ := (VectorBundleOrientation.complex ℂ (L X)).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) k
  let p : (borel A).fst ⟶ (underlying A).fst := TopCat.ofHom (projection hX)
  let q : (borel A).snd ⟶ (underlying A).snd :=
    TopCat.ofHom (projection (restricted_action A hX))
  have hpq : (borel A).map ≫ p = q ≫ (underlying A).map := by
    refine TopCat.ext fun x => ?_
    induction x using Quotient.inductionOn with
    | h y => rfl
  have he := finrank_embedding_split (incl A) (incl_embedding A) (T := underlying A)
    (E := L X) Complex.finrank_real_complex hu p q hpq
    (ordinary_bijective (k := k) hX) (restricted_bijective A hX) h n
  exact he.trans (parity_eq_finrank h n)

end Geometry

end TopComb.CircleRelative
