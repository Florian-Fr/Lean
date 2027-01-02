module

public import TopComb.PersistenceModules.FreePresentations
public import TopComb.Simplicial.ChainsFunctor

/-!
# Chains of filtrations of simplicial complexes

* `SimplicialComplexCat.ofMonotone K`: the functor of a monotone family `K` of simplicial complexes
  on one vertex set; the structure maps are the inclusions.
* `SimplicialComplexCat.ofMonotoneChainsIso`: if every simplex `σ` has a birth `b σ`, that is, `σ`
  is a simplex of `K p` if and only if `b σ ≤ p`, then the persistence module of `n`-chains of the
  filtration is the free module on the `n`-simplices with their births.
* `SimplicialComplexCat.isFinitelyPresented_ofMonotone`, `SimplicialComplexCat.betti₀_ofMonotone`,
  `SimplicialComplexCat.betti₁_ofMonotone`: for finitely many vertices this module is finitely
  presented, its zeroth Betti number is the number of `n`-simplices and its first Betti number
  is `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex TopComb.PersistenceModules
open AbstractSimplicialComplex (RealizationCell)

universe v

namespace TopComb.SimplicialComplexCat

attribute [local instance] vertexOrder

variable {P : Type*} [Preorder P] {V : Type}

/-- The functor of a monotone family of simplicial complexes on one vertex set. -/
def ofMonotone (K : P → AbstractSimplicialComplex V) (hK : ∀ p q, p ≤ q → K p ≤ K q) :
    P ⥤ SimplicialComplexCat.{0} where
  obj p := of V (K p)
  map {p q} h := by
    classical
    exact ofMap (X := of V (K p)) (Y := of V (K q)) id fun σ hσ => by
      rw [Finset.image_id]
      exact hK p q (leOfHom h) hσ

@[simp] theorem vertexMap_ofMonotone_map {K : P → AbstractSimplicialComplex V}
    (hK : ∀ p q, p ≤ q → K p ≤ K q) {p q : P} (h : p ⟶ q) :
    vertexMap ((ofMonotone K hK).map h) = id := rfl

section Births

variable {K : P → AbstractSimplicialComplex V} {S : Set (Finset V)} {b : Finset V → P}

/-- The simplices of dimension `n` that are born at or before `p`. -/
def cellsEquivBirths (hb : ∀ p σ, σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) (n : ℕ) (p : P) :
    RealizationCell (K p) n ≃
      {σ : {σ : Finset V // σ ∈ S ∧ σ.card = n + 1} // b σ.1 ≤ p} where
  toFun c := ⟨⟨c.1.1, ((hb p _).1 c.1.2).1, c.2⟩, ((hb p _).1 c.1.2).2⟩
  invFun σ := ⟨⟨σ.1.1, (hb p _).2 ⟨σ.1.2.1, σ.2⟩⟩, σ.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (k : Type v) [Field k]

/-- **The chains of a filtration are a free persistence module** on the simplices, with their
births. -/
def ofMonotoneChainsIso (hK : ∀ p q, p ≤ q → K p ≤ K q)
    (hb : ∀ p σ, σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) (n : ℕ) :
    ofMonotone K hK ⋙ chains k n ≅
      freeModule k fun σ : {σ : Finset V // σ ∈ S ∧ σ.card = n + 1} => b σ.1 :=
  NatIso.ofComponents (fun p => chainsIso k n (of V (K p)) ≪≫
      (Finsupp.domLCongr (R := k) (M := k) (cellsEquivBirths hb n p)).toModuleIso)
    fun {p q} h => by
      let X : SimplicialComplexCat.{0} := of V (K p)
      let Y : SimplicialComplexCat.{0} := of V (K q)
      let o : LinearOrder V := vertexOrder X
      let f : Map X Y := (ofMonotone K hK).map h
      let eX : OrderedSimplicialChain X.complex k n ≃ₗ[k] _ :=
        Finsupp.domLCongr (M := k) (cellsEquivBirths hb n p)
      let eY : OrderedSimplicialChain Y.complex k n ≃ₗ[k] _ :=
        Finsupp.domLCongr (M := k) (cellsEquivBirths hb n q)
      let T := OrderedSimplicialChain.map (K := X.complex) (L := Y.complex) k f n
      let B := Finsupp.lmapDomain k k (birthInclusion
        (fun σ : {σ : Finset V // σ ∈ S ∧ σ.card = n + 1} => b σ.1) (leOfHom h))
      have key : eY.toLinearMap ∘ₗ T = B ∘ₗ eX.toLinearMap := by
        refine Finsupp.lhom_ext fun c a => ?_
        have hc : StrictMonoOn f (↑c.1.1 : Set V) := strictMonoOn_id
        have h₁ : T (Finsupp.single c a) = _ :=
          OrderedSimplicialChain.map_single_of_strictMonoOn (K := X.complex) (L := Y.complex) f c
            hc a
        rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁]
        have h₂ : eX (Finsupp.single c a) = Finsupp.single (cellsEquivBirths hb n p c) a :=
          Finsupp.domLCongr_single _ _ _
        refine (Finsupp.domLCongr_single _ _ _).trans (.trans ?_
          ((congrArg B h₂).trans Finsupp.mapDomain_single).symm)
        congr 1
        refine Subtype.ext (Subtype.ext ?_)
        refine Finset.coe_injective ((RealizationCell.coe_map_face c f hc.injOn).trans ?_)
        exact Set.image_id _
      have h₁ : (ofMonotone K hK ⋙ chains k n).map h = (chainsIso k n X).hom ≫
          ModuleCat.ofHom T ≫ (chainsIso k n Y).inv := chains_map k n f
      rw [h₁]
      change ((chainsIso k n X).hom ≫ ModuleCat.ofHom T ≫ (chainsIso k n Y).inv) ≫
        (chainsIso k n Y).hom ≫ eY.toModuleIso.hom = ((chainsIso k n X).hom ≫ eX.toModuleIso.hom) ≫
          ModuleCat.ofHom B
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      exact ModuleCat.hom_ext key

variable [Finite V]

theorem isFinitelyPresented_ofMonotone (hK : ∀ p q, p ≤ q → K p ≤ K q)
    (hb : ∀ p σ, σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) (n : ℕ) :
    IsFinitelyPresented (ofMonotone K hK ⋙ chains k n) :=
  ((FreePresentation.free _).ofIso (ofMonotoneChainsIso k hK hb n).symm).isFinitelyPresented

/-- The number of relations of the chains of a filtration is zero. -/
theorem betti₁_ofMonotone (hK : ∀ p q, p ≤ q → K p ≤ K q)
    (hb : ∀ p σ, σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) (n : ℕ) :
    betti₁ (ofMonotone K hK ⋙ chains k n) = 0 := by
  have := ((FreePresentation.free _).ofIso (ofMonotoneChainsIso k hK hb n).symm).betti₁_le
  simpa using this

/-- The number of generators of the `n`-chains of a filtration is the number of `n`-simplices, if
there is an index at which all simplices are present. -/
theorem betti₀_ofMonotone (hK : ∀ p q, p ≤ q → K p ≤ K q)
    (hb : ∀ p σ, σ ∈ K p ↔ σ ∈ S ∧ b σ ≤ p) {q : P} (hq : ∀ σ ∈ S, b σ ≤ q) (n : ℕ) :
    betti₀ (ofMonotone K hK ⋙ chains k n) = Nat.card {σ : Finset V // σ ∈ S ∧ σ.card = n + 1} := by
  have p := (FreePresentation.free _).ofIso (ofMonotoneChainsIso k hK hb n).symm
  refine le_antisymm p.betti₀_le ?_
  have h₁ := finrank_le_betti₀ (isFinitelyPresented_ofMonotone k hK hb n) q
  refine le_trans (le_of_eq ?_) h₁
  have e := ((ofMonotoneChainsIso k hK hb n).app q).toLinearEquiv
  rw [e.finrank_eq]
  change _ = Module.finrank k
    ({σ : {σ : Finset V // σ ∈ S ∧ σ.card = n + 1} // b σ.1 ≤ q} →₀ k)
  have := Fintype.ofFinite {σ : {σ : Finset V // σ ∈ S ∧ σ.card = n + 1} // b σ.1 ≤ q}
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun σ => hq _ σ.2.1)).symm

end Births

end TopComb.SimplicialComplexCat
