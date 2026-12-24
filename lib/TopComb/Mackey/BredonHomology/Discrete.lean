module

public import TopComb.Mackey.BredonHomology.Invariance
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Bredon homology and cohomology of discrete `G`-spaces

The singular simplices of a discrete `G`-space `Y` are constant, so that all chain functors
`S ↦ C_n(Hom_G(S, Y))` are identified, and the boundary maps are alternately `0` and isomorphisms.
Consequently the Bredon homology and cohomology groups with coefficients in a Mackey functor
vanish in positive degrees (`MackeyFunctor.isZero_bredonHomology_discrete`,
`MackeyFunctor.isZero_bredonCohomology_discrete`): the dimension axiom of T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, II (9.1). In degree `0` the boundary
`C_1 → C_0` vanishes (`bredonSystem_d_one_zero`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial

namespace TopComb

universe u

variable {G : Type u} [Group G]

open GSpacePair

/-- Evaluation of natural transformations of functors into abelian groups at an element. -/
def evalAt {K N : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ} {S : (Action FintypeCat.{u} G)ᵒᵖ}
    (x : K.obj S) : (K ⟶ N) →+ N.obj S where
  toFun φ := φ.app S x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_zsmul_evalAt {K N : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ}
    {S : (Action FintypeCat.{u} G)ᵒᵖ} {ι : Type*} [Fintype ι] (c : ι → ℤ) (φ : K ⟶ N)
    (x : K.obj S) : ∑ i, c i • φ.app S x = ((∑ i, c i) • φ).app S x :=
  (map_sum (zmultiplesHom (N.obj S) (φ.app S x)) c Finset.univ).symm.trans
    (map_zsmul (evalAt x) (∑ i, c i) φ).symm

section SystemLift

variable {P : GSpacePair G} {n : ℕ}

/-- The natural transformation out of the Bredon chain functors with prescribed values on the
generators. -/
def systemLift (N : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ)
    (φ : ∀ S : Action FintypeCat.{u} G, (S.V →[G] P.Simplex n) → N.obj (op S))
    (hφ : ∀ S α, (∀ s, α s ∈ P.simplexSub n) → φ S α = 0)
    (hn : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (α : T.V →[G] P.Simplex n),
      N.map f.op (φ T α) = φ S (α.comp (BurnsideCat.toHom f))) :
    ((bredonSystem G).obj P).X n ⟶ N where
  app S := ModuleCat.ofHom (functorIntLinear (bredonLift (φ S.unop) (hφ S.unop)))
  naturality S T f := by
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
      (bredon_hom_ext (P := P) (n := n) (S := S.unop) fun α => ?_))
    have h1 := bredonGen_map (P := P) (n := n) f.unop α
    refine (congrArg (bredonLift (φ T.unop) (hφ T.unop)) h1).trans ?_
    refine (bredonLift_gen _ _ _).trans ((hn f.unop α).symm.trans ?_)
    exact (congrArg (N.map f) (bredonLift_gen (φ S.unop) (hφ S.unop) α)).symm

theorem systemLift_gen (N : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ)
    (φ : ∀ S : Action FintypeCat.{u} G, (S.V →[G] P.Simplex n) → N.obj (op S))
    (hφ : ∀ S α, (∀ s, α s ∈ P.simplexSub n) → φ S α = 0)
    (hn : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (α : T.V →[G] P.Simplex n),
      N.map f.op (φ T α) = φ S (α.comp (BurnsideCat.toHom f))) (S : Action FintypeCat.{u} G)
    (α : S.V →[G] P.Simplex n) :
    (systemLift N φ hφ hn).app (op S) (bredonGen P n S α) = φ S α :=
  bredonLift_gen (φ S) (hφ S) α

theorem system_hom_ext {N : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ}
    {φ ψ : ((bredonSystem G).obj P).X n ⟶ N}
    (h : ∀ (S : Action FintypeCat.{u} G) (α : S.V →[G] P.Simplex n),
      φ.app (op S) (bredonGen P n S α) = ψ.app (op S) (bredonGen P n S α)) : φ = ψ :=
  NatTrans.ext (funext fun S => ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (bredon_hom_ext (P := P) (n := n) (S := S.unop) fun α => h S.unop α)))

end SystemLift

namespace GSpacePair

variable (P : GSpacePair G) (n : ℕ)

/-- The constant singular simplices. -/
def constSimplex : P.carrier →[G] P.Simplex n where
  toFun x := ContinuousMap.const _ x
  map_smul' _ _ := rfl

/-- The value of a singular simplex at a base point. -/
def simplexValue : P.Simplex n →[G] P.carrier where
  toFun σ := σ (Classical.arbitrary _)
  map_smul' _ _ := rfl

@[simp]
theorem simplexValue_constSimplex (x : P.carrier) : P.simplexValue n (P.constSimplex n x) = x :=
  rfl

theorem simplex_eq_const [DiscreteTopology P.carrier] (σ : P.Simplex n) (z z') : σ z = σ z' :=
  σ.continuous.isConst_of_preconnectedSpace z z'

@[simp]
theorem constSimplex_simplexValue [DiscreteTopology P.carrier] (σ : P.Simplex n) :
    P.constSimplex n (P.simplexValue n σ) = σ :=
  ContinuousMap.ext fun z => P.simplex_eq_const n σ _ z

end GSpacePair

variable (P : GSpacePair G) [DiscreteTopology P.carrier]

/-- The constant `m`-simplex with the same value as a given `n`-simplex. -/
def shiftSimplex (n m : ℕ) : P.Simplex n →[G] P.Simplex m :=
  (P.constSimplex m).comp (P.simplexValue n)

omit [DiscreteTopology P.carrier] in
theorem bredonGen_shift_eq_zero (n m : ℕ) (S : Action FintypeCat.{u} G)
    (α : S.V →[G] P.Simplex n) (h : ∀ s, α s ∈ P.simplexSub n) :
    bredonGen P m S ((shiftSimplex P n m).comp α) = 0 :=
  bredonGen_eq_zero fun s _ => h s _

omit [DiscreteTopology P.carrier] in
theorem bredonGen_shift_map (n m : ℕ) {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (α : T.V →[G] P.Simplex n) :
    (((bredonSystem G).obj P).X m).map f.op (bredonGen P m T ((shiftSimplex P n m).comp α)) =
      bredonGen P m S ((shiftSimplex P n m).comp (α.comp (BurnsideCat.toHom f))) :=
  bredonGen_map f _

/-- The identification of the functors of `n`-chains and of `m`-chains of a discrete
`G`-space. -/
def discreteShift (n m : ℕ) :
    ((bredonSystem G).obj P).X n ⟶ ((bredonSystem G).obj P).X m :=
  systemLift _ (fun S α => bredonGen P m S ((shiftSimplex P n m).comp α))
    (bredonGen_shift_eq_zero P n m) (bredonGen_shift_map P n m)

omit [DiscreteTopology P.carrier] in
theorem discreteShift_gen (n m : ℕ) (S : Action FintypeCat.{u} G) (α : S.V →[G] P.Simplex n) :
    (discreteShift P n m).app (op S) (bredonGen P n S α) =
      bredonGen P m S ((shiftSimplex P n m).comp α) :=
  systemLift_gen (P := P) (n := n) (((bredonSystem G).obj P).X m)
    (fun S α => bredonGen P m S ((shiftSimplex P n m).comp α))
    (bredonGen_shift_eq_zero P n m) (bredonGen_shift_map P n m) S α

theorem discreteShift_comp_self (n m : ℕ) : discreteShift P n m ≫ discreteShift P m n = 𝟙 _ :=
  system_hom_ext fun S α => by
    refine (congrArg ((discreteShift P m n).app (op S)) (discreteShift_gen P n m S α)).trans
      ((discreteShift_gen P m n S _).trans (congrArg (bredonGen P n S) ?_))
    exact MulActionHom.ext fun s => P.constSimplex_simplexValue n (α s)

instance (n m : ℕ) : IsIso (discreteShift P n m) :=
  ⟨discreteShift P m n, discreteShift_comp_self P n m, discreteShift_comp_self P m n⟩

/-- The boundary `C_{n+1} → C_n` of a discrete `G`-space is a multiple of the identification. -/
theorem bredonSystem_d_discrete (n : ℕ) :
    ((bredonSystem G).obj P).d (n + 1) n =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) • discreteShift P (n + 1) n :=
  system_hom_ext fun S α => by
    refine (bredonGen_d α).trans ?_
    have h : ∀ i, bredonGen P n S ((P.face n i).comp α) =
        (discreteShift P (n + 1) n).app (op S) (bredonGen P (n + 1) S α) := fun i => by
      rw [discreteShift_gen]
      exact congrArg (bredonGen P n S) (MulActionHom.ext fun s => ContinuousMap.ext fun z =>
        P.simplex_eq_const (n + 1) (α s) _ _)
    refine (Finset.sum_congr rfl fun (i : Fin (n + 2)) _ =>
      congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (h i)).trans ?_
    exact sum_zsmul_evalAt (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ)) (discreteShift P (n + 1) n)
      (bredonGen P (n + 1) S α)

/-- The boundary `C_1 → C_0` of a discrete `G`-space vanishes. -/
theorem bredonSystem_d_one_zero : ((bredonSystem G).obj P).d 1 0 = 0 := by
  rw [bredonSystem_d_discrete, Fin.sum_neg_one_pow]
  simp

theorem isIso_bredonSystem_d {n : ℕ} (hn : ¬ Even n) :
    IsIso (((bredonSystem G).obj P).d (n + 1) n) := by
  rw [bredonSystem_d_discrete, Fin.sum_neg_one_pow, ite_eq_right (by
    rw [Nat.even_add]; simpa using hn), one_smul]
  infer_instance

/-- A complex is exact at a place with an adjacent isomorphism. -/
theorem exactAt_of_isIso {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    (K : HomologicalComplex C c) {i j k : ι} (hi : c.Rel i j) (hk : c.Rel j k)
    (h : IsIso (K.d i j) ∨ IsIso (K.d j k)) : K.ExactAt j := by
  rw [K.exactAt_iff' i j k (c.prev_eq' hi) (c.next_eq' hk)]
  rcases h with h | h
  · refine (ShortComplex.exact_iff_epi _ ?_).2 (inferInstanceAs (Epi (K.d i j)))
    exact (cancel_epi (K.d i j)).1 (by rw [comp_zero]; exact K.d_comp_d i j k)
  · refine (ShortComplex.exact_iff_mono _ ?_).2 (inferInstanceAs (Mono (K.d j k)))
    exact (cancel_mono (K.d j k)).1 (by rw [zero_comp]; exact K.d_comp_d i j k)

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G)

/-- **The dimension axiom for Bredon homology**: `H_n(Y; M) = 0` for a discrete `G`-space `Y` and
`n > 0`. -/
theorem isZero_bredonHomology_discrete (n : ℕ) : IsZero ((M.bredonHomology (n + 1)).obj P) := by
  refine (exactAt_of_isIso (M.bredonChains.obj P) (i := n + 2) (j := n + 1) (k := n) rfl rfl
    ?_).isZero_homology
  by_cases hn : Even n
  · left
    have := isIso_bredonSystem_d P (n := n + 1) (by simpa [Nat.even_add_one] using hn)
    exact Functor.map_isIso (functorTensor M.covariantModule) (((bredonSystem G).obj P).d _ _)
  · right
    have := isIso_bredonSystem_d P hn
    exact Functor.map_isIso (functorTensor M.covariantModule) (((bredonSystem G).obj P).d _ _)

/-- **The dimension axiom for Bredon cohomology**: `H^n(Y; M) = 0` for a discrete `G`-space `Y`
and `n > 0`. -/
theorem isZero_bredonCohomology_discrete (n : ℕ) :
    IsZero ((M.bredonCohomology (n + 1)).obj (op P)) := by
  refine (exactAt_of_isIso (M.bredonCochains.obj (op P)) (i := n) (j := n + 1) (k := n + 2)
    rfl rfl ?_).isZero_homology
  by_cases hn : Even n
  · right
    have := isIso_bredonSystem_d P (n := n + 1) (by simpa [Nat.even_add_one] using hn)
    exact Functor.map_isIso ((linearYoneda ℤ _).obj M.contravariantModule)
      (((bredonSystem G).obj P).d _ _).op
  · left
    have := isIso_bredonSystem_d P hn
    exact Functor.map_isIso ((linearYoneda ℤ _).obj M.contravariantModule)
      (((bredonSystem G).obj P).d _ _).op

end MackeyFunctor

end TopComb
