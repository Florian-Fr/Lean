module

public import Mathlib.Order.Category.PartOrd
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import TopComb.GraphBraid.OrderHomology
public import TopComb.Trisp.HomologyComparison
public import TopComb.Trisp.OfComplex

/-!
# Chain complexes of posets

For a poset `P` and a field `F` let `C(P)` be the chain complex of the nerve of `P`: the vector
space in degree `n` has the basis of the sequences `p_0 ≤ ⋯ ≤ p_n` in `P`. In contrast to the
homology of the order complex, this is a functor on the level of chains, and it takes covers of
posets to short exact sequences and disjoint unions to direct sums.

## Main definitions

* `TopComb.GraphAsymptotics.orderNerve`: the nerve as a functor from posets to simplicial sets.
* `TopComb.GraphAsymptotics.orderChains F`: the chain complex `C(P)` as a functor.

## Main results

* `TopComb.GraphAsymptotics.quasiIso_orderChains_map`: a monotone map `r` with a section `i` such
  that `i (r p)` and `p` are comparable for all `p` in the same way induces a quasi-isomorphism.
* `TopComb.GraphAsymptotics.isPushout_orderNerve`: the nerve of a poset is the pushout of the nerves
  of two subposets if every pair of comparable elements is contained in one of them.
* `TopComb.GraphAsymptotics.bijective_sum_orderChains`: chains of a disjoint union.
* `TopComb.GraphAsymptotics.orderChainsHomologyEquiv`: the homology of `C(P)` is the homology of the
  order complex of `P`.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial DirectSum

universe u

namespace TopComb.GraphAsymptotics

/-- **The nerve** as a functor from partially ordered sets to simplicial sets. -/
def orderNerve : PartOrd.{u} ⥤ SSet.{u} where
  obj P := nerve P
  map f := nerveMap f.hom.monotone.functor

section Simplices

variable {P Q : PartOrd.{u}} {n : SimplexCategoryᵒᵖ}

/-- The simplex of a monotone sequence. -/
def orderSimplex (s : Fin (n.unop.len + 1) → P) (hs : Monotone s) : (orderNerve.obj P).obj n :=
  hs.functor

theorem orderNerve_ext {s t : (orderNerve.obj P).obj n}
    (h : ∀ i, Functor.obj s i = Functor.obj t i) : s = t :=
  nerve.ext_of_isThin (C := P) (funext h)

theorem monotone_obj (s : (orderNerve.obj P).obj n) : Monotone (Functor.obj s) :=
  Functor.monotone s

/-- **The homotopy** of two monotone maps `f ≤ g`. -/
def orderHomotopy {f g : P ⟶ Q} (h : ∀ p, f p ≤ g p) :
    SSet.Homotopy (orderNerve.map f) (orderNerve.map g) where
  h :=
    { app n := ↾fun p => orderSimplex (fun k : Fin (n.unop.len + 1) =>
        if SSet.stdSimplex.asOrderHom p.2 k = 0 then f (Functor.obj p.1 k)
          else g (Functor.obj p.1 k)) (by
        intro i j hij
        have h1 := (SSet.stdSimplex.asOrderHom p.2).monotone hij
        have h2 := monotone_obj (P := P) p.1 hij
        dsimp only
        split_ifs with h3 h4 h4
        · exact f.hom.monotone h2
        · exact (f.hom.monotone h2).trans (h _)
        · exact absurd (le_antisymm (h1.trans_eq h4) (Fin.zero_le _)) h3
        · exact g.hom.monotone h2)
      naturality n m a := by
        ext p
        exact orderNerve_ext fun k => rfl }
  h₀ := by
    ext n p
    refine orderNerve_ext fun k => ?_
    rcases n with ⟨⟨n⟩⟩
    change (if (SSet.ι₀.app _ p).2 k = 0 then f (Functor.obj p k) else g (Functor.obj p k)) = _
    simp
    rfl
  h₁ := by
    ext n p
    refine orderNerve_ext fun k => ?_
    rcases n with ⟨⟨n⟩⟩
    change (if (SSet.ι₁.app _ p).2 k = 0 then f (Functor.obj p k) else g (Functor.obj p k)) = _
    simp
    rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

end Simplices

variable (F : Type u) [Field F]

/-- **The chain complex of a poset** as a functor. -/
def orderChains : PartOrd.{u} ⥤ ChainComplex (ModuleCat.{u} F) ℕ :=
  orderNerve ⋙ (SSet.chainComplexFunctor (ModuleCat.{u} F)).obj (ModuleCat.of F F)

theorem quasiIso_orderChains_map {P Q : PartOrd.{u}} (r : P ⟶ Q) (i : Q ⟶ P) (h : i ≫ r = 𝟙 Q)
    (h' : (∀ p, i (r p) ≤ p) ∨ ∀ p, p ≤ i (r p)) : QuasiIso ((orderChains F).map r) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨HomologicalComplex.homologyMap ((orderChains F).map i) n, ?_, ?_⟩
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      ← HomologicalComplex.homologyMap_id,
      ← (orderChains F).map_id]
    rcases h' with h' | h'
    · exact (orderHomotopy (f := r ≫ i) (g := 𝟙 P) h').congr_homologyMap (ModuleCat.of F F) n
    · exact ((orderHomotopy (f := 𝟙 P) (g := r ≫ i) h').congr_homologyMap (ModuleCat.of F F) n).symm
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, h,
      (orderChains F).map_id,
      HomologicalComplex.homologyMap_id]

/-- An injective monotone map induces a monomorphism of chain complexes. -/
theorem mono_orderChains_map {P Q : PartOrd.{u}} (f : P ⟶ Q) (hf : Function.Injective f) :
    Mono ((orderChains F).map f) := by
  have h (n) : Mono ((orderNerve.map f).app n) := (mono_iff_injective _).2 fun s s' h =>
    orderNerve_ext fun i => hf (congrArg (fun s => Functor.obj s i) h)
  have : Mono (orderNerve.map f) := NatTrans.mono_of_mono_app _
  exact inferInstanceAs (Mono (SSet.chainComplexMap (orderNerve.map f) (ModuleCat.of F F)))

/-! ### Covers by two subposets -/

/-- **Covers by two subposets.** Let `L` and `R` be subposets of `P` such that every pair of
comparable elements is contained in `L` or in `R`, and let `D` be their intersection. Then the nerve
of `P` is the pushout of the nerves of `L` and `R`. -/
theorem isPushout_orderNerve {D L R P : PartOrd.{u}} {t : D ⟶ L} {l : D ⟶ R} {r : L ⟶ P}
    {b : R ⟶ P} (w : t ≫ r = l ≫ b) (ht : ∀ x y, t x ≤ t y → x ≤ y)
    (hr : ∀ x y, r x ≤ r y → x ≤ y) (hb : ∀ x y, b x ≤ b y → x ≤ y)
    (hD : ∀ x y, r x = b y → ∃ d, t d = x ∧ l d = y)
    (hP : ∀ p q, p ≤ q → (∃ x y, r x = p ∧ r y = q) ∨ ∃ x y, b x = p ∧ b y = q) :
    IsPushout (orderNerve.map t) (orderNerve.map l) (orderNerve.map r) (orderNerve.map b) := by
  refine .of_forall_isPushout_app fun n => ?_
  have hr' : Function.Injective r := fun x y h => le_antisymm (hr _ _ h.le) (hr _ _ h.ge)
  have hb' : Function.Injective b := fun x y h => le_antisymm (hb _ _ h.le) (hb _ _ h.ge)
  have ht' : Function.Injective t := fun x y h => le_antisymm (ht _ _ h.le) (ht _ _ h.ge)
  have hrn : Function.Injective ((orderNerve.map r).app n) := fun s s' h =>
    orderNerve_ext fun i => hr' (congrArg (fun s => Functor.obj s i) h)
  have hbn : Function.Injective ((orderNerve.map b).app n) := fun s s' h =>
    orderNerve_ext fun i => hb' (congrArg (fun s => Functor.obj s i) h)
  have : Mono ((orderNerve.map r).app n) := (mono_iff_injective _).2 hrn
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
    ⟨by rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, w],
      fun s s' h => orderNerve_ext fun i => ht' (congrArg (fun s => Functor.obj s i) h.1),
      fun s s' h => ?_⟩) ?_ fun _ _ _ _ h => hbn h
  · choose d hd hd' using fun i => hD (Functor.obj s i) (Functor.obj s' i)
      (congrArg (fun s => Functor.obj s i) h)
    exact ⟨orderSimplex d fun i j hij => ht _ _ (by
      rw [hd, hd]; exact monotone_obj s hij), orderNerve_ext hd, orderNerve_ext hd'⟩
  · refine Set.eq_univ_of_forall fun s => ?_
    by_cases h1 : ∀ i, ∃ x, r x = Functor.obj s i
    · choose x hx using h1
      exact Or.inl ⟨orderSimplex x fun i j hij => hr _ _ (by
        rw [hx, hx]; exact monotone_obj s hij), orderNerve_ext hx⟩
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      have h2 : ∀ j, ∃ x, b x = Functor.obj s j := fun j => by
        rcases le_total i j with h | h
        · rcases hP _ _ (monotone_obj s h) with ⟨x, _, hx, _⟩ | ⟨_, y, _, hy⟩
          · exact (hi x hx).elim
          · exact ⟨y, hy⟩
        · rcases hP _ _ (monotone_obj s h) with ⟨_, x, _, hx⟩ | ⟨y, _, hy, _⟩
          · exact (hi x hx).elim
          · exact ⟨y, hy⟩
      choose x hx using h2
      exact Or.inr ⟨orderSimplex x fun i j hij => hb _ _ (by
        rw [hx, hx]; exact monotone_obj s hij), orderNerve_ext hx⟩

/-! ### The basis of the simplices, and disjoint unions -/

section Basis

variable {P Q : PartOrd.{u}} {n : ℕ}

/-- The basis element of a simplex. -/
def simplexChain (s : (orderNerve.obj P) _⦋n⦌) : ((orderChains F).obj P).X n :=
  (orderNerve.obj P).ιChainComplex (R := ModuleCat.of F F) s (1 : F)

variable {F}

@[simp] theorem orderChains_map_simplexChain (f : P ⟶ Q) (s : (orderNerve.obj P) _⦋n⦌) :
    ((orderChains F).map f).f n (simplexChain F s) = simplexChain F ((orderNerve.map f).app _ s) :=
  ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f _ _ (orderNerve.map f) (ModuleCat.of F F) s) (1 : F)

theorem orderChains_linearMap_ext {U : Type*} [AddCommMonoid U] [Module F U]
    {L L' : ((orderChains F).obj P).X n →ₗ[F] U}
    (h : ∀ s, L (simplexChain F s) = L' (simplexChain F s)) : L = L' := by
  refine (orderNerve.obj P).chainComplex_linearMap_ext fun s v => ?_
  let g : F →ₗ[F] ((orderChains F).obj P).X n :=
    ((orderNerve.obj P).ιChainComplex (R := ModuleCat.of F F) s).hom
  have h1 : g v = (v : F) • simplexChain F s :=
    (congrArg g (mul_one v).symm).trans (map_smul g v (1 : F))
  exact (congrArg L h1).trans ((map_smul L v _).trans
    ((congrArg (v • ·) (h s)).trans ((map_smul L' v _).symm.trans (congrArg L' h1.symm))))

/-- The linear map with given values on the simplices. -/
def orderChainsDesc {U : Type*} [AddCommMonoid U] [Module F U] (φ : (orderNerve.obj P) _⦋n⦌ → U) :
    ((orderChains F).obj P).X n →ₗ[F] U :=
  (Finsupp.linearCombination F φ).comp
    ((orderNerve.obj P).chainsLinearEquivFinsupp (k := F) F n).toLinearMap

@[simp] theorem orderChainsDesc_simplexChain {U : Type*} [AddCommMonoid U] [Module F U]
    (φ : (orderNerve.obj P) _⦋n⦌ → U) (s : (orderNerve.obj P) _⦋n⦌) :
    orderChainsDesc φ (simplexChain F s) = φ s := by
  refine (congrArg (Finsupp.linearCombination F φ)
    ((orderNerve.obj P).chainsLinearEquivFinsupp_ιChainComplex (k := F) (V := F) s 1)).trans ?_
  simp

/-- **Chains of a disjoint union.** If the poset `Q` is the disjoint union of the posets `P k`,
without relations between different parts, then `C(Q)` is the direct sum of the complexes
`C(P k)`. -/
theorem bijective_sum_orderChains {K : Type*} [DecidableEq K] {P : K → PartOrd.{u}}
    (f : ∀ k, P k ⟶ Q) (h : ∀ k x y, f k x ≤ f k y → x ≤ y)
    (h' : ∀ k k' x y, f k x ≤ f k' y → k = k') (hf : ∀ q, ∃ k x, f k x = q) (n : ℕ) :
    Function.Bijective (DirectSum.toModule F K (((orderChains F).obj Q).X n)
      fun k => (((orderChains F).map (f k)).f n).hom) := by
  have h1 : ∀ s : (orderNerve.obj Q) _⦋n⦌, ∃ k t, (orderNerve.map (f k)).app _ t = s := fun s => by
    obtain ⟨k, x₀, hx₀⟩ := hf (Functor.obj s 0)
    have h2 : ∀ i, ∃ x, f k x = Functor.obj s i := fun i => by
      obtain ⟨k', x, hx⟩ := hf (Functor.obj s i)
      obtain rfl : k = k' := h' k k' x₀ x (by
        rw [hx₀, hx]
        exact monotone_obj s (Fin.zero_le i))
      exact ⟨x, hx⟩
    choose x hx using h2
    exact ⟨k, orderSimplex x fun i j hij => h _ _ _ (by
      rw [hx, hx]; exact monotone_obj s hij), orderNerve_ext hx⟩
  choose k t ht using h1
  let ψ : ((orderChains F).obj Q).X n →ₗ[F] ⨁ k, ((orderChains F).obj (P k)).X n :=
    orderChainsDesc fun s => DirectSum.lof F K (fun k => ((orderChains F).obj (P k)).X n) (k s)
      (simplexChain F (t s))
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun z => ?_, fun z => ?_⟩
  · refine LinearMap.congr_fun (f := ψ.comp (DirectSum.toModule F K _ _)) (g := LinearMap.id)
      (DirectSum.linearMap_ext F fun j => orderChains_linearMap_ext fun s => ?_) z
    have h2 : k ((orderNerve.map (f j)).app _ s) = j := h' _ _
      (Functor.obj (t ((orderNerve.map (f j)).app _ s)) 0) (Functor.obj s 0)
      (congrArg (fun s => Functor.obj s 0) (ht ((orderNerve.map (f j)).app _ s))).le
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply]
    refine (congrArg ψ (orderChains_map_simplexChain (f j) s)).trans
      ((orderChainsDesc_simplexChain _ _).trans ?_)
    have h3 := ht ((orderNerve.map (f j)).app _ s)
    generalize t ((orderNerve.map (f j)).app _ s) = t' at h3
    generalize k ((orderNerve.map (f j)).app _ s) = j' at h2 t' h3
    subst h2
    congr 2
    exact orderNerve_ext fun i => le_antisymm
      (h _ _ _ (congrArg (fun s => Functor.obj s i) h3).le)
      (h _ _ _ (congrArg (fun s => Functor.obj s i) h3).ge)
  · refine LinearMap.congr_fun (f := (DirectSum.toModule F K _ _).comp ψ) (g := LinearMap.id)
      (orderChains_linearMap_ext fun s => ?_) z
    rw [LinearMap.comp_apply, orderChainsDesc_simplexChain, DirectSum.toModule_lof]
    exact (orderChains_map_simplexChain _ _).trans (congrArg _ (ht s))

end Basis

/-! ### The homology of the order complex -/

/-- **The homology of the chain complex of a poset** is the homology of the order complex. -/
def orderChainsHomologyEquiv (P : Type u) [PartialOrder P] (i : ℕ) :
    ((orderChains F).obj (.of P)).homology i ≃ₗ[F] orderHomology F i P :=
  have := isIso_homologyMap_unit (nerve P) (ModuleCat.of F F) i
  ((asIso (SSet.homologyMap (sSetTopAdj.unit.app (nerve P)) (ModuleCat.of F F) i)) ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} F) i).obj (ModuleCat.of F F)).mapIso
      (TopCat.isoOfHomeo (posetNerveRealizationHomeomorph P))).toLinearEquiv

end TopComb.GraphAsymptotics
