module

public import TopComb.Cohomology.ModTwo.CupProducts
public import TopComb.Cohomology.ModTwo.BinomialCupPower
public import TopComb.Index.Products.Count

@[expose] public section

/-!
# The top monomial on a finite product

Let `B₀, …, B_{k-1}` be spaces with classes `aᵢ ∈ H¹(Bᵢ; F₂)` of exact height `hᵢ`
(`aᵢ^{hᵢ} ≠ 0 = aᵢ^{hᵢ+1}`), and let `uᵢ = prᵢ^* aᵢ` on `∏ Bᵢ`. For characters
`χ : Fin N → Finset (Fin k)` with `N = ∑ hᵢ`, the product `∏ⱼ ∑_{i ∈ χ j} uᵢ` equals
`choiceCount h χ · u₀^{h₀} ⋯ u_{k-1}^{h_{k-1}}`, and the top monomial is nonzero by the Künneth
theorem over `F₂`. Hence the product is nonzero when the count is odd
(`prod_sum_pull_ne_zero`).

The computation takes place in the ring of additive endomorphisms of total cohomology, where
classes act by cup multiplication (`Height.cupAction`), inside the commutative subring generated
by the actions of degree-one classes (`degOneRing`).

* `pullTotal f`: the pullback on total cohomology; it intertwines the actions of a class and of
  its pullback (`pullTotal_cupAction`).
* `cupAction_pull_fst_ne_zero`: the external product of a nonzero class on `B` and a nonzero
  element of total cohomology of `C` is nonzero on `B × C`.
* `topMonomial_ne_zero`: the top monomial `u₀^{h₀} ⋯ u_{k-1}^{h_{k-1}}` acts nontrivially, by
  induction on `k`, splitting off the first factor.
-/

noncomputable section
namespace TopComb.Height
open CategoryTheory MonoidalCategory TauCeti
open TopComb.Postnikov (pull)
open scoped DirectSum

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The unit of total cohomology. -/
def oneTotal (X : Type) [TopologicalSpace X] : Total X := DirectSum.of (graded X) 0 (one X)

theorem oneTotal_ne_zero [Nonempty X] : oneTotal X ≠ 0 := by
  intro h
  apply one_ne_zero (X := X)
  exact DirectSum.of_injective (β := graded X) 0 (h.trans (map_zero _).symm)

/-- Pullback on total cohomology. -/
def pullTotal (f : C(X,Y)) : Total Y →+ Total X :=
  DirectSum.map fun q => (pull f R q).hom.toAddMonoidHom

theorem pullTotal_of (f : C(X,Y)) (q : ℕ) (b : H Y q) :
    pullTotal f (DirectSum.of (graded Y) q b) = DirectSum.of (graded X) q (pull f R q b) := by
  rw [pullTotal, DirectSum.map_of]; rfl

theorem pullTotal_apply (f : C(X,Y)) (y : Total Y) (q : ℕ) :
    pullTotal f y q = pull f R q (y q) :=
  DirectSum.map_apply _ q y

theorem pullTotal_oneTotal (f : C(X,Y)) : pullTotal f (oneTotal Y) = oneTotal X := by
  rw [oneTotal, pullTotal_of, pull_one]; rfl

theorem pullTotal_cupAction (f : C(X,Y)) {p : ℕ} (c : H Y p) (y : Total Y) :
    pullTotal f (cupAction c y) = cupAction (pull f R p c) (pullTotal f y) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of q b =>
    rw [cupAction_of rfl, pullTotal_of, pullTotal_of, cupAction_of rfl]
    congr 1
    exact (TopCat.singularCup_naturality (TopCat.ofHom f) F (λ_ R).inv (λ_ R).hom
      p q (p+q) rfl c b).symm
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

/-- The `(p+q)`-component of `c ⌣ y` is `c ⌣ y_q`. -/
theorem cupAction_apply {p : ℕ} (c : H X p) (y : Total X) (q : ℕ) :
    cupAction c y (p+q) = cup rfl c (y q) := by
  classical
  induction y using DirectSum.induction_on with
  | zero => simp
  | of r b =>
    rw [cupAction_of rfl]
    by_cases hr : r = q
    · subst hr
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega : p + q ≠ p + r),
        DirectSum.of_eq_of_ne r q b (Ne.symm hr), map_zero]
  | add y z hy hz => rw [map_add, DirectSum.add_apply, hy, hz, DirectSum.add_apply, map_add]

/-- The external product of a nonzero class on `X` and a nonzero element of the total
cohomology of `Y` is nonzero on `X × Y`. -/
theorem cupAction_pull_fst_ne_zero {p : ℕ} (c : H X p) (hc : c ≠ 0) (y : Total Y) (hy : y ≠ 0) :
    cupAction (pull (ContinuousMap.fst : C(X × Y, X)) R p c)
      (pullTotal (ContinuousMap.snd : C(X × Y, Y)) y) ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q, y q ≠ 0 := by
    by_contra! h
    exact hy (DFinsupp.ext h)
  intro h0
  have := congrArg (fun z : Total (X × Y) => z (p+q)) h0
  simp only [cupAction_apply, pullTotal_apply, DirectSum.zero_apply] at this
  exact external_cup_ne_zero rfl c (y q) hc hq this

theorem end_mul_apply {M : Type*} [AddCommMonoid M] (T S : AddMonoid.End M) (x : M) :
    (T * S) x = T (S x) := rfl

/-- An endomorphism `T` of total cohomology of `Y` and `T'` of `X` intertwine the pullback. -/
def Intertwines (f : C(X,Y)) (T : AddMonoid.End (Total Y)) (T' : AddMonoid.End (Total X)) :
    Prop :=
  ∀ y, pullTotal f (T y) = T' (pullTotal f y)

theorem Intertwines.mul {f : C(X,Y)} {T S : AddMonoid.End (Total Y)}
    {T' S' : AddMonoid.End (Total X)} (hT : Intertwines f T T') (hS : Intertwines f S S') :
    Intertwines f (T * S) (T' * S') := fun y => by
  change pullTotal f (T (S y)) = T' (S' (pullTotal f y))
  rw [hT, hS]

theorem Intertwines.pow {f : C(X,Y)} {T : AddMonoid.End (Total Y)}
    {T' : AddMonoid.End (Total X)} (hT : Intertwines f T T') (n : ℕ) :
    Intertwines f (T ^ n) (T' ^ n) := by
  induction n with
  | zero => exact fun y => rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hT

theorem Intertwines.listProd {f : C(X,Y)} {n : ℕ} {T : Fin n → AddMonoid.End (Total Y)}
    {T' : Fin n → AddMonoid.End (Total X)} (hT : ∀ i, Intertwines f (T i) (T' i)) :
    Intertwines f (List.ofFn T).prod (List.ofFn T').prod := by
  induction n with
  | zero => exact fun y => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (hT 0).mul (ih fun i => hT i.succ)

theorem intertwines_cupAction (f : C(X,Y)) {p : ℕ} (c : H Y p) :
    Intertwines f (cupAction c) (cupAction (pull f R p c)) :=
  pullTotal_cupAction f c

/-- **The top monomial is nonzero.** If `aᵢ^{hᵢ} ≠ 0` for every `i`, then
`pr₀^* a₀^{h₀} ⌣ ⋯ ⌣ pr_{k-1}^* a_{k-1}^{h_{k-1}}` is nonzero on `∏ Bᵢ` (Künneth over `F₂`). -/
theorem topMonomial_ne_zero {k : ℕ} {B : Fin k → Type} [∀ i, TopologicalSpace (B i)]
    (a : ∀ i, H (B i) 1) (h : Fin k → ℕ) (htop : ∀ i, mono (a i) (h i) ≠ 0) :
    (List.ofFn fun i => cupAction (pull (ContinuousMap.eval i) R 1 (a i)) ^ h i).prod
      (oneTotal (∀ i, B i)) ≠ 0 := by
  induction k with
  | zero =>
    have : Nonempty (∀ i, B i) := ⟨fun i => i.elim0⟩
    exact oneTotal_ne_zero
  | succ k ih =>
    let Φ : C(B 0 × (∀ i : Fin k, B i.succ), ∀ i, B i) :=
      ⟨fun z => Fin.cons z.1 z.2, continuous_fst.finCons continuous_snd⟩
    have IH := ih (B := fun i : Fin k => B i.succ) (fun i => a i.succ)
      (fun i => h i.succ) (fun i => htop i.succ)
    intro h0
    -- Pull the vanishing back along `Φ : B₀ × ∏_{i > 0} Bᵢ → ∏ Bᵢ`.
    have hint := Intertwines.listProd (f := Φ) (fun i =>
      (intertwines_cupAction Φ (pull (ContinuousMap.eval i) R 1 (a i))).pow (h i))
    have h1 := hint (oneTotal _)
    rw [h0, map_zero, pullTotal_oneTotal, List.ofFn_succ, List.prod_cons] at h1
    have e0 : (ContinuousMap.eval (0 : Fin (k+1))).comp Φ = ContinuousMap.fst := rfl
    have es (i : Fin k) : (ContinuousMap.eval i.succ).comp Φ =
        (ContinuousMap.eval i : C(∀ j : Fin k, B j.succ, B i.succ)).comp
          ContinuousMap.snd := rfl
    simp only [← Postnikov.pull_comp, e0, es] at h1
    -- The factors other than the first come from `∏_{i > 0} Bᵢ`.
    have hint' : Intertwines (ContinuousMap.snd : C(B 0 × (∀ i : Fin k, B i.succ), _))
        (List.ofFn fun i : Fin k => cupAction (pull (ContinuousMap.eval i :
          C(∀ j : Fin k, B j.succ, B i.succ)) R 1 (a i.succ)) ^ h i.succ).prod
        (List.ofFn fun i : Fin k => cupAction (pull ((ContinuousMap.eval i :
          C(∀ j : Fin k, B j.succ, B i.succ)).comp ContinuousMap.snd) R 1
            (a i.succ)) ^ h i.succ).prod :=
      Intertwines.listProd fun i => by
        rw [Postnikov.pull_comp]
        exact (intertwines_cupAction ContinuousMap.snd _).pow _
    rw [← pullTotal_oneTotal (ContinuousMap.snd : C(B 0 × (∀ i : Fin k, B i.succ), _)),
      end_mul_apply, ← hint', ← cupAction_mono, ← pull_mono] at h1
    exact cupAction_pull_fst_ne_zero _ (htop 0) _ IH h1.symm

/-- The subring of endomorphisms of total cohomology generated by the actions of degree-one
classes. -/
def degOneRing (X : Type) [TopologicalSpace X] : Subring (AddMonoid.End (Total X)) :=
  Subring.closure (Set.range fun c : H X 1 => cupAction c)

/-- The actions of degree-one classes commute, so they generate a commutative ring. -/
instance (X : Type) [TopologicalSpace X] : CommRing (degOneRing X) :=
  { (inferInstance : Ring (degOneRing X)) with
    mul_comm := fun a b => (Subring.isMulCommutative_closure (s := Set.range fun c : H X 1 =>
      cupAction c) (by
        rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ -
        exact cupAction_commute c d)).is_comm.comm a b }

/-- The action of a degree-one class, as an element of `degOneRing X`. -/
def act (c : H X 1) : degOneRing X := ⟨cupAction c, Subring.subset_closure ⟨c, rfl⟩⟩

/-- `cupAction` as an additive map. -/
def cupActionHom (X : Type) [TopologicalSpace X] (p : ℕ) : H X p →+ AddMonoid.End (Total X) where
  toFun := cupAction
  map_zero' := cupAction_zero p
  map_add' := cupAction_add

theorem two_eq_zero_end : (2 : AddMonoid.End (Total X)) = 0 := by
  apply DFunLike.ext
  intro t
  rw [AddMonoid.End.ofNat_apply, two_nsmul]
  change t + t = 0
  rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]

theorem odd_smul_degOneRing {m : ℕ} (hm : Odd m) (x : degOneRing X) : m • x = x := by
  obtain ⟨t, rfl⟩ := hm
  have h2 : (2 : ℕ) • x = 0 := Subtype.ext (by
    change (2 : ℕ) • (x : AddMonoid.End (Total X)) = 0
    rw [two_nsmul, ← two_mul, two_eq_zero_end, zero_mul])
  rw [add_smul, mul_comm, mul_smul, h2, smul_zero, zero_add, one_smul]

/-- **The product of character classes on a product.** Let `aᵢ ∈ H¹(Bᵢ; F₂)` have exact height
`hᵢ` and let `N = ∑ hᵢ`. If the number of choice functions `choiceCount h χ` is odd, the product
`∏ⱼ ∑_{i ∈ χ j} prᵢ^* aᵢ` is nonzero in `H^N(∏ Bᵢ; F₂)`. -/
theorem prod_sum_pull_ne_zero {k N : ℕ} {B : Fin k → Type} [∀ i, TopologicalSpace (B i)]
    (a : ∀ i, H (B i) 1) (h : Fin k → ℕ)
    (htop : ∀ i, mono (a i) (h i) ≠ 0) (hvan : ∀ i, mono (a i) (h i + 1) = 0)
    (χ : Fin N → Finset (Fin k)) (hN : N = ∑ i, h i) (hodd : Odd (choiceCount h χ)) :
    prod (fun j => ∑ i ∈ χ j, pull (ContinuousMap.eval i) R 1 (a i)) ≠ 0 := by
  intro h0
  let u (i : Fin k) : H (∀ i, B i) 1 := pull (ContinuousMap.eval i) R 1 (a i)
  let A (i : Fin k) : degOneRing (∀ i, B i) := act (u i)
  have hApow (i : Fin k) (n : ℕ) : (A i ^ n).val =
      cupAction (pull (ContinuousMap.eval i) R n (mono (a i) n)) := by
    rw [pull_mono, cupAction_mono, SubmonoidClass.coe_pow]
    rfl
  have hA (i : Fin k) : A i ^ (h i + 1) = 0 := Subtype.ext (by
    rw [hApow, hvan, map_zero, cupAction_zero]
    rfl)
  have key := prod_sum_eq_choiceCount_smul h χ hN A hA
  rw [odd_smul_degOneRing hodd] at key
  have hL := congrArg (degOneRing (∀ i, B i)).subtype key
  rw [← List.prod_ofFn, ← List.prod_ofFn, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn] at hL
  have hW : (List.ofFn ((degOneRing (∀ i, B i)).subtype ∘
      fun j => ∑ i ∈ χ j, A i)).prod = 0 := by
    rw [← cupAction_zero N, ← h0, cupAction_prod]
    congr 1
    refine List.ofFn_inj.mpr (funext fun j => ?_)
    simp only [Function.comp_apply, A, act, map_sum]
    exact (map_sum (cupActionHom _ 1) _ _).symm
  rw [hW] at hL
  apply topMonomial_ne_zero a h htop
  have : (List.ofFn ((degOneRing (∀ i, B i)).subtype ∘
      fun i => A i ^ h i)).prod = 0 := hL.symm
  rw [show (0 : Total (∀ i, B i)) = (0 : AddMonoid.End (Total (∀ i, B i))) (oneTotal _) from rfl,
    ← this]
  congr 2

end TopComb.Height
