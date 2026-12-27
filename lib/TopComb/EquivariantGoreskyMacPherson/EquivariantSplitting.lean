module

public import TopComb.EquivariantGoreskyMacPherson.GeneralArrangements

/-!
# The equivariant splitting of the homology of the complement

Let `A` be a system of subspaces of `V` with the complement `M`, without a condition on the
codimensions, let a finite group `G` act linearly on `V` and permute the subspaces, and let `F` be
an abelian group such that the multiplication by the order of `G` is bijective on `F`, for instance
a field whose characteristic does not divide the order of `G`. Then `H_q(M; F)` is the product of
the groups `A.localPart F q x`, permuted by `G`. The isomorphism is the mean of the translates of an
isomorphism that is not equivariant.

* `TopComb.EquivariantGM.bijective_nsmul_singularHomology`: the multiplication by a natural number
  is bijective on the homology if it is bijective on the coefficients.
* `TopComb.FlatSystem.Symmetry.exists_equivariant_pi`: **the equivariant decomposition**.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 2.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology TopologicalSpace SSet Module TauCeti
open scoped Simplicial

namespace TopComb

namespace EquivariantGM

open AlexanderDuality

/-- If the multiplication by `n` is bijective on the coefficients, then it is bijective on the
singular homology. -/
theorem bijective_nsmul_singularHomology (F : ModuleCat.{0} ℤ) (n : ℕ)
    (hF : Function.Bijective fun a : F => n • a) (q : ℕ) (X : TopCat.{0}) :
    Function.Bijective fun z : singularHomology F q X => n • z := by
  let ψ : F ⟶ F := n • 𝟙 F
  have hψ : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).2 hF
  let Φ := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map ψ).app X
  have hΦ : Φ = n • 𝟙 _ := by
    change ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map
      (n • 𝟙 F)).app X = _
    rw [CategoryTheory.Functor.map_nsmul, NatTrans.app_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have h₁ : HomologicalComplex.homologyMap Φ q = n • 𝟙 _ := by
    rw [hΦ, ← HomologicalComplex.homologyMap_id]
    exact (HomologicalComplex.homologyFunctor _ _ q).map_nsmul
  have h₂ : IsIso (HomologicalComplex.homologyMap Φ q) := inferInstance
  have h₃ := (ConcreteCategory.isIso_iff_bijective _).1 h₂
  rw [h₁] at h₃
  exact h₃

end EquivariantGM

namespace FlatSystem

open EquivariantGM AlexanderDuality

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) (F : ModuleCat.{0} ℤ) (q : ℕ)

variable {F} in
/-- If the multiplication by `n` is bijective on the coefficients, then it is bijective on the parts
of the homology. -/
theorem bijective_nsmul_localPart {n : ℕ} (hF : Function.Bijective fun a : F => n • a) (x : L) :
    Function.Bijective fun k : A.localPart F q x => n • k := by
  have h := fun x : L => bijective_nsmul_singularHomology F n hF q (TopCat.of (A.upperOpen x))
  refine ⟨fun k k' hk => Subtype.ext ((h x).1 (congrArg Subtype.val hk)), fun k => ?_⟩
  obtain ⟨z, hz⟩ := (h x).2 k.1
  refine ⟨⟨z, A.mem_localPart.2 fun y hy => (h y).1 ?_⟩, Subtype.ext hz⟩
  change n • _ = n • (0 : singularHomology F q (TopCat.of (A.upperOpen y)))
  rw [← map_nsmul, show n • z = k.1 from hz, A.mem_localPart.1 k.2 y hy, nsmul_zero]

variable {F q}

/-- A homomorphism from the homology of the complement to the product of the parts is bijective if
it has the two properties of the isomorphism in `exists_equiv_pi_localPart` that describe its
relation to the inclusions. -/
theorem bijective_of_compatible (htop : A.space ⊤ = ⊤)
    (T : singularHomology F q (TopCat.of (A.upperOpen ⊥)) →+ ∀ x, A.localPart F q x)
    (h₁ : ∀ z y, A.restrictHomology F q (bot_le (a := y)) z = 0 → ∀ w, y ≤ w → T z w = 0)
    (h₂ : ∀ z x, (∀ y, x < y → A.restrictHomology F q (bot_le (a := y)) z = 0) →
      (T z x).1 = A.restrictHomology F q (bot_le (a := x)) z) : Function.Bijective T := by
  classical
  obtain ⟨e, he₁, he₂⟩ := A.exists_equiv_pi_localPart F q htop
  constructor
  · refine (injective_iff_map_eq_zero T).2 fun z hz => ?_
    have h₃ : ∀ y, A.restrictHomology F q (bot_le (a := y)) z = 0 := fun y => by
      induction y using WellFoundedGT.induction with
      | ind y ih =>
        rw [← h₂ z y ih, hz]
        rfl
    refine e.injective ((funext fun x => ?_).trans (map_zero e).symm)
    exact (he₁ z x).1 (h₃ x) x le_rfl
  · intro f
    have key : ∀ (n : ℕ) (U : Finset L), U.card = n → (∀ x ∈ U, ∀ y, x ≤ y → y ∈ U) →
        ∃ z, ∀ w ∈ U, T z w = f w := by
      intro n
      induction n with
      | zero =>
        intro U hU _
        rw [Finset.card_eq_zero.1 hU]
        exact ⟨0, fun w hw => absurd hw (Finset.notMem_empty w)⟩
      | succ n ih =>
        intro U hU hup
        obtain ⟨x, hxU, hx⟩ := U.exists_minimal (Finset.card_pos.1 (by lia))
        obtain ⟨z, hz⟩ := ih (U.erase x) (by rw [Finset.card_erase_of_mem hxU, hU]; rfl)
          fun a ha b hab => by
            refine Finset.mem_erase.2 ⟨?_, hup a (Finset.mem_of_mem_erase ha) b hab⟩
            rintro rfl
            exact (Finset.mem_erase.1 ha).1 (le_antisymm hab (hx (Finset.mem_of_mem_erase ha) hab))
        let z' := e.symm (Pi.single x (f x - T z x))
        have hz' : ∀ y, ¬ y ≤ x → A.restrictHomology F q (bot_le (a := y)) z' = 0 := fun y hy =>
          (he₁ z' y).2 fun w hw => by
            rw [e.apply_symm_apply, Pi.single_eq_of_ne]
            rintro rfl
            exact hy hw
        refine ⟨z + z', fun w hw => ?_⟩
        rw [map_add, Pi.add_apply]
        by_cases hwx : w = x
        · subst hwx
          have h₃ : T z' w = f w - T z w := by
            refine Subtype.ext ((h₂ z' w fun y hy => hz' y hy.not_ge).trans ?_)
            rw [← he₂ z' w fun y hy => hz' y hy.not_ge, e.apply_symm_apply, Pi.single_eq_same]
          rw [h₃, add_sub_cancel]
        · have h₃ : ¬ w ≤ x := fun h => hwx (le_antisymm h (hx hw h))
          rw [h₁ z' w (hz' w h₃) w le_rfl, add_zero]
          exact hz w (Finset.mem_erase.2 ⟨hwx, hw⟩)
    obtain ⟨z, hz⟩ := key _ Finset.univ rfl fun _ _ y _ => Finset.mem_univ y
    exact ⟨z, funext fun w => hz w (Finset.mem_univ w)⟩

variable {A} {G : Type} [Group G] (σ : A.Symmetry G)

theorem Symmetry.homologyMap_homologyMap (g g' : G) {x y w : L} (h : σ.order g x = y)
    (h' : σ.order g' y = w) (h'' : σ.order (g' * g) x = w)
    (z : singularHomology F q (TopCat.of (A.upperOpen x))) :
    σ.homologyMap F q g' h' (σ.homologyMap F q g h z) = σ.homologyMap F q (g' * g) h'' z := by
  refine (singularHomologyMap_comp_apply _ _ z).trans ?_
  refine congrArg (fun f => singularHomologyMap F q f z)
    (ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_)
  change σ.linear g' (σ.linear g v.1) = σ.linear (g' * g) v.1
  rw [map_mul]
  rfl

theorem Symmetry.homologyMap_one {x : L} (h : σ.order 1 x = x)
    (z : singularHomology F q (TopCat.of (A.upperOpen x))) : σ.homologyMap F q 1 h z = z := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj F).map_id _) z)
  refine congrArg (fun f => singularHomologyMap F q f z)
    (ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_)
  change σ.linear 1 v.1 = v.1
  rw [map_one]
  rfl

theorem Symmetry.homologyMap_mem (g : G) {x y : L} (h : σ.order g x = y) (k : A.localPart F q x) :
    σ.homologyMap F q g h k.1 ∈ A.localPart F q y := by
  rw [← A.map_localPart (σ.mem_iff g) h]
  exact ⟨k.1, k.2, rfl⟩

omit [BoundedOrder L] [Fintype L] [FiniteDimensional ℝ V] in
theorem Symmetry.order_apply_inv_self (g : G) (a : L) : σ.order g (σ.order g⁻¹ a) = a := by
  rw [← σ.order_mul_apply, mul_inv_cancel, map_one]
  rfl

variable (F q) in
/-- **The equivariant decomposition of the homology of the complement.** Let a finite group `G` act
linearly on `V` and permute the subspaces of a system with the complement `M`, and let the
multiplication by the order of `G` be bijective on `F`. Then there is an isomorphism of `H_q(M; F)`
with the product of the groups `A.localPart F q x` that is compatible with the action of `G`: the
coordinate of `g_* z` at `g x` is the image under `g_*` of the coordinate of `z` at `x`. -/
theorem Symmetry.exists_equivariant_pi [Finite G] (htop : A.space ⊤ = ⊤)
    (hF : Function.Bijective fun a : F => Nat.card G • a) :
    ∃ E : singularHomology F q (TopCat.of (A.upperOpen ⊥)) ≃+ ∀ x, A.localPart F q x,
      (∀ (g : G) (z) {x y : L} (h : σ.order g x = y),
        (E (σ.homologyMap F q g (σ.order g).map_bot z) y).1 = σ.homologyMap F q g h (E z x).1) ∧
      ∀ z x, (∀ y, x < y → A.restrictHomology F q (bot_le (a := y)) z = 0) →
        (E z x).1 = A.restrictHomology F q (bot_le (a := x)) z := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨e, he₁, he₂⟩ := A.exists_equiv_pi_localPart F q htop
  let B := fun (g : G) => σ.homologyMap F q g (σ.order g).map_bot
  have hB : ∀ (g : G) (y : L) z, A.restrictHomology F q (bot_le (a := y)) z = 0 →
      A.restrictHomology F q (bot_le (a := σ.order g y)) (B g z) = 0 := fun g y z hz => by
    rw [A.restrictHomology_linearHomology (σ.mem_iff g) (σ.order g).map_bot rfl bot_le bot_le, hz,
      map_zero]
  -- the translates of the isomorphism
  let t : ∀ (g : G) (x : L), singularHomology F q (TopCat.of (A.upperOpen ⊥)) →+
      A.localPart F q x := fun g x =>
    { toFun := fun z => ⟨σ.homologyMap F q g (σ.order_apply_inv_self g x)
        (e (B g⁻¹ z) (σ.order g⁻¹ x)).1, σ.homologyMap_mem g _ _⟩
      map_zero' := Subtype.ext (by simp only [map_zero, Pi.zero_apply, Submodule.coe_zero])
      map_add' := fun z z' => Subtype.ext (by
        simp only [map_add, Pi.add_apply, Submodule.coe_add]) }
  have ht : ∀ g x z {a : L} (ha : σ.order g a = x), (t g x z).1 =
      σ.homologyMap F q g ha (e (B g⁻¹ z) a).1 := fun g x z a ha => by
    obtain rfl : a = σ.order g⁻¹ x := by rw [← ha, σ.order_inv_apply_self]
    rfl
  let S : singularHomology F q (TopCat.of (A.upperOpen ⊥)) →+ ∀ x, A.localPart F q x :=
    AddMonoidHom.pi fun x => ∑ g, t g x
  have hS : ∀ z x, S z x = ∑ g, t g x z := fun z x => AddMonoidHom.finsetSum_apply _ _ _
  let D : (∀ x, A.localPart F q x) ≃+ ∀ x, A.localPart F q x :=
    AddEquiv.piCongrRight fun x => AddEquiv.ofBijective
      (nsmulAddMonoidHom (α := A.localPart F q x) (Nat.card G)) (A.bijective_nsmul_localPart q hF x)
  have hD : ∀ f x, Nat.card G • D.symm f x = f x := fun f x => congrFun (D.apply_symm_apply f) x
  let T := D.symm.toAddMonoidHom.comp S
  have hT : ∀ z x, Nat.card G • T z x = S z x := fun z x => hD (S z) x
  have hinj := fun x => (A.bijective_nsmul_localPart q hF x).1
  have hT₁ : ∀ z y, A.restrictHomology F q (bot_le (a := y)) z = 0 → ∀ w, y ≤ w → T z w = 0 := by
    intro z y hz w hw
    refine hinj w ?_
    change Nat.card G • T z w = Nat.card G • (0 : A.localPart F q w)
    rw [hT, hS, nsmul_zero]
    refine Finset.sum_eq_zero fun g _ => Subtype.ext ?_
    rw [ht g w z (σ.order_apply_inv_self g w),
      (he₁ _ _).1 (hB g⁻¹ y z hz) _ ((σ.order g⁻¹).monotone hw)]
    exact map_zero _
  have hT₂ : ∀ z x, (∀ y, x < y → A.restrictHomology F q (bot_le (a := y)) z = 0) →
      (T z x).1 = A.restrictHomology F q (bot_le (a := x)) z := by
    intro z x hz
    let k : A.localPart F q x := ⟨_, A.restrict_mem_localPart hz⟩
    refine congrArg Subtype.val (hinj x (a₂ := k) ?_)
    change Nat.card G • T z x = Nat.card G • k
    rw [hT, hS]
    have h₃ : ∀ g, t g x z = k := fun g => Subtype.ext (by
      rw [ht g x z (σ.order_apply_inv_self g x), he₂ _ _ fun y hy => ?_]
      · rw [A.restrictHomology_linearHomology (σ.mem_iff g⁻¹) (σ.order g⁻¹).map_bot rfl bot_le
          bot_le]
        refine (σ.homologyMap_homologyMap g⁻¹ g rfl _
          (by rw [mul_inv_cancel, map_one]; rfl) _).trans
          ?_
        have h₄ : ∀ (g' : G) (h : σ.order g' x = x), g' = 1 →
            σ.homologyMap F q g' h (A.restrictHomology F q bot_le z) =
              A.restrictHomology F q bot_le z := by
          rintro _ h rfl
          exact σ.homologyMap_one h _
        exact h₄ _ _ (mul_inv_cancel g)
      · have h₄ := hB g⁻¹ (σ.order g y) z (hz _ ?_)
        · rwa [σ.order_inv_apply_self] at h₄
        · rw [← σ.order_apply_inv_self g x]
          exact (σ.order g).lt_iff_lt.2 hy)
    rw [Finset.sum_congr rfl fun g _ => h₃ g, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
  refine ⟨AddEquiv.ofBijective T (A.bijective_of_compatible htop T hT₁ hT₂), ?_, hT₂⟩
  intro g z x y h
  change (T (B g z) y).1 = σ.homologyMap F q g h (T z x).1
  have h₃ : T (B g z) y = ⟨_, σ.homologyMap_mem g h (T z x)⟩ := by
    refine hinj y (Subtype.ext ?_)
    change (Nat.card G • T (B g z) y).1 = Nat.card G • σ.homologyMap F q g h (T z x).1
    rw [hT, hS, ← map_nsmul]
    refine Eq.trans ?_ (congrArg (fun k : A.localPart F q x => σ.homologyMap F q g h k.1)
      (hT z x).symm)
    rw [hS, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun g' => ?_).symm
    change σ.homologyMap F q g h (t g' x z).1 = (t (g * g') y (B g z)).1
    have h₄ : σ.order (g * g') (σ.order g'⁻¹ x) = y := by
      rw [σ.order_mul_apply, σ.order_apply_inv_self, h]
    rw [ht g' x z (σ.order_apply_inv_self g' x), ht (g * g') y _ h₄,
      σ.homologyMap_homologyMap g' g _ h h₄]
    have h₅ : B (g * g')⁻¹ (B g z) = B g'⁻¹ z := by
      refine (σ.homologyMap_homologyMap g (g * g')⁻¹ (σ.order g).map_bot
        (σ.order (g * g')⁻¹).map_bot (σ.order _).map_bot z).trans ?_
      have h₆ : (g * g')⁻¹ * g = g'⁻¹ := by group
      have h₇ : ∀ (a b : G), a = b → B a z = B b z := fun a b hab => by rw [hab]
      exact h₇ _ _ h₆
    rw [h₅]
  exact congrArg Subtype.val h₃

end FlatSystem

end TopComb
