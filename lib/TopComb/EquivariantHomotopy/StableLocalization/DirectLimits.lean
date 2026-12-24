module

public import TopComb.EquivariantHomotopy.StableLocalization.LocalizationTheorem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The localization of a stable equivariant theory as a direct limit

Let `S` be a class of complex representations of the finite group `G` which contains `0` and is
closed under direct sums and isomorphisms. A cofinal sequence in `S`
(`TopComb.CofinalSequence`) consists of representations `V₀, V₁, …` of the class `S` with
`V_{i+1} ≅ V_i ⊕ W_i`, such that each representation of `S` is isomorphic to a direct summand of
some `V_i`. The localizations at the Euler classes are direct limits (T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 195):

* `TopComb.StableCohomologyTheory.directLimitEquiv`: `(S⁻¹h^*(X))_a` is the direct limit of the
  groups `h^{a+V_i}(X)` and the multiplications with the Euler classes of the `W_i`;
* `TopComb.StableHomologyTheory.directLimitEquiv`: `(S⁻¹h_*(X))_a` is the direct limit of the groups
  `h_{a-V_i}(X)` and the multiplications with the Euler classes of the `W_i`;
* `TopComb.StableHomologyTheory.sphereLimitEquiv`: `(S⁻¹h_*(X))_a` is the direct limit of the groups
  `h_a(S^{V_i} ∧ X)` and the maps induced by the inclusions `V_i ⊂ V_{i+1}`. The canonical map
  `h_a(X) → (S⁻¹h_*(X))_a` corresponds to the maps induced by the zero sections `X → S^{V_i} ∧ X`
  (`TopComb.StableHomologyTheory.sphereLimitEquiv_of_zeroHom`).

Since `S^V` is the quotient of the unit disk `DV` by the unit sphere `SV`, the group
`h_a(S^V ∧ X)` is the group `h_a((DV, SV) × X)` of the book.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G]

/-- **A cofinal sequence** in the class `S` of representations (T. tom Dieck, *Transformation
Groups*, p. 195): representations `V_i` of the class `S`, representations `W_i` and isomorphisms
`V_i ⊕ W_i ≅ V_{i+1}`, such that each representation of the class `S` is isomorphic to a direct
summand of some `V_i`. -/
structure CofinalSequence (S : AddSubmonoid (ComplexRepClass G)) where
  /-- The representations `V_i`. -/
  V : ℕ → ComplexRep G
  /-- The representations `W_i`. -/
  W : ℕ → ComplexRep G
  /-- The isomorphisms `V_i ⊕ W_i ≅ V_{i+1}`. -/
  iso : ∀ i, (V i).prod (W i) ≃ₗ[ℂ] V (i + 1)
  iso_smul : ∀ i (g : G) p, iso i (g • p) = g • iso i p
  mem : ∀ i, ComplexRepClass.mk (V i) ∈ S
  cofinal : ∀ U : ComplexRep G, ComplexRepClass.mk U ∈ S →
    ∃ i, ∃ R : ComplexRep G, (V i).IsIsomorphic (U.prod R)

namespace CofinalSequence

variable {S : AddSubmonoid (ComplexRepClass G)} (c : CofinalSequence S)

theorem mk_succ (i : ℕ) : ComplexRepClass.mk (c.V (i + 1)) =
    ComplexRepClass.mk (c.V i) + ComplexRepClass.mk (c.W i) :=
  (ComplexRepClass.mk_eq_mk_iff.2 ⟨c.iso i, c.iso_smul i⟩).symm

theorem exists_eq_add (s : ComplexRepClass G) (hs : s ∈ S) :
    ∃ i r, ComplexRepClass.mk (c.V i) = s + r := by
  induction s using ComplexRepClass.induction with | _ U
  obtain ⟨i, R, hR⟩ := c.cofinal U hs
  exact ⟨i, .mk R, ComplexRepClass.mk_eq_mk_iff.2 hR⟩

/-! ### The spaces `S^{V_i} ∧ X` -/

variable {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsSuspensionStable C)
  (X : C.FullSubcategory)

/-- **The map `S^{V_i} ∧ X → S^{V_{i+1}} ∧ X`** induced by the inclusion `V_i ⊂ V_{i+1}`, as the
composite of the zero section of `W_i` and the homeomorphisms
`S^{V_i} ∧ S^{W_i} ∧ X ≅ S^{V_i ⊕ W_i} ∧ X ≅ S^{V_{i+1}} ∧ X`; see
`TopComb.CofinalSequence.sphereIncl_apply`. -/
def sphereIncl (i : ℕ) : hC.obj (c.V i) X ⟶ hC.obj (c.V (i + 1)) X :=
  suspHom hC (c.V i) (zeroHom hC (c.W i) X) ≫ prodHom hC (c.V i) (c.W i) X ≫
    congrHom hC (c.iso i) (c.iso_smul i) X

/-- The map `S^{V_i} ∧ X → S^{V_{i+1}} ∧ X` is given by `v ∧ x ↦ (v, 0) ∧ x`. -/
theorem sphereIncl_apply (i : ℕ) (v : c.V i) (x : X.obj) :
    (map (c.sphereIncl hC X i).hom).1 (Smash.mk (v : OnePoint (c.V i)) x) =
      Smash.mk ((c.iso i ((v, 0) : c.V i × c.W i) : c.V (i + 1)) : OnePoint (c.V (i + 1))) x :=
  congrArg (map (suspensionCongr (c.iso i) (c.iso_smul i) X.obj)).1
    (suspension_map_zeroSection_prod_apply (c.W i) (c.V i) X.obj v x)

/-- The sequence of the spaces `S^{V_i} ∧ X` and the maps induced by the inclusions. -/
def spheres : ℕ ⥤ C.FullSubcategory := Functor.ofSequence (c.sphereIncl hC X)

end CofinalSequence

variable [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A] {S : AddSubmonoid (ComplexRepClass G)}

/-! ### Cohomology -/

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, v, w} C A) (hC : IsSuspensionStable C)
  (c : CofinalSequence S) (X : C.FullSubcategory) (a : A)

/-- The maps `h^{a+V_i}(X) → h^{a+V_j}(X)`, `i ≤ j`, given by multiplication with the Euler classes
of `W_i, …, W_{j-1}`. -/
def eulerTransition (i j : ℕ) (h : i ≤ j) :
    (T.h (a + T.ρ (c.V i).repClass)).obj (.op X) →+ (T.h (a + T.ρ (c.V j).repClass)).obj (.op X) :=
  (T.eulerAction hC X).transition (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a c.mk_succ
    i j h

theorem of_eulerTransition (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X)) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ (T.eulerTransition hC c X a i j h x) =
      (T.eulerAction hC X).op (GradedMonoidAction.step (fun i ↦ .mk (c.W i)) i j)
        (DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ x) :=
  (T.eulerAction hC X).of_transition (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a
    c.mk_succ h x

/-- The map `h^{a+V_i}(X) → h^{a+V_{i+1}}(X)` is the multiplication with the Euler class of
`W_i`. -/
theorem of_eulerTransition_succ (i : ℕ) (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X)) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _
        (T.eulerTransition hC c X a i (i + 1) i.le_succ x) =
      DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ (T.eulerMap hC (c.W i) _ X x) := by
  refine (T.of_eulerTransition hC c X a i (i + 1) i.le_succ x).trans ?_
  rw [GradedMonoidAction.step, Nat.Ico_succ_singleton, Finset.sum_singleton]
  exact T.euler_of hC (c.W i) X _ x

/-- **The localization of a stable cohomology theory as a direct limit** (T. tom Dieck,
*Transformation Groups*, p. 195): `(S⁻¹h^*(X))_a` is the direct limit of the groups `h^{a+V_i}(X)`
and the multiplications with the Euler classes of the `W_i`. The class of `x ∈ h^{a+V_i}(X)` is the
fraction `x / e(V_i)`. -/
def directLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h (a + T.ρ (c.V i).repClass)).obj (.op X))
      (T.eulerTransition hC c X a) ≃+ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).directLimitEquiv (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a
    c.mk_succ c.mem c.exists_eq_add

theorem directLimitEquiv_of (i : ℕ) (x : (T.h (a + T.ρ (c.V i).repClass)).obj (.op X)) :
    (T.directLimitEquiv hC c X a (AddCommGroup.DirectLimit.of _ _ i x) : T.Localized hC S X) =
      (T.eulerAction hC X).frac (.of (fun a ↦ (T.h a).obj (.op X)) _ x) ⟨.mk (c.V i), c.mem i⟩ :=
  (T.eulerAction hC X).directLimitEquiv_of (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a
    c.mk_succ c.mem c.exists_eq_add i x

end StableCohomologyTheory

/-! ### Homology -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, v, w} C A) (hC : IsSuspensionStable C)
  (c : CofinalSequence S) (X : C.FullSubcategory) (a : A)

/-- The maps `h_{a-V_i}(X) → h_{a-V_j}(X)`, `i ≤ j`, given by multiplication with the Euler classes
of `W_i, …, W_{j-1}`. -/
def eulerTransition (i j : ℕ) (h : i ≤ j) :
    (T.h (a + -T.ρ (c.V i).repClass)).obj X →+ (T.h (a + -T.ρ (c.V j).repClass)).obj X :=
  (T.eulerAction hC X).transition (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a c.mk_succ
    i j h

theorem of_eulerTransition (i j : ℕ) (h : i ≤ j) (x : (T.h (a + -T.ρ (c.V i).repClass)).obj X) :
    DirectSum.of (fun a ↦ (T.h a).obj X) _ (T.eulerTransition hC c X a i j h x) =
      (T.eulerAction hC X).op (GradedMonoidAction.step (fun i ↦ .mk (c.W i)) i j)
        (DirectSum.of (fun a ↦ (T.h a).obj X) _ x) :=
  (T.eulerAction hC X).of_transition (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a
    c.mk_succ h x

/-- The map `h_{a-V_i}(X) → h_{a-V_{i+1}}(X)` is the multiplication with the Euler class of
`W_i`. -/
theorem of_eulerTransition_succ (i : ℕ) (x : (T.h (a + -T.ρ (c.V i).repClass)).obj X) :
    DirectSum.of (fun a ↦ (T.h a).obj X) _ (T.eulerTransition hC c X a i (i + 1) i.le_succ x) =
      DirectSum.of (fun a ↦ (T.h a).obj X) _ (T.eulerMap hC (c.W i) _ X x) := by
  refine (T.of_eulerTransition hC c X a i (i + 1) i.le_succ x).trans ?_
  rw [GradedMonoidAction.step, Nat.Ico_succ_singleton, Finset.sum_singleton]
  exact T.euler_of hC (c.W i) X _ x

/-- **The localization of a stable homology theory as a direct limit** (T. tom Dieck,
*Transformation Groups*, p. 195): `(S⁻¹h_*(X))_a` is the direct limit of the groups `h_{a-V_i}(X)`
and the multiplications with the Euler classes of the `W_i`. The class of `x ∈ h_{a-V_i}(X)` is the
fraction `x / e(V_i)`. -/
def directLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h (a + -T.ρ (c.V i).repClass)).obj X)
      (T.eulerTransition hC c X a) ≃+ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).directLimitEquiv (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a
    c.mk_succ c.mem c.exists_eq_add

theorem directLimitEquiv_of (i : ℕ) (x : (T.h (a + -T.ρ (c.V i).repClass)).obj X) :
    (T.directLimitEquiv hC c X a (AddCommGroup.DirectLimit.of _ _ i x) : T.Localized hC S X) =
      (T.eulerAction hC X).frac (.of (fun a ↦ (T.h a).obj X) _ x) ⟨.mk (c.V i), c.mem i⟩ :=
  (T.eulerAction hC X).directLimitEquiv_of (v := fun i ↦ .mk (c.V i)) (w := fun i ↦ .mk (c.W i)) a
    c.mk_succ c.mem c.exists_eq_add i x

/-- The map induced by `S^{V_i} ∧ X → S^{V_{i+1}} ∧ X` corresponds under the suspension
isomorphisms to the multiplication with the Euler class of `W_i`. -/
theorem push_sphereIncl_susp (i : ℕ) (x) :
    T.push (c.sphereIncl hC X i) (T.susp hC (c.V i) X x) =
      T.susp hC (c.V (i + 1)) X (T.euler hC (c.W i) X x) := by
  rw [CofinalSequence.sphereIncl, push_comp, push_comp, ← susp_naturality, ← susp_euler, susp_prod,
    susp_congr]

theorem push_spheres_susp {i j : ℕ} (h : i ≤ j) (x) :
    T.push ((c.spheres hC X).map (homOfLE h)) (T.susp hC (c.V i) X x) =
      T.susp hC (c.V j) X ((T.eulerAction hC X).op
        (GradedMonoidAction.step (fun i ↦ .mk (c.W i)) i j) x) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [GradedMonoidAction.step, Finset.Ico_self, Finset.sum_empty, GradedMonoidAction.op_zero]
    exact (congrArg (fun f ↦ T.push f _) ((c.spheres hC X).map_id i)).trans (T.push_id _ _)
  | succ j h ih =>
    have h1 : (c.spheres hC X).map (homOfLE (Nat.le_succ_of_le h)) =
        (c.spheres hC X).map (homOfLE h) ≫ c.sphereIncl hC X j := by
      rw [← Functor.ofSequence_map_homOfLE_succ (c.sphereIncl hC X) j]
      exact (c.spheres hC X).map_comp (homOfLE h) (homOfLE j.le_succ)
    have h2 : GradedMonoidAction.step (fun i ↦ ComplexRepClass.mk (c.W i)) i (j + 1) =
        .mk (c.W j) + GradedMonoidAction.step (fun i ↦ .mk (c.W i)) i j :=
      (Finset.sum_Ico_succ_top h _).trans (add_comm _ _)
    rw [h2, GradedMonoidAction.op_add]
    refine (congrArg (fun f ↦ T.push f _) h1).trans ((T.push_comp _ _ _).trans ?_)
    exact (congrArg _ ih).trans (T.push_sphereIncl_susp hC c X j _)

/-- The maps `h_a(S^{V_i} ∧ X) → h_a(S^{V_j} ∧ X)`, `i ≤ j`, induced by the inclusions. -/
def sphereTransition (i j : ℕ) (h : i ≤ j) :
    (T.h a).obj (hC.obj (c.V i) X) →+ (T.h a).obj (hC.obj (c.V j) X) :=
  ((T.h a).map ((c.spheres hC X).map (homOfLE h))).hom

/-- The suspension isomorphism `h_{a-V}(X) ≅ h_a(S^V ∧ X)`. -/
def suspEquiv (V : ComplexRep G) :
    (T.h (a + -T.ρ V.repClass)).obj X ≃+ (T.h a).obj (hC.obj V X) :=
  have := T.isIso_σRep V (a + -T.ρ V.repClass) X (hC.obj V X).property
  AddEquiv.ofBijective (T.σRep V (a + -T.ρ V.repClass) X (hC.obj V X).property ≫
      (eqToHom (congrArg T.h (neg_add_cancel_right a _))).app _).hom
    (ConcreteCategory.bijective_of_isIso (T.σRep V (a + -T.ρ V.repClass) X (hC.obj V X).property ≫
      (eqToHom (congrArg T.h (neg_add_cancel_right a _))).app _))

theorem of_suspEquiv (V : ComplexRep G) (x : (T.h (a + -T.ρ V.repClass)).obj X) :
    DirectSum.of (fun a ↦ (T.h a).obj (hC.obj V X)) a (T.suspEquiv hC X a V x) =
      T.susp hC V X (.of (fun a ↦ (T.h a).obj X) _ x) :=
  (of_eqToHom_app T.h (neg_add_cancel_right a _) _ _ _).trans (T.susp_of hC V X _ x).symm

theorem of_sphereTransition (i j : ℕ) (h : i ≤ j) (y : (T.h a).obj (hC.obj (c.V i) X)) :
    DirectSum.of (fun a ↦ (T.h a).obj (hC.obj (c.V j) X)) a (T.sphereTransition hC c X a i j h y) =
      T.push ((c.spheres hC X).map (homOfLE h))
        (DirectSum.of (fun a ↦ (T.h a).obj (hC.obj (c.V i) X)) a y) :=
  (T.push_of ((c.spheres hC X).map (homOfLE h)) a y).symm

/-- The suspension isomorphisms are compatible with the maps of the two direct systems. -/
theorem suspEquiv_eulerTransition (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + -T.ρ (c.V i).repClass)).obj X) :
    T.suspEquiv hC X a (c.V j) (T.eulerTransition hC c X a i j h x) =
      T.sphereTransition hC c X a i j h (T.suspEquiv hC X a (c.V i) x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.obj (c.V j) X)) a ?_
  rw [of_suspEquiv, of_sphereTransition, of_suspEquiv, of_eulerTransition]
  exact (T.push_spheres_susp hC c X h _).symm

/-- The suspension isomorphisms identify the direct limits of the groups `h_{a-V_i}(X)` and
`h_a(S^{V_i} ∧ X)`. -/
def suspLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h (a + -T.ρ (c.V i).repClass)).obj X)
      (T.eulerTransition hC c X a) ≃+
    AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.obj (c.V i) X))
      (T.sphereTransition hC c X a) :=
  AddCommGroup.DirectLimit.congr (G := fun i ↦ (T.h (a + -T.ρ (c.V i).repClass)).obj X)
    (G' := fun i ↦ (T.h a).obj (hC.obj (c.V i) X)) (fun i ↦ T.suspEquiv hC X a (c.V i))
    fun i j h ↦ AddMonoidHom.ext fun x ↦ T.suspEquiv_eulerTransition hC c X a i j h x

theorem suspLimitEquiv_of (i : ℕ) (x : (T.h (a + -T.ρ (c.V i).repClass)).obj X) :
    T.suspLimitEquiv hC c X a (AddCommGroup.DirectLimit.of _ _ i x) =
      AddCommGroup.DirectLimit.of _ _ i (T.suspEquiv hC X a (c.V i) x) :=
  AddCommGroup.DirectLimit.congr_apply_of (G := fun i ↦ (T.h (a + -T.ρ (c.V i).repClass)).obj X)
    (G' := fun i ↦ (T.h a).obj (hC.obj (c.V i) X)) (fun i ↦ T.suspEquiv hC X a (c.V i))
    (fun i j h ↦ AddMonoidHom.ext fun x ↦ T.suspEquiv_eulerTransition hC c X a i j h x) x

/-- **The localization of a stable homology theory as a direct limit over spheres** (T. tom Dieck,
*Transformation Groups*, p. 195): `(S⁻¹h_*(X))_a` is the direct limit of the groups
`h_a(S^{V_i} ∧ X) = h_a((DV_i, SV_i) × X)` and the maps induced by the inclusions
`V_i ⊂ V_{i+1}`. -/
def sphereLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.obj (c.V i) X))
      (T.sphereTransition hC c X a) ≃+ T.localizedPiece hC S X a :=
  (T.suspLimitEquiv hC c X a).symm.trans (T.directLimitEquiv hC c X a)

theorem sphereLimitEquiv_of (i : ℕ) (x : (T.h (a + -T.ρ (c.V i).repClass)).obj X) :
    (T.sphereLimitEquiv hC c X a (AddCommGroup.DirectLimit.of _ _ i
      (T.suspEquiv hC X a (c.V i) x)) : T.Localized hC S X) =
        (T.eulerAction hC X).frac (.of (fun a ↦ (T.h a).obj X) _ x) ⟨.mk (c.V i), c.mem i⟩ := by
  rw [← T.directLimitEquiv_of hC c X a i x, ← suspLimitEquiv_of]
  exact congrArg (fun z ↦ (T.directLimitEquiv hC c X a z : T.Localized hC S X))
    ((T.suspLimitEquiv hC c X a).symm_apply_apply _)

/-- **The canonical map in terms of spheres** (T. tom Dieck, *Transformation Groups*, p. 195): the
canonical map `h_a(X) → (S⁻¹h_*(X))_a` corresponds to the map
`h_a(X) → h_a(S^{V_i} ∧ X)` induced by the zero section, for each `i`. -/
theorem sphereLimitEquiv_of_zeroHom (i : ℕ) (x : (T.h a).obj X) :
    (T.sphereLimitEquiv hC c X a (AddCommGroup.DirectLimit.of _ _ i
      ((T.h a).map (zeroHom hC (c.V i) X) x)) : T.Localized hC S X) =
        T.toLocalized hC S X a x := by
  obtain ⟨y, hy⟩ := (T.suspEquiv hC X a (c.V i)).surjective ((T.h a).map (zeroHom hC (c.V i) X) x)
  rw [← hy, sphereLimitEquiv_of]
  have h1 : DirectSum.of (fun a ↦ (T.h a).obj X) _ y =
      (T.eulerAction hC X).op (.mk (c.V i)) (.of (fun a ↦ (T.h a).obj X) a x) := by
    refine T.susp_injective hC (c.V i) X ?_
    rw [← of_suspEquiv, hy, eulerAction_op, susp_euler, push_of]
  rw [h1]
  exact (T.eulerAction hC X).frac_op _ 0 ⟨_, c.mem i⟩ (zero_add _).symm

end StableHomologyTheory

end TopComb
