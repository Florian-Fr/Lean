module

public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationTheorem
public import TopComb.EquivariantHomotopy.LocalizationLie.RepresentationCancellation
public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits

/-!
# The localization as a direct limit, for theories over a class of representations

Let `𝒜` be a class of complex representations of the group `G` and `S` a class of representations
which belong to `𝒜`, closed under direct sums. For a cofinal sequence `V_0, V_1, …` in `S`, with
`V_{i+1} ≅ V_i ⊕ W_i` (`TopComb.CofinalSequence`), the localizations of a stable theory over `𝒜` at
the Euler classes are direct limits (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p.
195):

* `TopComb.StableCohomologyTheoryOver.directLimitEquiv`: `(S⁻¹h^*(X))_a` is the direct limit of the
  groups `h^{a+V_i}(X)` and the multiplications with the Euler classes of the `W_i`;
* `TopComb.StableHomologyTheoryOver.directLimitEquiv`: `(S⁻¹h_*(X))_a` is the direct limit of the
  groups `h_{a-V_i}(X)` and the multiplications with the Euler classes of the `W_i`;
* `TopComb.StableHomologyTheoryOver.sphereLimitEquiv`: `(S⁻¹h_*(X))_a` is the direct limit of the
  groups `h_a(S^{V_i} ∧ X)` and the maps induced by the inclusions `V_i ⊂ V_{i+1}`. The canonical
  map `h_a(X) → (S⁻¹h_*(X))_a` corresponds to the maps induced by the zero sections
  `X → S^{V_i} ∧ X` (`TopComb.StableHomologyTheoryOver.sphereLimitEquiv_of_zeroHom`).

A class `S` with countably many isomorphism classes has a cofinal sequence
(`TopComb.CofinalSequence.nonempty_of_countable`); for a compact Lie group this holds for each class
of continuous representations.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {S : AddSubmonoid (ComplexRepClass G)}

namespace CofinalSequence

variable (c : CofinalSequence S) (hSA : S ≤ 𝒜.toAddSubmonoid)

include hSA in
/-- The representations `V_i` belong to `𝒜`. -/
theorem V_mem (i : ℕ) : c.V i ∈ 𝒜 := hSA (c.mem i)

include hSA in
/-- The representations `W_i` belong to `𝒜`. -/
theorem W_mem (i : ℕ) : c.W i ∈ 𝒜 := right_mem ⟨c.iso i, c.iso_smul i⟩ (c.V_mem hSA (i + 1))

/-- The element of the Grothendieck group given by `V_i`. -/
abbrev degree (i : ℕ) : 𝒜.RepGroup := classHom 𝒜 (classMk (c.V_mem hSA i))

/-- In the monoid of the isomorphism classes `V_{i+1} = V_i + W_i`. -/
theorem classMk_succ (i : ℕ) : classMk (c.V_mem hSA (i + 1)) =
    classMk (c.V_mem hSA i) + classMk (c.W_mem hSA i) := Subtype.ext (c.mk_succ i)

/-- Each element of the class `S` is a summand of some `V_i`. -/
theorem exists_classMk_eq_add (s : 𝒜.toAddSubmonoid) (hs : s ∈ S.within 𝒜) :
    ∃ i r, classMk (c.V_mem hSA i) = s + r := by
  obtain ⟨U, hU, rfl⟩ := exists_classMk_eq s
  obtain ⟨i, R, hR⟩ := c.cofinal U hs
  obtain ⟨e, he⟩ := hR.symm
  have h : R ∈ 𝒜 := right_mem ⟨e, he⟩ (c.V_mem hSA i)
  exact ⟨i, classMk h, Subtype.ext (ComplexRepClass.mk_eq_mk_iff.2 hR)⟩

end CofinalSequence

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A) (hC : IsSuspensionStable C)
  (hSA : S ≤ 𝒜.toAddSubmonoid) (c : CofinalSequence S) (X : C.FullSubcategory) (a : A)

/-- The maps `h^{a+V_i}(X) → h^{a+V_j}(X)`, `i ≤ j`, given by multiplication with the Euler classes
of `W_i, …, W_{j-1}`. -/
def eulerTransition (i j : ℕ) (h : i ≤ j) :
    (T.h (a + T.ρ (c.degree hSA i))).obj (.op X) →+ (T.h (a + T.ρ (c.degree hSA j))).obj (.op X) :=
  (T.eulerAction hC X).transition (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a (c.classMk_succ hSA)
    i j h

/-- The maps of the direct system in terms of the action by Euler classes. -/
theorem of_eulerTransition (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + T.ρ (c.degree hSA i))).obj (.op X)) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ (T.eulerTransition hC hSA c X a i j h x) =
      (T.eulerAction hC X).op (GradedMonoidAction.step (fun i ↦ classMk (c.W_mem hSA i)) i j)
        (DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ x) :=
  (T.eulerAction hC X).of_transition (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a
    (c.classMk_succ hSA) h x

/-- The map `h^{a+V_i}(X) → h^{a+V_{i+1}}(X)` is the multiplication with the Euler class of
`W_i`. -/
theorem of_eulerTransition_succ (i : ℕ) (x : (T.h (a + T.ρ (c.degree hSA i))).obj (.op X)) :
    DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _
        (T.eulerTransition hC hSA c X a i (i + 1) i.le_succ x) =
      DirectSum.of (fun a ↦ (T.h a).obj (.op X)) _ (T.eulerMap hC (c.W_mem hSA i) _ X x) := by
  refine (T.of_eulerTransition hC hSA c X a i (i + 1) i.le_succ x).trans ?_
  rw [GradedMonoidAction.step, Nat.Ico_succ_singleton, Finset.sum_singleton]
  exact (T.eulerAction_op hC X (c.W_mem hSA i) _).trans (T.euler_of hC (c.W_mem hSA i) X _ x)

/-- **The localization of a stable cohomology theory as a direct limit** (T. tom Dieck,
*Transformation Groups*, p. 195): `(S⁻¹h^*(X))_a` is the direct limit of the groups `h^{a+V_i}(X)`
and the multiplications with the Euler classes of the `W_i`. The class of `x ∈ h^{a+V_i}(X)` is the
fraction `x / e(V_i)`. -/
def directLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h (a + T.ρ (c.degree hSA i))).obj (.op X))
      (T.eulerTransition hC hSA c X a) ≃+ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).directLimitEquiv (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a
    (c.classMk_succ hSA) (fun i ↦ c.mem i) (c.exists_classMk_eq_add hSA)

/-- The class of `x` in the group with index `i` is mapped to the fraction `x / e(V_i)`. -/
theorem directLimitEquiv_of (i : ℕ) (x : (T.h (a + T.ρ (c.degree hSA i))).obj (.op X)) :
    (T.directLimitEquiv hC hSA c X a (AddCommGroup.DirectLimit.of _ _ i x) : T.Localized hC S X) =
      (T.eulerAction hC X).frac (.of (fun a ↦ (T.h a).obj (.op X)) _ x) ⟨classMk (c.V_mem hSA i),
        c.mem i⟩ :=
  (T.eulerAction hC X).directLimitEquiv_of (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a
    (c.classMk_succ hSA) (fun i ↦ c.mem i) (c.exists_classMk_eq_add hSA) i x

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A) (hC : IsSuspensionStable C)
  (hSA : S ≤ 𝒜.toAddSubmonoid) (c : CofinalSequence S) (X : C.FullSubcategory) (a : A)

/-- The maps `h_{a-V_i}(X) → h_{a-V_j}(X)`, `i ≤ j`, given by multiplication with the Euler classes
of `W_i, …, W_{j-1}`. -/
def eulerTransition (i j : ℕ) (h : i ≤ j) :
    (T.h (a + -T.ρ (c.degree hSA i))).obj X →+ (T.h (a + -T.ρ (c.degree hSA j))).obj X :=
  (T.eulerAction hC X).transition (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a (c.classMk_succ hSA)
    i j h

/-- The maps of the direct system in terms of the action by Euler classes. -/
theorem of_eulerTransition (i j : ℕ) (h : i ≤ j) (x : (T.h (a + -T.ρ (c.degree hSA i))).obj X) :
    DirectSum.of (fun a ↦ (T.h a).obj X) _ (T.eulerTransition hC hSA c X a i j h x) =
      (T.eulerAction hC X).op (GradedMonoidAction.step (fun i ↦ classMk (c.W_mem hSA i)) i j)
        (DirectSum.of (fun a ↦ (T.h a).obj X) _ x) :=
  (T.eulerAction hC X).of_transition (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a
    (c.classMk_succ hSA) h x

/-- The map `h_{a-V_i}(X) → h_{a-V_{i+1}}(X)` is the multiplication with the Euler class of
`W_i`. -/
theorem of_eulerTransition_succ (i : ℕ) (x : (T.h (a + -T.ρ (c.degree hSA i))).obj X) :
    DirectSum.of (fun a ↦ (T.h a).obj X) _ (T.eulerTransition hC hSA c X a i (i + 1) i.le_succ x) =
      DirectSum.of (fun a ↦ (T.h a).obj X) _ (T.eulerMap hC (c.W_mem hSA i) _ X x) := by
  refine (T.of_eulerTransition hC hSA c X a i (i + 1) i.le_succ x).trans ?_
  rw [GradedMonoidAction.step, Nat.Ico_succ_singleton, Finset.sum_singleton]
  exact (T.eulerAction_op hC X (c.W_mem hSA i) _).trans (T.euler_of hC (c.W_mem hSA i) X _ x)

/-- **The localization of a stable homology theory as a direct limit** (T. tom Dieck,
*Transformation Groups*, p. 195): `(S⁻¹h_*(X))_a` is the direct limit of the groups `h_{a-V_i}(X)`
and the multiplications with the Euler classes of the `W_i`. The class of `x ∈ h_{a-V_i}(X)` is the
fraction `x / e(V_i)`. -/
def directLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h (a + -T.ρ (c.degree hSA i))).obj X)
      (T.eulerTransition hC hSA c X a) ≃+ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).directLimitEquiv (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a
    (c.classMk_succ hSA) (fun i ↦ c.mem i) (c.exists_classMk_eq_add hSA)

/-- The class of `x` in the group with index `i` is mapped to the fraction `x / e(V_i)`. -/
theorem directLimitEquiv_of (i : ℕ) (x : (T.h (a + -T.ρ (c.degree hSA i))).obj X) :
    (T.directLimitEquiv hC hSA c X a (AddCommGroup.DirectLimit.of _ _ i x) : T.Localized hC S X) =
      (T.eulerAction hC X).frac (.of (fun a ↦ (T.h a).obj X) _ x) ⟨classMk (c.V_mem hSA i),
        c.mem i⟩ :=
  (T.eulerAction hC X).directLimitEquiv_of (v := fun i ↦ classMk (c.V_mem hSA i))
    (w := fun i ↦ classMk (c.W_mem hSA i)) a
    (c.classMk_succ hSA) (fun i ↦ c.mem i) (c.exists_classMk_eq_add hSA) i x

/-- The map induced by `S^{V_i} ∧ X → S^{V_{i+1}} ∧ X` corresponds under the suspension
isomorphisms to the multiplication with the Euler class of `W_i`. -/
theorem push_sphereIncl_susp (i : ℕ) (x) :
    T.push (c.sphereIncl hC X i) (T.susp hC (c.V_mem hSA i) X x) =
      T.susp hC (c.V_mem hSA (i + 1)) X (T.euler hC (c.W_mem hSA i) X x) := by
  rw [CofinalSequence.sphereIncl, push_comp, push_comp, ← susp_naturality, ← susp_euler, susp_prod,
    susp_congr]

/-- The maps induced by the inclusions `S^{V_i} ∧ X → S^{V_j} ∧ X` correspond under the suspension
isomorphisms to the action of the class of `W_i ⊕ ⋯ ⊕ W_{j-1}`. -/
theorem push_spheres_susp {i j : ℕ} (h : i ≤ j) (x) :
    T.push ((c.spheres hC X).map (homOfLE h)) (T.susp hC (c.V_mem hSA i) X x) =
      T.susp hC (c.V_mem hSA j) X ((T.eulerAction hC X).op
        (GradedMonoidAction.step (fun i ↦ classMk (c.W_mem hSA i)) i j) x) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [GradedMonoidAction.step, Finset.Ico_self, Finset.sum_empty, GradedMonoidAction.op_zero]
    exact (congrArg (fun f ↦ T.push f _) ((c.spheres hC X).map_id i)).trans (T.push_id _ _)
  | succ j h ih =>
    have h1 : (c.spheres hC X).map (homOfLE (Nat.le_succ_of_le h)) =
        (c.spheres hC X).map (homOfLE h) ≫ c.sphereIncl hC X j := by
      rw [← Functor.ofSequence_map_homOfLE_succ (c.sphereIncl hC X) j]
      exact (c.spheres hC X).map_comp (homOfLE h) (homOfLE j.le_succ)
    have h2 : GradedMonoidAction.step (fun i ↦ classMk (c.W_mem hSA i)) i (j + 1) =
        classMk (c.W_mem hSA j) + GradedMonoidAction.step (fun i ↦ classMk (c.W_mem hSA i)) i j :=
      (Finset.sum_Ico_succ_top h _).trans (add_comm _ _)
    rw [h2, GradedMonoidAction.op_add]
    refine (congrArg (fun f ↦ T.push f _) h1).trans ((T.push_comp _ _ _).trans ?_)
    exact (congrArg _ ih).trans ((T.push_sphereIncl_susp hC hSA c X j _).trans
      (congrArg _ (T.eulerAction_op hC X (c.W_mem hSA j) _).symm))

/-- The maps `h_a(S^{V_i} ∧ X) → h_a(S^{V_j} ∧ X)`, `i ≤ j`, induced by the inclusions. -/
def sphereTransition (i j : ℕ) (h : i ≤ j) :
    (T.h a).obj (hC.obj (c.V i) X) →+ (T.h a).obj (hC.obj (c.V j) X) :=
  ((T.h a).map ((c.spheres hC X).map (homOfLE h))).hom

/-- The suspension isomorphism `h_{a-V}(X) ≅ h_a(S^V ∧ X)`. -/
def suspEquiv {V : ComplexRep G} (hV : V ∈ 𝒜) :
    (T.h (a + -T.ρ (classHom 𝒜 (classMk hV)))).obj X ≃+ (T.h a).obj (hC.obj V X) :=
  have := T.isIso_σRep V hV (a + -T.ρ (classHom 𝒜 (classMk hV))) X (hC.obj V X).property
  AddEquiv.ofBijective (T.σRep V hV (a + -T.ρ (classHom 𝒜 (classMk hV))) X
      (hC.obj V X).property ≫ (eqToHom (congrArg T.h (by
        rw [classHom_classMk, neg_add_cancel_right]))).app _).hom
    (ConcreteCategory.bijective_of_isIso (T.σRep V hV (a + -T.ρ (classHom 𝒜 (classMk hV))) X
      (hC.obj V X).property ≫ (eqToHom (congrArg T.h (by
        rw [classHom_classMk, neg_add_cancel_right]))).app _))

/-- The isomorphism `h_{a-V}(X) ≅ h_a(S^V ∧ X)` is given by the suspension isomorphism. -/
theorem of_suspEquiv {V : ComplexRep G} (hV : V ∈ 𝒜)
    (x : (T.h (a + -T.ρ (classHom 𝒜 (classMk hV)))).obj X) :
    DirectSum.of (fun a ↦ (T.h a).obj (hC.obj V X)) a (T.suspEquiv hC X a hV x) =
      T.susp hC hV X (.of (fun a ↦ (T.h a).obj X) _ x) :=
  (of_eqToHom_app T.h (by rw [classHom_classMk, neg_add_cancel_right]) _ _ _).trans
    (T.susp_of hC hV X _ x).symm

/-- The maps of the direct system of the groups `h_a(S^{V_i} ∧ X)` are the induced maps. -/
theorem of_sphereTransition (i j : ℕ) (h : i ≤ j) (y : (T.h a).obj (hC.obj (c.V i) X)) :
    DirectSum.of (fun a ↦ (T.h a).obj (hC.obj (c.V j) X)) a (T.sphereTransition hC c X a i j h y) =
      T.push ((c.spheres hC X).map (homOfLE h))
        (DirectSum.of (fun a ↦ (T.h a).obj (hC.obj (c.V i) X)) a y) :=
  (T.push_of ((c.spheres hC X).map (homOfLE h)) a y).symm

/-- The suspension isomorphisms are compatible with the maps of the two direct systems. -/
theorem suspEquiv_eulerTransition (i j : ℕ) (h : i ≤ j)
    (x : (T.h (a + -T.ρ (c.degree hSA i))).obj X) :
    T.suspEquiv hC X a (c.V_mem hSA j) (T.eulerTransition hC hSA c X a i j h x) =
      T.sphereTransition hC c X a i j h (T.suspEquiv hC X a (c.V_mem hSA i) x) := by
  refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj (hC.obj (c.V j) X)) a ?_
  rw [of_suspEquiv, of_sphereTransition, of_suspEquiv, of_eulerTransition]
  exact (T.push_spheres_susp hC hSA c X h _).symm

/-- The suspension isomorphisms identify the direct limits of the groups `h_{a-V_i}(X)` and
`h_a(S^{V_i} ∧ X)`. -/
def suspLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h (a + -T.ρ (c.degree hSA i))).obj X)
      (T.eulerTransition hC hSA c X a) ≃+
    AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.obj (c.V i) X))
      (T.sphereTransition hC c X a) :=
  AddCommGroup.DirectLimit.congr (G := fun i ↦ (T.h (a + -T.ρ (c.degree hSA i))).obj X)
    (G' := fun i ↦ (T.h a).obj (hC.obj (c.V i) X)) (fun i ↦ T.suspEquiv hC X a (c.V_mem hSA i))
    fun i j h ↦ AddMonoidHom.ext fun x ↦ T.suspEquiv_eulerTransition hC hSA c X a i j h x

/-- The isomorphism of the direct limits is given by the suspension isomorphisms. -/
theorem suspLimitEquiv_of (i : ℕ) (x : (T.h (a + -T.ρ (c.degree hSA i))).obj X) :
    T.suspLimitEquiv hC hSA c X a (AddCommGroup.DirectLimit.of _ _ i x) =
      AddCommGroup.DirectLimit.of _ _ i (T.suspEquiv hC X a (c.V_mem hSA i) x) :=
  AddCommGroup.DirectLimit.congr_apply_of (G := fun i ↦ (T.h (a + -T.ρ (c.degree hSA i))).obj X)
    (G' := fun i ↦ (T.h a).obj (hC.obj (c.V i) X)) (fun i ↦ T.suspEquiv hC X a (c.V_mem hSA i))
    (fun i j h ↦ AddMonoidHom.ext fun x ↦ T.suspEquiv_eulerTransition hC hSA c X a i j h x) x

/-- **The localization of a stable homology theory as a direct limit over spheres** (T. tom Dieck,
*Transformation Groups*, p. 195): `(S⁻¹h_*(X))_a` is the direct limit of the groups
`h_a(S^{V_i} ∧ X) = h_a((DV_i, SV_i) × X)` and the maps induced by the inclusions
`V_i ⊂ V_{i+1}`. -/
def sphereLimitEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.obj (c.V i) X))
      (T.sphereTransition hC c X a) ≃+ T.localizedPiece hC S X a :=
  (T.suspLimitEquiv hC hSA c X a).symm.trans (T.directLimitEquiv hC hSA c X a)

/-- The class of `σ(x) ∈ h_a(S^{V_i} ∧ X)` is mapped to the fraction `x / e(V_i)`. -/
theorem sphereLimitEquiv_of (i : ℕ) (x : (T.h (a + -T.ρ (c.degree hSA i))).obj X) :
    (T.sphereLimitEquiv hC hSA c X a (AddCommGroup.DirectLimit.of _ _ i
      (T.suspEquiv hC X a (c.V_mem hSA i) x)) : T.Localized hC S X) =
        (T.eulerAction hC X).frac (.of (fun a ↦ (T.h a).obj X) _ x) ⟨classMk (c.V_mem hSA i),
          c.mem i⟩ := by
  rw [← T.directLimitEquiv_of hC hSA c X a i x, ← suspLimitEquiv_of]
  exact congrArg (fun z ↦ (T.directLimitEquiv hC hSA c X a z : T.Localized hC S X))
    ((T.suspLimitEquiv hC hSA c X a).symm_apply_apply _)

/-- **The canonical map in terms of spheres** (T. tom Dieck, *Transformation Groups*, p. 195): the
canonical map `h_a(X) → (S⁻¹h_*(X))_a` corresponds to the map
`h_a(X) → h_a(S^{V_i} ∧ X)` induced by the zero section, for each `i`. -/
theorem sphereLimitEquiv_of_zeroHom (i : ℕ) (x : (T.h a).obj X) :
    (T.sphereLimitEquiv hC hSA c X a (AddCommGroup.DirectLimit.of _ _ i
      ((T.h a).map (zeroHom hC (c.V i) X) x)) : T.Localized hC S X) =
        T.toLocalized hC S X a x := by
  obtain ⟨y, hy⟩ := (T.suspEquiv hC X a (c.V_mem hSA i)).surjective
    ((T.h a).map (zeroHom hC (c.V i) X) x)
  rw [← hy, sphereLimitEquiv_of]
  have h1 : DirectSum.of (fun a ↦ (T.h a).obj X) _ y =
      (T.eulerAction hC X).op (classMk (c.V_mem hSA i)) (.of (fun a ↦ (T.h a).obj X) a x) := by
    refine T.susp_injective hC (c.V_mem hSA i) X ?_
    rw [← of_suspEquiv, hy, eulerAction_op, susp_euler, push_of]
  rw [h1]
  exact (T.eulerAction hC X).frac_op _ 0 ⟨_, c.mem i⟩ (zero_add _).symm

end StableHomologyTheoryOver

end TopComb
