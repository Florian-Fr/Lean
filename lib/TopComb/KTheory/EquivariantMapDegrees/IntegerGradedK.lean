module

public import TopComb.KTheory.EquivariantMapDegrees.IntegerGradings
public import TopComb.KTheory.EquivariantMapDegrees.UnitTransitions
public import TopComb.KTheory.EquivariantStable.CompactSpaces

/-!
# Equivariant K-theory as a theory graded over `ℤ`

Let `G` be a finite group. Equivariant K-theory of pointed compact Hausdorff `G`-spaces, as a stable
cohomology theory with the degrees in `R(G) × ℤ` (`TopComb.EquivariantStable.stableK`), has a Thom
system in the sense of `TopComb.StableCohomologyTheory.ThomSystem`. Hence it determines a stable
cohomology theory graded over `ℤ`, with the augmentation `V ↦ dim_ℝ V` as the homomorphism
`R(G) → ℤ`; its suspension isomorphisms `h^n(X) ≅ h^{n + 2|V|}(S^V ∧ X)`, `|V| = dim_ℂ V`, are the
composites of the Thom isomorphisms of K-theory and the periodicity isomorphisms.

* `TopComb.EquivariantStable.integralK`: K-theory as a theory graded over `ℤ` with the homomorphism
  `0 : R(G) → ℤ`, that is, with the Thom isomorphisms `h^n(X) ≅ h^n(S^V ∧ X)`;
* `TopComb.EquivariantStable.periodicityTransitions`: periodicity isomorphisms `h^n ≅ h^{n + 2j}`
  which are compatible with all suspension isomorphisms; they are products with units of the stable
  cohomotopy ring, which come from the real isomorphism of the trivial representations `ℂ` and `ℝ²`;
* `TopComb.EquivariantStable.stableKTransitions`, `TopComb.EquivariantStable.stableKThomSystem`:
  the transition maps for the degrees in `R(G) × ℤ` with the same image in `ℤ`, and the Thom system.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II (6.8), pp. 144–145.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace TopComb.EquivariantStable

open PointedGSpace CohomotopyRing

universe u v

section Theory

variable {G : Type u} [Group G] [Finite G] (C : ObjectProperty (PointedGSpace.{v} G))
  (hC : ∀ X, C X → IsCompactT2 X)

/-- **Equivariant K-theory with the degrees in `ℤ`** and the homomorphism `0 : R(G) → ℤ`: the groups
`h^n(X) = K̃_G^n(X)`, and the Thom isomorphisms `h^n(X) ≅ h^n(S^V ∧ X)` as the suspension
isomorphisms of the representations. -/
def integralK : StableCohomologyTheory.{v, u, max 1 u v} C ℤ where
  h n := suspendedK C n.natAbs
  ρ := 0
  ι := .id ℤ
  σRep V n X hX := thomHom hC V n.natAbs X hX ≫
    (degreeShift C (congrArg Int.natAbs (add_zero n).symm)).app _
  σRep_naturality V _ _ _ f hX hY := thomHom_naturality_shift hC V _ f hX hY
  σ n X hX := integralSuspension hC n X hX
  σ_naturality n _ _ f hX hY := integralSuspension_naturality hC n f hX hY
  homotopy_invariance n X _ _ _ h := AddCommGrpCat.ext fun y ↦ LinearMap.congr_fun
    (reducedKMap_suspension_homotopic n.natAbs (hC _ X.property) h) y
  isIso_σ n X hX := isIso_integralSuspension hC n X hX
  exact n X Y f _ := exact_suspension_coneIncl n.natAbs f.hom (hC _ X.property)
    (hC _ Y.property)
  isIso_σRep V _ X hX := isIso_thomHom_shift hC V _ X hX
  σRep_prod U V _ X hV hU hUV := thomHom_prod_shift hC U V _ _
    (congrArg Int.natAbs (add_zero _)) X hV hU hUV
  σRep_twist V _ X h1 hV1 hV h1V :=
    integralSuspension_thomHom_shift hC V (add_zero _).symm _
      (congrArg Int.natAbs (add_right_comm _ _ _)) X h1 hV1 hV h1V
  σRep_congr e he _ X hU hV := thomHom_congr_shift hC e he _ rfl X hU hV

/-- The groups in the degree `(r, n)` of K-theory with the degrees in `R(G) × ℤ` are the groups
`K̃_G^n(X)`. -/
theorem stableK_h (a : repRing ℂ G × ℤ) : (stableK C hC).h a = (integralK C hC).h a.2 := rfl

end Theory

/-! ### The periodicity isomorphisms -/

section Degrees

variable (G : Type u) [Group G] [Finite G]

/-- The class of the trivial complex representation `ℂ` minus the class of `ℝ²`. -/
theorem line_sub_two_mem : (((⟨TrivialLine G⟩ : ComplexRep G).repClass, -2) : repRing ℂ G × ℤ) ∈
    (gradingToReal G).ker := by
  let V : ComplexRep G := ⟨TrivialLine G⟩
  have : SMulCommClass G ℝ V := ⟨fun _ _ _ ↦ rfl⟩
  have h1 : gradingToReal G ((V.repClass, 0) + (0, -2)) =
      realClass (G := G) V + (-2 : ℤ) • realClass (TrivialRep G 1) := by
    rw [map_add, gradingToReal_repClass, gradingToReal_int]
  have h2 : ((V.repClass, -2) : repRing ℂ G × ℤ) = (V.repClass, 0) + (0, -2) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [AddMonoidHom.mem_ker, h2, h1]
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  have h3 : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      [DistribMulAction G W] [SMulCommClass G ℝ W], (∀ (g : G) (w : W), g • w = w) →
      repRingCharacter ℝ G (realClass W) g = Module.finrank ℝ W := by
    intro W _ _ _ _ _ h
    refine (congrFun (repRingCharacter_of _) g).trans (Eq.trans ?_ (LinearMap.trace_id ℝ W))
    exact congrArg (LinearMap.trace ℝ W) (LinearMap.ext fun w ↦ h g w)
  rw [map_add, map_zsmul, map_zero, Pi.add_apply, Pi.smul_apply, h3 V fun _ _ ↦ rfl,
    h3 (TrivialRep G 1) fun _ _ ↦ rfl, finrank_trivialRep]
  have h4 : Module.finrank ℝ V = 2 := (finrank_real_of_complex V).trans
    (congrArg (2 * ·) (Module.finrank_self ℂ))
  rw [h4]
  simp

/-- The homomorphism `2j ↦ -j (ℂ - ℝ²)` from the even numbers to the kernel of
`R(G) × ℤ → RO(G)`. -/
def evenHom : AddSubgroup.zmultiples (2 : ℤ) →+ (gradingToReal G).ker :=
  AddMonoidHom.mk' (fun k ↦ (-(k.1 / 2)) • ⟨_, line_sub_two_mem G⟩) fun k l ↦ by
    have h : (k.1 + l.1) / 2 = k.1 / 2 + l.1 / 2 :=
      Int.add_ediv_of_dvd_left (Int.mem_zmultiples_iff.1 k.2)
    rw [← add_smul, ← neg_add, ← h]
    rfl

/-- The integral component of the image of an even number `k` is `k`. -/
theorem evenHom_snd (k : AddSubgroup.zmultiples (2 : ℤ)) :
    ((evenHom G k : (gradingToReal G).ker) : repRing ℂ G × ℤ).2 = k := by
  change (-(k.1 / 2)) • (-2 : ℤ) = k.1
  have h := Int.ediv_mul_cancel (Int.mem_zmultiples_iff.1 k.2)
  rw [smul_eq_mul]
  linarith

/-- The degrees of `R(G) × ℤ` with the same image in `ℤ` have integral parts of the same parity. -/
theorem snd_sub_mem {a b : repRing ℂ G × ℤ} (e : b - a ∈ (gradingToInt G).ker) :
    b.2 - a.2 ∈ AddSubgroup.zmultiples (2 : ℤ) := by
  obtain ⟨m, n, h⟩ := exists_thomShift_sub _ e
  have key : ∀ m : ComplexRepClass G, (thomShift G m).2 ∈ AddSubgroup.zmultiples (2 : ℤ) := by
    intro m
    induction m using ComplexRepClass.induction with
    | h V =>
      rw [thomShift_mk]
      exact Int.mem_zmultiples_iff.2 (dvd_neg.2 (dvd_mul_right _ _))
  have h1 : b.2 - a.2 = (thomShift G m).2 - (thomShift G n).2 := congrArg Prod.snd h
  rw [h1]
  exact sub_mem (key m) (key n)

end Degrees

section Periodicity

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (C : ObjectProperty (PointedGSpace.{u} G)) [C.IsClosedUnderIsomorphisms]
  (hC : ∀ X, C X → IsCompactT2 X) (hC' : IsTransferStable C)

/-- **The periodicity isomorphisms** `K̃_G^m(X) ≅ K̃_G^n(X)`, `n - m` even, in a form which is
compatible with all suspension isomorphisms. -/
def periodicityTransitions :
    (integralK C hC).Transitions (AddSubgroup.zmultiples (2 : ℤ)) :=
  StableCohomologyTheory.unitTransitions hC'
    (u := (kernelUnit G).comp (AddMonoidHom.toMultiplicative (evenHom G)))
    fun k ↦ ⟨_, isEvenUnit_kernelUnit _, (zero_add _).trans (evenHom_snd G k.toAdd)⟩

/-- **The transition maps of K-theory** for the degrees in `R(G) × ℤ` with the same image under the
augmentation `(V, n) ↦ dim_ℝ V + n`. -/
def stableKTransitions : (stableK C hC).Transitions (gradingToInt G).ker where
  θ e := (periodicityTransitions C hC hC').θ (snd_sub_mem G e)
  θ_self _ := (periodicityTransitions C hC hC').θ_self _
  θ_trans _ _ _ := (periodicityTransitions C hC hC').θ_trans _ _ _
  σ_comm e e' := (periodicityTransitions C hC hC').σ_comm (snd_sub_mem G e) (snd_sub_mem G e')
  σRep_comm V _ _ e e' :=
    (periodicityTransitions C hC hC').σRep_comm V (snd_sub_mem G e) (snd_sub_mem G e')

/-- **Equivariant K-theory has a Thom system.** -/
def stableKThomSystem : (stableK C hC).ThomSystem := (stableKTransitions C hC hC').thomSystem

include hC' in
/-- **Equivariant K-theory as a theory graded over `ℤ`** with the homomorphism `V ↦ dim_ℝ V`. -/
theorem exists_integerGrading_stableK :
    ∃ T' : StableCohomologyTheory.{u, u, max 1 u} C ℤ,
      Nonempty ((stableK C hC).Comparison T' (gradingToInt G)) :=
  StableCohomologyTheory.exists_integerGrading_iff.2 ⟨stableKThomSystem C hC hC'⟩

end Periodicity

end TopComb.EquivariantStable
