module

public import TopComb.EquivariantHomotopy.LocalizationLie.EulerActions
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.GradingComparison
public import TopComb.KTheory.EquivariantMapDegrees.GradingComparison
import TopComb.EquivariantHomotopy.LocalizationLie.RepresentationCancellation

/-!
# Theories graded over `ℤ` and Thom isomorphisms, over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group. Let `h` be a stable equivariant homology or
cohomology theory over `𝒜` which is graded over `R(G) × ℤ`. The augmentation `R(G) × ℤ → ℤ`,
`(V, n) ↦ dim_ℝ V + n`, is another candidate for the grading (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, p. 145). A theory `h'` graded over `ℤ` with natural isomorphisms
`h_a(X) ≅ h'_{dim(a)}(X)` contains isomorphisms `h'_n(X) ≅ h'_{n + 2|V|}(S^V ∧ X)`,
`|V| = dim_ℂ V`, for all `V ∈ 𝒜`. The following structure on `h` is necessary and sufficient for the
existence of `h'`.

* `AdmissibleReps.intGrading 𝒜`: the augmentation;
* `AdmissibleReps.thomShiftOver 𝒜`: the homomorphism `[V] ↦ (V, -2|V|)` from the isomorphism classes
  of the representations of `𝒜` to `R(G) × ℤ`; it is injective, since representations cancel from
  direct sums, and its values generate the kernel of the augmentation;
* `StableHomologyTheoryOver.ThomSystem`, `StableCohomologyTheoryOver.ThomSystem`: natural
  isomorphisms `h_a → h_{a + V - 2|V|}` which are multiplicative in `V` and compatible with the
  suspension isomorphisms; equivalently, natural Thom isomorphisms `h_a(X) ≅ h_{a + 2|V|}(S^V ∧ X)`
  (`StableHomologyTheoryOver.ThomSystem.thomIso`, `StableCohomologyTheoryOver.ThomSystem.thomIso`);
* `StableHomologyTheoryOver.exists_integerGrading_iff`,
  `StableCohomologyTheoryOver.exists_integerGrading_iff`: a theory graded over `ℤ` with the same
  groups as `h` exists if and only if `h` has a Thom system.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps ComplexRep

variable {G : Type v} [Group G]

/-! ### The augmentation -/

variable (G) in
/-- **The dimension over `ℂ`** as a homomorphism on the monoid of the isomorphism classes. -/
def ComplexRepClass.dimension : ComplexRepClass G →+ ℤ where
  toFun := Quotient.lift (fun V : ComplexRep G ↦ (finrank ℂ V : ℤ))
    fun _ _ ⟨e, _⟩ ↦ congrArg Nat.cast e.finrank_eq
  map_zero' := congrArg Nat.cast (finrank_zero_of_subsingleton (R := ℂ) (M := ComplexRep.zero G))
  map_add' a b := by
    induction a using induction with | _ U
    induction b using induction with | _ V
    exact (congrArg Nat.cast (finrank_prod (R := ℂ) (M := U) (M' := V))).trans (Nat.cast_add _ _)

namespace AdmissibleReps

variable (𝒜 : AdmissibleReps G)

/-- **The augmentation** `(V, n) ↦ dim_ℝ V + n` from `R(G) × ℤ` to `ℤ`. -/
def intGrading : 𝒜.RepGroup × ℤ →+ ℤ :=
  (lift ((2 : ℕ) • ComplexRepClass.dimension G)).coprod (.id ℤ)

/-- **The homomorphism** `[V] ↦ (V, -2 dim_ℂ V)` from the isomorphism classes of the representations
of `𝒜` to `R(G) × ℤ`. -/
def thomShiftOver : 𝒜.toAddSubmonoid →+ 𝒜.RepGroup × ℤ :=
  𝒜.classHom.prod (-((intGrading 𝒜).comp (.inl _ _)).comp 𝒜.classHom)

variable {𝒜}

/-- The augmentation of the class of `V` is `dim_ℝ V = 2 dim_ℂ V`. -/
theorem intGrading_classOf {V : ComplexRep G} (hV : V ∈ 𝒜) :
    intGrading 𝒜 (classOf hV, 0) = 2 * finrank ℂ V := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, add_zero]
  exact (lift_classOf _ hV).trans (nsmul_eq_mul _ _)

/-- The augmentation is the identity on `ℤ`. -/
theorem intGrading_int (n : ℤ) : intGrading 𝒜 (0, n) = n := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, zero_add]
  rfl

/-- The augmentation sends `(x, n)` to `dim_ℝ x + n`. -/
theorem intGrading_apply (x : 𝒜.RepGroup) (n : ℤ) :
    intGrading 𝒜 (x, n) = intGrading 𝒜 (x, 0) + n := by
  have h : intGrading 𝒜 ((x, 0) + (0, n)) = intGrading 𝒜 (x, 0) + intGrading 𝒜 (0, n) :=
    map_add _ _ _
  rw [intGrading_int] at h
  exact (congrArg (intGrading 𝒜) (Prod.ext (add_zero _).symm (zero_add _).symm)).trans h

/-- The homomorphism to the Grothendieck group is injective, since representations cancel from
direct sums. -/
theorem classHom_injective : Function.Injective 𝒜.classHom := fun m n h ↦ by
  obtain ⟨U, hU, rfl⟩ := exists_classMk_eq m
  obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
  rw [classHom_classMk, classHom_classMk, classOf_eq_iff] at h
  obtain ⟨W, -, h⟩ := h
  refine Subtype.ext (add_left_cancel (a := ComplexRepClass.mk W) ?_)
  exact ComplexRepClass.mk_eq_mk_iff.2 h

/-- The value of the shift at the class of `V` is `(V, -2|V|)`. -/
theorem thomShiftOver_mk {V : ComplexRep G} (hV : V ∈ 𝒜) :
    thomShiftOver 𝒜 (classMk hV) = (classOf hV, -(2 * finrank ℂ V : ℤ)) :=
  Prod.ext (classHom_classMk hV) (congrArg Neg.neg
    ((congrArg (fun x ↦ intGrading 𝒜 (x, 0)) (classHom_classMk hV)).trans (intGrading_classOf hV)))

/-- The shift is injective. -/
theorem thomShiftOver_injective : Function.Injective (thomShiftOver 𝒜) := fun _ _ h ↦
  classHom_injective (congrArg Prod.fst h)

/-- The shifts have the image `0` in `ℤ`. -/
theorem thomShiftOver_mem_ker (m : 𝒜.toAddSubmonoid) :
    thomShiftOver 𝒜 m ∈ (intGrading 𝒜).ker := by
  rw [AddMonoidHom.mem_ker]
  exact (intGrading_apply _ _).trans (add_neg_cancel _)

/-- Each element of the kernel of the augmentation `R(G) × ℤ → ℤ` is a difference of two elements
`(V, -2|V|)`. -/
theorem exists_thomShiftOver_sub (k : 𝒜.RepGroup × ℤ) (hk : k ∈ (intGrading 𝒜).ker) :
    ∃ m n, k = thomShiftOver 𝒜 m - thomShiftOver 𝒜 n := by
  obtain ⟨U, V, hU, hV, h1⟩ := exists_eq_classOf_sub k.1
  refine ⟨classMk hU, classMk hV, ?_⟩
  have h2 := (intGrading 𝒜).ker.sub_mem hk ((intGrading 𝒜).ker.sub_mem
    (thomShiftOver_mem_ker (classMk hU)) (thomShiftOver_mem_ker (classMk hV)))
  have h3 : k - (thomShiftOver 𝒜 (classMk hU) - thomShiftOver 𝒜 (classMk hV)) =
      (0, (k - (thomShiftOver 𝒜 (classMk hU) - thomShiftOver 𝒜 (classMk hV))).2) := by
    refine Prod.ext (sub_eq_zero.2 (h1.trans ?_)) rfl
    rw [thomShiftOver_mk, thomShiftOver_mk]
    rfl
  rw [h3, AddMonoidHom.mem_ker, intGrading_int] at h2
  exact sub_eq_zero.1 (h3.trans (Prod.ext rfl h2))

end AdmissibleReps

variable {𝒜 : AdmissibleReps G}

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **A Thom system** of a stable cohomology theory `h` which is graded over `R(G) × ℤ`: natural
isomorphisms `h^a → h^{a + V - 2|V|}` for the complex representations `V`, which depend only on the
isomorphism class of `V`, are multiplicative with respect to direct sums, and commute with all
suspension maps. -/
structure ThomSystem (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C (𝒜.RepGroup × ℤ)) extends
    ShiftSystem T.h (thomShiftOver 𝒜) where
  σ_comm : ∀ (m : 𝒜.toAddSubmonoid) {a b : 𝒜.RepGroup × ℤ} (e : b = a + thomShiftOver 𝒜 m)
    (e' : b + T.ι 1 = a + T.ι 1 + thomShiftOver 𝒜 m) (X) (hX),
      T.σ a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (m : 𝒜.toAddSubmonoid) {a b : 𝒜.RepGroup × ℤ}
    (e : b = a + thomShiftOver 𝒜 m)
    (e' : b + T.ρ (classOf hV) = a + T.ρ (classOf hV) + thomShiftOver 𝒜 m) (X) (hX),
      T.σRep V hV a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σRep V hV b X hX

variable {T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C (𝒜.RepGroup × ℤ)}

namespace ThomSystem

variable (Θ : T.ThomSystem)

/-- **The transition maps of a Thom system**, `h^a → h^b` for all degrees `a` and `b` with the
same image in `ℤ`. -/
def transitions : T.Transitions (intGrading 𝒜).ker where
  toTransitionMaps := Θ.transitionMaps exists_thomShiftOver_sub thomShiftOver_injective
  σ_comm {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShiftOver_sub e
    have h' : a + T.ι 1 + thomShiftOver 𝒜 m = b + T.ι 1 + thomShiftOver 𝒜 n := by
      rw [add_right_comm, h, add_right_comm]
    have h1 : a + thomShiftOver 𝒜 m + T.ι 1 = a + T.ι 1 + thomShiftOver 𝒜 m := add_right_comm _ _ _
    have h2 : a + thomShiftOver 𝒜 m + T.ι 1 = b + T.ι 1 + thomShiftOver 𝒜 n := h1.trans h'
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σ a X hX ≫ ·) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σ_comm n h h2, Θ.σ_comm m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e m n rfl h _).symm
  σRep_comm V hV {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShiftOver_sub e
    have h1 : a + thomShiftOver 𝒜 m + T.ρ (classOf hV) = a + T.ρ (classOf hV) + thomShiftOver 𝒜 m :=
      add_right_comm _ _ _
    have h2 : a + thomShiftOver 𝒜 m + T.ρ (classOf hV) =
        b + T.ρ (classOf hV) + thomShiftOver 𝒜 n := by
      rw [h, add_right_comm]
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σRep V hV a X hX ≫ ·) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σRep_comm V hV n h h2, Θ.σRep_comm V hV m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e m n rfl h _).symm

/-- The degree `a + V` is the shift of the degree `a + 2|V|` by `(V, -2|V|)`. -/
theorem thomDegree_eq (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜) (a : 𝒜.RepGroup × ℤ) :
    a + T.ρ (classOf hV) =
      a + (0, 2 * (Module.finrank ℂ V : ℤ)) + thomShiftOver 𝒜 (classMk hV) := by
  rw [thomShiftOver_mk, hρ, add_assoc]
  refine congrArg (a + ·) (Prod.ext (zero_add _).symm ?_)
  exact (add_neg_cancel _).symm

/-- **The Thom isomorphism** `h^a(X) ≅ h^{a + 2|V|}(S^V ∧ X)` of a Thom system: the composite of the
suspension isomorphism `σ^V` and the inverse of the isomorphism of the system. -/
def thomIso (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜) (a : 𝒜.RepGroup × ℤ)
    (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)) : (T.h a).obj (.op X) ≅
      (T.h (a + (0, 2 * (Module.finrank ℂ V : ℤ)))).obj (.op ⟨_, hX⟩) :=
  haveI := T.isIso_σRep V hV a X hX
  haveI := Θ.isIso_p (classMk hV) (thomDegree_eq hρ hV a)
  asIso (T.σRep V hV a X hX) ≪≫ (asIso ((Θ.p (classMk hV) (thomDegree_eq hρ hV a)).app _)).symm

/-- The Thom isomorphism followed by the map of the Thom system is the suspension isomorphism. -/
theorem thomIso_comp (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜) (a : 𝒜.RepGroup × ℤ)
    (X : C.FullSubcategory) (hX) : (Θ.thomIso hρ hV a X hX).hom ≫
      (Θ.p (classMk hV) (thomDegree_eq hρ hV a)).app _ = T.σRep V hV a X hX := by
  have := Θ.isIso_p (classMk hV) (thomDegree_eq hρ hV a)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- **The Thom isomorphisms are natural.** -/
theorem thomIso_naturality (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (a : 𝒜.RepGroup × ℤ)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY) :
    (T.h a).map f.op ≫ (Θ.thomIso hρ hV a X hX).hom = (Θ.thomIso hρ hV a Y hY).hom ≫
      (T.h _).map (Quiver.Hom.op (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)) := by
  have := Θ.isIso_p (classMk hV) (thomDegree_eq hρ hV a)
  rw [← cancel_mono ((Θ.p (classMk hV) (thomDegree_eq hρ hV a)).app _), Category.assoc,
    Category.assoc,
    NatTrans.naturality, thomIso_comp, ← Category.assoc, thomIso_comp]
  exact T.σRep_naturality V hV a f hX hY

end ThomSystem

/-- Transition maps for the degrees with the same image in `ℤ` contain a Thom system. -/
def Transitions.thomSystem (Θ : T.Transitions (intGrading 𝒜).ker) : T.ThomSystem where
  p m {a b} e := Θ.θ (by rw [e, add_sub_cancel_left]; exact thomShiftOver_mem_ker m)
  isIso_p m {a b} e := (Θ.iso (by
    rw [e, add_sub_cancel_left]; exact thomShiftOver_mem_ker m : b - a ∈ _)).isIso_hom
  p_add m n {a b c} e e' e'' := Θ.θ_trans _ _ _
  σ_comm m {a b} e e' X hX := Θ.σ_comm _ _ X hX
  σRep_comm V hV m {a b} e e' X hX := Θ.σRep_comm V hV _ _ X hX

/-- **The existence of a theory graded over `ℤ`** (T. tom Dieck, *Transformation Groups*, p. 145):
for a stable cohomology theory `h` which is graded over `R(G) × ℤ` there is a theory `h'` graded
over `ℤ` with natural isomorphisms `h^a(X) ≅ h'^{dim(a)}(X)` which are compatible with all
suspension isomorphisms if and only if `h` has a Thom system. -/
theorem exists_integerGrading_iff :
    (∃ T' : StableCohomologyTheoryOver.{u, v, w} 𝒜 C ℤ, Nonempty (T.Comparison T' (intGrading 𝒜))) ↔
      Nonempty T.ThomSystem :=
  exists_comparison_iff.trans ⟨fun ⟨Θ⟩ ↦ ⟨Θ.thomSystem⟩, fun ⟨Θ⟩ ↦ ⟨Θ.transitions⟩⟩

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **A Thom system** of a stable homology theory `h` which is graded over `R(G) × ℤ`: natural
isomorphisms `h_a → h_{a + V - 2|V|}` for the complex representations `V`, which depend only on the
isomorphism class of `V`, are multiplicative with respect to direct sums, and commute with all
suspension maps. -/
structure ThomSystem (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C (𝒜.RepGroup × ℤ)) extends
    ShiftSystem T.h (thomShiftOver 𝒜) where
  σ_comm : ∀ (m : 𝒜.toAddSubmonoid) {a b : 𝒜.RepGroup × ℤ} (e : b = a + thomShiftOver 𝒜 m)
    (e' : b + T.ι 1 = a + T.ι 1 + thomShiftOver 𝒜 m) (X) (hX),
      T.σ a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (m : 𝒜.toAddSubmonoid) {a b : 𝒜.RepGroup × ℤ}
    (e : b = a + thomShiftOver 𝒜 m)
    (e' : b + T.ρ (classOf hV) = a + T.ρ (classOf hV) + thomShiftOver 𝒜 m) (X) (hX),
      T.σRep V hV a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σRep V hV b X hX

variable {T : StableHomologyTheoryOver.{u, v, w} 𝒜 C (𝒜.RepGroup × ℤ)}

namespace ThomSystem

variable (Θ : T.ThomSystem)

/-- **The transition maps of a Thom system**, `h_a → h_b` for all degrees `a` and `b` with the
same image in `ℤ`. -/
def transitions : T.Transitions (intGrading 𝒜).ker where
  toTransitionMaps := Θ.transitionMaps exists_thomShiftOver_sub thomShiftOver_injective
  σ_comm {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShiftOver_sub e
    have h' : a + T.ι 1 + thomShiftOver 𝒜 m = b + T.ι 1 + thomShiftOver 𝒜 n := by
      rw [add_right_comm, h, add_right_comm]
    have h1 : a + thomShiftOver 𝒜 m + T.ι 1 = a + T.ι 1 + thomShiftOver 𝒜 m := add_right_comm _ _ _
    have h2 : a + thomShiftOver 𝒜 m + T.ι 1 = b + T.ι 1 + thomShiftOver 𝒜 n := h1.trans h'
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σ a X hX ≫ ·) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σ_comm n h h2, Θ.σ_comm m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e m n rfl h _).symm
  σRep_comm V hV {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShiftOver_sub e
    have h1 : a + thomShiftOver 𝒜 m + T.ρ (classOf hV) = a + T.ρ (classOf hV) + thomShiftOver 𝒜 m :=
      add_right_comm _ _ _
    have h2 : a + thomShiftOver 𝒜 m + T.ρ (classOf hV) =
        b + T.ρ (classOf hV) + thomShiftOver 𝒜 n := by
      rw [h, add_right_comm]
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σRep V hV a X hX ≫ ·) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σRep_comm V hV n h h2, Θ.σRep_comm V hV m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShiftOver_sub
      thomShiftOver_injective e m n rfl h _).symm

/-- The degree `a + V` is the shift of the degree `a + 2|V|` by `(V, -2|V|)`. -/
theorem thomDegree_eq (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜) (a : 𝒜.RepGroup × ℤ) :
    a + T.ρ (classOf hV) =
      a + (0, 2 * (Module.finrank ℂ V : ℤ)) + thomShiftOver 𝒜 (classMk hV) := by
  rw [thomShiftOver_mk, hρ, add_assoc]
  refine congrArg (a + ·) (Prod.ext (zero_add _).symm ?_)
  exact (add_neg_cancel _).symm

/-- **The Thom isomorphism** `h_a(X) ≅ h_{a + 2|V|}(S^V ∧ X)` of a Thom system: the composite of the
suspension isomorphism `σ^V` and the inverse of the isomorphism of the system. -/
def thomIso (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜) (a : 𝒜.RepGroup × ℤ)
    (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)) : (T.h a).obj X ≅
      (T.h (a + (0, 2 * (Module.finrank ℂ V : ℤ)))).obj ⟨_, hX⟩ :=
  haveI := T.isIso_σRep V hV a X hX
  haveI := Θ.isIso_p (classMk hV) (thomDegree_eq hρ hV a)
  asIso (T.σRep V hV a X hX) ≪≫ (asIso ((Θ.p (classMk hV) (thomDegree_eq hρ hV a)).app _)).symm

/-- The Thom isomorphism followed by the map of the Thom system is the suspension isomorphism. -/
theorem thomIso_comp (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜) (a : 𝒜.RepGroup × ℤ)
    (X : C.FullSubcategory) (hX) : (Θ.thomIso hρ hV a X hX).hom ≫
      (Θ.p (classMk hV) (thomDegree_eq hρ hV a)).app _ = T.σRep V hV a X hX := by
  have := Θ.isIso_p (classMk hV) (thomDegree_eq hρ hV a)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- **The Thom isomorphisms are natural.** -/
theorem thomIso_naturality (hρ : T.ρ = .inl _ _) {V : ComplexRep G} (hV : V ∈ 𝒜)
    (a : 𝒜.RepGroup × ℤ)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY) :
    (T.h a).map f ≫ (Θ.thomIso hρ hV a Y hY).hom = (Θ.thomIso hρ hV a X hX).hom ≫
      (T.h _).map (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩) := by
  have := Θ.isIso_p (classMk hV) (thomDegree_eq hρ hV a)
  rw [← cancel_mono ((Θ.p (classMk hV) (thomDegree_eq hρ hV a)).app _), Category.assoc,
    Category.assoc,
    NatTrans.naturality, thomIso_comp, ← Category.assoc, thomIso_comp]
  exact T.σRep_naturality V hV a f hX hY

end ThomSystem

/-- Transition maps for the degrees with the same image in `ℤ` contain a Thom system. -/
def Transitions.thomSystem (Θ : T.Transitions (intGrading 𝒜).ker) : T.ThomSystem where
  p m {a b} e := Θ.θ (by rw [e, add_sub_cancel_left]; exact thomShiftOver_mem_ker m)
  isIso_p m {a b} e := (Θ.iso (by
    rw [e, add_sub_cancel_left]; exact thomShiftOver_mem_ker m : b - a ∈ _)).isIso_hom
  p_add m n {a b c} e e' e'' := Θ.θ_trans _ _ _
  σ_comm m {a b} e e' X hX := Θ.σ_comm _ _ X hX
  σRep_comm V hV m {a b} e e' X hX := Θ.σRep_comm V hV _ _ X hX

/-- **The existence of a theory graded over `ℤ`** (T. tom Dieck, *Transformation Groups*, p. 145):
for a stable homology theory `h` which is graded over `R(G) × ℤ` there is a theory `h'` graded over
`ℤ` with natural isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)` which are compatible with all suspension
isomorphisms if and only if `h` has a Thom system. -/
theorem exists_integerGrading_iff :
    (∃ T' : StableHomologyTheoryOver.{u, v, w} 𝒜 C ℤ, Nonempty (T.Comparison T' (intGrading 𝒜))) ↔
      Nonempty T.ThomSystem :=
  exists_comparison_iff.trans ⟨fun ⟨Θ⟩ ↦ ⟨Θ.thomSystem⟩, fun ⟨Θ⟩ ↦ ⟨Θ.transitions⟩⟩

end StableHomologyTheoryOver

end TopComb
