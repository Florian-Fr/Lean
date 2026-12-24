module

public import TopComb.EquivariantHomotopy.StableCohomotopy.GradingChange
public import TopComb.KTheory.EquivariantMapDegrees.GradingComparison

/-!
# Theories graded over `ℤ` and Thom isomorphisms

Let `G` be a finite group and `h` a stable equivariant homology or cohomology theory graded over
`R(G) × ℤ`. The augmentation `R(G) × ℤ → ℤ`, `(V, n) ↦ dim_ℝ V + n`, is another candidate for the
grading (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 145). A theory `h'` graded over
`ℤ` with natural isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)` contains isomorphisms
`h'_n(X) ≅ h'_{n + 2|V|}(S^V ∧ X)`, `|V| = dim_ℂ V`, for all complex representations `V`. The
following structure on `h` is necessary and sufficient for the existence of `h'`.

* `thomShift G`: the homomorphism `[V] ↦ (V, -2|V|)` from the isomorphism classes of representations
  to `R(G) × ℤ`; it is injective, and its values generate the kernel of the augmentation;
* `StableHomologyTheory.ThomSystem`, `StableCohomologyTheory.ThomSystem`: natural isomorphisms
  `h_a → h_{a + V - 2|V|}` which are multiplicative in `V` and compatible with the suspension
  isomorphisms; equivalently, natural Thom isomorphisms `h_a(X) ≅ h_{a + 2|V|}(S^V ∧ X)`
  (`StableHomologyTheory.ThomSystem.thomIso`, `StableCohomologyTheory.ThomSystem.thomIso`);
* `StableHomologyTheory.exists_integerGrading_iff`,
  `StableCohomologyTheory.exists_integerGrading_iff`: a theory graded over `ℤ` with the same groups
  as `h` exists if and only if `h` has a Thom system.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] [Finite G]

/-! ### The degrees `V - 2|V|` -/

variable (G) in
/-- **The homomorphism** `[V] ↦ (V, -2 dim_ℂ V)` from the isomorphism classes of complex
representations to `R(G) × ℤ`. -/
def thomShift : ComplexRepClass G →+ repRing ℂ G × ℤ :=
  (ComplexRepClass.toRepRing).prod
    (-((gradingToInt G).comp (.inl _ _)).comp ComplexRepClass.toRepRing)

/-- The value of the shift at the class of `V` is `(V, -2|V|)`. -/
theorem thomShift_mk (V : ComplexRep G) :
    thomShift G (.mk V) = (V.repClass, -(2 * Module.finrank ℂ V : ℤ)) :=
  Prod.ext rfl (congrArg Neg.neg (gradingToInt_repClass V))

/-- The shift is injective. -/
theorem thomShift_injective : Function.Injective (thomShift G) := fun _ _ h ↦
  ComplexRepClass.toRepRing_injective (congrArg Prod.fst h)

/-- The augmentation sends `(x, n)` to `dim_ℝ x + n`. -/
theorem gradingToInt_apply (x : repRing ℂ G) (n : ℤ) :
    gradingToInt G (x, n) = gradingToInt G (x, 0) + n := by
  have h : gradingToInt G ((x, 0) + (0, n)) = gradingToInt G (x, 0) + gradingToInt G (0, n) :=
    map_add _ _ _
  rw [gradingToInt_int] at h
  exact (congrArg (gradingToInt G) (Prod.ext (add_zero _).symm (zero_add _).symm)).trans h

/-- The shifts have the image `0` in `ℤ`. -/
theorem thomShift_mem_ker (m : ComplexRepClass G) : thomShift G m ∈ (gradingToInt G).ker := by
  rw [AddMonoidHom.mem_ker]
  exact (gradingToInt_apply _ _).trans (add_neg_cancel _)

/-- Each element of the kernel of the augmentation `R(G) × ℤ → ℤ` is a difference of two elements
`(V, -2|V|)`. -/
theorem exists_thomShift_sub (k : repRing ℂ G × ℤ) (hk : k ∈ (gradingToInt G).ker) :
    ∃ m n, k = thomShift G m - thomShift G n := by
  obtain ⟨P, hP⟩ := DegreePair.exists_degree_eq k
  refine ⟨.mk P.1.rep, .mk P.2.rep, ?_⟩
  have h1 : k.1 = P.1.rep.repClass - P.2.rep.repClass := (congrArg Prod.fst hP).symm
  have h2 := (gradingToInt G).ker.sub_mem hk ((gradingToInt G).ker.sub_mem
    (thomShift_mem_ker (.mk P.1.rep)) (thomShift_mem_ker (.mk P.2.rep)))
  have h3 : k - (thomShift G (.mk P.1.rep) - thomShift G (.mk P.2.rep)) =
      (0, (k - (thomShift G (.mk P.1.rep) - thomShift G (.mk P.2.rep))).2) :=
    Prod.ext (sub_eq_zero.2 h1) rfl
  rw [h3, AddMonoidHom.mem_ker, gradingToInt_int] at h2
  exact sub_eq_zero.1 (h3.trans (Prod.ext rfl h2))

/-! ### Cohomology -/

namespace StableCohomologyTheory

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **A Thom system** of a stable cohomology theory `h` which is graded over `R(G) × ℤ`: natural
isomorphisms `h^a → h^{a + V - 2|V|}` for the complex representations `V`, which depend only on the
isomorphism class of `V`, are multiplicative with respect to direct sums, and commute with all
suspension maps. -/
structure ThomSystem (T : StableCohomologyTheory.{u, v, w} C (repRing ℂ G × ℤ)) extends
    ShiftSystem T.h (thomShift G) where
  σ_comm : ∀ (m : ComplexRepClass G) {a b : repRing ℂ G × ℤ} (e : b = a + thomShift G m)
    (e' : b + T.ι 1 = a + T.ι 1 + thomShift G m) (X) (hX),
      T.σ a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) (m : ComplexRepClass G) {a b : repRing ℂ G × ℤ}
    (e : b = a + thomShift G m)
    (e' : b + T.ρ V.repClass = a + T.ρ V.repClass + thomShift G m) (X) (hX),
      T.σRep V a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σRep V b X hX

variable {T : StableCohomologyTheory.{u, v, w} C (repRing ℂ G × ℤ)}

namespace ThomSystem

variable (Θ : T.ThomSystem)

/-- **The transition maps of a Thom system**, `h^a → h^b` for all degrees `a` and `b` with the
same image in `ℤ`. -/
def transitions : T.Transitions (gradingToInt G).ker where
  toTransitionMaps := Θ.transitionMaps exists_thomShift_sub thomShift_injective
  σ_comm {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShift_sub e
    have h' : a + T.ι 1 + thomShift G m = b + T.ι 1 + thomShift G n := by
      rw [add_right_comm, h, add_right_comm]
    have h1 : a + thomShift G m + T.ι 1 = a + T.ι 1 + thomShift G m := add_right_comm _ _ _
    have h2 : a + thomShift G m + T.ι 1 = b + T.ι 1 + thomShift G n := h1.trans h'
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σ a X hX ≫ ·) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σ_comm n h h2, Θ.σ_comm m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e m n rfl h _).symm
  σRep_comm V {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShift_sub e
    have h1 : a + thomShift G m + T.ρ V.repClass = a + T.ρ V.repClass + thomShift G m :=
      add_right_comm _ _ _
    have h2 : a + thomShift G m + T.ρ V.repClass = b + T.ρ V.repClass + thomShift G n := by
      rw [h, add_right_comm]
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σRep V a X hX ≫ ·) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σRep_comm V n h h2, Θ.σRep_comm V m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e m n rfl h _).symm

/-- The degree `a + V` is the shift of the degree `a + 2|V|` by `(V, -2|V|)`. -/
theorem thomDegree_eq (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ) :
    a + T.ρ V.repClass = a + (0, 2 * (Module.finrank ℂ V : ℤ)) + thomShift G (.mk V) := by
  rw [thomShift_mk, hρ, add_assoc]
  refine congrArg (a + ·) (Prod.ext (zero_add _).symm ?_)
  exact (add_neg_cancel _).symm

/-- **The Thom isomorphism** `h^a(X) ≅ h^{a + 2|V|}(S^V ∧ X)` of a Thom system: the composite of the
suspension isomorphism `σ^V` and the inverse of the isomorphism of the system. -/
def thomIso (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)) : (T.h a).obj (.op X) ≅
      (T.h (a + (0, 2 * (Module.finrank ℂ V : ℤ)))).obj (.op ⟨_, hX⟩) :=
  haveI := T.isIso_σRep V a X hX
  haveI := Θ.isIso_p (.mk V) (thomDegree_eq hρ V a)
  asIso (T.σRep V a X hX) ≪≫ (asIso ((Θ.p (.mk V) (thomDegree_eq hρ V a)).app _)).symm

/-- The Thom isomorphism followed by the map of the Thom system is the suspension isomorphism. -/
theorem thomIso_comp (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ)
    (X : C.FullSubcategory) (hX) : (Θ.thomIso hρ V a X hX).hom ≫
      (Θ.p (.mk V) (thomDegree_eq hρ V a)).app _ = T.σRep V a X hX := by
  have := Θ.isIso_p (.mk V) (thomDegree_eq hρ V a)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- **The Thom isomorphisms are natural.** -/
theorem thomIso_naturality (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY) :
    (T.h a).map f.op ≫ (Θ.thomIso hρ V a X hX).hom = (Θ.thomIso hρ V a Y hY).hom ≫
      (T.h _).map (Quiver.Hom.op (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩)) := by
  have := Θ.isIso_p (.mk V) (thomDegree_eq hρ V a)
  rw [← cancel_mono ((Θ.p (.mk V) (thomDegree_eq hρ V a)).app _), Category.assoc, Category.assoc,
    NatTrans.naturality, thomIso_comp, ← Category.assoc, thomIso_comp]
  exact T.σRep_naturality V a f hX hY

end ThomSystem

/-- Transition maps for the degrees with the same image in `ℤ` contain a Thom system. -/
def Transitions.thomSystem (Θ : T.Transitions (gradingToInt G).ker) : T.ThomSystem where
  p m {a b} e := Θ.θ (by rw [e, add_sub_cancel_left]; exact thomShift_mem_ker m)
  isIso_p m {a b} e := (Θ.iso (by
    rw [e, add_sub_cancel_left]; exact thomShift_mem_ker m : b - a ∈ _)).isIso_hom
  p_add m n {a b c} e e' e'' := Θ.θ_trans _ _ _
  σ_comm m {a b} e e' X hX := Θ.σ_comm _ _ X hX
  σRep_comm V m {a b} e e' X hX := Θ.σRep_comm V _ _ X hX

/-- **The existence of a theory graded over `ℤ`** (T. tom Dieck, *Transformation Groups*, p. 145):
for a stable cohomology theory `h` which is graded over `R(G) × ℤ` there is a theory `h'` graded
over `ℤ` with natural isomorphisms `h^a(X) ≅ h'^{dim(a)}(X)` which are compatible with all
suspension isomorphisms if and only if `h` has a Thom system. -/
theorem exists_integerGrading_iff :
    (∃ T' : StableCohomologyTheory.{u, v, w} C ℤ, Nonempty (T.Comparison T' (gradingToInt G))) ↔
      Nonempty T.ThomSystem :=
  exists_comparison_iff.trans ⟨fun ⟨Θ⟩ ↦ ⟨Θ.thomSystem⟩, fun ⟨Θ⟩ ↦ ⟨Θ.transitions⟩⟩

end StableCohomologyTheory

/-! ### Homology -/

namespace StableHomologyTheory

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **A Thom system** of a stable homology theory `h` which is graded over `R(G) × ℤ`: natural
isomorphisms `h_a → h_{a + V - 2|V|}` for the complex representations `V`, which depend only on the
isomorphism class of `V`, are multiplicative with respect to direct sums, and commute with all
suspension maps. -/
structure ThomSystem (T : StableHomologyTheory.{u, v, w} C (repRing ℂ G × ℤ)) extends
    ShiftSystem T.h (thomShift G) where
  σ_comm : ∀ (m : ComplexRepClass G) {a b : repRing ℂ G × ℤ} (e : b = a + thomShift G m)
    (e' : b + T.ι 1 = a + T.ι 1 + thomShift G m) (X) (hX),
      T.σ a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) (m : ComplexRepClass G) {a b : repRing ℂ G × ℤ}
    (e : b = a + thomShift G m)
    (e' : b + T.ρ V.repClass = a + T.ρ V.repClass + thomShift G m) (X) (hX),
      T.σRep V a X hX ≫ (p m e').app _ = (p m e).app _ ≫ T.σRep V b X hX

variable {T : StableHomologyTheory.{u, v, w} C (repRing ℂ G × ℤ)}

namespace ThomSystem

variable (Θ : T.ThomSystem)

/-- **The transition maps of a Thom system**, `h_a → h_b` for all degrees `a` and `b` with the
same image in `ℤ`. -/
def transitions : T.Transitions (gradingToInt G).ker where
  toTransitionMaps := Θ.transitionMaps exists_thomShift_sub thomShift_injective
  σ_comm {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShift_sub e
    have h' : a + T.ι 1 + thomShift G m = b + T.ι 1 + thomShift G n := by
      rw [add_right_comm, h, add_right_comm]
    have h1 : a + thomShift G m + T.ι 1 = a + T.ι 1 + thomShift G m := add_right_comm _ _ _
    have h2 : a + thomShift G m + T.ι 1 = b + T.ι 1 + thomShift G n := h1.trans h'
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σ a X hX ≫ ·) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σ_comm n h h2, Θ.σ_comm m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e m n rfl h _).symm
  σRep_comm V {a b} e e' X hX := by
    obtain ⟨m, n, h⟩ := ShiftSystem.exists_common exists_thomShift_sub e
    have h1 : a + thomShift G m + T.ρ V.repClass = a + T.ρ V.repClass + thomShift G m :=
      add_right_comm _ _ _
    have h2 : a + thomShift G m + T.ρ V.repClass = b + T.ρ V.repClass + thomShift G n := by
      rw [h, add_right_comm]
    have := Θ.isIso_p n h2
    rw [← cancel_mono ((Θ.p n h2).app _), Category.assoc, Category.assoc]
    refine (congrArg (T.σRep V a X hX ≫ ·) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e' m n h1 h2 _)).trans ?_
    rw [Θ.σRep_comm V n h h2, Θ.σRep_comm V m rfl h1, ← Category.assoc]
    exact congrArg (· ≫ _) (Θ.transition_comp_app exists_thomShift_sub
      thomShift_injective e m n rfl h _).symm

/-- The degree `a + V` is the shift of the degree `a + 2|V|` by `(V, -2|V|)`. -/
theorem thomDegree_eq (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ) :
    a + T.ρ V.repClass = a + (0, 2 * (Module.finrank ℂ V : ℤ)) + thomShift G (.mk V) := by
  rw [thomShift_mk, hρ, add_assoc]
  refine congrArg (a + ·) (Prod.ext (zero_add _).symm ?_)
  exact (add_neg_cancel _).symm

/-- **The Thom isomorphism** `h_a(X) ≅ h_{a + 2|V|}(S^V ∧ X)` of a Thom system: the composite of the
suspension isomorphism `σ^V` and the inverse of the isomorphism of the system. -/
def thomIso (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ) (X : C.FullSubcategory)
    (hX : C ((suspension V).obj X.obj)) : (T.h a).obj X ≅
      (T.h (a + (0, 2 * (Module.finrank ℂ V : ℤ)))).obj ⟨_, hX⟩ :=
  haveI := T.isIso_σRep V a X hX
  haveI := Θ.isIso_p (.mk V) (thomDegree_eq hρ V a)
  asIso (T.σRep V a X hX) ≪≫ (asIso ((Θ.p (.mk V) (thomDegree_eq hρ V a)).app _)).symm

/-- The Thom isomorphism followed by the map of the Thom system is the suspension isomorphism. -/
theorem thomIso_comp (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ)
    (X : C.FullSubcategory) (hX) : (Θ.thomIso hρ V a X hX).hom ≫
      (Θ.p (.mk V) (thomDegree_eq hρ V a)).app _ = T.σRep V a X hX := by
  have := Θ.isIso_p (.mk V) (thomDegree_eq hρ V a)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- **The Thom isomorphisms are natural.** -/
theorem thomIso_naturality (hρ : T.ρ = .inl _ _) (V : ComplexRep G) (a : repRing ℂ G × ℤ)
    {X Y : C.FullSubcategory} (f : X ⟶ Y) (hX) (hY) :
    (T.h a).map f ≫ (Θ.thomIso hρ V a Y hY).hom = (Θ.thomIso hρ V a X hX).hom ≫
      (T.h _).map (ObjectProperty.homMk ((suspension V).map f.hom) :
        (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hY⟩) := by
  have := Θ.isIso_p (.mk V) (thomDegree_eq hρ V a)
  rw [← cancel_mono ((Θ.p (.mk V) (thomDegree_eq hρ V a)).app _), Category.assoc, Category.assoc,
    NatTrans.naturality, thomIso_comp, ← Category.assoc, thomIso_comp]
  exact T.σRep_naturality V a f hX hY

end ThomSystem

/-- Transition maps for the degrees with the same image in `ℤ` contain a Thom system. -/
def Transitions.thomSystem (Θ : T.Transitions (gradingToInt G).ker) : T.ThomSystem where
  p m {a b} e := Θ.θ (by rw [e, add_sub_cancel_left]; exact thomShift_mem_ker m)
  isIso_p m {a b} e := (Θ.iso (by
    rw [e, add_sub_cancel_left]; exact thomShift_mem_ker m : b - a ∈ _)).isIso_hom
  p_add m n {a b c} e e' e'' := Θ.θ_trans _ _ _
  σ_comm m {a b} e e' X hX := Θ.σ_comm _ _ X hX
  σRep_comm V m {a b} e e' X hX := Θ.σRep_comm V _ _ X hX

/-- **The existence of a theory graded over `ℤ`** (T. tom Dieck, *Transformation Groups*, p. 145):
for a stable homology theory `h` which is graded over `R(G) × ℤ` there is a theory `h'` graded over
`ℤ` with natural isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)` which are compatible with all suspension
isomorphisms if and only if `h` has a Thom system. -/
theorem exists_integerGrading_iff :
    (∃ T' : StableHomologyTheory.{u, v, w} C ℤ, Nonempty (T.Comparison T' (gradingToInt G))) ↔
      Nonempty T.ThomSystem :=
  exists_comparison_iff.trans ⟨fun ⟨Θ⟩ ↦ ⟨Θ.thomSystem⟩, fun ⟨Θ⟩ ↦ ⟨Θ.transitions⟩⟩

end StableHomologyTheory

end TopComb
