module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Pointed quotient spaces and wedges

* `TopComb.LatticeComplements.BasedQuotient A`: the pointed space `X / A` for a subset `A` of a
  space `X`. All points of `A` are identified with the base point `BasedQuotient.pt A`. If `A` is
  empty, then `X / A` is `X` with an isolated base point.
* `TopComb.LatticeComplements.BasedQuotient.congr`: homeomorphic pairs have homeomorphic quotients.
* `TopComb.LatticeComplements.Wedge X x`: the wedge of the spaces `X i` with the base points `x i`,
  the quotient of their disjoint union by the set of all base points. The wedge of an empty family
  is a point.
-/

@[expose] public section

open Set Topology

namespace TopComb.LatticeComplements

variable {X Y : Type*}

/-- The relation on `X` with a further point that identifies the points of `A` with the further
point. -/
def basedQuotientSetoid (A : Set X) : Setoid (X ⊕ PUnit.{1}) where
  r a b := a = b ∨ Sum.elim (· ∈ A) (fun _ => True) a ∧ Sum.elim (· ∈ A) (fun _ => True) b
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, by
    rintro a b c (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr ⟨h.1, h'.2⟩⟩

/-- **The pointed quotient space `X / A`**: all points of the subset `A` of `X` are identified with
a base point. For `A = ∅` the base point is an isolated point that is added to `X`. -/
def BasedQuotient (A : Set X) : Type _ := Quotient (basedQuotientSetoid A)

namespace BasedQuotient

variable (A : Set X)

/-- The class of a point of `X` in `X / A`. -/
def mk (x : X) : BasedQuotient A := Quotient.mk (basedQuotientSetoid A) (Sum.inl x)

/-- The base point of `X / A`. -/
def pt : BasedQuotient A := Quotient.mk (basedQuotientSetoid A) (Sum.inr PUnit.unit)

variable {A}

theorem mk_eq_mk {x y : X} : mk A x = mk A y ↔ x = y ∨ x ∈ A ∧ y ∈ A :=
  Quotient.eq.trans (or_congr Sum.inl_injective.eq_iff Iff.rfl)

theorem mk_eq_pt {x : X} : mk A x = pt A ↔ x ∈ A :=
  Quotient.eq.trans ⟨fun h => h.elim (fun h => (Sum.inl_ne_inr h).elim) And.left,
    fun h => Or.inr ⟨h, trivial⟩⟩

@[elab_as_elim]
theorem ind {p : BasedQuotient A → Prop} (hpt : p (pt A)) (hmk : ∀ x, p (mk A x))
    (z : BasedQuotient A) : p z :=
  Quotient.ind (fun x => x.casesOn hmk fun _ => hpt) z

/-- A map on `X` that is constant on `A` induces a map on `X / A`. -/
def lift (y : Y) (f : X → Y) (hf : ∀ x ∈ A, f x = y) : BasedQuotient A → Y :=
  Quotient.lift (Sum.elim f fun _ => y) (by
    rintro a b (rfl | ⟨ha, hb⟩)
    · rfl
    · have key : ∀ c : X ⊕ PUnit.{1}, Sum.elim (· ∈ A) (fun _ => True) c →
          Sum.elim f (fun _ => y) c = y := by
        rintro (x | _) h
        · exact hf x h
        · rfl
      rw [key a ha, key b hb])

@[simp] theorem lift_mk (y : Y) (f : X → Y) (hf : ∀ x ∈ A, f x = y) (x : X) :
    lift y f hf (mk A x) = f x := rfl

@[simp] theorem lift_pt (y : Y) (f : X → Y) (hf : ∀ x ∈ A, f x = y) :
    lift y f hf (pt A) = y := rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

instance : TopologicalSpace (BasedQuotient A) :=
  inferInstanceAs (TopologicalSpace (Quotient (basedQuotientSetoid A)))

theorem continuous_mk : Continuous (mk A) := continuous_quotient_mk'.comp continuous_inl

theorem isClosed_iff {s : Set (BasedQuotient A)} : IsClosed s ↔ IsClosed (mk A ⁻¹' s) := by
  refine (isQuotientMap_quotient_mk' (s := basedQuotientSetoid A)).isClosed_preimage.symm.trans
    (isClosed_sum_iff.trans (and_iff_left ?_))
  exact isClosed_discrete _

theorem continuous_iff {f : BasedQuotient A → Y} : Continuous f ↔ Continuous (f ∘ mk A) := by
  simp only [continuous_iff_isClosed, isClosed_iff, preimage_comp]

theorem continuous_lift {y : Y} {f : X → Y} (hf : ∀ x ∈ A, f x = y) (hc : Continuous f) :
    Continuous (lift y f hf) := continuous_iff.2 hc

/-- If `A` is not empty, then `X / A` is a quotient of `X`. -/
theorem isQuotientMap_mk (hA : A.Nonempty) : IsQuotientMap (mk A) := by
  refine isQuotientMap_iff_isClosed.2 ⟨fun z => ?_, fun s => isClosed_iff⟩
  induction z using ind with
  | hpt => exact ⟨hA.some, mk_eq_pt.2 hA.some_mem⟩
  | hmk x => exact ⟨x, rfl⟩

/-- Homeomorphic pairs of spaces have homeomorphic pointed quotient spaces. -/
def congr {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (h : ∀ x, e x ∈ B ↔ x ∈ A) :
    BasedQuotient A ≃ₜ BasedQuotient B where
  toFun := lift (pt B) (mk B ∘ e) fun x hx => mk_eq_pt.2 ((h x).2 hx)
  invFun := lift (pt A) (mk A ∘ e.symm) fun y hy => mk_eq_pt.2
    ((h _).1 (by rwa [e.apply_symm_apply]))
  left_inv z := by
    induction z using ind with
    | hpt => rfl
    | hmk x => exact congrArg (mk A) (e.symm_apply_apply x)
  right_inv z := by
    induction z using ind with
    | hpt => rfl
    | hmk x => exact congrArg (mk B) (e.apply_symm_apply x)
  continuous_toFun := continuous_lift _ (continuous_mk.comp e.continuous)
  continuous_invFun := continuous_lift _ (continuous_mk.comp e.symm.continuous)

end BasedQuotient

/-! ### Wedges -/

section Wedge

variable {I : Type*} {Z : I → Type*}

/-- **The wedge** of the spaces `Z i` with the base points `z i`: the disjoint union with all base
points identified. The wedge of an empty family is a point. -/
abbrev Wedge (Z : I → Type*) (z : ∀ i, Z i) : Type _ :=
  BasedQuotient {p : Σ i, Z i | p.2 = z p.1}

variable {z : ∀ i, Z i}

/-- The inclusion of a summand into the wedge. -/
def Wedge.incl (z : ∀ i, Z i) (i : I) (x : Z i) : Wedge Z z := BasedQuotient.mk _ ⟨i, x⟩

/-- The base point of the wedge. -/
abbrev Wedge.pt (z : ∀ i, Z i) : Wedge Z z := BasedQuotient.pt _

theorem Wedge.incl_eq_pt {i : I} {x : Z i} : Wedge.incl z i x = Wedge.pt z ↔ x = z i :=
  BasedQuotient.mk_eq_pt

@[elab_as_elim]
theorem Wedge.ind {p : Wedge Z z → Prop} (hpt : p (Wedge.pt z)) (hincl : ∀ i x, p (.incl z i x))
    (w : Wedge Z z) : p w :=
  BasedQuotient.ind hpt (fun x => hincl x.1 x.2) w

variable [∀ i, TopologicalSpace (Z i)]

theorem Wedge.continuous_incl (i : I) : Continuous (Wedge.incl z i) :=
  BasedQuotient.continuous_mk.comp continuous_sigmaMk

theorem Wedge.continuous_iff [TopologicalSpace Y] {f : Wedge Z z → Y} :
    Continuous f ↔ ∀ i, Continuous (f ∘ Wedge.incl z i) :=
  BasedQuotient.continuous_iff.trans continuous_sigma_iff

end Wedge

end TopComb.LatticeComplements
