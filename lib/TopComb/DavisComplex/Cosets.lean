module

public import TopComb.DavisComplex.Spherical
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Order.Hom.Set

/-!
# The poset of spherical cosets

The cells of the Davis complex of a Coxeter system `cs : CoxeterSystem M W` are the cosets `w W_T`
of the finite standard parabolic subgroups `W_T`, ordered by inclusion.

* `TopComb.DavisComplex.SphericalCoset`: the poset of the spherical cosets, as subsets of `W`.
* `TopComb.DavisComplex.SphericalCoset.mk_le_mk_iff`: `w W_T ⊆ u W_S` if and only if `T ⊆ S` and
  `u⁻¹ w ∈ W_S`; so a coset determines its type `T` (`SphericalCoset.type`).
* `TopComb.DavisComplex.SphericalCoset.mem_stabilizer_mk_iff`: **the stabilizer of `w W_T` is the
  finite group `w W_T w⁻¹`.**
* `TopComb.DavisComplex.SphericalCoset.exists_smul_eq_iff`: two cosets lie in the same orbit if and
  only if they have the same type.
* `TopComb.DavisComplex.SphericalCoset.finite_Iic`, `finite_Ici`: the poset is locally finite, if
  the set of simple reflections is finite.
* `TopComb.DavisComplex.chamberIso`: the *chamber* of `1`, the poset of the spherical cosets that
  contain `1`, is isomorphic to the poset of the spherical sets, that is, to the poset of the faces
  of the nerve with the empty face.

## References

* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open TopComb.Coxeter
open scoped Pointwise

namespace TopComb.DavisComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The poset of the spherical cosets** of a Coxeter system: the cosets `w W_T` of the finite
standard parabolic subgroups, ordered by inclusion. -/
def SphericalCoset : Type _ :=
  {C : Set W // ∃ (w : W) (T : Set B), IsSpherical cs T ∧ C = w • (cs.parabolic T : Set W)}

namespace SphericalCoset

instance : PartialOrder (SphericalCoset cs) := Subtype.partialOrder _

instance : SetLike (SphericalCoset cs) W := ⟨Subtype.val, Subtype.val_injective⟩

variable {cs}

/-- The coset `w W_T` of a spherical set `T`. -/
def mk (w : W) (T : Set B) (hT : IsSpherical cs T) : SphericalCoset cs := ⟨_, w, T, hT, rfl⟩

theorem mem_mk {w x : W} {T : Set B} {hT : IsSpherical cs T} :
    x ∈ mk w T hT ↔ w⁻¹ * x ∈ cs.parabolic T := by
  change x ∈ w • (cs.parabolic T : Set W) ↔ _
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]

theorem exists_eq_mk (C : SphericalCoset cs) : ∃ w T, ∃ hT : IsSpherical cs T, C = mk w T hT := by
  obtain ⟨_, w, T, hT, rfl⟩ := C
  exact ⟨w, T, hT, rfl⟩

theorem le_iff {C D : SphericalCoset cs} : C ≤ D ↔ ∀ x ∈ C, x ∈ D := Iff.rfl

@[ext]
theorem ext {C D : SphericalCoset cs} (h : ∀ x, x ∈ C ↔ x ∈ D) : C = D := SetLike.ext h

theorem self_mem_mk (w : W) (T : Set B) (hT : IsSpherical cs T) : w ∈ mk w T hT := by
  simp [mem_mk]

/-- **Inclusion of cosets.** -/
theorem mk_le_mk_iff {w u : W} {T S : Set B} {hT : IsSpherical cs T} {hS : IsSpherical cs S} :
    mk w T hT ≤ mk u S hS ↔ T ⊆ S ∧ u⁻¹ * w ∈ cs.parabolic S := by
  simp only [le_iff, mem_mk]
  constructor
  · intro h
    have hw : u⁻¹ * w ∈ cs.parabolic S := h w (by simp)
    refine ⟨(parabolic_le_parabolic_iff cs).mp fun x hx => ?_, hw⟩
    have := h (w * x) (by simpa using hx)
    rwa [← mul_assoc, mul_mem_cancel_left hw] at this
  · rintro ⟨hTS, hw⟩ x hx
    have := mul_mem hw (cs.parabolic_mono hTS hx)
    rwa [mul_assoc, mul_inv_cancel_left] at this

theorem mk_eq_mk_iff {w u : W} {T S : Set B} {hT : IsSpherical cs T} {hS : IsSpherical cs S} :
    mk w T hT = mk u S hS ↔ T = S ∧ u⁻¹ * w ∈ cs.parabolic S := by
  refine ⟨fun h => ?_, ?_⟩
  · have h₁ := mk_le_mk_iff.mp h.le
    exact ⟨h₁.1.antisymm (mk_le_mk_iff.mp h.ge).1, h₁.2⟩
  · rintro ⟨rfl, h⟩
    refine le_antisymm (mk_le_mk_iff.mpr ⟨subset_rfl, h⟩) (mk_le_mk_iff.mpr ⟨subset_rfl, ?_⟩)
    simpa using inv_mem h

theorem nonempty (C : SphericalCoset cs) : ∃ w, w ∈ C := by
  obtain ⟨w, T, hT, rfl⟩ := C.exists_eq_mk
  exact ⟨w, self_mem_mk w T hT⟩

/-- The spherical cosets are finite sets. -/
theorem finite_coe (C : SphericalCoset cs) : {w | w ∈ C}.Finite := by
  obtain ⟨w, T, hT, rfl⟩ := C.exists_eq_mk
  have : Finite (cs.parabolic T) := hT
  exact ((Set.toFinite (cs.parabolic T : Set W)).image fun x => w * x).subset fun x hx =>
    ⟨w⁻¹ * x, (mem_mk (hT := hT)).mp hx, by simp⟩

/-- The type `T` of a coset `w W_T`: the set of all `i` such that `w` and `w (s i)` lie in the coset
for some `w`. -/
def type (C : SphericalCoset cs) : Set B := {i | ∃ w ∈ C, w * cs.simple i ∈ C}

@[simp]
theorem type_mk (w : W) (T : Set B) (hT : IsSpherical cs T) : (mk w T hT).type = T := by
  ext i
  constructor
  · rintro ⟨x, hx, hx'⟩
    rw [mem_mk] at hx hx'
    rw [← mul_assoc, mul_mem_cancel_left hx] at hx'
    exact cs.simple_mem_parabolic_iff.mp hx'
  · exact fun hi => ⟨w, self_mem_mk w T hT, by simpa [mem_mk] using cs.simple_mem_parabolic hi⟩

theorem isSpherical_type (C : SphericalCoset cs) : IsSpherical cs C.type := by
  obtain ⟨w, T, hT, rfl⟩ := C.exists_eq_mk
  rwa [type_mk]

/-- A coset is the coset of each of its elements. -/
theorem eq_mk_of_mem {C : SphericalCoset cs} {w : W} (hw : w ∈ C) :
    C = mk w C.type C.isSpherical_type := by
  obtain ⟨u, T, hT, rfl⟩ := C.exists_eq_mk
  exact mk_eq_mk_iff.mpr ⟨by simp, by simpa [mem_mk] using inv_mem (mem_mk.mp hw)⟩

theorem mem_iff_of_mem {C : SphericalCoset cs} {w x : W} (hw : w ∈ C) :
    x ∈ C ↔ w⁻¹ * x ∈ cs.parabolic C.type := by
  conv_lhs => rw [eq_mk_of_mem hw]
  exact mem_mk

/-- If two cosets have a common element, they are ordered as their types. -/
theorem le_iff_type_subset {C D : SphericalCoset cs} {w : W} (hC : w ∈ C) (hD : w ∈ D) :
    C ≤ D ↔ C.type ⊆ D.type := by
  conv_lhs => rw [eq_mk_of_mem hC, eq_mk_of_mem hD]
  simp [mk_le_mk_iff]

theorem type_mono {C D : SphericalCoset cs} (h : C ≤ D) : C.type ⊆ D.type := by
  obtain ⟨w, hw⟩ := C.nonempty
  exact (le_iff_type_subset hw (h hw)).mp h

theorem type_ssubset {C D : SphericalCoset cs} (h : C < D) : C.type ⊂ D.type := by
  obtain ⟨w, hw⟩ := C.nonempty
  exact ⟨type_mono h.le, fun h' => h.not_ge ((le_iff_type_subset (h.le hw) hw).mpr h')⟩

theorem type_mk_mono {w : W} {T : Set B} {hT : IsSpherical cs T} {C : SphericalCoset cs}
    (hw : w ∈ C) : mk w T hT ≤ C ↔ T ⊆ C.type := by
  rw [le_iff_type_subset (self_mem_mk w T hT) hw, type_mk]

/-! ### The action of the Coxeter group -/

instance : MulAction W (SphericalCoset cs) where
  smul x C := ⟨x • C.1, by
    obtain ⟨_, w, T, hT, rfl⟩ := C
    exact ⟨x * w, T, hT, (mul_smul x w _).symm⟩⟩
  one_smul C := Subtype.ext (one_smul W C.1)
  mul_smul x y C := Subtype.ext (mul_smul x y C.1)

theorem mem_smul_iff {x w : W} {C : SphericalCoset cs} : w ∈ x • C ↔ x⁻¹ * w ∈ C :=
  Set.mem_smul_set_iff_inv_smul_mem

@[simp]
theorem smul_mk (x w : W) (T : Set B) (hT : IsSpherical cs T) :
    x • mk w T hT = mk (x * w) T hT := by
  ext y
  simp [mem_smul_iff, mem_mk, mul_assoc]

theorem smul_le_smul_iff {x : W} {C D : SphericalCoset cs} : x • C ≤ x • D ↔ C ≤ D :=
  Set.smul_set_subset_smul_set_iff

instance : CovariantClass W (SphericalCoset cs) (· • ·) (· ≤ ·) :=
  ⟨fun _ _ _ h => smul_le_smul_iff.mpr h⟩

@[simp]
theorem type_smul (x : W) (C : SphericalCoset cs) : (x • C).type = C.type := by
  obtain ⟨w, T, hT, rfl⟩ := C.exists_eq_mk
  simp

/-- **The stabilizers are the conjugates of the finite standard parabolic subgroups**: `x` maps the
coset `w W_T` to itself if and only if `w⁻¹ x w ∈ W_T`. -/
theorem mem_stabilizer_mk_iff {x w : W} {T : Set B} {hT : IsSpherical cs T} :
    x ∈ MulAction.stabilizer W (mk w T hT) ↔ w⁻¹ * x * w ∈ cs.parabolic T := by
  rw [MulAction.mem_stabilizer_iff, smul_mk, mk_eq_mk_iff, and_iff_right rfl, mul_assoc]

/-- The stabilizers of the action on the spherical cosets are finite. -/
instance finite_stabilizer (C : SphericalCoset cs) : Finite (MulAction.stabilizer W C) := by
  obtain ⟨w, T, hT, rfl⟩ := C.exists_eq_mk
  have : Finite (cs.parabolic T) := hT
  refine Finite.of_injective (fun x : MulAction.stabilizer W (mk w T hT) =>
    (⟨_, mem_stabilizer_mk_iff.mp x.2⟩ : cs.parabolic T)) fun x y h => Subtype.ext ?_
  simpa using congrArg Subtype.val h

/-- If the image `x C` of a coset is comparable with `C`, then `x C = C`, since the action preserves
types. So an element that maps a chain of cosets to itself fixes all members of the chain. -/
theorem smul_eq_self_of_le {x : W} {C : SphericalCoset cs} (h : x • C ≤ C ∨ C ≤ x • C) :
    x • C = C := by
  have key {C D : SphericalCoset cs} (h : C ≤ D) (ht : C.type = D.type) : C = D := by
    obtain ⟨w, hw⟩ := C.nonempty
    exact le_antisymm h ((le_iff_type_subset (h hw) hw).mpr ht.ge)
  exact h.elim (fun h => key h (type_smul x C)) fun h => (key h (type_smul x C).symm).symm

/-- **The orbits are the types**: two spherical cosets lie in one orbit of the Coxeter group if and
only if they have the same type. In particular there are finitely many orbits if the set of simple
reflections is finite. -/
theorem exists_smul_eq_iff {C D : SphericalCoset cs} : (∃ x : W, x • C = D) ↔ C.type = D.type := by
  constructor
  · rintro ⟨x, rfl⟩
    exact (type_smul x C).symm
  · intro h
    obtain ⟨w, hw⟩ := C.nonempty
    obtain ⟨u, hu⟩ := D.nonempty
    refine ⟨u * w⁻¹, ?_⟩
    rw [eq_mk_of_mem hw, eq_mk_of_mem hu, smul_mk, mk_eq_mk_iff]
    exact ⟨h, by simp⟩

/-! ### Finiteness -/

/-- A coset contains only finitely many cosets. -/
theorem finite_Iic (C : SphericalCoset cs) : (Set.Iic C).Finite :=
  Set.Finite.of_finite_image (C.finite_coe.finite_subsets.subset (by
    rintro _ ⟨D, hD, rfl⟩
    exact fun x hx => hD hx)) (Subtype.val_injective.injOn (s := Set.Iic C))

/-- If the set of simple reflections is finite, then a coset is contained in only finitely many
spherical cosets. -/
theorem finite_Ici [Finite B] (C : SphericalCoset cs) : (Set.Ici C).Finite := by
  obtain ⟨w, hw⟩ := C.nonempty
  refine Set.Finite.of_finite_image (f := type) (Set.toFinite _) fun D hD E hE h => ?_
  exact le_antisymm ((le_iff_type_subset (hD hw) (hE hw)).mpr h.le)
    ((le_iff_type_subset (hE hw) (hD hw)).mpr h.ge)

end SphericalCoset

/-! ### The chamber -/

open SphericalCoset

/-- The chamber of `w`: the set of the spherical cosets that contain `w`. -/
def chamber (w : W) : Set (SphericalCoset cs) := {C | w ∈ C}

theorem mem_chamber {w : W} {C : SphericalCoset cs} : C ∈ chamber cs w ↔ w ∈ C := Iff.rfl

theorem isUpperSet_chamber (w : W) : IsUpperSet (chamber cs w) := fun _ _ h hw => h hw

/-- **The chamber of `w` is the poset of spherical sets**, by the map `T ↦ w W_T`. Without its least
element `∅` this is the poset of the faces of the nerve, so the order complex of the chamber is the
cone over the barycentric subdivision of the nerve. -/
def chamberIso (w : W) : {T : Set B // IsSpherical cs T} ≃o chamber cs w where
  toFun T := ⟨mk w T.1 T.2, self_mem_mk w T.1 T.2⟩
  invFun C := ⟨C.1.type, C.1.isSpherical_type⟩
  left_inv T := Subtype.ext (type_mk w T.1 T.2)
  right_inv C := Subtype.ext (eq_mk_of_mem C.2).symm
  map_rel_iff' {S T} := by
    change mk w S.1 S.2 ≤ mk w T.1 T.2 ↔ S.1 ⊆ T.1
    simp [mk_le_mk_iff]

/-- The chambers cover the poset of spherical cosets. -/
theorem iUnion_chamber : ⋃ w, chamber cs w = Set.univ :=
  Set.eq_univ_of_forall fun C => Set.mem_iUnion.mpr C.nonempty

theorem smul_mem_chamber_iff {x w : W} {C : SphericalCoset cs} :
    x • C ∈ chamber cs (x * w) ↔ C ∈ chamber cs w := by
  simp [mem_chamber, mem_smul_iff]

/-- **The chamber of `1` is a strict fundamental domain**: every orbit meets it in exactly one
coset. -/
theorem existsUnique_mem_chamber_one (C : SphericalCoset cs) :
    ∃! D, D ∈ chamber cs 1 ∧ ∃ x : W, x • C = D := by
  refine ⟨mk 1 C.type C.isSpherical_type, ⟨self_mem_mk 1 _ C.isSpherical_type,
    exists_smul_eq_iff.mpr (type_mk _ _ C.isSpherical_type).symm⟩, fun D ⟨hD, h⟩ => ?_⟩
  rw [eq_mk_of_mem hD, mk_eq_mk_iff]
  exact ⟨(exists_smul_eq_iff.mp h).symm, by simp⟩

end TopComb.DavisComplex
