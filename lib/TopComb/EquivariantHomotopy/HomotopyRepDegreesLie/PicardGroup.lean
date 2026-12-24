module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Torsion
public import TopComb.Algebra.ConductorSquare.PicardSequence
public import TopComb.BurnsideRingLie.CokernelExponent

/-!
# The group which classifies degree functions, for compact Lie groups

Let `G` be a compact Lie group, `φ(G)` the compact space of the conjugacy classes of closed
subgroups `H` with finite `WH`, `C(G)` the ring of the continuous functions `φ(G) → ℤ`,
`A(G) ⊆ C(G)` the Burnside ring, and `o(G)` the least common multiple of the numbers `|WH|` for
`(H) ∈ φ(G)`. Since `o(G) C(G) ⊆ A(G)`, there are the rings `C(G)/o(G)C(G) ⊇ A(G)/o(G)C(G)` and
the group `Pic(G) = C̄* / C* Ā*` (T. tom Dieck, *Transformation Groups*, II (10.24), p. 175).

* `TopComb.ConductorUnitGroup`: the group `(C/I)* / C* (A/I)*` for commutative rings `A ⊆ C` with a
  common ideal `I`; `TopComb.ConductorUnitGroup.mk_eq_mk_iff` describes the equality of classes if
  the units of `C/I` have finite order.
* `TopComb.HomotopyRep.lieWeylIdeal`: the ideal `o(G) C(G)`.
* `TopComb.HomotopyRep.LiePicardGroup`: the group (10.24).
* `TopComb.HomotopyRep.liePicardClass`: the class of a function with values prime to `o(G)`.
* `TopComb.HomotopyRep.liePicardClass_eq_iff`: equality of classes in terms of functions.
* `TopComb.HomotopyRep.liePicardKernelEquiv`: the group as a subgroup of the Picard group of the
  ring `A(G)`.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

/-! ### Units in conductor squares -/

section Conductor

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {I : Ideal C}

/-- If the units of `C/I` have finite order, then an element of `A` whose class is a unit `u` of
`C/I` gives a unit of the subring `A/I`. -/
theorem mem_conductorBaseUnits_of_isTorsion (hC : IsMulTorsion (C ⧸ I)ˣ) {u : (C ⧸ I)ˣ} {a : A}
    (ha : conductorMap I a = u) : u ∈ conductorBaseUnits A I := by
  obtain ⟨n, hn, h1⟩ := (hC u).exists_pow_eq_one
  refine (mem_conductorBaseUnits I).mpr ⟨a, a ^ (n - 1), ha, ?_⟩
  rw [map_pow, ha, ← Units.val_pow_eq_pow_val]
  refine congrArg Units.val (eq_inv_of_mul_eq_one_left ?_)
  rw [← pow_succ, Nat.sub_add_cancel hn, h1]

variable (A I) in
/-- The group `(C/I)* / C* (A/I)*` for commutative rings `A ⊆ C` with a common ideal `I`. It is the
kernel of `Pic(A) → Pic(C) × Pic(A/I)`, see `TopComb.conductorKernelEquiv`. -/
def ConductorUnitGroup : Type _ := (C ⧸ I)ˣ ⧸ (conductorCoverUnits I ⊔ conductorBaseUnits A I)

instance : CommGroup (ConductorUnitGroup A I) := QuotientGroup.Quotient.commGroup _

variable (A I) in
/-- The class of a unit of `C/I`. -/
def ConductorUnitGroup.mk : (C ⧸ I)ˣ →* ConductorUnitGroup A I := QuotientGroup.mk' _

/-- Every element is the class of a unit. -/
theorem ConductorUnitGroup.mk_surjective : Function.Surjective (ConductorUnitGroup.mk A I) :=
  QuotientGroup.mk_surjective

/-- **Equality in `(C/I)* / C* (A/I)*`**, if the units of `C/I` have finite order: the classes of
the units `u` and `v` agree if and only if there are a unit `ε` of `C` and an element `a` of `A`
with `v = ε a u` in `C/I`. -/
theorem ConductorUnitGroup.mk_eq_mk_iff (hC : IsMulTorsion (C ⧸ I)ˣ) {u v : (C ⧸ I)ˣ} :
    mk A I u = mk A I v ↔
      ∃ (ε : Cˣ) (a : A), (v : C ⧸ I) = Ideal.Quotient.mk I ε * conductorMap I a * u := by
  refine QuotientGroup.eq.trans ?_
  constructor
  · intro h
    obtain ⟨_, ⟨ε, rfl⟩, w, hw, hu⟩ := Subgroup.mem_sup.mp h
    obtain ⟨a, -, ha, -⟩ := (mem_conductorBaseUnits I).mp hw
    refine ⟨ε, a, ?_⟩
    rw [eq_inv_mul_iff_mul_eq] at hu
    rw [ha, ← hu, Units.val_mul, Units.val_mul, mul_comm]
    rfl
  · rintro ⟨ε, a, h⟩
    let e : (C ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom ε
    have ha : conductorMap I a = (e⁻¹ * (v * u⁻¹) : (C ⧸ I)ˣ) := by
      rw [Units.val_mul, Units.val_mul, h, mul_assoc _ (u : C ⧸ I), Units.mul_inv, mul_one]
      exact ((Units.inv_mul_cancel_left e _)).symm
    refine Subgroup.mem_sup.mpr ⟨e, ⟨ε, rfl⟩, _, mem_conductorBaseUnits_of_isTorsion hC ha, ?_⟩
    rw [mul_inv_cancel_left, mul_comm]

end Conductor

namespace HomotopyRep

/-! ### The rings and the group -/

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The ring `C(G)` of the continuous functions `φ(G) → ℤ`, where `φ(G)` is the space of the
conjugacy classes of closed subgroups `H` with finite `WH`. -/
abbrev ClassFunctionRing (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] : Type :=
  LocallyConstant (finiteWeylClasses G) ℤ

/-- The ring `C(G)` is an algebra over the Burnside ring. -/
instance lieGhostAlgebra : Algebra (LieBurnsideRing G) (ClassFunctionRing G) :=
  (LieBurnsideRing.ghost G).toAlgebra

/-- The ideal `o(G) C(G)`. -/
def lieWeylIdeal : Ideal (ClassFunctionRing G) :=
  Ideal.span {(LieBurnsideRing.weylExponent G : ClassFunctionRing G)}

/-- **The group II (10.24)**: `Pic(G) = C̄* / C* Ā*` for the rings `C̄ = C(G)/o(G)C(G)` and
`Ā = A(G)/o(G)C(G)`. -/
def LiePicardGroup : Type := ConductorUnitGroup (LieBurnsideRing G) (lieWeylIdeal G)

instance : CommGroup (LiePicardGroup G) :=
  inferInstanceAs (CommGroup (ConductorUnitGroup (LieBurnsideRing G) (lieWeylIdeal G)))

variable {G}

omit [T2Space G] in
/-- The values of a function in `C(G)` are divisible by `o(G)` if and only if the function belongs
to `o(G) C(G)`. -/
theorem mem_lieWeylIdeal_iff {f : ClassFunctionRing G} :
    f ∈ lieWeylIdeal G ↔ ∀ c, (LieBurnsideRing.weylExponent G : ℤ) ∣ f c := by
  rw [lieWeylIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩ c
    exact ⟨k c, rfl⟩
  · intro h
    refine ⟨f.map (· / (LieBurnsideRing.weylExponent G : ℤ)), LocallyConstant.ext fun c => ?_⟩
    exact (Int.mul_ediv_cancel' (h c)).symm

omit [T2Space G] in
/-- Two functions have the same class in `C(G)/o(G)C(G)` if and only if their values are congruent
modulo `o(G)`. -/
theorem mk_lieWeylIdeal_eq_iff {f g : ClassFunctionRing G} :
    Ideal.Quotient.mk (lieWeylIdeal G) f = Ideal.Quotient.mk (lieWeylIdeal G) g ↔
      ∀ c, f c ≡ g c [ZMOD LieBurnsideRing.weylExponent G] := by
  refine Ideal.Quotient.eq.trans (mem_lieWeylIdeal_iff.trans ?_)
  exact forall_congr' fun c => by rw [Int.modEq_comm, Int.modEq_iff_dvd]; rfl

/-- `o(G) C(G) ⊆ A(G)` (T. tom Dieck, *Transformation Groups*, IV (6.15)). -/
theorem exists_ghost_eq_of_mem_lieWeylIdeal {f : ClassFunctionRing G} (hf : f ∈ lieWeylIdeal G) :
    ∃ a : LieBurnsideRing G, algebraMap (LieBurnsideRing G) (ClassFunctionRing G) a = f := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hf
  obtain ⟨a, ha⟩ := (LieBurnsideRing.forall_smul_mem_range_ghost_iff
    (LieBurnsideRing.weylExponent G : ℤ)).mpr dvd_rfl k
  exact ⟨a, ha.trans (LocallyConstant.ext fun c => rfl)⟩

omit [T2Space G] in
/-- For a function with values prime to `o(G)` a power is congruent to one modulo `o(G)`. -/
theorem mk_lieWeylIdeal_pow {f : ClassFunctionRing G}
    (h : ∀ c, IsCoprime (f c) (LieBurnsideRing.weylExponent G : ℤ)) :
    Ideal.Quotient.mk (lieWeylIdeal G) f ^ (LieBurnsideRing.weylExponent G).totient = 1 := by
  rw [← map_pow, ← map_one (Ideal.Quotient.mk (lieWeylIdeal G)), mk_lieWeylIdeal_eq_iff]
  intro c
  change f c ^ _ ≡ 1 [ZMOD _]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]
  exact congrArg Units.val (ZMod.pow_totient (ZMod.unitOfIsCoprime _ (h c)))

omit [T2Space G] in
/-- The class of a function in `C(G)/o(G)C(G)` is a unit if and only if the values of the function
are prime to `o(G)`. -/
theorem isUnit_mk_lieWeylIdeal_iff {f : ClassFunctionRing G} :
    IsUnit (Ideal.Quotient.mk (lieWeylIdeal G) f) ↔
      ∀ c, IsCoprime (f c) (LieBurnsideRing.weylExponent G : ℤ) := by
  constructor
  · rintro ⟨u, hu⟩ c
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (u⁻¹).val
    have h1 : Ideal.Quotient.mk (lieWeylIdeal G) (f * g) =
        Ideal.Quotient.mk (lieWeylIdeal G) 1 := by
      rw [map_mul, ← hu, hg, map_one, Units.mul_inv]
    obtain ⟨k, hk⟩ := (mk_lieWeylIdeal_eq_iff.mp h1 c).dvd
    refine ⟨g c, k, ?_⟩
    have h2 : 1 - f c * g c = LieBurnsideRing.weylExponent G * k := hk
    linear_combination -h2
  · exact fun h => IsUnit.of_pow_eq_one (mk_lieWeylIdeal_pow h)
      (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (LieBurnsideRing.weylExponent_ne_zero G))).ne'

variable (G) in
omit [T2Space G] in
/-- The units of `C(G)/o(G)C(G)` have finite order. -/
theorem isTorsion_units_lieWeylIdeal :
    IsMulTorsion (ClassFunctionRing G ⧸ lieWeylIdeal G)ˣ := fun u => by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : ClassFunctionRing G ⧸ lieWeylIdeal G)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.totient_pos.mpr (Nat.pos_of_ne_zero
    (LieBurnsideRing.weylExponent_ne_zero G)), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, ← hf]
  exact mk_lieWeylIdeal_pow (isUnit_mk_lieWeylIdeal_iff.mp (hf ▸ u.isUnit))

/-! ### Classes of functions -/

/-- **The class in `Pic(G)`** of a function with values prime to `o(G)`. -/
def liePicardClass (f : ClassFunctionRing G)
    (h : ∀ c, IsCoprime (f c) (LieBurnsideRing.weylExponent G : ℤ)) : LiePicardGroup G :=
  ConductorUnitGroup.mk _ _ (isUnit_mk_lieWeylIdeal_iff.mpr h).unit

/-- Every element of `Pic(G)` is the class of a function. -/
theorem liePicardClass_surjective (x : LiePicardGroup G) : ∃ f h, liePicardClass f h = x := by
  obtain ⟨u, rfl⟩ := ConductorUnitGroup.mk_surjective x
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : ClassFunctionRing G ⧸ lieWeylIdeal G)
  exact ⟨f, isUnit_mk_lieWeylIdeal_iff.mp (hf ▸ u.isUnit), congrArg _ (Units.ext hf)⟩

/-- The class of a product is the product of the classes. -/
theorem liePicardClass_mul {f g : ClassFunctionRing G}
    (hf : ∀ c, IsCoprime (f c) (LieBurnsideRing.weylExponent G : ℤ))
    (hg : ∀ c, IsCoprime (g c) (LieBurnsideRing.weylExponent G : ℤ)) :
    liePicardClass (f * g) (fun c => (hf c).mul_left (hg c)) =
      liePicardClass f hf * liePicardClass g hg :=
  (congrArg (ConductorUnitGroup.mk (LieBurnsideRing G) (lieWeylIdeal G))
    (Units.ext (map_mul (Ideal.Quotient.mk (lieWeylIdeal G)) f g))).trans (map_mul _ _ _)

/-- The class of the constant function one is trivial. -/
theorem liePicardClass_one :
    liePicardClass (1 : ClassFunctionRing G) (fun _ => isCoprime_one_left) = 1 :=
  (congrArg (ConductorUnitGroup.mk (LieBurnsideRing G) (lieWeylIdeal G))
    (Units.ext (map_one (Ideal.Quotient.mk (lieWeylIdeal G))))).trans (map_one _)

/-- **Equality in `Pic(G)`**: the functions `f` and `g` have the same class if and only if there are
an element `a` of the Burnside ring and a continuous function `ε : φ(G) → {1, -1}` with
`g ≡ ε a f` modulo `o(G)`. -/
theorem liePicardClass_eq_iff {f g : ClassFunctionRing G}
    (hf : ∀ c, IsCoprime (f c) (LieBurnsideRing.weylExponent G : ℤ))
    (hg : ∀ c, IsCoprime (g c) (LieBurnsideRing.weylExponent G : ℤ)) :
    liePicardClass f hf = liePicardClass g hg ↔
      ∃ (ε : (ClassFunctionRing G)ˣ) (a : LieBurnsideRing G),
        ∀ c, g c ≡ ε.1 c * LieBurnsideRing.ghost G a c * f c
          [ZMOD LieBurnsideRing.weylExponent G] := by
  refine (ConductorUnitGroup.mk_eq_mk_iff (A := LieBurnsideRing G)
    (isTorsion_units_lieWeylIdeal G)).trans (exists_congr fun ε => exists_congr fun a => ?_)
  refine Iff.trans ?_ (mk_lieWeylIdeal_eq_iff (g := ε.1 * LieBurnsideRing.ghost G a * f))
  rw [map_mul, map_mul]
  rfl

/-! ### The Picard group of the Burnside ring -/

variable (G) in
/-- **The group `Pic(G)` and the Picard group of `A(G)`** (T. tom Dieck, *Transformation Groups*,
p. 175): `Pic(G)` is isomorphic to the group of the classes of invertible `A(G)`-modules which
become free over `C(G)` and over `A(G)/o(G)C(G)`. -/
def liePicardKernelEquiv : LiePicardGroup G ≃*
    ((CommRing.Pic.mapAlgebra (LieBurnsideRing G) (ClassFunctionRing G)).ker ⊓
      (CommRing.Pic.mapAlgebra (LieBurnsideRing G)
        (conductorBase (LieBurnsideRing G) (lieWeylIdeal G))).ker :
          Subgroup (CommRing.Pic (LieBurnsideRing G))) :=
  have : FaithfulSMul (LieBurnsideRing G) (ClassFunctionRing G) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (LieBurnsideRing.ghost_injective G)
  conductorKernelEquiv (A := LieBurnsideRing G) (I := lieWeylIdeal G)
    fun _ => exists_ghost_eq_of_mem_lieWeylIdeal

end HomotopyRep

end TopComb
