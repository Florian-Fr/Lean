module

public import TopComb.Algebra.ConductorSquare.PicardSequence
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.PicardGroup

/-!
# The Picard group of the Burnside ring

Let `G` be a finite group, `A(G)` the Burnside ring, `C(G) ⊇ A(G)` the ring of integer functions on
the conjugacy classes of subgroups, and `o(G)` the least common multiple of the numbers `|WH|`. Then
`o(G) C(G) ⊆ A(G)`, and there is the group `Pic(G) = C̄* / C* Ā*`
(`TopComb.HomotopyRep.PicardGroup`) for `C̄ = C(G)/o(G)C(G)` and `Ā = A(G)/o(G)C(G)`.

A function `f ∈ C(G)` with values prime to `o(G)` defines the `A(G)`-module
`M(f) = {x ∈ C(G) | x ≡ f a mod o(G) for some a ∈ A(G)}`.

* `TopComb.BurnsidePicard.degreeModule`, `TopComb.BurnsidePicard.mem_degreeModule`: the module
  `M(f)`;
* `TopComb.BurnsidePicard.invertible_degreeModule`: it is an invertible `A(G)`-module;
* `TopComb.BurnsidePicard.degreeModule_mul`: `M(f) M(g) = M(f g)` in `C(G)`;
* `TopComb.BurnsidePicard.burnsidePicEquiv`: the isomorphism of `Pic(G)` with the Picard group of
  the ring `A(G)`, `[f] ↦ [M(f)]`;
* `TopComb.BurnsidePicard.exists_linearEquiv_degreeModule`: every invertible `A(G)`-module is
  isomorphic to a module `M(f)`;
* `TopComb.BurnsidePicard.nonempty_linearEquiv_degreeModule_iff`: `M(f) ≅ M(g)` if and only if
  `g ≡ ε a f` modulo `o(G)` with signs `ε` and `a ∈ A(G)`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (10.24), p. 175.
-/

@[expose] public section

noncomputable section

namespace TopComb.BurnsidePicard

open HomotopyRep CommRing

universe u

variable {G : Type u} [Group G] [Finite G]

/-- The ring `C(G)` as an algebra over the Burnside ring. -/
scoped instance ghostAlgebra : Algebra (BurnsideRing G) (OrbitType G → ℤ) :=
  (BurnsideRing.ghostHom (G := G)).toAlgebra

/-- The structure map of the ghost ring as an `A(G)`-algebra is the mark homomorphism. -/
theorem algebraMap_eq (a : BurnsideRing G) :
    algebraMap (BurnsideRing G) (OrbitType G → ℤ) a = BurnsideRing.ghostHom a := rfl

/-- The Burnside ring acts on the ghost ring through the mark homomorphism. -/
theorem smul_eq (a : BurnsideRing G) (x : OrbitType G → ℤ) : a • x = BurnsideRing.ghostHom a * x :=
  rfl

instance faithfulSMul_ghost : FaithfulSMul (BurnsideRing G) (OrbitType G → ℤ) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 BurnsideRing.ghostHom_injective

/-! ### The rings -/

/-- The conductor ideal of the ghost ring is contained in the image of `A(G)`. -/
theorem exists_algebraMap_eq_of_mem {x : OrbitType G → ℤ} (hx : x ∈ weylIdeal G) :
    ∃ a : BurnsideRing G, algebraMap (BurnsideRing G) (OrbitType G → ℤ) a = x := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 hx
  exact weylLcm_mul_mem_range k

variable (G) in
/-- The ring `C̄(G)` is finite. -/
theorem finite_ghostQuotient : Finite ((OrbitType G → ℤ) ⧸ weylIdeal G) := by
  have : NeZero (weylLcm G) := ⟨weylLcm_ne_zero G⟩
  let φ : (OrbitType G → ℤ) →+* (OrbitType G → ZMod (weylLcm G)) :=
    RingHom.compLeft (Int.castRingHom _) _
  have h : ∀ x : OrbitType G → ℤ, x ∈ weylIdeal G ↔ φ x = 0 := fun x ↦ by
    rw [mem_weylIdeal_iff, funext_iff]
    exact forall_congr' fun o ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (x o) _).symm
  refine Finite.of_injective (Ideal.Quotient.lift (weylIdeal G) φ fun x hx ↦ (h x).1 hx) ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((h x).2 hx)

variable (G) in
/-- The Picard group of the ring `C(G)` is trivial. -/
theorem subsingleton_pic_ghost : Subsingleton (Pic (OrbitType G → ℤ)) :=
  subsingleton_pic_of_isPrincipalIdealRing _

variable (G) in
/-- The Picard group of the quotient of `A(G)` by the conductor ideal is trivial. -/
theorem subsingleton_pic_burnsideQuotient :
    Subsingleton (Pic (conductorBase (BurnsideRing G) (weylIdeal G))) :=
  have := finite_ghostQuotient G
  subsingleton_pic_conductorBase

/-- The denominator `C* Ā*` of `Pic(G)` in terms of the conductor square. -/
theorem units_eq : signUnits G ⊔ burnsideUnits G =
    conductorCoverUnits (weylIdeal G) ⊔ conductorBaseUnits (BurnsideRing G) (weylIdeal G) := by
  refine congrArg₂ (· ⊔ ·) rfl (Subgroup.ext fun u ↦ ?_)
  refine Iff.trans ?_ (mem_conductorBaseUnits (A := BurnsideRing G) (weylIdeal G)).symm
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := w.1.2
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (w⁻¹).1.2
    exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨⟨⟨u, _, ⟨a, rfl⟩, ha⟩, ⟨(u⁻¹ : (DegreeRing G)ˣ), _, ⟨b, rfl⟩, hb⟩,
      Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩, Units.ext rfl⟩

/-! ### The modules -/

/-- **The module `M(f)`** of a function `f ∈ C(G)`: the functions `x ∈ C(G)` with `x ≡ f a` modulo
`o(G)` for some element `a` of the Burnside ring. -/
def degreeModule (f : OrbitType G → ℤ) : Submodule (BurnsideRing G) (OrbitType G → ℤ) :=
  conductorModule (weylIdeal G) (DegreeRing.mk G f)

/-- An element of the ghost ring belongs to the module of `f` if and only if it is congruent to a
product of `f` with an element of `A(G)`. -/
theorem mem_degreeModule {f x : OrbitType G → ℤ} : x ∈ degreeModule f ↔
    ∃ a : BurnsideRing G, ∀ o, x o ≡ f o * BurnsideRing.ghostHom a o [ZMOD weylLcm G] :=
  exists_congr fun a ↦ (Eq.congr_right (map_mul (DegreeRing.mk G) f
    (BurnsideRing.ghostHom a)).symm).trans mk_eq_mk_iff

/-- The function `f` belongs to its module. -/
theorem self_mem_degreeModule (f : OrbitType G → ℤ) : f ∈ degreeModule f :=
  mem_degreeModule.2 ⟨1, fun o ↦ by rw [map_one, Pi.one_apply, mul_one]⟩

/-- The module of the constant function `1` is the Burnside ring. -/
theorem degreeModule_one : degreeModule (1 : OrbitType G → ℤ) = 1 :=
  (congrArg (conductorModule (weylIdeal G)) (map_one (DegreeRing.mk G))).trans
    (conductorModule_one fun _ ↦ exists_algebraMap_eq_of_mem)

section Coprime

variable {f g : OrbitType G → ℤ} (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ))
  (hg : ∀ o, IsCoprime (g o) (weylLcm G : ℤ))

include hf hg in
/-- **The product formula** `M(f) M(g) = M(f g)`. -/
theorem degreeModule_mul : degreeModule f * degreeModule g = degreeModule (f * g) :=
  (conductorModule_mul (A := BurnsideRing G) (I := weylIdeal G) (isUnit_mk hf).unit
    (isUnit_mk hg).unit).trans (congrArg (conductorModule (weylIdeal G))
      (map_mul (DegreeRing.mk G) f g).symm)

include hf in
/-- **The module `M(f)` is an invertible module over the Burnside ring** if the values of `f` are
prime to `o(G)`. -/
theorem invertible_degreeModule : Module.Invertible (BurnsideRing G) (degreeModule f) :=
  invertible_conductorModule (fun _ ↦ exists_algebraMap_eq_of_mem) (isUnit_mk hf).unit

end Coprime

/-! ### The Picard group -/

variable (G) in
/-- **The Picard group of the Burnside ring** (T. tom Dieck, *Transformation Groups*, p. 175): the
group `Pic(G) = C̄* / C* Ā*` is isomorphic to the group of the isomorphism classes of invertible
modules over the ring `A(G)`. The class of a function `f` corresponds to the module `M(f)`. -/
def burnsidePicEquiv : PicardGroup G ≃* Pic (BurnsideRing G) :=
  have := subsingleton_pic_ghost G
  have := subsingleton_pic_burnsideQuotient G
  (QuotientGroup.congr (signUnits G ⊔ burnsideUnits G)
      (conductorCoverUnits (weylIdeal G) ⊔ conductorBaseUnits (BurnsideRing G) (weylIdeal G))
      (.refl ((OrbitType G → ℤ) ⧸ weylIdeal G)ˣ) ((Subgroup.map_id _).trans units_eq)).trans
    (conductorPicEquiv (A := BurnsideRing G) (I := weylIdeal G) fun _ ↦
      exists_algebraMap_eq_of_mem)

variable {f g : OrbitType G → ℤ} (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ))
  (hg : ∀ o, IsCoprime (g o) (weylLcm G : ℤ))

/-- The isomorphism sends the class of `f` to the class of `M(f)`. -/
theorem burnsidePicEquiv_picardClass :
    letI := invertible_degreeModule hf
    burnsidePicEquiv G (picardClass f hf) = Pic.mk (BurnsideRing G) (degreeModule f) := rfl

/-- **Every invertible module over the Burnside ring** is isomorphic to a module `M(f)`. -/
theorem exists_linearEquiv_degreeModule (M : Type*) [AddCommGroup M] [Module (BurnsideRing G) M]
    [Module.Invertible (BurnsideRing G) M] :
    ∃ f : OrbitType G → ℤ, (∀ o, IsCoprime (f o) (weylLcm G : ℤ)) ∧
      Nonempty (M ≃ₗ[BurnsideRing G] degreeModule f) := by
  obtain ⟨p, hp⟩ := (burnsidePicEquiv G).surjective (Pic.mk (BurnsideRing G) M)
  obtain ⟨f, hf, rfl⟩ := picardClass_surjective p
  have := invertible_degreeModule hf
  exact ⟨f, hf, Pic.mk_eq_mk_iff.1 (hp.symm.trans (burnsidePicEquiv_picardClass hf))⟩

include hf hg in
/-- **The isomorphism classes of the modules `M(f)`**: `M(f)` and `M(g)` are isomorphic if and only
if `g ≡ ε a f` modulo `o(G)` with a unit `ε` of `C(G)` and an element `a` of `A(G)`. -/
theorem nonempty_linearEquiv_degreeModule_iff :
    Nonempty (degreeModule f ≃ₗ[BurnsideRing G] degreeModule g) ↔
      ∃ (ε : (OrbitType G → ℤ)ˣ) (a : BurnsideRing G),
        ∀ o, g o ≡ ε.1 o * BurnsideRing.ghostHom a o * f o [ZMOD weylLcm G] := by
  have := invertible_degreeModule hf
  have := invertible_degreeModule hg
  rw [← picardClass_eq_iff hf hg, ← (burnsidePicEquiv G).injective.eq_iff,
    burnsidePicEquiv_picardClass, burnsidePicEquiv_picardClass, Pic.mk_eq_mk_iff]

include hf in
/-- The module `M(f)` is free if and only if `f ≡ ε a` modulo `o(G)` with a unit `ε` of `C(G)` and
an element `a` of `A(G)`. -/
theorem free_degreeModule_iff : Module.Free (BurnsideRing G) (degreeModule f) ↔
    ∃ (ε : (OrbitType G → ℤ)ˣ) (a : BurnsideRing G),
      ∀ o, f o ≡ ε.1 o * BurnsideRing.ghostHom a o [ZMOD weylLcm G] := by
  have := invertible_degreeModule hf
  have h1 : ∀ o, IsCoprime ((1 : OrbitType G → ℤ) o) (weylLcm G : ℤ) := fun _ ↦ isCoprime_one_left
  have h2 : Nonempty (degreeModule (1 : OrbitType G → ℤ) ≃ₗ[BurnsideRing G] BurnsideRing G) :=
    ⟨(LinearEquiv.ofEq _ _ (degreeModule_one.trans Submodule.one_eq_range)).trans
      (LinearEquiv.ofInjective _ BurnsideRing.ghostHom_injective).symm⟩
  obtain ⟨e⟩ := h2
  rw [Module.Invertible.free_iff_linearEquiv]
  refine Iff.trans ⟨fun ⟨t⟩ ↦ ⟨e.trans t.symm⟩, fun ⟨t⟩ ↦ ⟨t.symm.trans e⟩⟩
    ((nonempty_linearEquiv_degreeModule_iff h1 hf).trans ?_)
  simp only [Pi.one_apply, mul_one]

end TopComb.BurnsidePicard
