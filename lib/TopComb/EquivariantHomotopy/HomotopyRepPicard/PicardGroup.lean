module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TopComb.BurnsideRing.Congruences
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeDegrees

/-!
# The group which classifies degree functions modulo the Burnside ring

For a finite group `G` let `C(G)` be the ring of integer functions on the conjugacy classes of
subgroups, `A(G) ⊆ C(G)` the Burnside ring and `o(G)` the least common multiple of the numbers
`|WH|`. Since `o(G) C(G) ⊆ A(G)`, there are the rings `C(G)/o(G)C(G) ⊇ A(G)/o(G)C(G)` and the group
`Pic(G) = C̄* / C* Ā*` (T. tom Dieck, *Transformation Groups*, II(10.24), p. 175).

* `TopComb.HomotopyRep.weylLcm_mul_mem_range`: `o(G) C(G) ⊆ A(G)`;
* `TopComb.HomotopyRep.DegreeRing`, `TopComb.HomotopyRep.burnsideSubring`: the two rings;
* `TopComb.HomotopyRep.PicardGroup`: the group (10.24);
* `TopComb.HomotopyRep.picardClass`: the class of a function with values prime to `o(G)`;
* `TopComb.HomotopyRep.picardClass_eq_iff`: equality of classes in terms of functions.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.HomotopyRep

variable (G : Type*) [Group G] [Finite G]

/-- The least common multiple of the numbers `|WH|` is a multiple of the order of the Weyl group of
every orbit type. -/
theorem weylCard_dvd_weylLcm {G : Type*} [Group G] [Finite G] (o : OrbitType G) :
    o.weylCard ∣ weylLcm G := by
  induction o using OrbitType.ind with | h H => ?_
  rw [OrbitType.weylCard_mk]
  exact card_dvd_weylLcm H

/-- **The multiples of `o(G)` lie in the Burnside ring** (used on p. 175 with reference to
IV(6.15)). -/
theorem weylLcm_mul_mem_range {G : Type*} [Group G] [Finite G] (f : OrbitType G → ℤ) :
    (weylLcm G : OrbitType G → ℤ) * f ∈ (BurnsideRing.ghostHom (G := G)).range := by
  let _ : Fintype (OrbitType G) := Fintype.ofFinite _
  have h1 : (weylLcm G : OrbitType G → ℤ) * f = (weylLcm G : ℤ) • f := by
    funext o
    simp
  rw [h1, ← BurnsideRing.ghostBasis.sum_repr f, Finset.smul_sum]
  refine sum_mem fun o _ => ?_
  obtain ⟨k, hk⟩ := weylCard_dvd_weylLcm o
  rw [hk, Nat.cast_mul, mul_comm, mul_smul, smul_comm (o.weylCard : ℤ),
    BurnsideRing.ghostBasis_apply, BurnsideRing.weylCard_smul_ghostBasisFun]
  exact zsmul_mem (zsmul_mem (RingHom.mem_range_self _ _) _) _

/-- The ideal `o(G) C(G)`. -/
def weylIdeal : Ideal (OrbitType G → ℤ) := Ideal.span {(weylLcm G : OrbitType G → ℤ)}

/-- The ring `C̄(G) = C(G)/o(G)C(G)`. -/
def DegreeRing : Type _ := (OrbitType G → ℤ) ⧸ weylIdeal G

instance : CommRing (DegreeRing G) := inferInstanceAs (CommRing ((OrbitType G → ℤ) ⧸ weylIdeal G))

/-- The projection `C(G) → C̄(G)`. -/
def DegreeRing.mk : (OrbitType G → ℤ) →+* DegreeRing G := Ideal.Quotient.mk (weylIdeal G)

/-- The ring `Ā(G) = A(G)/o(G)C(G)`, as a subring of `C̄(G)`. -/
def burnsideSubring : Subring (DegreeRing G) :=
  (BurnsideRing.ghostHom (G := G)).range.map (DegreeRing.mk G)

/-- The units of `C̄(G)` which come from units of `C(G)`: the functions with values `±1`. -/
def signUnits : Subgroup (DegreeRing G)ˣ :=
  (Units.map (DegreeRing.mk G).toMonoidHom).range

/-- The units of `Ā(G)` in the units of `C̄(G)`. -/
def burnsideUnits : Subgroup (DegreeRing G)ˣ :=
  (Units.map (burnsideSubring G).subtype.toMonoidHom).range

/-- **The group II(10.24)**: `Pic(G) = C̄* / C* Ā*`. -/
def PicardGroup : Type _ := (DegreeRing G)ˣ ⧸ (signUnits G ⊔ burnsideUnits G)

instance : CommGroup (PicardGroup G) :=
  inferInstanceAs (CommGroup ((DegreeRing G)ˣ ⧸ (signUnits G ⊔ burnsideUnits G)))

variable {G}

theorem mem_weylIdeal_iff {f : OrbitType G → ℤ} :
    f ∈ weylIdeal G ↔ ∀ o, (weylLcm G : ℤ) ∣ f o := by
  rw [weylIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩ o
    exact ⟨k o, by simp⟩
  · intro h
    choose k hk using h
    exact ⟨k, funext fun o => by simp [hk o]⟩

theorem DegreeRing.mk_surjective : Function.Surjective (DegreeRing.mk G) :=
  Ideal.Quotient.mk_surjective

/-- Two functions have the same image in `C̄(G)` if and only if their values are congruent modulo
`o(G)`. -/
theorem mk_eq_mk_iff {f g : OrbitType G → ℤ} :
    DegreeRing.mk G f = DegreeRing.mk G g ↔
      ∀ o, f o ≡ g o [ZMOD weylLcm G] := by
  refine Ideal.Quotient.eq.trans (mem_weylIdeal_iff.trans ?_)
  exact forall_congr' fun o => by rw [Int.modEq_comm, Int.modEq_iff_dvd]; rfl

/-- The inclusion `Ā(G) ⊆ C̄(G)`: a function lies in the Burnside ring if and only if its class lies
in the image. -/
theorem mk_mem_burnsideSubring_iff {f : OrbitType G → ℤ} :
    DegreeRing.mk G f ∈ burnsideSubring G ↔
      f ∈ (BurnsideRing.ghostHom (G := G)).range := by
  constructor
  · rintro ⟨g, hg, h⟩
    have h1 := Ideal.Quotient.eq.mp h
    rw [weylIdeal, Ideal.mem_span_singleton] at h1
    obtain ⟨k, hk⟩ := h1
    have h2 : f = g - weylLcm G * k := by rw [← hk]; ring
    rw [h2]
    exact sub_mem hg (weylLcm_mul_mem_range k)
  · exact fun h => ⟨f, h, rfl⟩

/-- The ring `Ā(G)` is the quotient of the Burnside ring by the ideal of the elements whose marks
are divisible by `o(G)`. -/
theorem nonempty_burnsideQuotientEquiv :
    Nonempty (BurnsideRing G ⧸ (weylIdeal G).comap (BurnsideRing.ghostHom (G := G)) ≃+*
      burnsideSubring G) := by
  let φ : BurnsideRing G →+* DegreeRing G := (DegreeRing.mk G).comp BurnsideRing.ghostHom
  have h1 : (weylIdeal G).comap (BurnsideRing.ghostHom (G := G)) = RingHom.ker φ := by
    ext x
    exact (Ideal.Quotient.eq_zero_iff_mem (I := weylIdeal G)).symm
  have h2 : burnsideSubring G = φ.range := RingHom.map_range _ _
  rw [h1, h2]
  exact ⟨RingHom.quotientKerEquivRange φ⟩

/-- A function with values prime to `o(G)` is a unit of `C̄(G)`. -/
theorem isUnit_mk {f : OrbitType G → ℤ} (h : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) :
    IsUnit (DegreeRing.mk G f) := by
  choose u v h using h
  refine IsUnit.of_mul_eq_one (DegreeRing.mk G u) ?_
  rw [← map_mul, ← map_one (DegreeRing.mk G), mk_eq_mk_iff]
  intro o
  refine Int.modEq_iff_dvd.mpr ⟨v o, ?_⟩
  change 1 - f o * u o = _
  linear_combination -h o

/-- **The class in `Pic(G)`** of a function with values prime to `o(G)`. -/
def picardClass (f : OrbitType G → ℤ) (h : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) : PicardGroup G :=
  QuotientGroup.mk' _ (isUnit_mk h).unit

/-- Every element of `Pic(G)` is the class of a function. -/
theorem picardClass_surjective (x : PicardGroup G) : ∃ f h, picardClass f h = x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨f, hf⟩ := DegreeRing.mk_surjective (u : DegreeRing G)
  obtain ⟨g, hg⟩ := DegreeRing.mk_surjective ((u⁻¹ : (DegreeRing G)ˣ) : DegreeRing G)
  have h1 : DegreeRing.mk G (f * g) = DegreeRing.mk G 1 := by
    rw [map_mul, hf, hg, map_one, Units.mul_inv]
  have h (o : OrbitType G) : IsCoprime (f o) (weylLcm G : ℤ) := by
    obtain ⟨k, hk⟩ := (mk_eq_mk_iff.mp h1 o).dvd
    refine ⟨g o, k, ?_⟩
    have h2 : 1 - f o * g o = weylLcm G * k := hk
    linear_combination -h2
  exact ⟨f, h, congrArg _ (Units.ext hf)⟩

theorem picardClass_mul {f g : OrbitType G → ℤ} (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ))
    (hg : ∀ o, IsCoprime (g o) (weylLcm G : ℤ)) :
    picardClass (f * g) (fun o => (hf o).mul_left (hg o)) = picardClass f hf * picardClass g hg :=
  (congrArg (QuotientGroup.mk' (signUnits G ⊔ burnsideUnits G)) (Units.ext (map_mul _ f g))).trans
    (map_mul (QuotientGroup.mk' (signUnits G ⊔ burnsideUnits G)) _ _)

/-- An element of the Burnside ring with marks prime to `o(G)` gives a unit of `Ā(G)`. -/
theorem unit_mem_burnsideUnits {f : OrbitType G → ℤ} (h : ∀ o, IsCoprime (f o) (weylLcm G : ℤ))
    (hf : f ∈ (BurnsideRing.ghostHom (G := G)).range) : (isUnit_mk h).unit ∈ burnsideUnits G := by
  have h1 : DegreeRing.mk G (f * f ^ ((weylLcm G).totient - 1)) = 1 := by
    rw [← map_one (DegreeRing.mk G), mk_eq_mk_iff]
    intro o
    change f o * f o ^ _ ≡ 1 [ZMOD _]
    rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.mpr (Nat.pos_of_ne_zero
      (weylLcm_ne_zero G))), ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]
    exact congrArg Units.val (ZMod.pow_totient (ZMod.unitOfIsCoprime _ (h o)))
  let a : burnsideSubring G := ⟨_, mk_mem_burnsideSubring_iff.mpr hf⟩
  let b : burnsideSubring G := ⟨_, mk_mem_burnsideSubring_iff.mpr
    (pow_mem hf ((weylLcm G).totient - 1))⟩
  have hab : a * b = 1 := Subtype.ext ((map_mul _ _ _).symm.trans h1)
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, Units.ext rfl⟩

/-- **Equality in `Pic(G)`**: the functions `f` and `g` have the same class if and only if there are
an element `a` of the Burnside ring and signs `ε` with `g ≡ ε a f` modulo `o(G)`. -/
theorem picardClass_eq_iff {f g : OrbitType G → ℤ} (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ))
    (hg : ∀ o, IsCoprime (g o) (weylLcm G : ℤ)) :
    picardClass f hf = picardClass g hg ↔ ∃ (ε : (OrbitType G → ℤ)ˣ) (a : BurnsideRing G),
      ∀ o, g o ≡ ε.1 o * BurnsideRing.ghostHom a o * f o [ZMOD weylLcm G] := by
  constructor
  · intro h
    obtain ⟨_, ⟨ε, rfl⟩, _, ⟨u, rfl⟩, hu⟩ := Subgroup.mem_sup.mp (QuotientGroup.eq.mp h)
    obtain ⟨x, ⟨a, rfl⟩, ha⟩ := u.1.2
    refine ⟨ε, a, mk_eq_mk_iff.mp ?_⟩
    have h1 := congrArg (Units.val ∘ ((isUnit_mk hf).unit * ·)) hu
    simp only [Function.comp_apply, mul_inv_cancel_left] at h1
    refine h1.symm.trans ?_
    change DegreeRing.mk G f * (DegreeRing.mk G ε.1 * (u.1 : DegreeRing G)) =
      DegreeRing.mk G (ε.1 * BurnsideRing.ghostHom a * f)
    rw [← ha, map_mul, map_mul, mul_comm]
  · rintro ⟨ε, a, h⟩
    have ha (o : OrbitType G) : IsCoprime (BurnsideRing.ghostHom a o) (weylLcm G : ℤ) := by
      obtain ⟨k, hk⟩ := (h o).dvd
      obtain ⟨x, y, hxy⟩ := hg o
      refine ⟨x * ε.1 o * f o, y - x * k, ?_⟩
      linear_combination hxy + x * hk
    refine QuotientGroup.eq.mpr (Subgroup.mem_sup.mpr ⟨_, ⟨ε, rfl⟩, _,
      unit_mem_burnsideUnits ha ⟨a, rfl⟩, ?_⟩)
    rw [eq_inv_mul_iff_mul_eq]
    refine Units.ext ?_
    refine Eq.trans ?_ (mk_eq_mk_iff.mpr h).symm
    change DegreeRing.mk G f * (DegreeRing.mk G ε.1 * DegreeRing.mk G _) = _
    rw [← map_mul, ← map_mul]
    refine congrArg _ (funext fun o => ?_)
    change f o * (ε.1 o * _) = ε.1 o * _ * f o
    ring

end TopComb.HomotopyRep
