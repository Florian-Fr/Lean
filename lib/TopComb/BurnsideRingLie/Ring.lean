module

public import TopComb.BurnsideRingLie.Classes
public import TopComb.GCW.Weyl
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# The Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.2, pp. 240–241. Let `G` be a
compact Lie group. The book defines `A(G)` as the set of equivalence classes of finite
`G`-complexes, where `X ∼ Y` if and only if `χ(X^H) = χ(Y^H)` for all closed subgroups `H`; sums and
products are given by disjoint unions and cartesian products. The class of `X` is determined by the
function `(H) ↦ χ(X^H)`, which is a locally constant function on the space `ψ(G)` of conjugacy
classes. Here `A(G)` is defined as the ring of these functions.

* `CompactGENR.marks X`: the function `(H) ↦ χ(X^H)` in `C'(G) = C(ψ(G), ℤ)` of a compact `G`-ENR;
* `burnsideSubring G`: the subring `A(G)` of `C'(G)`, and `LieBurnsideRing G`: the ring `A(G)`;
* `LieBurnsideRing.of Y`: the class `[Y] ∈ A(G)` of a finite `G`-complex, with
  `LieBurnsideRing.of_eq_of_iff`, `LieBurnsideRing.of_surjective`;
* `LieBurnsideRing.mark H`: the ring homomorphism `φ_H : A(G) → ℤ`, `[X] ↦ χ(X^H)` ((2.1));
* `eq_zero_of_forall_sum_eq_zero`: a locally constant function `f` on `ψ(G)` is zero if
  `f(H) = f(K)` whenever `H ⊴ K` and `K/H` is a torus, and `∑_{w ∈ NH/H} f(⟨w⟩H) = 0` whenever
  `NH/H` is finite.

That the product of two classes `[G/H]`, `[G/K]` is the class of a finite `G`-complex is deduced
from the last statement: there is a finite `G`-complex `Y` such that `Y^L/NL` and
`(G/H × G/K)^L/NL` have the same Euler characteristics for all `L`, and `f(L) = χ(Y^L) -
χ((G/H × G/K)^L)` satisfies its assumptions, by the lemma of Burnside.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Filter Manifold

open scoped ContDiff

universe u

namespace TopComb

open Cech

/-! ### Functions determined by the orbit sums -/

/-- **Locally constant functions on `ψ(G)` with vanishing orbit sums**: let `f : ψ(G) → ℤ` be
locally constant with `f(H) = f(K)` whenever `H ⊴ K` and `K/H` is a torus. If
`∑_{w ∈ NH/H} f(⟨w⟩H) = 0` for all `H` with finite `NH/H`, then `f = 0`. -/
theorem eq_zero_of_forall_sum_eq_zero {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (f : LocallyConstant (SubgroupClassSpace G) ℤ)
    (hf : ∀ H K : SubgroupSpace G, IsTorusExtension H.toSubgroup K.toSubgroup →
      f (.mk H) = f (.mk K))
    (hsum : ∀ H : SubgroupSpace G, Finite (NormalizerQuotient H.toSubgroup) →
      ∑ᶠ w : NormalizerQuotient H.toSubgroup, f (.mk (H.weylSpan w)) = 0) : f = 0 := by
  by_contra hne
  have hS : IsClosed {c | f c ≠ 0} := (f.isLocallyConstant.isClopen_fiber 0).compl.1
  have hSne : {c | f c ≠ 0}.Nonempty := by
    by_contra! h
    exact hne (LocallyConstant.ext fun c => by_contra fun hc =>
      (h ▸ (show c ∈ {c | f c ≠ 0} from hc) : c ∈ (∅ : Set (SubgroupClassSpace G))))
  obtain ⟨c, hc, hmax⟩ := SubgroupClassSpace.exists_maximal hG hS hSne
  induction c using SubgroupClassSpace.ind with | h H => ?_
  rcases finite_or_infinite (NormalizerQuotient H.toSubgroup) with hfin | hinf
  · refine hc ?_
    rw [← hsum H hfin, finsum_eq_single _ 1 fun w hw => ?_, H.weylSpan_one]
    by_contra h
    exact H.mk_lt_mk_weylSpan hw
      (hmax _ h (SubgroupClassSpace.mk_le_mk (H.le_weylSpan w)) ▸ le_rfl)
  · obtain ⟨P, hP, hPne⟩ := exists_isTorusExtension hG H hinf
    have h : f (.mk P) ≠ 0 := hf H P hP ▸ hc
    refine hPne (SubgroupClassSpace.eq_of_le_of_mk_le (H := H) (K := P) hP.1 ?_).symm
    exact (hmax _ h (SubgroupClassSpace.mk_le_mk hP.1)) ▸ le_rfl

/-! ### The orbit sums of finite fixed point sets -/

section OrbitSum

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X]

/-- `X^{⟨w⟩H}` is the fixed point set of `w` on `X^H`, for finite `NH/H`. -/
def fixedWeylSpanEquiv (H : SubgroupSpace G) [Finite (NormalizerQuotient H.toSubgroup)]
    (w : NormalizerQuotient H.toSubgroup) :
    fixedSubMulAction (H.weylSpan w).toSubgroup X ≃ fixedBy (fixedPoints H.toSubgroup X) w where
  toFun x := ⟨⟨x, fun h => x.2 h (H.le_weylSpan w h.2)⟩, by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    refine Subtype.ext (x.2 (n : G) ?_)
    rw [H.toSubgroup_weylSpan]
    exact ⟨n, Subgroup.mem_zpowers _, rfl⟩⟩
  invFun x := ⟨x.1.1, fun g hg => by
    rw [H.toSubgroup_weylSpan] at hg
    obtain ⟨n, hn, rfl⟩ := hg
    have hn' : (n : NormalizerQuotient H.toSubgroup) ∈ stabilizer _ x.1 :=
      (Subgroup.zpowers_le.2 (mem_stabilizer_iff.2 x.2)) hn
    exact congrArg Subtype.val (mem_stabilizer_iff.1 hn')⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The lemma of Burnside for `X^H`**: if `NH/H` and `X^H` are finite, then
`∑_{w ∈ NH/H} χ(X^{⟨w⟩H}) = |NH/H| χ(X^H/NH)`. -/
theorem finsum_fixedEulerChar_weylSpan (H : SubgroupSpace G)
    [Finite (NormalizerQuotient H.toSubgroup)] [Finite (fixedSubMulAction H.toSubgroup X)]
    (h2 : T2Space (FixedOrbitSpace H.toSubgroup X)) :
    ∑ᶠ w : NormalizerQuotient H.toSubgroup, fixedEulerChar (H.weylSpan w).toSubgroup X =
      Nat.card (NormalizerQuotient H.toSubgroup) * fixedOrbitEulerChar H.toSubgroup X := by
  classical
  let e : fixedSubMulAction H.toSubgroup X ≃ fixedPoints H.toSubgroup X :=
    { toFun := fun x => ⟨x, fun h => x.2 h h.2⟩
      invFun := fun x => ⟨x, fun h hh => x.2 ⟨h, hh⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite (fixedPoints H.toSubgroup X) := Finite.of_equiv _ e
  have := Fintype.ofFinite (NormalizerQuotient H.toSubgroup)
  have := Fintype.ofFinite (fixedPoints H.toSubgroup X)
  have := Fintype.ofFinite (orbitRel.Quotient (NormalizerQuotient H.toSubgroup)
    (fixedPoints H.toSubgroup X))
  have h₁ : ∀ w, fixedEulerChar (H.weylSpan w).toSubgroup X =
      Fintype.card (fixedBy (fixedPoints H.toSubgroup X) w) := fun w => by
    have : Finite (fixedSubMulAction (H.weylSpan w).toSubgroup X) :=
      Finite.of_equiv _ (fixedWeylSpanEquiv H w).symm
    rw [fixedEulerChar_eq_card, Nat.card_congr (fixedWeylSpanEquiv H w), Nat.card_eq_fintype_card]
  have h₂ : fixedOrbitEulerChar H.toSubgroup X = Fintype.card (orbitRel.Quotient
      (NormalizerQuotient H.toSubgroup) (fixedPoints H.toSubgroup X)) := by
    have : Finite (FixedOrbitSpace H.toSubgroup X) := Quotient.finite _
    refine ((eulerChar_of_finite (FixedOrbitSpace H.toSubgroup X)).2).trans ?_
    rw [← Nat.card_eq_fintype_card]
    refine congrArg _ (Nat.card_congr (Quotient.congr e fun x y => ?_))
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨(n : NormalizerQuotient H.toSubgroup),
        Subtype.ext (congrArg (fun z : fixedSubMulAction H.toSubgroup X => (z : X)) hn)⟩
    · rintro ⟨w, hw⟩
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
      exact ⟨n, Subtype.ext
        (congrArg (fun z : fixedPoints H.toSubgroup X => (z : X)) hw)⟩
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun w _ => h₁ w, h₂, Nat.card_eq_fintype_card,
    mul_comm]
  exact_mod_cast MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (NormalizerQuotient H.toSubgroup) (fixedPoints H.toSubgroup X)

omit [IsTopologicalGroup G] in
/-- For `(H) ∈ φ(G)` and a closed subgroup `K` of a compact Lie group the set `(G/K)^H` is
finite. -/
theorem finite_fixedSubMulAction_quotient [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : SubgroupSpace G)
    (hH : Finite (NormalizerQuotient H.toSubgroup)) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    Finite (fixedSubMulAction H.toSubgroup (G ⧸ K)) := by
  obtain ⟨_, d, cs, h⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := h
  exact finite_fixedPointsNormalizer hH
    (finite_orbitRel_fixedPointsNormalizer_of_lieGroup (𝓡 d) H.isClosed hK)

end OrbitSum

/-! ### The functions `(H) ↦ χ(X^H)` -/

section Marks

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The function `(H) ↦ χ(X^H)`** of a compact `G`-ENR `X`, an element of the ring `C'(G)` of
locally constant functions `ψ(G) → ℤ`. -/
def CompactGENR.marks (X : CompactGENR G) : LocallyConstant (SubgroupClassSpace G) ℤ :=
  have := X.isGENR.continuousSMul
  ⟨classEulerChar X, X.isGENR.isLocallyConstant_fixedEulerChar hG.out⟩

/-- The value of the function `X.marks` at `(H)` is `χ(X^H)`. -/
@[simp]
theorem CompactGENR.marks_mk (X : CompactGENR G) (H : SubgroupSpace G) :
    X.marks (.mk H) = fixedEulerChar H.toSubgroup X := rfl

/-- `χ(X^H) = χ(X^K)` for a compact `G`-ENR `X` if `H ⊴ K` and `K/H` is a torus. -/
theorem CompactGENR.marks_eq_of_torus (X : CompactGENR G) {H K : SubgroupSpace G}
    (h : IsTorusExtension H.toSubgroup K.toSubgroup) : X.marks (.mk H) = X.marks (.mk K) :=
  X.isGENR.fixedEulerChar_eq_of_torus hG.out K.isClosed h

variable [T2Space G]

omit [IsTopologicalGroup G] [T2Space G] in
/-- Every compact Lie group satisfies the finiteness condition for the orbits `G/H`. -/
theorem finiteFixedOrbits_of_fact : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG.out

attribute [local instance] finiteFixedOrbits_of_fact

/-- **The homomorphism `U'(G) → C'(G)`** with `u'(Y) ↦ ((H) ↦ χ(Y^H))` for finite `G`-complexes `Y`;
see `EulerClassGroup.marksHom_ofComplex`. -/
def EulerClassGroup.marksHom : EulerClassGroup G →+ LocallyConstant (SubgroupClassSpace G) ℤ where
  toFun x := (CompactGENR.ofFiniteGComplex hG.out (exists_finiteGComplex x).choose).marks
  map_zero' := by
    ext c
    induction c using SubgroupClassSpace.ind with | h H => ?_
    refine (fixedHom_ofComplex H.isClosed _).symm.trans ?_
    rw [(exists_finiteGComplex 0).choose_spec, map_zero]
    rfl
  map_add' x y := by
    ext c
    induction c using SubgroupClassSpace.ind with | h H => ?_
    refine (fixedHom_ofComplex H.isClosed _).symm.trans ?_
    rw [(exists_finiteGComplex (x + y)).choose_spec, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans ?_ (fixedHom_ofComplex H.isClosed _)
      rw [(exists_finiteGComplex x).choose_spec]
    · refine Eq.trans ?_ (fixedHom_ofComplex H.isClosed _)
      rw [(exists_finiteGComplex y).choose_spec]

namespace EulerClassGroup

/-- The value of `marksHom x` at `(H)`. -/
theorem marksHom_mk (x : EulerClassGroup G) (H : SubgroupSpace G) :
    marksHom x (.mk H) = fixedHom H.isClosed x := by
  refine (fixedHom_ofComplex H.isClosed _).symm.trans ?_
  rw [(exists_finiteGComplex x).choose_spec]

/-- The value of `marksHom` on the class of a finite `G`-complex `Y` is `(H) ↦ χ(Y^H)`. -/
theorem marksHom_ofComplex (Y : FiniteGComplex G) :
    marksHom (ofComplex Y) = (CompactGENR.ofFiniteGComplex hG.out Y).marks := by
  ext c
  induction c using SubgroupClassSpace.ind with | h H => ?_
  exact (marksHom_mk _ H).trans (fixedHom_ofComplex H.isClosed Y)

/-- The value of `marksHom` on the class of `G/K` is `(H) ↦ χ((G/K)^H)`. -/
theorem marksHom_orbit {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    marksHom (of (CompactGENR.orbit hG.out K hK)) = (CompactGENR.orbit hG.out K hK).marks := by
  ext c
  induction c using SubgroupClassSpace.ind with | h H => ?_
  exact (marksHom_mk _ H).trans (fixedHom_orbit H.isClosed hK)

/-- `marksHom x` has the same value at `H` and `K` if `H ⊴ K` and `K/H` is a torus. -/
theorem marksHom_eq_of_torus (x : EulerClassGroup G) {H K : SubgroupSpace G}
    (h : IsTorusExtension H.toSubgroup K.toSubgroup) :
    marksHom x (.mk H) = marksHom x (.mk K) := by
  obtain ⟨Y, rfl⟩ := exists_finiteGComplex x
  rw [marksHom_ofComplex]
  exact CompactGENR.marks_eq_of_torus _ h

omit [IsTopologicalGroup G] [T2Space G] in
/-- **Induction over the classes `u'(G/K)`**, which generate `U'(G)`. -/
theorem orbit_induction {p : EulerClassGroup G → Prop}
    (orbit : ∀ (K : Subgroup G) (hK : IsClosed (K : Set G)),
      p (of (CompactGENR.orbit hG.out K hK)))
    (add : ∀ x y, p x → p y → p (x + y)) (zsmul : ∀ (n : ℤ) x, p x → p (n • x)) (zero : p 0)
    (x : EulerClassGroup G) : p x := by
  have hx : x ∈ Submodule.span ℤ
      (range (orbitClass : ClosedOrbitType G → EulerClassGroup G)) :=
    span_orbitClass G ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨o, rfl⟩ := hx; exact orbit _ _
  | zero => exact zero
  | add x y _ _ h₁ h₂ => exact add x y h₁ h₂
  | smul n x _ h => exact zsmul n x h

/-- For finite `NH/H` one has `∑_{w ∈ NH/H} χ(Y^{⟨w⟩H}) = |NH/H| χ(Y^H/NH)` for all finite
`G`-complexes `Y`. -/
theorem finsum_marksHom_weylSpan (x : EulerClassGroup G) (H : SubgroupSpace G)
    [hH : Finite (NormalizerQuotient H.toSubgroup)] :
    ∑ᶠ w : NormalizerQuotient H.toSubgroup, marksHom x (.mk (H.weylSpan w)) =
      Nat.card (NormalizerQuotient H.toSubgroup) * eulerHom H.isClosed x := by
  have := Fintype.ofFinite (NormalizerQuotient H.toSubgroup)
  induction x using orbit_induction with
  | orbit K hK =>
    have : IsClosed (K : Set G) := hK
    have := finite_fixedSubMulAction_quotient hG.out H hH hK
    have h2 : T2Space (FixedOrbitSpace H.toSubgroup (G ⧸ K)) :=
      (finite_t2Space_fixedOrbitSpace_quotient hG.out hK H.isClosed).2
    simp only [marksHom_orbit]
    exact finsum_fixedEulerChar_weylSpan (X := G ⧸ K) H h2
  | add x y hx hy =>
    rw [finsum_eq_sum_of_fintype] at hx hy ⊢
    simp only [map_add, LocallyConstant.coe_add, Pi.add_apply, Finset.sum_add_distrib, hx, hy,
      mul_add]
  | zsmul n x hx =>
    rw [finsum_eq_sum_of_fintype] at hx ⊢
    simp only [map_zsmul, LocallyConstant.coe_smul, Pi.smul_apply, ← Finset.smul_sum, hx]
    simp only [smul_eq_mul, mul_left_comm]
  | zero => simp

/-- **Compact `G`-ENRs with finite fixed point sets**: if `X^H` is finite whenever `NH/H` is, then
`χ(X^H) = χ(Y^H)` for all `H` and every finite `G`-complex `Y` with `u'(Y) = u'(X)`. -/
theorem marksHom_of_eq_marks (X : CompactGENR G)
    (hX : ∀ H : SubgroupSpace G, Finite (NormalizerQuotient H.toSubgroup) →
      Finite (fixedSubMulAction H.toSubgroup X)) : marksHom (of X) = X.marks := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_sum_eq_zero hG.out _ (fun H K h => ?_) fun H hH => ?_
  · simp only [LocallyConstant.coe_sub, Pi.sub_apply, marksHom_eq_of_torus _ h,
      X.marks_eq_of_torus h]
  · have := hX H hH
    have := X.isGENR.isENR.metrizableSpace
    have := (X.isGENR.isENR_fixedOrbitSpace hG.out (K := H.toSubgroup) H.isClosed).1.metrizableSpace
    have h2 : T2Space (FixedOrbitSpace H.toSubgroup X) := inferInstance
    simp only [LocallyConstant.coe_sub, Pi.sub_apply]
    rw [finsum_sub_distrib (toFinite _) (toFinite _), finsum_marksHom_weylSpan]
    exact sub_eq_zero.2 (finsum_fixedEulerChar_weylSpan (X := X) H h2).symm

end EulerClassGroup

end Marks

/-! ### The ring `A(G)` -/

section Ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

attribute [local instance] finiteFixedOrbits_of_fact

omit [T2Space G] in
/-- `χ((X × Y)^H) = χ(X^H) χ(Y^H)`, as an equation in `C'(G)`. -/
theorem CompactGENR.marks_prod (X Y : CompactGENR G) :
    (X.prod hG.out Y).marks = X.marks * Y.marks := by
  ext c
  induction c using SubgroupClassSpace.ind with | h H => ?_
  exact fixedEulerChar_prod X.isGENR Y.isGENR H.toSubgroup

namespace EulerClassGroup

/-- The image of `marksHom` is closed under multiplication. -/
theorem mul_mem_range_marksHom (x y : EulerClassGroup G) :
    marksHom x * marksHom y ∈ (marksHom (G := G)).range := by
  induction x using orbit_induction with
  | orbit K hK =>
    induction y using orbit_induction with
    | orbit L hL =>
      refine ⟨of ((CompactGENR.orbit hG.out K hK).prod hG.out (CompactGENR.orbit hG.out L hL)), ?_⟩
      rw [marksHom_orbit, marksHom_orbit, ← CompactGENR.marks_prod]
      refine marksHom_of_eq_marks _ fun H hH => ?_
      have := finite_fixedSubMulAction_quotient hG.out H hH hK
      have := finite_fixedSubMulAction_quotient hG.out H hH hL
      exact Finite.of_injective (fun z : fixedSubMulAction H.toSubgroup ((G ⧸ K) × (G ⧸ L)) =>
        ((⟨z.1.1, fun h hh => congrArg Prod.fst (z.2 h hh)⟩ :
          fixedSubMulAction H.toSubgroup (G ⧸ K)),
          (⟨z.1.2, fun h hh => congrArg Prod.snd (z.2 h hh)⟩ :
            fixedSubMulAction H.toSubgroup (G ⧸ L)))) fun z z' h => Subtype.ext (Prod.ext
              (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h))
    | add y y' h h' => rw [map_add, mul_add]; exact add_mem h h'
    | zsmul n y h => rw [map_zsmul, mul_smul_comm]; exact zsmul_mem h n
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add x x' h h' => rw [map_add, add_mul]; exact add_mem h h'
  | zsmul n x h => rw [map_zsmul, smul_mul_assoc]; exact zsmul_mem h n
  | zero => rw [map_zero, zero_mul]; exact zero_mem _

end EulerClassGroup

variable (G) in
/-- **The Burnside ring `A(G)` as a subring of `C'(G)`**: the ring of the functions
`(H) ↦ χ(Y^H)`, where `Y` is a finite `G`-complex. -/
def burnsideSubring : Subring (LocallyConstant (SubgroupClassSpace G) ℤ) :=
  { (EulerClassGroup.marksHom (G := G)).range with
    mul_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact EulerClassGroup.mul_mem_range_marksHom x y
    one_mem' := by
      refine ⟨EulerClassGroup.of (CompactGENR.orbit hG.out ⊤ isClosed_univ), ?_⟩
      rw [EulerClassGroup.marksHom_orbit]
      ext c
      induction c using SubgroupClassSpace.ind with | h H => ?_
      have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
      have : Unique (fixedSubMulAction H.toSubgroup (G ⧸ (⊤ : Subgroup G))) :=
        { default := ⟨((1 : G) : G ⧸ (⊤ : Subgroup G)), fun _ _ => Subsingleton.elim _ _⟩
          uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
      have : IsClosed ((⊤ : Subgroup G) : Set G) := isClosed_univ
      refine (fixedEulerChar_eq_card (X := G ⧸ (⊤ : Subgroup G)) H.toSubgroup).trans ?_
      rw [Nat.card_unique]
      rfl }

variable (G) in
/-- **The Burnside ring `A(G)`** of a compact Lie group `G` (tom Dieck, *Transformation Groups*,
Section IV.2, p. 240). Its elements are the classes `[Y]` of finite `G`-complexes, see
`LieBurnsideRing.of`, and `[Y] = [Z]` if and only if `χ(Y^H) = χ(Z^H)` for all closed subgroups
`H`. -/
abbrev LieBurnsideRing : Type := burnsideSubring G

namespace LieBurnsideRing

/-- The class `[Y] ∈ A(G)` of a finite `G`-complex `Y`. -/
def of (Y : FiniteGComplex G) : LieBurnsideRing G :=
  ⟨(CompactGENR.ofFiniteGComplex hG.out Y).marks,
    EulerClassGroup.ofComplex Y, EulerClassGroup.marksHom_ofComplex Y⟩

/-- The function `(H) ↦ χ(Y^H)` belonging to the class `[Y]`. -/
theorem coe_of (Y : FiniteGComplex G) :
    (of Y : LocallyConstant (SubgroupClassSpace G) ℤ) =
      (CompactGENR.ofFiniteGComplex hG.out Y).marks := rfl

/-- **The homomorphism `φ_H : A(G) → ℤ`**, `[X] ↦ χ(X^H)` (tom Dieck, *Transformation Groups*,
IV.(2.1) (p. 240)). -/
def mark (H : SubgroupSpace G) : LieBurnsideRing G →+* ℤ :=
  (LocallyConstant.evalRingHom (SubgroupClassSpace.mk H)).comp (burnsideSubring G).subtype

/-- `φ_H(x)` is the value of the function `x` at `(H)`. -/
theorem mark_apply (H : SubgroupSpace G) (x : LieBurnsideRing G) : mark H x = x.1 (.mk H) := rfl

/-- `φ_H[Y] = χ(Y^H)`. -/
theorem mark_of (H : SubgroupSpace G) (Y : FiniteGComplex G) :
    mark H (of Y) = fixedEulerChar H.toSubgroup Y.space := rfl

/-- The numbers `φ_H(x)` detect the elements of `A(G)`. -/
@[ext]
theorem ext_mark {x y : LieBurnsideRing G} (h : ∀ H, mark H x = mark H y) : x = y :=
  Subtype.ext (LocallyConstant.ext fun c => by
    induction c using SubgroupClassSpace.ind with | h H => exact h H)

/-- **The equivalence relation of p. 240**: `[X] = [Y]` in `A(G)` if and only if
`χ(X^H) = χ(Y^H)` for all closed subgroups `H`. -/
theorem of_eq_of_iff {X Y : FiniteGComplex G} : of X = of Y ↔
    ∀ H : Subgroup G, IsClosed (H : Set G) →
      fixedEulerChar H X.space = fixedEulerChar H Y.space :=
  ⟨fun h H hH => congrArg (mark (.mk H hH)) h, fun h => ext_mark fun H => h _ H.isClosed⟩

/-- **Every element of `A(G)` is the class of a finite `G`-complex.** -/
theorem of_surjective : Function.Surjective (of : FiniteGComplex G → LieBurnsideRing G) := by
  rintro ⟨_, x, rfl⟩
  obtain ⟨Y, rfl⟩ := EulerClassGroup.exists_finiteGComplex x
  exact ⟨Y, Subtype.ext (EulerClassGroup.marksHom_ofComplex Y).symm⟩

/-- Conjugate subgroups define the same homomorphism `φ_H`. -/
theorem mark_smul (g : G) (H : SubgroupSpace G) : mark (g • H) = mark H := by
  ext x
  rw [mark_apply, mark_apply, SubgroupClassSpace.mk_smul]

end LieBurnsideRing

end Ring

end TopComb
