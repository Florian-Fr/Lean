module

public import TopComb.BurnsideRingLie.CokernelExponent
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.SelfMaps

/-!
# Maps with degrees prime to a given number, for compact Lie groups

Let `G` be a compact Lie group and let `T` and `T'` be `G`-spaces with cell models with the same
dimension function; by `TopComb.HomotopyRep.Geometric.cellModel` homotopy representations have this
property. The degrees of `G`-maps are considered at the closed subgroups `H` with finite `WH`.

* `TopComb.HomotopyRep.CellModel.isCoprime_degreeFunction_iff` (T. tom Dieck, *Transformation
  Groups*, II (10.19)): the degrees are prime to `c` if this holds for the isotropy groups `H` with
  finite `WH`.
* `TopComb.HomotopyRep.CellModel.exists_isCoprime_degreeFunction` (II (10.20)): there is a `G`-map
  `T → T'` with degrees prime to `c`, for every `c ≠ 0`.
* `TopComb.HomotopyRep.CellModel.exists_inverse_modEq` (II (10.21)): for a `G`-map `f : T → T'` with
  degrees prime to `c` there is a `G`-map `h : T' → T` with `d(f^H) d(h^H) ≡ 1 mod c`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T T' : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace T'] [MulAction G T'] {d : Subgroup G → ℕ}

/-- The order of a finite group `WK`, for a closed subgroup `K`, divides the number `o(G)`. -/
theorem card_dvd_weylExponent [IsTopologicalGroup G] [T2Space G]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K)) :
    Nat.card (NormalizerQuotient K) ∣ LieBurnsideRing.weylExponent G :=
  LieBurnsideRing.weylExponent_dvd_iff_subgroup.mp dvd_rfl ⟨K, hK⟩ hW

include hG

variable (M : CellModel G T d) (M' : CellModel G T' d) (oT : RepOrientation T d)
  (oT' : RepOrientation T' d)

include M M'

/-- **Degrees prime to `c`** (T. tom Dieck, *Transformation Groups*, II (10.19)). The degrees of a
`G`-map `f : T → T'` at all closed subgroups `H` with finite `WH` are prime to `c` if and only if
this holds for the isotropy groups `H` of `T` with finite `WH`. -/
theorem CellModel.isCoprime_degreeFunction_iff (f : GMap G T T') (c : ℤ) :
    (∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsCoprime (degreeFunction oT oT' f H) c) ↔
    ∀ x : T, Finite (NormalizerQuotient (stabilizer G x)) →
      IsCoprime (degreeFunction oT oT' f (stabilizer G x)) c := by
  have := hG.isTopologicalGroup
  have hT := M.spherical
  refine ⟨fun h x hW => h _ (hT.isClosed_stabilizer x) hW, fun h H hH hW =>
    hT.forall_of_stabilizers hG (P := fun H => IsCoprime (degreeFunction oT oT' f H) c)
      (fun K hd => ?_) (fun K hK hW hQ => ?_) hH hW fun x _ => h x⟩
  · rw [degreeFunction_of_eq_zero _ _ _ hd]
    exact isCoprime_one_left
  · have h2 := (hT.isGreatest_dimHull hG K).1
    rwa [hT.degreeFunction_eq_of_le hG M'.spherical oT oT' f h2.1 h2.2.symm]

omit [CompactSpace G] in
/-- The degree at `K` is prime to `|WK|` if the degrees at the closed subgroups larger than `K` are
prime to a multiple `c` of `|WK|`. -/
theorem CellModel.isCoprime_card (f : GMap G T T') {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hW : Finite (NormalizerQuotient K)) {c : ℤ}
    (hc : (Nat.card (NormalizerQuotient K) : ℤ) ∣ c)
    (h : ∀ L : Subgroup G, IsClosed (L : Set G) → K < L →
      IsCoprime (degreeFunction oT oT' f L) c) :
    IsCoprime (degreeFunction oT oT' f K) (Nat.card (NormalizerQuotient K) : ℤ) := by
  have := hG.isTopologicalGroup
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpW hpd => ?_)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, hL, hKL, h2⟩ := M.exists_dvd_degreeFunction_iff oT oT' M' hK hW f hpW
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((h L hL hKL).isUnit_of_dvd'
    (h2.mp (Int.natCast_dvd.mpr hpd)) ((Int.natCast_dvd_natCast.mpr hpW).trans hc))

/-- **Maps with degrees prime to `c`** (T. tom Dieck, *Transformation Groups*, II (10.20)). Let `T`
and `T'` have cell models with the same dimension function. For every `c ≠ 0` there is a `G`-map
`f : T → T'` such that `d(f^H)` is prime to `c` for all closed subgroups `H` with finite `WH`. -/
theorem CellModel.exists_isCoprime_degreeFunction {c : ℕ} (hc : c ≠ 0) :
    ∃ f : GMap G T T', ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsCoprime (degreeFunction oT oT' f H) (c : ℤ) := by
  have := hG.isTopologicalGroup
  have hT := M.spherical
  have hT' := M'.spherical
  have := hT.continuous
  have := hT'.continuous
  have := hG.t2Space
  have := Fact.mk hG
  wlog h : LieBurnsideRing.weylExponent G ∣ c generalizing c
  · obtain ⟨f, hf⟩ := this (mul_ne_zero hc (LieBurnsideRing.weylExponent_ne_zero G))
      (dvd_mul_left _ _)
    refine ⟨f, fun H hH hW => (hf H hH hW).of_isCoprime_of_dvd_right ?_⟩
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _
  obtain ⟨aT, aT', ho⟩ := hT.exists_coherentOrientations hG hT'
  obtain ⟨f₀⟩ := M.exists_gmap hG hT'
  obtain ⟨f, -, hf⟩ := M.exists_gmap_of_condition hG M' aT aT' ho
    (Q := fun _ a => IsCoprime a (c : ℤ)) (fun _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ => isCoprime_one_left) (fun _ _ _ h => isCoprime_of_isUnit h)
    (fun K hK hW _ _ f hf => by
      have h1 : Nat.card (NormalizerQuotient K) ∣ c := (card_dvd_weylExponent hK hW).trans h
      exact exists_modEq_isCoprime hc h1
        (M.isCoprime_card hG M' aT aT' f hK hW (Int.natCast_dvd_natCast.mpr h1) hf))
    isUpperSet_empty f₀ fun _ h => h.elim
  exact ⟨f, fun H hH hW => (hf H hH hW).of_isCoprime_of_dvd_left
    (associated_degreeFunction oT aT oT' aT' f H).dvd⟩

/-- **Inverses modulo `c`** (T. tom Dieck, *Transformation Groups*, II (10.21)). Let `T` and `T'`
have cell models with the same dimension function and let `f : T → T'` be a `G`-map with degrees
prime to `c ≠ 0`. There is a `G`-map `h : T' → T` such that `d(f^H) d(h^H) ≡ 1 mod c` for all closed
subgroups `H` with finite `WH`. -/
theorem CellModel.exists_inverse_modEq {c : ℕ} (hc : c ≠ 0) (f : GMap G T T')
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsCoprime (degreeFunction oT oT' f H) (c : ℤ)) :
    ∃ h : GMap G T' T, ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      degreeFunction oT oT' f H * degreeFunction oT' oT h H ≡ 1 [ZMOD c] := by
  obtain ⟨g, hg⟩ := M'.exists_isCoprime_degreeFunction hG M oT' oT hc
  obtain ⟨v, hv⟩ := exists_degreeFunction_pow oT (g.comp f) (c.totient - 1)
  refine ⟨v.comp g, fun H hH hW => ?_⟩
  have h1 : degreeFunction oT oT' f H * degreeFunction oT' oT (v.comp g) H =
      (degreeFunction oT' oT g H * degreeFunction oT oT' f H) ^ c.totient := by
    rw [degreeFunction_comp oT' oT oT, hv, degreeFunction_comp oT oT' oT, mul_left_comm,
      mul_comm (degreeFunction oT oT' f H), ← pow_succ,
      Nat.sub_add_cancel (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hc))]
  rw [h1, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]
  exact congrArg Units.val (ZMod.pow_totient (ZMod.unitOfIsCoprime _
    ((hg H hH hW).mul_left (hf H hH hW))))

end TopComb.HomotopyRep
