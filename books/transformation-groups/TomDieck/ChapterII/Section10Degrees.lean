module

public import TomDieck.ChapterII.Section4DegreeCongruences
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeDegrees

/-!
# Chapter II, Section 10. Degree functions

(10.15)–(10.17) and (10.19)–(10.23), pp. 172–175, for homotopy representations of a finite group
`G`. The value `d H` is `n(H) + 1`, so that `d H = 0` holds if and only if `X^H` is empty.

* An orientation of `X` consists of generators `z(H, X)` of the groups `H^{n(H)+1}(CX^H, X^H; ℤ)`,
  for `n(H) > -1`, which correspond under the inclusions `X^K ⊂ X^H` with `n(K) = n(H)`
  (`TopComb.HomotopyRep.RepOrientation`).
* The number `o(G)` of p. 173 is `TopComb.HomotopyRep.weylLcm G`. For finite `G`, `φ(G)` consists
  of the conjugacy classes of all subgroups, and all groups `WH` are finite.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open Set MulAction TopComb HomotopySphere
open HomotopyRep (Geometric RepOrientation Coherent degreeFunction)

section Degree

variable {G X Y Z : Type} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace Z] [MulAction G Z] {d : Subgroup G → ℕ}

/-- **Definition II(10.15)** (p. 172). Orientations of `X` and `Y` are coherent if
`e(g, H, X) = e(g, H, Y)` for all pairs `(H, g)` with `n(H) > -1`. The sign `e(g, H, X)` is the
degree of the translation `l_g : X^H → X^K`, `K = gHg⁻¹`, for the chosen generators. -/
def definition_II_10_15 [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (oX : RepOrientation X d) (oY : RepOrientation Y d) : Prop := Coherent oX oY

/-- **Section II.10** (p. 173). The degree function `H ↦ d(f^H)` of a `G`-map between oriented
homotopy representations with the same dimension function. -/
def display_II_10_17 (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap G X Y) :
    Subgroup G → ℤ := degreeFunction oX oY f

variable (oX : RepOrientation X d) (oY : RepOrientation Y d) (oZ : RepOrientation Z d)

/-- **Display II(10.17)(i)** (p. 173). For coherent orientations, `d(f^H) = d(f^K)` if `H ∼ K`. -/
theorem display_II_10_17_i [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    [TopologicalSpace G] [DiscreteTopology G] {oX : RepOrientation X d} {oY : RepOrientation Y d}
    (hX : Geometric X d) (ho : definition_II_10_15 oX oY) (f : GMap G X Y) {H K : Subgroup G}
    (h : ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K) :
    display_II_10_17 oX oY f H = display_II_10_17 oX oY f K := by
  obtain ⟨g, rfl⟩ := h
  exact (HomotopyRep.degreeFunction_conj ho f g rfl (hX.dim_mapConjSubgroup g H)).symm

/-- **Display II(10.17)(iii)** (p. 173). `d(f^H) = 1` if `n(H) = -1`. -/
theorem display_II_10_17_iii (f : GMap G X Y) {H : Subgroup G} (h : d H = 0) :
    display_II_10_17 oX oY f H = 1 :=
  HomotopyRep.degreeFunction_of_eq_zero oX oY f h

/-- Degree functions are multiplicative (used on pp. 174–175). -/
theorem display_II_10_17_comp (g : GMap G Y Z) (f : GMap G X Y) (H : Subgroup G) :
    display_II_10_17 oX oZ (g.comp f) H =
      display_II_10_17 oY oZ g H * display_II_10_17 oX oY f H :=
  HomotopyRep.degreeFunction_comp oX oY oZ g f H

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **Display II(10.17)(iv)** (p. 173). `d(f^H) ∈ {1, 0, -1}` if `n(H) = 0`. -/
theorem display_II_10_17_iv (hX : Geometric X d) (hY : Geometric Y d) (f : GMap G X Y)
    {H : Subgroup G} (h : d H = 1) :
    display_II_10_17 oX oY f H ∈ ({1, 0, -1} : Set ℤ) :=
  HomotopyRep.degreeFunction_of_eq_one oX oY hX hY f h

variable [Finite G]

/-- **Display II(10.17)(ii)** (p. 173), for finite `G`. `d(f^H) = d(f^K)` if `H ⊂ K` and
`n(H) = n(K)`, as in (10.12). -/
theorem display_II_10_17_ii (hX : Geometric X d) (hY : Geometric Y d) (f : GMap G X Y)
    {H K : Subgroup G} (hle : H ≤ K) (h : d H = d K) :
    display_II_10_17 oX oY f H = display_II_10_17 oX oY f K :=
  HomotopyRep.degreeFunction_eq_of_le oX oY hX hY f hle h

omit oX oY oZ

/-- **Lemma II(10.16)(i)** (p. 172), for finite `G`. Homotopy representations with the same
dimension function have the same orientation behaviour. -/
theorem lemma_II_10_16_i [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (hX : Geometric X d)
    (hY : Geometric Y d) {H : Subgroup G} {n : ℕ} (hn : d H = n + 1) :
    HomotopyRep.orientationBehaviour X H (n + 1) = HomotopyRep.orientationBehaviour Y H (n + 1) :=
  HomotopyRep.orientationBehaviour_eq hX hY hn

/-- **Lemma II(10.16)(ii)** (p. 172), for finite `G`. Homotopy representations with the same
dimension function possess coherent orientations. -/
theorem lemma_II_10_16_ii [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (hX : Geometric X d)
    (hY : Geometric Y d) :
    ∃ (oX : RepOrientation X d) (oY : RepOrientation Y d), definition_II_10_15 oX oY :=
  HomotopyRep.exists_coherentOrientations hX hY

variable (oX : RepOrientation X d) (oY : RepOrientation Y d)

/-- **Lemma II(10.19)** (p. 173), for finite `G`. A `G`-map `f : X → Y` has a degree function with
values prime to `c` if and only if `(d(f^H), c) = 1` for all `H ∈ Iso(X)`. -/
theorem lemma_II_10_19 (hX : Geometric X d) (hY : Geometric Y d) (f : GMap G X Y) (c : ℤ) :
    (∀ H, IsCoprime (display_II_10_17 oX oY f H) c) ↔
      ∀ H ∈ isotropyTypes G X, IsCoprime (display_II_10_17 oX oY f H) c :=
  HomotopyRep.isCoprime_degreeFunction_iff hX hY oX oY f c

/-- **Theorem II(10.20)** (p. 173), for finite `G`. Let `X` and `Y` be homotopy representations with
the same dimension function. There is a `G`-map `f : X → Y` with degrees prime to `c`, for all
`c ≠ 0`; the book takes a multiple `c = k o(G)`, `k > 0`. -/
theorem theorem_II_10_20 (hX : Geometric X d) (hY : Geometric Y d) {c : ℕ} (hc : c ≠ 0) :
    ∃ f : GMap G X Y, ∀ H, IsCoprime (display_II_10_17 oX oY f H) (c : ℤ) :=
  HomotopyRep.exists_isCoprime_degreeFunction hX hY oX oY hc

/-- **Theorem II(10.20)** (p. 173), for finite `G` and `c = k o(G)`, `k > 0`. -/
theorem theorem_II_10_20_weylLcm (hX : Geometric X d) (hY : Geometric Y d) {k : ℕ} (hk : 0 < k) :
    ∃ f : GMap G X Y, ∀ H,
      IsCoprime (display_II_10_17 oX oY f H) ((k * HomotopyRep.weylLcm G : ℕ) : ℤ) :=
  theorem_II_10_20 oX oY hX hY (mul_ne_zero hk.ne' (HomotopyRep.weylLcm_ne_zero G))

/-- **Display II(10.22)** (p. 174): `d(f^H) d(h^H) ≡ 1 mod c` for all `H ⊂ G`. -/
def display_II_10_22 (c : ℕ) (f : GMap G X Y) (h : GMap G Y X) : Prop :=
  ∀ H, display_II_10_17 oX oY f H * display_II_10_17 oY oX h H ≡ 1 [ZMOD c]

/-- **Proposition II(10.21)** (p. 174), for finite `G`. Let `f : X → Y` be a `G`-map with degrees
prime to `c`, between homotopy representations with the same dimension function. There is a `G`-map
`h : Y → X` such that (10.22) holds for all `H ⊂ G`. -/
theorem proposition_II_10_21 (hX : Geometric X d) (hY : Geometric Y d) {c : ℕ} (hc : c ≠ 0)
    (f : GMap G X Y) (hf : ∀ H, IsCoprime (display_II_10_17 oX oY f H) (c : ℤ)) :
    ∃ h : GMap G Y X, display_II_10_22 oX oY c f h :=
  HomotopyRep.exists_inverse_modEq hX hY oX oY hc f hf

end Degree

section Congruence

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {A : Type}
  [MulAction G A] [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}}
  {n : Subgroup G → ℕ} {R : Set (Subgroup G)} [Fintype R] {y₀ : GSuspension ha}

/-- **Display II(10.23)** (p. 175) for a suspension `Y = ΣA` which satisfies the hypotheses of
(4.19), and finite `G`. There are integers `a(H, K)`, independent of `u`, such that
`d(u^K) ≡ ∑ a(H, K) d(u^H) mod |WK|` for all `G`-maps `u : Y → Y`, the sum over the `(H)` in
`φ(G, Y)` with `(H) > (K)`. The representatives of the conjugacy classes form the set `R`. -/
theorem display_II_10_23 (P : CongruenceAssumptions ha K y₀ n)
    (o : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
    (hR : HopfRepresentatives (GSuspension ha) (GSuspension ha) n R) :
    ∃ a : R → R → ℤ,
      (∀ H L, a H L ≠ 0 → H ≠ L ∧ ∃ g : G, H.1.map (MulAut.conj g).toMonoidHom ≤ L.1) ∧
      ∀ (u : GMap G (GSuspension ha) (GSuspension ha)) (H : R),
        mapDegree (o H) (o H) (u.fixed H) ≡ ∑ L, a H L * mapDegree (o L) (o L) (u.fixed L)
          [ZMOD Nat.card (NormalizerQuotient H.1)] := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := theorem_II_4_19_i P o o hR
  have hu (u : GMap G (GSuspension ha) (GSuspension ha)) (H : R) :
      ∑ L, a H L * mapDegree (o L) (o L) (u.fixed L) ≡ 0
        [ZMOD Nat.card (NormalizerQuotient H.1)] := by
    have := P.simplyConnected
    obtain ⟨v, hv⟩ := exists_pointed_of_isGCofibration (GSuspension.isGCofibration ha K)
      P.base_fixed u
    have h4 : (fun L : R => mapDegree (o L) (o L) (u.fixed L)) ∈
        (letI := (P.suspensionHopf o o hR).addCommGroup
        (P.suspensionHopf o o hR).degreeHom.range) := by
      rw [SuspensionHopf.range_degreeHom]
      exact ⟨v, funext fun L => (IsGHomotopic.mapDegree_fixed_eq (f := u) (f' := v.toGMap) hv L.1
        (o L) (o L)).symm⟩
    exact (h3 _).mp h4 H
  refine ⟨fun H L => if H = L then 0 else -a H L, fun H L h => ?_, fun u H => ?_⟩
  · have hne : H ≠ L := fun h' => h (ite_eq_left h')
    refine ⟨hne, h2 H L fun h0 => h ?_⟩
    change (if H = L then 0 else -a H L) = 0
    rw [h0, neg_zero, ite_self]
  · have h4 := hu u H
    have h5 (L : R) : (if H = L then 0 else -a H L) * mapDegree (o L) (o L) (u.fixed L) =
        (if H = L then mapDegree (o L) (o L) (u.fixed L) else 0) -
          a H L * mapDegree (o L) (o L) (u.fixed L) := by
      split_ifs with h
      · rw [← h, h1]
        ring
      · ring
    change _ ≡ ∑ L, (if H = L then 0 else -a H L) * _ [ZMOD _]
    rw [Finset.sum_congr rfl fun L _ => h5 L, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ H)]
    simpa using (Int.ModEq.refl (mapDegree (o H) (o H) (u.fixed H))).sub h4.symm

/-- **Consequence of (10.23)** (p. 175). If `d(u^H) ≡ 1 mod |WK|` for all `(H)` in `φ(G, Y)` with
`(H) > (K)`, then `d(u^K) ≡ 1 mod |WK|`, since (10.23) is also satisfied by the identity. -/
theorem display_II_10_23_one (P : CongruenceAssumptions ha K y₀ n)
    (o : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
    (hR : HopfRepresentatives (GSuspension ha) (GSuspension ha) n R)
    (u : GMap G (GSuspension ha) (GSuspension ha)) (H : R)
    (hu : ∀ L : R, H ≠ L → (∃ g : G, H.1.map (MulAut.conj g).toMonoidHom ≤ L.1) →
      mapDegree (o L) (o L) (u.fixed L) ≡ 1 [ZMOD Nat.card (NormalizerQuotient H.1)]) :
    mapDegree (o H) (o H) (u.fixed H) ≡ 1 [ZMOD Nat.card (NormalizerQuotient H.1)] := by
  obtain ⟨a, h1, h2⟩ := display_II_10_23 P o hR
  have hid (L : R) : mapDegree (o L) (o L)
      ((GMap.id : GMap G (GSuspension ha) (GSuspension ha)).fixed L) = 1 := mapDegree_id (o L)
  have h3 := h2 GMap.id H
  rw [hid] at h3
  refine (h2 u H).trans (Int.ModEq.trans ?_ h3.symm)
  refine Int.modEq_iff_dvd.mpr ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun L _ => Int.modEq_iff_dvd.mp ?_
  by_cases h : a H L = 0
  · rw [h, zero_mul, zero_mul]
  · rw [hid]
    exact (hu L (h1 H L h).1 (h1 H L h).2).mul_left _

end Congruence

end TomDieck
