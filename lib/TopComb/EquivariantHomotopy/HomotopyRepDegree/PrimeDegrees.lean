module

public import Mathlib.Data.ZMod.Units
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeIndex
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.RepresentationHopfLow

/-!
# Maps with degrees prime to a given number

Let `X` and `Y` be homotopy representations of a finite group `G` with the same dimension function,
and let `o(G)` be the least common multiple of the numbers `|WH|`.

* `TopComb.HomotopyRep.weylLcm`: the number `o(G)`;
* `TopComb.HomotopyRep.isCoprime_degreeFunction_iff`: T. tom Dieck, *Transformation Groups*,
  II(10.19);
* `TopComb.HomotopyRep.exists_isCoprime_degreeFunction`: the theorem II(10.20) on the existence of
  `G`-maps with degrees prime to `c`;
* `TopComb.HomotopyRep.exists_inverse_modEq`: the proposition II(10.21), inverses modulo `c`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)
open TopComb.RelGCWComplex (isotropyIn)

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

/-- The least common multiple `o(G)` of the numbers `|WH|`, for the subgroups `H` of a finite
group `G`. -/
def weylLcm (G : Type*) [Group G] [Finite G] : ℕ :=
  (toFinite (univ : Set (Subgroup G))).toFinset.lcm fun H => Nat.card (NormalizerQuotient H)

/-- The number `|WH|` divides `o(G)`. -/
theorem card_dvd_weylLcm {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card (NormalizerQuotient H) ∣ weylLcm G :=
  Finset.dvd_lcm ((toFinite _).mem_toFinset.mpr (mem_univ H))

/-- The number `o(G)` is not zero. -/
theorem weylLcm_ne_zero (G : Type*) [Group G] [Finite G] : weylLcm G ≠ 0 := by
  rw [weylLcm, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨H, -, h⟩
  exact Nat.card_pos.ne' h

/-- Units are prime to every integer. -/
theorem isCoprime_of_isUnit {a b : ℤ} (h : IsUnit a) : IsCoprime a b :=
  isCoprime_one_left.of_isCoprime_of_dvd_left h.dvd

/-- A number prime to `m` is congruent modulo `m` to a number prime to a given multiple of `m`. -/
theorem exists_modEq_isCoprime {m c : ℕ} (hc : c ≠ 0) (hm : m ∣ c) {a : ℤ}
    (ha : IsCoprime a (m : ℤ)) : ∃ k : ℤ, k ≡ a [ZMOD m] ∧ IsCoprime k (c : ℤ) := by
  have : NeZero c := ⟨hc⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hm (ZMod.unitOfIsCoprime a ha)
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (u : ZMod c)
  refine ⟨k, ?_, ?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff]
    have h1 := congrArg Units.val hu
    rw [ZMod.unitsMap_val, ← hk, ZMod.coe_unitOfIsCoprime, ZMod.cast_intCast hm] at h1
    exact h1
  · exact (ZMod.isUnit_intCast_iff_isCoprime k c).mp (hk ▸ u.isUnit) |>.symm

/-- If a prime `p` divides `|WK|`, there is a group `L` with `K ⊲ L` and `|L/K| = p`. -/
theorem exists_relIndex_eq_prime {G : Type*} [Group G] [Finite G] {K : Subgroup G} {p : ℕ}
    [Fact p.Prime] (h : p ∣ Nat.card (NormalizerQuotient K)) :
    ∃ L : Subgroup G, K ≤ L ∧ L ≤ Subgroup.normalizer (K : Set G) ∧ K.relIndex L = p := by
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p h
  let N := Subgroup.normalizer (K : Set G)
  let q := QuotientGroup.mk' (K.subgroupOf N)
  let L : Subgroup G := ((Subgroup.zpowers w).comap q).map N.subtype
  have hLN : L ≤ N := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  refine ⟨L, fun h hh => ⟨⟨h, Subgroup.le_normalizer hh⟩, ?_, rfl⟩, hLN, ?_⟩
  · change q ⟨h, Subgroup.le_normalizer hh⟩ ∈ Subgroup.zpowers w
    rw [show q ⟨h, Subgroup.le_normalizer hh⟩ = 1 from (QuotientGroup.eq_one_iff _).mpr hh]
    exact Subgroup.one_mem _
  · have h1 := Subgroup.relIndex_ker ((Subgroup.zpowers w).comap q) q
    rw [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective _), Nat.card_zpowers] at h1
    have h2 : L.subgroupOf N = (Subgroup.zpowers w).comap q :=
      Subgroup.comap_map_eq_self_of_injective N.subtype_injective _
    rw [← h2, Subgroup.relIndex_subgroupOf hLN] at h1
    exact h1.trans hw

variable {G X Y : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- The degree at `H` depends only on the values at the points with isotropy groups above `H`. -/
theorem degreeFunction_eq_of_forall_isotropyIn (oX : RepOrientation X d) (oY : RepOrientation Y d)
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) {f f' : GMap G X Y}
    (h : ∀ x ∈ isotropyIn (X := X) 𝔉, f.1 x = f'.1 x) {H : Subgroup G} (hH : H ∈ 𝔉) :
    degreeFunction oX oY f H = degreeFunction oX oY f' H := by
  have h1 : fixedPointsMap f.1 f.2 H = fixedPointsMap f'.1 f'.2 H :=
    ContinuousMap.ext fun x => Subtype.ext (h x (h𝔉.mono H hH _ fun g hg => x.2 ⟨g, hg⟩))
  unfold degreeFunction
  rw [h1]

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- For other orientations, the degrees are multiplied by units. -/
theorem associated_degreeFunction (oX oX' : RepOrientation X d) (oY oY' : RepOrientation Y d)
    (f : GMap G X Y) (H : Subgroup G) :
    Associated (degreeFunction oX oY f H) (degreeFunction oX' oY' f H) := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · rw [degreeFunction_of_eq_zero _ _ _ h, degreeFunction_of_eq_zero _ _ _ h]
  · rw [degreeFunction_eq _ _ _ h, degreeFunction_eq _ _ _ h]
    set φ := fixedPointsMap f.1 f.2 H
    have h1 := isUnit_coneDegree (oX'.gen H _ h) (oX.gen H _ h) (ContinuousMap.HomotopyEquiv.refl _)
    have h2 := isUnit_coneDegree (oY.gen H _ h) (oY'.gen H _ h) (ContinuousMap.HomotopyEquiv.refl _)
    have h3 := coneDegree_comp (oX'.gen H _ h) (oX.gen H _ h) (oY'.gen H _ h) φ (.id _)
    have h4 := coneDegree_comp (oX.gen H _ h) (oY.gen H _ h) (oY'.gen H _ h) (.id _) φ
    rw [ContinuousMap.id_comp] at h4
    rw [ContinuousMap.comp_id, h4, mul_right_comm, mul_comm _ (coneDegree _ _ φ), ← mul_assoc,
      mul_assoc] at h3
    rw [h3]
    exact associated_mul_unit_right _ _ (h2.mul h1)

/-- **The inductive step.** If the degrees at all groups larger than `K` are prime to `c`, there is
a `G`-map which agrees with `f` on `X(𝔉)` and has a degree prime to `c` at `K`. -/
theorem exists_isCoprime_of_family (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {c : ℕ} (hc : c ≠ 0)
    (hWc : ∀ H : Subgroup G, Nat.card (NormalizerQuotient H) ∣ c) {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsClosedFamily 𝔉) {K : Subgroup G} (hK𝔉 : K ∉ 𝔉) (hK : ∀ L, K < L → L ∈ 𝔉)
    (f : GMap G X Y) (hf : ∀ L ∈ 𝔉, IsCoprime (degreeFunction oX oY f L) (c : ℤ)) :
    ∃ h : GMap G X Y, IsCoprime (degreeFunction oX oY h K) (c : ℤ) ∧
      ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  have hcX := hX.continuous
  have hcY := hY.continuous
  rcases Nat.eq_zero_or_pos (d K) with h0 | h0
  · exact ⟨f, by rw [degreeFunction_of_eq_zero _ _ _ h0]; exact isCoprime_one_left, fun _ _ => rfl⟩
  by_cases hlt : ∀ L, K < L → d L < d K
  swap
  · push Not at hlt
    obtain ⟨L, hL, hd⟩ := hlt
    refine ⟨f, ?_, fun _ _ => rfl⟩
    rw [degreeFunction_eq_of_le oX oY hX hY f hL.le (le_antisymm hd (hX.antitone hL.le))]
    exact hf L (hK L hL)
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr h0.ne') with h1 | h1
  · obtain ⟨h, hu, hh⟩ :=
      exists_degreeFunction_isUnit_of_family_one hX hY oX oY h1.symm hlt h𝔉 hK𝔉 hK f
    exact ⟨h, isCoprime_of_isUnit hu, hh⟩
  -- the degree at `K` is prime to `|WK|`
  have hW : IsCoprime (degreeFunction oX oY f K) (Nat.card (NormalizerQuotient K) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpW hpd => ?_)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨L, hle, hN, hi⟩ := exists_relIndex_eq_prime hpW
    have hKL : K < L := lt_of_le_of_ne hle fun h => hp.one_lt.ne' (by
      rw [← hi, h, Subgroup.relIndex_self])
    have h2 := (dvd_degreeFunction_iff hX hY oX oY f hle hN hi).mp (Int.natCast_dvd.mpr hpd)
    have h3 : (p : ℤ) ∣ c := Int.natCast_dvd_natCast.mpr (hpW.trans (hWc K))
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((hf L (hK L hKL)).isUnit_of_dvd' h2 h3)
  obtain ⟨k, hk, hkc⟩ := exists_modEq_isCoprime hc (hWc K) hW
  rcases Nat.eq_or_lt_of_le h1 with h2 | h2
  · obtain ⟨h, hd, hh⟩ :=
      exists_degreeFunction_eq_of_family_two hX hY oX oY h2.symm hlt h𝔉 hK𝔉 hK f hk
    exact ⟨h, hd ▸ hkc, hh⟩
  · have hiso : K ∈ isotropyTypes G X := by
      obtain ⟨x, hx⟩ := hX.exists_stabilizer_eq_dimHull h0
      have hg := (hX.isGreatest_dimHull K).1
      refine ⟨x, hx.trans ?_⟩
      by_contra hne
      exact (hlt _ (lt_of_le_of_ne hg.1 (Ne.symm hne))).ne hg.2
    obtain ⟨h, hd, hh⟩ := exists_degreeFunction_eq_of_family hX hY oX oY hiso h2 hlt h𝔉 hK𝔉 hK f hk
    exact ⟨h, hd ▸ hkc, hh⟩

/-- The theorem II(10.20) for coherent orientations and a common multiple `c` of the numbers
`|WH|`, on the groups of a closed family. -/
theorem exists_isCoprime_on_family (hX : Geometric X d) (hY : Geometric Y d)
    {oX : RepOrientation X d} {oY : RepOrientation Y d}
    (ho : letI := hX.continuous; letI := hY.continuous; Coherent oX oY) {c : ℕ} (hc : c ≠ 0)
    (hWc : ∀ H : Subgroup G, Nat.card (NormalizerQuotient H) ∣ c) (m : ℕ) :
    ∀ 𝔉 : Set (Subgroup G), IsClosedFamily 𝔉 → 𝔉.ncard = m →
      ∃ f : GMap G X Y, ∀ L ∈ 𝔉, IsCoprime (degreeFunction oX oY f L) (c : ℤ) := by
  have hcX := hX.continuous
  have hcY := hY.continuous
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro 𝔉 h𝔉 hm
  rcases 𝔉.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨f, -⟩ := exists_gmap_top_equiv hX hY
    exact ⟨f, fun L hL => absurd hL (notMem_empty L)⟩
  obtain ⟨K, hK, hmin⟩ := exists_min_image 𝔉 (fun L => Nat.card L) (toFinite _) hne
  have hcard (g : G) : Nat.card (mapConjSubgroup g K) = Nat.card K :=
    Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj g).injective).symm.toEquiv
  have hlt' {L : Subgroup G} (hL : K < L) : Nat.card K < Nat.card L :=
    lt_of_le_of_ne (Subgroup.card_le_of_le hL.le) fun h =>
      hL.ne (Subgroup.eq_of_le_of_card_ge hL.le h.ge)
  let 𝔉' : Set (Subgroup G) := {L ∈ 𝔉 | ∀ g : G, mapConjSubgroup g K ≠ L}
  have h𝔉' : IsClosedFamily 𝔉' := by
    refine ⟨fun L hL g => ⟨h𝔉.conj L hL.1 g, fun k hk => hL.2 (g⁻¹ * k) ?_⟩,
      fun L hL M hLM => ⟨h𝔉.mono L hL.1 M hLM, fun g hg => ?_⟩⟩
    · rw [mapConjSubgroup_mul, hk]
      exact mapConjSubgroup_inv_mapConjSubgroup g L
    · have h1 : L = M := Subgroup.eq_of_le_of_card_ge hLM (by
        rw [← hg, hcard]
        exact hmin L hL.1)
      exact hL.2 g (hg.trans h1.symm)
  have hK' : K ∉ 𝔉' := fun h => h.2 1 (mapConjSubgroup_one K)
  have habove (L : Subgroup G) (hL : K < L) : L ∈ 𝔉' :=
    ⟨h𝔉.mono K hK L hL.le, fun g hg => (hlt' hL).ne ((hcard g).symm.trans (by rw [hg]))⟩
  have hss : 𝔉' ⊂ 𝔉 := ⟨fun L hL => hL.1, fun h => hK' (h hK)⟩
  obtain ⟨f, hf⟩ := ih _ (hm ▸ ncard_lt_ncard hss (toFinite _)) 𝔉' h𝔉' rfl
  obtain ⟨h, h1, h2⟩ := exists_isCoprime_of_family hX hY oX oY hc hWc h𝔉' hK' habove f hf
  refine ⟨h, fun L hL => ?_⟩
  by_cases hL' : ∃ g : G, mapConjSubgroup g K = L
  · obtain ⟨g, rfl⟩ := hL'
    rwa [degreeFunction_conj ho h g rfl (hX.dim_mapConjSubgroup g K)]
  · have hL'' : L ∈ 𝔉' := ⟨hL, not_exists.mp hL'⟩
    rw [degreeFunction_eq_of_forall_isotropyIn oX oY h𝔉' h2 hL'']
    exact hf L hL''

/-- **Theorem II(10.20)** for finite groups. Between homotopy representations with the same
dimension function there are `G`-maps with degrees prime to a given number `c ≠ 0`. -/
theorem exists_isCoprime_degreeFunction (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {c : ℕ} (hc : c ≠ 0) :
    ∃ f : GMap G X Y, ∀ H, IsCoprime (degreeFunction oX oY f H) (c : ℤ) := by
  obtain ⟨oX', oY', ho⟩ := exists_coherentOrientations hX hY
  obtain ⟨f, hf⟩ := exists_isCoprime_on_family hX hY ho (mul_ne_zero hc (weylLcm_ne_zero G))
    (fun H => (card_dvd_weylLcm H).trans (dvd_mul_left _ _)) _ univ
    ⟨fun _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩ rfl
  refine ⟨f, fun H => ?_⟩
  have h1 := (hf H (mem_univ H)).of_isCoprime_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right c (weylLcm G)))
  exact h1.of_isCoprime_of_dvd_left (associated_degreeFunction oX oX' oY oY' f H).dvd

/-- **Lemma II(10.19)** for finite groups. The degrees of `f` are prime to `c` if the degrees at the
isotropy groups of `X` are prime to `c`. -/
theorem isCoprime_degreeFunction_iff (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap G X Y) (c : ℤ) :
    (∀ H, IsCoprime (degreeFunction oX oY f H) c) ↔
      ∀ H ∈ isotropyTypes G X, IsCoprime (degreeFunction oX oY f H) c := by
  refine ⟨fun h H _ => h H, fun h H => ?_⟩
  rcases Nat.eq_zero_or_pos (d H) with h0 | h0
  · rw [degreeFunction_of_eq_zero _ _ _ h0]
    exact isCoprime_one_left
  · have hg := (hX.isGreatest_dimHull H).1
    rw [degreeFunction_eq_of_le oX oY hX hY f hg.1 hg.2.symm]
    exact h _ (hX.exists_stabilizer_eq_dimHull h0)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- Powers of the degree function of a self-map are degree functions. -/
theorem exists_degreeFunction_pow (oX : RepOrientation X d) (u : GMap G X X) (m : ℕ) :
    ∃ v : GMap G X X, ∀ H, degreeFunction oX oX v H = degreeFunction oX oX u H ^ m := by
  induction m with
  | zero => exact ⟨GMap.id, fun H => by rw [degreeFunction_id, pow_zero]⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨v.comp u, fun H => by rw [degreeFunction_comp oX oX oX, hv, pow_succ]⟩

/-- **Proposition II(10.21)** for finite groups. A `G`-map `f : X → Y` with degrees prime to `c` has
an inverse modulo `c`: there is a `G`-map `h : Y → X` with `d(f^H) d(h^H) ≡ 1` modulo `c` for all
subgroups `H`. -/
theorem exists_inverse_modEq (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {c : ℕ} (hc : c ≠ 0) (f : GMap G X Y)
    (hf : ∀ H, IsCoprime (degreeFunction oX oY f H) (c : ℤ)) :
    ∃ h : GMap G Y X, ∀ H,
      degreeFunction oX oY f H * degreeFunction oY oX h H ≡ 1 [ZMOD c] := by
  obtain ⟨g, hg⟩ := exists_isCoprime_degreeFunction hY hX oY oX hc
  obtain ⟨v, hv⟩ := exists_degreeFunction_pow oX (g.comp f) (c.totient - 1)
  refine ⟨v.comp g, fun H => ?_⟩
  have h1 : degreeFunction oX oY f H * degreeFunction oY oX (v.comp g) H =
      (degreeFunction oY oX g H * degreeFunction oX oY f H) ^ c.totient := by
    rw [degreeFunction_comp oY oX oX, hv, degreeFunction_comp oX oY oX, mul_left_comm,
      mul_comm (degreeFunction oX oY f H), ← pow_succ,
      Nat.sub_add_cancel (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hc))]
  rw [h1, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]
  have h2 := (hg H).mul_left (hf H)
  have h3 := ZMod.pow_totient (ZMod.unitOfIsCoprime _ h2)
  exact congrArg Units.val h3

end TopComb.HomotopyRep
