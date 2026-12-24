module

public import TopComb.Cech.TorusDensity
public import TopComb.EquivariantHomotopy.TorusRep.CharacterKernels
public import TopComb.EquivariantHomotopy.TorusRep.Classification
public import TopComb.EquivariantHomotopy.TorusRep.EquivalenceByDimension
public import TopComb.EquivariantHomotopy.TorusRepInfinite.CyclicFixedPoints
public import TopComb.EquivariantHomotopy.TorusRepInfinite.JoinTame
public import TopComb.EquivariantHomotopy.TorusRepInfinite.UnitDegree
public import TopComb.EquivariantHomotopy.TorusRepInfinite.Whitehead

/-!
# Equivalences of tame spheres

Let `T` be a torus. A tame sphere is a `T`-space with homotopy spheres as fixed sets, with finitely
many isotropy groups, which is tame and has the lifting property of a `T`-complex. The generalized
homotopy representations of `T` are tame spheres, and so is the join of a tame sphere with the
unit circle of a character onto the circle.

* `TopComb.TorusRep.IsTameSphere.not_dvd_degreeAt`: let `p` be a prime. If the degree of a `T`-map
  between tame spheres is prime to `p` on the stationary sets, it is prime to `p` on the fixed sets
  of the subgroups in a class `C` which is closed under adjoining elements of `p`-power order, and
  on which the dimension functions agree. For a subgroup `K` whose fixed sets are not the stationary
  sets there is such an element which enlarges `K`, and the degrees at the two subgroups are
  compared modulo `p`.
* `TopComb.TorusRep.IsTameSphere.isUnit_degreeAt`, `TopComb.TorusRep.IsTameSphere.isUnit_degree`: if
  the degree on the stationary sets is `±1`, then so are all degrees on fixed sets, if the dimension
  functions agree on all closed subgroups, and the degree of the map itself, if they agree on the
  finite `p`-groups for all primes `p` (tom Dieck, III (4.45), Exercise 5).
* `TopComb.TorusRep.IsTameSphere.exists_inverse`: in the first case the map is a `T`-homotopy
  equivalence.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

namespace TopComb.TorusRep

open HomotopySphere HomotopyRep ConeCohomology

/-- A `T`-space with homotopy spheres of the dimensions `d` as fixed sets, with finitely many
isotropy groups, which is tame and has the lifting property. -/
structure IsTameSphere (T X : Type) [CommGroup T] [TopologicalSpace T] [TopologicalSpace X]
    [MulAction T X] (d : Subgroup T → ℕ) : Prop where
  continuous : ContinuousSMul T X
  t2 : T2Space X
  spheres : HasDimensions X d
  lifts : HasLifting T X
  finite : (range fun x : X => stabilizer T x).Finite
  tame : IsTame T X

variable {T X Y : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X] [MulAction T X] [TopologicalSpace Y] [MulAction T Y] {d d' : Subgroup T → ℕ}
  {k : ℕ}

omit [CompactSpace T] in
/-- Generalized homotopy representations are tame spheres. -/
theorem isTameSphere_of_generalized [T2Space T] (hX : Generalized X d) : IsTameSphere T X d := by
  have := hX.continuous
  have := t2Space_of_generalized hX
  obtain ⟨K, n, hn⟩ := hX.bounded
  have hf := finite_stabilizers hX.orbitTypes
  exact ⟨hX.continuous, inferInstance, hX.spheres, hasLifting_of_complex K, hf,
    isTame_of_complex K (n := n + 1) hn hf⟩

/-- The join of a tame sphere with the unit circle of a character onto the circle. -/
theorem IsTameSphere.join (hX : IsTameSphere T X d) {χ : Fin 1 → T →ₜ* Circle}
    (hχ : Function.Surjective (χ 0)) :
    IsTameSphere T (PairJoin X (PolySphere χ)) (d + fun L => 2 * count χ L) := by
  have := hX.continuous
  have := hX.t2
  refine ⟨inferInstance, inferInstance, hX.spheres.join (hasDimensions_polySphere χ),
    hX.lifts.join hχ, ?_, hX.tame.join hχ⟩
  let S := range fun x : X => stabilizer T x
  refine ((hX.finite.union (finite_singleton (χ 0).toMonoidHom.ker)).union
    (hX.finite.image fun L => L ⊓ (χ 0).toMonoidHom.ker)).subset ?_
  have hs (z : PolySphere χ) : stabilizer T z = (χ 0).toMonoidHom.ker :=
    Subgroup.ext fun g => smul_eq_iff_mem_ker g z
  rintro _ ⟨p, rfl⟩
  rcases stabilizer_join (G := T) p with ⟨x, h⟩ | ⟨z, h⟩ | ⟨x, z, h⟩
  · exact .inl (.inl ⟨x, h.symm⟩)
  · exact .inl (.inr (h.trans (hs z)))
  · refine .inr ⟨_, ⟨x, rfl⟩, ?_⟩
    change _ = stabilizer T p
    rw [h, hs]

omit [IsTopologicalGroup T] [CompactSpace T] in
/-- For a closed subgroup `K ≠ T` of a torus and a prime `p` there is an element of `p`-power order
which gives an element of order `p` in `T/K`. -/
theorem exists_pow_mem (e : T ≃ₜ* (Fin k → Circle)) {K : Subgroup T} (hK : IsClosed (K : Set T))
    (hne : K ≠ ⊤) {p : ℕ} (hp : p.Prime) : ∃ g ∉ K, g ^ p ∈ K ∧ ∃ m : ℕ, g ^ p ^ m = 1 := by
  classical
  obtain ⟨t, m, ht, hm⟩ : ∃ (t : T) (m : ℕ), t ∉ K ∧ t ^ p ^ m = 1 := by
    by_contra! h
    refine hne (Subgroup.coe_eq_univ.mp ?_)
    have h1 : Dense (e.symm '' {z : Fin k → Circle | ∃ m : ℕ, orderOf z = p ^ m}) :=
      e.symm.toHomeomorph.surjective.denseRange.dense_image e.symm.toHomeomorph.continuous
        (Cech.dense_torus_orderOf_eq_prime_pow k hp)
    refine (h1.mono ?_).closure_eq ▸ hK.closure_eq.symm
    rintro _ ⟨z, ⟨m, hz⟩, rfl⟩
    by_contra hz'
    refine h (e.symm z) m hz' ?_
    rw [← hz, ← map_pow, pow_orderOf_eq_one, map_one]
  have hex : ∃ n, t ^ p ^ n ∈ K := ⟨m, hm ▸ K.one_mem⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => ht (by
    have h1 := Nat.find_spec hex
    rwa [h0, pow_zero, pow_one] at h1)
  refine ⟨t ^ p ^ n, Nat.find_min hex (by omega), ?_, m, by
    rw [← pow_mul, mul_comm, pow_mul, hm, one_pow]⟩
  have h1 := Nat.find_spec hex
  rwa [hn, pow_succ, pow_mul] at h1

omit [CompactSpace T] in
/-- The group generated by a closed subgroup `K` and an element `g` with `g^p ∈ K` is closed. -/
theorem isClosed_adjoinElement {K : Subgroup T} (hK : IsClosed (K : Set T)) {g : T} {p : ℕ}
    (hp : 0 < p)
    (hg : g ^ p ∈ K) : IsClosed (adjoinElement K g : Set T) := by
  have he : (adjoinElement K g : Set T) =
      ⋃ i : Fin p, (fun x => (g ^ (i : ℕ))⁻¹ * x) ⁻¹' (K : Set T) := by
    ext x
    rw [mem_iUnion, SetLike.mem_coe, Subgroup.mem_sup]
    constructor
    · rintro ⟨y, hy, _, ⟨n, rfl⟩, rfl⟩
      have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have h0 := Int.emod_nonneg n hp'
      have h1 := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hp)
      refine ⟨⟨(n % p).toNat, by omega⟩, ?_⟩
      change (g ^ (n % p).toNat)⁻¹ * (y * g ^ n) ∈ K
      have h2 : g ^ n = g ^ (n % p).toNat * (g ^ p) ^ (n / p) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg h0,
          Int.emod_add_mul_ediv]
      rw [h2, mul_left_comm, inv_mul_cancel_left]
      exact K.mul_mem hy (K.zpow_mem hg _)
    · rintro ⟨i, hi⟩
      exact ⟨_, hi, g ^ (i : ℕ), ⟨(i : ℕ), zpow_natCast _ _⟩, by
        rw [mul_right_comm, inv_mul_cancel, one_mul]⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i => hK.preimage (continuous_const_mul _)

/-- The degree of the map of the fixed sets of `K` has the property `P`, for all orientations. -/
def DegreeAt (P : ℤ → Prop) (f : GMap T X Y) (K : Subgroup T) : Prop :=
  ∀ (n : ℕ) (_ : HasIndex (fixedPoints K X) (n + 1)) (_ : HasIndex (fixedPoints K Y) (n + 1))
    (a : ConeOrientation (fixedPoints K X) (n + 1))
    (b : ConeOrientation (fixedPoints K Y) (n + 1)), P (coneDegree a b (fixedPointsMap f.1 f.2 K))

omit [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] in
/-- The degree depends only on the fixed sets. -/
theorem DegreeAt.congr {P : ℤ → Prop} {f : GMap T X Y} {K L : Subgroup T}
    (hX : fixedPoints K X = fixedPoints L X) (hY : fixedPoints K Y = fixedPoints L Y)
    (h : DegreeAt P f K) : DegreeAt P f L := by
  intro n hLX hLY a b
  let eX : fixedPoints L X ≃ₜ fixedPoints K X := Homeomorph.setCongr hX.symm
  let eY : fixedPoints L Y ≃ₜ fixedPoints K Y := Homeomorph.setCongr hY.symm
  have h1 := h n ⟨eX.symm.toHomotopyEquiv.trans hLX.some⟩ ⟨eY.symm.toHomotopyEquiv.trans hLY.some⟩
    (a.push eX.toHomotopyEquiv) (b.push eY.toHomotopyEquiv)
  have h2 : (fixedPointsMap f.1 f.2 K).comp eX.toHomotopyEquiv.toFun =
      eY.toHomotopyEquiv.toFun.comp (fixedPointsMap f.1 f.2 L) := rfl
  have h3 := congrArg (coneDegree a (b.push eY.toHomotopyEquiv)) h2
  rw [coneDegree_comp a (a.push eX.toHomotopyEquiv), coneDegree_comp a b, a.coneDegree_push,
    b.coneDegree_push, mul_one, one_mul] at h3
  rwa [← h3]

/-- **Degrees modulo `p` of maps between tame spheres of a torus.** Let `C` be a class of closed
subgroups on which the dimension functions agree and which is closed under adjoining elements of
`p`-power order. If the degree on the stationary sets is prime to `p`, then so are the degrees on
the fixed sets of the subgroups in `C`. -/
theorem IsTameSphere.not_dvd_degreeAt (e : T ≃ₜ* (Fin k → Circle)) (hX : IsTameSphere T X d)
    (hY : IsTameSphere T Y d') (f : GMap T X Y) {p : ℕ} (hp : p.Prime) {C : Subgroup T → Prop}
    (hC : ∀ K, C K → IsClosed (K : Set T) ∧ d K = d' K)
    (hCg : ∀ (K : Subgroup T) (g : T) (m : ℕ), C K → g ^ p ^ m = 1 → C (adjoinElement K g))
    (h : DegreeAt (fun z => ¬ (p : ℤ) ∣ z) f ⊤) (K : Subgroup T) (hK : C K) :
    DegreeAt (fun z => ¬ (p : ℤ) ∣ z) f K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have := hX.continuous
  have := hY.continuous
  have := hX.t2
  have := hY.t2
  -- the isotropy groups which contain `K`
  let S (K : Subgroup T) : Set (Subgroup T) :=
    {L | L ∈ (range fun x : X => stabilizer T x) ∪ (range fun y : Y => stabilizer T y) ∧ K ≤ L}
  have hS (K : Subgroup T) : (S K).Finite := (hX.finite.union hY.finite).subset fun _ h => h.1
  have hSc (K : Subgroup T) : ∀ L ∈ S K, IsClosed (L : Set T) := by
    rintro L ⟨⟨x, rfl⟩ | ⟨x, rfl⟩, -⟩
    · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  induction hn : (S K).ncard using Nat.strong_induction_on generalizing K with | ind n ih =>
  let K' : Subgroup T := sInf (S K)
  have hKK' : K ≤ K' := le_sInf fun _ h => h.2
  have hK' : IsClosed (K' : Set T) := by
    change IsClosed ((sInf (S K) : Subgroup T) : Set T)
    rw [Subgroup.coe_sInf]
    exact isClosed_biInter (hSc K)
  have hfX : fixedPoints K' X = fixedPoints K X := by
    refine subset_antisymm (fun x hx g => hx ⟨g, hKK' g.2⟩) fun x hx g => ?_
    exact (sInf_le (a := stabilizer T x) (show _ ∈ S K from
      ⟨.inl ⟨x, rfl⟩, fun g hg => hx ⟨g, hg⟩⟩)) g.2
  have hfY : fixedPoints K' Y = fixedPoints K Y := by
    refine subset_antisymm (fun x hx g => hx ⟨g, hKK' g.2⟩) fun x hx g => ?_
    exact (sInf_le (a := stabilizer T x) (show _ ∈ S K from
      ⟨.inr ⟨x, rfl⟩, fun g hg => hx ⟨g, hg⟩⟩)) g.2
  refine DegreeAt.congr hfX hfY ?_
  by_cases hT : K' = ⊤
  · rwa [hT]
  intro n' hmX hmY a b h2
  obtain ⟨g, hg, hgp, m, hm⟩ := exists_pow_mem e hK' hT hp
  have hc := isClosed_adjoinElement hK' hp.pos hgp
  have hCK := hCg K g m hK hm
  have heX : fixedPoints (adjoinElement K' g) X = fixedPoints (adjoinElement K g) X :=
    Set.ext fun x => by
      rw [mem_fixedPoints_adjoinElement, mem_fixedPoints_adjoinElement, hfX]
  have heY : fixedPoints (adjoinElement K' g) Y = fixedPoints (adjoinElement K g) Y :=
    Set.ext fun x => by
      rw [mem_fixedPoints_adjoinElement, mem_fixedPoints_adjoinElement, hfY]
  have hlt : (S (adjoinElement K g)).ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun L hL => ⟨hL.1, le_sup_left.trans hL.2⟩, ?_⟩ (hS K)
    intro hle
    refine hg (Subgroup.mem_sInf.mpr fun L hL => (hle hL).2 ?_)
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
  have hu := (ih _ hlt _ hCK rfl).congr heX.symm heY.symm
  have h1 := dvd_coneDegree_iff_of_tame hX.tame hY.tame hgp hc f hmX hmY a b
  have hdX := hX.spheres _ (hC _ hCK).1
  have hdY := hY.spheres _ (hC _ hCK).1
  rw [← (hC _ hCK).2, ← heY] at hdY
  rw [← heX] at hdX
  rcases Nat.eq_zero_or_eq_succ_pred (d (adjoinElement K g)) with h0 | h0
  · rw [h0] at hdY
    exact h1.1 hdY h2
  · rw [h0] at hdX hdY
    obtain ⟨a'⟩ := nonempty_equiv_int hdX
    obtain ⟨b'⟩ := nonempty_equiv_int hdY
    exact hu _ hdX hdY a' b' ((h1.2 _ hdX hdY a' b').mp h2)

/-- An integer is a unit if it is prime to all prime numbers. -/
private theorem isUnit_of_forall_prime {z : ℤ} (h : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ z) :
    IsUnit z := by
  rw [Int.isUnit_iff_natAbs_eq, Nat.eq_one_iff_not_exists_prime_dvd]
  exact fun p hp hd => h p hp (Int.natCast_dvd.mpr hd)

omit [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] in
private theorem DegreeAt.not_dvd {f : GMap T X Y} {K : Subgroup T} (h : DegreeAt IsUnit f K)
    {p : ℕ} (hp : p.Prime) : DegreeAt (fun z => ¬ (p : ℤ) ∣ z) f K := fun n hX hY a b hd =>
  (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_unit hd (h n hX hY a b))

/-- **Degrees of maps between tame spheres of a torus** with the same dimension function. If the
degree on the stationary sets is one or minus one, then so are the degrees on the fixed sets of all
closed subgroups. -/
theorem IsTameSphere.isUnit_degreeAt (e : T ≃ₜ* (Fin k → Circle)) (hX : IsTameSphere T X d)
    (hY : IsTameSphere T Y d) (f : GMap T X Y) (h : DegreeAt IsUnit f ⊤) (K : Subgroup T)
    (hK : IsClosed (K : Set T)) : DegreeAt IsUnit f K := fun n hKX hKY a b =>
  isUnit_of_forall_prime fun _ hp =>
    hX.not_dvd_degreeAt e hY f hp (C := fun K => IsClosed (K : Set T)) (fun _ h => ⟨h, rfl⟩)
      (fun K _ m hK hg => isClosed_adjoinElement hK (pow_pos hp.pos m) (hg ▸ K.one_mem))
      (h.not_dvd hp) K hK n hKX hKY a b

/-- **Maps whose degree on the stationary sets is one or minus one** (T. tom Dieck, *Transformation
Groups*, III (4.45), Exercise 5). If the dimension functions of two tame spheres of a torus agree on
the finite `p`-groups for all primes `p`, then the degree of the map is one or minus one, if this
holds for the map of the stationary sets. -/
theorem IsTameSphere.isUnit_degree [T2Space T] (e : T ≃ₜ* (Fin k → Circle))
    (hX : IsTameSphere T X d) (hY : IsTameSphere T Y d') (f : GMap T X Y)
    (hd : ∀ (p : ℕ) (H : Subgroup T), p.Prime → Finite H → IsPGroup p H → d H = d' H)
    (h : DegreeAt IsUnit f ⊤) {n : ℕ} (hX' : HasIndex X (n + 1)) (hY' : HasIndex Y (n + 1))
    (a : ConeOrientation X (n + 1)) (b : ConeOrientation Y (n + 1)) :
    IsUnit (coneDegree a b f.1) := by
  refine isUnit_of_forall_prime fun p hp hdvd => ?_
  have : Fact p.Prime := ⟨hp⟩
  have h1 := hX.not_dvd_degreeAt e hY f hp (C := fun K => Finite K ∧ IsPGroup p K)
    (fun K h => ⟨have := h.1; (Set.toFinite (K : Set T)).isClosed, hd p K hp h.1 h.2⟩)
    (fun K g m hK hg => by
      have hz : IsPGroup p (Subgroup.zpowers g) := by
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hg)
        exact IsPGroup.of_card ((Nat.card_zpowers g).trans hj)
      have hf : Finite (Subgroup.zpowers g) :=
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, pow_pos hp.pos m, hg⟩).finite_zpowers
      have := hK.1
      refine ⟨?_, hK.2.to_sup_of_normal_right hz⟩
      have h2 : ((adjoinElement K g : Subgroup T) : Set T).Finite := by
        rw [Subgroup.mul_normal]
        exact (Set.toFinite (K : Set T)).mul (Set.toFinite _)
      exact h2.to_subtype) (h.not_dvd hp) ⊥ ⟨inferInstance, IsPGroup.of_bot⟩
  have hbot (Z : Type) [MulAction T Z] (z : Z) : z ∈ fixedPoints (⊥ : Subgroup T) Z := fun g => by
    obtain ⟨g, rfl⟩ := g
    exact one_smul T z
  let eX : X ≃ₜ fixedPoints (⊥ : Subgroup T) X :=
    { toFun := fun x => ⟨x, hbot X x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eY : Y ≃ₜ fixedPoints (⊥ : Subgroup T) Y :=
    { toFun := fun x => ⟨x, hbot Y x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 := h1 n ⟨eX.symm.toHomotopyEquiv.trans hX'.some⟩ ⟨eY.symm.toHomotopyEquiv.trans hY'.some⟩
    (a.push eX.toHomotopyEquiv) (b.push eY.toHomotopyEquiv)
  have h3 : (fixedPointsMap f.1 f.2 (⊥ : Subgroup T)).comp eX.toHomotopyEquiv.toFun =
      eY.toHomotopyEquiv.toFun.comp f.1 := rfl
  have h4 := congrArg (coneDegree a (b.push eY.toHomotopyEquiv)) h3
  rw [coneDegree_comp a (a.push eX.toHomotopyEquiv), coneDegree_comp a b, a.coneDegree_push,
    b.coneDegree_push, mul_one, one_mul] at h4
  exact h2 (h4 ▸ hdvd)

/-- **Equivalences of tame spheres.** A `T`-map between tame spheres with the same dimension
function is a `T`-homotopy equivalence if its degree on the stationary sets is one or minus one. -/
theorem IsTameSphere.exists_inverse (e : T ≃ₜ* (Fin k → Circle)) (hX : IsTameSphere T X d)
    (hY : IsTameSphere T Y d) (f : GMap T X Y) (h : DegreeAt IsUnit f ⊤) :
    ∃ g : GMap T Y X, IsGHomotopic T (g.1.comp f.1) (ContinuousMap.id X) ∧
      IsGHomotopic T (f.1.comp g.1) (ContinuousMap.id Y) := by
  have := hX.continuous
  have := hY.continuous
  refine hX.lifts.exists_inverse hY.lifts f fun H hH => ?_
  have hdX := hX.spheres _ hH
  have hdY := hY.spheres _ hH
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h0 | h0
  · rw [h0] at hdX hdY
    let e := hdX.some.trans hdY.some.symm
    have he : e.toFun = fixedSetMap f.1 f.2 H :=
      ContinuousMap.ext fun x => (empty_model.false (hdX.some x)).elim
    exact he ▸ e.isWeakHomotopyEquivalence
  · rw [h0] at hdX hdY
    obtain ⟨a⟩ := nonempty_equiv_int hdX
    obtain ⟨b⟩ := nonempty_equiv_int hdY
    exact isWeakHomotopyEquivalence_of_isUnit hdX hdY a b _
      (hX.isUnit_degreeAt e hY f h H hH _ hdX hdY a b)

end TopComb.TorusRep
