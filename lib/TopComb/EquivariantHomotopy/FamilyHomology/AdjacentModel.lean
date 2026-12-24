module

public import TopComb.EquivariantHomotopy.FamilyHomology.AdjacentNumerable
public import TopComb.EquivariantHomotopy.FamilyHomology.UnionPushout

/-!
# The classifying space `(G ×_N EW) * E𝔉₂` for adjacent families

Let `H` be a closed subgroup of the compact Lie group `G` with normalizer `N`, and `W = N/H`. Let
`𝔉₁ ⊇ 𝔉₂` be sets of subgroups such that `𝔉₁` contains the closed subgroups of the conjugates of
`H` and the elements of `𝔉₁` which are not in `𝔉₂` are conjugate to `H`. If `B` is a classifying
space for `𝔉₂`, then the join `(G ×_N EW) * B` is a classifying space for `𝔉₁`
(`isFamilyClassifying_join_twistedProduct`). Compare T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), (II.7.2) and (II.7.8), Exercise 3.

The proof: let `J = G/H * G/H * ⋯`. The space `J * B` is `K`-contractible for all `K ∈ 𝔉₁`, and
`(G ×_N EW) * B` is a retract up to `G`-homotopy of `J * B`. The map from `J * B` is obtained from
`exists_map_milnorJoin_quotient`.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

open MilnorJoinPair (pair continuous_pair ext')

universe u

section General

variable {G : Type*} [Group G]

/-- If `Y` is a retract of `Z` up to `G`-homotopy and `Z` is `K`-contractible, then `Y` is
`K`-contractible. -/
theorem SubgroupContractible.of_homotopyRetract {K : Subgroup G} {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] (hZ : SubgroupContractible K Z)
    (i : EquivariantMap G Y Z) (q : EquivariantMap G Z Y)
    (h : EquivariantHomotopic (q.comp i) (EquivariantMap.id G Y)) : SubgroupContractible K Y := by
  obtain ⟨F⟩ := h.symm
  obtain ⟨z₀, k, hk, hk0, hk1⟩ := hZ
  refine SubgroupContractible.trans (m := fun y => q (i y)) (y₀ := q z₀) F.toContinuousMap
    ⟨fun p => q (k (p.1, i p.2)), by fun_prop⟩ (fun t a _ y => F.map_smul t a y)
    (fun t a ha y => ?_) (fun y => F.apply_zero y) (fun y => F.apply_one y)
    (fun y => congrArg q (hk0 _)) fun y => congrArg q (hk1 _)
  change q (k (t, i (a • y))) = a • q (k (t, i y))
  rw [i.map_smul, hk t a ha, q.map_smul]

/-- The inclusion of `L` as the first factor of the join `L * L * ⋯`. -/
def milnorJoinVertex (L : Type*) [TopologicalSpace L] [MulAction G L] :
    EquivariantMap G L (MilnorJoin L) :=
  ⟨⟨fun x =>
    { weight := fun n => if n = 0 then 1 else 0
      nonneg := fun n => by split_ifs <;> norm_num
      finite := (Set.finite_singleton 0).subset fun n hn => by_contra fun h => hn (ite_eq_right h)
      sum := hasSum_ite_eq 0 1
      label := fun _ _ => x }, MilnorJoin.continuous (fun _ => continuous_const)
        fun _ => continuous_subtype_val⟩, fun _ _ => MilnorJoin.ext (fun _ => rfl) fun _ _ _ => rfl⟩

/-- The inclusion of `X` in the join `X * Y`. -/
def joinInclLeft (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
    [MulAction G Y] : EquivariantMap G X (MilnorJoinPair X Y) :=
  ⟨⟨fun x => pair 0 le_rfl zero_le_one (fun _ => x) fun h => absurd h (lt_irrefl _),
    continuous_pair continuous_const continuous_subtype_val
      (continuous_iff_continuousAt.2 fun z => absurd z.2 (lt_irrefl _))⟩,
    fun _ _ => ext' rfl (fun _ _ => rfl) fun h => absurd h (lt_irrefl _)⟩

/-- The map `f * id : X * Y → X' * Y` induced by a `G`-map `f : X → X'`. -/
def joinMapLeft {X X' : Type*} (Y : Type*) [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [MulAction G X] [MulAction G X'] [MulAction G Y]
    (f : EquivariantMap G X X') : EquivariantMap G (MilnorJoinPair X Y) (MilnorJoinPair X' Y) :=
  ⟨⟨fun z => pair (z.weight true) (z.nonneg true) (z.weight_le_one true) (fun h => f (z.fst h))
    z.snd, continuous_pair (IndexedMilnorJoin.continuous_weight true)
      (f.continuous.comp MilnorJoinPair.continuous_fst) MilnorJoinPair.continuous_snd⟩,
    fun g z => ext' rfl (fun h _ => f.map_smul g (z.fst h)) fun _ _ => rfl⟩

end General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G}

local notation "𝒩" => Subgroup.normalizer (H : Set G)
local notation "EW" => MilnorJoin (NormalizerQuotient H)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem smul_weylJoinIncl_smul (g : G) (n : 𝒩) (m : EW) :
    g • weylJoinIncl (n • m) = (g * n) • weylJoinIncl m :=
  (congrArg (g • ·) (weylJoinIncl_smul n m)).trans (mul_smul g (n : G) _).symm

/-- The map `G ×_N EW → G/H * G/H * ⋯`, `[g, m] ↦ g m`. -/
def twistedJoinFun : TwistedProduct 𝒩 EW → MilnorJoin (G ⧸ H) :=
  TwistedProduct.lift (fun g m => g • weylJoinIncl m)
    fun g n m => (smul_weylJoinIncl_smul g n m).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem twistedJoinFun_mk (g : G) (m : EW) :
    twistedJoinFun (TwistedProduct.mk g m) = g • weylJoinIncl m :=
  TwistedProduct.lift_mk _ _ _ _

/-- The `G`-map `G ×_N EW → G/H * G/H * ⋯`, `[g, m] ↦ g m`. -/
def twistedJoinMap : EquivariantMap G (TwistedProduct 𝒩 EW) (MilnorJoin (G ⧸ H)) :=
  ⟨⟨twistedJoinFun,
    TwistedProduct.continuous_lift (show Continuous fun p : G × EW => p.1 • weylJoinIncl p.2 from
      continuous_fst.smul (continuous_weylJoinIncl.comp continuous_snd))⟩, fun a x => by
      induction x using TwistedProduct.ind with
      | _ g m =>
        change twistedJoinFun (a • TwistedProduct.mk g m) = a • twistedJoinFun _
        rw [TwistedProduct.smul_mk, twistedJoinFun_mk, twistedJoinFun_mk, mul_smul]⟩

omit [CompactSpace G] in
theorem twistedJoinMap_mk (g : G) (m : EW) :
    twistedJoinMap (TwistedProduct.mk g m) = g • weylJoinIncl m :=
  twistedJoinFun_mk g m

omit [CompactSpace G] in
/-- The `G`-homotopy of `G ×_N EW` induced by a `W`-homotopy of `EW`. -/
theorem exists_twistedProduct_homotopy (F : C(I × EW, EW))
    (hF : ∀ t (w : NormalizerQuotient H) m, F (t, w • m) = w • F (t, m)) :
    ∃ κ : C(I × TwistedProduct 𝒩 EW, TwistedProduct 𝒩 EW),
      (∀ t (g : G) x, κ (t, g • x) = g • κ (t, x)) ∧
        ∀ t g m, κ (t, TwistedProduct.mk g m) = TwistedProduct.mk g (F (t, m)) := by
  let f (t : I) : TwistedProduct 𝒩 EW → TwistedProduct 𝒩 EW :=
    TwistedProduct.lift (fun g m => TwistedProduct.mk g (F (t, m))) fun g n m =>
      (TwistedProduct.mk_mul_smul g n _).trans (congrArg (TwistedProduct.mk g) (hF t n m).symm)
  have hf (t : I) (g : G) (m : EW) :
      f t (TwistedProduct.mk g m) = TwistedProduct.mk g (F (t, m)) := TwistedProduct.lift_mk _ _ _ _
  refine ⟨⟨fun p => f p.1 p.2, ?_⟩, fun t g x => ?_, hf⟩
  · refine (IsOpenQuotientMap.id.prodMap
      TwistedProduct.isOpenQuotientMap_mk').isQuotientMap.continuous_iff.2 ?_
    refine Continuous.congr (f := fun p : I × G × EW => TwistedProduct.mk' (p.2.1, F (p.1, p.2.2)))
      (TwistedProduct.continuous_mk'.comp (by fun_prop)) fun p => (hf p.1 p.2.1 p.2.2).symm
  · induction x using TwistedProduct.ind with
    | _ a m =>
      change f t (g • TwistedProduct.mk a m) = g • f t (TwistedProduct.mk a m)
      rw [TwistedProduct.smul_mk, hf, hf, TwistedProduct.smul_mk]

/-- **The model `(G ×_N EW) * E𝔉₂` for `E𝔉₁`.** Let `H` be a closed subgroup of the compact Lie
group `G` with normalizer `N`, and `W = N/H`. Let `𝔉₁ ⊇ 𝔉₂` be sets of subgroups such that `𝔉₁`
contains the closed subgroups of the conjugates of `H`, and such that every element of `𝔉₁` belongs
to `𝔉₂` or is conjugate to `H`. If `B` is a classifying space for `𝔉₂`, then `(G ×_N EW) * B` is a
classifying space for `𝔉₁`. -/
theorem isFamilyClassifying_join_twistedProduct (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {𝔉₁ 𝔉₂ : Set (Subgroup G)}
    (hsub : ∀ K : Subgroup G, IsClosed (K : Set G) → ∀ g, K ≤ conjPreimage g H → K ∈ 𝔉₁)
    (hadj : ∀ K ∈ 𝔉₁, K ∈ 𝔉₂ ∨ ∃ g, K = conjPreimage g H) (hle : 𝔉₂ ⊆ 𝔉₁) {B : Type u}
    [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] (hB : IsFamilyClassifying 𝔉₂ B) :
    IsFamilyClassifying 𝔉₁ (MilnorJoinPair (TwistedProduct 𝒩 EW) B) := by
  let ι := joinInclLeft (G := G) (TwistedProduct 𝒩 EW) B
  have hY₂ : ∀ K ∈ 𝔉₂, SubgroupContractible K (MilnorJoinPair (TwistedProduct 𝒩 EW) B) :=
    fun K hK => (hB.subgroupContractible hK).join_right
  have hnum : IsFamilyNumerable 𝔉₁ (MilnorJoinPair (TwistedProduct 𝒩 EW) B) :=
    ((isFamilyNumerable_milnorJoin_quotient hG hH hsub).comap twistedJoinMap).joinPair
      (hB.isFamilyNumerable.mono hle)
  refine (isFamilyClassifying_iff_contractible hnum).2 fun K hK => ?_
  -- the map `q : J * B → (G ×_N EW) * B`
  obtain ⟨q₁, φ, hq₁⟩ := exists_map_milnorJoin_quotient hG hH hsub hadj hB hY₂ ι
  have : Nonempty (MilnorJoinPair (TwistedProduct 𝒩 EW) B) :=
    ⟨ι (TwistedProduct.mk 1 (milnorJoinVertex (G := NormalizerQuotient H) _ 1))⟩
  obtain ⟨Φ⟩ := exists_parametricContraction hY₂ hB.isFamilyNumerable
  let u : C(MilnorJoinPair (MilnorJoin (G ⧸ H)) B, ℝ) :=
    ⟨fun z => min 1 (2 * (1 - z.weight true)), continuous_const.min (continuous_const.mul
      (continuous_const.sub (IndexedMilnorJoin.continuous_weight true)))⟩
  have hu1 (z) (h : u z < 1) : 0 < z.weight true := by
    have h1 : 2 * (1 - z.weight true) < 1 := (min_lt_iff.1 h).resolve_left (lt_irrefl _)
    linarith
  have hu0 (z) (h : 0 < u z) : 0 < 1 - z.weight true := by
    have h1 : 0 < 2 * (1 - z.weight true) := (lt_min_iff.1 h).2
    linarith
  obtain ⟨q, hq⟩ := Φ.exists_extension u (fun _ _ => rfl) (fun z h => z.snd (hu1 z h))
    (MilnorJoinPair.continuous_snd.comp (continuous_subtype_val.subtype_mk fun z => hu1 z.1 z.2))
    (fun _ _ _ _ => rfl)
    (fun z h => q₁ (z.fst (hu0 z h)))
    (q₁.continuous.comp (MilnorJoinPair.continuous_fst.comp
      (continuous_subtype_val.subtype_mk fun z => hu0 z.1 z.2)))
    fun g z _ h' => q₁.map_smul g (z.fst (hu0 z h'))
  -- the homotopy on `G ×_N EW`
  obtain ⟨F⟩ := equivariantHomotopic_of_milnorJoin φ (EquivariantMap.id (NormalizerQuotient H) EW)
  obtain ⟨κ, hκG, hκ⟩ := exists_twistedProduct_homotopy F.toContinuousMap F.map_smul
  have h0 (x : TwistedProduct 𝒩 EW) : q₁ (twistedJoinMap x) = ι (κ (0, x)) := by
    induction x using TwistedProduct.ind with
    | _ g m =>
      rw [twistedJoinMap_mk, q₁.map_smul, hq₁, ← ι.map_smul, TwistedProduct.smul_mk, mul_one, hκ]
      exact congrArg (fun m => ι (TwistedProduct.mk g m)) (F.apply_zero m).symm
  have h1 (x : TwistedProduct 𝒩 EW) : κ (1, x) = x := by
    induction x using TwistedProduct.ind with
    | _ g m =>
      rw [hκ]
      exact congrArg (TwistedProduct.mk g) (F.apply_one m)
  have hqi : EquivariantHomotopic (q.comp (joinMapLeft B twistedJoinMap))
      (EquivariantMap.id G (MilnorJoinPair (TwistedProduct 𝒩 EW) B)) := by
    refine Φ.homotopic_of_homotopic_on_left _ _ (ι.toContinuousMap.comp κ)
      (fun a t x => (congrArg ι (hκG t a x)).trans (ι.map_smul a _)) (fun z hz => ?_) fun z hz => ?_
    · have h2 : u (joinMapLeft B twistedJoinMap z) = 1 := by
        change min 1 (2 * (1 - z.weight true)) = 1
        rw [hz]
        norm_num
      exact (hq _ h2).trans (h0 _)
    · refine Eq.trans ?_ (congrArg ι (h1 _)).symm
      exact ext' hz (fun _ _ => rfl) fun h => absurd hz h.ne'
  -- contractibility of `J * B`
  refine SubgroupContractible.of_homotopyRetract ?_ _ q hqi
  rcases hadj K hK with hK | ⟨g, rfl⟩
  · exact (hB.subgroupContractible hK).join_right
  · let c : EquivariantMap G (G ⧸ conjPreimage g H) (G ⧸ H) :=
      ⟨⟨Quotient.lift (fun x : G => ((x * g⁻¹ : G) : G ⧸ H)) fun a b hab => QuotientGroup.eq.2 (by
          have h2 := mem_conjPreimage.1 (QuotientGroup.leftRel_apply.1 hab)
          simpa [mul_assoc] using h2),
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
          (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))⟩, fun a x => by
            induction x using QuotientGroup.induction_on with
            | H x => exact congrArg QuotientGroup.mk (mul_assoc a x g⁻¹)⟩
    exact (subgroupContractible_milnorJoin ((milnorJoinVertex (G ⧸ H)).comp c)).join_left

end TopComb
