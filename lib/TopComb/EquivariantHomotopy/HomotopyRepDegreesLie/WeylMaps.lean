module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.ModelMaps
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.NormalizerLifting

/-!
# Weyl group maps between fixed sets with prescribed values on the larger fixed sets

Let `G` be a compact Lie group, `T` a `G`-space with a cell model, and `K` a closed subgroup with
finite `WK` such that `d(L) < d(K)` for all groups `L` larger than `K`. Denote by `T^{>K}` the set
of the points of `T^K` with isotropy group different from `K`.

The `WK`-space `T^K` is `WK`-homotopy equivalent to a complex `Z` of the finite group `WK`. This
file compares maps defined on `Z` with maps on `T^K`. A `WK`-map on `Z` is controlled by the finite
group `WK`, hence only on the points of `T^K` with a nontrivial isotropy group in `WK`, whereas the
extension of maps from `T^K` to `T` requires prescribed values on all of `T^{>K}`. The two sets are
different in general: `K` can be its own normalizer in a larger isotropy group `L`.

* `TopComb.HomotopyRep.CellModel.exists_homotopic_weylMap`: homotopy extension for
  `(T^K, T^{>K})`;
* `TopComb.HomotopyRep.CellModel.exists_weylMap`: if a `WK`-map `v : T^K → Y^K` is related to
  `f^K` by a `WK`-homotopy on the points with nontrivial isotropy group in `WK`, then `v` is
  `WK`-homotopic to a map which agrees with `f^K` on `T^{>K}`. The fixed sets `T^L`, `L > K`, have
  smaller dimension than the homotopy sphere `Y^K`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb

open HomotopySphere

/-- If a group acts trivially on `Y` and `Z`, the map on the fixed sets has the disk lifting
property if the map itself has it. -/
theorem HasDiskLifting.fixedSetMap_of_trivial {G Y Z : Type*} [Group G] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] {f : C(Y, Z)}
    (hfG : ∀ (g : G) y, f (g • y) = g • f y) {K : Subgroup G} (hY : ∀ k ∈ K, ∀ y : Y, k • y = y)
    (hZ : ∀ k ∈ K, ∀ z : Z, k • z = z) {q : ℕ} (hf : HasDiskLifting f q) :
    HasDiskLifting (fixedSetMap f hfG K) q := by
  intro a b hab
  obtain ⟨a', ha', L, h0, h1, h2⟩ := hf ⟨fun x => a x, by fun_prop⟩ ⟨fun x => b x, by fun_prop⟩
    fun x => congrArg Subtype.val (hab x)
  exact ⟨⟨fun x => ⟨a' x, fun k => hY k k.2 _⟩, by fun_prop⟩, fun x => Subtype.ext (ha' x),
    ⟨fun p => ⟨L p, fun k => hZ k k.2 _⟩, by fun_prop⟩, fun x => Subtype.ext (h0 x),
    fun x => Subtype.ext (h1 x), fun t x => Subtype.ext (h2 t x)⟩

namespace HomotopyRep

variable {G : Type} [Group G] {T V : Type} [TopologicalSpace T] [MulAction G T]
  [TopologicalSpace V] {K : Subgroup G}

section Extend

/-- A map on `I × T^K` as a map on `I × T`, with a constant value elsewhere. -/
def extendFixed (v₀ : V) (F : I × fixedPoints K T → V) (p : I × T) : V :=
  open Classical in if h : p.2 ∈ fixedPoints K T then F (p.1, ⟨p.2, h⟩) else v₀

omit [TopologicalSpace T] [TopologicalSpace V] in
/-- The values on `I × T^K`. -/
theorem extendFixed_apply (v₀ : V) (F : I × fixedPoints K T → V) (t : I) {x : T}
    (hx : x ∈ fixedPoints K T) : extendFixed v₀ F (t, x) = F (t, ⟨x, hx⟩) := dite_eq_left hx

/-- The extended map is continuous on `I × T^K`. -/
theorem continuousOn_extendFixed (v₀ : V) {F : I × fixedPoints K T → V} (hF : Continuous F) :
    ContinuousOn (extendFixed v₀ F) (univ ×ˢ fixedPoints K T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hF.comp (by fun_prop :
    Continuous fun p : (univ ×ˢ fixedPoints K T : Set (I × T)) =>
      (p.1.1, (⟨p.1.2, p.2.2⟩ : fixedPoints K T)))).congr fun p => ?_
  exact (extendFixed_apply v₀ F p.1.1 p.2.2).symm

end Extend

/-- The action of the normalizer `NK` on a space with an action of `WK`. -/
abbrev normalizerAction (K : Subgroup G) (V : Type) [MulAction (NormalizerQuotient K) V] :
    MulAction (Subgroup.normalizer (K : Set G)) V :=
  .compHom V (QuotientGroup.mk' _ : _ →* NormalizerQuotient K)

variable [TopologicalSpace G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {d : Subgroup G → ℕ} (M : CellModel G T d) (hK : IsClosed (K : Set G))
  [MulAction (NormalizerQuotient K) V] [ContinuousSMul (NormalizerQuotient K) V]

include hG M hK

/-- **Homotopy extension for `(T^K, T^{>K})`** and `WK`-maps. -/
theorem CellModel.exists_homotopic_weylMap (u : GMap (NormalizerQuotient K) (fixedPoints K T) V)
    (h : I × T → V) (hc : ContinuousOn h (univ ×ˢ fixedAbove K T))
    (hh : ∀ (n : Subgroup.normalizer (K : Set G)) t, ∀ x ∈ fixedAbove K T,
      h (t, (n : G) • x) = (n : NormalizerQuotient K) • h (t, x))
    (h0 : ∀ x : fixedPoints K T, (x : T) ∈ fixedAbove K T → h (0, x) = u.1 x) :
    ∃ v : GMap (NormalizerQuotient K) (fixedPoints K T) V,
      IsGHomotopic (NormalizerQuotient K) u.1 v.1 ∧
        ∀ x : fixedPoints K T, (x : T) ∈ fixedAbove K T → v.1 x = h (1, x) := by
  classical
  by_cases hV : Nonempty (fixedPoints K T)
  swap
  · rw [not_nonempty_iff] at hV
    exact ⟨u, .refl _, fun x => isEmptyElim x⟩
  let v₀ : V := u.1 hV.some
  have := hG.isTopologicalGroup
  have hT := M.spherical
  have := hT.continuous
  have := hT.t2
  let _ := normalizerAction K V
  have hNV : ContinuousSMul (Subgroup.normalizer (K : Set G)) V :=
    ⟨(continuous_quotient_mk'.comp continuous_fst).smul continuous_snd⟩
  have hKc : IsClosed (fixedPoints K T) := hT.isClosed_fixedPoints K
  have hAc : IsClosed (fixedAbove K T) :=
    isClosed_fixedAbove_of_hom hG M.isLie M.continuous_hom M.smul_eq M.complex hK
  have hsm (n : Subgroup.normalizer (K : Set G)) (x : T) (hx : x ∈ fixedPoints K T) :
      (n : G) • x ∈ fixedPoints K T := ((n : NormalizerQuotient K) • (⟨x, hx⟩ : fixedPoints K T)).2
  let u' : I × T → V := extendFixed v₀ fun p => u.1 p.2
  let k : I × T → V := fun p => if p.2 ∈ fixedAbove K T then h p else u' p
  have huv (t : I) {x : T} (hx : x ∈ fixedPoints K T) : u' (t, x) = u.1 ⟨x, hx⟩ :=
    extendFixed_apply v₀ _ t hx
  have hku (x : T) (hx : x ∈ fixedPoints K T) : k (0, x) = u' (0, x) := by
    change (if _ then _ else _) = _
    split_ifs with hxA
    · exact (h0 ⟨x, hx⟩ hxA).trans (huv 0 hx).symm
    · rfl
  have hu' := continuousOn_extendFixed (K := K) (T := T) v₀ (F := fun p => u.1 p.2) (by fun_prop)
  have hkc : ContinuousOn k ({0} ×ˢ fixedPoints K T ∪ univ ×ˢ fixedAbove K T) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod hKc)
      (isClosed_univ.prod hAc)
    · exact (hu'.mono (prod_mono (subset_univ _) subset_rfl)).congr fun p hp => by
        obtain ⟨t, x⟩ := p
        obtain ⟨rfl : t = 0, hx⟩ := hp
        exact hku x hx
    · exact hc.congr fun p hp => ite_eq_left hp.2
  have hsa (n : Subgroup.normalizer (K : Set G)) (x : T) (hx : x ∈ fixedAbove K T) :
      (n : G) • x ∈ fixedAbove K T := by
    refine ⟨hsm n x hx.1, fun h => hx.2 ?_⟩
    rw [stabilizer_smul_eq_stabilizer_map_conj] at h
    exact Subgroup.map_injective (MulAut.conj (n : G)).injective
      (h.trans (map_conj_eq_of_mem_normalizer n.2).symm)
  have huG (n : Subgroup.normalizer (K : Set G)) (t : I) (x : T) (hx : x ∈ fixedPoints K T) :
      u' (t, (n : G) • x) = (n : NormalizerQuotient K) • u' (t, x) := by
    rw [huv t hx, huv t (hsm n x hx)]
    exact u.2 n ⟨x, hx⟩
  obtain ⟨H, L, h1, h2, h3, h4, h5, h6, h7⟩ := GCWComplex.hasExtensionLifting_fixedAbove hG M.isLie
    M.continuous_hom M.smul_eq M.complex M.skeletonLT_bound hK (Y := V) k hkc (fun n t x hx => by
      rcases hx with ⟨rfl : t = 0, hx⟩ | ⟨-, hx⟩
      · refine (hku _ (hsm n x hx)).trans ((huG n 0 x hx).trans ?_)
        exact congrArg _ (hku x hx).symm
      · exact (ite_eq_left (hsa n x hx)).trans ((hh n t x hx).trans
          (congrArg _ (ite_eq_left hx).symm)))
    (fun x => k (1, x)) (hkc.comp (by fun_prop) fun x hx => .inr ⟨mem_univ _, hx⟩)
    (fun n x hx => (ite_eq_left (hsa n x hx)).trans ((hh n 1 x hx).trans
      (congrArg _ (ite_eq_left hx).symm))) fun _ _ => rfl
  let v : GMap (NormalizerQuotient K) (fixedPoints K T) V :=
    ⟨⟨fun x => L x, continuousOn_iff_continuous_domRestrict.mp h4⟩, fun w x => by
      induction w using QuotientGroup.induction_on with | H n => exact h5 n x x.2⟩
  refine ⟨v, ⟨⟨fun p => H (p.1, p.2), h1.comp_continuous (by fun_prop) fun p =>
    ⟨mem_univ _, p.2.2⟩⟩, fun w t x => ?_, fun x => ?_, fun x => (h7 x x.2).symm⟩, fun x hx => ?_⟩
  · induction w using QuotientGroup.induction_on with | H n => exact h2 n t x x.2
  · exact (h3 (0, x) (.inl ⟨mem_singleton _, x.2⟩)).trans ((hku x x.2).trans (huv 0 x.2))
  · exact (h6 x hx).trans (ite_eq_left hx)

/-- **Comparison of `WK`-maps on `T^{>K}`.** Let `WK` be finite and let `V` be a `WK`-space which is
a homotopy sphere of dimension `d(K) - 1`, and assume `d(L) < d(K)` for the closed subgroups `L`
larger than `K`. Let `u, v : T^K → V` be `WK`-maps, and let `u'` be a `WK`-map which is
`WK`-homotopic to `u` and agrees with `v` on the points with nontrivial isotropy group in `WK`. Then
`v` is `WK`-homotopic to a map which agrees with `u` on `T^{>K}`. -/
theorem CellModel.exists_weylMap (hW : Finite (NormalizerQuotient K))
    (hlt : ∀ L : Subgroup G, IsClosed (L : Set G) → K < L → d L < d K) (hV : HasIndex V (d K))
    (u v u' : GMap (NormalizerQuotient K) (fixedPoints K T) V)
    (hu : IsGHomotopic (NormalizerQuotient K) u.1 u'.1)
    (hv : ∀ x : fixedPoints K T, stabilizer (NormalizerQuotient K) x ≠ ⊥ → v.1 x = u'.1 x) :
    ∃ w : GMap (NormalizerQuotient K) (fixedPoints K T) V,
      IsGHomotopic (NormalizerQuotient K) v.1 w.1 ∧
        ∀ x : fixedPoints K T, (x : T) ∈ fixedAbove K T → w.1 x = u.1 x := by
  classical
  by_cases hne : Nonempty (fixedPoints K T)
  swap
  · rw [not_nonempty_iff] at hne
    exact ⟨v, .refl _, fun x => isEmptyElim x⟩
  let v₀ : V := u.1 hne.some
  have := hG.isTopologicalGroup
  have hT := M.spherical
  have := hT.continuous
  have := hT.t2
  let _ := normalizerAction K V
  have hNV : ContinuousSMul (Subgroup.normalizer (K : Set G)) V :=
    ⟨(continuous_quotient_mk'.comp continuous_fst).smul continuous_snd⟩
  have hsm (n : Subgroup.normalizer (K : Set G)) (x : T) (hx : x ∈ fixedPoints K T) :
      (n : G) • x ∈ fixedPoints K T := ((n : NormalizerQuotient K) • (⟨x, hx⟩ : fixedPoints K T)).2
  have hKV (n) (hn : n ∈ K.subgroupOf (Subgroup.normalizer (K : Set G))) (y : V) : n • y = y := by
    change (n : NormalizerQuotient K) • y = y
    rw [(QuotientGroup.eq_one_iff n).mpr hn, one_smul]
  obtain ⟨S, hSG, hS0, hS1⟩ := hu
  -- the problem for the diagonal `V → V × V`
  let F : I × fixedPoints K T → V × V := fun p => (S p, v.1 p.2)
  let h : I × T → V × V := extendFixed (v₀, v₀) F
  let κ : I × T → V := extendFixed v₀ fun p => v.1 p.2
  have hhx (t : I) {x : T} (hx : x ∈ fixedPoints K T) : h (t, x) = (S (t, ⟨x, hx⟩), v.1 ⟨x, hx⟩) :=
    extendFixed_apply _ F t hx
  have hκx (t : I) {x : T} (hx : x ∈ fixedPoints K T) : κ (t, x) = v.1 ⟨x, hx⟩ :=
    extendFixed_apply _ _ t hx
  have hcA : fixedAbove K T ⊆ fixedPoints K T := fun x hx => hx.1
  have hcS : singularFixed T K ⊆ fixedPoints K T := fun x hx => hx.1
  have hsing (x : T) (hx : x ∈ singularFixed T K) :
      stabilizer (NormalizerQuotient K) (⟨x, hx.1⟩ : fixedPoints K T) ≠ ⊥ := fun h0 => hx.2 <| by
    rintro g ⟨hg, hgN⟩
    have h1 : ((⟨g, hgN⟩ : Subgroup.normalizer (K : Set G)) : NormalizerQuotient K) ∈
        stabilizer (NormalizerQuotient K) (⟨x, hx.1⟩ : fixedPoints K T) := Subtype.ext hg
    rw [h0, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at h1
    exact h1
  have hDx (n : Subgroup.normalizer (K : Set G)) (x : T) (hx : x ∈ fixedPoints K T) (t : I) :
      h (t, n • x) = n • h (t, x) := by
    refine (hhx t (hsm n x hx)).trans ?_
    rw [hhx t hx]
    exact Prod.ext (hSG n t ⟨x, hx⟩) (v.2 n ⟨x, hx⟩)
  obtain ⟨H, L, h1, h2, h3, h4, h5, h6, h7⟩ := GCWComplex.hasExtensionLifting_singular hG M.isLie
    M.continuous_hom M.smul_eq M.complex M.skeletonLT_bound hK hW
    ((ContinuousMap.id V).prodMk (.id V)) (fun _ _ => rfl) (fun n j L hLc hL hne => by
      obtain ⟨a, ha, hlt'⟩ := M.orbitBound n j L hne
      have h1 := hlt L hLc hL
      exact ⟨a, ha, fun q hq => (hV.hasDiskLifting_diag (by omega)).fixedSetMap_of_trivial _ hKV
        fun k hk z => Prod.ext (hKV k hk _) (hKV k hk _)⟩)
    h ((continuousOn_extendFixed _ (F := F) (by fun_prop)).mono (union_subset
      (prod_mono (subset_univ _) hcA) (prod_mono subset_rfl hcS)))
    (fun n t x hx => hDx n x (hx.elim (fun hx => hx.2.1) fun hx => hx.2.1) t)
    (fun x => κ (1, x)) ((continuousOn_extendFixed (K := K) (T := T) v₀ (F := fun p => v.1 p.2)
      (by fun_prop)).comp (by fun_prop) fun x hx => ⟨mem_univ _, hcS hx⟩)
    (fun n x hx => by
      refine (hκx 1 (hsm n x hx.1)).trans ?_
      rw [hκx 1 hx.1]
      exact v.2 n ⟨x, hx.1⟩) fun x hx => by
        rw [hhx 1 hx.1, hκx 1 hx.1]
        refine Prod.ext ?_ rfl
        exact (hv _ (hsing x hx)).trans (hS1 _).symm
  have h0 (x : T) (hx : x ∈ fixedAbove K T) : H (0, x) = (u.1 ⟨x, hx.1⟩, v.1 ⟨x, hx.1⟩) := by
    rw [h3 (0, x) (.inl ⟨mem_singleton _, hx⟩), hhx 0 hx.1, hS0]
  -- first homotopy: from `v` to `L`
  obtain ⟨w₁, hw₁, hw₁'⟩ := M.exists_homotopic_weylMap hG hK v (fun p => (H p).2)
    (continuous_snd.comp_continuousOn h1) (fun n t x hx => congrArg Prod.snd (h2 n t x hx))
    fun x hx => congrArg Prod.snd (h0 x hx)
  -- second homotopy: from `L` to `u`
  obtain ⟨w₂, hw₂, hw₂'⟩ := M.exists_homotopic_weylMap hG hK w₁
    (fun p => (H (unitInterval.symm p.1, p.2)).1)
    (continuous_fst.comp_continuousOn (h1.comp (by fun_prop) fun p hp => ⟨mem_univ _, hp.2⟩))
    (fun n t x hx => congrArg Prod.fst (h2 n _ x hx)) fun x hx => by
      rw [hw₁' x hx]
      change (H (unitInterval.symm 0, _)).1 = _
      rw [unitInterval.symm_zero, ← h7 x hx]
      rfl
  refine ⟨w₂, hw₁.trans hw₂, fun x hx => (hw₂' x hx).trans ?_⟩
  change (H (unitInterval.symm 1, _)).1 = _
  rw [unitInterval.symm_one, h0 x hx]

end HomotopyRep

end TopComb
