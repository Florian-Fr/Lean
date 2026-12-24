module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.WeylDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.WeylMaps
public import TopComb.GCW.HopfTheorem.DegreePullback
public import TopComb.GCW.HopfTheoremLie.Gluing

/-!
# Changing the degree at one isotropy group

Let `G` be a compact Lie group, `f : T → T'` a `G`-map between spaces with cell models with the same
dimension function `d`, and `K` a closed subgroup with finite `WK` such that `d(L) < d(K)` for the
groups `L` larger than `K`. Let `Φ` be an upper set of orbit types which contains the types larger
than `K`, but not the type of `K`.

* `TopComb.HomotopyRep.CellModel.exists_transfer`: let `Z` and `Z'` be complexes of the finite group
  `WK` which are `WK`-homotopy equivalent to `T^K` and `T'^K`. A `WK`-map `Z → Z'` which agrees with
  the map corresponding to `f^K` on the points with nontrivial isotropy group is given by a `G`-map
  `f' : T → T'` which agrees with `f` on the points with orbit type in `Φ`.
* `TopComb.HomotopyRep.CellModel.exists_degreeFunction_eq`: for `d(K) ≥ 2`, every integer congruent
  to `d(f^K)` modulo `|WK|` is the degree at `K` of a `G`-map which agrees with `f` on the points
  with orbit type in `Φ`. This is T. tom Dieck, *Transformation Groups*, II (4.11)(ii), for homotopy
  representations of compact Lie groups.
* `TopComb.HomotopyRep.CellModel.exists_isUnit_degreeFunction`: for `d(K) = 1`, a degree `±1` can be
  obtained.

The statements for finite groups are applied to `Z` and `Z'`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open ContinuousMap (HomotopyEquiv)
open TopComb.RelGCWComplex (isotropyIn)
open scoped unitInterval

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

/-! ### The statement for finite groups -/

section Finite

variable {G X Y : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

/-- **Theorem II (4.11)(ii)** for homotopy representations of finite groups with the same dimension
function and a group `H = Ĥ` with `n(H) ≥ 1`. -/
theorem Geometric.exists_degreeFunction_eq (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {H : Subgroup G} (h2 : 2 ≤ d H)
    (hlt : ∀ L, H < L → d L < d H) {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉)
    (hH𝔉 : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) (f : GMap G X Y) {k : ℤ}
    (hk : k ≡ degreeFunction oX oY f H [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, degreeFunction oX oY h H = k ∧
      ∀ x ∈ isotropyIn (X := X) 𝔉, h.1 x = f.1 x := by
  have hcX := hX.continuous
  have hcY := hY.continuous
  rcases Nat.eq_or_lt_of_le h2 with h2 | h2
  · exact exists_degreeFunction_eq_of_family_two hX hY oX oY h2.symm hlt h𝔉 hH𝔉 hH' f hk
  · have hiso : H ∈ isotropyTypes G X := by
      obtain ⟨x, hx⟩ := hX.exists_stabilizer_eq_dimHull (H := H) (by omega)
      have hg := (hX.isGreatest_dimHull H).1
      refine ⟨x, hx.trans ?_⟩
      by_contra hne
      exact (hlt _ (lt_of_le_of_ne hg.1 (Ne.symm hne))).ne hg.2
    exact exists_degreeFunction_eq_of_family hX hY oX oY hiso h2 hlt h𝔉 hH𝔉 hH' f hk

end Finite

/-! ### Families of subgroups given by orbit types -/

section Families

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The subgroups whose closure has a type in the set `Φ` of orbit types. -/
def closureFamily (Φ : Set (OrbitType G)) : Set (Subgroup G) :=
  {L | OrbitType.mk L.topologicalClosure ∈ Φ}

/-- A closed subgroup belongs to the family exactly if its type belongs to `Φ`. -/
theorem mem_closureFamily_iff {Φ : Set (OrbitType G)} {L : Subgroup G} (hL : IsClosed (L : Set G)) :
    L ∈ closureFamily Φ ↔ OrbitType.mk L ∈ Φ := by
  rw [closureFamily, mem_ofPred_eq,
    le_antisymm (L.topologicalClosure_minimal le_rfl hL) L.le_topologicalClosure]

/-- For an upper set `Φ` the subgroups whose closure has a type in `Φ` form a closed family. -/
theorem isClosedFamily_closureFamily {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ) :
    IsClosedFamily (closureFamily Φ) := by
  refine ⟨fun L hL g => ?_, fun L hL M hLM => hΦ (orbitType_mk_mono
    (L.topologicalClosure_minimal (hLM.trans M.le_topologicalClosure)
      M.isClosed_topologicalClosure)) hL⟩
  have h : (L.map (MulAut.conj g).toMonoidHom).topologicalClosure =
      L.topologicalClosure.map (MulAut.conj g).toMonoidHom := by
    refine SetLike.coe_injective ?_
    exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).image_closure (L : Set G) |>.symm
  change OrbitType.mk _ ∈ Φ
  rwa [h, ← orbitType_mk_eq_mk_iff.mpr ⟨g, rfl⟩]

end Families

/-! ### Transfer of maps from the finite group `WK` -/

section Transfer

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T T' : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace T'] [MulAction G T'] {d : Subgroup G → ℕ}
  (M : CellModel G T d) (hT' : SphericalSpace T' d) {K : Subgroup G} (hK : IsClosed (K : Set G))
  {Φ : Set (OrbitType G)} (hΦ : IsUpperSet Φ) (hKΦ : OrbitType.mk K ∉ Φ)
  (hΦK : ∀ L : Subgroup G, IsClosed (L : Set G) → K < L → OrbitType.mk L ∈ Φ)

include hG M hT' hΦ hKΦ hΦK

/-- **Extension of a map on `T^K`.** Let `w : T^K → T'^K` be a `WK`-map which agrees with `f^K` on
`T^{>K}`. There is a `G`-map which agrees with `w` on `T^K` and with `f` on the points with orbit
type in `Φ`. -/
theorem CellModel.exists_extension_of_weylMap (f : GMap G T T')
    (w : GMap (NormalizerQuotient K) (fixedPoints K T) (fixedPoints K T'))
    (hw : ∀ x : fixedPoints K T, (x : T) ∈ fixedAbove K T → w.1 x = (f.weyl K).1 x) :
    ∃ h : GMap G T T', h.weyl K = w ∧ ∀ x, orbitTypeOf G x ∈ Φ → h.1 x = f.1 x := by
  have := hG.isTopologicalGroup
  have hT := M.spherical
  have := hT.continuous
  have := hT.t2
  have := hT'.continuous
  let 𝔉 : Set (Subgroup G) := closureFamily Φ
  have h𝔉 : IsClosedFamily 𝔉 := isClosedFamily_closureFamily hΦ
  have hmem (x : T) : x ∈ isotropyIn (X := T) 𝔉 ↔ orbitTypeOf G x ∈ Φ :=
    mem_closureFamily_iff (hT.isClosed_stabilizer x)
  have hset : isotropyIn (X := T) 𝔉 = {x | orbitTypeOf G x ∈ Φ} := ext hmem
  have hK' (L : Subgroup G) (hL : K < L) : L ∈ 𝔉 := hΦK _ L.isClosed_topologicalClosure
    (hL.trans_le L.le_topologicalClosure)
  obtain ⟨F, hFc, hFG, hFf, hFw⟩ := exists_glue_fixedPoints_of_compact (T := Unit) h𝔉 hK'
    (hset ▸ isClosed_setOf_orbitTypeOf_mem hT.orbitTypes hΦ) (hT.isClosed_fixedPoints K)
    (fun p => f.1 p.2) (by fun_prop) (fun g _ x _ => f.2 g x) (w.1.comp ContinuousMap.snd)
    (fun n _ x => w.2 n x) fun _ x hx => (congrArg Subtype.val (hw x ⟨x.2, fun h => hKΦ (by
      have h1 := (hmem x).mp hx
      rwa [orbitTypeOf, h] at h1)⟩)).symm
  let Φ' : Set (OrbitType G) := Φ ∪ Ici (OrbitType.mk K)
  have hΦ' : IsUpperSet Φ' := hΦ.union (IsUpperSet.Ici _)
  have hsub (x : T) (hx : orbitTypeOf G x ∈ Φ') : x ∈ isotropyIn (X := T) (addClass 𝔉 K) := by
    rw [mem_isotropyIn_addClass_iff h𝔉 hK']
    refine hx.imp (hmem x).mpr fun h => ?_
    obtain ⟨g, hg⟩ := orbitType_mk_le_mk_iff.mp h
    refine ⟨g, fun k => ?_⟩
    have h1 : g * k * g⁻¹ ∈ stabilizer G x := hg ⟨k, k.2, rfl⟩
    have h2 : (g * k * g⁻¹) • x = x := h1
    rw [mul_smul, mul_smul] at h2
    exact smul_left_cancel g (h2.trans (smul_inv_smul g x).symm)
  obtain ⟨h, hh⟩ := M.exists_gmap_extension hG hT' hΦ' (fun x => F ((), x))
    (hFc.comp (by fun_prop) fun x hx => ⟨mem_univ _, hsub x hx⟩)
    fun g x hx => hFG g () x (hsub x hx)
  refine ⟨h, Subtype.ext (ContinuousMap.ext fun x => Subtype.ext ?_), fun x hx =>
    (hh x (.inl hx)).trans (hFf () x ((hmem x).mpr hx))⟩
  exact (hh x (.inr (orbitType_mk_mono fun k hk => x.2 ⟨k, hk⟩))).trans (hFw () x)

include hK

/-- **Transfer of maps from complexes of the finite group `WK`.** Let `d(L) < d(K)` for the groups
`L` larger than `K`. Let `e : T^K → Z` and `e' : T'^K → Z'` be `WK`-homotopy equivalences with
inverses `q` and `q'`, and let `h₀ : Z → Z'` be a `WK`-map which agrees with `e' f^K q` on the
points with nontrivial isotropy group. There is a `G`-map `h : T → T'` such that `h^K` is
`WK`-homotopic to `q' h₀ e`, and which agrees with `f` on the points with orbit type in `Φ`. -/
theorem CellModel.exists_transfer (hW : Finite (NormalizerQuotient K))
    (hlt : ∀ L : Subgroup G, IsClosed (L : Set G) → K < L → d L < d K) (f : GMap G T T')
    {Z Z' : Type} [TopologicalSpace Z] [MulAction (NormalizerQuotient K) Z] [TopologicalSpace Z']
    [MulAction (NormalizerQuotient K) Z']
    (e : GMap (NormalizerQuotient K) (fixedPoints K T) Z)
    (q : GMap (NormalizerQuotient K) Z (fixedPoints K T))
    (hqe : IsGHomotopic (NormalizerQuotient K) (q.comp e).1
      (GMap.id : GMap (NormalizerQuotient K) (fixedPoints K T) (fixedPoints K T)).1)
    (e' : GMap (NormalizerQuotient K) (fixedPoints K T') Z')
    (q' : GMap (NormalizerQuotient K) Z' (fixedPoints K T'))
    (hqe' : IsGHomotopic (NormalizerQuotient K) (q'.comp e').1
      (GMap.id : GMap (NormalizerQuotient K) (fixedPoints K T') (fixedPoints K T')).1)
    (h₀ : GMap (NormalizerQuotient K) Z Z')
    (hh₀ : ∀ z : Z, stabilizer (NormalizerQuotient K) z ≠ ⊥ →
      h₀.1 z = e'.1 ((f.weyl K).1 (q.1 z))) :
    ∃ h : GMap G T T',
      IsGHomotopic (NormalizerQuotient K) (h.weyl K).1 (q'.comp (h₀.comp e)).1 ∧
      ∀ x, orbitTypeOf G x ∈ Φ → h.1 x = f.1 x := by
  have := hG.isTopologicalGroup
  have := hT'.continuous
  have h1 : IsGHomotopic (NormalizerQuotient K) (f.weyl K).1
      (q'.comp ((e'.comp ((f.weyl K).comp q)).comp e)).1 :=
    ((hqe'.comp_right ((f.weyl K).comp (q.comp e))).trans (hqe.comp_left (f.weyl K))).symm
  obtain ⟨w, hw, hw'⟩ := M.exists_weylMap hG hK hW hlt (hT'.spheres K) (f.weyl K)
    (q'.comp (h₀.comp e)) (q'.comp ((e'.comp ((f.weyl K).comp q)).comp e)) h1 fun x hx =>
      congrArg q'.1 (hh₀ _ fun h => hx (le_bot_iff.mp (le_trans (fun g hg =>
        (e.2 g x).symm.trans (congrArg e.1 hg)) h.le)))
  obtain ⟨h, h2, h3⟩ := M.exists_extension_of_weylMap hG hT' hΦ hKΦ hΦK f w hw'
  exact ⟨h, h2 ▸ hw.symm, h3⟩

/-! ### Changing the degree at one isotropy group -/

variable (hK1 : ∀ L : Subgroup G, IsClosed (L : Set G) → K < L → d L < d K)
  (hW : Finite (NormalizerQuotient K)) (oT : RepOrientation T d) (oT' : RepOrientation T' d)

omit hT'
variable (M' : CellModel G T' d)

include M' hK1 hW

/-- The transfer in terms of degrees: there are homotopy representations `Z` and `Z'` of the finite
group `WK` with orientations, a `WK`-map `F : Z → Z'` and `s = ±1`, such that the degree of `F` is
`s d(f^K)`, and every `WK`-map `h₀` which agrees with `F` on the points with nontrivial isotropy
group is given by a `G`-map `h` which agrees with `f` on the points with orbit type in `Φ`, and has
the degree `s d(h₀)` at `K`. -/
theorem CellModel.exists_transfer_degree (f : GMap G T T') :
    ∃ (Z Z' : Type) (_ : TopologicalSpace Z) (_ : TopologicalSpace Z')
      (_ : MulAction (NormalizerQuotient K) Z) (_ : MulAction (NormalizerQuotient K) Z')
      (_ : Geometric Z (weylDimFunction d K)) (_ : Geometric Z' (weylDimFunction d K))
      (oZ : RepOrientation Z (weylDimFunction d K)) (oZ' : RepOrientation Z' (weylDimFunction d K))
      (F : GMap (NormalizerQuotient K) Z Z') (s : ℤ), IsUnit s ∧
        degreeFunction oZ oZ' F ⊥ = s * degreeFunction oT oT' f K ∧
        ∀ h₀ : GMap (NormalizerQuotient K) Z Z',
          (∀ z : Z, stabilizer (NormalizerQuotient K) z ≠ ⊥ → h₀.1 z = F.1 z) →
          ∃ h : GMap G T T', degreeFunction oT oT' h K = s * degreeFunction oZ oZ' h₀ ⊥ ∧
            ∀ x, orbitTypeOf G x ∈ Φ → h.1 x = f.1 x := by
  have := hG.isTopologicalGroup
  have := discreteTopology_normalizerQuotient hK
  obtain ⟨Z, i1, i2, hZ, e, q, hqe, heq⟩ := M.weyl K hK hW
  obtain ⟨Z', i1', i2', hZ', e', q', hqe', heq'⟩ := M'.weyl K hK hW
  obtain ⟨oZ⟩ := exists_repOrientation' hZ
  obtain ⟨oZ'⟩ := exists_repOrientation' hZ'
  have hu := isUnit_weylDegree oT oZ e q hqe heq ⊥
  have hu' := isUnit_weylDegree oT' oZ' e' q' hqe' heq' ⊥
  set u := weylDegree oT oZ e ⊥
  set u' := weylDegree oT' oZ' e' ⊥
  have h1 : u * u = 1 := Int.isUnit_mul_self hu
  have h1' : u' * u' = 1 := Int.isUnit_mul_self hu'
  have key (h : GMap G T T') (H : GMap (NormalizerQuotient K) Z Z')
      (hH : IsGHomotopic (NormalizerQuotient K) (H.comp e).1 (e'.comp (h.weyl K)).1) :
      degreeFunction oZ oZ' H ⊥ * u = u' * degreeFunction oT oT' h K := by
    have h2 := degreeFunction_mul_weylDegree oT oT' oZ oZ' h H e e' hH ⊥
    rwa [weylPreimage_trivial] at h2
  refine ⟨Z, Z', i1, i1', i2, i2', hZ, hZ', oZ, oZ', e'.comp ((f.weyl K).comp q), u * u',
    hu.mul hu', ?_, fun h₀ hh₀ => ?_⟩
  · have h2 := key f (e'.comp ((f.weyl K).comp q)) ((hqe.comp_left (f.weyl K)).comp_left e')
    linear_combination u * h2 - degreeFunction oZ oZ' (e'.comp ((f.weyl K).comp q)) ⊥ * h1
  · obtain ⟨h, hh, hf⟩ := M.exists_transfer hG M'.spherical hK hΦ hKΦ hΦK hW hK1 f e q hqe e' q'
      hqe' h₀ hh₀
    refine ⟨h, ?_, hf⟩
    have h2 := key h h₀ ((hh.comp_left e').trans (heq'.comp_right (h₀.comp e))).symm
    linear_combination -degreeFunction oT oT' h K * h1' - u' * h2

/-- **Changing the degree at one isotropy group** (T. tom Dieck, *Transformation Groups*,
II (4.11)(ii), for homotopy representations of compact Lie groups). Let `K` be a closed subgroup
with finite `WK` and `d(K) ≥ 2`, such that `d(L) < d(K)` for the closed groups `L` larger than `K`.
Every integer congruent to `d(f^K)` modulo `|WK|` is the degree at `K` of a `G`-map which agrees
with `f` on the points with orbit type in `Φ`. -/
theorem CellModel.exists_degreeFunction_eq (h2 : 2 ≤ d K) (f : GMap G T T') {k : ℤ}
    (hk : k ≡ degreeFunction oT oT' f K [ZMOD Nat.card (NormalizerQuotient K)]) :
    ∃ h : GMap G T T', degreeFunction oT oT' h K = k ∧
      ∀ x, orbitTypeOf G x ∈ Φ → h.1 x = f.1 x := by
  have := hG.isTopologicalGroup
  have := discreteTopology_normalizerQuotient hK
  obtain ⟨Z, Z', i1, i1', i2, i2', hZ, hZ', oZ, oZ', F, s, hs, hF, H⟩ :=
    M.exists_transfer_degree hG hK hΦ hKΦ hΦK hK1 hW oT oT' M' f
  have hb : weylDimFunction d K ⊥ = d K := congrArg d (weylPreimage_trivial K)
  obtain ⟨h₀, h3, h4⟩ := hZ.exists_degreeFunction_eq hZ' oZ oZ' (H := ⊥) (h2.trans hb.ge)
    (fun L hL => hb ▸ hK1 _ (isClosed_weylPreimage hK L) (lt_of_le_of_ne (le_weylPreimage K L)
      fun h => hL.ne (weylPreimage_injective K ((weylPreimage_trivial K).trans h))))
    (isClosedFamily_ne_bot (G := NormalizerQuotient K)) (fun h => h rfl) (fun L hL => hL.ne') F
    (k := s * k) (by rw [hF, card_normalizerQuotient_bot]; exact hk.mul_left s)
  obtain ⟨h, h5, h6⟩ := H h₀ h4
  exact ⟨h, by rw [h5, h3, ← mul_assoc, Int.isUnit_mul_self hs, one_mul], h6⟩

/-- For `d(K) = 1`, that is, if `T^K` consists of two points up to homotopy, there is a `G`-map with
degree one or minus one at `K`, which agrees with `f` on the points with orbit type in `Φ`. -/
theorem CellModel.exists_isUnit_degreeFunction (h2 : d K = 1) (f : GMap G T T') :
    ∃ h : GMap G T T', IsUnit (degreeFunction oT oT' h K) ∧
      ∀ x, orbitTypeOf G x ∈ Φ → h.1 x = f.1 x := by
  have := hG.isTopologicalGroup
  have := discreteTopology_normalizerQuotient hK
  obtain ⟨Z, Z', i1, i1', i2, i2', hZ, hZ', oZ, oZ', F, s, hs, hF, H⟩ :=
    M.exists_transfer_degree hG hK hΦ hKΦ hΦK hK1 hW oT oT' M' f
  have hb : weylDimFunction d K ⊥ = d K := congrArg d (weylPreimage_trivial K)
  obtain ⟨h₀, h3, h4⟩ := exists_degreeFunction_isUnit_of_family_one hZ hZ' oZ oZ' (H := ⊥)
    (hb.trans h2)
    (fun L hL => hb ▸ hK1 _ (isClosed_weylPreimage hK L) (lt_of_le_of_ne (le_weylPreimage K L)
      fun h => hL.ne (weylPreimage_injective K ((weylPreimage_trivial K).trans h))))
    (isClosedFamily_ne_bot (G := NormalizerQuotient K)) (fun h => h rfl) (fun L hL => hL.ne') F
  obtain ⟨h, h5, h6⟩ := H h₀ h4
  exact ⟨h, h5 ▸ hs.mul h3, h6⟩

end Transfer

end TopComb.HomotopyRep
