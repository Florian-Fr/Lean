module

public import TopComb.BurnsideRingLie.NormalExtensions
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.WeylMaps

/-!
# Extensions by tori and homotopies of maps on fixed sets

Let `G` be a compact Lie group and let `K ⊴ L` be closed subgroups such that `L/K` is a torus. The
isotropy groups `S` of `L` on the points of `T^K` outside `T^L` have infinite quotients `L/S`. If
`T` has a cell model with the dimension function `d` and `T'` has spherical fixed sets with the same
dimension function, it follows that the homotopy class of `f^K`, for a `G`-map `f : T → T'`, is
determined by the homotopy class of `f^L`.

* `TopComb.infinite_normalizerQuotient_of_torus`: the quotients of tori are infinite or trivial;
* `TopComb.HomotopyRep.CellModel.homotopic_of_isTorusExtension`: the statement on homotopies.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb

open HomotopySphere

/-! ### Subgroups of extensions by tori -/

section Groups

/-- Let `L → (S¹)ⁿ` be a surjective homomorphism and `S` a subgroup of `L` which contains the kernel
and is different from `L`. Then the group `NS/S` is infinite. -/
theorem infinite_normalizerQuotient_of_torus {L : Type*} [Group L] {n : ℕ}
    {π : L →* (Fin n → Circle)} (hπ : Function.Surjective π) {S : Subgroup L} (hS : π.ker ≤ S)
    (hne : S ≠ ⊤) : Infinite (NormalizerQuotient S) := by
  have hSn : S.Normal := by
    rw [← Subgroup.comap_map_eq_self hS]
    infer_instance
  rw [← not_finite_iff_infinite]
  intro hf
  refine hne (eq_top_iff.mpr fun x _ => ?_)
  let m := S.index
  have hm : m ≠ 0 := by
    have h1 : S.relIndex (Subgroup.normalizer (S : Set L)) ≠ 0 :=
      (Nat.card_pos (α := NormalizerQuotient S)).ne'
    rwa [Subgroup.normalizer_eq_top, Subgroup.relIndex_top_right] at h1
  obtain ⟨y, hy⟩ := hπ fun i => Circle.exp ((π x i : ℂ).arg / m)
  have h1 : π (y ^ m) = π x := by
    rw [map_pow, hy]
    funext i
    rw [Pi.pow_apply, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm),
      Circle.exp_arg]
  have h2 : y ^ m ∈ S := S.pow_index_mem y
  have h4 : (y ^ m)⁻¹ * x ∈ S := hS (by rw [MonoidHom.mem_ker, map_mul, map_inv, h1,
    inv_mul_cancel])
  simpa using mul_mem h2 h4

end Groups

/-- The diagonal of `Y` on the fixed sets of `S` has the disk lifting property in the dimensions `q`
with `q + 1 < n` if `Y^S` is a homotopy `(n - 1)`-sphere. -/
theorem HasDiskLifting.fixedSetMap_diag {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y]
    {S : Subgroup G} {n q : ℕ} (h : HasIndex (fixedPoints S Y) n) (hq : q + 1 < n) :
    HasDiskLifting (fixedSetMap ((ContinuousMap.id Y).prodMk (.id Y))
      (fun _ _ => rfl) S) q := by
  intro a b hab
  let b₁ : C(CubeDisk q, fixedPoints S Y) :=
    ⟨fun x => ⟨(b x).1.1, fun s => congrArg Prod.fst ((b x).2 s)⟩, by fun_prop⟩
  let b₂ : C(CubeDisk q, fixedPoints S Y) :=
    ⟨fun x => ⟨(b x).1.2, fun s => congrArg Prod.snd ((b x).2 s)⟩, by fun_prop⟩
  obtain ⟨a', ha', L, h0, h1, h2⟩ := h.hasDiskLifting_diag hq a (b₁.prodMk b₂) fun x =>
    Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) (hab x)))
      (Subtype.ext (congrArg (fun z => z.1.2) (hab x)))
  refine ⟨a', ha', ⟨fun p => ⟨((L p).1.1, (L p).2.1), fun s =>
    Prod.ext ((L p).1.2 s) ((L p).2.2 s)⟩, by fun_prop⟩, fun x => ?_, fun x => ?_, fun t x => ?_⟩
  · exact Subtype.ext (congrArg (fun z => (z.1.1, z.2.1)) (h0 x))
  · exact Subtype.ext (congrArg (fun z => (z.1.1, z.2.1)) (h1 x))
  · exact Subtype.ext (congrArg (fun z => (z.1.1, z.2.1)) (h2 t x))

/-! ### The classes of subgroups given by a normal subgroup -/

section Classes

variable {L Γ : Type} [Group L] [Group Γ] (φ : L →* Γ) (N : Subgroup L) [hN : N.Normal]

/-- The class of the subgroups of `Γ` whose preimage in `L` contains the normal subgroup `N` is
invariant under conjugation with elements of `L`. -/
theorem fixingSubgroups_conj_of_normal (l : L) :
    ∀ S ∈ fixingSubgroups φ N, S.map (MulAut.conj (φ l)).toMonoidHom ∈ fixingSubgroups φ N := by
  intro S hS n hn
  rw [comap_map_conj, Subgroup.mem_map_equiv]
  refine hS ?_
  simpa using hN.conj_mem n hn l⁻¹

variable [TopologicalSpace L] [CompactSpace L] [TopologicalSpace Γ] [CompactSpace Γ]
  (hL : TopologicalGroup.IsFiniteDimRealLieGroup L)
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) (hφ : Continuous φ) {Λ : Subgroup Γ}

include hL hΓ hφ in
/-- The fixed set `(Γ/Λ)^N` of a normal subgroup `N` of `L` is an `L`-ENR. -/
theorem isGENR_fixingSubgroups_of_normal (hΛ : IsClosed (Λ : Set Γ)) :
    IsGENR L (orbitSub φ (fixingSubgroups φ N) (fixingSubgroups_conj_of_normal φ N) Λ) := by
  have := hL.isTopologicalGroup
  have := hΓ.isTopologicalGroup
  obtain ⟨A, hA, -, hAG⟩ := (OrbitRes.isGENR hΓ hφ hΛ).exists_typesIn hL
    (Φ := Ici (OrbitType.mk N)) (IsUpperSet.Ici _)
  refine hAG.orbitSub (i := fun x => x.1) _ .subtypeVal (fun _ _ => rfl) fun m => ?_
  refine Iff.trans ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨m, h⟩, rfl⟩⟩ ((hA m).trans ?_)
  refine orbitType_mk_le_mk_iff.trans ⟨?_, fun h => ⟨1, ?_⟩⟩
  · rintro ⟨g, hg⟩ n hn
    refine hg ⟨g⁻¹ * n * g, by simpa using hN.conj_mem n hn g⁻¹, ?_⟩
    simp [mul_assoc]
  · rintro _ ⟨n, hn, rfl⟩
    have h1 : φ n ∈ stabilizer Γ (show Γ ⧸ Λ from m) := h hn
    have h2 : (MulAut.conj (1 : L)).toMonoidHom n = n := by simp
    exact h2.symm ▸ h1

end Classes

/-! ### Homotopies -/

namespace HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T T' : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace T'] [MulAction G T'] {d : Subgroup G → ℕ}

include hG

/-- **Extension and lifting for the pair `(T^K, T^L)`** if `L/K` is a torus: let `T` have a cell
model and let `T'` have spherical fixed sets with the same dimension function. The pair of
`L`-spaces has the homotopy extension and lifting property for the diagonal `T' → T' × T'`. -/
theorem CellModel.hasExtensionLifting_of_isTorusExtension (M : CellModel G T d)
    (hT' : SphericalSpace T' d) {K L : Subgroup G} (hL : IsClosed (L : Set G))
    (h : IsTorusExtension K L) :
    HasExtensionLifting L (fixedPoints K T) (fixedPoints L T)
      ((ContinuousMap.id T').prodMk (.id T')) := by
  obtain ⟨hKL, m, π, hπc, hπ, hker⟩ := h
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := M.isLie.isTopologicalGroup
  have := M.isLie.t2Space
  have hT := M.spherical
  have := hT.continuous
  have := hT.t2
  have := hT'.continuous
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  have hLL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG L hL
  have hN : (K.subgroupOf L).Normal := hker ▸ inferInstance
  let φ : L →* M.Γ := M.hom.comp L.subtype
  have hφ : Continuous φ := M.continuous_hom.comp continuous_subtype_val
  have hφT (l : L) (x : T) : l • x = φ l • x := M.smul_eq l x
  have h1 : fixedPoints K T = {x | stabilizer M.Γ x ∈ fixingSubgroups φ (K.subgroupOf L)} := by
    ext x
    refine ⟨fun hx k hk => ?_, fun hx k => ?_⟩
    · exact (hφT k x).symm.trans (hx ⟨k, hk⟩)
    · exact (hφT ⟨k, hKL k.2⟩ x).trans (hx (show (⟨k, hKL k.2⟩ : L) ∈ K.subgroupOf L from k.2))
  have h2 : fixedPoints L T = {x | stabilizer M.Γ x ∈ fixingSubgroups φ (⊤ : Subgroup L)} := by
    ext x
    exact ⟨fun hx l _ => (hφT l x).symm.trans (hx l),
      fun hx l => (hφT l x).trans (hx (Subgroup.mem_top l))⟩
  have hc1 := hT.isClosed_fixedPoints K
  have hc2 := hT.isClosed_fixedPoints L
  rw [h1] at hc1 ⊢
  rw [h2] at hc2 ⊢
  have hsub : fixingSubgroups φ (⊤ : Subgroup L) ⊆ fixingSubgroups φ (K.subgroupOf L) :=
    fun S (hS : ⊤ ≤ S.comap φ) => show _ ≤ S.comap φ from le_top.trans hS
  refine M.complex.hasExtensionLifting_of_isotropy (φ := φ) hLL hφT hsub
    (fixingSubgroups_conj_of_normal φ _) (fixingSubgroups_conj_of_normal φ _) hc1 hc2
    (N := M.bound) (by rw [M.skeletonLT_bound]; exact subset_univ _) _ (fun _ _ => rfl)
    fun n j => ?_
  have hΛ := (M.complex.cells n).isClosed_isotropy j
  have hP := isGENR_fixingSubgroups_of_normal φ (K.subgroupOf L) hLL M.isLie hφ hΛ
  refine ⟨hP, isGENR_fixingSubgroups_of_normal φ ⊤ hLL M.isLie hφ hΛ, fun y hy => ?_⟩
  let P := orbitSub φ (fixingSubgroups φ (K.subgroupOf L)) (fixingSubgroups_conj_of_normal φ _)
    (M.complex.isotropy n j)
  have := hP.isENR.metrizableSpace
  have := hP.continuousSMul
  have hM := OrbitRes.isGENR M.isLie hφ hΛ
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have hcl : IsClosed (P : Set (OrbitRes φ (M.complex.isotropy n j))) := by
    have he : (P : Set (OrbitRes φ (M.complex.isotropy n j))) =
        fixedPoints (K.subgroupOf L) (OrbitRes φ (M.complex.isotropy n j)) :=
      ext fun x => ⟨fun h k => h k.2, fun h k hk => h ⟨k, hk⟩⟩
    exact he ▸ isClosed_fixedPoints_of_subgroup _
  have : CompactSpace P := isCompact_iff_compactSpace.mp hcl.isCompact
  -- the isotropy group of `y` in `L`
  let S : Subgroup L := stabilizer L y
  have hSy : S = stabilizer L y.1 := SubMulAction.stabilizer_of_subMul y
  have hSc : IsClosed (S : Set L) := isClosed_stabilizer_of_continuousSMul _
  have hKS : K.subgroupOf L ≤ S := hSy ▸ y.2
  have hne : S ≠ ⊤ := fun h => hy (show _ ≤ _ from (h.symm.trans hSy).le)
  have hW : Infinite (NormalizerQuotient S) :=
    infinite_normalizerQuotient_of_torus hπ (hker ▸ hKS) hne
  -- the fixed sets of `S`
  let e : fixedPoints S P ≃ₜ fixedPoints S (OrbitRes φ (M.complex.isotropy n j)) :=
    { toFun := fun x => ⟨x.1.1, fun s => congrArg Subtype.val (x.2 s)⟩
      invFun := fun x => ⟨⟨x.1, fun k hk => x.2 ⟨k, hKS hk⟩⟩, fun s => Subtype.ext (x.2 s)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : fixedPoints (S.map L.subtype) (OrbitRes M.hom (M.complex.isotropy n j)) =
      (fixedPoints S (OrbitRes φ (M.complex.isotropy n j)) :
        Set (OrbitRes φ (M.complex.isotropy n j))) := by
    ext x
    constructor
    · exact fun hx s => hx ⟨_, s, s.2, rfl⟩
    · rintro hx ⟨_, s, hs, rfl⟩
      exact hx ⟨s, hs⟩
  obtain ⟨a, ha, hlt⟩ := M.orbitBound n j (S.map L.subtype) ⟨y.1, he.ge fun s =>
    congrArg Subtype.val s.2⟩
  have ha' : HasCoveringDimLE (fixedPoints S P) a :=
    e.isEmbedding.hasCoveringDimLE ((Homeomorph.setCongr he.symm).isEmbedding.hasCoveringDimLE ha)
  obtain ⟨h3, h4⟩ := hasCoveringDimLE_image_of_infinite hLL hSc hW ha' fun x => by
    obtain ⟨k, hk⟩ := OrbitRes.exists_isLocallyEuclideanAt M.isLie hφ hΛ hSc (e x)
    exact ⟨k, hk.of_map e.isOpenEmbedding⟩
  have h5 := h3 ⟨y, rfl⟩
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := L) (X := P)
  refine ⟨a - 1, (IsEmbedding.inclusion (image_mono sdiff_subset)).hasCoveringDimLE h4,
    fun q hq => ?_⟩
  have h6 : fixedPoints (S.map L.subtype) T' = fixedPoints S T' := by
    ext x
    constructor
    · exact fun hx s => hx ⟨_, s, s.2, rfl⟩
    · rintro hx ⟨_, s, hs, rfl⟩
      exact hx ⟨s, hs⟩
  have h7 : HasIndex (fixedPoints S T') (d (S.map L.subtype)) := h6 ▸ hT'.spheres _
  exact HasDiskLifting.fixedSetMap_diag h7 (by omega)

/-- **Homotopies and extensions by tori.** Let `T` have a cell model with the dimension function `d`
and let `T'` have spherical fixed sets with the same dimension function. Let `K ⊴ L` be closed
subgroups such that `L/K` is a torus. If `f, f' : T → T'` are `G`-maps such that the maps `f^L` and
`f'^L` are homotopic, then `f^K` and `f'^K` are homotopic. -/
theorem CellModel.homotopic_of_isTorusExtension (M : CellModel G T d) (hT' : SphericalSpace T' d)
    {K L : Subgroup G} (hL : IsClosed (L : Set G)) (h : IsTorusExtension K L) (f f' : GMap G T T')
    (hff : (fixedPointsMap f.1 f.2 L).Homotopic (fixedPointsMap f'.1 f'.2 L)) :
    (fixedPointsMap f.1 f.2 K).Homotopic (fixedPointsMap f'.1 f'.2 K) := by
  classical
  by_cases hne : Nonempty (fixedPoints K T)
  swap
  · rw [not_nonempty_iff] at hne
    rw [show fixedPointsMap f.1 f.2 K = fixedPointsMap f'.1 f'.2 K from
      ContinuousMap.ext fun x => isEmptyElim x]
  have hT := M.spherical
  have hKL := h.1
  have hsub : fixedPoints L T ⊆ fixedPoints K T := fun x hx k => hx ⟨k, hKL k.2⟩
  obtain ⟨l⟩ := hff
  let v₀ : T' := f.1 hne.some
  let k : I × T → T' := extendFixed (K := L) v₀ fun p => (l p).1
  have hk (t : I) {x : T} (hx : x ∈ fixedPoints L T) : k (t, x) = (l (t, ⟨x, hx⟩)).1 :=
    extendFixed_apply _ _ t hx
  let F : I × T → T' × T' := fun p =>
    (if p.2 ∈ fixedPoints L T then k p else f.1 p.2, f'.1 p.2)
  have hF₁ (p : I × T) (hp : p.2 ∈ fixedPoints L T) : F p = (k p, f'.1 p.2) :=
    Prod.ext (ite_eq_left hp) rfl
  have hF₀ (x : T) : F (0, x) = (f.1 x, f'.1 x) := by
    refine Prod.ext ?_ rfl
    change (if _ then _ else _) = _
    split_ifs with hx
    · refine (hk 0 hx).trans ?_
      rw [l.apply_zero]
      rfl
    · rfl
  have hFc : ContinuousOn F ({0} ×ˢ fixedPoints K T ∪ univ ×ˢ fixedPoints L T) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_singleton.prod (hT.isClosed_fixedPoints K))
      (isClosed_univ.prod (hT.isClosed_fixedPoints L))
    · refine (show Continuous fun p : I × T => (f.1 p.2, f'.1 p.2) by fun_prop).continuousOn.congr
        fun p hp => ?_
      obtain ⟨t, x⟩ := p
      obtain ⟨rfl : t = 0, -⟩ := hp
      exact hF₀ x
    · have h1 : ContinuousOn k (univ ×ˢ fixedPoints L T) :=
        continuousOn_extendFixed _ (F := fun p => (l p).1) (by fun_prop)
      exact (h1.prodMk (by fun_prop : Continuous fun p : I × T => f'.1 p.2).continuousOn).congr
        fun p hp => hF₁ p hp.2
  obtain ⟨H, N, h1, h2, h3, -, -, -, h7⟩ := M.hasExtensionLifting_of_isTorusExtension hG hT' hL h
    F hFc (fun g t x hx => by
      rcases hx with ⟨rfl : t = 0, -⟩ | ⟨-, hx⟩
      · rw [hF₀, hF₀]
        exact Prod.ext (f.2 g x) (f'.2 g x)
      · have hgx : g • x = x := hx g
        rw [hgx, hF₁ _ hx, hk t hx]
        exact Prod.ext ((l (t, ⟨x, hx⟩)).2 g).symm
          ((congrArg f'.1 hgx).symm.trans (f'.2 g x)))
    (fun x => f'.1 x) f'.1.continuous.continuousOn (fun g x _ => f'.2 g x) fun x hx => by
      rw [hF₁ _ hx, hk 1 hx, l.apply_one]
      rfl
  have hfix (t : I) (x : fixedPoints K T) (g : K) : g • H (t, x) = H (t, x) :=
    (h2 ⟨g, hKL g.2⟩ t x x.2).symm.trans (congrArg (fun y => H (t, y)) (x.2 g))
  have hHc : Continuous fun p : I × fixedPoints K T => H (p.1, p.2) :=
    h1.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, p.2.2⟩
  let A : C(I × fixedPoints K T, fixedPoints K T') :=
    ⟨fun p => ⟨(H (p.1, p.2)).1, fun g => congrArg Prod.fst (hfix p.1 p.2 g)⟩,
      (continuous_fst.comp hHc).subtype_mk _⟩
  let B : C(I × fixedPoints K T, fixedPoints K T') :=
    ⟨fun p => ⟨(H (p.1, p.2)).2, fun g => congrArg Prod.snd (hfix p.1 p.2 g)⟩,
      (continuous_snd.comp hHc).subtype_mk _⟩
  have h0 (x : fixedPoints K T) : H (0, x) = (f.1 x, f'.1 x) :=
    (h3 (0, x) (.inl ⟨mem_singleton _, x.2⟩)).trans (hF₀ x)
  let w : C(fixedPoints K T, fixedPoints K T') := A.comp ((ContinuousMap.const _ 1).prodMk (.id _))
  have hA : (fixedPointsMap f.1 f.2 K).Homotopic w :=
    ⟨⟨A, fun x => Subtype.ext (congrArg Prod.fst (h0 x)), fun _ => rfl⟩⟩
  have hB : (fixedPointsMap f'.1 f'.2 K).Homotopic w :=
    ⟨⟨B, fun x => Subtype.ext (congrArg Prod.snd (h0 x)), fun x => Subtype.ext
      ((congrArg Prod.snd (h7 x x.2)).symm.trans (congrArg Prod.fst (h7 x x.2)))⟩⟩
  exact hA.trans hB.symm

end HomotopyRep

end TopComb
